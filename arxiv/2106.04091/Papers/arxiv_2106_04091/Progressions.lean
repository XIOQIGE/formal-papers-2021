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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interval Sumsets, Arithmetic Progressions, and Negation Helpers for `arXiv:2106.04091`

Provides interval-sumset identities (`nsmul_Icc_int`, `setRestrictedSumset_Icc_zero`), gap
characterizations of arithmetic progressions in `ℤ` and `ℕ`, and order-reversal lemmas under
integer negation.

## Main declarations

* `nsmul_Icc_int`, `setRestrictedSumset_Icc_zero`: iterated and interval-indexed sumsets.
* `eq_image_Icc_one_mul_of_gaps`, `eq_image_Icc_zero_add_of_gaps`: structural characterizations
  for `[1, k]` multiples and translates `[h₁, h₁ + r - 1]`.
* `isArithProgression_iff_forall_seqInt_gap_eq`, `isArithProgression_iff_forall_seqNat_gap_eq`,
  `eq_image_range_iff_seqInt_gaps`, `eq_image_range_iff_seqNat_gaps`: gap characterizations.
* `min'_neg_finset`, `max'_neg_finset`, `neg_image_eq_of_eq_image_range`,
  `neg_image_eq_of_eq_image_Icc`: negation symmetry helpers.

## Source correspondence

Supports `main.tex`, Sections `\label{sec1}`, `\label{sec2}`, and
`\label{sec3}` (`arXiv:2106.04091`).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2106_04091

/-! ### Interval sumsets and arithmetic-progression characterization helpers -/

section IntervalAndAP

lemma nsmul_Icc_int {h : ℕ} (hh : 1 ≤ h) {a b : ℤ} (hab : a ≤ b) :
    h • Finset.Icc a b = Finset.Icc ((h : ℤ) * a) ((h : ℤ) * b) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  induction m with
  | zero => simp
  | succ s ih =>
    have hs1 : 1 ≤ s + 1 := by omega
    rw [succ_nsmul, ih hs1]
    ext z
    simp only [Finset.mem_add, Finset.mem_Icc]
    have hpush : (((s + 1 + 1 : ℕ) : ℤ)) = ((s + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, y, ⟨hy1, hy2⟩, rfl⟩
      rw [hpush]
      constructor <;> linarith
    · rintro ⟨hz1, hz2⟩
      rw [hpush] at hz1 hz2
      by_cases hle : z ≤ ((s + 1 : ℕ) : ℤ) * a + b
      · refine ⟨((s + 1 : ℕ) : ℤ) * a, ⟨?_, ?_⟩, z - ((s + 1 : ℕ) : ℤ) * a, ⟨?_, ?_⟩, ?_⟩
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)
        · linarith
        · linarith
        · ring
      · refine ⟨z - b, ⟨?_, ?_⟩, b, ⟨hab, le_rfl⟩, ?_⟩
        · linarith
        · linarith
        · ring

lemma setRestrictedSumset_Icc_zero (r : ℕ) (A : Finset ℤ) :
    (Finset.Icc 0 r).setRestrictedSumset A =
      insert (0 : ℤ) ((Finset.Icc 1 r).setRestrictedSumset A) := by
  have hIcc : Finset.Icc 0 r = insert 0 (Finset.Icc 1 r) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.setRestrictedSumset_insert_left, Multiset.subsumSet_zero, Finset.singleton_union]

lemma eq_image_Icc_one_mul_of_gaps {A : Finset ℤ} (hA : A.Nonempty) (d : ℤ)
    (hstep : ∀ i ∈ Finset.Icc 1 (A.card - 1), seqInt A (i + 1) - seqInt A i = d)
    (hmin : seqInt A 1 = d) :
    A = (Finset.Icc (1 : ℤ) (A.card : ℤ)).image (A.min' hA * ·) := by
  have hform : ∀ i : ℕ, 1 ≤ i → i ≤ A.card → seqInt A i = (i : ℤ) * A.min' hA := by
    intro i hi1
    induction i with
    | zero => omega
    | succ m ih =>
      intro hmk
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · simp [seqInt_one_eq_min' hA]
      · have ihm := ih (by omega) (by omega)
        have hgap := hstep m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hm_eq : A.min' hA = d := (seqInt_one_eq_min' hA).symm.trans hmin
        push_cast
        linarith
  ext x
  rw [mem_iff_exists_seqInt]
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨i, ⟨hi1, hik⟩, rfl⟩
    rw [hform i hi1 hik]
    exact ⟨(i : ℤ), ⟨by omega, by omega⟩, by ring⟩
  · rintro ⟨z, ⟨hz1, hzk⟩, rfl⟩
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
    refine ⟨i, ⟨by omega, by omega⟩, ?_⟩
    rw [hform i (by omega) (by omega), mul_comm]

lemma eq_image_Icc_zero_add_of_gaps {H : Finset ℕ} (hH : H.Nonempty)
    (hstep : ∀ i ∈ Finset.Icc 1 (H.card - 1), seqNat H (i + 1) - seqNat H i = 1) :
    H = (Finset.Icc 0 (H.card - 1)).image (H.min' hH + ·) := by
  have hcardpos : 1 ≤ H.card := hH.card_pos
  have hform : ∀ i : ℕ, 1 ≤ i → i ≤ H.card → seqNat H i = H.min' hH + (i - 1) := by
    intro i hi1
    induction i with
    | zero => omega
    | succ m ih =>
      intro hmk
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · simp [seqNat_one_eq_min' hH]
      · have ihm := ih (by omega) (by omega)
        have hgap := hstep m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hmono : seqNat H m ≤ seqNat H (m + 1) := seqNat_mono hmpos (by omega) hmk
        omega
  ext x
  rw [mem_iff_exists_seqNat]
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨i, ⟨hi1, hik⟩, rfl⟩
    rw [hform i hi1 hik]
    exact ⟨i - 1, ⟨Nat.zero_le _, by omega⟩, rfl⟩
  · rintro ⟨j, ⟨_, hj⟩, rfl⟩
    refine ⟨j + 1, ⟨by omega, by omega⟩, ?_⟩
    rw [hform (j + 1) (by omega) (by omega)]
    simp

lemma isArithProgression_iff_forall_seqInt_gap_eq {A : Finset ℤ} (hA2 : 2 ≤ A.card) :
    A.IsArithProgression ↔
      ∃ d : ℤ, 0 < d ∧ ∀ i ∈ Finset.Icc 1 (A.card - 1), seqInt A (i + 1) - seqInt A i = d := by
  rw [Finset.isArithProgression_iff_forall_gap_eq hA2]
  constructor
  · rintro ⟨d, hd, hgap⟩
    refine ⟨d, hd, fun i hi ↦ ?_⟩
    rw [Finset.mem_Icc] at hi
    rw [seqInt_of_pos_le (by omega) (by omega), seqInt_of_pos_le (by omega) (by omega)]
    have hpt := hgap (i - 1) (by omega)
    simpa [show i - 1 + 1 = i by omega] using hpt
  · rintro ⟨d, hd, hgap⟩
    refine ⟨d, hd, fun i hi ↦ ?_⟩
    have hpt := hgap (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [seqInt_of_pos_le (by omega) (by omega), seqInt_of_pos_le (by omega) (by omega)] at hpt
    simpa using hpt

lemma isArithProgression_iff_forall_seqNat_gap_eq {H : Finset ℕ} (hH2 : 2 ≤ H.card) :
    H.IsArithProgression ↔
      ∃ d : ℕ, 0 < d ∧ ∀ i ∈ Finset.Icc 1 (H.card - 1), seqNat H (i + 1) - seqNat H i = d := by
  have hH : H.Nonempty := Finset.card_pos.mp (by omega)
  constructor
  · intro hAP
    rw [Finset.isArithProgression_iff_exists_image_range] at hAP
    obtain ⟨a, d, L, hHeq⟩ := hAP
    have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · have hsub : H ⊆ {a} := by
          intro x hx
          rw [hHeq] at hx
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
          simp
        have := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at this
        omega
      · exact hpos
    have hmono : StrictMono (fun k : ℕ ↦ a + k • d) := fun u v huv ↦ by
      simp only [smul_eq_mul]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right huv hdpos) a
    have hLcard : L = H.card := by
      rw [hHeq, Finset.card_image_of_injective _ hmono.injective, Finset.card_range]
    have hseq : ∀ i ∈ Finset.Icc 1 H.card, seqNat H i = a + (i - 1) * d := by
      let g : Fin H.card → ℕ := fun j ↦ a + j.1 • d
      have hg_mem : ∀ j : Fin H.card, g j ∈ H := fun j ↦ by
        rw [hHeq]
        exact Finset.mem_image.mpr ⟨j.1, Finset.mem_range.mpr (by omega), rfl⟩
      have hg_mono : StrictMono g := fun u v huv ↦ hmono huv
      have hg_eq : g = H.orderEmbOfFin rfl :=
        Finset.orderEmbOfFin_unique rfl hg_mem hg_mono
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [seqNat_of_pos_le hi.1 hi.2]
      have hpt := congr_fun hg_eq ⟨i - 1, by omega⟩
      simpa [g, smul_eq_mul] using hpt.symm
    refine ⟨d, hdpos, fun i hi ↦ ?_⟩
    rw [Finset.mem_Icc] at hi
    rw [hseq (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      hseq i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    simp only [Nat.add_sub_cancel]
    have : i * d = (i - 1) * d + d := by
      cases i with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    omega
  · rintro ⟨d, hdpos, hgap⟩
    have hform : ∀ i : ℕ, 1 ≤ i → i ≤ H.card → seqNat H i = H.min' hH + (i - 1) * d := by
      intro i hi1
      induction i with
      | zero => omega
      | succ m ih =>
        intro hmk
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
        · simp [seqNat_one_eq_min' hH]
        · have ihm := ih (by omega) (by omega)
          have hgap' := hgap m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hmono : seqNat H m ≤ seqNat H (m + 1) := seqNat_mono hmpos (by omega) hmk
          have hm_mul : m * d = (m - 1) * d + d := by
            cases m with
            | zero => omega
            | succ t => simp [Nat.succ_mul]
          have hnext : seqNat H (m + 1) = seqNat H m + d := by omega
          simp only [Nat.add_sub_cancel]
          rw [hnext, ihm, hm_mul]
          omega
    have hHeq : H = (Finset.range H.card).image (fun k ↦ H.min' hH + k • d) := by
      ext x
      rw [mem_iff_exists_seqNat]
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range, smul_eq_mul]
      constructor
      · rintro ⟨i, ⟨hi1, hik⟩, rfl⟩
        rw [hform i hi1 hik]
        exact ⟨i - 1, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        refine ⟨k + 1, ⟨by omega, by omega⟩, ?_⟩
        rw [hform (k + 1) (by omega) (by omega)]
        simp
    exact hHeq ▸ Finset.isArithProgression_image_range (H.min' hH) d H.card

lemma eq_image_range_iff_seqInt_gaps {A : Finset ℤ} (hA2 : 2 ≤ A.card) (d : ℤ) (hd : 0 < d) :
    A = (Finset.range A.card).image
        (fun i : ℕ ↦ A.min' (Finset.card_pos.mp (by omega)) + (i : ℤ) * d) ↔
      ∀ i ∈ Finset.Icc 1 (A.card - 1), seqInt A (i + 1) - seqInt A i = d := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  constructor
  · intro hAeq
    have hmono : StrictMono (fun i : ℕ ↦ A.min' hA + (i : ℤ) * d) := by
      intro u v huv
      have : (u : ℤ) < (v : ℤ) := Int.ofNat_lt.mpr huv
      nlinarith
    let f : ℕ → ℤ := fun j ↦ A.min' hA + ((j - 1 : ℕ) : ℤ) * d
    have hseq : ∀ i ∈ Finset.Icc 1 A.card, seqInt A i = f i := by
      intro i hi
      symm
      refine seqInt_unique_increasing rfl ?_ ?_ i hi
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [hAeq]
        exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · intro u v hu huv hv
        exact hmono (by omega)
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [hseq (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      hseq i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    dsimp [f]
    have hi1 : 1 ≤ i := hi.1
    have hcast : (i : ℤ) = ((i - 1 : ℕ) : ℤ) + 1 := by zify [hi1]; ring
    rw [hcast]
    ring
  · intro hgap
    have hform : ∀ i : ℕ, 1 ≤ i → i ≤ A.card →
        seqInt A i = A.min' hA + ((i - 1 : ℕ) : ℤ) * d := by
      intro i hi1
      induction i with
      | zero => omega
      | succ m ih =>
        intro hmk
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
        · simp [seqInt_one_eq_min' hA]
        · have ihm := ih (by omega) (by omega)
          have hstep := hgap m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hm1 : ((m : ℕ) : ℤ) = ((m - 1 : ℕ) : ℤ) + 1 := by zify [hmpos]; ring
          simp only [Nat.add_sub_cancel]
          rw [hm1]
          linarith
    ext x
    rw [mem_iff_exists_seqInt]
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨hi1, hik⟩, rfl⟩
      rw [hform i hi1 hik]
      exact ⟨i - 1, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k + 1, ⟨by omega, by omega⟩, ?_⟩
      rw [hform (k + 1) (by omega) (by omega)]
      simp

lemma eq_image_range_iff_seqNat_gaps {H : Finset ℕ} (hH2 : 2 ≤ H.card) (d : ℕ) (hd : 0 < d) :
    H = (Finset.range H.card).image
        (fun i : ℕ ↦ H.min' (Finset.card_pos.mp (by omega)) + i * d) ↔
      ∀ i ∈ Finset.Icc 1 (H.card - 1), seqNat H (i + 1) - seqNat H i = d := by
  have hH : H.Nonempty := Finset.card_pos.mp (by omega)
  constructor
  · intro hHeq
    have hmono : StrictMono (fun i : ℕ ↦ H.min' hH + i * d) := fun u v huv ↦
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right huv hd) _
    let g : Fin H.card → ℕ := fun j ↦ H.min' hH + j.1 * d
    have hg_mem : ∀ j : Fin H.card, g j ∈ H := fun j ↦ by
      rw [hHeq]
      exact Finset.mem_image.mpr ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩
    have hg_mono : StrictMono g := fun u v huv ↦ hmono huv
    have hg_eq : g = H.orderEmbOfFin rfl := Finset.orderEmbOfFin_unique rfl hg_mem hg_mono
    have hseq : ∀ i ∈ Finset.Icc 1 H.card, seqNat H i = H.min' hH + (i - 1) * d := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [seqNat_of_pos_le hi.1 hi.2]
      exact (congr_fun hg_eq ⟨i - 1, by omega⟩).symm
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [hseq (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      hseq i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    simp only [Nat.add_sub_cancel]
    have : i * d = (i - 1) * d + d := by
      cases i with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    omega
  · intro hgap
    have hform : ∀ i : ℕ, 1 ≤ i → i ≤ H.card → seqNat H i = H.min' hH + (i - 1) * d := by
      intro i hi1
      induction i with
      | zero => omega
      | succ m ih =>
        intro hmk
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
        · simp [seqNat_one_eq_min' hH]
        · have ihm := ih (by omega) (by omega)
          have hstep := hgap m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hmono : seqNat H m ≤ seqNat H (m + 1) := seqNat_mono hmpos (by omega) hmk
          have hmul : m * d = (m - 1) * d + d := by
            cases m with
            | zero => omega
            | succ t => simp [Nat.succ_mul]
          have hnext : seqNat H (m + 1) = seqNat H m + d := by omega
          simp only [Nat.add_sub_cancel]
          rw [hnext, ihm, hmul]
          omega
    ext x
    rw [mem_iff_exists_seqNat]
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨hi1, hik⟩, rfl⟩
      rw [hform i hi1 hik]
      exact ⟨i - 1, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k + 1, ⟨by omega, by omega⟩, ?_⟩
      rw [hform (k + 1) (by omega) (by omega)]
      simp

lemma min'_neg_finset {A : Finset ℤ} (hA : A.Nonempty) :
    (A.image (-·)).min' (hA.image (-·)) = - A.max' hA := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.max'_mem _ hA))
  · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact neg_le_neg (Finset.le_max' _ _ ha)

lemma max'_neg_finset {A : Finset ℤ} (hA : A.Nonempty) :
    (A.image (-·)).max' (hA.image (-·)) = - A.min' hA := by
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact neg_le_neg (Finset.min'_le _ _ ha)
  · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem _ hA))

lemma neg_image_eq_of_eq_image_range {A : Finset ℤ} {a d : ℤ} {L : ℕ}
    (h : A.image (-·) = (Finset.range L).image (fun i : ℕ ↦ a + (i : ℤ) * d)) :
    A = (Finset.range L).image (fun i : ℕ ↦ (-a) + (i : ℤ) * (-d)) := by
  have hinv : A = (A.image (-·)).image (-·) := by
    ext x; simp
  rw [hinv, h]
  ext x
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by ring⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨a + (i : ℤ) * d, ⟨i, hi, rfl⟩, by ring⟩

lemma neg_image_eq_of_eq_image_Icc {A : Finset ℤ} {a b : ℤ} {c : ℤ}
    (h : A.image (-·) = (Finset.Icc a b).image (c * ·)) :
    A = (Finset.Icc a b).image ((-c) * ·) := by
  have hinv : A = (A.image (-·)).image (-·) := by
    ext x; simp
  rw [hinv, h]
  ext x
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by ring⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨c * i, ⟨i, hi, rfl⟩, by ring⟩

end IntervalAndAP

end Papers.arxiv_2106_04091
