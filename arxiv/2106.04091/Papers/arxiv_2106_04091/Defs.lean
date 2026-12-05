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

public import PaperLib.Combinatorics.Additive.OrderedSumset.Basic
public import PaperLib.Combinatorics.Additive.OrderedSumset.Restricted

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Definitions, Background Theorems, and Dilation API for `arXiv:2106.04091`

Provides shared 1-indexed sorted-enumeration accessors (`seqNat`, `seqInt`), the exact
restricted-sumset lower-bound expressions (`restrictedLowerBound`, `restrictedNonnegLowerBound`),
the cited Nathanson direct and inverse theorems on `ℤ`, integer dilation and negation lemmas,
and interval/arithmetic-progression characterization helpers.

## Main declarations

* `seqNat`, `seqInt`: 1-indexed sorted enumerations (`0` at index `0`) for finite sets in `ℕ` and
  `ℤ`.
* `restrictedLowerBound`, `restrictedNonnegLowerBound`: lower-bound formulas for `H \hat{} A`.
* `theoremI_direct`, `theoremI_inverse`, `theoremII_direct`, `theoremII_inverse`: cited
  Nathanson theorems specialized to `Finset ℤ`.
* `setSumset_dilate`, `setRestrictedSumset_dilate`,
  `setRestrictedSumset_dilate_zero_counterexample`, `card_setSumset_neg`,
  `card_setRestrictedSumset_neg`.

## Source correspondence

Corresponds to `main.tex`, Section `\label{sec1}`:
* `\label{theoremI}`: `theoremI_direct`, `theoremI_inverse`
* `\label{theoremII}`: `theoremII_direct`, `theoremII_inverse`
* Dilation identities (`main.tex:124`): `setSumset_dilate`, `setRestrictedSumset_dilate`
  (note that $c = 0$ fails for restricted sumsets when $H$ contains $2 \le h \le |A|$, witnessed
  by `setRestrictedSumset_dilate_zero_counterexample`).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2106_04091

/-! ### 1-indexed sorted enumerations `seqNat` and `seqInt` -/

section SortedSeq

/-- 1-indexed strictly increasing enumeration of `H : Finset ℕ`, with `seqNat H 0 = 0` to match
the paper convention $h_0 = 0 < h_1 < \dots < h_r$. -/
def seqNat (H : Finset ℕ) (i : ℕ) : ℕ :=
  if hi : 0 < i ∧ i ≤ H.card then H.orderEmbOfFin rfl ⟨i - 1, by omega⟩ else 0

lemma seqNat_def (H : Finset ℕ) (i : ℕ) :
    seqNat H i =
      if hi : 0 < i ∧ i ≤ H.card then H.orderEmbOfFin rfl ⟨i - 1, by omega⟩ else 0 := by
  rw [seqNat]

@[simp]
lemma seqNat_zero (H : Finset ℕ) : seqNat H 0 = 0 := by
  simp [seqNat]

lemma seqNat_of_pos_le {H : Finset ℕ} {i : ℕ} (hi0 : 0 < i) (hi : i ≤ H.card) :
    seqNat H i = H.orderEmbOfFin rfl ⟨i - 1, by omega⟩ := by
  simp [seqNat, hi0, hi]

lemma seqNat_mem {H : Finset ℕ} {i : ℕ} (hi0 : 0 < i) (hi : i ≤ H.card) :
    seqNat H i ∈ H := by
  rw [seqNat_of_pos_le hi0 hi]
  exact Finset.orderEmbOfFin_mem H rfl _

lemma seqNat_strictMono {H : Finset ℕ} {i j : ℕ} (hi0 : 0 < i) (hij : i < j)
    (hj : j ≤ H.card) : seqNat H i < seqNat H j := by
  rw [seqNat_of_pos_le hi0 (by omega), seqNat_of_pos_le (by omega) hj]
  exact (H.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))

lemma seqNat_mono {H : Finset ℕ} {i j : ℕ} (hi0 : 0 < i) (hij : i ≤ j) (hj : j ≤ H.card) :
    seqNat H i ≤ seqNat H j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (seqNat_strictMono hi0 hlt hj).le

lemma seqNat_one_eq_min' {H : Finset ℕ} (hH : H.Nonempty) :
    seqNat H 1 = H.min' hH := by
  rw [seqNat_of_pos_le (by decide) hH.card_pos]
  exact Finset.orderEmbOfFin_zero rfl hH.card_pos

lemma seqNat_card_eq_max' {H : Finset ℕ} (hH : H.Nonempty) :
    seqNat H H.card = H.max' hH := by
  rw [seqNat_of_pos_le hH.card_pos le_rfl]
  exact Finset.orderEmbOfFin_last rfl hH.card_pos

lemma seqNat_pos_of_forall_pos {H : Finset ℕ} (hHpos : ∀ h ∈ H, 0 < h) {i : ℕ} (hi0 : 0 < i)
    (hi : i ≤ H.card) : 0 < seqNat H i :=
  hHpos _ (seqNat_mem hi0 hi)

lemma seqNat_step_lt {H : Finset ℕ} (hHpos : ∀ h ∈ H, 0 < h) {i : ℕ} (hi0 : 0 < i)
    (hi : i ≤ H.card) : seqNat H (i - 1) < seqNat H i := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi0) with h1 | hgt
  · subst h1
    simpa using seqNat_pos_of_forall_pos hHpos (by decide) hi
  · exact seqNat_strictMono (by omega) (by omega) hi

lemma seqNat_le_max' {H : Finset ℕ} (hH : H.Nonempty) {i : ℕ} (hi0 : 0 < i) (hi : i ≤ H.card) :
    seqNat H i ≤ H.max' hH :=
  Finset.le_max' _ _ (seqNat_mem hi0 hi)

lemma seqNat_eq_iff_orderEmbOfFin {H : Finset ℕ} {i : ℕ} (hi0 : 0 < i) (hi : i ≤ H.card)
    {j : Fin H.card} (hj : j.1 + 1 = i) :
    seqNat H i = H.orderEmbOfFin rfl j := by
  rw [seqNat_of_pos_le hi0 hi]
  congr 1
  ext
  dsimp only
  omega

lemma mem_iff_exists_seqNat {H : Finset ℕ} {x : ℕ} :
    x ∈ H ↔ ∃ i ∈ Finset.Icc 1 H.card, seqNat H i = x := by
  constructor
  · intro hx
    have hmem : x ∈ Set.range (H.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨j, rfl⟩ := hmem
    refine ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact seqNat_eq_iff_orderEmbOfFin (by omega) (by omega) rfl
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi
    exact seqNat_mem hi.1 hi.2

lemma eq_image_Icc_seqNat (H : Finset ℕ) :
    H = (Finset.Icc 1 H.card).image (seqNat H) := by
  ext x
  simp [mem_iff_exists_seqNat]

/-- 1-indexed strictly increasing enumeration of `A : Finset ℤ`, with `seqInt A 0 = 0`. -/
def seqInt (A : Finset ℤ) (i : ℕ) : ℤ :=
  if hi : 0 < i ∧ i ≤ A.card then A.orderEmbOfFin rfl ⟨i - 1, by omega⟩ else 0

lemma seqInt_def (A : Finset ℤ) (i : ℕ) :
    seqInt A i =
      if hi : 0 < i ∧ i ≤ A.card then A.orderEmbOfFin rfl ⟨i - 1, by omega⟩ else 0 := by
  rw [seqInt]

@[simp]
lemma seqInt_zero (A : Finset ℤ) : seqInt A 0 = 0 := by
  simp [seqInt]

lemma seqInt_of_pos_le {A : Finset ℤ} {i : ℕ} (hi0 : 0 < i) (hi : i ≤ A.card) :
    seqInt A i = A.orderEmbOfFin rfl ⟨i - 1, by omega⟩ := by
  simp [seqInt, hi0, hi]

lemma seqInt_mem {A : Finset ℤ} {i : ℕ} (hi0 : 0 < i) (hi : i ≤ A.card) :
    seqInt A i ∈ A := by
  rw [seqInt_of_pos_le hi0 hi]
  exact Finset.orderEmbOfFin_mem A rfl _

lemma seqInt_strictMono {A : Finset ℤ} {i j : ℕ} (hi0 : 0 < i) (hij : i < j)
    (hj : j ≤ A.card) : seqInt A i < seqInt A j := by
  rw [seqInt_of_pos_le hi0 (by omega), seqInt_of_pos_le (by omega) hj]
  exact (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))

lemma seqInt_mono {A : Finset ℤ} {i j : ℕ} (hi0 : 0 < i) (hij : i ≤ j) (hj : j ≤ A.card) :
    seqInt A i ≤ seqInt A j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (seqInt_strictMono hi0 hlt hj).le

lemma seqInt_one_eq_min' {A : Finset ℤ} (hA : A.Nonempty) :
    seqInt A 1 = A.min' hA := by
  rw [seqInt_of_pos_le (by decide) hA.card_pos]
  exact Finset.orderEmbOfFin_zero rfl hA.card_pos

lemma seqInt_card_eq_max' {A : Finset ℤ} (hA : A.Nonempty) :
    seqInt A A.card = A.max' hA := by
  rw [seqInt_of_pos_le hA.card_pos le_rfl]
  exact Finset.orderEmbOfFin_last rfl hA.card_pos

lemma seqInt_pos_of_forall_pos {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a) {i : ℕ} (hi0 : 0 < i)
    (hi : i ≤ A.card) : 0 < seqInt A i :=
  hApos _ (seqInt_mem hi0 hi)

lemma seqInt_injective_on_Icc (A : Finset ℤ) :
    Set.InjOn (seqInt A) (Finset.Icc 1 A.card : Set ℕ) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim ((seqInt_strictMono hi.1 hlt hj.2).ne hij)
  · rfl
  · exact False.elim ((seqInt_strictMono hj.1 hgt hi.2).ne hij.symm)

lemma seqInt_eq_iff_orderEmbOfFin {A : Finset ℤ} {i : ℕ} (hi0 : 0 < i) (hi : i ≤ A.card)
    {j : Fin A.card} (hj : j.1 + 1 = i) :
    seqInt A i = A.orderEmbOfFin rfl j := by
  rw [seqInt_of_pos_le hi0 hi]
  congr 1
  ext
  dsimp only
  omega

lemma mem_iff_exists_seqInt {A : Finset ℤ} {x : ℤ} :
    x ∈ A ↔ ∃ i ∈ Finset.Icc 1 A.card, seqInt A i = x := by
  constructor
  · intro hx
    have hmem : x ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨j, rfl⟩ := hmem
    refine ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact seqInt_eq_iff_orderEmbOfFin (by omega) (by omega) rfl
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi
    exact seqInt_mem hi.1 hi.2

lemma eq_image_Icc_seqInt (A : Finset ℤ) :
    A = (Finset.Icc 1 A.card).image (seqInt A) := by
  ext x
  simp [mem_iff_exists_seqInt]

lemma seqInt_mem_iff_le {A : Finset ℤ} {i j : ℕ} (hi0 : 0 < i) (hi : i ≤ A.card)
    (hj0 : 0 < j) (hj : j ≤ A.card) :
    seqInt A i ≤ seqInt A j ↔ i ≤ j := by
  constructor
  · intro hle
    by_contra hgt
    have hlt : j < i := by omega
    exact (seqInt_strictMono hj0 hlt hi).not_ge hle
  · intro hij
    exact seqInt_mono hi0 hij hj

lemma seqInt_lt_iff_lt {A : Finset ℤ} {i j : ℕ} (hi0 : 0 < i) (hi : i ≤ A.card)
    (hj0 : 0 < j) (hj : j ≤ A.card) :
    seqInt A i < seqInt A j ↔ i < j := by
  constructor
  · intro hlt
    by_contra hle
    have hij : j ≤ i := by omega
    exact (seqInt_mono hj0 hij hi).not_gt hlt
  · intro hij
    exact seqInt_strictMono hi0 hij hj

lemma seqInt_unique_increasing {A : Finset ℤ} {m : ℕ} (hm : m = A.card) {f : ℕ → ℤ}
    (hf_mem : ∀ i ∈ Finset.Icc 1 m, f i ∈ A)
    (hf_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → j ≤ m → f i < f j) :
    ∀ i ∈ Finset.Icc 1 m, f i = seqInt A i := by
  subst hm
  let g : Fin A.card → ℤ := fun j ↦ f (j.1 + 1)
  have hg_mem : ∀ j : Fin A.card, g j ∈ A := fun j ↦
    hf_mem (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hg_mono : StrictMono g := fun u v huv ↦
    hf_mono (by omega) (by omega) (by omega)
  have hg_eq : g = A.orderEmbOfFin rfl := Finset.orderEmbOfFin_unique rfl hg_mem hg_mono
  intro i hi
  rw [Finset.mem_Icc] at hi
  rw [seqInt_of_pos_le hi.1 hi.2]
  have hpt := congr_fun hg_eq ⟨i - 1, by omega⟩
  simpa [g, show i - 1 + 1 = i by omega] using hpt

end SortedSeq

/-! ### Restricted-sumset lower-bound formulas -/

section RestrictedBounds

/-- Lower-bound formula $\sum_{i=1}^r (h_i - h_{i-1})(k - h_i) + r$ for positive $A$ of size $k$
and positive $H = \{h_1 < \dots < h_r\}$ with $h_0 = 0$. -/
def restrictedLowerBound (H : Finset ℕ) (k : ℕ) : ℕ :=
  (∑ i ∈ Finset.Icc 1 H.card, (seqNat H i - seqNat H (i - 1)) * (k - seqNat H i)) + H.card

lemma restrictedLowerBound_def (H : Finset ℕ) (k : ℕ) :
    restrictedLowerBound H k =
      (∑ i ∈ Finset.Icc 1 H.card, (seqNat H i - seqNat H (i - 1)) * (k - seqNat H i)) +
        H.card := by
  rw [restrictedLowerBound]

@[simp]
lemma restrictedLowerBound_empty (k : ℕ) : restrictedLowerBound ∅ k = 0 := by
  simp [restrictedLowerBound]

/-- Lower-bound formula $\sum_{i=1}^r (h_i - h_{i-1})(k - h_i - 1) + h_1 + r$ for nonnegative $A$
of size $k$ containing $0$ and positive $H = \{h_1 < \dots < h_r\}$ with $h_0 = 0$. -/
def restrictedNonnegLowerBound (H : Finset ℕ) (k : ℕ) : ℕ :=
  (∑ i ∈ Finset.Icc 1 H.card, (seqNat H i - seqNat H (i - 1)) * (k - seqNat H i - 1)) +
    seqNat H 1 + H.card

lemma restrictedNonnegLowerBound_def (H : Finset ℕ) (k : ℕ) :
    restrictedNonnegLowerBound H k =
      (∑ i ∈ Finset.Icc 1 H.card, (seqNat H i - seqNat H (i - 1)) * (k - seqNat H i - 1)) +
        seqNat H 1 + H.card := by
  rw [restrictedNonnegLowerBound]

lemma restrictedNonnegLowerBound_eq_min' {H : Finset ℕ} (hH : H.Nonempty) (k : ℕ) :
    restrictedNonnegLowerBound H k =
      (∑ i ∈ Finset.Icc 1 H.card, (seqNat H i - seqNat H (i - 1)) * (k - seqNat H i - 1)) +
        H.min' hH + H.card := by
  rw [restrictedNonnegLowerBound_def, seqNat_one_eq_min' hH]

lemma restrictedNonnegLowerBound_eq_restrictedLowerBound_sub_one {H : Finset ℕ}
    (hH : H.Nonempty) (k : ℕ) :
    restrictedNonnegLowerBound H k = restrictedLowerBound H (k - 1) + H.min' hH := by
  rw [restrictedNonnegLowerBound_eq_min' hH, restrictedLowerBound_def]
  have hsum :
      (∑ i ∈ Finset.Icc 1 H.card, (seqNat H i - seqNat H (i - 1)) * (k - seqNat H i - 1)) =
      (∑ i ∈ Finset.Icc 1 H.card,
        (seqNat H i - seqNat H (i - 1)) * (k - 1 - seqNat H i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.sub_right_comm]
  rw [hsum]
  omega

lemma seqNat_Icc_one {r i : ℕ} (hi0 : 0 < i) (hir : i ≤ r) :
    seqNat (Finset.Icc 1 r) i = i := by
  have hcard : (Finset.Icc 1 r).card = r := by rw [Nat.card_Icc]; omega
  have hf_mem : ∀ j : Fin (Finset.Icc 1 r).card, j.1 + 1 ∈ Finset.Icc 1 r := by
    intro j
    have hj : j.1 < r := Nat.lt_of_lt_of_eq j.2 hcard
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hf_mono : StrictMono (fun j : Fin (Finset.Icc 1 r).card ↦ j.1 + 1) := by
    intro u v huv
    exact Nat.succ_lt_succ huv
  have heq : (fun j : Fin (Finset.Icc 1 r).card ↦ j.1 + 1) =
      (Finset.Icc 1 r).orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl hf_mem hf_mono
  rw [seqNat_of_pos_le hi0 (by rw [hcard]; exact hir)]
  have hpt := congr_fun heq ⟨i - 1, by rw [hcard]; omega⟩
  simpa [show i - 1 + 1 = i by omega] using hpt.symm

lemma restrictedLowerBound_Icc_one {r k : ℕ} (hrk : r ≤ k) :
    restrictedLowerBound (Finset.Icc 1 r) k = r * k - r * (r - 1) / 2 := by
  rw [restrictedLowerBound_def]
  have hcard : (Finset.Icc 1 r).card = r := by rw [Nat.card_Icc]; omega
  rw [hcard]
  have hsum :
      ∑ i ∈ Finset.Icc 1 r,
          (seqNat (Finset.Icc 1 r) i - seqNat (Finset.Icc 1 r) (i - 1)) *
            (k - seqNat (Finset.Icc 1 r) i) =
        ∑ i ∈ Finset.Icc 1 r, (k - i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [seqNat_Icc_one hi.1 hi.2]
    rcases eq_or_lt_of_le hi.1 with h1 | hgt
    · rw [← h1, seqNat_zero]
      simp
    · rw [seqNat_Icc_one (by omega) (by omega)]
      have hdiff : i - (i - 1) = 1 := by omega
      rw [hdiff, one_mul]
  rw [hsum]
  have htri2 : ∀ m : ℕ, 2 * ∑ i ∈ Finset.Icc 1 m, i = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.mul_add, ih]
      ring
  have htri : ∑ i ∈ Finset.Icc 1 r, i = r * (r + 1) / 2 := by
    have := htri2 r
    omega
  have hle_sum : ∀ i ∈ Finset.Icc 1 r, i ≤ k := fun i hi ↦
    (Finset.mem_Icc.mp hi).2.trans hrk
  have hz : ((∑ i ∈ Finset.Icc 1 r, (k - i) : ℕ) : ℤ) =
      (∑ i ∈ Finset.Icc 1 r, (k : ℤ)) - ∑ i ∈ Finset.Icc 1 r, (i : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik := hle_sum i hi
    omega
  have hconst : ∑ _i ∈ Finset.Icc 1 r, k = r * k := by
    simp [Finset.sum_const, hcard]
  have hdiv1 : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
  have hdiv2 : 2 ∣ r * (r - 1) := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
  have hmul_le : r * (r + 1) ≤ 2 * (r * k) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp
    · calc r * (r + 1) ≤ r * (2 * k) := Nat.mul_le_mul_left r (by omega)
        _ = 2 * (r * k) := by ring
  have hle1 : r * (r + 1) / 2 ≤ r * k := by omega
  have hsum_eq : ∑ i ∈ Finset.Icc 1 r, (k - i) = r * k - r * (r + 1) / 2 := by
    have hcast : ((∑ i ∈ Finset.Icc 1 r, (k - i) : ℕ) : ℤ) =
        ((r * k - r * (r + 1) / 2 : ℕ) : ℤ) := by
      rw [hz]
      have h1 : (∑ _i ∈ Finset.Icc 1 r, (k : ℤ)) = (r * k : ℤ) := by
        simp
      have h2 : (∑ i ∈ Finset.Icc 1 r, (i : ℤ)) = ((r * (r + 1) / 2 : ℕ) : ℤ) := by
        simpa using congrArg (Nat.cast (R := ℤ)) htri
      rw [h1, h2]
      omega
    exact Int.ofNat.inj hcast
  rw [hsum_eq]
  have hrel : r * (r + 1) = r * (r - 1) + 2 * r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · simp
    · zify [hpos]; ring
  omega

lemma restrictedNonnegLowerBound_Icc_one {r k : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) :
    restrictedNonnegLowerBound (Finset.Icc 1 r) k = r * k - r * (r + 1) / 2 + 1 := by
  have hne : (Finset.Icc 1 r).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩⟩
  rw [restrictedNonnegLowerBound_eq_restrictedLowerBound_sub_one hne]
  have hmin : (Finset.Icc 1 r).min' hne = 1 := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩)
    · exact Finset.le_min' _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).1
  rw [hmin, restrictedLowerBound_Icc_one hrk]
  have hmul1 : r * (r - 1) ≤ 2 * (r * (k - 1)) := by
    calc r * (r - 1) ≤ r * (2 * (k - 1)) := Nat.mul_le_mul_left r (by omega)
      _ = 2 * (r * (k - 1)) := by ring
  have hmul2 : r * (r + 1) ≤ 2 * (r * k) := by
    calc r * (r + 1) ≤ r * (2 * k) := Nat.mul_le_mul_left r (by omega)
      _ = 2 * (r * k) := by ring
  have hle1 : r * (r - 1) / 2 ≤ r * (k - 1) := by omega
  have hle2 : r * (r + 1) / 2 ≤ r * k := by omega
  have hdiv1 : 2 ∣ r * (r - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
  have hdiv2 : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
  have hk1 : 1 ≤ k := by omega
  have hrsub : r * (k - 1) + r = r * k := by
    zify [hk1]; ring
  have hrel : r * (r + 1) = r * (r - 1) + 2 * r := by
    zify [hr1]; ring
  omega

end RestrictedBounds

/-! ### Cited Nathanson theorems and integer dilation/negation lemmas -/

section CitedAndDilation

/-- Nathanson's direct lower bound for iterated sumsets `h • A` in `ℤ` (stated for all `h : ℕ`,
generalizing the `1 ≤ h` hypothesis). -/
theorem theoremI_direct {A : Finset ℤ} (hA : A.Nonempty) (h : ℕ) :
    h * (A.card - 1) + 1 ≤ (h • A).card :=
  Finset.card_nsmul_ge_of_nonempty hA h

/-- Nathanson's inverse theorem for iterated sumsets `h • A` in `ℤ`. -/
theorem theoremI_inverse {A : Finset ℤ} (hA : A.Nonempty) {h : ℕ} (hh : 2 ≤ h)
    (heq : (h • A).card = h * (A.card - 1) + 1) : A.IsArithProgression :=
  Finset.isArithProgression_of_card_nsmul_eq hA hh heq

/-- Nathanson's direct lower bound for restricted sumsets `A.val.subsumSet h` in `ℤ` (stated for
all `h ≤ A.card`, generalizing the `1 ≤ h` hypothesis). -/
theorem theoremII_direct {A : Finset ℤ} {h : ℕ} (hhA : h ≤ A.card) :
    h * (A.card - h) + 1 ≤ (A.val.subsumSet h).card :=
  Finset.card_val_subsumSet_ge hhA

/-- Nathanson's inverse theorem for restricted sumsets `A.val.subsumSet h` in `ℤ`. -/
theorem theoremII_inverse {A : Finset ℤ} (hA5 : 5 ≤ A.card) {h : ℕ} (hh2 : 2 ≤ h)
    (hhA : h ≤ A.card - 2) (heq : (A.val.subsumSet h).card = h * (A.card - h) + 1) :
    A.IsArithProgression :=
  Finset.isArithProgression_of_card_val_subsumSet_eq hA5 hh2 hhA heq

/-- Integer dilation commutes with `Finset.setSumset` for every `c : ℤ`. -/
lemma setSumset_dilate (c : ℤ) (H : Finset ℕ) (A : Finset ℤ) :
    H.setSumset (A.image (c * ·)) = (H.setSumset A).image (c * ·) :=
  Finset.setSumset_image_mul_int c H A

/-- Integer dilation commutes with `Finset.setRestrictedSumset` for every `c ≠ 0`. -/
lemma setRestrictedSumset_dilate {c : ℤ} (hc : c ≠ 0) (H : Finset ℕ) (A : Finset ℤ) :
    H.setRestrictedSumset (A.image (c * ·)) = (H.setRestrictedSumset A).image (c * ·) :=
  Finset.setRestrictedSumset_image_mul_int hc H A

/-- At `c = 0`, `H \hat{} (c • A) = c • (H \hat{} A)` can fail even under all standing positivity
and size assumptions (witnessed by `H = {2}`, `A = {1, 2}`). -/
theorem setRestrictedSumset_dilate_zero_counterexample :
    ∃ (H : Finset ℕ) (A : Finset ℤ),
      A.Nonempty ∧ (∀ a ∈ A, 0 < a) ∧ H.Nonempty ∧ (∀ h ∈ H, 0 < h) ∧
        (∀ h ∈ H, h ≤ A.card) ∧
        H.setRestrictedSumset (A.image ((0 : ℤ) * ·)) ≠
          (H.setRestrictedSumset A).image ((0 : ℤ) * ·) := by
  refine ⟨{2}, {1, 2}, ⟨1, by simp⟩, by decide, ⟨2, by simp⟩, by decide, by decide, ?_⟩
  intro h
  have hmem :
      (0 : ℤ) ∈ (({2} : Finset ℕ).setRestrictedSumset ({1, 2} : Finset ℤ)).image ((0 : ℤ) * ·) :=
    by
    rw [Finset.mem_image]
    refine ⟨3, Finset.mem_setRestrictedSumset.mpr ⟨2, Finset.mem_singleton_self 2, ?_⟩,
      by norm_num⟩
    rw [Finset.mem_val_subsumSet_iff]
    exact ⟨{1, 2}, Finset.Subset.rfl, by decide, by norm_num⟩
  rw [← h, Finset.mem_setRestrictedSumset] at hmem
  obtain ⟨h0, hh0, hx⟩ := hmem
  rw [Finset.mem_singleton] at hh0
  subst hh0
  rw [Finset.mem_val_subsumSet_iff] at hx
  obtain ⟨B, hBsub, hBc, _⟩ := hx
  have himg : (({1, 2} : Finset ℤ).image ((0 : ℤ) * ·)).card ≤ 1 := by
    have : ({1, 2} : Finset ℤ).image ((0 : ℤ) * ·) = {0} := by decide
    rw [this]
    simp
  have := (Finset.card_le_card hBsub).trans himg
  omega

lemma setSumset_neg (H : Finset ℕ) (A : Finset ℤ) :
    H.setSumset (A.image (- ·)) = (H.setSumset A).image (- ·) := by
  have hneg : (- · : ℤ → ℤ) = ((-1 : ℤ) * ·) := by
    ext x; simp
  rw [hneg, setSumset_dilate (-1) H A]

lemma setRestrictedSumset_neg (H : Finset ℕ) (A : Finset ℤ) :
    H.setRestrictedSumset (A.image (- ·)) = (H.setRestrictedSumset A).image (- ·) := by
  have hneg : (- · : ℤ → ℤ) = ((-1 : ℤ) * ·) := by
    ext x; simp
  rw [hneg, setRestrictedSumset_dilate (by decide : (-1 : ℤ) ≠ 0) H A]

lemma card_setSumset_neg (H : Finset ℕ) (A : Finset ℤ) :
    (H.setSumset (A.image (- ·))).card = (H.setSumset A).card := by
  rw [setSumset_neg, Finset.card_image_of_injective _ neg_injective]

lemma card_setRestrictedSumset_neg (H : Finset ℕ) (A : Finset ℤ) :
    (H.setRestrictedSumset (A.image (- ·))).card = (H.setRestrictedSumset A).card := by
  rw [setRestrictedSumset_neg, Finset.card_image_of_injective _ neg_injective]

end CitedAndDilation

end Papers.arxiv_2106_04091
