module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Mohsin Ahmed, "Namaste Franklin, from
   the magic squares of Narayana Pandita", arXiv:2108.08915 (v1),
   https://arxiv.org/abs/2108.08915. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08915.FranklinConstruction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Pair-Sum Identities for Franklin Squares (Lemma 2.1)

This module formalizes Lemma 2.1 (``) of Maya Mohsin Ahmed,
*Namaste Franklin, from the magic squares of Narayana Pandita*, `arXiv:2108.08915v1`, for
`franklinSquare (2 ^ r)` (`r ≥ 3`) over the canonical carrier `Matrix (Fin n) (Fin n) ℕ`.

## Main declarations

- `Papers.arxiv_2108_08915.franklinSquare_adjRow_outer`,
  `Papers.arxiv_2108_08915.franklinSquare_adjRow_middle`,
  `Papers.arxiv_2108_08915.franklinSquare_adjRow_firstSeam`,
  `Papers.arxiv_2108_08915.franklinSquare_adjRow_secondSeam`,
  `Papers.arxiv_2108_08915.franklinSquare_adjRow_wrap`: adjacent-row column pair sums
  (Lemma 2.1, Part 1).
- `Papers.arxiv_2108_08915.franklinSquare_equidist_horizontal_top`,
  `Papers.arxiv_2108_08915.franklinSquare_equidist_horizontal_middle`,
  `Papers.arxiv_2108_08915.franklinSquare_equidist_horizontal`: equidistant pair sums across the
  horizontal axis (Lemma 2.1, Part 2).
- `Papers.arxiv_2108_08915.franklinSquare_equidist_vertical_left`,
  `Papers.arxiv_2108_08915.franklinSquare_equidist_vertical_mid`: equidistant pair sums across the
  vertical axis (Lemma 2.1, Part 3).

## Source correspondence

- `franklinconstruct.tex` (`arXiv:2108.08915v1`), Section 2
  (``), Lemma 2.1 (``), Parts
  ``, ``, and ``.

## Formalization Notes

1. **Lemma 2.1, Part 1 (``)**: The paper partitions interior rows into
   `1 ≤ I ≤ n / 4` or `n / 2 < I < n` (top/bottom) and `n / 4 < I ≤ n / 2` (middle). In fact, the
   middle-part sign holds for all `n / 4 < I < 3 * n / 4` (including `n / 2 < I < 3 * n / 4`,
   matching the quarter-column sums in Proposition 2.1), and the bottom part is `3 * n / 4 < I < n`
   (0-indexed `3 * n / 4 ≤ i.val` and `i.val + 1 < n`).
2. **Lemma 2.1, Part 2 (``)**: The paper defines `m_I = n / 2 - 1 - 2 * (I - 1)` for
   all `1 ≤ I ≤ n / 2`. This holds for `1 ≤ I ≤ n / 4` (0-indexed `i.val < n / 4`), while for
   `n / 4 < I ≤ n / 2` (0-indexed `n / 4 ≤ i.val < n / 2`) the actual offset is `n / 4`-periodic
   with opposite sign, namely `m'_i = n / 2 - 1 - 2 * (i.val - n / 4)` (the formula the paper
   itself uses in the proof of Proposition 2.1).
3. **Lemma 2.1, Part 3 (``)**: The paper writes the second range as
   `n / 4 < J < n / 2` (omitting `J = n / 2`, 0-indexed `j.val = n / 2 - 1`); the identity holds
   for all `n / 4 < J ≤ n / 2` (0-indexed `n / 4 ≤ j.val < n / 2`).
-/

public section

namespace Papers.arxiv_2108_08915

/-! ### Private Helpers for Seed-Column Differences -/

section Helpers

private lemma two_pow_eq_eight_mul {r : ℕ} (hr : 3 ≤ r) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 ^ r = 8 * m := by
  rcases eight_dvd_two_pow hr with ⟨m, hm⟩
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  exact ⟨m, by omega, hm⟩

private lemma int_two_pow_eq {r m : ℕ} (hnm : 2 ^ r = 8 * m) :
    (2 : ℤ) ^ r = 8 * (m : ℤ) := by
  have h : (2 : ℤ) ^ r = ((2 ^ r : ℕ) : ℤ) := by norm_cast
  rw [h, hnm]; push_cast; ring

private lemma fin_succ_eq_mk {n : ℕ} [NeZero n] (i : Fin n) (hi : i.val + 1 < n) :
    i + 1 = ⟨i.val + 1, hi⟩ := by
  ext
  rw [Fin.val_add_one_of_lt' hi]

private lemma seedCol_diff_adj {n : ℕ} (hn : 4 ∣ n) (i : Fin n) (hi : i.val + 1 < n) :
    (franklinSeedCol n i : ℤ) - franklinSeedCol n ⟨i.val + 1, hi⟩ =
      if i.val + 1 < n / 4 ∨ 3 * n / 4 ≤ i.val then 1
      else if i.val + 1 = n / 4 then -((n / 4 : ℕ) : ℤ)
      else if i.val + 1 = 3 * n / 4 then 3 * ((n / 4 : ℕ) : ℤ)
      else -1 := by
  rcases hn with ⟨k, rfl⟩
  rw [franklinSeedCol_def, franklinSeedCol_def]
  have hi' : i.val < 4 * k := i.isLt
  dsimp only
  rw [show 4 * k / 4 = k by omega, show 4 * k / 2 = 2 * k by omega,
    show 3 * (4 * k) / 4 = 3 * k by omega]
  split_ifs <;> omega

private lemma seedCol_diff_rev {n : ℕ} (hn : 4 ∣ n) (i : Fin n) (hi : i.val < n / 2) :
    (franklinSeedCol n i : ℤ) - franklinSeedCol n (Fin.rev i) =
      if i.val < n / 4 then ((n / 2 : ℕ) : ℤ) - 1 - 2 * i.val
      else -(((n / 2 : ℕ) : ℤ) - 1 - 2 * ((i.val : ℤ) - ((n / 4 : ℕ) : ℤ))) := by
  rcases hn with ⟨k, rfl⟩
  rw [franklinSeedCol_def, franklinSeedCol_def, Fin.val_rev]
  have hi' : i.val < 4 * k := i.isLt
  rw [show 4 * k / 4 = k by omega, show 4 * k / 2 = 2 * k by omega,
    show 3 * (4 * k) / 4 = 3 * k by omega]
  split_ifs <;> omega

private lemma franklinSquare_adjRow_general {n : ℕ} (hn : 4 ∣ n) (hn0 : 0 < n) (i j : Fin n)
    (hi : i.val + 1 < n) :
    (franklinSquare n i j : ℤ) + franklinSquare n ⟨i.val + 1, hi⟩ j =
      if (Even i.val ↔ Even j.val) then
        (magicPairSum n : ℤ) + (franklinSeedCol n i : ℤ) - franklinSeedCol n ⟨i.val + 1, hi⟩
      else
        (magicPairSum n : ℤ) + (franklinSeedCol n ⟨i.val + 1, hi⟩ : ℤ) - franklinSeedCol n i := by
  have hs1 := franklinSeedCol_bounds hn hn0 i
  have hs2 := franklinSeedCol_bounds hn hn0 ⟨i.val + 1, hi⟩
  have hb := franklinBlockIdx_lt hn0 j.val
  rw [franklinSquare_apply, franklinSquare_apply, franklinChadya_apply, franklinChadya_apply,
    franklinFlippedChadaka_apply, franklinFlippedChadaka_apply, magicPairSum_def]
  have hEvS : Even (i.val + 1) ↔ ¬ Even i.val := by rw [Nat.even_iff, Nat.even_iff]; omega
  have hM : (i.val % 2 = j.val % 2) ↔ (Even i.val ↔ Even j.val) := by
    rw [Nat.even_iff, Nat.even_iff]; omega
  have hMS : ((i.val + 1) % 2 = j.val % 2) ↔ ¬ (Even i.val ↔ Even j.val) := by
    rw [Nat.even_iff, Nat.even_iff]; omega
  simp only [hEvS, hM, hMS]
  have hn1 : 1 ≤ n := hn0
  have hb1 : franklinBlockIdx n j.val ≤ n - 1 := by omega
  have hs1' : franklinSeedCol n i ≤ n + 1 := by omega
  have hs2' : franklinSeedCol n ⟨i.val + 1, hi⟩ ≤ n + 1 := by omega
  by_cases hEv : Even i.val <;> by_cases hEj : Even j.val <;>
    simp only [hEv, hEj, ↓reduceIte, not_true_eq_false, not_false_eq_true, iff_self,
      true_iff, false_iff] <;>
    zify [hn1, hb1, hs1', hs2'] <;> ring

private lemma franklinSquare_vertical_pair_int {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r)) :
    (franklinSquare (2 ^ r) i j : ℤ) + franklinSquare (2 ^ r) (Fin.rev i) j =
      if (Even i.val ↔ Even j.val) then
        (magicPairSum (2 ^ r) : ℤ) + (franklinSeedCol (2 ^ r) i : ℤ) -
          franklinSeedCol (2 ^ r) (Fin.rev i)
      else
        (magicPairSum (2 ^ r) : ℤ) + (franklinSeedCol (2 ^ r) (Fin.rev i) : ℤ) -
          franklinSeedCol (2 ^ r) i := by
  have hn0 : 0 < 2 ^ r := pow_pos (by decide) r
  have hn4 : 4 ∣ 2 ^ r := four_dvd_two_pow hr
  have hs1 := franklinSeedCol_bounds hn4 hn0 i
  have hs2 := franklinSeedCol_bounds hn4 hn0 (Fin.rev i)
  have hV := franklinSquare_vertical_pair hn4 hn0 i j
  have hM : (i.val % 2 = j.val % 2) ↔ (Even i.val ↔ Even j.val) := by
    rw [Nat.even_iff, Nat.even_iff]; omega
  simp only [hM] at hV
  have h1 : franklinSeedCol (2 ^ r) (Fin.rev i) ≤
      magicPairSum (2 ^ r) + franklinSeedCol (2 ^ r) i := by
    rw [magicPairSum_def]; nlinarith [hs1.2, hs2.2]
  have h2 : franklinSeedCol (2 ^ r) i ≤
      magicPairSum (2 ^ r) + franklinSeedCol (2 ^ r) (Fin.rev i) := by
    rw [magicPairSum_def]; nlinarith [hs1.2, hs2.2]
  by_cases hEq : (Even i.val ↔ Even j.val)
  · simp only [hEq, ↓reduceIte] at hV ⊢
    zify [h1] at hV; exact hV
  · simp only [hEq, ↓reduceIte] at hV ⊢
    zify [h2] at hV; exact hV

end Helpers

/-! ### Structural Pair-Sum Identities (Lemma 2.1, ``) -/

section Lemma2_1

/-- Adjacent-row column pair sum in the outer regions `i.val + 1 < 2 ^ r / 4` or
`3 * 2 ^ r / 4 ≤ i.val ∧ i.val + 1 < 2 ^ r` of `franklinSquare (2 ^ r)` (`r ≥ 3`). -/
theorem franklinSquare_adjRow_outer {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r))
    (hOut : i.val + 1 < 2 ^ r / 4 ∨ (3 * 2 ^ r / 4 ≤ i.val ∧ i.val + 1 < 2 ^ r)) :
    (franklinSquare (2 ^ r) i j : ℤ) + franklinSquare (2 ^ r) (i + 1) j =
      if (Even i.val ↔ Even j.val) then
        (magicPairSum (2 ^ r) : ℤ) + 1
      else
        (magicPairSum (2 ^ r) : ℤ) - 1 := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hi : i.val + 1 < 2 ^ r := by rcases hOut with h | h <;> omega
  rw [fin_succ_eq_mk i hi,
    franklinSquare_adjRow_general (four_dvd_two_pow hr) (pow_pos (by decide) r) i j hi]
  have hDiff := seedCol_diff_adj (four_dvd_two_pow hr) i hi
  split_ifs at hDiff ⊢ <;> omega

/-- Adjacent-row column pair sum in the middle region `2 ^ r / 4 ≤ i.val` and
`i.val + 1 < 3 * 2 ^ r / 4` of `franklinSquare (2 ^ r)` (`r ≥ 3`). -/
theorem franklinSquare_adjRow_middle {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r))
    (hMid1 : 2 ^ r / 4 ≤ i.val) (hMid2 : i.val + 1 < 3 * 2 ^ r / 4) :
    (franklinSquare (2 ^ r) i j : ℤ) + franklinSquare (2 ^ r) (i + 1) j =
      if (Even i.val ↔ Even j.val) then
        (magicPairSum (2 ^ r) : ℤ) - 1
      else
        (magicPairSum (2 ^ r) : ℤ) + 1 := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hi : i.val + 1 < 2 ^ r := by omega
  rw [fin_succ_eq_mk i hi,
    franklinSquare_adjRow_general (four_dvd_two_pow hr) (pow_pos (by decide) r) i j hi]
  have hDiff := seedCol_diff_adj (four_dvd_two_pow hr) i hi
  split_ifs at hDiff ⊢ <;> omega

/-- Adjacent-row column pair sum at the first quarter seam `i.val + 1 = 2 ^ r / 4` of
`franklinSquare (2 ^ r)` (`r ≥ 3`). -/
theorem franklinSquare_adjRow_firstSeam {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r))
    (hi : i.val + 1 = 2 ^ r / 4) :
    (franklinSquare (2 ^ r) i j : ℤ) + franklinSquare (2 ^ r) (i + 1) j =
      if Even j.val then
        (magicPairSum (2 ^ r) : ℤ) + (2 ^ r / 4 : ℤ)
      else
        (magicPairSum (2 ^ r) : ℤ) - (2 ^ r / 4 : ℤ) := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hilt : i.val + 1 < 2 ^ r := by omega
  rw [fin_succ_eq_mk i hilt,
    franklinSquare_adjRow_general (four_dvd_two_pow hr) (pow_pos (by decide) r) i j hilt]
  have hDiff := seedCol_diff_adj (four_dvd_two_pow hr) i hilt
  have hDiffVal :
      (franklinSeedCol (2 ^ r) i : ℤ) - franklinSeedCol (2 ^ r) ⟨i.val + 1, hilt⟩ =
        -((2 ^ r / 4 : ℕ) : ℤ) := by
    split_ifs at hDiff <;> first | exact hDiff | omega
  have hOddI : ¬ Even i.val := by rw [Nat.even_iff]; omega
  have hDiv4 : ((2 ^ r / 4 : ℕ) : ℤ) = (2 : ℤ) ^ r / 4 := by
    rw [int_two_pow_eq hnm, hnm]; omega
  by_cases hEj : Even j.val <;>
    simp only [hEj, hOddI, ↓reduceIte, iff_true] <;> omega

/-- Adjacent-row column pair sum at the third quarter seam `i.val + 1 = 3 * 2 ^ r / 4` of
`franklinSquare (2 ^ r)` (`r ≥ 3`). -/
theorem franklinSquare_adjRow_secondSeam {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r))
    (hi : i.val + 1 = 3 * 2 ^ r / 4) :
    (franklinSquare (2 ^ r) i j : ℤ) + franklinSquare (2 ^ r) (i + 1) j =
      if Even j.val then
        (magicPairSum (2 ^ r) : ℤ) - (3 * 2 ^ r / 4 : ℤ)
      else
        (magicPairSum (2 ^ r) : ℤ) + (3 * 2 ^ r / 4 : ℤ) := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hilt : i.val + 1 < 2 ^ r := by omega
  rw [fin_succ_eq_mk i hilt,
    franklinSquare_adjRow_general (four_dvd_two_pow hr) (pow_pos (by decide) r) i j hilt]
  have hDiff := seedCol_diff_adj (four_dvd_two_pow hr) i hilt
  have hDiffVal :
      (franklinSeedCol (2 ^ r) i : ℤ) - franklinSeedCol (2 ^ r) ⟨i.val + 1, hilt⟩ =
        3 * ((2 ^ r / 4 : ℕ) : ℤ) := by
    split_ifs at hDiff <;> first | exact hDiff | omega
  have hOddI : ¬ Even i.val := by rw [Nat.even_iff]; omega
  have hDiv34 : 3 * ((2 ^ r / 4 : ℕ) : ℤ) = 3 * (2 : ℤ) ^ r / 4 := by
    rw [int_two_pow_eq hnm, hnm]; omega
  by_cases hEj : Even j.val <;>
    simp only [hEj, hOddI, ↓reduceIte, iff_true] <;> omega

/-- Equidistant pair sum across the horizontal axis in the outer top/bottom rows
(`i.val < 2 ^ r / 4`) of `franklinSquare (2 ^ r)` (`r ≥ 3`). -/
theorem franklinSquare_equidist_horizontal_top {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r))
    (hi : i.val < 2 ^ r / 4) :
    let m_i : ℤ := (2 ^ r / 2 : ℤ) - 1 - 2 * (i.val : ℤ)
    (franklinSquare (2 ^ r) i j : ℤ) + franklinSquare (2 ^ r) (Fin.rev i) j =
      if (Even i.val ↔ Even j.val) then
        (magicPairSum (2 ^ r) : ℤ) + m_i
      else
        (magicPairSum (2 ^ r) : ℤ) - m_i := by
  dsimp only
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hilt : i.val < 2 ^ r / 2 := by omega
  have hV := franklinSquare_vertical_pair_int hr i j
  have hD := seedCol_diff_rev (four_dvd_two_pow hr) i hilt
  have hDiv2 : ((2 ^ r / 2 : ℕ) : ℤ) = (2 : ℤ) ^ r / 2 := by
    rw [int_two_pow_eq hnm, hnm]; omega
  split_ifs at hV hD ⊢ <;> omega

/-- Equidistant pair sum across the horizontal axis in the middle rows
(`2 ^ r / 4 ≤ i.val` and `i.val < 2 ^ r / 2`) of `franklinSquare (2 ^ r)` (`r ≥ 3`). -/
theorem franklinSquare_equidist_horizontal_middle {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r))
    (hi1 : 2 ^ r / 4 ≤ i.val) (hi2 : i.val < 2 ^ r / 2) :
    let m'_i : ℤ := (2 ^ r / 2 : ℤ) - 1 - 2 * ((i.val : ℤ) - (2 ^ r / 4 : ℤ))
    (franklinSquare (2 ^ r) i j : ℤ) + franklinSquare (2 ^ r) (Fin.rev i) j =
      if (Even i.val ↔ Even j.val) then
        (magicPairSum (2 ^ r) : ℤ) - m'_i
      else
        (magicPairSum (2 ^ r) : ℤ) + m'_i := by
  dsimp only
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hV := franklinSquare_vertical_pair_int hr i j
  have hD := seedCol_diff_rev (four_dvd_two_pow hr) i hi2
  have hDiv2 : ((2 ^ r / 2 : ℕ) : ℤ) = (2 : ℤ) ^ r / 2 := by
    rw [int_two_pow_eq hnm, hnm]; omega
  have hDiv4 : ((2 ^ r / 4 : ℕ) : ℤ) = (2 : ℤ) ^ r / 4 := by
    rw [int_two_pow_eq hnm, hnm]; omega
  split_ifs at hV hD ⊢ <;> omega

/-- Unified equidistant pair sum across the horizontal axis for all `i.val < 2 ^ r / 2` in
`franklinSquare (2 ^ r)` (`r ≥ 3`). -/
theorem franklinSquare_equidist_horizontal {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r))
    (hi : i.val < 2 ^ r / 2) :
    let m_i : ℤ :=
      if i.val < 2 ^ r / 4 then
        (2 ^ r / 2 : ℤ) - 1 - 2 * (i.val : ℤ)
      else
        -((2 ^ r / 2 : ℤ) - 1 - 2 * ((i.val : ℤ) - (2 ^ r / 4 : ℤ)))
    (franklinSquare (2 ^ r) i j : ℤ) + franklinSquare (2 ^ r) (Fin.rev i) j =
      if (Even i.val ↔ Even j.val) then
        (magicPairSum (2 ^ r) : ℤ) + m_i
      else
        (magicPairSum (2 ^ r) : ℤ) - m_i := by
  dsimp only
  by_cases hq : i.val < 2 ^ r / 4
  · have hT := franklinSquare_equidist_horizontal_top hr i j hq
    dsimp only at hT
    split_ifs at hT ⊢ <;> omega
  · have hge : 2 ^ r / 4 ≤ i.val := by omega
    have hM := franklinSquare_equidist_horizontal_middle hr i j hge hi
    dsimp only at hM
    split_ifs at hM ⊢ <;> omega

/-- Toroidal wrap-around adjacent-row column pair sum (`i.val = 2 ^ r - 1`, pairing row `n - 1`
with row `0`) in `franklinSquare (2 ^ r)` (`r ≥ 3`). -/
theorem franklinSquare_adjRow_wrap {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r))
    (hi : i.val = 2 ^ r - 1) :
    (franklinSquare (2 ^ r) i j : ℤ) + franklinSquare (2 ^ r) (i + 1) j =
      if Even j.val then
        (magicPairSum (2 ^ r) : ℤ) + ((2 ^ r / 2 : ℤ) - 1)
      else
        (magicPairSum (2 ^ r) : ℤ) - ((2 ^ r / 2 : ℤ) - 1) := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  let z : Fin (2 ^ r) := ⟨0, pow_pos (by decide) r⟩
  have hRev : Fin.rev z = i := by ext; simp [z, hi]
  have hSucc : i + 1 = z := by
    ext
    rw [Fin.val_add, hi]
    have hlt1 : 1 < 2 ^ r := by rw [hnm]; omega
    have h1 : (1 : Fin (2 ^ r)).val = 1 := by simp [Nat.mod_eq_of_lt hlt1]
    rw [h1]
    have hmul : 2 ^ r - 1 + 1 = 1 * 2 ^ r := by rw [hnm]; omega
    rw [hmul, Nat.mul_mod_left]
  rw [hSucc, ← hRev, add_comm]
  have hTop := franklinSquare_equidist_horizontal_top hr z j (by simp only [z]; rw [hnm]; omega)
  dsimp only [z] at hTop
  have hzEven : Even (0 : ℕ) := Even.zero
  simp only [Nat.cast_zero, mul_zero, sub_zero, hzEven, true_iff] at hTop
  exact hTop

/-- Equidistant pair sum across the vertical axis in the outer columns `j.val < 2 ^ r / 4` of
`franklinSquare (2 ^ r)` (`r ≥ 3`). -/
theorem franklinSquare_equidist_vertical_left {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r))
    (hj : j.val < 2 ^ r / 4) :
    franklinSquare (2 ^ r) i j + franklinSquare (2 ^ r) i (Fin.rev j) =
      if Even i.val then
        2 * magicPairSum (2 ^ r) - halfSquarePlusOne (2 ^ r)
      else
        halfSquarePlusOne (2 ^ r) := by
  have hH := franklinSquare_horizontal_pair (four_dvd_two_pow hr) (pow_pos (by decide) r) i j
  have hOr : j.val < 2 ^ r / 4 ∨ 3 * 2 ^ r / 4 ≤ j.val := Or.inl hj
  simp only [hOr, iff_true] at hH
  exact hH

/-- Equidistant pair sum across the vertical axis in the middle columns
`2 ^ r / 4 ≤ j.val` and `j.val < 2 ^ r / 2` of `franklinSquare (2 ^ r)` (`r ≥ 3`). -/
theorem franklinSquare_equidist_vertical_mid {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r))
    (hj1 : 2 ^ r / 4 ≤ j.val) (hj2 : j.val < 2 ^ r / 2) :
    franklinSquare (2 ^ r) i j + franklinSquare (2 ^ r) i (Fin.rev j) =
      if Even i.val then
        halfSquarePlusOne (2 ^ r)
      else
        2 * magicPairSum (2 ^ r) - halfSquarePlusOne (2 ^ r) := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hH := franklinSquare_horizontal_pair (four_dvd_two_pow hr) (pow_pos (by decide) r) i j
  have hNot : ¬ (j.val < 2 ^ r / 4 ∨ 3 * 2 ^ r / 4 ≤ j.val) := by omega
  simp only [hNot, iff_false] at hH
  rw [hH]
  by_cases hEv : Even i.val <;> simp [hEv]

end Lemma2_1

end Papers.arxiv_2108_08915
