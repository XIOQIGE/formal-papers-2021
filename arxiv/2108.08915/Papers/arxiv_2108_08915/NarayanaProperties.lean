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

public import Papers.arxiv_2108_08915.NarayanaConstruction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Structural Properties of Narayana Squares (Section 3)

This module formalizes Lemma 3.1, Corollary 3.1, Proposition 3.1, and Lemma 3.2 of Maya Mohsin
Ahmed, *Namaste Franklin, from the magic squares of Narayana Pandita*, `arXiv:2108.08915v1`,
proved under standard Lean axioms.

## Main declarations

- Lemma 3.1 (``): `narayanaSquare_add_succ_row_top`,
  `narayanaSquare_add_succ_row_bottom` (repaired bottom-half offset),
  `narayanaSquare_add_succ_row_mid`, `narayanaSquare_add_succ_row_wrap`,
  `narayanaSquare_add_halfRow_left`, `narayanaSquare_add_halfRow_right`,
  `narayanaSquare_add_halfCol_top`, `narayanaSquare_add_halfCol_bottom` (repaired mirror),
  `narayanaSquare_add_rev_row`, `narayanaSquare_add_rev_col` (repaired second-quarter sign).
- Corollary 3.1 (``): `narayanaSquare_leftHalfRowSum`,
  `narayanaSquare_rightHalfRowSum`, `narayanaSquare_topHalfColSum`,
  `narayanaSquare_bottomHalfColSum`.
- Proposition 3.1: `narayanaSquare_subSquare2x2Sum`, `narayanaSquare_rowSum`,
  `narayanaSquare_colSum`, `narayanaSquare_leftPandiagSum`, `narayanaSquare_rightPandiagSum`,
  `narayanaSquare_isNarayanaSquare`, `narayanaSquareAlgo1_isNarayanaSquare`.
- Lemma 3.2: `narayanaSquare_leftBendDiagSum`, `narayanaSquare_rightBendDiagSum`,
  `narayanaSquare_topBendDiagSum`, `narayanaSquare_bottomBendDiagSum`.

## Source correspondence

- `franklinconstruct.tex` (`arXiv:2108.08915v1`), Section 3
  (``): Lemma 3.1 (``), Corollary 3.1
  (``), Proposition 3.1, and Lemma 3.2.

## Formalization Notes

1. **Lemma 3.1, Part 1 (``)**: For the bottom half
   `n / 2 < I < n`, the source prints `N ± 2I`; the construction gives `N ± 2(I - n / 2)`
   (`0`-indexed `N ± 2 * ((i.val : ℤ) - (n / 2 : ℤ) + 1)`).
2. **Lemma 3.1, Part 2 (``)**: For the right half `n / 2 < J ≤ n` the source
   prints `a_{i, j} + a_{i, n + 1 - j}`, pairing across the full square; pairing within the right
   half requires reflection `3n / 2 + 1 - j` (`0`-indexed `n + n / 2 - 1 - j.val`).
3. **Lemma 3.1, Part 3 (``)**: For the bottom half `n / 2 < I ≤ n` the
   source repeats the top-half reflection `a_{i, j} + a_{n/2 + 1 - i, j}`; pairing within the
   bottom half requires `3n / 2 + 1 - i` (`0`-indexed `n + n / 2 - 1 - i.val`).
4. **Lemma 3.1, Parts 4–5 (``, ``)**: For the
   second quarter `n / 4 < I ≤ n / 2` and `n / 4 < J ≤ n / 2`, the source defines `m_i` linearly
   over `1 ≤ i ≤ n / 2` and flips signs, which is redundant and yields the wrong sign; keeping
   the `n / 4`-periodic offset `m'_i = n / 2 - 1 - 2 * (i.val - n / 4)` matches the sign flip, or
   equivalently using `m_i = n / 2 - 1 - 2 * i.val` directly reverses parity/sign once.
5. **Corollary 3.1 and Lemma 3.2**: Stated in the source for an arbitrary Narayana square, whereas
   both hold for the constructed family `narayanaSquare n` (and `newNarayana8`) and fail for the
   transposed Narayana square `narayanaTranspose8` in `Papers/arxiv_2108_08915/Examples.lean`.
-/

public section

namespace Papers.arxiv_2108_08915

/-! ### Helper Lemmas for Parity and Paired Finset Sums -/

private lemma even_add_self_sub_iff {m x : ℕ} (hm : 2 ∣ m) (hx : x < m) :
    Even (m - 1 - x) ↔ ¬ Even x := by
  rcases hm with ⟨q, rfl⟩; refine ⟨fun ⟨r, hr⟩ ⟨s, hs⟩ ↦ by omega, fun hne ↦ ?_⟩
  rcases Nat.even_or_odd x with he | ⟨r, hr⟩; · exact absurd he hne
  exact ⟨q - 1 - r, by omega⟩

private lemma even_mod_two_mul {q x : ℕ} : Even (x % (2 * q)) ↔ Even x := by
  conv_rhs => rw [← Nat.mod_add_div x (2 * q),
    show 2 * q * (x / (2 * q)) = 2 * (q * (x / (2 * q))) by ring]
  rw [Nat.even_add]; have hev : Even (2 * (q * (x / (2 * q)))) := even_two_mul _
  exact ⟨fun h ↦ ⟨fun _ ↦ hev, fun _ ↦ h⟩, fun h ↦ h.mpr hev⟩

private lemma even_fin_add_iff {n : ℕ} [NeZero n] (hn : 2 ∣ n) (a b : Fin n) :
    Even (a + b).val ↔ Even (a.val + b.val) := by
  rcases hn with ⟨q, rfl⟩; rw [Fin.val_add]; exact even_mod_two_mul

private lemma even_fin_sub_iff {n : ℕ} [NeZero n] (hn : 2 ∣ n) (a b : Fin n) :
    Even (a - b).val ↔ Even (a.val + b.val) := by
  rcases hn with ⟨q, rfl⟩; have hb := b.isLt; rw [Fin.sub_def]; dsimp only
  rw [even_mod_two_mul, Nat.add_comm (2 * q - b.val) a.val, Nat.even_add, Nat.even_add]
  have hevd : Even (2 * q - b.val + b.val) := ⟨q, by omega⟩
  rw [Nat.even_add] at hevd
  simp only [show Even (2 * q - b.val) ↔ Even b.val from ⟨hevd.mp, hevd.mpr⟩]

private lemma sum_fin_half_eq_pairs {q : ℕ} (f : Fin (2 * q) → ℕ) :
    ∑ k : Fin (2 * q), f k = ∑ t : Fin q,
      (f ⟨t.val, by have := t.isLt; omega⟩ + f ⟨2 * q - 1 - t.val, by have := t.isLt; omega⟩) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * q) ↦ k.val < q) f,
    Finset.sum_add_distrib]; congr 1
  · exact (Finset.sum_bij (fun t _ ↦ (⟨t.val, by have := t.isLt; omega⟩ : Fin (2 * q)))
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
      (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
      (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  · exact (Finset.sum_bij (fun t _ ↦ (⟨2 * q - 1 - t.val, by have := t.isLt; omega⟩ : Fin (2 * q)))
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := t.isLt; dsimp; omega⟩)
      (fun a _ b _ hab ↦ Fin.ext (by
        have := a.isLt; have := b.isLt; have := Fin.mk.inj hab; omega))
      (fun k hk ↦ by
        have := (Finset.mem_filter.mp hk).2; have := k.isLt
        exact ⟨⟨2 * q - 1 - k.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ ↦ rfl)).symm

private lemma sum_fin_even_odd_pairs {q : ℕ} (f : Fin (2 * q) → ℤ) :
    ∑ k : Fin (2 * q), f k = ∑ t : Fin q,
      (f ⟨2 * t.val, by have := t.isLt; omega⟩ + f ⟨2 * t.val + 1, by have := t.isLt; omega⟩) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * q) ↦ Even k.val) f,
    Finset.sum_add_distrib]; congr 1
  · exact (Finset.sum_bij (fun t _ ↦ (⟨2 * t.val, by have := t.isLt; omega⟩ : Fin (2 * q)))
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, even_two_mul t.val⟩)
      (fun _ _ _ _ hab ↦ Fin.ext (by have := Fin.mk.inj hab; omega))
      (fun k hk ↦ by
        rcases (Finset.mem_filter.mp hk).2 with ⟨r, hr⟩; have := k.isLt
        exact ⟨⟨r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ ↦ rfl)).symm
  · exact (Finset.sum_bij (fun t _ ↦ (⟨2 * t.val + 1, by have := t.isLt; omega⟩ : Fin (2 * q)))
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; rintro ⟨r, hr⟩; omega⟩)
      (fun _ _ _ _ hab ↦ Fin.ext (by have := Fin.mk.inj hab; omega))
      (fun k hk ↦ by
        rcases Nat.even_or_odd k.val with he | ⟨r, hr⟩
        · exact absurd he (Finset.mem_filter.mp hk).2
        · have := k.isLt; exact ⟨⟨r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ ↦ rfl)).symm

private lemma sum_fin_cast {m m' : ℕ} {α : Type*} [AddCommMonoid α] (h : m = m') (f : Fin m → α) :
    ∑ k : Fin m, f k = ∑ k : Fin m', f (k.cast h.symm) := by subst h; rfl

/-! ### Lemma 3.1: Structural Pair-Sum Identities -/

private lemma narayanaSquare_add_succ_row_expand {m : ℕ} [NeZero (2 * m)] (i j : Fin (2 * m)) :
    (narayanaSquare (2 * m) i j : ℤ) + narayanaSquare (2 * m) (i + 1) j =
      (((if i.val < m then
          if Even j.val then m - i.val else m + 1 + i.val
        else
          if Even j.val then i.val + 1 else 2 * m - i.val) +
        (if (i + 1).val < m then
          if Even j.val then m - (i + 1).val else m + 1 + (i + 1).val
        else
          if Even j.val then (i + 1).val + 1 else 2 * m - (i + 1).val) +
        (2 * m - 1) * (2 * m) : ℕ) : ℤ) := by
  have hflip := narayanaFlippedChadaka_add_succ_row ⟨m, rfl⟩ i j
  have hsum : narayanaSquare (2 * m) i j + narayanaSquare (2 * m) (i + 1) j =
      (narayanaChadya (2 * m) i j + narayanaChadya (2 * m) (i + 1) j) + (2 * m - 1) * (2 * m) := by
    rw [narayanaSquare_apply, narayanaSquare_apply]; linarith
  rw [← Nat.cast_add, hsum, narayanaChadya_apply, narayanaChadya_apply,
    Nat.mul_div_right m (by decide)]

/-- Lemma 3.1(1a): Adjacent rows in the top half (`i.val + 1 < n / 2`) add to
`N - 2 * (i.val + 1)` when `Even j.val` and `N + 2 * (i.val + 1)` otherwise. -/
theorem narayanaSquare_add_succ_row_top {n : ℕ} [NeZero n] (hn : 2 ∣ n) (i j : Fin n)
    (hi : i.val + 1 < n / 2) :
    (narayanaSquare n i j : ℤ) + narayanaSquare n (i + 1) j =
      if Even j.val then (magicPairSum n : ℤ) - 2 * (i.val + 1 : ℤ)
      else (magicPairSum n : ℤ) + 2 * (i.val + 1 : ℤ) := by
  rcases hn with ⟨m, rfl⟩; rw [Nat.mul_div_right m (by decide)] at hi
  have hsucc : (i + 1).val = i.val + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [narayanaSquare_add_succ_row_expand, magicPairSum_def]
  simp only [hsucc, show i.val < m by omega, hi, ↓reduceIte]
  by_cases hj : Even j.val <;> simp only [hj, ↓reduceIte] <;>
    (zify [show 1 ≤ 2 * m by omega, show i.val ≤ m by omega, show i.val + 1 ≤ m by omega]; ring)

/-- Lemma 3.1(1b) (repaired): Adjacent rows in the bottom half (`n / 2 ≤ i.val ∧ i.val + 1 < n`)
add to `N + 2 * (i.val - n / 2 + 1)` when `Even j.val` and `N - 2 * (i.val - n / 2 + 1)`
otherwise. -/
theorem narayanaSquare_add_succ_row_bottom {n : ℕ} [NeZero n] (hn : 2 ∣ n) (i j : Fin n)
    (hi1 : n / 2 ≤ i.val) (hi2 : i.val + 1 < n) :
    (narayanaSquare n i j : ℤ) + narayanaSquare n (i + 1) j =
      if Even j.val then (magicPairSum n : ℤ) + 2 * ((i.val - n / 2 : ℤ) + 1)
      else (magicPairSum n : ℤ) - 2 * ((i.val - n / 2 : ℤ) + 1) := by
  rcases hn with ⟨m, rfl⟩; have hhalf : 2 * m / 2 = m := Nat.mul_div_right m (by decide)
  rw [hhalf] at hi1
  have hsucc : (i + 1).val = i.val + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hi2]
  rw [narayanaSquare_add_succ_row_expand, show ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) by
    exact_mod_cast hhalf, magicPairSum_def]
  simp only [hsucc, show ¬ i.val < m by omega, show ¬ i.val + 1 < m by omega, ↓reduceIte]
  by_cases hj : Even j.val <;> simp only [hj, ↓reduceIte] <;>
    (zify [show 1 ≤ 2 * m by omega, show i.val ≤ 2 * m by omega, show i.val + 1 ≤ 2 * m by omega]
     ring)

/-- Lemma 3.1(1c): The middle seam pair (`i.val = n / 2 - 1` and `n / 2`) adds to
`N - (n / 2 - 1)` when `Even j.val` and `N + (n / 2 - 1)` otherwise. -/
theorem narayanaSquare_add_succ_row_mid {n : ℕ} [NeZero n] (hn : 2 ∣ n) (i j : Fin n)
    (hi : i.val = n / 2 - 1) :
    (narayanaSquare n i j : ℤ) + narayanaSquare n (i + 1) j =
      if Even j.val then (magicPairSum n : ℤ) - ((n / 2 : ℤ) - 1)
      else (magicPairSum n : ℤ) + ((n / 2 : ℤ) - 1) := by
  rcases hn with ⟨m, rfl⟩; have hm0 : 0 < m := by have := i.isLt; omega
  have hhalf : 2 * m / 2 = m := Nat.mul_div_right m (by decide)
  rw [hhalf] at hi
  have hsucc : (i + 1).val = m := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]; omega
  rw [narayanaSquare_add_succ_row_expand, show ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) by
    exact_mod_cast hhalf, magicPairSum_def]
  simp only [hsucc, hi, show m - 1 < m by omega, lt_irrefl, ↓reduceIte]
  by_cases hj : Even j.val <;> simp only [hj, ↓reduceIte] <;>
    (zify [show 1 ≤ 2 * m by omega, show 1 ≤ m by omega, show m - 1 ≤ m by omega,
       show m ≤ 2 * m by omega]; ring)

/-- Lemma 3.1(1d): The wrap-around seam pair (`i.val = n - 1` and `0`) adds to
`N + (n / 2 - 1)` when `Even j.val` and `N - (n / 2 - 1)` otherwise. -/
theorem narayanaSquare_add_succ_row_wrap {n : ℕ} [NeZero n] (hn : 2 ∣ n) (i j : Fin n)
    (hi : i.val = n - 1) :
    (narayanaSquare n i j : ℤ) + narayanaSquare n (i + 1) j =
      if Even j.val then (magicPairSum n : ℤ) + ((n / 2 : ℤ) - 1)
      else (magicPairSum n : ℤ) - ((n / 2 : ℤ) - 1) := by
  rcases hn with ⟨m, rfl⟩; have hm0 : 0 < m := by have := i.isLt; omega
  have hhalf : 2 * m / 2 = m := Nat.mul_div_right m (by decide)
  have hsucc : (i + 1).val = 0 := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, show i.val + 1 = 2 * m by omega, Nat.mod_self]
  rw [narayanaSquare_add_succ_row_expand, show ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) by
    exact_mod_cast hhalf, magicPairSum_def]
  simp only [hsucc, hi, show ¬ 2 * m - 1 < m by omega, hm0, Nat.sub_zero, ↓reduceIte]
  by_cases hj : Even j.val <;> simp only [hj, ↓reduceIte] <;>
    (zify [show 1 ≤ 2 * m by omega, show 2 * m - 1 ≤ 2 * m by omega]; ring)

private lemma narayanaSquare_pair_col_eq {k : ℕ} (i j₁ j₂ : Fin (4 * k))
    (hpar : Even j₂.val ↔ ¬ Even j₁.val) :
    narayanaSquare (4 * k) i j₁ + narayanaSquare (4 * k) i j₂ =
      4 * k + 1 + (narayanaFlippedChadaka (4 * k) i j₁ + narayanaFlippedChadaka (4 * k) i j₂) := by
  have hi := i.isLt
  have hc : narayanaChadya (4 * k) i j₁ + narayanaChadya (4 * k) i j₂ = 4 * k + 1 := by
    rw [narayanaChadya_apply, narayanaChadya_apply, show 4 * k / 2 = 2 * k by omega]
    simp only [hpar]; split_ifs <;> omega
  rw [narayanaSquare_apply, narayanaSquare_apply]; linarith

private lemma narayanaSquare_pair_row_eq {k : ℕ} (i₁ i₂ j : Fin (4 * k))
    (hpar : Even i₂.val ↔ ¬ Even i₁.val) :
    narayanaSquare (4 * k) i₁ j + narayanaSquare (4 * k) i₂ j =
      (narayanaChadya (4 * k) i₁ j + narayanaChadya (4 * k) i₂ j) + (4 * k - 1) * (4 * k) := by
  have hn2 : 2 ∣ 4 * k := ⟨2 * k, by ring⟩; have hj := j.isLt
  have hf : narayanaFlippedChadaka (4 * k) i₁ j + narayanaFlippedChadaka (4 * k) i₂ j =
      (4 * k - 1) * (4 * k) := by
    rw [narayanaFlippedChadaka_eq_of_even hn2, narayanaFlippedChadaka_eq_of_even hn2,
      show 4 * k / 2 = 2 * k by omega]
    simp only [hpar]
    by_cases hjlt : j.val < 2 * k <;> by_cases hi : Even i₁.val <;>
      simp only [hjlt, hi, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
      (zify [show 1 ≤ 4 * k by omega, show j.val ≤ 4 * k - 1 by omega,
         show j.val - 2 * k ≤ 4 * k - 1 by omega]; ring)
  rw [narayanaSquare_apply, narayanaSquare_apply]; linarith

private lemma even_three_half_sub_iff {k x : ℕ} (hx1 : 2 * k ≤ x) (hx2 : x < 4 * k) :
    Even (4 * k + 2 * k - 1 - x) ↔ ¬ Even x := by
  obtain ⟨m, hm⟩ : ∃ m, x = 2 * k + m := ⟨x - 2 * k, by omega⟩
  rw [hm, show 4 * k + 2 * k - 1 - (2 * k + m) = 2 * k + (2 * k - 1 - m) by omega,
    Nat.even_add, Nat.even_add]
  have hev : Even (2 * k) := even_two_mul k
  have hp := even_add_self_sub_iff ⟨k, rfl⟩ (show m < 2 * k by omega); tauto

private lemma halfRow_rhs_sub (k : ℕ) :
    2 * magicPairSum (4 * k) - halfSquarePlusOne (4 * k) = 24 * k ^ 2 + 1 ∧
      halfSquarePlusOne (4 * k) = 8 * k ^ 2 + 1 := by
  have hsq : (4 * k) ^ 2 / 2 = 8 * k ^ 2 := by
    rw [show (4 * k) ^ 2 = 2 * (8 * k ^ 2) by ring, Nat.mul_div_right _ (by decide)]
  rw [magicPairSum_def, halfSquarePlusOne_def, hsq]
  exact ⟨Nat.sub_eq_of_eq_add (by ring), rfl⟩

/-- Lemma 3.1(2a): Equidistant entries in the left half-row (`j.val < n / 2` and
`n / 2 - 1 - j.val`) add to `2 * N - m` when `Even i.val` and `m` otherwise. -/
theorem narayanaSquare_add_halfRow_left {n : ℕ} (hn : 4 ∣ n) (i j : Fin n) (hj : j.val < n / 2) :
    narayanaSquare n i j + narayanaSquare n i ⟨n / 2 - 1 - j.val, by have := j.isLt; omega⟩ =
      if Even i.val then 2 * magicPairSum n - halfSquarePlusOne n else halfSquarePlusOne n := by
  have hn2 : 2 ∣ n := dvd_trans ⟨2, rfl⟩ hn; rcases hn with ⟨k, rfl⟩
  have hhalf : 4 * k / 2 = 2 * k := by omega
  rw [hhalf] at hj; let j' : Fin (4 * k) := ⟨4 * k / 2 - 1 - j.val, by omega⟩
  change narayanaSquare (4 * k) i j + narayanaSquare (4 * k) i j' = _
  rw [narayanaSquare_pair_col_eq i j j' (by
      dsimp [j']; rw [hhalf]; exact even_add_self_sub_iff ⟨k, rfl⟩ hj),
    narayanaFlippedChadaka_eq_of_even hn2, narayanaFlippedChadaka_eq_of_even hn2,
    (halfRow_rhs_sub k).1, (halfRow_rhs_sub k).2, hhalf]
  simp only [hj, show j'.val < 2 * k by dsimp [j']; omega, ↓reduceIte]; dsimp [j']; rw [hhalf]
  by_cases hi : Even i.val <;> simp only [hi, ↓reduceIte] <;>
    (zify [show j.val ≤ 4 * k - 1 by omega, show 2 * k - 1 - j.val ≤ 4 * k - 1 by omega,
       show j.val ≤ 2 * k - 1 by omega, show 1 ≤ 2 * k by omega, show 1 ≤ 4 * k by omega]; ring)

/-- Lemma 3.1(2b): Equidistant entries in the right half-row (`n / 2 ≤ j.val` and
`n + n / 2 - 1 - j.val`) add to `m` when `Even i.val` and `2 * N - m` otherwise. -/
theorem narayanaSquare_add_halfRow_right {n : ℕ} (hn : 4 ∣ n) (i j : Fin n) (hj : n / 2 ≤ j.val) :
    narayanaSquare n i j + narayanaSquare n i ⟨n + n / 2 - 1 - j.val, by have := j.isLt; omega⟩ =
      if Even i.val then halfSquarePlusOne n else 2 * magicPairSum n - halfSquarePlusOne n := by
  have hn2 : 2 ∣ n := dvd_trans ⟨2, rfl⟩ hn; rcases hn with ⟨k, rfl⟩
  have hjlt := j.isLt; have hhalf : 4 * k / 2 = 2 * k := by omega
  rw [hhalf] at hj; let j' : Fin (4 * k) := ⟨4 * k + 4 * k / 2 - 1 - j.val, by omega⟩
  change narayanaSquare (4 * k) i j + narayanaSquare (4 * k) i j' = _
  rw [narayanaSquare_pair_col_eq i j j' (by
      dsimp [j']; rw [hhalf]; exact even_three_half_sub_iff hj hjlt),
    narayanaFlippedChadaka_eq_of_even hn2, narayanaFlippedChadaka_eq_of_even hn2,
    (halfRow_rhs_sub k).1, (halfRow_rhs_sub k).2, hhalf]
  simp only [show ¬ j.val < 2 * k by omega, show ¬ j'.val < 2 * k by dsimp [j']; omega, ↓reduceIte]
  dsimp [j']; rw [hhalf]
  by_cases hi : Even i.val <;> simp only [hi, ↓reduceIte] <;>
    (zify [show 1 ≤ 4 * k by omega, show 2 * k ≤ j.val by omega,
       show 2 * k ≤ 4 * k + 2 * k - 1 - j.val by omega, show j.val ≤ 4 * k + 2 * k - 1 by omega,
       show 1 ≤ 4 * k + 2 * k by omega, show j.val - 2 * k ≤ 4 * k - 1 by omega,
       show 4 * k + 2 * k - 1 - j.val - 2 * k ≤ 4 * k - 1 by omega]; ring)

/-- Lemma 3.1(3a): Equidistant entries in the top half-column (`i.val < n / 2` and
`n / 2 - 1 - i.val`) add to `N - n / 2` when `Even j.val` and `N + n / 2` otherwise. -/
theorem narayanaSquare_add_halfCol_top {n : ℕ} (hn : 4 ∣ n) (i j : Fin n) (hi : i.val < n / 2) :
    (narayanaSquare n i j : ℤ) + narayanaSquare n ⟨n / 2 - 1 - i.val, by have := i.isLt; omega⟩ j =
      if Even j.val then (magicPairSum n : ℤ) - (n / 2 : ℤ)
      else (magicPairSum n : ℤ) + (n / 2 : ℤ) := by
  rcases hn with ⟨k, rfl⟩; have hhalf : 4 * k / 2 = 2 * k := by omega
  rw [hhalf] at hi; let i' : Fin (4 * k) := ⟨4 * k / 2 - 1 - i.val, by omega⟩
  change (narayanaSquare (4 * k) i j : ℤ) + narayanaSquare (4 * k) i' j = _
  rw [← Nat.cast_add, narayanaSquare_pair_row_eq i i' j (by
      dsimp [i']; rw [hhalf]; exact even_add_self_sub_iff ⟨k, rfl⟩ hi), narayanaChadya_apply,
    narayanaChadya_apply, hhalf, show ((4 * k : ℕ) : ℤ) / 2 = 2 * (k : ℤ) by push_cast; omega,
    magicPairSum_def]
  simp only [hi, show i'.val < 2 * k by dsimp [i']; omega, ↓reduceIte]; dsimp [i']; rw [hhalf]
  by_cases hj : Even j.val <;> simp only [hj, ↓reduceIte] <;>
    (zify [show 1 ≤ 4 * k by omega, show 1 ≤ 2 * k by omega, show i.val ≤ 2 * k - 1 by omega,
       show i.val ≤ 2 * k by omega, show 2 * k - 1 - i.val ≤ 2 * k by omega]; ring)

/-- Lemma 3.1(3b) (repaired): Equidistant entries in the bottom half-column
(`n / 2 ≤ i.val` and `n + n / 2 - 1 - i.val`) add to `N + n / 2` when `Even j.val` and
`N - n / 2` otherwise. -/
theorem narayanaSquare_add_halfCol_bottom {n : ℕ} (hn : 4 ∣ n) (i j : Fin n) (hi : n / 2 ≤ i.val) :
    (narayanaSquare n i j : ℤ) +
      narayanaSquare n ⟨n + n / 2 - 1 - i.val, by have := i.isLt; omega⟩ j =
      if Even j.val then (magicPairSum n : ℤ) + (n / 2 : ℤ)
      else (magicPairSum n : ℤ) - (n / 2 : ℤ) := by
  rcases hn with ⟨k, rfl⟩; have hilt := i.isLt; have hhalf : 4 * k / 2 = 2 * k := by omega
  rw [hhalf] at hi; let i' : Fin (4 * k) := ⟨4 * k + 4 * k / 2 - 1 - i.val, by omega⟩
  change (narayanaSquare (4 * k) i j : ℤ) + narayanaSquare (4 * k) i' j = _
  rw [← Nat.cast_add, narayanaSquare_pair_row_eq i i' j (by
      dsimp [i']; rw [hhalf]; exact even_three_half_sub_iff hi hilt), narayanaChadya_apply,
    narayanaChadya_apply, hhalf, show ((4 * k : ℕ) : ℤ) / 2 = 2 * (k : ℤ) by push_cast; omega,
    magicPairSum_def]
  simp only [show ¬ i.val < 2 * k by omega, show ¬ i'.val < 2 * k by dsimp [i']; omega, ↓reduceIte]
  dsimp [i']; rw [hhalf]
  by_cases hj : Even j.val <;> simp only [hj, ↓reduceIte] <;>
    (zify [show 1 ≤ 4 * k by omega, show 1 ≤ 4 * k + 2 * k by omega,
       show i.val ≤ 4 * k + 2 * k - 1 by omega, show i.val ≤ 4 * k by omega,
       show 4 * k + 2 * k - 1 - i.val ≤ 4 * k by omega]; ring)

/-- Lemma 3.1(4): Equidistant entries across the horizontal axis (`i` and `Fin.rev i`, for
`i.val < n / 2`) add to `N + m_i` when `Even j.val` and `N - m_i` otherwise, where
`m_i = n / 2 - 1 - 2 * i.val`. -/
theorem narayanaSquare_add_rev_row {n : ℕ} (hn : 2 ∣ n) (i j : Fin n) (hi : i.val < n / 2) :
    let m_i : ℤ := (n / 2 : ℤ) - 1 - 2 * (i.val : ℤ)
    (narayanaSquare n i j : ℤ) + narayanaSquare n (Fin.rev i) j =
      if Even j.val then (magicPairSum n : ℤ) + m_i else (magicPairSum n : ℤ) - m_i := by
  dsimp only; have hflip := narayanaFlippedChadaka_add_rev_row hn i j
  have hsum : narayanaSquare n i j + narayanaSquare n (Fin.rev i) j =
      (narayanaChadya n i j + narayanaChadya n (Fin.rev i) j) + (n - 1) * n := by
    rw [narayanaSquare_apply, narayanaSquare_apply]; linarith
  rcases hn with ⟨m, rfl⟩; have hhalf : 2 * m / 2 = m := Nat.mul_div_right m (by decide)
  rw [hhalf] at hi; rw [← Nat.cast_add, hsum, narayanaChadya_apply, narayanaChadya_apply, hhalf,
    show ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) by exact_mod_cast hhalf, magicPairSum_def]
  simp only [Fin.val_rev, hi, show ¬ 2 * m - (i.val + 1) < m by omega, ↓reduceIte]
  by_cases hj : Even j.val <;> simp only [hj, ↓reduceIte] <;>
    (zify [show 1 ≤ 2 * m by omega, show i.val ≤ m by omega, show i.val + 1 ≤ 2 * m by omega,
       show 2 * m - (i.val + 1) ≤ 2 * m by omega]; ring)

/-- Lemma 3.1(5): Equidistant entries across the vertical axis (`j` and `Fin.rev j`, for
`j.val < n / 2`) add to `N + m_j * n` when `Even i.val` and `N - m_j * n` otherwise, where
`m_j = n / 2 - 1 - 2 * j.val`. -/
theorem narayanaSquare_add_rev_col {n : ℕ} (hn : 2 ∣ n) (i j : Fin n) (hj : j.val < n / 2) :
    let m_j : ℤ := (n / 2 : ℤ) - 1 - 2 * (j.val : ℤ)
    (narayanaSquare n i j : ℤ) + narayanaSquare n i (Fin.rev j) =
      if Even i.val then (magicPairSum n : ℤ) + m_j * (n : ℤ)
      else (magicPairSum n : ℤ) - m_j * (n : ℤ) := by
  dsimp only; have hchad := narayanaChadya_add_rev_col hn i j
  have hsum : narayanaSquare n i j + narayanaSquare n i (Fin.rev j) =
      (n + 1) + (narayanaFlippedChadaka n i j + narayanaFlippedChadaka n i (Fin.rev j)) := by
    rw [narayanaSquare_apply, narayanaSquare_apply]; linarith
  have hn2 : 2 ∣ n := hn; rcases hn with ⟨m, rfl⟩
  have hhalf : 2 * m / 2 = m := Nat.mul_div_right m (by decide)
  rw [hhalf] at hj; rw [← Nat.cast_add, hsum, narayanaFlippedChadaka_eq_of_even hn2,
    narayanaFlippedChadaka_eq_of_even hn2, hhalf,
    show ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) by exact_mod_cast hhalf, magicPairSum_def]
  simp only [Fin.val_rev, hj, show ¬ 2 * m - (j.val + 1) < m by omega, ↓reduceIte]
  by_cases hi : Even i.val <;> simp only [hi, ↓reduceIte] <;>
    (zify [show 1 ≤ 2 * m by omega, show j.val ≤ 2 * m - 1 by omega,
       show j.val + 1 ≤ 2 * m by omega, show m ≤ 2 * m - (j.val + 1) by omega,
       show 2 * m - (j.val + 1) - m ≤ 2 * m - 1 by omega]; ring)

/-! ### Corollary 3.1: Half-Row and Half-Column Sums -/

private lemma four_mul_halfSquarePlusOne_le {k : ℕ} :
    k * halfSquarePlusOne (4 * k) ≤ magicSum (4 * k) := by
  rw [(halfRow_rhs_sub k).2, magicSum_def, show 4 * k / 2 = 2 * k by omega]; nlinarith

private lemma four_mul_sub_halfSquarePlusOne (k : ℕ) :
    k * (2 * magicPairSum (4 * k) - halfSquarePlusOne (4 * k)) =
      magicSum (4 * k) - k * halfSquarePlusOne (4 * k) := by
  rw [Nat.mul_sub_left_distrib]; congr 1
  rw [magicSum_def, magicPairSum_def, show 4 * k / 2 = 2 * k by omega]; ring

private lemma sum_half_pairs_const_nat {k : ℕ} (f : Fin (4 * k / 2) → ℕ) (c : ℕ)
    (hc : ∀ t : Fin k, f ⟨t.val, by have := t.isLt; omega⟩ +
      f ⟨2 * k - 1 - t.val, by have := t.isLt; omega⟩ = c) :
    ∑ x : Fin (4 * k / 2), f x = k * c := by
  rw [sum_fin_cast (show 4 * k / 2 = 2 * k by omega), sum_fin_half_eq_pairs]
  simp_rw [show ∀ x : Fin (2 * k), x.cast (show 2 * k = 4 * k / 2 by omega) =
    ⟨x.val, by have := x.isLt; omega⟩ from fun _ ↦ rfl, hc, Finset.sum_const, Finset.card_fin,
    smul_eq_mul]

private lemma sum_half_pairs_const_int {k : ℕ} (f : Fin (4 * k / 2) → ℕ) (c : ℤ)
    (hc : ∀ t : Fin k, (f ⟨t.val, by have := t.isLt; omega⟩ : ℤ) +
      f ⟨2 * k - 1 - t.val, by have := t.isLt; omega⟩ = c) :
    ((∑ x : Fin (4 * k / 2), f x : ℕ) : ℤ) = (k : ℤ) * c := by
  rw [sum_fin_cast (show 4 * k / 2 = 2 * k by omega), sum_fin_half_eq_pairs]; push_cast
  simp_rw [show ∀ x : Fin (2 * k), x.cast (show 2 * k = 4 * k / 2 by omega) =
    ⟨x.val, by have := x.isLt; omega⟩ from fun _ ↦ rfl, hc, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

/-- Corollary 3.1(1a): Left half-row sums of `narayanaSquare n` equal `M - (n / 4) * m` when
`Even i.val` and `(n / 4) * m` otherwise. -/
theorem narayanaSquare_leftHalfRowSum {n : ℕ} (hn : 4 ∣ n) (i : Fin n) :
    leftHalfRowSum (narayanaSquare n) i =
      if Even i.val then magicSum n - (n / 4) * halfSquarePlusOne n
      else (n / 4) * halfSquarePlusOne n := by
  rcases hn with ⟨k, rfl⟩
  rw [leftHalfRowSum_eq_sum_fin, sum_half_pairs_const_nat _ _ fun t ↦ by
    simpa [show 4 * k / 2 = 2 * k by omega] using narayanaSquare_add_halfRow_left ⟨k, rfl⟩ i
      ⟨t.val, by have := t.isLt; omega⟩ (by dsimp; have := t.isLt; omega),
    show 4 * k / 4 = k by omega]
  by_cases hi : Even i.val <;> simp only [hi, ↓reduceIte, four_mul_sub_halfSquarePlusOne]

/-- Corollary 3.1(1b): Right half-row sums of `narayanaSquare n` equal `(n / 4) * m` when
`Even i.val` and `M - (n / 4) * m` otherwise. -/
theorem narayanaSquare_rightHalfRowSum {n : ℕ} (hn : 4 ∣ n) (i : Fin n) :
    rightHalfRowSum (narayanaSquare n) i =
      if Even i.val then (n / 4) * halfSquarePlusOne n
      else magicSum n - (n / 4) * halfSquarePlusOne n := by
  rcases hn with ⟨k, rfl⟩
  rw [rightHalfRowSum_eq_sum_fin ⟨2 * k, by ring⟩, sum_half_pairs_const_nat _ _ fun t ↦ by
    have h := narayanaSquare_add_halfRow_right ⟨k, rfl⟩ i
      ⟨4 * k / 2 + t.val, by have := t.isLt; omega⟩ (by dsimp; omega)
    rwa [show (⟨4 * k + 4 * k / 2 - 1 - (4 * k / 2 + t.val), by have := t.isLt; omega⟩ :
        Fin (4 * k)) = ⟨4 * k / 2 + (2 * k - 1 - t.val), by have := t.isLt; omega⟩ from
      Fin.ext (by dsimp; have := t.isLt; omega)] at h,
    show 4 * k / 4 = k by omega]
  by_cases hi : Even i.val <;> simp only [hi, ↓reduceIte, four_mul_sub_halfSquarePlusOne]

private lemma half_col_sum_arith {k : ℕ} (b : Bool) :
    (k : ℤ) * (if b then (magicPairSum (4 * k) : ℤ) - ((4 * k : ℕ) / 2 : ℤ)
               else (magicPairSum (4 * k) : ℤ) + ((4 * k : ℕ) / 2 : ℤ)) =
      if b then ((magicSum (4 * k) : ℤ) / 2) - (((4 * k : ℕ) : ℤ) ^ 2 / 8)
      else ((magicSum (4 * k) : ℤ) / 2) + (((4 * k : ℕ) : ℤ) ^ 2 / 8) := by
  have h3z : ((4 * k : ℕ) : ℤ) ^ 2 / 8 = 2 * (k : ℤ) ^ 2 := by
    rw [show ((4 * k : ℕ) : ℤ) ^ 2 = (2 * (k : ℤ) ^ 2) * 8 by push_cast; ring,
      Int.mul_ediv_cancel _ (by decide)]
  have h4z : (magicSum (4 * k) : ℤ) / 2 = (k : ℤ) * (magicPairSum (4 * k) : ℤ) := by
    rcases magicSum_div_two_of_four_dvd ⟨k, rfl⟩ with ⟨_, hdiv2⟩
    rw [show 4 * k / 4 = k by omega] at hdiv2; exact_mod_cast hdiv2
  rw [show ((4 * k : ℕ) : ℤ) / 2 = 2 * (k : ℤ) by push_cast; omega, h3z, h4z]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-- Corollary 3.1(2a): Top half-column sums of `narayanaSquare n` equal `M / 2 - n ^ 2 / 8` when
`Even j.val` and `M / 2 + n ^ 2 / 8` otherwise. -/
theorem narayanaSquare_topHalfColSum {n : ℕ} (hn : 4 ∣ n) (j : Fin n) :
    (topHalfColSum (narayanaSquare n) j : ℤ) =
      if Even j.val then (magicSum n / 2 : ℤ) - (n ^ 2 / 8 : ℤ)
      else (magicSum n / 2 : ℤ) + (n ^ 2 / 8 : ℤ) := by
  rcases hn with ⟨k, rfl⟩
  rw [topHalfColSum_eq_sum_fin, sum_half_pairs_const_int _ _ fun t ↦ by
    have h := narayanaSquare_add_halfCol_top ⟨k, rfl⟩
      ⟨t.val, by have := t.isLt; omega⟩ j (by dsimp; have := t.isLt; omega)
    rwa [show (⟨4 * k / 2 - 1 - t.val, by have := t.isLt; omega⟩ : Fin (4 * k)) =
      ⟨2 * k - 1 - t.val, by have := t.isLt; omega⟩ from Fin.ext (by dsimp; omega)] at h]
  by_cases hj : Even j.val <;>
    [simpa [hj] using half_col_sum_arith (k := k) true;
     simpa [hj] using half_col_sum_arith (k := k) false]

/-- Corollary 3.1(2b): Bottom half-column sums of `narayanaSquare n` equal `M / 2 + n ^ 2 / 8`
when `Even j.val` and `M / 2 - n ^ 2 / 8` otherwise. -/
theorem narayanaSquare_bottomHalfColSum {n : ℕ} (hn : 4 ∣ n) (j : Fin n) :
    (bottomHalfColSum (narayanaSquare n) j : ℤ) =
      if Even j.val then (magicSum n / 2 : ℤ) + (n ^ 2 / 8 : ℤ)
      else (magicSum n / 2 : ℤ) - (n ^ 2 / 8 : ℤ) := by
  rcases hn with ⟨k, rfl⟩
  rw [bottomHalfColSum_eq_sum_fin ⟨2 * k, by ring⟩, sum_half_pairs_const_int _ _ fun t ↦ by
    have h := narayanaSquare_add_halfCol_bottom ⟨k, rfl⟩
      ⟨4 * k / 2 + t.val, by have := t.isLt; omega⟩ j (by dsimp; omega)
    rwa [show (⟨4 * k + 4 * k / 2 - 1 - (4 * k / 2 + t.val), by have := t.isLt; omega⟩ :
        Fin (4 * k)) = ⟨4 * k / 2 + (2 * k - 1 - t.val), by have := t.isLt; omega⟩ from
      Fin.ext (by dsimp; have := t.isLt; omega)] at h]
  by_cases hj : Even j.val <;>
    [simpa [hj] using half_col_sum_arith (k := k) false;
     simpa [hj] using half_col_sum_arith (k := k) true]

/-! ### Proposition 3.1: Narayana Square Properties -/

/-- Proposition 3.1(1): Every continuous `2 × 2` sub-square sum of `narayanaSquare n` equals
`2 * magicPairSum n`. -/
theorem narayanaSquare_subSquare2x2Sum {n : ℕ} [NeZero n] (hn : 4 ∣ n) (i j : Fin n) :
    subSquare2x2Sum (narayanaSquare n) i j = 2 * magicPairSum n := by
  have hn2 : 2 ∣ n := dvd_trans ⟨2, rfl⟩ hn
  have hcol : ∃ δ : ℤ, ∀ c : Fin n,
      (narayanaSquare n i c : ℤ) + narayanaSquare n (i + 1) c =
        if Even c.val then (magicPairSum n : ℤ) + δ else (magicPairSum n : ℤ) - δ := by
    have hi := i.isLt
    by_cases htop : i.val + 1 < n / 2
    · refine ⟨-(2 * ((i.val : ℤ) + 1)), fun c ↦ ?_⟩
      rw [narayanaSquare_add_succ_row_top hn2 i c htop]; split_ifs <;> ring
    · by_cases hmid : i.val = n / 2 - 1
      · refine ⟨-((n / 2 : ℤ) - 1), fun c ↦ ?_⟩
        rw [narayanaSquare_add_succ_row_mid hn2 i c hmid]; split_ifs <;> ring
      · by_cases hbot : i.val + 1 < n
        · exact ⟨2 * ((i.val - n / 2 : ℤ) + 1), fun c ↦
            narayanaSquare_add_succ_row_bottom hn2 i c
              (by rcases hn with ⟨k, rfl⟩; omega) hbot⟩
        · exact ⟨(n / 2 : ℤ) - 1, fun c ↦ narayanaSquare_add_succ_row_wrap hn2 i c (by omega)⟩
  rcases hcol with ⟨δ, hcol⟩
  have hpar : Even (j + 1).val ↔ ¬ Even j.val := by
    have hlt1 : 1 < n := by rcases hn with ⟨k, rfl⟩; have := NeZero.pos (4 * k); omega
    rw [even_fin_add_iff hn2 j 1, Fin.val_one', Nat.mod_eq_of_lt hlt1, Nat.even_add_one]
  zify; rw [subSquare2x2Sum_def]; push_cast
  have htot : ((narayanaSquare n i j : ℤ) + narayanaSquare n (i + 1) j) +
      ((narayanaSquare n i (j + 1) : ℤ) + narayanaSquare n (i + 1) (j + 1)) =
      2 * (magicPairSum n : ℤ) := by
    rw [hcol j, hcol (j + 1)]
    by_cases hj : Even j.val <;> simp only [hj, hpar, not_true_eq_false, not_false_eq_true,
      ↓reduceIte] <;> ring
  linarith

/-- Proposition 3.1(2a): Every row sum of `narayanaSquare n` equals `magicSum n`. -/
theorem narayanaSquare_rowSum {n : ℕ} (hn : 4 ∣ n) (i : Fin n) :
    rowSum (narayanaSquare n) i = magicSum n := by
  rw [← leftHalfRowSum_add_rightHalfRowSum, narayanaSquare_leftHalfRowSum hn,
    narayanaSquare_rightHalfRowSum hn]
  rcases hn with ⟨k, rfl⟩; rw [show 4 * k / 4 = k by omega]
  have hle := @four_mul_halfSquarePlusOne_le k
  by_cases hi : Even i.val <;> simp only [hi, ↓reduceIte] <;> omega

/-- Proposition 3.1(2b): Every column sum of `narayanaSquare n` equals `magicSum n`. -/
theorem narayanaSquare_colSum {n : ℕ} (hn : 4 ∣ n) (j : Fin n) :
    colSum (narayanaSquare n) j = magicSum n := by
  rw [← topHalfColSum_add_bottomHalfColSum]; zify
  rw [narayanaSquare_topHalfColSum hn, narayanaSquare_bottomHalfColSum hn]
  rcases (magicSum_div_two_of_four_dvd hn).1 with ⟨m, hm⟩
  have h2mz : 2 * ((magicSum n : ℤ) / 2) = (magicSum n : ℤ) := by
    exact_mod_cast (show 2 * (magicSum n / 2) = magicSum n by omega)
  by_cases hj : Even j.val <;> simp only [hj, ↓reduceIte] <;> linarith

private lemma fin_add_two_mul_val {k : ℕ} [NeZero (4 * k)] (x : Fin (4 * k)) :
    (x + ⟨2 * k, by have := NeZero.pos (4 * k); omega⟩).val =
      if x.val < 2 * k then x.val + 2 * k else x.val - 2 * k := by
  have hx := x.isLt; rw [Fin.val_add]; dsimp only; split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · conv_lhs => rw [show x.val + 2 * k = (x.val - 2 * k) + 1 * (4 * k) by omega]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private lemma even_fin_add_two_mul {k : ℕ} [NeZero (4 * k)] (x : Fin (4 * k)) :
    Even (x + ⟨2 * k, by have := NeZero.pos (4 * k); omega⟩).val ↔ Even x.val := by
  rw [even_fin_add_iff ⟨2 * k, by ring⟩]; dsimp only; rw [Nat.even_add]
  have hev : Even (2 * k) := even_two_mul k
  exact ⟨fun h ↦ h.mpr hev, fun h ↦ ⟨fun _ ↦ hev, fun _ ↦ h⟩⟩

/-- Opposite half-shifted entries of `narayanaSquare n` sum to `magicPairSum n` when `4 ∣ n`. -/
theorem narayanaSquare_add_shift_half {n : ℕ} [NeZero n] (hn : 4 ∣ n) (i j : Fin n) :
    narayanaSquare n i j +
      narayanaSquare n (i + ⟨n / 2, by rcases hn with ⟨k, rfl⟩; have := NeZero.pos (4 * k); omega⟩)
        (j + ⟨n / 2, by rcases hn with ⟨k, rfl⟩; have := NeZero.pos (4 * k); omega⟩) =
      magicPairSum n := by
  have hn2 : 2 ∣ n := dvd_trans ⟨2, rfl⟩ hn; rcases hn with ⟨k, rfl⟩
  have hk0 : 0 < k := by have := NeZero.pos (4 * k); omega
  have hi := i.isLt; have hj := j.isLt; have hhalf : 4 * k / 2 = 2 * k := by omega
  rw [show (⟨4 * k / 2, by have := NeZero.pos (4 * k); omega⟩ : Fin (4 * k)) =
      ⟨2 * k, by have := NeZero.pos (4 * k); omega⟩ from Fin.ext hhalf]
  have hc : narayanaChadya (4 * k) i j +
      narayanaChadya (4 * k) (i + ⟨2 * k, by omega⟩) (j + ⟨2 * k, by omega⟩) = 4 * k + 1 := by
    rw [narayanaChadya_apply, narayanaChadya_apply, hhalf, fin_add_two_mul_val i]
    simp only [even_fin_add_two_mul j]; by_cases hilt : i.val < 2 * k
    · simp only [hilt, show ¬ i.val + 2 * k < 2 * k by omega, ↓reduceIte]; split_ifs <;> omega
    · simp only [hilt, show i.val - 2 * k < 2 * k by omega, ↓reduceIte]; split_ifs <;> omega
  have hf : narayanaFlippedChadaka (4 * k) i j +
      narayanaFlippedChadaka (4 * k) (i + ⟨2 * k, by omega⟩) (j + ⟨2 * k, by omega⟩) =
      (4 * k - 1) * (4 * k) := by
    rw [narayanaFlippedChadaka_eq_of_even hn2, narayanaFlippedChadaka_eq_of_even hn2, hhalf,
      fin_add_two_mul_val j]; simp only [even_fin_add_two_mul i]; by_cases hjlt : j.val < 2 * k
    · simp only [hjlt, show ¬ j.val + 2 * k < 2 * k by omega,
        show j.val + 2 * k - 2 * k = j.val by omega, ↓reduceIte]
      by_cases hie : Even i.val <;> simp only [hie, ↓reduceIte] <;>
        (zify [show 1 ≤ 4 * k by omega, show j.val ≤ 4 * k - 1 by omega]; ring)
    · simp only [hjlt, show j.val - 2 * k < 2 * k by omega, ↓reduceIte]
      by_cases hie : Even i.val <;> simp only [hie, ↓reduceIte] <;>
        (zify [show 1 ≤ 4 * k by omega, show 2 * k ≤ j.val by omega,
          show j.val - 2 * k ≤ 4 * k - 1 by omega]; ring)
  have htot : (4 * k + 1) + (4 * k - 1) * (4 * k) = (4 * k) ^ 2 + 1 := by
    zify [show 1 ≤ 4 * k by omega]; ring
  rw [narayanaSquare_apply, narayanaSquare_apply, magicPairSum_def]; linarith

private lemma sum_pandiag_eq {n : ℕ} [NeZero n] (hn : 4 ∣ n) (col : Fin n → Fin n)
    (hcol : ∀ k : Fin n,
      col (k + ⟨n / 2, by rcases hn with ⟨q, rfl⟩; have := NeZero.pos (4 * q); omega⟩) =
        col k + ⟨n / 2, by rcases hn with ⟨q, rfl⟩; have := NeZero.pos (4 * q); omega⟩) :
    ∑ k : Fin n, narayanaSquare n k (col k) = magicSum n := by
  let h : Fin n := ⟨n / 2, by rcases hn with ⟨q, rfl⟩; have := NeZero.pos (4 * q); omega⟩
  have hshift : ∑ k : Fin n, narayanaSquare n k (col k) =
      ∑ k : Fin n, narayanaSquare n (k + h) (col k + h) :=
    (Equiv.sum_comp (Equiv.addRight h) (fun x ↦ narayanaSquare n x (col x))).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ by dsimp; rw [hcol k])
  have htwice : 2 * ∑ k : Fin n, narayanaSquare n k (col k) = 2 * magicSum n := by
    calc 2 * ∑ k : Fin n, narayanaSquare n k (col k)
        = (∑ k : Fin n, narayanaSquare n k (col k)) +
            ∑ k : Fin n, narayanaSquare n (k + h) (col k + h) := by
          conv_lhs => rw [two_mul]
          congr 1
      _ = ∑ k : Fin n, (narayanaSquare n k (col k) + narayanaSquare n (k + h) (col k + h)) :=
          Finset.sum_add_distrib.symm
      _ = ∑ _k : Fin n, magicPairSum n :=
          Finset.sum_congr rfl fun k _ ↦ narayanaSquare_add_shift_half hn k (col k)
      _ = 2 * magicSum n := by
          simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, magicSum_eq]
          rcases hn with ⟨q, rfl⟩; rw [show 4 * q / 2 = 2 * q by omega]; ring
  omega

/-- Proposition 3.1(3a): Every left pandiagonal sum of `narayanaSquare n` equals `magicSum n`. -/
theorem narayanaSquare_leftPandiagSum {n : ℕ} [NeZero n] (hn : 4 ∣ n) (c : Fin n) :
    leftPandiagSum (narayanaSquare n) c = magicSum n := by
  rw [leftPandiagSum_def]; exact sum_pandiag_eq hn (c + ·) fun k ↦ (add_assoc c k _).symm

/-- Proposition 3.1(3b): Every right pandiagonal sum of `narayanaSquare n` equals `magicSum n`. -/
theorem narayanaSquare_rightPandiagSum {n : ℕ} [NeZero n] (hn : 4 ∣ n) (c : Fin n) :
    rightPandiagSum (narayanaSquare n) c = magicSum n := by
  let h : Fin n := ⟨n / 2, by rcases hn with ⟨q, rfl⟩; have := NeZero.pos (4 * q); omega⟩
  have hneg : -h = h := neg_eq_of_add_eq_zero_left <| Fin.ext <| by
    rw [Fin.val_add, Fin.val_zero]; rcases hn with ⟨q, rfl⟩
    dsimp [h]; rw [show 4 * q / 2 + 4 * q / 2 = 4 * q by omega, Nat.mod_self]
  rw [rightPandiagSum_def]; refine sum_pandiag_eq hn (c - ·) fun k ↦ ?_
  change c - (k + h) = c - k + h; rw [sub_add_eq_sub_sub, sub_eq_add_neg (c - k), hneg]

/-- Proposition 3.1 (Chadya–Chadaka form): For `n = 2 ^ r` (`3 ≤ r`), `narayanaSquare n` is a
Narayana square (`IsNarayanaSquare`). -/
theorem narayanaSquare_isNarayanaSquare {r n : ℕ} [NeZero n] (hr : 3 ≤ r) (hn : n = 2 ^ r) :
    IsNarayanaSquare (narayanaSquare n) := by
  have hn4 : 4 ∣ n := hn ▸ four_dvd_two_pow hr
  exact ⟨⟨r, hr, hn⟩, narayanaSquare_isEntryBijection hr hn, narayanaSquare_rowSum hn4,
    narayanaSquare_colSum hn4,
    fun c ↦ ⟨narayanaSquare_leftPandiagSum hn4 c, narayanaSquare_rightPandiagSum hn4 c⟩,
    narayanaSquare_subSquare2x2Sum hn4⟩

/-- Proposition 3.1 (Algorithm 3.1 form): For `n = 2 ^ r` (`3 ≤ r`), `narayanaSquareAlgo1 n` is
a Narayana square (`IsNarayanaSquare`). -/
theorem narayanaSquareAlgo1_isNarayanaSquare {r n : ℕ} [NeZero n] (hr : 3 ≤ r) (hn : n = 2 ^ r) :
    IsNarayanaSquare (narayanaSquareAlgo1 n) := by
  rw [narayanaSquareAlgo1_eq_narayanaSquare hr hn]; exact narayanaSquare_isNarayanaSquare hr hn

/-! ### Lemma 3.2: Continuous Bend Diagonal Sums -/

private lemma bend_diag_sum_eq {n : ℕ} [NeZero n] (hn : 4 ∣ n) (offset : ℕ) (scale : ℤ)
    (term : Fin (n / 2) → ℕ)
    (hterm : ∀ t : Fin (n / 2), (term t : ℤ) =
      let m_t : ℤ := (n / 2 : ℤ) - 1 - 2 * (t.val : ℤ)
      if Even (offset + t.val) then (magicPairSum n : ℤ) + m_t * scale
      else (magicPairSum n : ℤ) - m_t * scale) :
    ((∑ t : Fin (n / 2), term t : ℕ) : ℤ) =
      if Even offset then (magicSum n : ℤ) + (n / 2 : ℤ) * scale
      else (magicSum n : ℤ) - (n / 2 : ℤ) * scale := by
  push_cast; simp_rw [hterm]; rcases hn with ⟨k, rfl⟩
  rw [sum_fin_cast (show 4 * k / 2 = 2 * k by omega), sum_fin_even_odd_pairs]
  have hpair : ∀ u : Fin k,
      (let m₀ : ℤ := ((4 * k : ℕ) / 2 : ℤ) - 1 - 2 * ((2 * u.val : ℕ) : ℤ)
       if Even (offset + 2 * u.val) then (magicPairSum (4 * k) : ℤ) + m₀ * scale
       else (magicPairSum (4 * k) : ℤ) - m₀ * scale) +
      (let m₁ : ℤ := ((4 * k : ℕ) / 2 : ℤ) - 1 - 2 * ((2 * u.val + 1 : ℕ) : ℤ)
       if Even (offset + (2 * u.val + 1)) then (magicPairSum (4 * k) : ℤ) + m₁ * scale
       else (magicPairSum (4 * k) : ℤ) - m₁ * scale) =
      if Even offset then 2 * (magicPairSum (4 * k) : ℤ) + 2 * scale
      else 2 * (magicPairSum (4 * k) : ℤ) - 2 * scale := fun u ↦ by
    dsimp only
    have hp0 : Even (offset + 2 * u.val) ↔ Even offset := by
      rw [Nat.even_add]; have hev : Even (2 * u.val) := even_two_mul u.val
      exact ⟨fun h ↦ h.mpr hev, fun h ↦ ⟨fun _ ↦ hev, fun _ ↦ h⟩⟩
    have hp1 : Even (offset + (2 * u.val + 1)) ↔ ¬ Even offset := by
      rw [Nat.even_add]; have hodd : ¬ Even (2 * u.val + 1) := by rintro ⟨r, hr⟩; omega
      exact ⟨fun h ho ↦ hodd (h.mp ho), fun hno ↦ ⟨fun ho ↦ absurd ho hno, fun he ↦ absurd he hodd⟩⟩
    by_cases hoff : Even offset <;>
      simp only [hoff, hp0, hp1, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
      (push_cast; ring)
  simp_rw [Fin.val_cast, hpair, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [show ((4 * k : ℕ) : ℤ) / 2 = 2 * (k : ℤ) by push_cast; omega, magicSum_eq,
    show 4 * k / 2 = 2 * k by omega]
  by_cases hoff : Even offset <;> simp only [hoff, ↓reduceIte] <;> (push_cast; ring)

private lemma fin_sub_one_eq_rev {n : ℕ} (t : Fin (n / 2)) :
    (⟨n - 1 - t.val, by have := t.isLt; omega⟩ : Fin n) =
      Fin.rev ⟨t.val, by have := t.isLt; omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)

private lemma vertical_bend_sum_eq {n : ℕ} [NeZero n] (hn : 4 ∣ n) (offset : ℕ)
    (col : Fin (n / 2) → Fin n)
    (hpar : ∀ t : Fin (n / 2), Even (col t).val ↔ Even (offset + t.val)) :
    ((∑ t : Fin (n / 2), (narayanaSquare n ⟨t.val, by have := t.isLt; omega⟩ (col t) +
      narayanaSquare n ⟨n - 1 - t.val, by have := t.isLt; omega⟩ (col t)) : ℕ) : ℤ) =
      if Even offset then (magicSum n : ℤ) + (n / 2 : ℤ) else (magicSum n : ℤ) - (n / 2 : ℤ) := by
  simpa only [mul_one] using bend_diag_sum_eq hn offset 1 _ fun t ↦ by
    push_cast; rw [fin_sub_one_eq_rev]; have h := narayanaSquare_add_rev_row
      (dvd_trans ⟨2, rfl⟩ hn) ⟨t.val, by have := t.isLt; omega⟩ (col t) t.isLt
    dsimp only at h ⊢; simp only [hpar t, mul_one] at h ⊢; exact h

private lemma horizontal_bend_sum_eq {n : ℕ} [NeZero n] (hn : 4 ∣ n) (offset : ℕ)
    (row : Fin (n / 2) → Fin n)
    (hpar : ∀ t : Fin (n / 2), Even (row t).val ↔ Even (offset + t.val)) :
    ((∑ t : Fin (n / 2), (narayanaSquare n (row t) ⟨t.val, by have := t.isLt; omega⟩ +
      narayanaSquare n (row t) ⟨n - 1 - t.val, by have := t.isLt; omega⟩) : ℕ) : ℤ) =
      if Even offset then (magicSum n : ℤ) + (n ^ 2 / 2 : ℤ)
      else (magicSum n : ℤ) - (n ^ 2 / 2 : ℤ) := by
  rw [bend_diag_sum_eq hn offset (n : ℤ) _ fun t ↦ by
    push_cast; rw [fin_sub_one_eq_rev]; have h := narayanaSquare_add_rev_col
      (dvd_trans ⟨2, rfl⟩ hn) (row t) ⟨t.val, by have := t.isLt; omega⟩ t.isLt
    dsimp only at h ⊢; simp only [hpar t] at h ⊢; exact h]
  rcases hn with ⟨k, rfl⟩
  have hsqz : ((4 * k : ℕ) : ℤ) ^ 2 / 2 = 8 * (k : ℤ) ^ 2 := by
    rw [show ((4 * k : ℕ) : ℤ) ^ 2 = (8 * (k : ℤ) ^ 2) * 2 by push_cast; ring,
      Int.mul_ediv_cancel _ (by decide)]
  rw [show ((4 * k : ℕ) : ℤ) / 2 = 2 * (k : ℤ) by push_cast; omega, hsqz]
  by_cases hoff : Even offset <;> simp only [hoff, ↓reduceIte] <;> (push_cast; ring)

/-- Lemma 3.2(1a): Left bend diagonal sums equal `magicSum n + n / 2` if `Even c.val`, else
`magicSum n - n / 2`. -/
theorem narayanaSquare_leftBendDiagSum {n : ℕ} [NeZero n] (hn : 4 ∣ n) (c : Fin n) :
    (leftBendDiagSum (narayanaSquare n) c : ℤ) =
      if Even c.val then (magicSum n : ℤ) + (n / 2 : ℤ) else (magicSum n : ℤ) - (n / 2 : ℤ) := by
  rw [leftBendDiagSum_def]; exact vertical_bend_sum_eq hn c.val
    (fun t ↦ c + ⟨t.val, by have := t.isLt; omega⟩)
    (fun t ↦ even_fin_add_iff (dvd_trans ⟨2, rfl⟩ hn) c ⟨t.val, by have := t.isLt; omega⟩)

/-- Lemma 3.2(1b): Right bend diagonal sums equal `magicSum n + n / 2` if `Even c.val`, else
`magicSum n - n / 2`. -/
theorem narayanaSquare_rightBendDiagSum {n : ℕ} [NeZero n] (hn : 4 ∣ n) (c : Fin n) :
    (rightBendDiagSum (narayanaSquare n) c : ℤ) =
      if Even c.val then (magicSum n : ℤ) + (n / 2 : ℤ) else (magicSum n : ℤ) - (n / 2 : ℤ) := by
  rw [rightBendDiagSum_def]; exact vertical_bend_sum_eq hn c.val
    (fun t ↦ c - ⟨t.val, by have := t.isLt; omega⟩)
    (fun t ↦ even_fin_sub_iff (dvd_trans ⟨2, rfl⟩ hn) c ⟨t.val, by have := t.isLt; omega⟩)

/-- Lemma 3.2(2a): Top bend diagonal sums equal `magicSum n + n ^ 2 / 2` if `Even r₀.val`, else
`magicSum n - n ^ 2 / 2`. -/
theorem narayanaSquare_topBendDiagSum {n : ℕ} [NeZero n] (hn : 4 ∣ n) (r₀ : Fin n) :
    (topBendDiagSum (narayanaSquare n) r₀ : ℤ) =
      if Even r₀.val then (magicSum n : ℤ) + (n ^ 2 / 2 : ℤ)
      else (magicSum n : ℤ) - (n ^ 2 / 2 : ℤ) := by
  rw [topBendDiagSum_def]; exact horizontal_bend_sum_eq hn r₀.val
    (fun t ↦ r₀ + ⟨t.val, by have := t.isLt; omega⟩)
    (fun t ↦ even_fin_add_iff (dvd_trans ⟨2, rfl⟩ hn) r₀ ⟨t.val, by have := t.isLt; omega⟩)

/-- Lemma 3.2(2b): Bottom bend diagonal sums equal `magicSum n + n ^ 2 / 2` if `Even r₀.val`,
else `magicSum n - n ^ 2 / 2`. -/
theorem narayanaSquare_bottomBendDiagSum {n : ℕ} [NeZero n] (hn : 4 ∣ n) (r₀ : Fin n) :
    (bottomBendDiagSum (narayanaSquare n) r₀ : ℤ) =
      if Even r₀.val then (magicSum n : ℤ) + (n ^ 2 / 2 : ℤ)
      else (magicSum n : ℤ) - (n ^ 2 / 2 : ℤ) := by
  rw [bottomBendDiagSum_def]; exact horizontal_bend_sum_eq hn r₀.val
    (fun t ↦ r₀ - ⟨t.val, by have := t.isLt; omega⟩)
    (fun t ↦ even_fin_sub_iff (dvd_trans ⟨2, rfl⟩ hn) r₀ ⟨t.val, by have := t.isLt; omega⟩)

end Papers.arxiv_2108_08915
