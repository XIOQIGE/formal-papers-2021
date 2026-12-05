module
/- Source paper attribution (adapted work):
   Authors: Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat.
   Title: "On the Solutions of Three Variable Frobenius Related Problems Using Order Reduction
   Approach", arXiv:2106.11449 (arXiv:2106.11449v1), https://arxiv.org/abs/2106.11449
   Copyright © 2021 Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties of any kind (see Section 5 disclaimer of warranties in CC BY 4.0).
   Adaptation notice: This file is part of an AI-generated Lean 4 formalization adapted and
   modified from the mathematical statements and proofs of the source preprint.
   Non-endorsement: Nothing in this formalization implies endorsement by the original authors. -/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2106_11449.Preliminaries

import Mathlib.Tactic.LinearCombination

/-!
# Modular Counting, Binner's Formula, and Slice Parametrization

This module formalizes the Brown–Chou–Shiue two-variable counting table, Binner's modular-residue
formula and solution-set parametrization, the modular order-reduction counting theorems, and the
McNugget `(6, 9, 20)` residue formulas and worked examples for Tian-Xiao He, Peter J.-S. Shiue,
and Rama Venkat, *On the Solutions of Three Variable Frobenius Related Problems Using Order
Reduction Approach* (`arXiv:2106.11449v1`).

## Main declarations

- **Brown–Chou–Shiue coefficients and four-branch table**:
  `Papers.«arxiv-2106.11449».bcsCoeffLeft`, `Papers.«arxiv-2106.11449».bcsCoeffLeft_def`,
  `Papers.«arxiv-2106.11449».bcsCoeffRight`, `Papers.«arxiv-2106.11449».bcsCoeffRight_def`,
  `Papers.«arxiv-2106.11449».bcsCoeff_sum_dichotomy`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_bcs_table`,
  `Papers.«arxiv-2106.11449».restrictedPartitionCount_bcs_table`.
- **Binner's two-variable formula and parametrization**:
  `Papers.«arxiv-2106.11449».binnerRemLeft`, `Papers.«arxiv-2106.11449».binnerRemLeft_def`,
  `Papers.«arxiv-2106.11449».binnerRemRight`, `Papers.«arxiv-2106.11449».binnerRemRight_def`,
  `Papers.«arxiv-2106.11449».binnerBound`, `Papers.«arxiv-2106.11449».binnerBound_def`,
  `Papers.«arxiv-2106.11449».isLeast_binnerRemLeft`,
  `Papers.«arxiv-2106.11449».isLeast_binnerRemRight`,
  `Papers.«arxiv-2106.11449».mul_dvd_sub_binnerRem`,
  `Papers.«arxiv-2106.11449».neg_one_le_binnerBound`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_eq_one_add_binnerBound`,
  `Papers.«arxiv-2106.11449».mem_twoVarSolSet_iff_binner`,
  `Papers.«arxiv-2106.11449».twoVarSolFinset_eq_image_binner`,
  `Papers.«arxiv-2106.11449».binner_two_three_28`.
- **Order-reduction counting and modular slice parametrization**:
  `Papers.«arxiv-2106.11449».existsUnique_mod_gcd_of_coprime`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_sum_twoVarSolCount_div_gcd`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_sum_restrictedPartitionCount_div_gcd`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_two_two_three_four_ne_sum_restrictedPartitionCount`,
  `Papers.«arxiv-2106.11449».sliceRemLeft`, `Papers.«arxiv-2106.11449».sliceRemRight`,
  `Papers.«arxiv-2106.11449».sliceMaxIndex`,
  `Papers.«arxiv-2106.11449».isLeast_sliceRemLeft`,
  `Papers.«arxiv-2106.11449».isLeast_sliceRemRight`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_sum_filter_twoVarSolCount`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_sum_filter_restrictedPartitionCount`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_sum_filter_sliceMaxIndex`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_cast_int_eq_sum_filter_sliceMaxIndex`,
  `Papers.«arxiv-2106.11449».mem_threeVarSolSet_iff_sliceMaxIndex`,
  `Papers.«arxiv-2106.11449».threeVarSolFinset_eq_biUnion_sliceMaxIndex`.
- **McNugget `(6, 9, 20)` formulas, examples, and errata witnesses**:
  `Papers.«arxiv-2106.11449».threeVarSolCount_six_nine_twenty_of_mod_three_eq_zero`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_six_nine_twenty_of_mod_three_eq_one`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_six_nine_twenty_of_mod_three_eq_two`,
  `Papers.«arxiv-2106.11449».sliceMaxIndex_six_nine_twenty_mod_zero`,
  `Papers.«arxiv-2106.11449».sliceMaxIndex_six_nine_twenty_mod_one`,
  `Papers.«arxiv-2106.11449».sliceMaxIndex_six_nine_twenty_mod_two`,
  `Papers.«arxiv-2106.11449».six_nine_twenty_unreduced_modulus_counterexample`,
  `Papers.«arxiv-2106.11449».six_nine_twenty_minus_39_typo_counterexample`,
  `Papers.«arxiv-2106.11449».six_nine_twenty_84_z_one_typo_counterexample`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_six_nine_twenty_39`,
  `Papers.«arxiv-2106.11449».threeVarSolFinset_six_nine_twenty_39`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_six_nine_twenty_46`,
  `Papers.«arxiv-2106.11449».threeVarSolFinset_six_nine_twenty_46`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_six_nine_twenty_50`,
  `Papers.«arxiv-2106.11449».threeVarSolFinset_six_nine_twenty_50`,
  `Papers.«arxiv-2106.11449».restrictedPartitionCount_two_three_28`,
  `Papers.«arxiv-2106.11449».restrictedPartitionCount_two_three_8`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_six_nine_twenty_84`,
  `Papers.«arxiv-2106.11449».sliceParams_five_seven_eleven_71_z5`.

## Source correspondence

- `arXiv:2106.11449v1`, Section 1 (lines 161–172): Brown–Chou–Shiue four-branch table for
  `p_{\{a, b\}}(n)` in `Papers.«arxiv-2106.11449».bcsCoeffLeft`,
  `Papers.«arxiv-2106.11449».bcsCoeffRight`,
  `Papers.«arxiv-2106.11449».bcsCoeff_sum_dichotomy`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_bcs_table`, and
  `Papers.«arxiv-2106.11449».restrictedPartitionCount_bcs_table`.
- `arXiv:2106.11449v1`, Section 2, Theorem 2.1 (`\label{pro:1.1}`, lines 180–187) in
  `Papers.«arxiv-2106.11449».existsUnique_mod_gcd_of_coprime`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_sum_twoVarSolCount_div_gcd`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_sum_restrictedPartitionCount_div_gcd`, and
  `Papers.«arxiv-2106.11449».threeVarSolCount_two_two_three_four_ne_sum_restrictedPartitionCount`.
- `arXiv:2106.11449v1`, Section 2, Theorem 2.2 (`\label{thm:1.2}`, lines 211–271) and Remark 2.5
  (`\label{rem:2.1}`, line 519): Binner's two-variable formula (`(0.4+1)`, `(0.4+3)`) and modular
  slice parametrization (`(0.3+1)`, `(0.3+2)`, `(0.3+3)`, `(0.3+4)`) in
  `Papers.«arxiv-2106.11449».binnerRemLeft`, `Papers.«arxiv-2106.11449».binnerRemRight`,
  `Papers.«arxiv-2106.11449».binnerBound`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_eq_one_add_binnerBound`,
  `Papers.«arxiv-2106.11449».mem_twoVarSolSet_iff_binner`,
  `Papers.«arxiv-2106.11449».binner_two_three_28`, `Papers.«arxiv-2106.11449».sliceRemLeft`,
  `Papers.«arxiv-2106.11449».sliceRemRight`, `Papers.«arxiv-2106.11449».sliceMaxIndex`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_sum_filter_sliceMaxIndex`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_cast_int_eq_sum_filter_sliceMaxIndex`,
  `Papers.«arxiv-2106.11449».mem_threeVarSolSet_iff_sliceMaxIndex`, and
  `Papers.«arxiv-2106.11449».threeVarSolFinset_eq_biUnion_sliceMaxIndex`.
- `arXiv:2106.11449v1`, Section 2, `(6, 9, 20)` formulas and Example 2.4 (`\label{ex:2.1}`,
  lines 275–490) in
  `Papers.«arxiv-2106.11449».threeVarSolCount_six_nine_twenty_of_mod_three_eq_zero`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_six_nine_twenty_of_mod_three_eq_one`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_six_nine_twenty_of_mod_three_eq_two`,
  `Papers.«arxiv-2106.11449».sliceMaxIndex_six_nine_twenty_mod_zero`,
  `Papers.«arxiv-2106.11449».sliceMaxIndex_six_nine_twenty_mod_one`,
  `Papers.«arxiv-2106.11449».sliceMaxIndex_six_nine_twenty_mod_two`, and concrete evaluations for
  `n = 39, 46, 50, 84`; Section 3 (line 893) worked slice computation `(5, 7, 11, 71)` at `z = 5`
  in `Papers.«arxiv-2106.11449».sliceParams_five_seven_eleven_71_z5`.

## Formalization notes

- **Section 2, Theorem 2.1 (`\label{pro:1.1}`, `arXiv:2106.11449v1`, lines 181–186)**: Writing
  `p_A((n - j \ell)/u - \ell k)` with `A = \{p/u, q/u\}` requires `p \ne q` so `{p/u, q/u}` does
  not collapse to a singleton; the count `twoVarSolCount (p/u) (q/u)` holds unconditionally
  (`Papers.«arxiv-2106.11449».threeVarSolCount_two_two_three_four_ne_sum_restrictedPartitionCount`).
- **Section 2, Eq. `\label{Ex:2}` (`arXiv:2106.11449v1`, line 349)**: The congruence modulus `3`
  on `6 a_1(3k) \equiv 3r - 60k \pmod 3` should be `9` (or reduced to `2 a_1(3k) \equiv r - 20k
  \pmod 3`, as on line 398); at `n = 39`, `6 a_1 \equiv 39 \pmod 3` has least solution `0`,
  whereas `sliceRemLeft 6 9 20 39 0 = 2`
  (`Papers.«arxiv-2106.11449».six_nine_twenty_unreduced_modulus_counterexample`).
- **Section 2, second Eq. `\label{Ex:8}` (`arXiv:2106.11449v1`, line 391)**: The constant `-39` in
  the `n = 3r + 2, z = 3k + 1` formula for `M(3k + 1)` should be `-18`
  (`Papers.«arxiv-2106.11449».six_nine_twenty_minus_39_typo_counterexample`).
- **Section 2, Example 2.4 (`\label{ex:2.1}`, `arXiv:2106.11449v1`, lines 487–488)**: The final
  two solutions of `6x + 9y + 20z = 84` have `z = 3`, not `z = 1`
  (`Papers.«arxiv-2106.11449».six_nine_twenty_84_z_one_typo_counterexample`).
-/

public section

namespace Papers.arxiv_2106_11449

open scoped Finset

private lemma eq_zero_of_dvd_sub_of_lt {u x y : ℕ}
    (hx : x < u) (hy : y < u) (hdvd : (u : ℤ) ∣ (x : ℤ) - y) : x = y := by
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (u : ℤ) * k ≤ -(u : ℤ) := by nlinarith
      omega
    · have : (u : ℤ) ≤ (u : ℤ) * k := by nlinarith
      omega
  subst hk0; omega

private lemma toNat_emod_lt (z : ℤ) {b : ℕ} (hb : 0 < b) : (z % (b : ℤ)).toNat < b := by
  have hb_pos : (0 : ℤ) < b := by exact_mod_cast hb
  zify; rw [Int.toNat_of_nonneg (Int.emod_nonneg z hb_pos.ne')]
  exact Int.emod_lt_of_pos z hb_pos

private lemma bezout_mul_modEq_one {a b : ℕ} (hcop : Nat.Coprime a b) :
    (a : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) ≡ 1 [ZMOD b] := by
  have hbez : (a : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) + (b : ℤ) * Int.gcdB (a : ℤ) (b : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast, hcop.gcd_eq_one] using
      (Int.gcd_eq_gcd_ab (a : ℤ) (b : ℤ)).symm
  rw [Int.modEq_iff_dvd]
  exact ⟨Int.gcdB (a : ℤ) (b : ℤ), by linear_combination -hbez⟩

/-! ### Brown–Chou–Shiue modular coefficients -/

/-- Left Brown–Chou–Shiue modular complement `a'(n) ∈ [1, b]` satisfying
`(a'(n) : ℤ) * a ≡ -(n : ℤ) [ZMOD b]` when `0 < b` and `Nat.Coprime a b`. -/
def bcsCoeffLeft (a b n : ℕ) : ℕ :=
  if b = 0 then 0 else (((-(n : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) - 1) % (b : ℤ)).toNat + 1)

theorem bcsCoeffLeft_def (a b n : ℕ) : bcsCoeffLeft a b n =
    if b = 0 then 0 else (((-(n : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) - 1) % (b : ℤ)).toNat + 1) := by
  rfl

@[simp, grind =]
theorem bcsCoeffLeft_zero_right (a n : ℕ) : bcsCoeffLeft a 0 n = 0 := by
  simp [bcsCoeffLeft_def]

/-- Right Brown–Chou–Shiue modular complement `b'(n) ∈ [1, a]` satisfying
`(b'(n) : ℤ) * b ≡ -(n : ℤ) [ZMOD a]` when `0 < a` and `Nat.Coprime a b`. -/
def bcsCoeffRight (a b n : ℕ) : ℕ := bcsCoeffLeft b a n

theorem bcsCoeffRight_def (a b n : ℕ) : bcsCoeffRight a b n = bcsCoeffLeft b a n := by rfl

@[simp, grind =]
theorem bcsCoeffRight_zero_left (b n : ℕ) : bcsCoeffRight 0 b n = 0 := by
  simp [bcsCoeffRight_def]

/-- Lower bound `1 ≤ bcsCoeffLeft a b n` for `0 < b`. -/
theorem one_le_bcsCoeffLeft {a b n : ℕ} (hb : 0 < b) : 1 ≤ bcsCoeffLeft a b n := by
  rw [bcsCoeffLeft_def]; simp only [hb.ne', ↓reduceIte]; omega

/-- Upper bound `bcsCoeffLeft a b n ≤ b` for `0 < b`. -/
theorem bcsCoeffLeft_le {a b n : ℕ} (hb : 0 < b) : bcsCoeffLeft a b n ≤ b := by
  rw [bcsCoeffLeft_def]; simp only [hb.ne', ↓reduceIte]
  exact Nat.succ_le_of_lt (toNat_emod_lt _ hb)

/-- Interval membership `bcsCoeffLeft a b n ∈ Set.Icc 1 b` for `0 < b`. -/
theorem bcsCoeffLeft_mem_Icc {a b n : ℕ} (hb : 0 < b) : bcsCoeffLeft a b n ∈ Set.Icc 1 b :=
  ⟨one_le_bcsCoeffLeft hb, bcsCoeffLeft_le hb⟩

@[simp, grind =]
theorem bcsCoeffLeft_one_right (a n : ℕ) : bcsCoeffLeft a 1 n = 1 := by
  rcases bcsCoeffLeft_mem_Icc (a := a) (b := 1) (n := n) (by decide) with ⟨h1, h2⟩
  omega

/-- Congruence `(bcsCoeffLeft a b n : ℤ) * a ≡ -(n : ℤ) [ZMOD b]` for coprime `a, b` with
`0 < b`. -/
theorem bcsCoeffLeft_mul_modEq {a b n : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (bcsCoeffLeft a b n : ℤ) * a ≡ -(n : ℤ) [ZMOD b] := by
  rw [bcsCoeffLeft_def]; simp only [hb.ne', ↓reduceIte]
  have hb_pos : (0 : ℤ) < b := by exact_mod_cast hb
  set x : ℤ := -(n : ℤ) * Int.gcdA (a : ℤ) (b : ℤ)
  have hmod1 : (((((x - 1) % (b : ℤ)).toNat + 1 : ℕ) : ℤ)) ≡ x [ZMOD b] := by
    rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (Int.emod_nonneg _ hb_pos.ne')]
    simpa [sub_add_cancel] using (Int.mod_modEq (x - 1) b).add_right 1
  have hmod2 : x * a ≡ -(n : ℤ) [ZMOD b] := by
    simpa [x, mul_assoc, mul_comm (Int.gcdA (a : ℤ) (b : ℤ)) (a : ℤ)] using
      (bezout_mul_modEq_one hcop).mul_left (-(n : ℤ))
  exact (hmod1.mul_right a).trans hmod2

/-- Uniqueness of `bcsCoeffLeft a b n` in `Set.Icc 1 b` solving `(x : ℤ) * a ≡ -(n : ℤ) [ZMOD b]`.
-/
theorem eq_bcsCoeffLeft_of_mem_Icc_of_modEq {a b n x : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hx1 : 1 ≤ x) (hxb : x ≤ b)
    (hmod : (x : ℤ) * a ≡ -(n : ℤ) [ZMOD b]) : x = bcsCoeffLeft a b n := by
  have hdiff : ((x : ℤ) - bcsCoeffLeft a b n) * a ≡ 0 [ZMOD b] := by
    simpa [sub_mul] using
      (hmod.trans (bcsCoeffLeft_mul_modEq hb hcop).symm).sub_right ((bcsCoeffLeft a b n : ℤ) * a)
  have hdvd : (b : ℤ) ∣ ((x - 1 : ℕ) : ℤ) - (bcsCoeffLeft a b n - 1 : ℕ) := by
    have h1 : (b : ℤ) ∣ (x : ℤ) - bcsCoeffLeft a b n :=
      (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_right
        (by simpa using Int.modEq_zero_iff_dvd.mp hdiff)
    rwa [Nat.cast_sub hx1, Nat.cast_sub (one_le_bcsCoeffLeft hb), sub_sub_sub_cancel_right]
  have heq := eq_zero_of_dvd_sub_of_lt (u := b) (x := x - 1) (y := bcsCoeffLeft a b n - 1)
    (by omega) (by have := bcsCoeffLeft_le (a := a) (b := b) (n := n) hb; omega) hdvd
  have hy1 := one_le_bcsCoeffLeft (a := a) (b := b) (n := n) hb
  omega

/-- Lower bound `1 ≤ bcsCoeffRight a b n` for `0 < a`. -/
theorem one_le_bcsCoeffRight {a b n : ℕ} (ha : 0 < a) : 1 ≤ bcsCoeffRight a b n :=
  one_le_bcsCoeffLeft ha

/-- Upper bound `bcsCoeffRight a b n ≤ a` for `0 < a`. -/
theorem bcsCoeffRight_le {a b n : ℕ} (ha : 0 < a) : bcsCoeffRight a b n ≤ a :=
  bcsCoeffLeft_le ha

/-- Interval membership `bcsCoeffRight a b n ∈ Set.Icc 1 a` for `0 < a`. -/
theorem bcsCoeffRight_mem_Icc {a b n : ℕ} (ha : 0 < a) : bcsCoeffRight a b n ∈ Set.Icc 1 a :=
  bcsCoeffLeft_mem_Icc ha

@[simp, grind =]
theorem bcsCoeffRight_one_left (b n : ℕ) : bcsCoeffRight 1 b n = 1 :=
  bcsCoeffLeft_one_right b n

/-- Congruence `(bcsCoeffRight a b n : ℤ) * b ≡ -(n : ℤ) [ZMOD a]` for coprime `a, b` with
`0 < a`. -/
theorem bcsCoeffRight_mul_modEq {a b n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b) :
    (bcsCoeffRight a b n : ℤ) * b ≡ -(n : ℤ) [ZMOD a] :=
  bcsCoeffLeft_mul_modEq ha hcop.symm

/-- Uniqueness of `bcsCoeffRight a b n` in `Set.Icc 1 a` solving
`(y : ℤ) * b ≡ -(n : ℤ) [ZMOD a]`. -/
theorem eq_bcsCoeffRight_of_mem_Icc_of_modEq {a b n y : ℕ} (ha : 0 < a)
    (hcop : Nat.Coprime a b) (hy1 : 1 ≤ y) (hya : y ≤ a)
    (hmod : (y : ℤ) * b ≡ -(n : ℤ) [ZMOD a]) : y = bcsCoeffRight a b n :=
  eq_bcsCoeffLeft_of_mem_Icc_of_modEq ha hcop.symm hy1 hya hmod

/-- Congruence invariance of `bcsCoeffLeft` in `n` modulo `b`. -/
theorem bcsCoeffLeft_eq_of_modEq {a b n₁ n₂ : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hmod : (n₁ : ℤ) ≡ n₂ [ZMOD b]) : bcsCoeffLeft a b n₁ = bcsCoeffLeft a b n₂ :=
  (eq_bcsCoeffLeft_of_mem_Icc_of_modEq hb hcop (one_le_bcsCoeffLeft hb) (bcsCoeffLeft_le hb)
    ((bcsCoeffLeft_mul_modEq hb hcop).trans hmod.symm.neg)).symm

/-- Congruence invariance of `bcsCoeffRight` in `n` modulo `a`. -/
theorem bcsCoeffRight_eq_of_modEq {a b n₁ n₂ : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b)
    (hmod : (n₁ : ℤ) ≡ n₂ [ZMOD a]) : bcsCoeffRight a b n₁ = bcsCoeffRight a b n₂ :=
  bcsCoeffLeft_eq_of_modEq ha hcop.symm hmod

/-! ### Binner's minimal modular residues and two-variable formula -/

/-- Least nonnegative residue `a₁ < b` satisfying `(a : ℤ) * a₁ ≡ m [ZMOD b]` when `0 < b` and
`Nat.Coprime a b`. -/
def binnerRemLeft (a b m : ℕ) : ℕ :=
  if b = 0 then 0 else (((m : ℤ) * Int.gcdA (a : ℤ) (b : ℤ)) % (b : ℤ)).toNat

theorem binnerRemLeft_def (a b m : ℕ) : binnerRemLeft a b m =
    if b = 0 then 0 else (((m : ℤ) * Int.gcdA (a : ℤ) (b : ℤ)) % (b : ℤ)).toNat := by rfl

@[simp, grind =]
theorem binnerRemLeft_zero_right (a m : ℕ) : binnerRemLeft a 0 m = 0 := by
  simp [binnerRemLeft_def]

/-- Least nonnegative residue `b₁ < a` satisfying `(b : ℤ) * b₁ ≡ m [ZMOD a]` when `0 < a` and
`Nat.Coprime a b`. -/
def binnerRemRight (a b m : ℕ) : ℕ := binnerRemLeft b a m

theorem binnerRemRight_def (a b m : ℕ) : binnerRemRight a b m = binnerRemLeft b a m := by rfl

@[simp, grind =]
theorem binnerRemRight_zero_left (b m : ℕ) : binnerRemRight 0 b m = 0 := by
  simp [binnerRemRight_def]

/-- Binner's upper index `((m : ℤ) - a * a₁ - b * b₁) / (a * b)`. -/
def binnerBound (a b m : ℕ) : ℤ :=
  ((m : ℤ) - (a : ℤ) * binnerRemLeft a b m - (b : ℤ) * binnerRemRight a b m) / ((a : ℤ) * b)

theorem binnerBound_def (a b m : ℕ) : binnerBound a b m =
    ((m : ℤ) - (a : ℤ) * binnerRemLeft a b m - (b : ℤ) * binnerRemRight a b m) /
      ((a : ℤ) * b) := by rfl

/-- Strict upper bound `binnerRemLeft a b m < b` for `0 < b`. -/
theorem binnerRemLeft_lt {a b m : ℕ} (hb : 0 < b) : binnerRemLeft a b m < b := by
  rw [binnerRemLeft_def]; simp only [hb.ne', ↓reduceIte]; exact toNat_emod_lt _ hb

@[simp, grind =]
theorem binnerRemLeft_one_right (a m : ℕ) : binnerRemLeft a 1 m = 0 := by
  have := binnerRemLeft_lt (a := a) (b := 1) (m := m) (by decide); omega

/-- Congruence `(a : ℤ) * binnerRemLeft a b m ≡ m [ZMOD b]` for coprime `a, b` with `0 < b`. -/
theorem binnerRemLeft_mul_modEq {a b m : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (a : ℤ) * binnerRemLeft a b m ≡ m [ZMOD b] := by
  rw [binnerRemLeft_def]; simp only [hb.ne', ↓reduceIte]
  have hb_pos : (0 : ℤ) < b := by exact_mod_cast hb
  set x : ℤ := (m : ℤ) * Int.gcdA (a : ℤ) (b : ℤ)
  have hmod1 : (a : ℤ) * ((x % (b : ℤ)).toNat : ℕ) ≡ (a : ℤ) * x [ZMOD b] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hb_pos.ne')]; exact (Int.mod_modEq x b).mul_left a
  have hmod2 : (a : ℤ) * x ≡ m [ZMOD b] := by
    simpa [x, mul_left_comm] using (bezout_mul_modEq_one hcop).mul_left (m : ℤ)
  exact hmod1.trans hmod2

/-- Characterization of `binnerRemLeft a b m` as the unique solution below `b`. -/
theorem eq_binnerRemLeft_of_lt_of_modEq {a b m x : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hx : x < b) (hmod : (a : ℤ) * x ≡ m [ZMOD b]) : x = binnerRemLeft a b m := by
  have hdiff : (a : ℤ) * ((x : ℤ) - binnerRemLeft a b m) ≡ 0 [ZMOD b] := by
    simpa [mul_sub] using
      (hmod.trans (binnerRemLeft_mul_modEq hb hcop).symm).sub_right ((a : ℤ) * binnerRemLeft a b m)
  have hdvd : (b : ℤ) ∣ (x : ℤ) - binnerRemLeft a b m :=
    (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_left
      (by simpa using Int.modEq_zero_iff_dvd.mp hdiff)
  exact eq_zero_of_dvd_sub_of_lt hx (binnerRemLeft_lt hb) hdvd

/-- `binnerRemLeft a b m` is the least nonnegative integer `x` solving
`(a : ℤ) * x ≡ m [ZMOD b]` when `0 < b` and `Nat.Coprime a b`. -/
theorem isLeast_binnerRemLeft {a b m : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    IsLeast {x : ℕ | (a : ℤ) * x ≡ m [ZMOD b]} (binnerRemLeft a b m) := by
  refine ⟨binnerRemLeft_mul_modEq hb hcop, fun x hx ↦ ?_⟩
  by_contra hlt_x
  have hx_lt : x < binnerRemLeft a b m := Nat.lt_of_not_ge hlt_x
  have heq := eq_binnerRemLeft_of_lt_of_modEq hb hcop (hx_lt.trans (binnerRemLeft_lt hb)) hx
  omega

/-- Strict upper bound `binnerRemRight a b m < a` for `0 < a`. -/
theorem binnerRemRight_lt {a b m : ℕ} (ha : 0 < a) : binnerRemRight a b m < a :=
  binnerRemLeft_lt ha

@[simp, grind =]
theorem binnerRemRight_one_left (b m : ℕ) : binnerRemRight 1 b m = 0 :=
  binnerRemLeft_one_right b m

/-- Congruence `(b : ℤ) * binnerRemRight a b m ≡ m [ZMOD a]` for coprime `a, b` with `0 < a`. -/
theorem binnerRemRight_mul_modEq {a b m : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b) :
    (b : ℤ) * binnerRemRight a b m ≡ m [ZMOD a] :=
  binnerRemLeft_mul_modEq ha hcop.symm

/-- Characterization of `binnerRemRight a b m` as the unique solution below `a`. -/
theorem eq_binnerRemRight_of_lt_of_modEq {a b m y : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b)
    (hy : y < a) (hmod : (b : ℤ) * y ≡ m [ZMOD a]) : y = binnerRemRight a b m :=
  eq_binnerRemLeft_of_lt_of_modEq ha hcop.symm hy hmod

/-- `binnerRemRight a b m` is the least nonnegative integer `y` solving
`(b : ℤ) * y ≡ m [ZMOD a]` when `0 < a` and `Nat.Coprime a b`. -/
theorem isLeast_binnerRemRight {a b m : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b) :
    IsLeast {y : ℕ | (b : ℤ) * y ≡ m [ZMOD a]} (binnerRemRight a b m) :=
  isLeast_binnerRemLeft ha hcop.symm

/-- Congruence invariance of `binnerRemLeft` in `m` modulo `b`. -/
theorem binnerRemLeft_eq_of_modEq {a b m₁ m₂ : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hmod : (m₁ : ℤ) ≡ m₂ [ZMOD b]) : binnerRemLeft a b m₁ = binnerRemLeft a b m₂ :=
  eq_binnerRemLeft_of_lt_of_modEq hb hcop (binnerRemLeft_lt hb)
    ((binnerRemLeft_mul_modEq hb hcop).trans hmod)

/-- Congruence invariance of `binnerRemRight` in `m` modulo `a`. -/
theorem binnerRemRight_eq_of_modEq {a b m₁ m₂ : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b)
    (hmod : (m₁ : ℤ) ≡ m₂ [ZMOD a]) : binnerRemRight a b m₁ = binnerRemRight a b m₂ :=
  binnerRemLeft_eq_of_modEq ha hcop.symm hmod

/-- Complement relation `bcsCoeffLeft a b m = b - binnerRemLeft a b m`. -/
theorem bcsCoeffLeft_eq_sub_binnerRemLeft {a b m : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    bcsCoeffLeft a b m = b - binnerRemLeft a b m := by
  have hlt := binnerRemLeft_lt (a := a) (b := b) (m := m) hb
  refine (eq_bcsCoeffLeft_of_mem_Icc_of_modEq hb hcop (by omega) (by omega) ?_).symm
  rw [Nat.cast_sub hlt.le]
  calc ((b : ℤ) - binnerRemLeft a b m) * a
      = (b : ℤ) * a - (a : ℤ) * binnerRemLeft a b m := by ring
    _ ≡ 0 - (m : ℤ) [ZMOD b] :=
        (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).sub (binnerRemLeft_mul_modEq hb hcop)
    _ = -(m : ℤ) := by ring

/-- Complement relation `bcsCoeffRight a b m = a - binnerRemRight a b m`. -/
theorem bcsCoeffRight_eq_sub_binnerRemRight {a b m : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b) :
    bcsCoeffRight a b m = a - binnerRemRight a b m :=
  bcsCoeffLeft_eq_sub_binnerRemLeft ha hcop.symm

/-- Exact divisibility of `(m : ℤ) - a * a₁ - b * b₁` by `a * b` when `0 < a`, `0 < b`, and
`Nat.Coprime a b`. -/
theorem mul_dvd_sub_binnerRem {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ((a : ℤ) * b) ∣ ((m : ℤ) - (a : ℤ) * binnerRemLeft a b m -
      (b : ℤ) * binnerRemRight a b m) := by
  have hdvd_b : (b : ℤ) ∣ (m : ℤ) - (a : ℤ) * binnerRemLeft a b m -
      (b : ℤ) * binnerRemRight a b m := by
    obtain ⟨k₁, hk₁⟩ := Int.modEq_iff_dvd.mp (binnerRemLeft_mul_modEq hb hcop (m := m))
    exact ⟨k₁ - binnerRemRight a b m, by linear_combination hk₁⟩
  have hdvd_a : (a : ℤ) ∣ (m : ℤ) - (a : ℤ) * binnerRemLeft a b m -
      (b : ℤ) * binnerRemRight a b m := by
    obtain ⟨k₂, hk₂⟩ := Int.modEq_iff_dvd.mp (binnerRemRight_mul_modEq ha hcop (m := m))
    exact ⟨k₂ - binnerRemLeft a b m, by linear_combination hk₂⟩
  exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd hdvd_a hdvd_b

/-- Exact product identity `a * b * binnerBound a b m = m - a * a₁ - b * b₁`. -/
theorem mul_binnerBound_eq {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ((a : ℤ) * b) * binnerBound a b m =
      (m : ℤ) - (a : ℤ) * binnerRemLeft a b m - (b : ℤ) * binnerRemRight a b m := by
  rw [binnerBound_def]; exact Int.mul_ediv_cancel' (mul_dvd_sub_binnerRem ha hb hcop)

/-- For coprime positive `a` and `b` and any `m : ℕ`, `binnerBound a b m ≥ -1`. -/
theorem neg_one_le_binnerBound {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    -1 ≤ binnerBound a b m := by
  have heq := mul_binnerBound_eq ha hb hcop (m := m)
  have ha1 := binnerRemLeft_lt (a := a) (b := b) (m := m) hb
  have hb1 := binnerRemRight_lt (a := a) (b := b) (m := m) ha
  have hgt : -2 * ((a : ℤ) * b) < ((a : ℤ) * b) * binnerBound a b m := by
    have ha1_le : (binnerRemLeft a b m : ℤ) ≤ (b : ℤ) - 1 := by omega
    have hb1_le : (binnerRemRight a b m : ℤ) ≤ (a : ℤ) - 1 := by omega
    nlinarith [(by exact_mod_cast ha : (0 : ℤ) < a), (by exact_mod_cast hb : (0 : ℤ) < b)]
  by_contra hlt
  have hle : binnerBound a b m ≤ -2 := by omega
  have : ((a : ℤ) * b) * binnerBound a b m ≤ ((a : ℤ) * b) * (-2) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  linarith

/-- Binner's complete solution-set characterization for `a * x + b * y = m`. -/
theorem mem_twoVarSolSet_iff_binner {a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) {s : ℕ × ℕ} :
    s ∈ twoVarSolSet a b m ↔
      ∃ i ∈ Finset.Icc (0 : ℤ) (binnerBound a b m),
        (s.1 : ℤ) = (b : ℤ) * i + binnerRemLeft a b m ∧
          (s.2 : ℤ) = (binnerBound a b m - i) * a + binnerRemRight a b m := by
  rw [mem_twoVarSolSet_iff]
  set M : ℤ := binnerBound a b m
  have hM := mul_binnerBound_eq ha hb hcop (m := m)
  constructor
  · intro hxy
    have hxy_z : (a : ℤ) * s.1 + (b : ℤ) * s.2 = m := by exact_mod_cast hxy
    have hmod_x : (a : ℤ) * s.1 ≡ m [ZMOD b] :=
      Int.modEq_iff_dvd.mpr ⟨(s.2 : ℤ), by linarith⟩
    have ha₁_le : binnerRemLeft a b m ≤ s.1 := (isLeast_binnerRemLeft hb hcop).2 hmod_x
    have hdvd_x : (b : ℤ) ∣ (s.1 : ℤ) - binnerRemLeft a b m := by
      have hdiff : (a : ℤ) * ((s.1 : ℤ) - binnerRemLeft a b m) ≡ 0 [ZMOD b] := by
        simpa [mul_sub] using
          (hmod_x.trans (binnerRemLeft_mul_modEq hb hcop).symm).sub_right
            ((a : ℤ) * binnerRemLeft a b m)
      exact (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_left
        (by simpa using Int.modEq_zero_iff_dvd.mp hdiff)
    obtain ⟨i, hi⟩ := hdvd_x
    have hi_nonneg : 0 ≤ i := by
      have hdiff_nonneg : 0 ≤ (s.1 : ℤ) - binnerRemLeft a b m := by omega
      rw [hi] at hdiff_nonneg
      exact nonneg_of_mul_nonneg_right hdiff_nonneg (by exact_mod_cast hb)
    have hx_eq : (s.1 : ℤ) = (b : ℤ) * i + binnerRemLeft a b m := by linarith
    have hy_eq : (s.2 : ℤ) = (M - i) * a + binnerRemRight a b m :=
      mul_left_cancel₀ (by positivity : (b : ℤ) ≠ 0) (by linear_combination hxy_z - hM - a * hx_eq)
    have hi_le : i ≤ M := by
      have hb₁_lt := binnerRemRight_lt (a := a) (b := b) (m := m) ha
      have ha_pos : (0 : ℤ) < a := by exact_mod_cast ha
      have hlt : -(a : ℤ) < (M - i) * a := by omega
      by_contra hgt
      have : M - i ≤ -1 := by omega
      nlinarith
    exact ⟨i, Finset.mem_Icc.mpr ⟨hi_nonneg, hi_le⟩, hx_eq, hy_eq⟩
  · rintro ⟨i, -, hx_eq, hy_eq⟩
    exact_mod_cast (by rw [hx_eq, hy_eq]; linear_combination hM :
      (a : ℤ) * s.1 + (b : ℤ) * s.2 = m)

/-- Finset parametrization for `twoVarSolFinset a b m` via Binner's bounds. -/
theorem twoVarSolFinset_eq_image_binner {a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    twoVarSolFinset a b m =
      (Finset.Icc (0 : ℤ) (binnerBound a b m)).image fun i ↦
        (((b : ℤ) * i + binnerRemLeft a b m).toNat,
          ((binnerBound a b m - i) * a + binnerRemRight a b m).toNat) := by
  ext ⟨x, y⟩
  rw [mem_twoVarSolFinset_iff_of_pos ha hb, ← mem_twoVarSolSet_iff,
    mem_twoVarSolSet_iff_binner ha hb hcop, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, hx, hy⟩; dsimp only at hx hy
    refine ⟨i, hi, Prod.ext ?_ ?_⟩
    · zify; rw [← hx, Int.toNat_of_nonneg (Nat.cast_nonneg x)]
    · zify; rw [← hy, Int.toNat_of_nonneg (Nat.cast_nonneg y)]
  · rintro ⟨i, hi, hprod⟩
    rcases Prod.mk.inj hprod with ⟨hx, hy⟩; have hi' := Finset.mem_Icc.mp hi
    have hx0 : 0 ≤ (b : ℤ) * i + binnerRemLeft a b m := by have := hi'.1; positivity
    have hy0 : 0 ≤ (binnerBound a b m - i) * a + binnerRemRight a b m := by
      have := sub_nonneg.mpr hi'.2; positivity
    exact ⟨i, hi, by dsimp only; rw [← hx, Int.toNat_of_nonneg hx0],
      by dsimp only; rw [← hy, Int.toNat_of_nonneg hy0]⟩

/-- Binner's counting formula: `twoVarSolCount a b m = (1 + binnerBound a b m).toNat`. -/
theorem twoVarSolCount_eq_one_add_binnerBound {a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    twoVarSolCount a b m = (1 + binnerBound a b m).toNat := by
  rw [twoVarSolCount_eq_card_finset ha hb, twoVarSolFinset_eq_image_binner ha hb hcop,
    Finset.card_image_of_injOn, Int.card_Icc]
  · congr 1; omega
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (Finset.mem_Icc.mp hi₁).1; have h2 := (Finset.mem_Icc.mp hi₂).1
    have hfst_z : (((b : ℤ) * i₁ + binnerRemLeft a b m).toNat : ℤ) =
        (((b : ℤ) * i₂ + binnerRemLeft a b m).toNat : ℤ) := by
      exact_mod_cast congrArg Prod.fst heq
    rw [Int.toNat_of_nonneg (by positivity), Int.toNat_of_nonneg (by positivity)] at hfst_z
    exact mul_left_cancel₀ (by positivity : (b : ℤ) ≠ 0) (by linarith)

/-- Worked Binner parametrization for `2 * x + 3 * y = 28`: `a₁ = 2`, `b₁ = 0`, `M = 4`, and
explicit solution finset. -/
theorem binner_two_three_28 :
    binnerRemLeft 2 3 28 = 2 ∧
      binnerRemRight 2 3 28 = 0 ∧
      binnerBound 2 3 28 = 4 ∧
      twoVarSolFinset 2 3 28 =
        (Finset.Icc (0 : ℤ) 4).image (fun i ↦ ((3 * i + 2).toNat, (2 * (4 - i)).toNat)) ∧
      twoVarSolFinset 2 3 28 = {(2, 8), (5, 6), (8, 4), (11, 2), (14, 0)} := by
  have ha1 : binnerRemLeft 2 3 28 = 2 :=
    (eq_binnerRemLeft_of_lt_of_modEq (by decide) (by decide) (by decide) (by decide)).symm
  have hb1 : binnerRemRight 2 3 28 = 0 :=
    (eq_binnerRemRight_of_lt_of_modEq (by decide) (by decide) (by decide) (by decide)).symm
  have hM : binnerBound 2 3 28 = 4 := by rw [binnerBound_def, ha1, hb1]; norm_num
  have hfin : twoVarSolFinset 2 3 28 =
      (Finset.Icc (0 : ℤ) 4).image (fun i ↦ ((3 * i + 2).toNat, (2 * (4 - i)).toNat)) := by
    rw [twoVarSolFinset_eq_image_binner (by decide) (by decide) (by decide), ha1, hb1, hM]
    refine Finset.image_congr fun i _ ↦ ?_
    simp only [Nat.cast_ofNat, Nat.cast_zero, add_zero]; ring_nf
  have hexpl : twoVarSolFinset 2 3 28 = {(2, 8), (5, 6), (8, 4), (11, 2), (14, 0)} := by
    rw [hfin]; decide
  exact ⟨ha1, hb1, hM, hfin, hexpl⟩

/-! ### Brown–Chou–Shiue dichotomy and four-branch counting table -/

private lemma bcsCoeff_sum_eq_add_mul_binnerBound {a b r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    (a : ℤ) * bcsCoeffLeft a b r + (b : ℤ) * bcsCoeffRight a b r + r =
      2 * ((a : ℤ) * b) + ((a : ℤ) * b) * binnerBound a b r := by
  have ha1 := binnerRemLeft_lt (a := a) (b := b) (m := r) hb
  have hb1 := binnerRemRight_lt (a := a) (b := b) (m := r) ha
  rw [bcsCoeffLeft_eq_sub_binnerRemLeft hb hcop, bcsCoeffRight_eq_sub_binnerRemRight ha hcop,
    Nat.cast_sub ha1.le, Nat.cast_sub hb1.le, mul_binnerBound_eq ha hb hcop]
  ring

private lemma binnerBound_mul_add {a b q r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    binnerBound a b (q * (a * b) + r) = (q : ℤ) + binnerBound a b r := by
  have hleft : binnerRemLeft a b (q * (a * b) + r) = binnerRemLeft a b r :=
    binnerRemLeft_eq_of_modEq hb hcop
      (Int.modEq_iff_dvd.mpr ⟨-(q * a : ℤ), by push_cast; ring⟩)
  have hright : binnerRemRight a b (q * (a * b) + r) = binnerRemRight a b r :=
    binnerRemRight_eq_of_modEq ha hcop
      (Int.modEq_iff_dvd.mpr ⟨-(q * b : ℤ), by push_cast; ring⟩)
  apply mul_left_cancel₀ (by positivity : ((a : ℤ) * b) ≠ 0)
  rw [mul_add, mul_binnerBound_eq ha hb hcop, mul_binnerBound_eq ha hb hcop, hleft, hright]
  push_cast; ring

private lemma binnerBound_eq_neg_one_or_zero_of_lt {a b r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hr : r < a * b) :
    binnerBound a b r = -1 ∨ binnerBound a b r = 0 := by
  have hge := neg_one_le_binnerBound ha hb hcop (m := r)
  have heq := mul_binnerBound_eq ha hb hcop (m := r)
  have hr_z : (r : ℤ) < (a : ℤ) * b := by exact_mod_cast hr
  have hnonneg : 0 ≤ (a : ℤ) * binnerRemLeft a b r + (b : ℤ) * binnerRemRight a b r := by
    positivity
  have hlt1 : binnerBound a b r < 1 := by
    by_contra h1
    have : (a : ℤ) * b ≤ ((a : ℤ) * b) * binnerBound a b r :=
      le_mul_of_one_le_right (by positivity) (by omega)
    linarith
  omega

/-- Brown–Chou–Shiue dichotomy: when `Nat.Coprime a b`, `0 < a`, `0 < b`, and
`(r : ℤ) < (a : ℤ) * b - a - b`, the modular sum `a * a'(r) + b * b'(r) + r` equals either
`a * b` or `2 * (a * b)`. -/
theorem bcsCoeff_sum_dichotomy {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hr : (r : ℤ) < (a : ℤ) * b - a - b) :
    a * bcsCoeffLeft a b r + b * bcsCoeffRight a b r + r = a * b ∨
      a * bcsCoeffLeft a b r + b * bcsCoeffRight a b r + r = 2 * (a * b) := by
  have hr_lt : r < a * b := by exact_mod_cast (by omega : (r : ℤ) < (a : ℤ) * b)
  have hsum := bcsCoeff_sum_eq_add_mul_binnerBound ha hb hcop (r := r)
  rcases binnerBound_eq_neg_one_or_zero_of_lt ha hb hcop hr_lt with hM | hM
  · left; rw [hM] at hsum; exact_mod_cast (by linarith : ((a : ℤ) * bcsCoeffLeft a b r +
      (b : ℤ) * bcsCoeffRight a b r + r) = (a : ℤ) * b)
  · right; rw [hM] at hsum; exact_mod_cast (by linarith : ((a : ℤ) * bcsCoeffLeft a b r +
      (b : ℤ) * bcsCoeffRight a b r + r) = 2 * ((a : ℤ) * b))

/-- Brown–Chou–Shiue branch 1: when `(a : ℤ) * b - a - b < (r : ℤ)` and `r < a * b`,
`twoVarSolCount a b (q * (a * b) + r) = q + 1`. -/
theorem twoVarSolCount_eq_succ_of_gt_sub {a b q r n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hr1 : (a : ℤ) * b - a - b < (r : ℤ)) (hr2 : r < a * b)
    (hn : n = q * (a * b) + r) :
    twoVarSolCount a b n = q + 1 := by
  subst hn
  rw [twoVarSolCount_eq_one_add_binnerBound ha hb hcop, binnerBound_mul_add ha hb hcop]
  rcases binnerBound_eq_neg_one_or_zero_of_lt ha hb hcop hr2 with hneg | h0
  · exfalso
    have heq := mul_binnerBound_eq ha hb hcop (m := r)
    have ha1_le : (binnerRemLeft a b r : ℤ) ≤ (b : ℤ) - 1 := by
      have := binnerRemLeft_lt (a := a) (b := b) (m := r) hb; omega
    have hb1_le : (binnerRemRight a b r : ℤ) ≤ (a : ℤ) - 1 := by
      have := binnerRemRight_lt (a := a) (b := b) (m := r) ha; omega
    rw [hneg] at heq; nlinarith
  · rw [h0, add_zero]; omega

/-- Brown–Chou–Shiue branch 2: when `(r : ℤ) = (a : ℤ) * b - a - b`,
`twoVarSolCount a b (q * (a * b) + r) = q`. -/
theorem twoVarSolCount_eq_of_eq_sub {a b q r n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hr : (r : ℤ) = (a : ℤ) * b - a - b)
    (hn : n = q * (a * b) + r) :
    twoVarSolCount a b n = q := by
  subst hn
  rw [twoVarSolCount_eq_one_add_binnerBound ha hb hcop, binnerBound_mul_add ha hb hcop]
  have ha1 : 1 < a := by
    rcases Nat.eq_or_lt_of_le ha with rfl | h
    · simp at hr
    · exact h
  have hb1 : 1 < b := by
    rcases Nat.eq_or_lt_of_le hb with rfl | h
    · simp at hr
    · exact h
  have hleft : b - 1 = binnerRemLeft a b r := by
    refine eq_binnerRemLeft_of_lt_of_modEq hb hcop (by omega) ?_
    rw [hr, Nat.cast_sub hb, Int.modEq_iff_dvd]; exact ⟨-1, by push_cast; ring⟩
  have hright : a - 1 = binnerRemRight a b r := by
    refine eq_binnerRemRight_of_lt_of_modEq ha hcop (by omega) ?_
    rw [hr, Nat.cast_sub ha, Int.modEq_iff_dvd]; exact ⟨-1, by push_cast; ring⟩
  have hM : binnerBound a b r = -1 := by
    apply mul_left_cancel₀ (by positivity : ((a : ℤ) * b) ≠ 0)
    rw [mul_binnerBound_eq ha hb hcop, ← hleft, ← hright, hr, Nat.cast_sub hb, Nat.cast_sub ha]
    push_cast; ring
  rw [hM]; omega

/-- Brown–Chou–Shiue branch 3: when `0 < a`, `0 < b`, `Nat.Coprime a b`, and
`a * bcsCoeffLeft a b r + b * bcsCoeffRight a b r + r = 2 * (a * b)`,
`twoVarSolCount a b (q * (a * b) + r) = q + 1`. -/
theorem twoVarSolCount_eq_succ_of_bcsCoeff_sum {a b q r n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b)
    (hsum : a * bcsCoeffLeft a b r + b * bcsCoeffRight a b r + r = 2 * (a * b))
    (hn : n = q * (a * b) + r) :
    twoVarSolCount a b n = q + 1 := by
  subst hn
  rw [twoVarSolCount_eq_one_add_binnerBound ha hb hcop, binnerBound_mul_add ha hb hcop]
  have hsum_z := bcsCoeff_sum_eq_add_mul_binnerBound ha hb hcop (r := r)
  have hsum_cast : (a : ℤ) * bcsCoeffLeft a b r + (b : ℤ) * bcsCoeffRight a b r + r =
      2 * ((a : ℤ) * b) := by exact_mod_cast hsum
  have hM : binnerBound a b r = 0 :=
    mul_left_cancel₀ (by positivity : ((a : ℤ) * b) ≠ 0) (by linarith)
  rw [hM]; omega

/-- Brown–Chou–Shiue branch 4: when `0 < a`, `0 < b`, `Nat.Coprime a b`, and
`a * bcsCoeffLeft a b r + b * bcsCoeffRight a b r + r = a * b`,
`twoVarSolCount a b (q * (a * b) + r) = q`. -/
theorem twoVarSolCount_eq_of_bcsCoeff_sum {a b q r n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b)
    (hsum : a * bcsCoeffLeft a b r + b * bcsCoeffRight a b r + r = a * b)
    (hn : n = q * (a * b) + r) :
    twoVarSolCount a b n = q := by
  subst hn
  rw [twoVarSolCount_eq_one_add_binnerBound ha hb hcop, binnerBound_mul_add ha hb hcop]
  have hsum_z := bcsCoeff_sum_eq_add_mul_binnerBound ha hb hcop (r := r)
  have hsum_cast : (a : ℤ) * bcsCoeffLeft a b r + (b : ℤ) * bcsCoeffRight a b r + r =
      (a : ℤ) * b := by exact_mod_cast hsum
  have hM : binnerBound a b r = -1 :=
    mul_left_cancel₀ (by positivity : ((a : ℤ) * b) ≠ 0) (by linarith)
  rw [hM]; omega

/-- Combined Brown–Chou–Shiue four-branch piecewise formula for `twoVarSolCount a b n`. -/
theorem twoVarSolCount_bcs_table {a b q r n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hr : r < a * b) (hn : n = q * (a * b) + r) :
    twoVarSolCount a b n =
      if (a : ℤ) * b - a - b < (r : ℤ) then q + 1
      else if (r : ℤ) = (a : ℤ) * b - a - b then q
      else if a * bcsCoeffLeft a b r + b * bcsCoeffRight a b r + r = 2 * (a * b) then q + 1
      else q := by
  split_ifs with hgt heq htwo
  · exact twoVarSolCount_eq_succ_of_gt_sub ha hb hcop hgt hr hn
  · exact twoVarSolCount_eq_of_eq_sub ha hb hcop heq hn
  · exact twoVarSolCount_eq_succ_of_bcsCoeff_sum ha hb hcop htwo hn
  · have hlt : (r : ℤ) < (a : ℤ) * b - a - b := by omega
    exact twoVarSolCount_eq_of_bcsCoeff_sum ha hb hcop
      ((bcsCoeff_sum_dichotomy ha hb hcop hlt).resolve_right htwo) hn

/-- Brown–Chou–Shiue four-branch piecewise formula for `restrictedPartitionCount {a, b} n` when
`a ≠ b`. -/
theorem restrictedPartitionCount_bcs_table {a b q r n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hcop : Nat.Coprime a b) (hr : r < a * b) (hn : n = q * (a * b) + r) :
    restrictedPartitionCount {a, b} n =
      if (a : ℤ) * b - a - b < (r : ℤ) then q + 1
      else if (r : ℤ) = (a : ℤ) * b - a - b then q
      else if a * bcsCoeffLeft a b r + b * bcsCoeffRight a b r + r = 2 * (a * b) then q + 1
      else q := by
  rw [← twoVarSolCount_eq_restrictedPartitionCount ha hb hab n]
  exact twoVarSolCount_bcs_table ha hb hcop hr hn

/-! ### Order-reduction counting formula -/

/-- Existence and uniqueness of `j < Nat.gcd p q` satisfying `(n : ℤ) - l * j ≡ 0 [ZMOD gcd(p, q)]`
whenever `0 < p ∨ 0 < q` and `Nat.Coprime (Nat.gcd p q) l`. -/
theorem existsUnique_mod_gcd_of_coprime {p q l n : ℕ} (hpq : 0 < p ∨ 0 < q)
    (hcop : Nat.Coprime (Nat.gcd p q) l) :
    ∃! j : ℕ, j < Nat.gcd p q ∧ ((n : ℤ) - (l : ℤ) * j) ≡ 0 [ZMOD (Nat.gcd p q : ℤ)] := by
  set u : ℕ := Nat.gcd p q
  have hu_pos : 0 < u := hpq.elim (fun hp ↦ Nat.gcd_pos_of_pos_left q hp)
    (fun hq ↦ Nat.gcd_pos_of_pos_right p hq)
  have hu_int_pos : (0 : ℤ) < u := by exact_mod_cast hu_pos
  set j₀ : ℕ := (((n : ℤ) * Int.gcdA (l : ℤ) (u : ℤ)) % (u : ℤ)).toNat
  have hj₀_nonneg := Int.emod_nonneg ((n : ℤ) * Int.gcdA (l : ℤ) (u : ℤ)) hu_int_pos.ne'
  have hj₀_lt : j₀ < u := toNat_emod_lt _ hu_pos
  have hj₀_mod : ((n : ℤ) - (l : ℤ) * j₀) ≡ 0 [ZMOD (u : ℤ)] := by
    have hj_mod : (j₀ : ℤ) ≡ (n : ℤ) * Int.gcdA (l : ℤ) (u : ℤ) [ZMOD u] := by
      dsimp only [j₀]; rw [Int.toNat_of_nonneg hj₀_nonneg]; exact Int.mod_modEq _ _
    have hl_mod : (l : ℤ) * j₀ ≡ (n : ℤ) [ZMOD u] := by
      refine (hj_mod.mul_left l).trans ?_
      simpa [mul_left_comm] using (bezout_mul_modEq_one hcop.symm).mul_left (n : ℤ)
    simpa using hl_mod.symm.sub_right ((l : ℤ) * j₀)
  refine ⟨j₀, ⟨hj₀_lt, hj₀_mod⟩, ?_⟩
  rintro j ⟨hj_lt, hj_mod⟩
  have hdiff : (l : ℤ) * ((j : ℤ) - j₀) ≡ 0 [ZMOD u] := by
    have hsub := hj₀_mod.sub hj_mod; convert hsub using 1 <;> ring
  have hdvd : (u : ℤ) ∣ (j : ℤ) - j₀ :=
    (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_left
      (by simpa using Int.modEq_zero_iff_dvd.mp hdiff)
  exact eq_zero_of_dvd_sub_of_lt hj_lt hj₀_lt hdvd

/-- Order-reduction summation formula for `threeVarSolCount p q l n` when `0 < p, q, l` and
`Nat.Coprime (Nat.gcd p q) l`. -/
theorem threeVarSolCount_eq_sum_twoVarSolCount_div_gcd {p q l n j : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hl : 0 < l) (hcop : Nat.Coprime (Nat.gcd p q) l) (hj : j < Nat.gcd p q)
    (hmod : ((n : ℤ) - (l : ℤ) * j) ≡ 0 [ZMOD (Nat.gcd p q : ℤ)]) :
    threeVarSolCount p q l n =
      ∑ k ∈ Finset.Icc (0 : ℤ) (((n : ℤ) - (j : ℤ) * l) / ((Nat.gcd p q : ℤ) * l)),
        twoVarSolCount (p / Nat.gcd p q) (q / Nat.gcd p q)
          ((((n : ℤ) - (j : ℤ) * l) / (Nat.gcd p q : ℤ)) - (l : ℤ) * k).toNat := by
  set u : ℕ := Nat.gcd p q
  have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left q hp
  have hul_pos : (0 : ℤ) < (u : ℤ) * l := by positivity
  rw [threeVarSolCount_eq_sum_twoVarSolCount hp hq hl n]
  have hfilter : ∑ z ∈ Finset.range (n / l + 1), twoVarSolCount p q (n - l * z) =
      ∑ z ∈ (Finset.range (n / l + 1)).filter (fun z ↦ u ∣ (n - l * z)),
        twoVarSolCount p q (n - l * z) := by
    symm; refine Finset.sum_filter_of_ne fun z _ hne ↦ ?_
    exact by_contra fun hnot ↦ hne (twoVarSolCount_eq_zero_of_not_gcd_dvd hnot)
  have hstep : ∀ {k : ℤ}, k ∈ Finset.Icc (0 : ℤ) (((n : ℤ) - (j : ℤ) * l) / ((u : ℤ) * l)) →
      l * (u * k.toNat + j) ≤ n ∧ u ∣ (n - l * (u * k.toNat + j)) := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk0, hk_le⟩
    have hmul_le : (u : ℤ) * l * k ≤ (n : ℤ) - (j : ℤ) * l := by
      have := (Int.le_ediv_iff_mul_le hul_pos).mp hk_le; linarith
    have hmul_nat : l * (u * k.toNat + j) ≤ n := by zify; rw [Int.toNat_of_nonneg hk0]; linarith
    have hlj_le : l * j ≤ n := by
      have : 0 ≤ (u : ℤ) * l * k := by positivity
      rw [mul_comm l j]
      exact_mod_cast (by linarith : (j : ℤ) * l ≤ n)
    have hdvd_nj : u ∣ n - l * j := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub hlj_le, Nat.cast_mul]
      exact Int.modEq_zero_iff_dvd.mp hmod
    have heq : n - l * (u * k.toNat + j) = (n - l * j) - u * (l * k.toNat) := by
      have : l * (u * k.toNat + j) = l * j + u * (l * k.toNat) := by ring
      omega
    exact ⟨hmul_nat, heq ▸ Nat.dvd_sub hdvd_nj (dvd_mul_right u _)⟩
  rw [hfilter]; symm
  refine Finset.sum_bij (fun k _ ↦ u * k.toNat + j) ?_ ?_ ?_ ?_
  · intro k hk
    rcases hstep hk with ⟨hmul_nat, hz_dvd⟩
    refine Finset.mem_filter.mpr ⟨?_, hz_dvd⟩
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hl]
    simpa [mul_comm] using hmul_nat
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := (Finset.mem_Icc.mp hk₁).1; have h2 := (Finset.mem_Icc.mp hk₂).1
    have hnat : k₁.toNat = k₂.toNat := Nat.eq_of_mul_eq_mul_left hu_pos (by omega)
    omega
  · intro z hz; rcases Finset.mem_filter.mp hz with ⟨hz_range, hz_dvd⟩
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hl] at hz_range
    have hlz_le : l * z ≤ n := by simpa [mul_comm] using hz_range
    have hz_mod : ((n : ℤ) - (l : ℤ) * z) ≡ 0 [ZMOD (u : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd, ← Nat.cast_mul l z, ← Nat.cast_sub hlz_le]
      exact Int.natCast_dvd_natCast.mpr hz_dvd
    have hdiff : (l : ℤ) * ((z : ℤ) - j) ≡ 0 [ZMOD (u : ℤ)] := by
      have hsub := hmod.sub hz_mod; convert hsub using 1 <;> ring
    have hdvd_zj : (u : ℤ) ∣ (z : ℤ) - j :=
      (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_left
        (by simpa using Int.modEq_zero_iff_dvd.mp hdiff)
    have hj_le_z : j ≤ z := by
      by_contra hlt_z; obtain ⟨t, ht⟩ := hdvd_zj
      have ht_le : t ≤ -1 := by
        by_contra ht0; have : 0 ≤ (u : ℤ) * t := mul_nonneg (by positivity) (by omega); omega
      have : (u : ℤ) * t ≤ -(u : ℤ) := by nlinarith
      omega
    have hdvd_sub : (u : ℤ) ∣ ((z - j : ℕ) : ℤ) := by rw [Nat.cast_sub hj_le_z]; exact hdvd_zj
    obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mp hdvd_sub
    refine ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨Int.natCast_nonneg k, ?_⟩, ?_⟩
    · rw [Int.le_ediv_iff_mul_le hul_pos]
      have hmul_z : (u : ℤ) * k = (z : ℤ) - j := by exact_mod_cast hk.symm
      zify at hlz_le; nlinarith
    · simp only [Int.toNat_natCast]; omega
  · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk0, hk_le⟩
    rcases hstep hk with ⟨hmul_nat, hu_dvd_sub⟩
    have hmul_le : (u : ℤ) * l * k ≤ (n : ℤ) - (j : ℤ) * l := by
      have := (Int.le_ediv_iff_mul_le hul_pos).mp hk_le; linarith
    rw [twoVarSolCount_div_of_dvd hu_pos (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q)
      hu_dvd_sub]
    congr 1
    have hdvd_nj_z : (u : ℤ) ∣ (n : ℤ) - (j : ℤ) * l := by
      convert Int.modEq_zero_iff_dvd.mp hmod using 1; ring
    have hdiv_z : ((n : ℤ) - (j : ℤ) * l) = (u : ℤ) * (((n : ℤ) - (j : ℤ) * l) / (u : ℤ)) :=
      (Int.mul_ediv_cancel' hdvd_nj_z).symm
    have hnonneg : 0 ≤ (((n : ℤ) - (j : ℤ) * l) / (u : ℤ)) - (l : ℤ) * k := by
      have : (u : ℤ) * (l * k) ≤ (u : ℤ) * (((n : ℤ) - (j : ℤ) * l) / (u : ℤ)) := by
        rw [← hdiv_z]; linarith
      exact sub_nonneg.mpr ((mul_le_mul_iff_right₀ (by exact_mod_cast hu_pos)).mp this)
    have h1 : (u : ℤ) * ((n - l * (u * k.toNat + j)) / u : ℕ) =
        (n : ℤ) - (l : ℤ) * (u * k.toNat + j) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hu_dvd_sub, Nat.cast_sub hmul_nat]; push_cast; rfl
    apply Nat.cast_injective (R := ℤ); rw [Int.toNat_of_nonneg hnonneg]
    apply mul_left_cancel₀ (by positivity : (u : ℤ) ≠ 0)
    rw [h1, mul_sub, ← hdiv_z, Int.toNat_of_nonneg hk0]; ring

private lemma div_gcd_pos_and_ne {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    0 < p / Nat.gcd p q ∧ 0 < q / Nat.gcd p q ∧ p / Nat.gcd p q ≠ q / Nat.gcd p q := by
  have hu_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
  refine ⟨Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)) hu_pos,
    Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)) hu_pos, fun h ↦ ?_⟩
  have heq := congrArg (Nat.gcd p q * ·) h
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left p q),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)] at heq
  exact hpq heq

/-- Restricted-partition order-reduction counting formula when `p ≠ q`. -/
theorem threeVarSolCount_eq_sum_restrictedPartitionCount_div_gcd {p q l n j : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hl : 0 < l) (hpq : p ≠ q) (hcop : Nat.Coprime (Nat.gcd p q) l)
    (hj : j < Nat.gcd p q) (hmod : ((n : ℤ) - (l : ℤ) * j) ≡ 0 [ZMOD (Nat.gcd p q : ℤ)]) :
    threeVarSolCount p q l n =
      ∑ k ∈ Finset.Icc (0 : ℤ) (((n : ℤ) - (j : ℤ) * l) / ((Nat.gcd p q : ℤ) * l)),
        restrictedPartitionCount {p / Nat.gcd p q, q / Nat.gcd p q}
          ((((n : ℤ) - (j : ℤ) * l) / (Nat.gcd p q : ℤ)) - (l : ℤ) * k).toNat := by
  rw [threeVarSolCount_eq_sum_twoVarSolCount_div_gcd hp hq hl hcop hj hmod]
  rcases div_gcd_pos_and_ne hp hq hpq with ⟨hpu, hqu, hne⟩
  exact Finset.sum_congr rfl fun _ _ ↦ twoVarSolCount_eq_restrictedPartitionCount hpu hqu hne _

/-- Sharpness of `p ≠ q` in the order-reduction partition formula: on `(p, q, l, n) = (2, 2, 3, 4)`
(satisfying `0 < p ≤ q ≤ l` and `gcd(p, q, l) = 1`), `threeVarSolCount 2 2 3 4 = 3` while the
`restrictedPartitionCount` sum equals `1`. -/
theorem threeVarSolCount_two_two_three_four_ne_sum_restrictedPartitionCount :
    (0 < (2 : ℕ) ∧ (2 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 3 ∧ Nat.gcd (Nat.gcd 2 2) 3 = 1) ∧
      (0 : ℕ) < Nat.gcd 2 2 ∧
      ((4 : ℤ) - (3 : ℤ) * 0) ≡ 0 [ZMOD (Nat.gcd 2 2 : ℤ)] ∧
      threeVarSolCount 2 2 3 4 = 3 ∧
      (∑ k ∈ Finset.Icc (0 : ℤ) (((4 : ℤ) - (0 : ℤ) * 3) / ((Nat.gcd 2 2 : ℤ) * 3)),
        restrictedPartitionCount {2 / Nat.gcd 2 2, 2 / Nat.gcd 2 2}
          ((((4 : ℤ) - (0 : ℤ) * 3) / (Nat.gcd 2 2 : ℤ)) - (3 : ℤ) * k).toNat) = 1 ∧
      (3 : ℕ) ≠ 1 := by
  have hsol := threeVarSolCount_two_two_three_four_ne_restrictedPartitionCount.1
  have hpart1 : restrictedPartitionCount {1, 1} 2 = 1 :=
    twoVarSolCount_one_one_two_ne_restrictedPartitionCount.2.1
  have hsum : (∑ k ∈ Finset.Icc (0 : ℤ) (((4 : ℤ) - (0 : ℤ) * 3) / ((Nat.gcd 2 2 : ℤ) * 3)),
      restrictedPartitionCount {2 / Nat.gcd 2 2, 2 / Nat.gcd 2 2}
        ((((4 : ℤ) - (0 : ℤ) * 3) / (Nat.gcd 2 2 : ℤ)) - (3 : ℤ) * k).toNat) = 1 := by
    rw [show (((4 : ℤ) - (0 : ℤ) * 3) / ((Nat.gcd 2 2 : ℤ) * 3)) = 0 by decide]
    simp only [Finset.Icc_self, Finset.sum_singleton, show Nat.gcd 2 2 = 2 by decide,
      Nat.div_self (by decide : 0 < 2)]
    simpa [Int.cast_ofNat] using hpart1
  exact ⟨by decide, by decide, by decide, hsol, hsum, by decide⟩

/-! ### Modular slice parametrization -/

/-- Least nonnegative integer `a₁(z)` solving `p * a₁ ≡ n - z * l [ZMOD q]` when `0 < p, q`,
`z * l ≤ n`, and `Nat.gcd p q ∣ (n - z * l)`. -/
def sliceRemLeft (p q l n z : ℕ) : ℕ :=
  binnerRemLeft (p / Nat.gcd p q) (q / Nat.gcd p q) ((n - z * l) / Nat.gcd p q)

theorem sliceRemLeft_def (p q l n z : ℕ) : sliceRemLeft p q l n z =
    binnerRemLeft (p / Nat.gcd p q) (q / Nat.gcd p q) ((n - z * l) / Nat.gcd p q) := by rfl

/-- Least nonnegative integer `b₁(z)` solving `q * b₁ ≡ n - z * l [ZMOD p]` when `0 < p, q`,
`z * l ≤ n`, and `Nat.gcd p q ∣ (n - z * l)`. -/
def sliceRemRight (p q l n z : ℕ) : ℕ := sliceRemLeft q p l n z

theorem sliceRemRight_def (p q l n z : ℕ) : sliceRemRight p q l n z = sliceRemLeft q p l n z := by
  rfl

/-- Slice upper parameter `max (-1) (gcd(p, q) * (n - z * l - p * a₁(z) - q * b₁(z)) / (p * q))`.
-/
def sliceMaxIndex (p q l n z : ℕ) : ℤ :=
  max (-1)
    (((Nat.gcd p q : ℤ) * ((n : ℤ) - (z : ℤ) * l - (p : ℤ) * sliceRemLeft p q l n z -
      (q : ℤ) * sliceRemRight p q l n z)) / ((p : ℤ) * q))

theorem sliceMaxIndex_def (p q l n z : ℕ) : sliceMaxIndex p q l n z =
    max (-1)
      (((Nat.gcd p q : ℤ) * ((n : ℤ) - (z : ℤ) * l - (p : ℤ) * sliceRemLeft p q l n z -
        (q : ℤ) * sliceRemRight p q l n z)) / ((p : ℤ) * q)) := by rfl

/-- Identification of `sliceRemRight` with `binnerRemRight` on reduced parameters. -/
theorem sliceRemRight_eq_binnerRemRight (p q l n z : ℕ) :
    sliceRemRight p q l n z =
      binnerRemRight (p / Nat.gcd p q) (q / Nat.gcd p q) ((n - z * l) / Nat.gcd p q) := by
  rw [sliceRemRight_def, sliceRemLeft_def, binnerRemRight_def, Nat.gcd_comm]

/-- Strict upper bound `sliceRemLeft p q l n z < q / Nat.gcd p q` for `0 < q`. -/
theorem sliceRemLeft_lt {p q l n z : ℕ} (hq : 0 < q) :
    sliceRemLeft p q l n z < q / Nat.gcd p q := by
  rw [sliceRemLeft_def]
  exact binnerRemLeft_lt
    (Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)) (Nat.gcd_pos_of_pos_right p hq))

/-- Strict upper bound `sliceRemRight p q l n z < p / Nat.gcd p q` for `0 < p`. -/
theorem sliceRemRight_lt {p q l n z : ℕ} (hp : 0 < p) :
    sliceRemRight p q l n z < p / Nat.gcd p q := by
  rw [sliceRemRight_def, Nat.gcd_comm]; exact sliceRemLeft_lt hp

private lemma modEq_div_gcd_iff {p q m a : ℕ} (hpq : 0 < p ∨ 0 < q)
    (hdvd : Nat.gcd p q ∣ m) :
    (p : ℤ) * a ≡ m [ZMOD q] ↔
      ((p / Nat.gcd p q : ℕ) : ℤ) * a ≡ ((m / Nat.gcd p q : ℕ) : ℤ)
        [ZMOD (q / Nat.gcd p q : ℕ)] := by
  set u : ℕ := Nat.gcd p q
  have hu_pos : 0 < u := hpq.elim (fun hp ↦ Nat.gcd_pos_of_pos_left q hp)
    (fun hq ↦ Nat.gcd_pos_of_pos_right p hq)
  have hp_eq : (p : ℤ) = (u : ℤ) * (p / u : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
  have hq_eq : (q : ℤ) = (u : ℤ) * (q / u : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm
  have hm_eq : (m : ℤ) = (u : ℤ) * (m / u : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hnum : (m : ℤ) - (p : ℤ) * a = (u : ℤ) * (((m / u : ℕ) : ℤ) - (p / u : ℕ) * a) := by
    rw [hm_eq, hp_eq]; ring
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, hnum, hq_eq]
  exact Int.mul_dvd_mul_iff_left (by positivity)

/-- `sliceRemLeft p q l n z` is the least nonnegative integer `a₁` satisfying
`(p : ℤ) * a₁ ≡ (n : ℤ) - z * l [ZMOD q]`. -/
theorem isLeast_sliceRemLeft {p q l n z : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hz : z * l ≤ n) (hdvd : Nat.gcd p q ∣ (n - z * l)) :
    IsLeast {a₁ : ℕ | (p : ℤ) * a₁ ≡ (n : ℤ) - z * l [ZMOD q]} (sliceRemLeft p q l n z) := by
  set u : ℕ := Nat.gcd p q
  have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left q hp
  have hqu_pos : 0 < q / u := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)) hu_pos
  have hleast := isLeast_binnerRemLeft (m := (n - z * l) / u) hqu_pos
    (Nat.coprime_div_gcd_div_gcd hu_pos)
  have hset : {a₁ : ℕ | (p : ℤ) * a₁ ≡ (n : ℤ) - z * l [ZMOD q]} =
      {a₁ : ℕ | ((p / u : ℕ) : ℤ) * a₁ ≡ ((n - z * l) / u : ℕ) [ZMOD (q / u : ℕ)]} := by
    ext a₁; simp only [Set.mem_ofPred_eq]
    rw [show (n : ℤ) - (z : ℤ) * l = (((n - z * l : ℕ) : ℤ)) by rw [Nat.cast_sub hz, Nat.cast_mul]]
    exact modEq_div_gcd_iff (Or.inl hp) hdvd
  rw [hset, sliceRemLeft_def]; exact hleast

/-- `sliceRemRight p q l n z` is the least nonnegative integer `b₁` satisfying
`(q : ℤ) * b₁ ≡ (n : ℤ) - z * l [ZMOD p]`. -/
theorem isLeast_sliceRemRight {p q l n z : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hz : z * l ≤ n) (hdvd : Nat.gcd p q ∣ (n - z * l)) :
    IsLeast {b₁ : ℕ | (q : ℤ) * b₁ ≡ (n : ℤ) - z * l [ZMOD p]} (sliceRemRight p q l n z) := by
  rw [sliceRemRight_def]
  exact isLeast_sliceRemLeft hq hp hz (Nat.gcd_comm p q ▸ hdvd)

private lemma sliceRemLeft_eq_of_lt_of_modEq {p q l n z a₁ : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hz : z * l ≤ n) (hdvd : Nat.gcd p q ∣ (n - z * l)) (ha₁ : a₁ < q / Nat.gcd p q)
    (hmod : (p : ℤ) * a₁ ≡ (n : ℤ) - z * l [ZMOD q]) : sliceRemLeft p q l n z = a₁ := by
  have hu_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
  have hqu_pos : 0 < q / Nat.gcd p q :=
    Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)) hu_pos
  rw [show (n : ℤ) - (z : ℤ) * l = (((n - z * l : ℕ) : ℤ)) by rw [Nat.cast_sub hz, Nat.cast_mul],
    modEq_div_gcd_iff (Or.inl hp) hdvd] at hmod
  exact (eq_binnerRemLeft_of_lt_of_modEq hqu_pos (Nat.coprime_div_gcd_div_gcd hu_pos)
    ha₁ hmod).symm

private lemma sliceRemRight_eq_of_lt_of_modEq {p q l n z b₁ : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hz : z * l ≤ n) (hdvd : Nat.gcd p q ∣ (n - z * l)) (hb₁ : b₁ < p / Nat.gcd p q)
    (hmod : (q : ℤ) * b₁ ≡ (n : ℤ) - z * l [ZMOD p]) : sliceRemRight p q l n z = b₁ := by
  rw [sliceRemRight_def]
  exact sliceRemLeft_eq_of_lt_of_modEq hq hp hz (Nat.gcd_comm p q ▸ hdvd)
    (Nat.gcd_comm p q ▸ hb₁) hmod

private lemma div_gcd_pos_and_coprime {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    0 < Nat.gcd p q ∧ 0 < p / Nat.gcd p q ∧ 0 < q / Nat.gcd p q ∧
      Nat.Coprime (p / Nat.gcd p q) (q / Nat.gcd p q) := by
  have hu_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
  exact ⟨hu_pos, Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)) hu_pos,
    Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)) hu_pos,
    Nat.coprime_div_gcd_div_gcd hu_pos⟩

private lemma gcd_mul_sub_sliceRem_eq {p q l n z : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hz : z * l ≤ n) (hdvd : Nat.gcd p q ∣ (n - z * l)) :
    (Nat.gcd p q : ℤ) * ((n : ℤ) - (z : ℤ) * l - (p : ℤ) * sliceRemLeft p q l n z -
        (q : ℤ) * sliceRemRight p q l n z) =
      ((p : ℤ) * q) *
        binnerBound (p / Nat.gcd p q) (q / Nat.gcd p q) ((n - z * l) / Nat.gcd p q) := by
  rcases div_gcd_pos_and_coprime hp hq with ⟨_, hpu_pos, hqu_pos, hcop⟩
  set u : ℕ := Nat.gcd p q
  have hp_eq : (p : ℤ) = (u : ℤ) * (p / u : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
  have hq_eq : (q : ℤ) = (u : ℤ) * (q / u : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm
  have hm_eq : (n : ℤ) - (z : ℤ) * l = (u : ℤ) * ((n - z * l) / u : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_sub hz]; exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hmul := mul_binnerBound_eq hpu_pos hqu_pos hcop (m := (n - z * l) / u)
  rw [← sliceRemLeft_def, ← sliceRemRight_eq_binnerRemRight] at hmul
  calc (u : ℤ) * ((n : ℤ) - (z : ℤ) * l - (p : ℤ) * sliceRemLeft p q l n z -
        (q : ℤ) * sliceRemRight p q l n z)
      = ((u : ℤ) * u) * (((n - z * l) / u : ℕ) - (p / u : ℕ) * sliceRemLeft p q l n z -
          (q / u : ℕ) * sliceRemRight p q l n z) := by rw [hm_eq, hp_eq, hq_eq]; ring
    _ = ((u : ℤ) * u) * (((p / u : ℕ) * (q / u : ℕ) : ℤ) *
          binnerBound (p / u) (q / u) ((n - z * l) / u)) := by rw [hmul]
    _ = ((p : ℤ) * q) * binnerBound (p / u) (q / u) ((n - z * l) / u) := by
        rw [hp_eq, hq_eq]; ring

/-- Exact divisibility `(p * q : ℤ) ∣ gcd(p, q) * (n - z * l - p * a₁(z) - q * b₁(z))`. -/
theorem mul_dvd_gcd_mul_sub_sliceRem {p q l n z : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hz : z * l ≤ n) (hdvd : Nat.gcd p q ∣ (n - z * l)) :
    ((p : ℤ) * q) ∣ (Nat.gcd p q : ℤ) * ((n : ℤ) - (z : ℤ) * l -
      (p : ℤ) * sliceRemLeft p q l n z - (q : ℤ) * sliceRemRight p q l n z) := by
  rw [gcd_mul_sub_sliceRem_eq hp hq hz hdvd]; exact dvd_mul_right _ _

/-- Identification of `sliceMaxIndex p q l n z` with `binnerBound` on the reduced equation. -/
theorem sliceMaxIndex_eq_binnerBound {p q l n z : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hz : z * l ≤ n) (hdvd : Nat.gcd p q ∣ (n - z * l)) :
    sliceMaxIndex p q l n z =
      binnerBound (p / Nat.gcd p q) (q / Nat.gcd p q) ((n - z * l) / Nat.gcd p q) := by
  rcases div_gcd_pos_and_coprime hp hq with ⟨_, hpu_pos, hqu_pos, hcop⟩
  rw [sliceMaxIndex_def, gcd_mul_sub_sliceRem_eq hp hq hz hdvd,
    Int.mul_ediv_cancel_left _ (by positivity)]
  exact max_eq_right (neg_one_le_binnerBound hpu_pos hqu_pos hcop)

/-- Explicit division formula for `sliceMaxIndex p q l n z` when `0 < p, q`, `z * l ≤ n`, and
`Nat.gcd p q ∣ (n - z * l)`. -/
theorem sliceMaxIndex_eq_div {p q l n z : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hz : z * l ≤ n) (hdvd : Nat.gcd p q ∣ (n - z * l)) :
    sliceMaxIndex p q l n z =
      ((Nat.gcd p q : ℤ) * ((n : ℤ) - (z : ℤ) * l - (p : ℤ) * sliceRemLeft p q l n z -
        (q : ℤ) * sliceRemRight p q l n z)) / ((p : ℤ) * q) := by
  rw [sliceMaxIndex_eq_binnerBound hp hq hz hdvd, gcd_mul_sub_sliceRem_eq hp hq hz hdvd,
    Int.mul_ediv_cancel_left _ (by positivity)]

/-- Universal lower bound `-1 ≤ sliceMaxIndex p q l n z`. -/
theorem neg_one_le_sliceMaxIndex (p q l n z : ℕ) : -1 ≤ sliceMaxIndex p q l n z := by
  rw [sliceMaxIndex_def]; exact le_max_left _ _

/-- Order-reduction counting formula (two-variable form) without coprimality restrictions:
`threeVarSolCount p q l n` sums `twoVarSolCount (p / u) (q / u) ((n - z * l) / u)` over
`0 ≤ z ≤ n / l` with `Nat.gcd p q ∣ (n - z * l)`. -/
theorem threeVarSolCount_eq_sum_filter_twoVarSolCount {p q l : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hl : 0 < l) (n : ℕ) :
    threeVarSolCount p q l n =
      ∑ z ∈ (Finset.range (n / l + 1)).filter (fun z ↦ Nat.gcd p q ∣ (n - z * l)),
        twoVarSolCount (p / Nat.gcd p q) (q / Nat.gcd p q) ((n - z * l) / Nat.gcd p q) := by
  have hu_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
  rw [threeVarSolCount_eq_sum_twoVarSolCount hp hq hl n]
  have hfilter : ∑ z ∈ Finset.range (n / l + 1), twoVarSolCount p q (n - l * z) =
      ∑ z ∈ (Finset.range (n / l + 1)).filter (fun z ↦ Nat.gcd p q ∣ (n - z * l)),
        twoVarSolCount p q (n - l * z) := by
    symm; refine Finset.sum_filter_of_ne fun z _ hne ↦ ?_
    exact by_contra fun hnot ↦ hne
      (by rw [mul_comm l z]; exact twoVarSolCount_eq_zero_of_not_gcd_dvd hnot)
  rw [hfilter]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [mul_comm l z]
  exact twoVarSolCount_div_of_dvd hu_pos (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q)
    (Finset.mem_filter.mp hz).2

/-- Order-reduction counting formula (restricted-partition form) when `p ≠ q`. -/
theorem threeVarSolCount_eq_sum_filter_restrictedPartitionCount {p q l : ℕ} (hp : 0 < p)
    (hq : 0 < q) (hl : 0 < l) (hpq : p ≠ q) (n : ℕ) :
    threeVarSolCount p q l n =
      ∑ z ∈ (Finset.range (n / l + 1)).filter (fun z ↦ Nat.gcd p q ∣ (n - z * l)),
        restrictedPartitionCount {p / Nat.gcd p q, q / Nat.gcd p q}
          ((n - z * l) / Nat.gcd p q) := by
  rw [threeVarSolCount_eq_sum_filter_twoVarSolCount hp hq hl n]
  rcases div_gcd_pos_and_ne hp hq hpq with ⟨hpu, hqu, hne⟩
  exact Finset.sum_congr rfl fun _ _ ↦ twoVarSolCount_eq_restrictedPartitionCount hpu hqu hne _

/-- Modular slice counting formula: `threeVarSolCount p q l n` equals
`∑ (1 + sliceMaxIndex p q l n z).toNat` over `0 ≤ z ≤ n / l` with `Nat.gcd p q ∣ (n - z * l)`. -/
theorem threeVarSolCount_eq_sum_filter_sliceMaxIndex {p q l : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hl : 0 < l) (n : ℕ) :
    threeVarSolCount p q l n =
      ∑ z ∈ (Finset.range (n / l + 1)).filter (fun z ↦ Nat.gcd p q ∣ (n - z * l)),
        (1 + sliceMaxIndex p q l n z).toNat := by
  rw [threeVarSolCount_eq_sum_filter_twoVarSolCount hp hq hl n]
  rcases div_gcd_pos_and_coprime hp hq with ⟨_, hpu_pos, hqu_pos, hcop⟩
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rcases Finset.mem_filter.mp hz with ⟨hz_range, hdvd⟩
  rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hl] at hz_range
  rw [twoVarSolCount_eq_one_add_binnerBound hpu_pos hqu_pos hcop,
    sliceMaxIndex_eq_binnerBound hp hq hz_range hdvd]

/-- Integer-cast modular slice counting formula: `(threeVarSolCount p q l n : ℤ)` equals
`∑ (1 + sliceMaxIndex p q l n z)` over `0 ≤ z ≤ n / l` with `Nat.gcd p q ∣ (n - z * l)`. -/
theorem threeVarSolCount_cast_int_eq_sum_filter_sliceMaxIndex {p q l : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hl : 0 < l) (n : ℕ) :
    (threeVarSolCount p q l n : ℤ) =
      ∑ z ∈ (Finset.range (n / l + 1)).filter (fun z ↦ Nat.gcd p q ∣ (n - z * l)),
        (1 + sliceMaxIndex p q l n z) := by
  rw [threeVarSolCount_eq_sum_filter_sliceMaxIndex hp hq hl n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hnonneg : 0 ≤ 1 + sliceMaxIndex p q l n z := by
    have := neg_one_le_sliceMaxIndex p q l n z; omega
  exact Int.toNat_of_nonneg hnonneg

/-- Complete modular slice characterization of `threeVarSolSet p q l n`. -/
theorem mem_threeVarSolSet_iff_sliceMaxIndex {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l)
    {n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ threeVarSolSet p q l n ↔
      ∃ z ∈ (Finset.range (n / l + 1)).filter (fun z ↦ Nat.gcd p q ∣ (n - z * l)),
        ∃ i ∈ Finset.Icc (0 : ℤ) (sliceMaxIndex p q l n z),
          (s.1 : ℤ) = ((q / Nat.gcd p q : ℕ) : ℤ) * i + sliceRemLeft p q l n z ∧
            (s.2.1 : ℤ) = (sliceMaxIndex p q l n z - i) * ((p / Nat.gcd p q : ℕ) : ℤ) +
              sliceRemRight p q l n z ∧
            s.2.2 = z := by
  rcases div_gcd_pos_and_coprime hp hq with ⟨hu_pos, hpu_pos, hqu_pos, hcop⟩
  have hp_eq : Nat.gcd p q * (p / Nat.gcd p q) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hq_eq : Nat.gcd p q * (q / Nat.gcd p q) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  rw [mem_threeVarSolSet_iff]
  constructor
  · intro hsum
    have hzl : s.2.2 * l ≤ n := by rw [mul_comm]; omega
    have hz_range : s.2.2 ∈ Finset.range (n / l + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hl]; exact hzl
    have hdvd : Nat.gcd p q ∣ n - s.2.2 * l := by
      rw [show n - s.2.2 * l = p * s.1 + q * s.2.1 by rw [mul_comm s.2.2 l]; omega]
      exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left p q) _)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right p q) _)
    have h2 : (s.1, s.2.1) ∈
        twoVarSolSet (p / Nat.gcd p q) (q / Nat.gcd p q) ((n - s.2.2 * l) / Nat.gcd p q) := by
      rw [mem_twoVarSolSet_iff]; apply Nat.eq_of_mul_eq_mul_left hu_pos; dsimp only
      calc Nat.gcd p q * ((p / Nat.gcd p q) * s.1 + (q / Nat.gcd p q) * s.2.1)
          = (Nat.gcd p q * (p / Nat.gcd p q)) * s.1 +
              (Nat.gcd p q * (q / Nat.gcd p q)) * s.2.1 := by ring
        _ = n - s.2.2 * l := by rw [hp_eq, hq_eq, mul_comm s.2.2 l]; omega
        _ = Nat.gcd p q * ((n - s.2.2 * l) / Nat.gcd p q) := (Nat.mul_div_cancel' hdvd).symm
    obtain ⟨i, hi, hx, hy⟩ := (mem_twoVarSolSet_iff_binner hpu_pos hqu_pos hcop).mp h2
    dsimp only at hx hy
    rw [← sliceMaxIndex_eq_binnerBound hp hq hzl hdvd] at hi hy
    rw [← sliceRemLeft_def] at hx; rw [← sliceRemRight_eq_binnerRemRight] at hy
    exact ⟨s.2.2, Finset.mem_filter.mpr ⟨hz_range, hdvd⟩, i, hi, hx, hy, rfl⟩
  · rintro ⟨z, hz, i, hi, hx, hy, hz_eq⟩
    rcases Finset.mem_filter.mp hz with ⟨hz_range, hdvd⟩
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hl] at hz_range
    simp only [sliceMaxIndex_eq_binnerBound hp hq hz_range hdvd, sliceRemLeft_def,
      sliceRemRight_eq_binnerRemRight] at hi hx hy
    have h2 := (mem_twoVarSolSet_iff_binner hpu_pos hqu_pos hcop (s := (s.1, s.2.1))).mpr
      ⟨i, hi, hx, hy⟩
    rw [mem_twoVarSolSet_iff] at h2; dsimp only at h2
    have hmul := congrArg (Nat.gcd p q * ·) h2
    have hsum2 : p * s.1 + q * s.2.1 = n - z * l := by
      calc p * s.1 + q * s.2.1
          = Nat.gcd p q * ((p / Nat.gcd p q) * s.1 + (q / Nat.gcd p q) * s.2.1) := by
              have : (Nat.gcd p q * (p / Nat.gcd p q)) * s.1 +
                  (Nat.gcd p q * (q / Nat.gcd p q)) * s.2.1 = p * s.1 + q * s.2.1 := by
                rw [hp_eq, hq_eq]
              linarith
        _ = n - z * l := by rw [hmul, Nat.mul_div_cancel' hdvd]
    rw [hz_eq, mul_comm l z]; omega

/-- Finset parametrization of `threeVarSolFinset p q l n` via `sliceMaxIndex`. -/
theorem threeVarSolFinset_eq_biUnion_sliceMaxIndex {p q l : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hl : 0 < l) (n : ℕ) :
    threeVarSolFinset p q l n =
      ((Finset.range (n / l + 1)).filter (fun z ↦ Nat.gcd p q ∣ (n - z * l))).biUnion fun z ↦
        (Finset.Icc (0 : ℤ) (sliceMaxIndex p q l n z)).image fun i ↦
          ((((q / Nat.gcd p q : ℕ) : ℤ) * i + sliceRemLeft p q l n z).toNat,
            ((sliceMaxIndex p q l n z - i) * ((p / Nat.gcd p q : ℕ) : ℤ) +
              sliceRemRight p q l n z).toNat,
            z) := by
  ext ⟨x, y, w⟩
  rw [mem_threeVarSolFinset_iff_of_pos hp hq hl, ← mem_threeVarSolSet_iff,
    mem_threeVarSolSet_iff_sliceMaxIndex hp hq hl, Finset.mem_biUnion]
  constructor
  · rintro ⟨z, hz, i, hi, hx, hy, hw⟩; dsimp only at hx hy hw
    refine ⟨z, hz, Finset.mem_image.mpr ⟨i, hi, Prod.ext ?_ (Prod.ext ?_ hw.symm)⟩⟩
    · apply Nat.cast_injective (R := ℤ)
      rw [← hx, Int.toNat_of_nonneg (Nat.cast_nonneg x)]
    · apply Nat.cast_injective (R := ℤ)
      rw [← hy, Int.toNat_of_nonneg (Nat.cast_nonneg y)]
  · rintro ⟨z, hz, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨i, hi, hprod⟩
    rcases Prod.mk.inj hprod with ⟨hx, hyw⟩; rcases Prod.mk.inj hyw with ⟨hy, hw⟩
    have hi' := Finset.mem_Icc.mp hi
    have hx0 : 0 ≤ ((q / Nat.gcd p q : ℕ) : ℤ) * i + sliceRemLeft p q l n z := by
      have := hi'.1; positivity
    have hy0 : 0 ≤ (sliceMaxIndex p q l n z - i) * ((p / Nat.gcd p q : ℕ) : ℤ) +
        sliceRemRight p q l n z := by
      have := sub_nonneg.mpr hi'.2; positivity
    exact ⟨z, hz, i, hi, by dsimp only; rw [← hx, Int.toNat_of_nonneg hx0],
      by dsimp only; rw [← hy, Int.toNat_of_nonneg hy0], hw.symm⟩

/-! ### McNugget `(6, 9, 20)` residue formulas, errata witnesses, and worked examples -/

/-- `(6, 9, 20)` order-reduction formula when `n % 3 = 0`. -/
theorem threeVarSolCount_six_nine_twenty_of_mod_three_eq_zero {n : ℕ} (hn : n % 3 = 0) :
    threeVarSolCount 6 9 20 n =
      ∑ k ∈ Finset.Icc (0 : ℤ) ((n : ℤ) / 60),
        restrictedPartitionCount {2, 3} (((n : ℤ) / 3) - 20 * k).toNat := by
  have hmod : ((n : ℤ) - (20 : ℤ) * 0) ≡ 0 [ZMOD (Nat.gcd 6 9 : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]; change (3 : ℤ) ∣ (n : ℤ) - 20 * 0; omega
  simpa [show Nat.gcd 6 9 = 3 by decide] using
    threeVarSolCount_eq_sum_restrictedPartitionCount_div_gcd (p := 6) (q := 9) (l := 20) (n := n)
      (j := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hmod

/-- `(6, 9, 20)` order-reduction formula when `n % 3 = 1`. -/
theorem threeVarSolCount_six_nine_twenty_of_mod_three_eq_one {n : ℕ} (hn : n % 3 = 1) :
    threeVarSolCount 6 9 20 n =
      ∑ k ∈ Finset.Icc (0 : ℤ) (((n : ℤ) - 40) / 60),
        restrictedPartitionCount {2, 3} ((((n : ℤ) - 40) / 3) - 20 * k).toNat := by
  have hmod : ((n : ℤ) - (20 : ℤ) * 2) ≡ 0 [ZMOD (Nat.gcd 6 9 : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]; change (3 : ℤ) ∣ (n : ℤ) - 20 * 2; omega
  simpa [show Nat.gcd 6 9 = 3 by decide] using
    threeVarSolCount_eq_sum_restrictedPartitionCount_div_gcd (p := 6) (q := 9) (l := 20) (n := n)
      (j := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hmod

/-- `(6, 9, 20)` order-reduction formula when `n % 3 = 2`. -/
theorem threeVarSolCount_six_nine_twenty_of_mod_three_eq_two {n : ℕ} (hn : n % 3 = 2) :
    threeVarSolCount 6 9 20 n =
      ∑ k ∈ Finset.Icc (0 : ℤ) (((n : ℤ) - 20) / 60),
        restrictedPartitionCount {2, 3} ((((n : ℤ) - 20) / 3) - 20 * k).toNat := by
  have hmod : ((n : ℤ) - (20 : ℤ) * 1) ≡ 0 [ZMOD (Nat.gcd 6 9 : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]; change (3 : ℤ) ∣ (n : ℤ) - 20 * 1; omega
  simpa [show Nat.gcd 6 9 = 3 by decide] using
    threeVarSolCount_eq_sum_restrictedPartitionCount_div_gcd (p := 6) (q := 9) (l := 20) (n := n)
      (j := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hmod

private lemma sliceMaxIndex_six_nine_twenty_aux {n z : ℕ} {rhs : ℤ}
    (hz : z * 20 ≤ n) (hdvd : 3 ∣ (n - z * 20))
    (hrhs : ((n : ℤ) - (z : ℤ) * 20 - 6 * sliceRemLeft 6 9 20 n z -
      9 * sliceRemRight 6 9 20 n z) = rhs) :
    sliceMaxIndex 6 9 20 n z = rhs / 18 := by
  rw [sliceMaxIndex_eq_div (by decide) (by decide) hz (by simpa [show Nat.gcd 6 9 = 3 by decide])]
  have hnum : ((Nat.gcd 6 9 : ℕ) : ℤ) * ((n : ℤ) - (z : ℤ) * ((20 : ℕ) : ℤ) -
      ((6 : ℕ) : ℤ) * sliceRemLeft 6 9 20 n z -
      ((9 : ℕ) : ℤ) * sliceRemRight 6 9 20 n z) = 3 * rhs := by
    rw [← hrhs, show (Nat.gcd 6 9 : ℤ) = 3 by decide]; push_cast; ring
  have hden : (((6 : ℕ) : ℤ) * ((9 : ℕ) : ℤ)) = 3 * 18 := by norm_num
  rw [hnum, hden]; exact Int.mul_ediv_mul_of_pos _ _ (by decide)

/-- Slice index `M(3 * k)` for `6x + 9y + 20z = 3 * r` when `k ≤ r / 20`. -/
theorem sliceMaxIndex_six_nine_twenty_mod_zero {r k : ℕ} (hk : k ≤ r / 20) :
    sliceMaxIndex 6 9 20 (3 * r) (3 * k) =
      (3 * (r : ℤ) - 60 * k - 6 * sliceRemLeft 6 9 20 (3 * r) (3 * k) -
        9 * sliceRemRight 6 9 20 (3 * r) (3 * k)) / 18 := by
  have hk_le : 20 * k ≤ r := by
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mp hk; linarith
  exact sliceMaxIndex_six_nine_twenty_aux (by omega) (by omega) (by push_cast; ring)

/-- Slice index `M(3 * k + 2)` for `6x + 9y + 20z = 3 * r + 1` when `13 ≤ r` and
`k ≤ (r - 13) / 20`. -/
theorem sliceMaxIndex_six_nine_twenty_mod_one {r k : ℕ} (hr : 13 ≤ r) (hk : k ≤ (r - 13) / 20) :
    sliceMaxIndex 6 9 20 (3 * r + 1) (3 * k + 2) =
      (3 * (r : ℤ) - 60 * k - 39 - 6 * sliceRemLeft 6 9 20 (3 * r + 1) (3 * k + 2) -
        9 * sliceRemRight 6 9 20 (3 * r + 1) (3 * k + 2)) / 18 := by
  have hk_le : 20 * k ≤ r - 13 := by
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mp hk; linarith
  exact sliceMaxIndex_six_nine_twenty_aux (by omega) (by omega) (by push_cast; ring)

/-- Repaired slice index `M(3 * k + 1)` for `6x + 9y + 20z = 3 * r + 2` when `6 ≤ r` and
`k ≤ (r - 6) / 20` (with `- 18` rather than `- 39`). -/
theorem sliceMaxIndex_six_nine_twenty_mod_two {r k : ℕ} (hr : 6 ≤ r) (hk : k ≤ (r - 6) / 20) :
    sliceMaxIndex 6 9 20 (3 * r + 2) (3 * k + 1) =
      (3 * (r : ℤ) - 60 * k - 18 - 6 * sliceRemLeft 6 9 20 (3 * r + 2) (3 * k + 1) -
        9 * sliceRemRight 6 9 20 (3 * r + 2) (3 * k + 1)) / 18 := by
  have hk_le : 20 * k ≤ r - 6 := by
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mp hk; linarith
  exact sliceMaxIndex_six_nine_twenty_aux (by omega) (by omega) (by push_cast; ring)

private lemma sliceParams_six_nine_twenty {n z a₁ b₁ : ℕ} {M : ℤ}
    (hz : z * 20 ≤ n) (hdvd : 3 ∣ (n - z * 20))
    (ha₁ : a₁ < 3) (hmodA : (6 : ℤ) * a₁ ≡ (n : ℤ) - z * 20 [ZMOD 9])
    (hb₁ : b₁ < 2) (hmodB : (9 : ℤ) * b₁ ≡ (n : ℤ) - z * 20 [ZMOD 6])
    (hM : (n : ℤ) - (z : ℤ) * 20 - 6 * a₁ - 9 * b₁ = 18 * M) :
    sliceRemLeft 6 9 20 n z = a₁ ∧
      sliceRemRight 6 9 20 n z = b₁ ∧
      sliceMaxIndex 6 9 20 n z = M := by
  have ha := sliceRemLeft_eq_of_lt_of_modEq (p := 6) (q := 9) (l := 20) (n := n) (z := z)
    (by decide) (by decide) hz (by simpa [show Nat.gcd 6 9 = 3 by decide])
    (by simp [show Nat.gcd 6 9 = 3 by decide]; omega) hmodA
  have hb := sliceRemRight_eq_of_lt_of_modEq (p := 6) (q := 9) (l := 20) (n := n) (z := z)
    (by decide) (by decide) hz (by simpa [show Nat.gcd 6 9 = 3 by decide])
    (by simp [show Nat.gcd 6 9 = 3 by decide]; omega) hmodB
  have hm := sliceMaxIndex_six_nine_twenty_aux hz hdvd (by rw [ha, hb, hM])
  rw [hm, Int.mul_ediv_cancel_left _ (by decide)]
  exact ⟨ha, hb, rfl⟩

/-- Unreduced-modulus erratum witness on `n = 39` (`r = 13, k = 0`): the least `a₁ : ℕ` solving
`6 * a₁ ≡ 39 [ZMOD 3]` is `0`, whereas `sliceRemLeft 6 9 20 39 0 = 2`, and `39 - 6 * 0 - 9 * 1 = 30`
is not divisible by `18` (`30 / 18 ≠ 1 = sliceMaxIndex 6 9 20 39 0`). -/
theorem six_nine_twenty_unreduced_modulus_counterexample :
    IsLeast {a₁ : ℕ | (6 : ℤ) * a₁ ≡ (39 : ℤ) [ZMOD 3]} 0 ∧
      sliceRemLeft 6 9 20 39 0 = 2 ∧
      ¬ ((18 : ℤ) ∣ ((39 : ℤ) - 6 * 0 - 9 * sliceRemRight 6 9 20 39 0)) ∧
      ((39 : ℚ) - 6 * 0 - 9 * sliceRemRight 6 9 20 39 0) / 18 ≠ 1 ∧
      sliceMaxIndex 6 9 20 39 0 = 1 := by
  have hp := sliceParams_six_nine_twenty (n := 39) (z := 0) (a₁ := 2) (b₁ := 1) (M := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hp with ⟨ha1, hb1, hM⟩
  exact ⟨⟨by decide, fun _ _ ↦ Nat.zero_le _⟩, ha1,
    by rw [hb1]; decide, by rw [hb1]; norm_num, hM⟩

/-- Minus-39 typo erratum witness on `n = 50` (`r = 16, k = 0`): `3 * 16 - 39 - 6 * 2 - 9 * 0 = -3`
is not divisible by `18`, whereas `sliceRemLeft 6 9 20 50 1 = 2`,
`sliceRemRight 6 9 20 50 1 = 0`, and `sliceMaxIndex 6 9 20 50 1 = 1`. -/
theorem six_nine_twenty_minus_39_typo_counterexample :
    ¬ ((18 : ℤ) ∣ (3 * (16 : ℤ) - 39 - 6 * sliceRemLeft 6 9 20 50 1 -
        9 * sliceRemRight 6 9 20 50 1)) ∧
      (3 * (16 : ℚ) - 39 - 6 * sliceRemLeft 6 9 20 50 1 -
        9 * sliceRemRight 6 9 20 50 1) / 18 ≠ 1 ∧
      sliceRemLeft 6 9 20 50 1 = 2 ∧
      sliceRemRight 6 9 20 50 1 = 0 ∧
      sliceMaxIndex 6 9 20 50 1 = 1 := by
  have hp := sliceParams_six_nine_twenty (n := 50) (z := 1) (a₁ := 2) (b₁ := 0) (M := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hp with ⟨ha1, hb1, hM⟩
  exact ⟨by rw [ha1, hb1]; decide, by rw [ha1, hb1]; norm_num, ha1, hb1, hM⟩

/-- Erratum witness for `6x + 9y + 20z = 84`: `(1, 2, 1)` and `(4, 0, 1)` are not solutions,
whereas `(1, 2, 3)` and `(4, 0, 3)` belong to `threeVarSolSet 6 9 20 84`. -/
theorem six_nine_twenty_84_z_one_typo_counterexample :
    (1, 2, 1) ∉ threeVarSolSet 6 9 20 84 ∧
      (4, 0, 1) ∉ threeVarSolSet 6 9 20 84 ∧
      (1, 2, 3) ∈ threeVarSolSet 6 9 20 84 ∧
      (4, 0, 3) ∈ threeVarSolSet 6 9 20 84 := by
  simp only [mem_threeVarSolSet_iff]; decide

private lemma threeVarSolFinset_six_nine_twenty_single_slice {n z a₁ b₁ : ℕ} {M : ℤ}
    (hfilt : (Finset.range (n / 20 + 1)).filter (fun w ↦ 3 ∣ (n - w * 20)) = {z})
    (ha₁ : sliceRemLeft 6 9 20 n z = a₁) (hb₁ : sliceRemRight 6 9 20 n z = b₁)
    (hM : sliceMaxIndex 6 9 20 n z = M) :
    threeVarSolFinset 6 9 20 n =
      (Finset.Icc (0 : ℤ) M).image fun i ↦
        (((3 : ℤ) * i + (a₁ : ℤ)).toNat, ((M - i) * 2 + (b₁ : ℤ)).toNat, z) := by
  rw [threeVarSolFinset_eq_biUnion_sliceMaxIndex (by decide) (by decide) (by decide) n,
    show Nat.gcd 6 9 = 3 by decide, hfilt, Finset.singleton_biUnion, ha₁, hb₁, hM]
  norm_num

/-- Concrete solution finset for `6x + 9y + 20z = 39`: `{(2, 3, 0), (5, 1, 0)}`. -/
theorem threeVarSolFinset_six_nine_twenty_39 :
    threeVarSolFinset 6 9 20 39 = {(2, 3, 0), (5, 1, 0)} := by
  have hp := sliceParams_six_nine_twenty (n := 39) (z := 0) (a₁ := 2) (b₁ := 1) (M := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hp with ⟨ha1, hb1, hM⟩
  rw [threeVarSolFinset_six_nine_twenty_single_slice (by decide) ha1 hb1 hM]; decide

/-- Solution count `threeVarSolCount 6 9 20 39 = 2`. -/
theorem threeVarSolCount_six_nine_twenty_39 : threeVarSolCount 6 9 20 39 = 2 := by
  rw [threeVarSolCount_eq_card_finset (by decide) (by decide) (by decide),
    threeVarSolFinset_six_nine_twenty_39]
  decide

/-- Concrete solution finset for `6x + 9y + 20z = 46`: `{(1, 0, 2)}`. -/
theorem threeVarSolFinset_six_nine_twenty_46 :
    threeVarSolFinset 6 9 20 46 = {(1, 0, 2)} := by
  have hp := sliceParams_six_nine_twenty (n := 46) (z := 2) (a₁ := 1) (b₁ := 0) (M := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hp with ⟨ha1, hb1, hM⟩
  rw [threeVarSolFinset_six_nine_twenty_single_slice (by decide) ha1 hb1 hM]; decide

/-- Solution count `threeVarSolCount 6 9 20 46 = 1`. -/
theorem threeVarSolCount_six_nine_twenty_46 : threeVarSolCount 6 9 20 46 = 1 := by
  rw [threeVarSolCount_eq_card_finset (by decide) (by decide) (by decide),
    threeVarSolFinset_six_nine_twenty_46]
  decide

/-- Concrete solution finset for `6x + 9y + 20z = 50`: `{(2, 2, 1), (5, 0, 1)}`. -/
theorem threeVarSolFinset_six_nine_twenty_50 :
    threeVarSolFinset 6 9 20 50 = {(2, 2, 1), (5, 0, 1)} := by
  have hp := sliceParams_six_nine_twenty (n := 50) (z := 1) (a₁ := 2) (b₁ := 0) (M := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hp with ⟨ha1, hb1, hM⟩
  rw [threeVarSolFinset_six_nine_twenty_single_slice (by decide) ha1 hb1 hM]; decide

/-- Solution count `threeVarSolCount 6 9 20 50 = 2`. -/
theorem threeVarSolCount_six_nine_twenty_50 : threeVarSolCount 6 9 20 50 = 2 := by
  rw [threeVarSolCount_eq_card_finset (by decide) (by decide) (by decide),
    threeVarSolFinset_six_nine_twenty_50]
  decide

/-- Worked count `restrictedPartitionCount {2, 3} 28 = 5`. -/
theorem restrictedPartitionCount_two_three_28 : restrictedPartitionCount {2, 3} 28 = 5 := by
  rw [← twoVarSolCount_eq_restrictedPartitionCount (by decide) (by decide) (by decide),
    twoVarSolCount_eq_card_finset (by decide) (by decide), binner_two_three_28.2.2.2.2]
  decide

/-- Worked count `restrictedPartitionCount {2, 3} 8 = 2`. -/
theorem restrictedPartitionCount_two_three_8 : restrictedPartitionCount {2, 3} 8 = 2 := by
  rw [← twoVarSolCount_eq_restrictedPartitionCount (by decide) (by decide) (by decide)]
  exact twoVarSolCount_eq_succ_of_gt_sub (a := 2) (b := 3) (q := 1) (r := 2) (n := 8)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) rfl

/-- Worked evaluation `threeVarSolCount 6 9 20 84 = 7`. -/
theorem threeVarSolCount_six_nine_twenty_84 : threeVarSolCount 6 9 20 84 = 7 := by
  rw [threeVarSolCount_six_nine_twenty_of_mod_three_eq_zero (by decide)]
  have hIcc : Finset.Icc (0 : ℤ) (((84 : ℕ) : ℤ) / 60) = {0, 1} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  norm_num [restrictedPartitionCount_two_three_28, restrictedPartitionCount_two_three_8]

/-- Concrete slice parameters for `5x + 7y + 11z = 71` at `z = 5`: `a₁(5) = 6`, `b₁(5) = 3`, and
`M(5) = -1` (`(16 - 5 * 6 - 7 * 3) / 35 = -1 < 0`). -/
theorem sliceParams_five_seven_eleven_71_z5 :
    sliceRemLeft 5 7 11 71 5 = 6 ∧
      sliceRemRight 5 7 11 71 5 = 3 ∧
      sliceMaxIndex 5 7 11 71 5 = -1 := by
  have ha : sliceRemLeft 5 7 11 71 5 = 6 :=
    sliceRemLeft_eq_of_lt_of_modEq (p := 5) (q := 7) (l := 11) (n := 71) (z := 5)
      (by decide) (by decide) (by decide) (by decide)
      (by simp [show Nat.gcd 5 7 = 1 by decide]) (by decide)
  have hb : sliceRemRight 5 7 11 71 5 = 3 :=
    sliceRemRight_eq_of_lt_of_modEq (p := 5) (q := 7) (l := 11) (n := 71) (z := 5)
      (by decide) (by decide) (by decide) (by decide)
      (by simp [show Nat.gcd 5 7 = 1 by decide]) (by decide)
  have hM : sliceMaxIndex 5 7 11 71 5 = -1 := by
    rw [sliceMaxIndex_def, ha, hb]
    decide
  exact ⟨ha, hb, hM⟩

end Papers.arxiv_2106_11449
