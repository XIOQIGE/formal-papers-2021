module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Factorials and Legendre's
   three-square theorem", arXiv:2101.01567, https://arxiv.org/abs/2101.01567. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2101_01567.MainTheorem

/-!
# Section 2 Applications, Infinite Families, and Uniform-Parity Heuristic

Formalization of the Section 2 Remarks (lines 275–324, including Table `\ref{tablez}`) of Rob
Burns, *Factorials and Legendre's three-square theorem* (`arXiv:2101.01567v1`,
https://arxiv.org/abs/2101.01567), proved under standard Lean axioms, together with compiling
counterexamples and sharp repairs for two minor intermediate prose slips in lines 294 and 296.

## Main declarations

- `Papers.arxiv_2101_01567.multiplicity_two_factorial_two_pow_add`,
  `Papers.arxiv_2101_01567.alpha3_two_pow_add`,
  `Papers.arxiv_2101_01567.alpha5_two_pow_add`,
  `Papers.arxiv_2101_01567.fourFreePart_two_pow_add_zmod_eight`,
  `Papers.arxiv_2101_01567.fourFreePart_two_pow_add_mod_eight`,
  `Papers.arxiv_2101_01567.fourFreePart_two_pow_four_add_four_mod_eight`: classification of the
  $4$-free part modulo $8$ for $n = 2^k + w$ ($k \ge 5$, $0 \le w < 8$) and sharpness at $k = 4$.
- `Papers.arxiv_2101_01567.three_dvd_two_mul_sixteen_pow_sub_one`,
  `Papers.arxiv_2101_01567.two_thirds_sixteen_pow_sub_one_eq_sum`,
  `Papers.arxiv_2101_01567.multiplicity_two_factorial_two_thirds_sixteen_pow`,
  `Papers.arxiv_2101_01567.alpha3_two_thirds_sixteen_pow`,
  `Papers.arxiv_2101_01567.alpha5_two_thirds_sixteen_pow`,
  `Papers.arxiv_2101_01567.not_isSumThreeSquares_factorial_two_thirds_sixteen_pow`,
  `Papers.arxiv_2101_01567.not_exists_int_sq_add_sq_add_sq_factorial_two_thirds_sixteen_pow`,
  `Papers.arxiv_2101_01567.errata_two_thirds_sum_upper_index_counterexample`: the infinite
  non-three-square factorial family $n = \frac{2}{3}(16^k - 1)$ ($k \ge 1$) and the geometric-sum
  upper-index counterexample.
- `Papers.arxiv_2101_01567.five_dvd_four_mul_sixteen_pow_sub_one`,
  `Papers.arxiv_2101_01567.four_fifths_sixteen_pow_sub_one_eq_sum`,
  `Papers.arxiv_2101_01567.four_fifths_sixteen_pow_odd_sub_one_eq_sum`,
  `Papers.arxiv_2101_01567.multiplicity_two_factorial_four_fifths_sixteen_pow`,
  `Papers.arxiv_2101_01567.alpha3_four_fifths_sixteen_pow`,
  `Papers.arxiv_2101_01567.alpha5_four_fifths_sixteen_pow`,
  `Papers.arxiv_2101_01567.not_isSumThreeSquares_factorial_four_fifths_sixteen_pow`,
  `Papers.arxiv_2101_01567.not_exists_int_sq_add_sq_add_sq_factorial_four_fifths_sixteen_pow`:
  the infinite non-three-square factorial family $n = \frac{4}{5}(16^{2k+1} - 1)$ ($k \ge 0$).
- `Papers.arxiv_2101_01567.multiplicity_two_factorial_two_mul`,
  `Papers.arxiv_2101_01567.even_multiplicity_two_factorial_two_mul_iff`,
  `Papers.arxiv_2101_01567.alpha3_two_mul_of_four_dvd`,
  `Papers.arxiv_2101_01567.alpha5_two_mul_of_four_dvd`,
  `Papers.arxiv_2101_01567.fourFreePart_two_mul_zmod_eight_of_four_dvd`,
  `Papers.arxiv_2101_01567.fourFreePart_two_mul_mod_eight_of_four_dvd`,
  `Papers.arxiv_2101_01567.not_isSumThreeSquares_factorial_two_mul_of_four_dvd`,
  `Papers.arxiv_2101_01567.errata_doubling_gamma_counterexample`: doubling invariance modulo $8$
  when $4 \mid n$ and the counterexample showing $\nu_2((2n)!) = \nu_2(n!) + n \ne \nu_2(n!)$.
- `Papers.arxiv_2101_01567.even_multiplicity_two_factorial_add_36_mul_two_pow`,
  `Papers.arxiv_2101_01567.alpha3_add_36_mul_two_pow`,
  `Papers.arxiv_2101_01567.alpha5_add_36_mul_two_pow`,
  `Papers.arxiv_2101_01567.fourFreePart_add_36_mul_two_pow_zmod_eight`,
  `Papers.arxiv_2101_01567.fourFreePart_add_36_mul_two_pow_mod_eight`,
  `Papers.arxiv_2101_01567.not_isSumThreeSquares_factorial_add_36_mul_two_pow`: invariance
  modulo $8$ under prefixing $(100100)_2 = 36$ above bit $r$.
- `Papers.arxiv_2101_01567.parityResidueModEight`,
  `Papers.arxiv_2101_01567.fourFreePart_zmod_eight_eq_parityResidueModEight`,
  `Papers.arxiv_2101_01567.card_parityResidueModEight_eq`,
  `Papers.arxiv_2101_01567.proportion_parityResidueModEight_eq`: uniform-parity heuristic model
  and exact Table `\ref{tablez}` proportions ($1/8$, $1/4$, and $0$).

## Source correspondence

* `factorial.tex`, Section 2 Remarks (lines 275–324):
  * Lines 279–290 ($n = 2^k + w$): `multiplicity_two_factorial_two_pow_add`, `alpha3_two_pow_add`,
    `alpha5_two_pow_add`, `fourFreePart_two_pow_add_zmod_eight`,
    `fourFreePart_two_pow_add_mod_eight`, `fourFreePart_two_pow_four_add_four_mod_eight`.
  * Line 294, first family ($n = \frac{2}{3}(16^k - 1)$): `three_dvd_two_mul_sixteen_pow_sub_one`,
    `two_thirds_sixteen_pow_sub_one_eq_sum`, `multiplicity_two_factorial_two_thirds_sixteen_pow`,
    `alpha3_two_thirds_sixteen_pow`, `alpha5_two_thirds_sixteen_pow`,
    `not_isSumThreeSquares_factorial_two_thirds_sixteen_pow`,
    `not_exists_int_sq_add_sq_add_sq_factorial_two_thirds_sixteen_pow`,
    `errata_two_thirds_sum_upper_index_counterexample`.
  * Line 294, second family ($n = \frac{4}{5}(16^{2k+1} - 1)$):
    `five_dvd_four_mul_sixteen_pow_sub_one`, `four_fifths_sixteen_pow_sub_one_eq_sum`,
    `four_fifths_sixteen_pow_odd_sub_one_eq_sum`,
    `multiplicity_two_factorial_four_fifths_sixteen_pow`, `alpha3_four_fifths_sixteen_pow`,
    `alpha5_four_fifths_sixteen_pow`, `not_isSumThreeSquares_factorial_four_fifths_sixteen_pow`,
    `not_exists_int_sq_add_sq_add_sq_factorial_four_fifths_sixteen_pow`.
  * Line 296 (doubling when $4 \mid n$): `multiplicity_two_factorial_two_mul`,
    `even_multiplicity_two_factorial_two_mul_iff`, `alpha3_two_mul_of_four_dvd`,
    `alpha5_two_mul_of_four_dvd`, `fourFreePart_two_mul_zmod_eight_of_four_dvd`,
    `fourFreePart_two_mul_mod_eight_of_four_dvd`,
    `not_isSumThreeSquares_factorial_two_mul_of_four_dvd`,
    `errata_doubling_gamma_counterexample`.
  * Line 298 (prefixing $36 \cdot 2^{r+1}$): `even_multiplicity_two_factorial_add_36_mul_two_pow`,
    `alpha3_add_36_mul_two_pow`, `alpha5_add_36_mul_two_pow`,
    `fourFreePart_add_36_mul_two_pow_zmod_eight`, `fourFreePart_add_36_mul_two_pow_mod_eight`,
    `not_isSumThreeSquares_factorial_add_36_mul_two_pow`.
  * Lines 302–320 (Table `\ref{tablez}` uniform-parity model): `parityResidueModEight`,
    `fourFreePart_zmod_eight_eq_parityResidueModEight`, `card_parityResidueModEight_eq`,
    `proportion_parityResidueModEight_eq`.

## Formalization Notes

Two minor intermediate prose slips in `arXiv:2101.01567v1` (lines 294 and 296) are documented with
compiling counterexamples and sharp repairs:
1. Line 294 writes $\frac{2}{3}(16^k - 1) = (1010)_2 \times \sum_{i = 0}^k 16^i$ instead of
   $\sum_{i = 0}^{k - 1} 16^i$ (`errata_two_thirds_sum_upper_index_counterexample`, repaired by
   `two_thirds_sixteen_pow_sub_one_eq_sum`).
2. Line 296 writes that doubling $n$ divisible by $4$ "has no effect on the values of $\gamma$,
   $\alpha_3$ and $\alpha_5$"; in fact $\nu_2((2n)!) = \nu_2(n!) + n$, which preserves the parity
   of $\gamma$ rather than its value (`errata_doubling_gamma_counterexample`, repaired by
   `multiplicity_two_factorial_two_mul` and `even_multiplicity_two_factorial_two_mul_iff`).
-/

public section

namespace Papers.arxiv_2101_01567

section BlockBinaryHelpers

private lemma add_two_pow_mul_lt {a b s B : ℕ} (ha : a < 2 ^ s) (hb : b < 2 ^ B) :
    a + 2 ^ s * b < 2 ^ (s + B) := by
  have hb1 : b + 1 ≤ 2 ^ B := hb
  calc a + 2 ^ s * b < 2 ^ s + 2 ^ s * b := by omega
    _ = 2 ^ s * (b + 1) := by ring
    _ ≤ 2 ^ s * 2 ^ B := Nat.mul_le_mul_left (2 ^ s) hb1
    _ = 2 ^ (s + B) := (pow_add 2 s B).symm

private lemma binaryDigit_add_two_pow_mul_of_lt {a b s j : ℕ} (hj : j < s) :
    binaryDigit (a + 2 ^ s * b) j = binaryDigit a j := by
  rw [binaryDigit_def, binaryDigit_def]
  have hs : 2 ^ s = 2 ^ j * (2 * 2 ^ (s - j - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hs, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos zero_lt_two j),
    show 2 * 2 ^ (s - j - 1) * b = 2 * (2 ^ (s - j - 1) * b) by ring,
    Nat.add_mul_mod_self_left]

private lemma binaryDigit_add_two_pow_mul_add {a b s j : ℕ} (ha : a < 2 ^ s) :
    binaryDigit (a + 2 ^ s * b) (s + j) = binaryDigit b j := by
  rw [binaryDigit_def, binaryDigit_def, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (pow_pos zero_lt_two s),
    Nat.div_eq_zero_iff.mpr (Or.inr ha), zero_add]

private lemma tsum_binaryDigit_add_two_pow_mul {a b s : ℕ} (ha : a < 2 ^ s) :
    (∑' j : ℕ, binaryDigit (a + 2 ^ s * b) j) =
      (∑' j : ℕ, binaryDigit a j) + (∑' j : ℕ, binaryDigit b j) := by
  have hlt : a + 2 ^ s * b < 2 ^ (s + b) := add_two_pow_mul_lt ha Nat.lt_two_pow_self
  rw [tsum_binaryDigit_eq_sum_range hlt, Finset.sum_range_add,
    tsum_binaryDigit_eq_sum_range ha, tsum_binaryDigit_eq_sum_range Nat.lt_two_pow_self]
  congr 1
  · exact Finset.sum_congr rfl fun j hj ↦
      binaryDigit_add_two_pow_mul_of_lt (Finset.mem_range.mp hj)
  · exact Finset.sum_congr rfl fun j _ ↦ binaryDigit_add_two_pow_mul_add ha

private lemma multiplicity_two_factorial_add_two_pow_mul {a b s : ℕ} (ha : a < 2 ^ s) :
    multiplicity 2 (a + 2 ^ s * b).factorial =
      multiplicity 2 a.factorial + (2 ^ s - 1) * b + multiplicity 2 b.factorial := by
  rw [multiplicity_two_factorial_eq_sub_tsum_binaryDigit,
    multiplicity_two_factorial_eq_sub_tsum_binaryDigit,
    multiplicity_two_factorial_eq_sub_tsum_binaryDigit,
    tsum_binaryDigit_add_two_pow_mul ha]
  have hle_a : (∑' j : ℕ, binaryDigit a j) ≤ a := tsum_binaryDigit_le a
  have hle_b : (∑' j : ℕ, binaryDigit b j) ≤ b := tsum_binaryDigit_le b
  have hpow : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hmul : (2 ^ s - 1) * b + b = 2 ^ s * b := by
    calc (2 ^ s - 1) * b + b = (2 ^ s - 1 + 1) * b := by ring
      _ = 2 ^ s * b := by rw [Nat.sub_add_cancel hpow]
  omega

private lemma threeBitWindow_add_two_pow_mul_add {a b s j : ℕ} (ha : a < 2 ^ s) :
    threeBitWindow (a + 2 ^ s * b) (s + j) = threeBitWindow b j := by
  rw [threeBitWindow_eq_div_mod_eight, threeBitWindow_eq_div_mod_eight, pow_add,
    ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (pow_pos zero_lt_two s),
    Nat.div_eq_zero_iff.mpr (Or.inr ha), zero_add]

private lemma threeBitWindow_add_two_pow_mul_of_add_three_le {a b s j : ℕ} (hj : j + 3 ≤ s) :
    threeBitWindow (a + 2 ^ s * b) j = threeBitWindow a j := by
  rw [threeBitWindow_eq_div_mod_eight, threeBitWindow_eq_div_mod_eight]
  have hs : 2 ^ s = 2 ^ j * (8 * 2 ^ (s - j - 3)) := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, ← pow_add]; congr 1; omega
  rw [hs, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos zero_lt_two j),
    show 8 * 2 ^ (s - j - 3) * b = 8 * (2 ^ (s - j - 3) * b) by ring,
    Nat.add_mul_mod_self_left]

private lemma threeBitWindow_add_two_pow_mul_of_four_dvd {a b s j : ℕ}
    (hb : 4 ∣ b) (hj : j < s) :
    threeBitWindow (a + 2 ^ s * b) j = threeBitWindow a j := by
  obtain ⟨q, rfl⟩ := hb
  rw [threeBitWindow_eq_div_mod_eight, threeBitWindow_eq_div_mod_eight]
  have hs : 2 ^ s = 2 ^ j * (2 * 2 ^ (s - j - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hmul : 2 ^ s * (4 * q) = 2 ^ j * (8 * (2 ^ (s - j - 1) * q)) := by
    rw [hs]; ring
  rw [hmul, Nat.add_mul_div_left _ _ (pow_pos zero_lt_two j), Nat.add_mul_mod_self_left]

private lemma card_filter_threeBitWindow_add_two_pow_mul_of_four_dvd {a b s : ℕ}
    (ha : a < 2 ^ s) (hb : 4 ∣ b) (S : Finset ℕ) :
    ((Finset.range (s + b)).filter (fun j ↦ threeBitWindow (a + 2 ^ s * b) j ∈ S)).card =
      ((Finset.range s).filter (fun j ↦ threeBitWindow a j ∈ S)).card +
        ((Finset.range b).filter (fun j ↦ threeBitWindow b j ∈ S)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun j hj ↦ by
      rw [threeBitWindow_add_two_pow_mul_of_four_dvd hb (Finset.mem_range.mp hj)]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [threeBitWindow_add_two_pow_mul_add ha]

private lemma alpha3_add_two_pow_mul_of_four_dvd {a b s : ℕ} (ha : a < 2 ^ s) (hb : 4 ∣ b) :
    alpha3 (a + 2 ^ s * b) = alpha3 a + alpha3 b := by
  rw [alpha3_eq_card_filter_range (add_two_pow_mul_lt ha Nat.lt_two_pow_self),
    alpha3_eq_card_filter_range ha, alpha3_eq_card_filter_range Nat.lt_two_pow_self]
  exact card_filter_threeBitWindow_add_two_pow_mul_of_four_dvd ha hb {3, 4}

private lemma alpha5_add_two_pow_mul_of_four_dvd {a b s : ℕ} (ha : a < 2 ^ s) (hb : 4 ∣ b) :
    alpha5 (a + 2 ^ s * b) = alpha5 a + alpha5 b := by
  rw [alpha5_eq_card_filter_range (add_two_pow_mul_lt ha Nat.lt_two_pow_self),
    alpha5_eq_card_filter_range ha, alpha5_eq_card_filter_range Nat.lt_two_pow_self]
  exact card_filter_threeBitWindow_add_two_pow_mul_of_four_dvd ha hb {5, 6}

private lemma mod_eight_eq_of_zmod_eq {x r : ℕ} (hr : r < 8)
    (h : (x : ZMod 8) = (r : ZMod 8)) : x % 8 = r := by
  have hmod : Nat.ModEq 8 x r := (ZMod.natCast_eq_natCast_iff x r 8).mp h
  rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hmod
  exact hmod

end BlockBinaryHelpers

section RemarkTwoPowAdd

/-- Dyadic valuation formula for $(2^k + w)!$ when $k \ge 5$ and $w < 8$:
$\nu_2((2^k + w)!) = (2^k - 1) + \nu_2(w!)$. -/
theorem multiplicity_two_factorial_two_pow_add {k w : ℕ} (hk : 5 ≤ k) (hw : w < 8) :
    multiplicity 2 (2 ^ k + w).factorial = (2 ^ k - 1) + multiplicity 2 w.factorial := by
  have h8 : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right zero_lt_two (by omega)
  have hw_lt : w < 2 ^ k := lt_of_lt_of_le hw h8
  have hrew : 2 ^ k + w = w + 2 ^ k * 1 := by ring
  rw [hrew, multiplicity_two_factorial_add_two_pow_mul hw_lt, mul_one, Nat.factorial_one,
    multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1), add_zero, add_comm]

private lemma card_filter_threeBitWindow_two_pow_add {k w : ℕ} (hk : 5 ≤ k) (hw : w < 8)
    (S : Finset ℕ) :
    ((Finset.range (k + 1)).filter (fun j ↦ threeBitWindow (2 ^ k + w) j ∈ S)).card =
      ((Finset.range (k - 2)).filter (fun j ↦ threeBitWindow w j ∈ S)).card +
        ((if 4 ∈ S then 1 else 0) + (if 2 ∈ S then 1 else 0) + (if 1 ∈ S then 1 else 0)) := by
  have hrew : 2 ^ k + w = w + 2 ^ k * 1 := by ring
  have hk_split : k + 1 = (k - 2) + 3 := by omega
  have hw2 : w < 2 ^ (k - 2) := lt_of_lt_of_le hw
    (Nat.pow_le_pow_right zero_lt_two (by omega) : 2 ^ 3 ≤ 2 ^ (k - 2))
  have hw1 : w < 2 ^ (k - 1) := lt_of_lt_of_le hw
    (Nat.pow_le_pow_right zero_lt_two (by omega) : 2 ^ 3 ≤ 2 ^ (k - 1))
  have hw0 : w < 2 ^ k := lt_of_lt_of_le hw
    (Nat.pow_le_pow_right zero_lt_two (by omega) : 2 ^ 3 ≤ 2 ^ k)
  have hwin_k2 : threeBitWindow (2 ^ k + w) (k - 2) = 4 := by
    rw [threeBitWindow_eq_div_mod_eight,
      show 2 ^ k = 2 ^ (k - 2) * 4 by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega,
      add_comm, Nat.add_mul_div_left _ _ (pow_pos zero_lt_two _),
      Nat.div_eq_zero_iff.mpr (Or.inr hw2), zero_add]
  have hwin_k1 : threeBitWindow (2 ^ k + w) (k - 1) = 2 := by
    rw [threeBitWindow_eq_div_mod_eight,
      show 2 ^ k = 2 ^ (k - 1) * 2 by rw [← pow_succ]; congr 1; omega,
      add_comm, Nat.add_mul_div_left _ _ (pow_pos zero_lt_two _),
      Nat.div_eq_zero_iff.mpr (Or.inr hw1), zero_add]
  have hwin_k0 : threeBitWindow (2 ^ k + w) k = 1 := by
    rw [threeBitWindow_eq_div_mod_eight, show 2 ^ k + w = w + 2 ^ k * 1 by ring,
      Nat.add_mul_div_left _ _ (pow_pos zero_lt_two _),
      Nat.div_eq_zero_iff.mpr (Or.inr hw0), zero_add]
  simp only [Finset.card_filter]
  rw [hk_split, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k - 2 := Finset.mem_range.mp hj
    rw [hrew, threeBitWindow_add_two_pow_mul_of_add_three_le (by omega)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      add_zero, show k - 2 + 1 = k - 1 by omega, show k - 2 + 2 = k by omega,
      hwin_k2, hwin_k1, hwin_k0]

/-- Sliding window count $\alpha_3(2^k + w) = \alpha_3(w) + 1$ for $k \ge 5$ and $w < 8$. -/
theorem alpha3_two_pow_add {k w : ℕ} (hk : 5 ≤ k) (hw : w < 8) :
    alpha3 (2 ^ k + w) = alpha3 w + 1 := by
  have hw_lt : w < 2 ^ k := lt_of_lt_of_le hw
    (Nat.pow_le_pow_right zero_lt_two (by omega) : 2 ^ 3 ≤ 2 ^ k)
  have hlt : 2 ^ k + w < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hw2 : w < 2 ^ (k - 2) := lt_of_lt_of_le hw
    (Nat.pow_le_pow_right zero_lt_two (by omega) : 2 ^ 3 ≤ 2 ^ (k - 2))
  rw [alpha3_eq_card_filter_range hlt, alpha3_eq_card_filter_range hw2,
    card_filter_threeBitWindow_two_pow_add hk hw {3, 4}]
  simp

/-- Sliding window count $\alpha_5(2^k + w) = \alpha_5(w)$ for $k \ge 5$ and $w < 8$. -/
theorem alpha5_two_pow_add {k w : ℕ} (hk : 5 ≤ k) (hw : w < 8) :
    alpha5 (2 ^ k + w) = alpha5 w := by
  have hw_lt : w < 2 ^ k := lt_of_lt_of_le hw
    (Nat.pow_le_pow_right zero_lt_two (by omega) : 2 ^ 3 ≤ 2 ^ k)
  have hlt : 2 ^ k + w < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hw2 : w < 2 ^ (k - 2) := lt_of_lt_of_le hw
    (Nat.pow_le_pow_right zero_lt_two (by omega) : 2 ^ 3 ≤ 2 ^ (k - 2))
  rw [alpha5_eq_card_filter_range hlt, alpha5_eq_card_filter_range hw2,
    card_filter_threeBitWindow_two_pow_add hk hw {5, 6}]
  simp

/-- Residue of the $4$-free part of $(2^k + w)!$ in $\mathbb{Z}/8\mathbb{Z}$ for $k \ge 5$ and
$0 \le w < 8$. -/
theorem fourFreePart_two_pow_add_zmod_eight {k w : ℕ} (hk : 5 ≤ k) (hw : w < 8) :
    (fourFreePart (2 ^ k + w) : ZMod 8) =
      if w = 3 ∨ w = 4 then 1
      else if w = 7 then 2
      else if w = 2 then 3
      else if w = 5 then 5
      else 6 := by
  rw [fourFreePart_zmod_eight_eq_pow_mod_two,
    multiplicity_two_factorial_two_pow_add hk hw,
    alpha3_two_pow_add hk hw, alpha5_two_pow_add hk hw]
  have hpow_even : (2 ^ k - 1) % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hmod_γ : (2 ^ k - 1 + multiplicity 2 w.factorial) % 2 =
      (1 + multiplicity 2 w.factorial) % 2 := by omega
  rw [hmod_γ, multiplicity_two_factorial_eq_sub_sum_digits,
    alpha3_eq_card_filter_range (B := 3) hw, alpha5_eq_card_filter_range (B := 3) hw]
  have hw_cases :
      w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
  rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [threeBitWindow_eq_div_mod_eight]; decide)

/-- Residue of the $4$-free part of $(2^k + w)!$ modulo $8$ for $k \ge 5$ and $0 \le w < 8$. -/
theorem fourFreePart_two_pow_add_mod_eight {k w : ℕ} (hk : 5 ≤ k) (hw : w < 8) :
    fourFreePart (2 ^ k + w) % 8 =
      if w = 3 ∨ w = 4 then 1
      else if w = 7 then 2
      else if w = 2 then 3
      else if w = 5 then 5
      else 6 := by
  have hz := fourFreePart_two_pow_add_zmod_eight hk hw
  split_ifs at hz ⊢ <;> exact mod_eight_eq_of_zmod_eq (by decide) hz

/-- Sharpness of the threshold $k \ge 5$ for the residue classification of $(2^k + w)!$: at
$k = 4$ and $w = 4$, `fourFreePart (2 ^ 4 + 4) % 8 = 5 ≠ 1`. -/
theorem fourFreePart_two_pow_four_add_four_mod_eight :
    fourFreePart (2 ^ 4 + 4) % 8 = 5 := by
  have hγ : multiplicity 2 (2 ^ 4 + 4 : ℕ).factorial = 18 := by
    rw [multiplicity_two_factorial_eq_sub_sum_digits]; decide
  have h3 : alpha3 (2 ^ 4 + 4) = 1 := by
    rw [alpha3_eq_card_filter_range (B := 5) (by decide)]
    simp only [threeBitWindow_eq_div_mod_eight]; decide
  have h5 : alpha5 (2 ^ 4 + 4) = 1 := by
    rw [alpha5_eq_card_filter_range (B := 5) (by decide)]
    simp only [threeBitWindow_eq_div_mod_eight]; decide
  have hz : (fourFreePart (2 ^ 4 + 4) : ZMod 8) = (5 : ZMod 8) := by
    rw [fourFreePart_zmod_eight_eq_pow_mod_two, hγ, h3, h5]; decide
  exact mod_eight_eq_of_zmod_eq (by decide) hz

end RemarkTwoPowAdd

section RemarkTwoThirdsFamily

private lemma three_mul_ten_sum_sixteen_pow (k : ℕ) :
    3 * (10 * ∑ i ∈ Finset.range k, 16 ^ i) = 2 * (16 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, mul_add, ih]
    have h1 : 1 ≤ 16 ^ k := pow_pos (by decide : 0 < 16) k
    have hpow : 16 ^ (k + 1) = 16 ^ k * 16 := pow_succ 16 k
    omega

/-- Divisibility $3 \mid 2(16^k - 1)$ for every $k \in \mathbb{N}$. -/
theorem three_dvd_two_mul_sixteen_pow_sub_one (k : ℕ) : 3 ∣ 2 * (16 ^ k - 1) :=
  ⟨10 * ∑ i ∈ Finset.range k, 16 ^ i, (three_mul_ten_sum_sixteen_pow k).symm⟩

/-- Exact geometric-series binary representation
$\frac{2}{3}(16^k - 1) = 10 \sum_{i = 0}^{k - 1} 16^i$ for every $k \in \mathbb{N}$. -/
theorem two_thirds_sixteen_pow_sub_one_eq_sum (k : ℕ) :
    2 * (16 ^ k - 1) / 3 = 10 * ∑ i ∈ Finset.range k, 16 ^ i := by
  rw [← three_mul_ten_sum_sixteen_pow k, Nat.mul_div_right _ (by decide : 0 < 3)]

private lemma two_thirds_step (k : ℕ) :
    2 * (16 ^ (k + 1) - 1) / 3 = 10 + 16 * (2 * (16 ^ k - 1) / 3) := by
  rw [two_thirds_sixteen_pow_sub_one_eq_sum, two_thirds_sixteen_pow_sub_one_eq_sum,
    Finset.sum_range_succ']
  simp only [pow_zero, pow_succ', ← Finset.mul_sum]; ring

/-- For every $k \in \mathbb{N}$, $\nu_2((\frac{2}{3}(16^k - 1))!)$ is even. -/
theorem multiplicity_two_factorial_two_thirds_sixteen_pow (k : ℕ) :
    Even (multiplicity 2 (2 * (16 ^ k - 1) / 3).factorial) := by
  induction k with
  | zero =>
    rw [show 2 * (16 ^ 0 - 1) / 3 = 0 by decide, Nat.factorial_zero,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1)]
    exact Even.zero
  | succ k ih =>
    rw [two_thirds_step]
    have h10 : 10 < 2 ^ 4 := by decide
    have hmult := multiplicity_two_factorial_add_two_pow_mul (a := 10)
      (b := 2 * (16 ^ k - 1) / 3) h10
    rw [show (2 : ℕ) ^ 4 = 16 by decide] at hmult
    rw [hmult]
    have hm10 : multiplicity 2 (10 : ℕ).factorial = 8 := by
      rw [multiplicity_two_factorial_eq_sub_sum_digits]; decide
    have heven_ak : Even (2 * (16 ^ k - 1) / 3) := by
      rw [two_thirds_sixteen_pow_sub_one_eq_sum]
      exact Even.mul_right ⟨5, rfl⟩ _
    rw [hm10]
    exact Even.add (Even.add ⟨4, rfl⟩ (Even.mul_left heven_ak 15)) ih

private lemma card_filter_threeBitWindow_ten_add_sixteen_mul {a : ℕ} (ha4 : a % 4 = 2)
    (S : Finset ℕ) :
    ((Finset.range (4 + a)).filter (fun j ↦ threeBitWindow (10 + 16 * a) j ∈ S)).card =
      ((if 2 ∈ S then 1 else 0) + (if 5 ∈ S then 1 else 0) +
        (if 2 ∈ S then 1 else 0) + (if 5 ∈ S then 1 else 0)) +
        ((Finset.range a).filter (fun j ↦ threeBitWindow a j ∈ S)).card := by
  have h0 : threeBitWindow (10 + 16 * a) 0 = 2 := by
    rw [threeBitWindow_eq_div_mod_eight]; omega
  have h1 : threeBitWindow (10 + 16 * a) 1 = 5 := by
    rw [threeBitWindow_eq_div_mod_eight]; omega
  have h2 : threeBitWindow (10 + 16 * a) 2 = 2 := by
    rw [threeBitWindow_eq_div_mod_eight]; omega
  have h3 : threeBitWindow (10 + 16 * a) 3 = 5 := by
    rw [threeBitWindow_eq_div_mod_eight]; omega
  simp only [Finset.card_filter]
  rw [Finset.sum_range_add]
  congr 1
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h1, h2, h3]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show 10 + 16 * a = 10 + 2 ^ 4 * a by rfl,
        threeBitWindow_add_two_pow_mul_add (by decide : 10 < 2 ^ 4)]

/-- For every $k \in \mathbb{N}$, $\alpha_3(\frac{2}{3}(16^k - 1)) = 0$. -/
theorem alpha3_two_thirds_sixteen_pow (k : ℕ) :
    alpha3 (2 * (16 ^ k - 1) / 3) = 0 := by
  induction k with
  | zero =>
    rw [show 2 * (16 ^ 0 - 1) / 3 = 0 by decide, alpha3_zero]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [show 2 * (16 ^ 1 - 1) / 3 = 10 by decide,
        alpha3_eq_card_filter_range (B := 4) (by decide)]
      simp only [threeBitWindow_eq_div_mod_eight]; decide
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      set a := 2 * (16 ^ (m + 1) - 1) / 3
      have ha4 : a % 4 = 2 := by
        change (2 * (16 ^ (m + 1) - 1) / 3) % 4 = 2
        rw [two_thirds_step]; omega
      have hlt : 10 + 16 * a < 2 ^ (4 + a) :=
        add_two_pow_mul_lt (by decide : 10 < 2 ^ 4) Nat.lt_two_pow_self
      rw [two_thirds_step, alpha3_eq_card_filter_range hlt,
        card_filter_threeBitWindow_ten_add_sixteen_mul ha4 {3, 4},
        ← alpha3_eq_card_filter_range Nat.lt_two_pow_self, ih]
      decide

/-- For every $k \ge 1$, $\alpha_5(\frac{2}{3}(16^k - 1)) = 2k - 1$. -/
theorem alpha5_two_thirds_sixteen_pow {k : ℕ} (hk : 1 ≤ k) :
    alpha5 (2 * (16 ^ k - 1) / 3) = 2 * k - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    rw [show 0 + 1 = 1 by rfl, show 2 * (16 ^ 1 - 1) / 3 = 10 by decide, alpha5_ten]
  | succ m ih =>
    set a := 2 * (16 ^ (m + 1) - 1) / 3
    have ha4 : a % 4 = 2 := by
      change (2 * (16 ^ (m + 1) - 1) / 3) % 4 = 2
      rw [two_thirds_step]; omega
    have hlt : 10 + 16 * a < 2 ^ (4 + a) :=
      add_two_pow_mul_lt (by decide : 10 < 2 ^ 4) Nat.lt_two_pow_self
    rw [show m + 1 + 1 = (m + 1) + 1 by rfl, two_thirds_step,
      alpha5_eq_card_filter_range hlt,
      card_filter_threeBitWindow_ten_add_sixteen_mul ha4 {5, 6},
      ← alpha5_eq_card_filter_range Nat.lt_two_pow_self, ih]
    have h2 : (if (2 : ℕ) ∈ ({5, 6} : Finset ℕ) then 1 else 0) +
        (if (5 : ℕ) ∈ ({5, 6} : Finset ℕ) then 1 else 0) +
        (if (2 : ℕ) ∈ ({5, 6} : Finset ℕ) then 1 else 0) +
        (if (5 : ℕ) ∈ ({5, 6} : Finset ℕ) then 1 else 0) = 2 := by decide
    rw [h2]; omega

/-- For every $k \ge 1$, $(\frac{2}{3}(16^k - 1))!$ cannot be written as a sum of three squares. -/
theorem not_isSumThreeSquares_factorial_two_thirds_sixteen_pow {k : ℕ} (hk : 1 ≤ k) :
    ¬ (2 * (16 ^ k - 1) / 3).factorial.IsSumThreeSquares := by
  rw [not_factorial_isSumThreeSquares_iff]
  refine ⟨multiplicity_two_factorial_two_thirds_sixteen_pow k,
    by rw [alpha3_two_thirds_sixteen_pow k]; exact Even.zero, ?_⟩
  rw [alpha5_two_thirds_sixteen_pow hk]
  exact ⟨k - 1, by omega⟩

/-- Integer three-square form: for every $k \ge 1$, $(\frac{2}{3}(16^k - 1))!$ is not a sum of
three integer squares. -/
theorem not_exists_int_sq_add_sq_add_sq_factorial_two_thirds_sixteen_pow {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = ((2 * (16 ^ k - 1) / 3).factorial : ℤ) := by
  rw [← Nat.isSumThreeSquares_iff_int]
  exact not_isSumThreeSquares_factorial_two_thirds_sixteen_pow hk

/-- Counterexample showing that the geometric series upper index for $\frac{2}{3}(16^k - 1)$ must
be $k - 1$ rather than $k$: at $k = 1$, $2(16^1 - 1)/3 = 10 \ne 170 = 10 \sum_{i = 0}^{1} 16^i$. -/
theorem errata_two_thirds_sum_upper_index_counterexample :
    2 * (16 ^ 1 - 1) / 3 ≠ 10 * ∑ i ∈ Finset.range (1 + 1), 16 ^ i := by
  decide

end RemarkTwoThirdsFamily

section RemarkFourFifthsFamily

private lemma five_mul_twelve_sum_sixteen_pow (m : ℕ) :
    5 * (12 * ∑ i ∈ Finset.range m, 16 ^ i) = 4 * (16 ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, mul_add, ih]
    have h1 : 1 ≤ 16 ^ m := pow_pos (by decide : 0 < 16) m
    have hpow : 16 ^ (m + 1) = 16 ^ m * 16 := pow_succ 16 m
    omega

/-- Divisibility $5 \mid 4(16^m - 1)$ for every $m \in \mathbb{N}$. -/
theorem five_dvd_four_mul_sixteen_pow_sub_one (m : ℕ) : 5 ∣ 4 * (16 ^ m - 1) :=
  ⟨12 * ∑ i ∈ Finset.range m, 16 ^ i, (five_mul_twelve_sum_sixteen_pow m).symm⟩

/-- Exact geometric-series binary representation
$\frac{4}{5}(16^m - 1) = 12 \sum_{i = 0}^{m - 1} 16^i$ for every $m \in \mathbb{N}$. -/
theorem four_fifths_sixteen_pow_sub_one_eq_sum (m : ℕ) :
    4 * (16 ^ m - 1) / 5 = 12 * ∑ i ∈ Finset.range m, 16 ^ i := by
  rw [← five_mul_twelve_sum_sixteen_pow m, Nat.mul_div_right _ (by decide : 0 < 5)]

/-- Odd-exponent specialization:
$\frac{4}{5}(16^{2k + 1} - 1) = 12 \sum_{i = 0}^{2k} 16^i$ for every $k \in \mathbb{N}$. -/
theorem four_fifths_sixteen_pow_odd_sub_one_eq_sum (k : ℕ) :
    4 * (16 ^ (2 * k + 1) - 1) / 5 = 12 * ∑ i ∈ Finset.range (2 * k + 1), 16 ^ i :=
  four_fifths_sixteen_pow_sub_one_eq_sum (2 * k + 1)

private lemma four_fifths_step (m : ℕ) :
    4 * (16 ^ (m + 1) - 1) / 5 = 12 + 16 * (4 * (16 ^ m - 1) / 5) := by
  rw [four_fifths_sixteen_pow_sub_one_eq_sum, four_fifths_sixteen_pow_sub_one_eq_sum,
    Finset.sum_range_succ']
  simp only [pow_zero, pow_succ', ← Finset.mul_sum]; ring

private lemma four_dvd_four_fifths (m : ℕ) : 4 ∣ 4 * (16 ^ m - 1) / 5 := by
  rw [four_fifths_sixteen_pow_sub_one_eq_sum]
  exact dvd_mul_of_dvd_left (by decide : 4 ∣ 12) _

/-- For every $m \in \mathbb{N}$, $\nu_2((\frac{4}{5}(16^m - 1))!)$ is even. -/
theorem multiplicity_two_factorial_four_fifths_sixteen_pow (m : ℕ) :
    Even (multiplicity 2 (4 * (16 ^ m - 1) / 5).factorial) := by
  induction m with
  | zero =>
    rw [show 4 * (16 ^ 0 - 1) / 5 = 0 by decide, Nat.factorial_zero,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1)]
    exact Even.zero
  | succ m ih =>
    rw [four_fifths_step]
    have hmult := multiplicity_two_factorial_add_two_pow_mul (a := 12)
      (b := 4 * (16 ^ m - 1) / 5) (by decide : 12 < 2 ^ 4)
    rw [show (2 : ℕ) ^ 4 = 16 by decide] at hmult
    rw [hmult]
    have h12 : multiplicity 2 (12 : ℕ).factorial = 10 := by
      rw [multiplicity_two_factorial_eq_sub_sum_digits]; decide
    have heven_bm : Even (4 * (16 ^ m - 1) / 5) :=
      even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans (four_dvd_four_fifths m))
    rw [h12]
    exact Even.add (Even.add ⟨5, rfl⟩ (Even.mul_left heven_bm 15)) ih

/-- For every $m \in \mathbb{N}$, $\alpha_3(\frac{4}{5}(16^m - 1)) = 2m$. -/
theorem alpha3_four_fifths_sixteen_pow (m : ℕ) :
    alpha3 (4 * (16 ^ m - 1) / 5) = 2 * m := by
  induction m with
  | zero =>
    rw [show 4 * (16 ^ 0 - 1) / 5 = 0 by decide, alpha3_zero, mul_zero]
  | succ m ih =>
    rw [four_fifths_step]
    have ha3 := alpha3_add_two_pow_mul_of_four_dvd (a := 12) (b := 4 * (16 ^ m - 1) / 5)
      (by decide : 12 < 2 ^ 4) (four_dvd_four_fifths m)
    rw [show (2 : ℕ) ^ 4 = 16 by decide] at ha3
    rw [ha3, ih]
    have h12 : alpha3 12 = 2 := by
      rw [alpha3_eq_card_filter_range (B := 4) (by decide)]
      simp only [threeBitWindow_eq_div_mod_eight]; decide
    rw [h12]; omega

/-- For every $m \in \mathbb{N}$, $\alpha_5(\frac{4}{5}(16^m - 1)) = m$. -/
theorem alpha5_four_fifths_sixteen_pow (m : ℕ) :
    alpha5 (4 * (16 ^ m - 1) / 5) = m := by
  induction m with
  | zero =>
    rw [show 4 * (16 ^ 0 - 1) / 5 = 0 by decide, alpha5_zero]
  | succ m ih =>
    rw [four_fifths_step]
    have ha5 := alpha5_add_two_pow_mul_of_four_dvd (a := 12) (b := 4 * (16 ^ m - 1) / 5)
      (by decide : 12 < 2 ^ 4) (four_dvd_four_fifths m)
    rw [show (2 : ℕ) ^ 4 = 16 by decide] at ha5
    rw [ha5, ih]
    have h12 : alpha5 12 = 1 := by
      rw [alpha5_eq_card_filter_range (B := 4) (by decide)]
      simp only [threeBitWindow_eq_div_mod_eight]; decide
    rw [h12]; omega

/-- For every $k \in \mathbb{N}$, $(\frac{4}{5}(16^{2k + 1} - 1))!$ cannot be written as a sum of
three squares. -/
theorem not_isSumThreeSquares_factorial_four_fifths_sixteen_pow (k : ℕ) :
    ¬ (4 * (16 ^ (2 * k + 1) - 1) / 5).factorial.IsSumThreeSquares := by
  rw [not_factorial_isSumThreeSquares_iff]
  exact ⟨multiplicity_two_factorial_four_fifths_sixteen_pow (2 * k + 1),
    by rw [alpha3_four_fifths_sixteen_pow]; exact ⟨2 * k + 1, by ring⟩,
    by rw [alpha5_four_fifths_sixteen_pow]; exact ⟨k, rfl⟩⟩

/-- Integer three-square form: for every $k \in \mathbb{N}$, $(\frac{4}{5}(16^{2k + 1} - 1))!$ is
not a sum of three integer squares. -/
theorem not_exists_int_sq_add_sq_add_sq_factorial_four_fifths_sixteen_pow (k : ℕ) :
    ¬ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = ((4 * (16 ^ (2 * k + 1) - 1) / 5).factorial : ℤ) := by
  rw [← Nat.isSumThreeSquares_iff_int]
  exact not_isSumThreeSquares_factorial_four_fifths_sixteen_pow k

end RemarkFourFifthsFamily

section RemarkDoubling

/-- Exact base-$2$ factorial multiplicity formula under doubling:
$\nu_2((2n)!) = \nu_2(n!) + n$. -/
theorem multiplicity_two_factorial_two_mul (n : ℕ) :
    multiplicity 2 (2 * n).factorial = multiplicity 2 n.factorial + n := by
  have hrew : 2 * n = 0 + 2 ^ 1 * n := by ring
  rw [hrew, multiplicity_two_factorial_add_two_pow_mul (by decide : 0 < 2 ^ 1),
    Nat.factorial_zero, multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1)]
  omega

/-- When $2 \mid n$, doubling preserves the parity of $\nu_2(n!)$. -/
theorem even_multiplicity_two_factorial_two_mul_iff {n : ℕ} (hn : 2 ∣ n) :
    Even (multiplicity 2 (2 * n).factorial) ↔ Even (multiplicity 2 n.factorial) := by
  rw [multiplicity_two_factorial_two_mul, Nat.even_add,
    iff_true_right (even_iff_two_dvd.mpr hn)]

/-- When $4 \mid n$, doubling preserves $\alpha_3(n)$. -/
theorem alpha3_two_mul_of_four_dvd {n : ℕ} (hn : 4 ∣ n) : alpha3 (2 * n) = alpha3 n := by
  rw [show 2 * n = 0 + 2 ^ 1 * n by ring,
    alpha3_add_two_pow_mul_of_four_dvd (by decide : 0 < 2 ^ 1) hn, alpha3_zero, zero_add]

/-- When $4 \mid n$, doubling preserves $\alpha_5(n)$. -/
theorem alpha5_two_mul_of_four_dvd {n : ℕ} (hn : 4 ∣ n) : alpha5 (2 * n) = alpha5 n := by
  rw [show 2 * n = 0 + 2 ^ 1 * n by ring,
    alpha5_add_two_pow_mul_of_four_dvd (by decide : 0 < 2 ^ 1) hn, alpha5_zero, zero_add]

/-- When $4 \mid n$, the $4$-free factors of $(2n)!$ and $n!$ agree in $\mathbb{Z}/8\mathbb{Z}$. -/
theorem fourFreePart_two_mul_zmod_eight_of_four_dvd {n : ℕ} (hn : 4 ∣ n) :
    (fourFreePart (2 * n) : ZMod 8) = (fourFreePart n : ZMod 8) := by
  rw [fourFreePart_zmod_eight_eq_pow_mod_two, fourFreePart_zmod_eight_eq_pow_mod_two,
    alpha3_two_mul_of_four_dvd hn, alpha5_two_mul_of_four_dvd hn,
    multiplicity_two_factorial_two_mul]
  obtain ⟨q, rfl⟩ := hn
  have hmod : (multiplicity 2 (4 * q).factorial + 4 * q) % 2 =
      multiplicity 2 (4 * q).factorial % 2 := by omega
  rw [hmod]

/-- When $4 \mid n$, the $4$-free factors of $(2n)!$ and $n!$ are congruent modulo $8$. -/
theorem fourFreePart_two_mul_mod_eight_of_four_dvd {n : ℕ} (hn : 4 ∣ n) :
    fourFreePart (2 * n) % 8 = fourFreePart n % 8 :=
  (ZMod.natCast_eq_natCast_iff _ _ 8).mp (fourFreePart_two_mul_zmod_eight_of_four_dvd hn)

/-- When $4 \mid n$ and $n!$ is not a sum of three squares, neither is $(2n)!$. -/
theorem not_isSumThreeSquares_factorial_two_mul_of_four_dvd {n : ℕ} (hn : 4 ∣ n)
    (h : ¬ n.factorial.IsSumThreeSquares) : ¬ (2 * n).factorial.IsSumThreeSquares := by
  rw [not_factorial_isSumThreeSquares_iff] at h ⊢
  exact ⟨(even_multiplicity_two_factorial_two_mul_iff ((by decide : 2 ∣ 4).trans hn)).mpr h.1,
    by rw [alpha3_two_mul_of_four_dvd hn]; exact h.2.1,
    by rw [alpha5_two_mul_of_four_dvd hn]; exact h.2.2⟩

/-- Counterexample showing that doubling $n$ divisible by $4$ changes $\nu_2(n!)$ (while preserving
its parity): $4 \mid 12$ and $12!$ is not a sum of three squares, yet
$\nu_2(24!) = \nu_2(12!) + 12 \ne \nu_2(12!)$. -/
theorem errata_doubling_gamma_counterexample :
    4 ∣ 12 ∧ ¬ (12 : ℕ).factorial.IsSumThreeSquares ∧
      multiplicity 2 (2 * 12).factorial ≠ multiplicity 2 (12 : ℕ).factorial := by
  refine ⟨by decide, ?_, ?_⟩
  · simpa only [show 4 * (16 ^ (2 * 0 + 1) - 1) / 5 = 12 by decide] using
      not_isSumThreeSquares_factorial_four_fifths_sixteen_pow 0
  · rw [multiplicity_two_factorial_two_mul 12]; omega

end RemarkDoubling

section RemarkPrefix36

/-- Prefixing $(100100)_2 = 36$ above bit $r$ (for $n < 2^{r + 1}$) preserves the parity of
$\nu_2(n!)$. -/
theorem even_multiplicity_two_factorial_add_36_mul_two_pow {n r : ℕ} (hn : n < 2 ^ (r + 1)) :
    Even (multiplicity 2 (n + 36 * 2 ^ (r + 1)).factorial) ↔
      Even (multiplicity 2 n.factorial) := by
  rw [show n + 36 * 2 ^ (r + 1) = n + 2 ^ (r + 1) * 36 by ring,
    multiplicity_two_factorial_add_two_pow_mul hn]
  have h36 : multiplicity 2 (36 : ℕ).factorial = 34 := by
    rw [multiplicity_two_factorial_eq_sub_sum_digits]; decide
  rw [h36, Nat.even_add, Nat.even_add]
  have h1 : Even ((2 ^ (r + 1) - 1) * 36) := Even.mul_left ⟨18, rfl⟩ _
  have h2 : Even 34 := ⟨17, rfl⟩
  simp [h1, h2]

/-- Prefixing $(100100)_2 = 36$ above bit $r$ (for $n < 2^{r + 1}$) increases $\alpha_3(n)$ by
$2$. -/
theorem alpha3_add_36_mul_two_pow {n r : ℕ} (hn : n < 2 ^ (r + 1)) :
    alpha3 (n + 36 * 2 ^ (r + 1)) = alpha3 n + 2 := by
  rw [show n + 36 * 2 ^ (r + 1) = n + 2 ^ (r + 1) * 36 by ring,
    alpha3_add_two_pow_mul_of_four_dvd hn (by decide : 4 ∣ 36)]
  have h36 : alpha3 36 = 2 := by
    rw [alpha3_eq_card_filter_range (B := 6) (by decide)]
    simp only [threeBitWindow_eq_div_mod_eight]; decide
  rw [h36]

/-- Prefixing $(100100)_2 = 36$ above bit $r$ (for $n < 2^{r + 1}$) leaves $\alpha_5(n)$
unchanged. -/
theorem alpha5_add_36_mul_two_pow {n r : ℕ} (hn : n < 2 ^ (r + 1)) :
    alpha5 (n + 36 * 2 ^ (r + 1)) = alpha5 n := by
  rw [show n + 36 * 2 ^ (r + 1) = n + 2 ^ (r + 1) * 36 by ring,
    alpha5_add_two_pow_mul_of_four_dvd hn (by decide : 4 ∣ 36)]
  have h36 : alpha5 36 = 0 := by
    rw [alpha5_eq_card_filter_range (B := 6) (by decide)]
    simp only [threeBitWindow_eq_div_mod_eight]; decide
  rw [h36, add_zero]

/-- Prefixing $(100100)_2 = 36$ above bit $r$ (for $n < 2^{r + 1}$) preserves the $4$-free factor
in $\mathbb{Z}/8\mathbb{Z}$. -/
theorem fourFreePart_add_36_mul_two_pow_zmod_eight {n r : ℕ} (hn : n < 2 ^ (r + 1)) :
    (fourFreePart (n + 36 * 2 ^ (r + 1)) : ZMod 8) = (fourFreePart n : ZMod 8) := by
  rw [fourFreePart_zmod_eight_eq_pow_mod_two, fourFreePart_zmod_eight_eq_pow_mod_two,
    alpha3_add_36_mul_two_pow hn, alpha5_add_36_mul_two_pow hn,
    show (alpha3 n + 2) % 2 = alpha3 n % 2 by omega]
  have hpar := even_multiplicity_two_factorial_add_36_mul_two_pow hn
  rw [Nat.even_iff, Nat.even_iff] at hpar
  have hmod : multiplicity 2 (n + 36 * 2 ^ (r + 1)).factorial % 2 =
      multiplicity 2 n.factorial % 2 := by omega
  rw [hmod]

/-- Prefixing $(100100)_2 = 36$ above bit $r$ (for $n < 2^{r + 1}$) preserves the $4$-free factor
modulo $8$. -/
theorem fourFreePart_add_36_mul_two_pow_mod_eight {n r : ℕ} (hn : n < 2 ^ (r + 1)) :
    fourFreePart (n + 36 * 2 ^ (r + 1)) % 8 = fourFreePart n % 8 :=
  (ZMod.natCast_eq_natCast_iff _ _ 8).mp (fourFreePart_add_36_mul_two_pow_zmod_eight hn)

/-- Prefixing $(100100)_2 = 36$ above bit $r$ (for $n < 2^{r + 1}$) preserves the property that
$n!$ cannot be written as a sum of three squares. -/
theorem not_isSumThreeSquares_factorial_add_36_mul_two_pow {n r : ℕ} (hn : n < 2 ^ (r + 1))
    (h : ¬ n.factorial.IsSumThreeSquares) :
    ¬ (n + 36 * 2 ^ (r + 1)).factorial.IsSumThreeSquares := by
  rw [not_factorial_isSumThreeSquares_iff] at h ⊢
  refine ⟨(even_multiplicity_two_factorial_add_36_mul_two_pow hn).mpr h.1, ?_, ?_⟩
  · rw [alpha3_add_36_mul_two_pow hn]; exact h.2.1.add ⟨1, rfl⟩
  · rw [alpha5_add_36_mul_two_pow hn]; exact h.2.2

end RemarkPrefix36

section UniformParityHeuristic

/-- Residue $2^{g} \cdot 3^{a_3} \cdot (-1)^{a_5} \in \mathbb{Z}/8\mathbb{Z}$ determined by the
Boolean parities $(g, a_3, a_5)$ of $(\nu_2(n!), \alpha_3(n), \alpha_5(n))$. -/
def parityResidueModEight (g a3 a5 : Bool) : ZMod 8 :=
  (2 : ZMod 8) ^ g.toNat * (3 : ZMod 8) ^ a3.toNat * (-1 : ZMod 8) ^ a5.toNat

/-- Defining formula for `parityResidueModEight`. -/
theorem parityResidueModEight_def (g a3 a5 : Bool) :
    parityResidueModEight g a3 a5 =
      (2 : ZMod 8) ^ g.toNat * (3 : ZMod 8) ^ a3.toNat * (-1 : ZMod 8) ^ a5.toNat := by rfl

private lemma decide_odd_toNat_eq_mod_two (m : ℕ) : (decide (Odd m)).toNat = m % 2 := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hnot : ¬ Odd m := by rw [Nat.odd_iff]; omega
    simp [hnot, hm]
  · have hodd : Odd m := Nat.odd_iff.mpr hm
    simp [hodd, hm]

/-- The $4$-free part of $n!$ in $\mathbb{Z}/8\mathbb{Z}$ equals `parityResidueModEight` evaluated
at the parities of $\nu_2(n!)$, $\alpha_3(n)$, and $\alpha_5(n)$. -/
theorem fourFreePart_zmod_eight_eq_parityResidueModEight (n : ℕ) :
    (fourFreePart n : ZMod 8) =
      parityResidueModEight
        (decide (Odd (multiplicity 2 n.factorial)))
        (decide (Odd (alpha3 n)))
        (decide (Odd (alpha5 n))) := by
  rw [parityResidueModEight_def, decide_odd_toNat_eq_mod_two, decide_odd_toNat_eq_mod_two,
    decide_odd_toNat_eq_mod_two, fourFreePart_zmod_eight_eq_pow_mod_two]

private lemma zmod_eight_cases (r : ZMod 8) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by
  have hv : r.val < 8 := r.val_lt
  have hcast : (r.val : ZMod 8) = r := ZMod.natCast_zmod_val r
  rw [← hcast]
  rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
      r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7) with h | h | h | h | h | h | h | h <;>
    simp [h]

/-- Under uniform independent Boolean parities $(g, a_3, a_5) \in \mathrm{Bool}^3$, each odd
residue $r \in \{1, 3, 5, 7\}$ occurs once, each of $2, 6$ occurs twice, and $0, 4$ never
occur. -/
theorem card_parityResidueModEight_eq (r : ZMod 8) :
    ((Finset.univ : Finset (Bool × Bool × Bool)).filter
        (fun t ↦ parityResidueModEight t.1 t.2.1 t.2.2 = r)).card =
      if r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 then 1
      else if r = 2 ∨ r = 6 then 2
      else 0 := by
  rcases zmod_eight_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [parityResidueModEight_def]; decide)

/-- Uniform-parity heuristic proportions over $\mathrm{Bool}^3$: $1/8$ for each residue in
$\{1, 3, 5, 7\}$, $1/4$ for each of $\{2, 6\}$, and $0$ for $\{0, 4\}$. -/
theorem proportion_parityResidueModEight_eq (r : ZMod 8) :
    (((Finset.univ : Finset (Bool × Bool × Bool)).filter
          (fun t ↦ parityResidueModEight t.1 t.2.1 t.2.2 = r)).card : ℚ) /
        ((Finset.univ : Finset (Bool × Bool × Bool)).card : ℚ) =
      if r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 then 1 / 8
      else if r = 2 ∨ r = 6 then 1 / 4
      else 0 := by
  rw [card_parityResidueModEight_eq r]
  have huniv : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
  rw [huniv]
  split_ifs <;> norm_num

end UniformParityHeuristic

end Papers.arxiv_2101_01567
