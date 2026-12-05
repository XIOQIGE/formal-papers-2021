module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munesh Kumari, Jagmohan Tanti, Kalika
   Prasad, "On some new families of k-Mersenne and generalized k-Gaussian Mersenne numbers and
   their polynomials", arXiv:2111.09592, https://arxiv.org/abs/2111.09592. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09592.MersenneNumbers

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Topology.Algebra.InfiniteSum.LinearRecurrence

/-!
# Gaussian Mersenne Numbers and Generalized `k`-Gaussian Mersenne Numbers

This module formalizes the Gaussian Mersenne sequence and generalized `k`-Gaussian Mersenne
numbers from Sections 3.1 and 3.2 of Munesh Kumari, Jagmohan Tanti, and Kalika Prasad, *"On some
new families of `k`-Mersenne and generalized `k`-Gaussian Mersenne numbers and their polynomials"*
(`arXiv:2111.09592v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_09592.gaussMersenne`: the Gaussian Mersenne sequence `GM_k ∈ ℂ` defined by
  `GM_0 = -i / 2`, `GM_1 = 1`, and `GM_{k + 2} = 3 * GM_{k + 1} - 2 * GM_k`, together with its
  homogeneous recurrence witness `isSolution_orderTwo_gaussMersenne` and bridge
  `gaussMersenne_succ_eq_mersenneSeq` to classical Mersenne numbers.
* `Papers.arxiv_2111_09592.gaussMersenne_binet`,
  `Papers.arxiv_2111_09592.gaussMersenne_eq_two_zpow`,
  `Papers.arxiv_2111_09592.gaussMersenne_eq_two_pow`: Binet formulas expressing `GM_n` in terms
  of the characteristic roots `2` and `1` for all `n : ℕ` (via integer powers) and for `1 ≤ n`
  (via natural powers).
* `Papers.arxiv_2111_09592.gaussMersenne_catalan`,
  `Papers.arxiv_2111_09592.gaussMersenne_cassini`,
  `Papers.arxiv_2111_09592.gaussMersenne_docagne`: Catalan's, Cassini's, and D'Ocagne's
  identities for Gaussian Mersenne numbers.
* `Papers.arxiv_2111_09592.gaussMersennePowerSeries`,
  `Papers.arxiv_2111_09592.hasSum_gaussMersenne_mul_pow`,
  `Papers.arxiv_2111_09592.tsum_gaussMersenne_mul_pow`: formal power series and analytic
  generating functions for `gaussMersenne` on `{z : ℂ | ‖z‖ < 1 / 2}`.
* `Papers.arxiv_2111_09592.genGaussMersenne`: the generalized `k`-Gaussian Mersenne numbers
  `GM_n^{(k)}`, Euclidean-division factorization `genGaussMersenne_eq_gaussMersenne_pow`, `k = 1`,
  `2`, `3` specializations, complete low-index evaluation table, step recurrence across multiples,
  power-difference identity, shifted `2`-Gaussian Mersenne Cassini identity, and general
  `k`-Gaussian Mersenne Cassini identities.

## Source correspondence

* Section 3.1, Definition 3.1 (``, lines 408–416): `gaussMersenne`,
  `gaussMersenne_def`, `gaussMersenne_zero`, `gaussMersenne_one`, `gaussMersenne_add_two`,
  `gaussMersenne_two`, `gaussMersenne_three`, `gaussMersenne_four`, `gaussMersenne_five`,
  `isSolution_orderTwo_gaussMersenne`, `gaussMersenne_succ_eq_mersenneSeq`,
  `gaussMersenne_add_two_eq_mersenneSeq`.
* Section 3.1, Theorem 3.1 (``, ``, ``,
  lines 417–435): `gaussMersenne_eq_linear_comb`, `gaussMersenne_binet`,
  `gaussMersenne_eq_two_zpow`, `gaussMersenne_eq_two_pow`.
* Section 3.1, Theorem 3.2 (``, lines 468–481): `gaussMersenne_catalan`.
* Section 3.1, Theorem 3.3 (``, lines 482–488): `gaussMersenne_cassini`,
  `gaussMersenne_cassini_pow`.
* Section 3.1, Theorem 3.4 (``, lines 489–502): `gaussMersenne_docagne_zpow`,
  `gaussMersenne_docagne`.
* Section 3.1, Theorem 3.5 (``, lines 503–521): `gaussMersennePowerSeries`,
  `mul_gaussMersennePowerSeries`, `gaussMersennePowerSeries_eq_mul_inv`,
  `summable_gaussMersenne_mul_pow`, `hasSum_gaussMersenne_mul_pow`, `tsum_gaussMersenne_mul_pow`.
* Section 3.2, Definition 3.2 (``) and Eq. (3.11) (``,
  lines 525–536): `genGaussMersenne`, `genGaussMersenne_def`, `genGaussMersenne_eq_div_mod`,
  `genGaussMersenne_eq_gaussMersenne_pow`, `genGaussMersenne_one`.
* Section 3.2, Enumerated identities (1)–(7) (lines 538–546): `genGaussMersenne_two_two_mul`,
  `genGaussMersenne_two_two_mul_add_one`, `genGaussMersenne_two_two_mul_add_one_rec`,
  `genGaussMersenne_three_three_mul`, `genGaussMersenne_three_three_mul_add_one`,
  `genGaussMersenne_three_three_mul_add_one_rec`, `genGaussMersenne_three_three_mul_add_two`.
* Section 3.2, Table 3 (lines 548–569): `genGaussMersenne_five_three`,
  `genGaussMersenne_five_three_ne_paper_typo`, `genGaussMersenne_table_three`.
* Section 3.2, Proposition 3 (``, lines 571–573): `genGaussMersenne_mul`,
  `genGaussMersenne_mul'`.
* Section 3.2, Theorems 3.6–3.9 (lines 574–631): `genGaussMersenne_mul_add_one`,
  `gaussMersenne_succ_pow_sub_pow`, `genGaussMersenne_two_sub_mul`,
  `genGaussMersenne_two_sub_mul_pow`, `genGaussMersenne_two_sub_mul_typo_counterexample`,
  `genGaussMersenne_cassini`, `genGaussMersenne_cassini_general`,
  `genGaussMersenne_cassini_unbounded_counterexample`.

## Formalization Notes

* In Section 3.2, Table 3 (line 560 of `MersenneSequence.tex` in `arXiv:2111.09592v1`), the entry
  for `GM_3^{(5)}` (`n = 3`, `k = 5`) is printed as `-i / 4`. Since `3 = 0 * 5 + 3`, Definition 3.2
  and Eq. (3.11) give `GM_3^{(5)} = GM_0 ^ 2 * GM_1 ^ 3 = (-i / 2) ^ 2 * 1 ^ 3 = -1 / 4`
  (`genGaussMersenne_five_three`), which differs from `-i / 4`
  (`genGaussMersenne_five_three_ne_paper_typo`).
* In Section 3.2, Theorem 3.8 (lines 596–607 of `MersenneSequence.tex` in `arXiv:2111.09592v1`),
  applying Cassini's identity at index `N = n + m - 1` yields exponents `N - 1 = n + m - 2` and
  `N - 2 = n + m - 3`, rather than the unshifted exponents `n + m - 1` and `n + m - 2` printed on
  line 599 (`genGaussMersenne_two_sub_mul_typo_counterexample` exhibits `n = 2`, `m = 1`, where the
  left-hand side equals `1 + 3i` whereas the printed right-hand side equals `2 + 6i`). The exact
  identity is proved in `genGaussMersenne_two_sub_mul`.
* In Section 3.2, Theorem 3.9 (lines 608–631 of `MersenneSequence.tex` in `arXiv:2111.09592v1`),
  the remainder-range bound `0 ≤ a ≤ k` on the offset `a` in
  `(GM_{nk + a - 1}^{(k)}) ^ 2 - GM_{nk + a}^{(k)} * GM_{nk + a - 2}^{(k)}` is omitted (and the
  superscript `(k)` on the first term is omitted typographically on line 610, though written in the
  proof on lines 619 and 625): without `a ≤ k`, every `a ≡ 1 (mod k)` produces a nonzero Cassini
  defect (`genGaussMersenne_cassini_unbounded_counterexample` exhibits `n = 2`, `k = 2`, `a = 3`,
  evaluating to `-172 + 324i ≠ 0`). Both the bounded statement for `a ≤ k`
  (`genGaussMersenne_cassini`) and the periodic formula for arbitrary `a : ℕ`
  (`genGaussMersenne_cassini_general`) are proved below.
-/

@[expose] public section

namespace Papers.arxiv_2111_09592

/-! ### Section 3.1: Gaussian Mersenne numbers, Binet formulas, identities, generating function -/

/-- The Gaussian Mersenne sequence `GM_k` in `ℂ`, defined recursively by `GM_0 = -i / 2`,
`GM_1 = 1`, and `GM_{k + 2} = 3 * GM_{k + 1} - 2 * GM_k`. -/
noncomputable def gaussMersenne : ℕ → ℂ
  | 0 => -Complex.I / 2
  | 1 => 1
  | k + 2 => 3 * gaussMersenne (k + 1) - 2 * gaussMersenne k

/-- Explicit recursive unfolding equation for `gaussMersenne`. -/
theorem gaussMersenne_def (k : ℕ) :
    gaussMersenne k = match k with
      | 0 => -Complex.I / 2
      | 1 => 1
      | k + 2 => 3 * gaussMersenne (k + 1) - 2 * gaussMersenne k := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Initial value `GM_0 = -i / 2` of `gaussMersenne`. -/
@[simp, grind =]
theorem gaussMersenne_zero : gaussMersenne 0 = -Complex.I / 2 :=
  rfl

/-- Initial value `GM_1 = 1` of `gaussMersenne`. -/
@[simp, grind =]
theorem gaussMersenne_one : gaussMersenne 1 = 1 :=
  rfl

/-- Second-order linear recurrence `GM_{k + 2} = 3 * GM_{k + 1} - 2 * GM_k` for `gaussMersenne`. -/
@[simp, grind =]
theorem gaussMersenne_add_two (k : ℕ) :
    gaussMersenne (k + 2) = 3 * gaussMersenne (k + 1) - 2 * gaussMersenne k :=
  rfl

/-- Explicit value `GM_2 = 3 + i` of `gaussMersenne`. -/
theorem gaussMersenne_two : gaussMersenne 2 = 3 + Complex.I := by
  change gaussMersenne (0 + 2) = 3 + Complex.I
  rw [gaussMersenne_add_two, gaussMersenne_one, gaussMersenne_zero]
  ring

/-- Explicit value `GM_3 = 7 + 3 * i` of `gaussMersenne`. -/
theorem gaussMersenne_three : gaussMersenne 3 = 7 + 3 * Complex.I := by
  change gaussMersenne (1 + 2) = 7 + 3 * Complex.I
  rw [gaussMersenne_add_two, gaussMersenne_two, gaussMersenne_one]
  ring

/-- Explicit value `GM_4 = 15 + 7 * i` of `gaussMersenne`. -/
theorem gaussMersenne_four : gaussMersenne 4 = 15 + 7 * Complex.I := by
  change gaussMersenne (2 + 2) = 15 + 7 * Complex.I
  rw [gaussMersenne_add_two, gaussMersenne_three, gaussMersenne_two]
  ring

/-- Explicit value `GM_5 = 31 + 15 * i` of `gaussMersenne`. -/
theorem gaussMersenne_five : gaussMersenne 5 = 31 + 15 * Complex.I := by
  change gaussMersenne (3 + 2) = 31 + 15 * Complex.I
  rw [gaussMersenne_add_two, gaussMersenne_four, gaussMersenne_three]
  ring

/-- `gaussMersenne` solves the homogeneous second-order linear recurrence
`LinearRecurrence.orderTwo 3 2` over `ℂ`. -/
theorem isSolution_orderTwo_gaussMersenne :
    (LinearRecurrence.orderTwo (3 : ℂ) 2).IsSolution gaussMersenne :=
  (LinearRecurrence.isSolution_orderTwo_iff (3 : ℂ) 2).mpr gaussMersenne_add_two

/-- Decomposition `GM_{k + 1} = M_{k + 1} + i * M_k` expressing `gaussMersenne` at positive indices
in terms of consecutive classical Mersenne numbers. -/
theorem gaussMersenne_succ_eq_mersenneSeq (k : ℕ) :
    gaussMersenne (k + 1) = (mersenneSeq (k + 1) : ℂ) + Complex.I * (mersenneSeq k : ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    rw [gaussMersenne_two, mersenneSeq_add_two 0, mersenneSeq_one, mersenneSeq_zero]
    push_cast
    ring
  | more m ih0 ih1 =>
    change gaussMersenne ((m + 1) + 2) = _
    rw [gaussMersenne_add_two, ih0, ih1, mersenneSeq_add_two (m + 1), mersenneSeq_add_two m]
    push_cast
    ring

/-- Shifted relation `GM_{k + 2} = M_{k + 2} + i * M_{k + 1}` between Gaussian Mersenne numbers and
classical Mersenne numbers. -/
theorem gaussMersenne_add_two_eq_mersenneSeq (k : ℕ) :
    gaussMersenne (k + 2) = (mersenneSeq (k + 2) : ℂ) + Complex.I * (mersenneSeq (k + 1) : ℂ) :=
  gaussMersenne_succ_eq_mersenneSeq (k + 1)

/-- Characteristic-root linear combination `GM_n = (1 + i / 2) * 2 ^ n + (-1 - i) * 1 ^ n` valid
for all `n : ℕ`. -/
theorem gaussMersenne_eq_linear_comb (n : ℕ) :
    gaussMersenne n = (1 + Complex.I / 2) * (2 : ℂ) ^ n + (-1 - Complex.I) * (1 : ℂ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [gaussMersenne_zero, pow_zero]
    ring
  | one =>
    simp only [gaussMersenne_one, pow_one]
    ring
  | more k ih0 ih1 =>
    rw [gaussMersenne_add_two, ih0, ih1]
    ring

/-- Closed-form integer-power representation
`GM_n = (2 ^ n - 1) + i * (2 ^ ((n : ℤ) - 1) - 1)` valid for every `n : ℕ`. -/
theorem gaussMersenne_eq_two_zpow (n : ℕ) :
    gaussMersenne n = ((2 : ℂ) ^ n - 1) + Complex.I * ((2 : ℂ) ^ ((n : ℤ) - 1) - 1) := by
  have hpow : (2 : ℂ) ^ ((n : ℤ) - 1) * 2 = (2 : ℂ) ^ n := by
    rw [← zpow_add_one₀ (by norm_num : (2 : ℂ) ≠ 0), sub_add_cancel, zpow_natCast]
  rw [gaussMersenne_eq_linear_comb, one_pow, ← hpow]
  ring

/-- Binet formula `GM_n = (2 ^ n - 1 ^ n) + i * (2 ^ (n - 1) - 1 ^ (n - 1))` over `ℂ` in terms of
the characteristic roots `2` and `1`, valid for every `n : ℕ` using integer exponents. -/
theorem gaussMersenne_binet (n : ℕ) :
    gaussMersenne n =
      ((2 : ℂ) ^ (n : ℤ) - (1 : ℂ) ^ (n : ℤ)) +
        Complex.I * ((2 : ℂ) ^ ((n : ℤ) - 1) - (1 : ℂ) ^ ((n : ℤ) - 1)) := by
  rw [gaussMersenne_eq_two_zpow, zpow_natCast, one_zpow, one_zpow]

/-- Natural-power Binet formula `GM_n = (2 ^ n - 1) + i * (2 ^ (n - 1) - 1)` for `1 ≤ n`. -/
theorem gaussMersenne_eq_two_pow {n : ℕ} (hn : 1 ≤ n) :
    gaussMersenne n = ((2 : ℂ) ^ n - 1) + Complex.I * ((2 : ℂ) ^ (n - 1) - 1) := by
  rw [gaussMersenne_eq_two_zpow]
  have hexp : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]

private theorem two_zpow_sub_one_mul_two (z : ℤ) :
    (2 : ℂ) ^ (z - 1) * 2 = (2 : ℂ) ^ z := by
  rw [← zpow_add_one₀ (by norm_num : (2 : ℂ) ≠ 0), sub_add_cancel]

/-- Catalan's identity for Gaussian Mersenne numbers: for `m ≤ n`,
`GM_{n + m} * GM_{n - m} - GM_n ^ 2` equals
`((2 ^ n - 2 ^ (n + m - 1)) + (2 ^ (n - m - 1) - 2 ^ (n - m)))`
`+ i * 3 * (2 ^ n - 2 ^ (n + m - 1) - 2 ^ (n - m - 1))`. -/
theorem gaussMersenne_catalan {n m : ℕ} (hm : m ≤ n) :
    gaussMersenne (n + m) * gaussMersenne (n - m) - gaussMersenne n ^ 2 =
      (((2 : ℂ) ^ (n : ℤ) - (2 : ℂ) ^ ((n : ℤ) + m - 1)) +
        ((2 : ℂ) ^ ((n : ℤ) - m - 1) - (2 : ℂ) ^ ((n : ℤ) - m))) +
        Complex.I * 3 *
          ((2 : ℂ) ^ (n : ℤ) - (2 : ℂ) ^ ((n : ℤ) + m - 1) - (2 : ℂ) ^ ((n : ℤ) - m - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [Nat.add_sub_cancel_left]
  rw [gaussMersenne_eq_linear_comb (m + d + m), gaussMersenne_eq_linear_comb d,
    gaussMersenne_eq_linear_comb (m + d), one_pow, one_pow, one_pow]
  let u : ℂ := (2 : ℂ) ^ ((d : ℤ) - 1)
  have hd : (2 : ℂ) ^ d = 2 * u := by
    rw [← zpow_natCast, ← two_zpow_sub_one_mul_two (d : ℤ), mul_comm]
  have h1 : (2 : ℂ) ^ ((m + d : ℕ) : ℤ) = 2 * u * (2 : ℂ) ^ m := by
    rw [zpow_natCast, pow_add, hd]
    ring
  have h2 : (2 : ℂ) ^ (((m + d : ℕ) : ℤ) + m - 1) = u * ((2 : ℂ) ^ m) ^ 2 := by
    have hexp : ((m + d : ℕ) : ℤ) + m - 1 = ((d : ℤ) - 1) + ((2 * m : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_natCast, pow_mul']
  have h3 : (2 : ℂ) ^ (((m + d : ℕ) : ℤ) - m - 1) = u := by
    congr 1
    push_cast
    ring
  have h4 : (2 : ℂ) ^ (((m + d : ℕ) : ℤ) - m) = 2 * u := by
    have hexp : ((m + d : ℕ) : ℤ) - m = (d : ℤ) := by
      push_cast
      ring
    rw [hexp, zpow_natCast, hd]
  have hmdm : (2 : ℂ) ^ (m + d + m) = 2 * u * ((2 : ℂ) ^ m) ^ 2 := by
    rw [pow_add, pow_add, hd]
    ring
  have hmd : (2 : ℂ) ^ (m + d) = 2 * u * (2 : ℂ) ^ m := by
    rw [pow_add, hd]
    ring
  rw [h1, h2, h3, h4, hmdm, hmd, hd]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Cassini's identity for Gaussian Mersenne numbers: for `1 ≤ n`,
`GM_{n + 1} * GM_{n - 1} - GM_n ^ 2 = (2 ^ (n - 2) - 2 ^ (n - 1)) - i * (3 * 2 ^ (n - 2))`,
derived by specializing Catalan's identity at `m = 1`. -/
theorem gaussMersenne_cassini {n : ℕ} (hn : 1 ≤ n) :
    gaussMersenne (n + 1) * gaussMersenne (n - 1) - gaussMersenne n ^ 2 =
      ((2 : ℂ) ^ ((n : ℤ) - 2) - (2 : ℂ) ^ ((n : ℤ) - 1)) -
        Complex.I * (3 * (2 : ℂ) ^ ((n : ℤ) - 2)) := by
  have hcat := gaussMersenne_catalan (n := n) (m := 1) hn
  have he1 : (n : ℤ) + (1 : ℕ) - 1 = (n : ℤ) := by omega
  have he2 : (n : ℤ) - (1 : ℕ) - 1 = (n : ℤ) - 2 := by omega
  have he3 : (n : ℤ) - (1 : ℕ) = (n : ℤ) - 1 := by omega
  rw [he1, he2, he3] at hcat
  rw [hcat]
  ring

/-- Natural-power Cassini identity for Gaussian Mersenne numbers when `2 ≤ n`:
`GM_{n + 1} * GM_{n - 1} - GM_n ^ 2 = (2 ^ (n - 2) - 2 ^ (n - 1)) - i * (3 * 2 ^ (n - 2))`. -/
theorem gaussMersenne_cassini_pow {n : ℕ} (hn : 2 ≤ n) :
    gaussMersenne (n + 1) * gaussMersenne (n - 1) - gaussMersenne n ^ 2 =
      ((2 : ℂ) ^ (n - 2) - (2 : ℂ) ^ (n - 1)) -
        Complex.I * (3 * (2 : ℂ) ^ (n - 2)) := by
  rw [gaussMersenne_cassini (by omega)]
  have he2 : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
  have he1 : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  rw [he2, he1, zpow_natCast, zpow_natCast]

/-- D'Ocagne's identity for Gaussian Mersenne numbers valid for all `n, m : ℕ` via integer
exponents: `GM_{m + 1} * GM_n - GM_m * GM_{n + 1}` equals
`(2 ^ (n - 1) - 2 ^ (m - 1)) + i * 3 * (2 ^ (n - 1) - 2 ^ (m - 1))`. -/
theorem gaussMersenne_docagne_zpow (n m : ℕ) :
    gaussMersenne (m + 1) * gaussMersenne n - gaussMersenne m * gaussMersenne (n + 1) =
      ((2 : ℂ) ^ ((n : ℤ) - 1) - (2 : ℂ) ^ ((m : ℤ) - 1)) +
        Complex.I * 3 * ((2 : ℂ) ^ ((n : ℤ) - 1) - (2 : ℂ) ^ ((m : ℤ) - 1)) := by
  rw [gaussMersenne_eq_linear_comb (m + 1), gaussMersenne_eq_linear_comb n,
    gaussMersenne_eq_linear_comb m, gaussMersenne_eq_linear_comb (n + 1),
    one_pow, one_pow, one_pow, one_pow, pow_succ, pow_succ]
  have hn1 : (2 : ℂ) ^ n = (2 : ℂ) ^ ((n : ℤ) - 1) * 2 := by
    rw [two_zpow_sub_one_mul_two, zpow_natCast]
  have hm1 : (2 : ℂ) ^ m = (2 : ℂ) ^ ((m : ℤ) - 1) * 2 := by
    rw [two_zpow_sub_one_mul_two, zpow_natCast]
  rw [hn1, hm1]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- D'Ocagne's identity for Gaussian Mersenne numbers in natural-power form for `1 ≤ n` and
`1 ≤ m`: `GM_{m + 1} * GM_n - GM_m * GM_{n + 1}` equals
`(2 ^ (n - 1) - 2 ^ (m - 1)) + i * 3 * (2 ^ (n - 1) - 2 ^ (m - 1))`. -/
theorem gaussMersenne_docagne {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    gaussMersenne (m + 1) * gaussMersenne n - gaussMersenne m * gaussMersenne (n + 1) =
      ((2 : ℂ) ^ (n - 1) - (2 : ℂ) ^ (m - 1)) +
        Complex.I * 3 * ((2 : ℂ) ^ (n - 1) - (2 : ℂ) ^ (m - 1)) := by
  rw [gaussMersenne_docagne_zpow]
  have hne : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  have hme : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
  rw [hne, hme, zpow_natCast, zpow_natCast]

/-- Formal power series generating function `∑_{j ≥ 0} GM_j * X ^ j` of `gaussMersenne` in
`PowerSeries ℂ`. -/
noncomputable def gaussMersennePowerSeries : PowerSeries ℂ :=
  PowerSeries.mk gaussMersenne

/-- Unfolding identity for `gaussMersennePowerSeries`. -/
theorem gaussMersennePowerSeries_def :
    gaussMersennePowerSeries = PowerSeries.mk gaussMersenne :=
  rfl

/-- Coefficient extraction for `gaussMersennePowerSeries`. -/
@[simp, grind =]
theorem coeff_gaussMersennePowerSeries (j : ℕ) :
    PowerSeries.coeff j gaussMersennePowerSeries = gaussMersenne j :=
  PowerSeries.coeff_mk j _

/-- Constant coefficient `GM_0 = -i / 2` of `gaussMersennePowerSeries`. -/
@[simp, grind =]
theorem constantCoeff_gaussMersennePowerSeries :
    PowerSeries.constantCoeff gaussMersennePowerSeries = -Complex.I / 2 := by
  simp [gaussMersennePowerSeries_def]

/-- Rational formal power series identity
`(1 - 3 * X + 2 * X ^ 2) * gaussMersennePowerSeries = X + i * (3 / 2 * X - 1 / 2)` in
`PowerSeries ℂ`. -/
theorem mul_gaussMersennePowerSeries :
    (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * gaussMersennePowerSeries =
      PowerSeries.X +
        PowerSeries.C Complex.I *
          (PowerSeries.C (3 / 2 : ℂ) * PowerSeries.X - PowerSeries.C (1 / 2 : ℂ)) := by
  ext n
  cases n with
  | zero =>
    simp [sub_mul, add_mul, sq, mul_assoc,
      show (3 : PowerSeries ℂ) = PowerSeries.C 3 from rfl,
      show (2 : PowerSeries ℂ) = PowerSeries.C 2 from rfl]
    ring
  | succ n =>
    cases n with
    | zero =>
      simp [sub_mul, add_mul, sq, mul_assoc, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul,
        show (3 : PowerSeries ℂ) = PowerSeries.C 3 from rfl,
        show (2 : PowerSeries ℂ) = PowerSeries.C 2 from rfl]
      ring
    | succ m =>
      have hX2 :
          PowerSeries.coeff (m + 2) (PowerSeries.X ^ 2 * gaussMersennePowerSeries) =
            gaussMersenne m := by
        rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          coeff_gaussMersennePowerSeries]
      have hX1 :
          PowerSeries.coeff (m + 2) (PowerSeries.X * gaussMersennePowerSeries) =
            gaussMersenne (m + 1) := by
        rw [PowerSeries.coeff_succ_X_mul, coeff_gaussMersennePowerSeries]
      have hm1 : m + 1 + 1 ≠ 1 := by omega
      have hm0 : m + 1 + 1 ≠ 0 := by omega
      simp only [sub_mul, add_mul, one_mul, map_add, map_sub, mul_assoc,
        show (3 : PowerSeries ℂ) = PowerSeries.C 3 from rfl,
        show (2 : PowerSeries ℂ) = PowerSeries.C 2 from rfl,
        PowerSeries.coeff_C_mul, coeff_gaussMersennePowerSeries, hX1, hX2, PowerSeries.coeff_X,
        PowerSeries.coeff_C, hm1, hm0, ↓reduceIte, gaussMersenne_add_two]
      ring

/-- The denominator `1 - 3 * X + 2 * X ^ 2` is a unit in `PowerSeries ℂ`. -/
theorem isUnit_gaussMersenneDenomPowerSeries :
    IsUnit (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 : PowerSeries ℂ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

/-- Explicit formal power series quotient identity expressing `gaussMersennePowerSeries` as
`X + i * (3 / 2 * X - 1 / 2)` multiplied by the inverse of `1 - 3 * X + 2 * X ^ 2`. -/
theorem gaussMersennePowerSeries_eq_mul_inv :
    gaussMersennePowerSeries =
      (PowerSeries.X +
          PowerSeries.C Complex.I *
            (PowerSeries.C (3 / 2 : ℂ) * PowerSeries.X - PowerSeries.C (1 / 2 : ℂ))) *
        ((isUnit_gaussMersenneDenomPowerSeries.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
  let u : (PowerSeries ℂ)ˣ := isUnit_gaussMersenneDenomPowerSeries.unit
  let v : PowerSeries ℂ := ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)
  have hinv : (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 : PowerSeries ℂ) * v = 1 := by
    have h : (u : PowerSeries ℂ) * v = 1 := Units.mul_inv u
    rwa [IsUnit.unit_spec] at h
  calc
    gaussMersennePowerSeries
      = 1 * gaussMersennePowerSeries := (one_mul _).symm
    _ = ((1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 : PowerSeries ℂ) * v) *
          gaussMersennePowerSeries := by rw [hinv]
    _ = ((1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 : PowerSeries ℂ) *
          gaussMersennePowerSeries) * v := by ring
    _ = (PowerSeries.X +
          PowerSeries.C Complex.I *
            (PowerSeries.C (3 / 2 : ℂ) * PowerSeries.X - PowerSeries.C (1 / 2 : ℂ))) * v := by
          rw [mul_gaussMersennePowerSeries]

/-- For `z : ℂ` with `‖z‖ < 1 / 2`, the power series `∑ GM_j * z ^ j` is summable. -/
theorem summable_gaussMersenne_mul_pow {z : ℂ} (hz : ‖z‖ < (1 / 2 : ℝ)) :
    Summable (fun j : ℕ ↦ gaussMersenne j * z ^ j) := by
  have h2z : ‖(2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have hz1 : ‖z‖ < 1 := by linarith
  have hlin :
      (fun j : ℕ ↦ gaussMersenne j * z ^ j) =
        fun j : ℕ ↦ (1 + Complex.I / 2) * ((2 : ℂ) * z) ^ j + (-1 - Complex.I) * z ^ j := by
    ext j
    rw [gaussMersenne_eq_linear_comb, one_pow, mul_pow]
    ring
  rw [hlin]
  exact ((summable_geometric_of_norm_lt_one h2z).mul_left (1 + Complex.I / 2)).add
    ((summable_geometric_of_norm_lt_one hz1).mul_left (-1 - Complex.I))

/-- Analytic generating function for Gaussian Mersenne numbers: for `z : ℂ` with `‖z‖ < 1 / 2`,
the series `∑_{j ≥ 0} GM_j * z ^ j` converges to
`(z + i * (3 / 2 * z - 1 / 2)) / (1 - 3 * z + 2 * z ^ 2)`. -/
theorem hasSum_gaussMersenne_mul_pow {z : ℂ} (hz : ‖z‖ < (1 / 2 : ℝ)) :
    HasSum (fun j : ℕ ↦ gaussMersenne j * z ^ j)
      ((z + Complex.I * (3 / 2 * z - 1 / 2)) / (1 - 3 * z + 2 * z ^ 2)) := by
  have hsum := (summable_gaussMersenne_mul_pow hz).hasSum
  have hrec (r : ℕ) :
      gaussMersenne (r + 2) * z ^ (r + 2) =
        (3 * z) * (gaussMersenne (r + 1) * z ^ (r + 1)) -
          (2 * z ^ 2) * (gaussMersenne r * z ^ r) := by
    rw [gaussMersenne_add_two]
    ring
  have hlin := hsum.one_sub_add_mul_eq_of_linearRec₂ (D := 3 * z) (S := 2 * z ^ 2) hrec
  simp only [pow_zero, pow_one, gaussMersenne_zero, gaussMersenne_one, mul_one, one_mul] at hlin
  have hdenom := mersenneDenom_ne_zero_complex hz
  have hval :
      (∑' j : ℕ, gaussMersenne j * z ^ j) =
        (z + Complex.I * (3 / 2 * z - 1 / 2)) / (1 - 3 * z + 2 * z ^ 2) := by
    rw [eq_div_iff hdenom, mul_comm, hlin]
    ring
  rwa [hval] at hsum

/-- Topological sum formula
`∑' j, GM_j * z ^ j = (z + i * (3 / 2 * z - 1 / 2)) / (1 - 3 * z + 2 * z ^ 2)` for `‖z‖ < 1 / 2`. -/
theorem tsum_gaussMersenne_mul_pow {z : ℂ} (hz : ‖z‖ < (1 / 2 : ℝ)) :
    (∑' j : ℕ, gaussMersenne j * z ^ j) =
      (z + Complex.I * (3 / 2 * z - 1 / 2)) / (1 - 3 * z + 2 * z ^ 2) :=
  (hasSum_gaussMersenne_mul_pow hz).tsum_eq

/-! ### Section 3.2: Generalized `k`-Gaussian Mersenne numbers and their identities -/

private theorem gauss_div_eq_of_eq_mul_add {k n s r : ℕ} (hn : n = s * k + r) (hr : r < k) :
    n / k = s := by
  have hk : 0 < k := Nat.zero_lt_of_lt hr
  rw [hn, add_comm, Nat.add_mul_div_right r s hk, Nat.div_eq_of_lt hr, zero_add]

private theorem gauss_mod_eq_of_eq_mul_add {k n s r : ℕ} (hn : n = s * k + r) (hr : r < k) :
    n % k = r := by
  rw [hn, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- Generalized `k`-Gaussian Mersenne numbers `GM_n^{(k)}`, defined via the Euclidean quotient
`s = n / k` and remainder `r = n % k` in terms of the characteristic roots `2` and `1` by
`((2 ^ s - 1 ^ s) + i * (2 ^ (s - 1) - 1 ^ (s - 1))) ^ (k - r)`
`* ((2 ^ (s + 1) - 1 ^ (s + 1)) + i * (2 ^ s - 1 ^ s)) ^ r`. -/
noncomputable def genGaussMersenne (k n : ℕ) : ℂ :=
  (((2 : ℂ) ^ (n / k : ℤ) - (1 : ℂ) ^ (n / k : ℤ)) +
      Complex.I * ((2 : ℂ) ^ ((n / k : ℤ) - 1) - (1 : ℂ) ^ ((n / k : ℤ) - 1))) ^ (k - n % k) *
    (((2 : ℂ) ^ ((n / k : ℤ) + 1) - (1 : ℂ) ^ ((n / k : ℤ) + 1)) +
      Complex.I * ((2 : ℂ) ^ (n / k : ℤ) - (1 : ℂ) ^ (n / k : ℤ))) ^ (n % k)

/-- Unfolding identity for `genGaussMersenne`. -/
theorem genGaussMersenne_def (k n : ℕ) :
    genGaussMersenne k n =
      (((2 : ℂ) ^ (n / k : ℤ) - (1 : ℂ) ^ (n / k : ℤ)) +
          Complex.I * ((2 : ℂ) ^ ((n / k : ℤ) - 1) - (1 : ℂ) ^ ((n / k : ℤ) - 1))) ^ (k - n % k) *
        (((2 : ℂ) ^ ((n / k : ℤ) + 1) - (1 : ℂ) ^ ((n / k : ℤ) + 1)) +
          Complex.I * ((2 : ℂ) ^ (n / k : ℤ) - (1 : ℂ) ^ (n / k : ℤ))) ^ (n % k) :=
  rfl

/-- Representation of `genGaussMersenne k n` in terms of `gaussMersenne` at quotient `n / k` and
remainder `n % k`. -/
theorem genGaussMersenne_eq_div_mod (k n : ℕ) :
    genGaussMersenne k n =
      gaussMersenne (n / k) ^ (k - n % k) * gaussMersenne (n / k + 1) ^ (n % k) := by
  rw [genGaussMersenne_def, gaussMersenne_binet (n / k), gaussMersenne_binet (n / k + 1)]
  have hdiv : ((n / k : ℕ) : ℤ) = (n / k : ℤ) := by push_cast; rfl
  have hcast : ((n / k + 1 : ℕ) : ℤ) = (n / k : ℤ) + 1 := by push_cast; rfl
  have hsub : ((n / k + 1 : ℕ) : ℤ) - 1 = (n / k : ℤ) := by rw [hcast]; ring
  rw [hsub, hcast, hdiv]

/-- Fundamental factorization `GM_n^{(k)} = GM_s ^ (k - r) * GM_{s + 1} ^ r` whenever
`n = s * k + r` with `r < k`. -/
theorem genGaussMersenne_eq_gaussMersenne_pow {k n s r : ℕ} (hn : n = s * k + r) (hr : r < k) :
    genGaussMersenne k n = gaussMersenne s ^ (k - r) * gaussMersenne (s + 1) ^ r := by
  rw [genGaussMersenne_eq_div_mod, gauss_div_eq_of_eq_mul_add hn hr,
    gauss_mod_eq_of_eq_mul_add hn hr]

/-- At `k = 1`, the generalized `1`-Gaussian Mersenne sequence coincides with `gaussMersenne`. -/
@[simp, grind =]
theorem genGaussMersenne_one (n : ℕ) : genGaussMersenne 1 n = gaussMersenne n := by
  rw [genGaussMersenne_eq_gaussMersenne_pow (s := n) (r := 0) (by simp) Nat.one_pos]
  simp

/-- Along multiples `n * k`, the generalized `k`-Gaussian Mersenne number equals `GM_n ^ k`. -/
theorem genGaussMersenne_mul (k n : ℕ) : genGaussMersenne k (n * k) = gaussMersenne n ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [genGaussMersenne_eq_div_mod]
  · rw [genGaussMersenne_eq_gaussMersenne_pow (s := n) (r := 0) (by simp) (Nat.pos_of_ne_zero hk)]
    simp

/-- Commuted-index multiple formula `GM_{k * n}^{(k)} = GM_n ^ k`. -/
theorem genGaussMersenne_mul' (k n : ℕ) : genGaussMersenne k (k * n) = gaussMersenne n ^ k := by
  rw [mul_comm, genGaussMersenne_mul]

/-- Step-across-multiple recurrence
`GM_{s * n + 1}^{(s)} = 3 * GM_{s * n}^{(s)} - 2 * GM_{s * n - 1}^{(s)}` for `1 ≤ n` and
`1 ≤ s`. -/
theorem genGaussMersenne_mul_add_one {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    genGaussMersenne s (s * n + 1) =
      3 * genGaussMersenne s (s * n) - 2 * genGaussMersenne s (s * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp only [one_mul, genGaussMersenne_one, Nat.add_sub_cancel]
    exact gaussMersenne_add_two m
  · have h1 :
        genGaussMersenne s (s * (m + 1) + 1) =
          gaussMersenne (m + 1) ^ (s - 1) * gaussMersenne (m + 2) := by
      rw [genGaussMersenne_eq_gaussMersenne_pow (s := m + 1) (r := 1) (by ring) hs2, pow_one]
    have h0 : genGaussMersenne s (s * (m + 1)) = gaussMersenne (m + 1) ^ s :=
      genGaussMersenne_mul' s (m + 1)
    have hm1 : s * (m + 1) - 1 = m * s + (s - 1) := by
      have hmul : s * (m + 1) = m * s + s := by ring
      omega
    have hprev :
        genGaussMersenne s (s * (m + 1) - 1) =
          gaussMersenne m * gaussMersenne (m + 1) ^ (s - 1) := by
      rw [genGaussMersenne_eq_gaussMersenne_pow hm1 (by omega)]
      have hsub : s - (s - 1) = 1 := by omega
      rw [hsub, pow_one]
    have hpow :
        gaussMersenne (m + 1) ^ s = gaussMersenne (m + 1) ^ (s - 1) * gaussMersenne (m + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ]
    rw [h1, h0, hprev, hpow, gaussMersenne_add_two m]
    ring

/-- Even-index `2`-Gaussian Mersenne identity `GM_{2 * n}^{(2)} = GM_n ^ 2`. -/
theorem genGaussMersenne_two_two_mul (n : ℕ) :
    genGaussMersenne 2 (2 * n) = gaussMersenne n ^ 2 :=
  genGaussMersenne_mul' 2 n

/-- Odd-index `2`-Gaussian Mersenne identity `GM_{2 * n + 1}^{(2)} = GM_n * GM_{n + 1}`. -/
theorem genGaussMersenne_two_two_mul_add_one (n : ℕ) :
    genGaussMersenne 2 (2 * n + 1) = gaussMersenne n * gaussMersenne (n + 1) := by
  rw [genGaussMersenne_eq_gaussMersenne_pow (s := n) (r := 1) (by ring) (by decide)]
  simp

/-- Three-term relation
`GM_{2 * n + 1}^{(2)} = 3 * GM_{2 * n}^{(2)} - 2 * GM_{2 * n - 1}^{(2)}` for `1 ≤ n`. -/
theorem genGaussMersenne_two_two_mul_add_one_rec {n : ℕ} (hn : 1 ≤ n) :
    genGaussMersenne 2 (2 * n + 1) =
      3 * genGaussMersenne 2 (2 * n) - 2 * genGaussMersenne 2 (2 * n - 1) :=
  genGaussMersenne_mul_add_one hn (by decide)

/-- Multiple-of-`3` identity `GM_{3 * n}^{(3)} = GM_n ^ 3` for `3`-Gaussian Mersenne numbers. -/
theorem genGaussMersenne_three_three_mul (n : ℕ) :
    genGaussMersenne 3 (3 * n) = gaussMersenne n ^ 3 :=
  genGaussMersenne_mul' 3 n

/-- Remainder-`1` identity `GM_{3 * n + 1}^{(3)} = GM_n ^ 2 * GM_{n + 1}` for `3`-Gaussian
Mersenne numbers. -/
theorem genGaussMersenne_three_three_mul_add_one (n : ℕ) :
    genGaussMersenne 3 (3 * n + 1) = gaussMersenne n ^ 2 * gaussMersenne (n + 1) := by
  rw [genGaussMersenne_eq_gaussMersenne_pow (s := n) (r := 1) (by ring) (by decide)]
  simp

/-- Three-term relation
`GM_{3 * n + 1}^{(3)} = 3 * GM_{3 * n}^{(3)} - 2 * GM_{3 * n - 1}^{(3)}` for `1 ≤ n`. -/
theorem genGaussMersenne_three_three_mul_add_one_rec {n : ℕ} (hn : 1 ≤ n) :
    genGaussMersenne 3 (3 * n + 1) =
      3 * genGaussMersenne 3 (3 * n) - 2 * genGaussMersenne 3 (3 * n - 1) :=
  genGaussMersenne_mul_add_one hn (by decide)

/-- Remainder-`2` identity `GM_{3 * n + 2}^{(3)} = GM_n * GM_{n + 1} ^ 2` for `3`-Gaussian
Mersenne numbers. -/
theorem genGaussMersenne_three_three_mul_add_two (n : ℕ) :
    genGaussMersenne 3 (3 * n + 2) = gaussMersenne n * gaussMersenne (n + 1) ^ 2 := by
  rw [genGaussMersenne_eq_gaussMersenne_pow (s := n) (r := 2) (by ring) (by decide)]
  simp

/-- Exact value `GM_3^{(5)} = -1 / 4` at `k = 5`, `n = 3`. -/
theorem genGaussMersenne_five_three : genGaussMersenne 5 3 = -1 / 4 := by
  rw [genGaussMersenne_eq_gaussMersenne_pow (s := 0) (r := 3) rfl (by decide),
    gaussMersenne_zero, gaussMersenne_one]
  linear_combination (1 / 4 : ℂ) * Complex.I_sq

/-- Discrepancy witness confirming that `GM_3^{(5)} = -1 / 4` is distinct from `-i / 4`. -/
theorem genGaussMersenne_five_three_ne_paper_typo :
    genGaussMersenne 5 3 ≠ -Complex.I / 4 := by
  rw [genGaussMersenne_five_three]
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

/-- Verification of all 30 values of `genGaussMersenne k n` for `k ∈ {1, 2, 3, 4, 5}` and
`n ∈ {0, 1, 2, 3, 4, 5}`. -/
theorem genGaussMersenne_table_three :
    (genGaussMersenne 1 0 = -Complex.I / 2 ∧
      genGaussMersenne 2 0 = -1 / 4 ∧
      genGaussMersenne 3 0 = Complex.I / 8 ∧
      genGaussMersenne 4 0 = 1 / 16 ∧
      genGaussMersenne 5 0 = -Complex.I / 32) ∧
    (genGaussMersenne 1 1 = 1 ∧
      genGaussMersenne 2 1 = -Complex.I / 2 ∧
      genGaussMersenne 3 1 = -1 / 4 ∧
      genGaussMersenne 4 1 = Complex.I / 8 ∧
      genGaussMersenne 5 1 = 1 / 16) ∧
    (genGaussMersenne 1 2 = 3 + Complex.I ∧
      genGaussMersenne 2 2 = 1 ∧
      genGaussMersenne 3 2 = -Complex.I / 2 ∧
      genGaussMersenne 4 2 = -1 / 4 ∧
      genGaussMersenne 5 2 = Complex.I / 8) ∧
    (genGaussMersenne 1 3 = 7 + 3 * Complex.I ∧
      genGaussMersenne 2 3 = 3 + Complex.I ∧
      genGaussMersenne 3 3 = 1 ∧
      genGaussMersenne 4 3 = -Complex.I / 2 ∧
      genGaussMersenne 5 3 = -1 / 4) ∧
    (genGaussMersenne 1 4 = 15 + 7 * Complex.I ∧
      genGaussMersenne 2 4 = 8 + 6 * Complex.I ∧
      genGaussMersenne 3 4 = 3 + Complex.I ∧
      genGaussMersenne 4 4 = 1 ∧
      genGaussMersenne 5 4 = -Complex.I / 2) ∧
    (genGaussMersenne 1 5 = 31 + 15 * Complex.I ∧
      genGaussMersenne 2 5 = 18 + 16 * Complex.I ∧
      genGaussMersenne 3 5 = 8 + 6 * Complex.I ∧
      genGaussMersenne 4 5 = 3 + Complex.I ∧
      genGaussMersenne 5 5 = 1) := by
  simp only [genGaussMersenne_eq_div_mod, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub,
    Nat.reduceAdd, gaussMersenne_zero, gaussMersenne_one, gaussMersenne_two, gaussMersenne_three,
    gaussMersenne_four, gaussMersenne_five]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (norm_num [pow_succ, pow_zero, Complex.ext_iff])

/-- Consecutive `k`-th power difference `GM_{s + 1} ^ k - GM_s ^ k` expressed as the generalized
`k`-Gaussian Mersenne difference `GM_{s * k + k}^{(k)} - GM_{s * k}^{(k)}`. -/
theorem gaussMersenne_succ_pow_sub_pow (k s : ℕ) :
    gaussMersenne (s + 1) ^ k - gaussMersenne s ^ k =
      genGaussMersenne k (s * k + k) - genGaussMersenne k (s * k) := by
  have hadd : s * k + k = (s + 1) * k := by ring
  rw [hadd, genGaussMersenne_mul, genGaussMersenne_mul]

/-- Shifted Cassini identity for `2`-Gaussian Mersenne numbers: for `1 < n + m`,
`GM_{2 * (n + m - 1)}^{(2)} - GM_{n + m} * GM_{n + m - 2}`
`= (2 ^ (n + m - 2) - 2 ^ (n + m - 3)) + i * (3 * 2 ^ (n + m - 3))` using integer powers. -/
theorem genGaussMersenne_two_sub_mul {n m : ℕ} (hnm : 1 < n + m) :
    genGaussMersenne 2 (2 * (n + m - 1)) - gaussMersenne (n + m) * gaussMersenne (n + m - 2) =
      ((2 : ℂ) ^ ((n : ℤ) + m - 2) - (2 : ℂ) ^ ((n : ℤ) + m - 3)) +
        Complex.I * (3 * (2 : ℂ) ^ ((n : ℤ) + m - 3)) := by
  obtain ⟨t, ht⟩ : ∃ t, n + m = t + 2 := ⟨n + m - 2, by omega⟩
  have hcast : (n : ℤ) + m = (t : ℤ) + 2 := by omega
  rw [ht, hcast]
  have hsub1 : t + 2 - 1 = t + 1 := by omega
  have hsub2 : t + 2 - 2 = t := by omega
  rw [hsub1, hsub2, genGaussMersenne_two_two_mul]
  have hcass := gaussMersenne_cassini (n := t + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hcass
  have he2 : ((t + 1 : ℕ) : ℤ) - 2 = (t : ℤ) + 2 - 3 := by omega
  have he1 : ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) + 2 - 2 := by omega
  rw [he2, he1] at hcass
  linear_combination -hcass

/-- Natural-power shifted Cassini identity for `2`-Gaussian Mersenne numbers when `3 ≤ n + m`. -/
theorem genGaussMersenne_two_sub_mul_pow {n m : ℕ} (hnm : 3 ≤ n + m) :
    genGaussMersenne 2 (2 * (n + m - 1)) - gaussMersenne (n + m) * gaussMersenne (n + m - 2) =
      ((2 : ℂ) ^ (n + m - 2) - (2 : ℂ) ^ (n + m - 3)) +
        Complex.I * (3 * (2 : ℂ) ^ (n + m - 3)) := by
  rw [genGaussMersenne_two_sub_mul (by omega)]
  have he2 : (n : ℤ) + m - 2 = ((n + m - 2 : ℕ) : ℤ) := by omega
  have he3 : (n : ℤ) + m - 3 = ((n + m - 3 : ℕ) : ℤ) := by omega
  rw [he2, he3, zpow_natCast, zpow_natCast]

/-- Explicit evaluation at `n = 2`, `m = 1`:
`GM_4^{(2)} - GM_3 * GM_1 = 1 + 3 * i`. -/
theorem genGaussMersenne_two_sub_mul_eval_two_one :
    genGaussMersenne 2 (2 * (2 + 1 - 1)) - gaussMersenne (2 + 1) * gaussMersenne (2 + 1 - 2) =
      1 + 3 * Complex.I := by
  rw [genGaussMersenne_two_sub_mul_pow (n := 2) (m := 1) (by decide)]
  norm_num
  ring

/-- Counterexample to the unshifted exponent formula `(2 ^ (n + m - 1) - 2 ^ (n + m - 2))`
`+ i * (3 * 2 ^ (n + m - 2))` at `n = 2`, `m = 1` (`1 < 2 + 1`): the left-hand side equals
`1 + 3 * i`, whereas the unshifted formula evaluates to `2 + 6 * i`. -/
theorem genGaussMersenne_two_sub_mul_typo_counterexample :
    (1 < 2 + 1) ∧
      genGaussMersenne 2 (2 * (2 + 1 - 1)) - gaussMersenne (2 + 1) * gaussMersenne (2 + 1 - 2) ≠
        ((2 : ℂ) ^ (2 + 1 - 1 : ℕ) - (2 : ℂ) ^ (2 + 1 - 2 : ℕ)) +
          Complex.I * (3 * (2 : ℂ) ^ (2 + 1 - 2 : ℕ)) := by
  refine ⟨by decide, ?_⟩
  rw [genGaussMersenne_two_sub_mul_eval_two_one]
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

private theorem genGaussMersenne_cassini_of_lt {n k a : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (ha : a < k) :
    genGaussMersenne k (n * k + a - 1) ^ 2 -
        genGaussMersenne k (n * k + a) * genGaussMersenne k (n * k + a - 2) =
      if a = 1 then
        gaussMersenne n ^ (2 * k - 2) *
          (((2 : ℂ) ^ (n - 1) - (2 : ℂ) ^ (n - 2)) + Complex.I * (3 * (2 : ℂ) ^ (n - 2)))
      else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rcases a with _ | _ | b
  · simp only [add_zero]
    have h0 : genGaussMersenne k ((m + 1) * k) = gaussMersenne (m + 1) ^ k :=
      genGaussMersenne_mul k (m + 1)
    have h2 : (m + 1) * k - 2 = m * k + (k - 2) := by
      have hmul : (m + 1) * k = m * k + k := by ring
      omega
    have h1 : (m + 1) * k - 1 = m * k + (k - 1) := by
      have hmul : (m + 1) * k = m * k + k := by ring
      omega
    rw [h0, genGaussMersenne_eq_gaussMersenne_pow h2 (by omega),
      genGaussMersenne_eq_gaussMersenne_pow h1 (by omega)]
    have hk2 : k - (k - 2) = 2 := by omega
    have hk1 : k - (k - 1) = 1 := by omega
    rw [hk2, hk1]
    have hpow :
        (gaussMersenne m ^ 1 * gaussMersenne (m + 1) ^ (k - 1)) ^ 2 =
          gaussMersenne (m + 1) ^ k * (gaussMersenne m ^ 2 * gaussMersenne (m + 1) ^ (k - 2)) := by
      calc
        (gaussMersenne m ^ 1 * gaussMersenne (m + 1) ^ (k - 1)) ^ 2
          = gaussMersenne m ^ 2 * gaussMersenne (m + 1) ^ ((k - 1) + (k - 1)) := by
              rw [pow_add]
              ring
        _ = gaussMersenne m ^ 2 * gaussMersenne (m + 1) ^ (k + (k - 2)) := by
              congr 2
              omega
        _ = gaussMersenne (m + 1) ^ k *
              (gaussMersenne m ^ 2 * gaussMersenne (m + 1) ^ (k - 2)) := by
              rw [pow_add]
              ring
    rw [hpow, sub_self]
    simp
  · simp only [↓reduceIte, Nat.add_sub_cancel]
    have ha1 :
        genGaussMersenne k ((m + 1) * k + 1) =
          gaussMersenne (m + 1) ^ (k - 1) * gaussMersenne (m + 2) := by
      rw [genGaussMersenne_eq_gaussMersenne_pow (s := m + 1) (r := 1) rfl hk, pow_one]
    have hm1 : (m + 1) * k + 1 - 2 = m * k + (k - 1) := by
      have hmul : (m + 1) * k = m * k + k := by ring
      omega
    have ha_prev :
        genGaussMersenne k ((m + 1) * k + 1 - 2) =
          gaussMersenne m * gaussMersenne (m + 1) ^ (k - 1) := by
      rw [genGaussMersenne_eq_gaussMersenne_pow hm1 (by omega)]
      have hk1 : k - (k - 1) = 1 := by omega
      rw [hk1, pow_one]
    have ha0 : genGaussMersenne k ((m + 1) * k) = gaussMersenne (m + 1) ^ k :=
      genGaussMersenne_mul k (m + 1)
    have hcass := gaussMersenne_cassini_pow (n := m + 1) hn
    simp only [Nat.add_sub_cancel] at hcass
    rw [ha1, ha_prev, ha0]
    have hpow1 :
        gaussMersenne (m + 1) ^ (k - 1) * gaussMersenne (m + 2) *
          (gaussMersenne m * gaussMersenne (m + 1) ^ (k - 1)) =
          gaussMersenne (m + 1) ^ (2 * k - 2) * (gaussMersenne (m + 2) * gaussMersenne m) := by
      have hexp : (k - 1) + (k - 1) = 2 * k - 2 := by omega
      calc
        gaussMersenne (m + 1) ^ (k - 1) * gaussMersenne (m + 2) *
            (gaussMersenne m * gaussMersenne (m + 1) ^ (k - 1))
          = (gaussMersenne (m + 1) ^ (k - 1) * gaussMersenne (m + 1) ^ (k - 1)) *
              (gaussMersenne (m + 2) * gaussMersenne m) := by ring
        _ = gaussMersenne (m + 1) ^ (2 * k - 2) *
              (gaussMersenne (m + 2) * gaussMersenne m) := by
              rw [← pow_add, hexp]
    have hpow2 :
        (gaussMersenne (m + 1) ^ k) ^ 2 =
          gaussMersenne (m + 1) ^ (2 * k - 2) * gaussMersenne (m + 1) ^ 2 := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hpow1, hpow2]
    have hsub_m : m + 1 - 2 = m - 1 := by omega
    rw [hsub_m] at hcass ⊢
    linear_combination -(gaussMersenne (m + 1) ^ (2 * k - 2)) * hcass
  · have hb1 : b + 2 ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hb1 h).elim]
    have hidx2 : (m + 1) * k + (b + 2) - 2 = (m + 1) * k + b := by omega
    have hidx1 : (m + 1) * k + (b + 2) - 1 = (m + 1) * k + (b + 1) := by omega
    rw [hidx2, hidx1,
      genGaussMersenne_eq_gaussMersenne_pow (s := m + 1) (r := b + 2) rfl ha,
      genGaussMersenne_eq_gaussMersenne_pow (s := m + 1) (r := b) rfl (by omega),
      genGaussMersenne_eq_gaussMersenne_pow (s := m + 1) (r := b + 1) rfl (by omega)]
    have hexp1 : (k - (b + 2)) + (k - b) = 2 * (k - (b + 1)) := by omega
    have hexp2 : (b + 2) + b = 2 * (b + 1) := by omega
    calc
      (gaussMersenne (m + 1) ^ (k - (b + 1)) * gaussMersenne (m + 2) ^ (b + 1)) ^ 2 -
          gaussMersenne (m + 1) ^ (k - (b + 2)) * gaussMersenne (m + 2) ^ (b + 2) *
            (gaussMersenne (m + 1) ^ (k - b) * gaussMersenne (m + 2) ^ b)
        = gaussMersenne (m + 1) ^ (2 * (k - (b + 1))) * gaussMersenne (m + 2) ^ (2 * (b + 1)) -
            (gaussMersenne (m + 1) ^ (k - (b + 2)) * gaussMersenne (m + 1) ^ (k - b)) *
              (gaussMersenne (m + 2) ^ (b + 2) * gaussMersenne (m + 2) ^ b) := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
              ring
      _ = 0 := by
            rw [← pow_add, ← pow_add, hexp1, hexp2, sub_self]

/-- General periodic Cassini identity for `k`-Gaussian Mersenne numbers (`2 ≤ n`, `2 ≤ k`,
arbitrary `a : ℕ`): at `q = n + a / k`, the difference
`(GM_{n * k + a - 1}^{(k)}) ^ 2 - GM_{n * k + a}^{(k)} * GM_{n * k + a - 2}^{(k)}` equals
`GM_q ^ (2 * k - 2) * ((2 ^ (q - 1) - 2 ^ (q - 2)) + i * (3 * 2 ^ (q - 2)))` when `a % k = 1`,
and `0` otherwise. -/
theorem genGaussMersenne_cassini_general {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (a : ℕ) :
    genGaussMersenne k (n * k + a - 1) ^ 2 -
        genGaussMersenne k (n * k + a) * genGaussMersenne k (n * k + a - 2) =
      if a % k = 1 then
        gaussMersenne (n + a / k) ^ (2 * k - 2) *
          (((2 : ℂ) ^ (n + a / k - 1) - (2 : ℂ) ^ (n + a / k - 2)) +
            Complex.I * (3 * (2 : ℂ) ^ (n + a / k - 2)))
      else 0 := by
  have hk0 : 0 < k := by omega
  have hdiv : n * k + a = (n + a / k) * k + a % k := by
    have h := Nat.div_add_mod a k
    calc
      n * k + a = n * k + (k * (a / k) + a % k) := by rw [h]
      _ = (n + a / k) * k + a % k := by ring
  rw [hdiv]
  exact genGaussMersenne_cassini_of_lt (hn.trans (Nat.le_add_right n (a / k))) hk
    (Nat.mod_lt a hk0)

/-- Cassini's identity for generalized `k`-Gaussian Mersenne numbers in the remainder range `a ≤ k`
(`2 ≤ n`, `2 ≤ k`): the difference
`(GM_{n * k + a - 1}^{(k)}) ^ 2 - GM_{n * k + a}^{(k)} * GM_{n * k + a - 2}^{(k)}` equals
`GM_n ^ (2 * k - 2) * ((2 ^ (n - 1) - 2 ^ (n - 2)) + i * (3 * 2 ^ (n - 2)))` if `a = 1`, and `0`
otherwise. -/
theorem genGaussMersenne_cassini {n k a : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (ha : a ≤ k) :
    genGaussMersenne k (n * k + a - 1) ^ 2 -
        genGaussMersenne k (n * k + a) * genGaussMersenne k (n * k + a - 2) =
      if a = 1 then
        gaussMersenne n ^ (2 * k - 2) *
          (((2 : ℂ) ^ (n - 1) - (2 : ℂ) ^ (n - 2)) + Complex.I * (3 * (2 : ℂ) ^ (n - 2)))
      else 0 := by
  rcases eq_or_lt_of_le ha with hka | hlt
  · subst hka
    rw [genGaussMersenne_cassini_general hn hk a, Nat.mod_self]
    have ha1 : a ≠ 1 := by omega
    simp [ha1]
  · exact genGaussMersenne_cassini_of_lt hn hk hlt

/-- Explicit evaluation of the generalized `2`-Gaussian Mersenne Cassini defect at `n = 2`,
`k = 2`, `a = 3`: `(GM_6^{(2)}) ^ 2 - GM_7^{(2)} * GM_5^{(2)} = -172 + 324 * i`. -/
theorem genGaussMersenne_cassini_unbounded_eval :
    genGaussMersenne 2 (2 * 2 + 3 - 1) ^ 2 -
      genGaussMersenne 2 (2 * 2 + 3) * genGaussMersenne 2 (2 * 2 + 3 - 2) =
        -172 + 324 * Complex.I := by
  rw [genGaussMersenne_cassini_general (n := 2) (k := 2) (by decide) (by decide) 3]
  norm_num [gaussMersenne_three, sq, Complex.ext_iff]

/-- Counterexample showing that the `a ≠ 1` branch of the generalized `k`-Gaussian Mersenne Cassini
identity does not vanish without the remainder-range bound `a ≤ k`: at `n = 2`, `k = 2`, `a = 3`
(`a ≡ 1 (mod 2)`), the Cassini expression evaluates to `-172 + 324 * i ≠ 0`. -/
theorem genGaussMersenne_cassini_unbounded_counterexample :
    (2 ≤ 2 ∧ 2 ≤ 2 ∧ (3 : ℕ) ≠ 1) ∧
      genGaussMersenne 2 (2 * 2 + 3 - 1) ^ 2 -
        genGaussMersenne 2 (2 * 2 + 3) * genGaussMersenne 2 (2 * 2 + 3 - 2) ≠ 0 := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  rw [genGaussMersenne_cassini_unbounded_eval]
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

end Papers.arxiv_2111_09592
