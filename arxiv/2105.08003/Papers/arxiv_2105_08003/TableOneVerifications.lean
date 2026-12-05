module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Winterhof, Zibi Xiao, "Binary
   Sequences Derived From Differences of Consecutive Primitive Roots", arXiv:2105.08003,
   https://arxiv.org/abs/2105.08003, DOI: https://doi.org/10.1109/tit.2021.3088143. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PeriodicSequenceComplexity
public import Papers.arxiv_2105_08003.Defs
public import Papers.arxiv_2105_08003.HeuristicTables
public import Papers.arxiv_2105_08003.TableCerts

import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Section 4 Table 1 Complete Verifications

This module completes the formal verification of all 9 rows of Section 4 Table 1 in Winterhof
and Xiao's paper (`main.tex`, lines 362–373):

* Rows 1–9 (`(T, p) = (3, 13)`, `(5, 19)`, `(7, 31)`, `(19, 67)`, `(31, 103)`, `(107, 379)`,
  `(127, 409)`, `(1279, 5281)`, `(2203, 6619)`): primality of `T` and `p`,
  `primRootPeriod p = T`, Mersenne primality `(2 ^ T - 1).Prime`, `orderOf (2 : ZMod T)`,
  largest-prime maximality `∀ p', p'.Prime → primRootPeriod p' = T → p' ≤ p`, exact rational
  primitive-root densities and 3-decimal enclosures, non-constancy and complexity bounds for
  Rows 1 and 3–9 (including boldface threshold checks at `(31, 103)` and `(127, 409)` and
  non-boldface checks at `(2203, 6619)`), and the Row 2 `(5, 19)` counterexample summary.

All proofs in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08003.le_thirteen_of_prime_primRootPeriod_eq_three`,
  `Papers.arxiv_2105_08003.le_thirtyOne_of_prime_primRootPeriod_eq_seven`,
  `Papers.arxiv_2105_08003.le_sixtySeven_of_prime_primRootPeriod_eq_nineteen`,
  `Papers.arxiv_2105_08003.le_oneHundredThree_of_prime_primRootPeriod_eq_thirtyOne`,
  `Papers.arxiv_2105_08003.le_379_of_prime_primRootPeriod_eq_107`,
  `Papers.arxiv_2105_08003.le_409_of_prime_primRootPeriod_eq_127`,
  `Papers.arxiv_2105_08003.le_5281_of_prime_primRootPeriod_eq_1279`,
  `Papers.arxiv_2105_08003.le_6619_of_prime_primRootPeriod_eq_2203`.
* `Papers.arxiv_2105_08003.primRootDensity_thirteen`, `primRootDensity_nineteen_bounds`,
  `primRootDensity_thirtyOne`, `primRootDensity_sixtySeven`, `primRootDensity_oneHundredThree`,
  `primRootDensity_379`, `primRootDensity_409`, `primRootDensity_5281`, and enclosures.
* `Papers.arxiv_2105_08003.table1_row1` through `Papers.arxiv_2105_08003.table1_row9`.

## Source correspondence

* `main.tex` (`arXiv:2105.08003`), §4 Table 1 (lines 358–373) and
  boldface criteria (lines 396–401).

## Formalization Notes

* Table 1 Row 2 `(T, p) = (5, 19)`: `primRootDiffSeq 19` is constant all-`1` (`L = 1 < 4`,
  `C = 0 < 4`), formalized in `HeuristicTables.lean`.
* Table 1 Row 9 `(T, p) = (2203, 6619)`: source prints `2204/6619 = 0.331...`; exact enclosure is
  `(0.332, 0.334)` (`primRootDensity_6619_bounds`).
-/

public section

namespace Papers.arxiv_2105_08003

scoped instance instFactPrime379 : Fact (Nat.Prime 379) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime409 : Fact (Nat.Prime 409) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime5281 : Fact (Nat.Prime 5281) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

scoped instance instFactPrime6619 : Fact (Nat.Prime 6619) :=
  ⟨prime_of_isPrimeCert (depth := 12) rfl (by norm_num)⟩

/-! ### Row 1: `(T, p) = (3, 13)` -/

/-- Largest-prime maximality for Table 1 Row 1 (`T = 3, p = 13`). -/
theorem le_thirteen_of_prime_primRootPeriod_eq_three {p' : ℕ} (hp' : p'.Prime)
    (hT : primRootPeriod p' = 3) : p' ≤ 13 :=
  le_limit_of_totient_cert (T := 3) (limit := 13) (treeDepth := 4) (primeDepth := 12)
    (fuel := 5) (cands := [2, 3, 5]) (by omega) (by norm_num) (by norm_num)
    rfl rfl rfl rfl hp' hT

/-- Exact density evaluation for `p = 13`: `primRootDensity 13 = 4 / 13`. -/
theorem primRootDensity_thirteen : primRootDensity 13 = 4 / 13 := by
  simpa using
    primRootDensity_eq_of_cert (p := 13) (tot := 4) [(2, 2), (3, 1)]
      rfl rfl rfl rfl

/-- Three-decimal enclosure `0.307 < primRootDensity 13 < 0.308`. -/
theorem primRootDensity_thirteen_bounds :
    (0.307 : ℝ) < primRootDensity 13 ∧ primRootDensity 13 < 0.308 := by
  rw [primRootDensity_thirteen]
  constructor <;> norm_num

/-- Complete Section 4 Table 1 Row 1 verification (`(T, p) = (3, 13)`). -/
theorem table1_row1 :
    Nat.Prime 3 ∧ Nat.Prime 13 ∧ primRootPeriod 13 = 3 ∧ (2 ^ 3 - 1).Prime ∧
      orderOf (2 : ZMod 3) = 2 ∧
      (∀ p' : ℕ, p'.Prime → primRootPeriod p' = 3 → p' ≤ 13) ∧
      primRootDensity 13 = 4 / 13 ∧
      ((0.307 : ℝ) < primRootDensity 13 ∧ primRootDensity 13 < 0.308) ∧
      (∃ m n, primRootDiffSeq 13 m ≠ primRootDiffSeq 13 n) ∧
      Coding.linearComplexity (primRootDiffSeq 13) = 3 ∧
      Coding.twoAdicComplexity (primRootDiffSeq 13) = 2 := by
  have hT3 : Nat.Prime 3 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hp13 : Nat.Prime 13 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hper : primRootPeriod 13 = 3 :=
    primRootPeriod_eq_of_cert (p := 13) (T := 3) [(2, 2), (3, 1)] rfl rfl rfl rfl
  have hM3 : (2 ^ 3 - 1).Prime := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hord : orderOf (2 : ZMod 3) = 2 :=
    orderOf_two_eq_of_cert (T := 3) (ord := 2) [(2, 1)] (by norm_num) rfl rfl
      (by norm_num) rfl rfl
  exact ⟨hT3, hp13, hper, hM3, hord, fun _ ↦ le_thirteen_of_prime_primRootPeriod_eq_three,
    primRootDensity_thirteen, primRootDensity_thirteen_bounds,
    exists_primRootDiffSeq_ne_thirteen, complexities_primRootDiffSeq_thirteen⟩

/-! ### Row 2: `(T, p) = (5, 19)` (counterexample row) -/

/-- Three-decimal enclosure `0.315 < primRootDensity 19 < 0.316`. -/
theorem primRootDensity_nineteen_bounds :
    (0.315 : ℝ) < primRootDensity 19 ∧ primRootDensity 19 < 0.316 := by
  rw [primRootDensity_nineteen]
  constructor <;> norm_num

/-- Complete Section 4 Table 1 Row 2 verification and counterexample (`(T, p) = (5, 19)`). -/
theorem table1_row2 :
    Nat.Prime 5 ∧ Nat.Prime 19 ∧ primRootPeriod 19 = 5 ∧ (2 ^ 5 - 1).Prime ∧
      orderOf (2 : ZMod 5) = 4 ∧
      (∀ p' : ℕ, p'.Prime → primRootPeriod p' = 5 → p' ≤ 19) ∧
      primRootDensity 19 = 6 / 19 ∧
      ((0.315 : ℝ) < primRootDensity 19 ∧ primRootDensity 19 < 0.316) ∧
      Coding.linearComplexity (primRootDiffSeq 19) < orderOf (2 : ZMod 5) ∧
      Coding.twoAdicComplexity (primRootDiffSeq 19) < Nat.log 2 (2 ^ 5 - 1) :=
  ⟨by norm_num, by norm_num, primRootPeriod_nineteen, mersennePrime_five,
    orderOf_two_zmod_five, le_nineteen_of_prime_primRootPeriod_eq_five,
    primRootDensity_nineteen, primRootDensity_nineteen_bounds,
    counterexample_table1_row2_linearComplexity, counterexample_table1_row2_twoAdicComplexity⟩

/-! ### Row 3: `(T, p) = (7, 31)` -/

/-- Largest-prime maximality for Table 1 Row 3 (`T = 7, p = 31`). -/
theorem le_thirtyOne_of_prime_primRootPeriod_eq_seven {p' : ℕ} (hp' : p'.Prime)
    (hT : primRootPeriod p' = 7) : p' ≤ 31 :=
  le_limit_of_totient_cert (T := 7) (limit := 31) (treeDepth := 4) (primeDepth := 12)
    (fuel := 5) (cands := [2, 3, 5]) (by omega) (by norm_num) (by norm_num)
    rfl rfl rfl rfl hp' hT

/-- Exact density evaluation for `p = 31`: `primRootDensity 31 = 8 / 31`. -/
theorem primRootDensity_thirtyOne : primRootDensity 31 = 8 / 31 := by
  simpa using
    primRootDensity_eq_of_cert (p := 31) (tot := 8) [(2, 1), (3, 1), (5, 1)]
      rfl rfl rfl rfl

/-- Three-decimal enclosure `0.258 < primRootDensity 31 < 0.259`. -/
theorem primRootDensity_thirtyOne_bounds :
    (0.258 : ℝ) < primRootDensity 31 ∧ primRootDensity 31 < 0.259 := by
  rw [primRootDensity_thirtyOne]
  constructor <;> norm_num

/-- Complete Section 4 Table 1 Row 3 verification (`(T, p) = (7, 31)`). -/
theorem table1_row3 :
    Nat.Prime 7 ∧ Nat.Prime 31 ∧ primRootPeriod 31 = 7 ∧ (2 ^ 7 - 1).Prime ∧
      orderOf (2 : ZMod 7) = 3 ∧
      (∀ p' : ℕ, p'.Prime → primRootPeriod p' = 7 → p' ≤ 31) ∧
      primRootDensity 31 = 8 / 31 ∧
      ((0.258 : ℝ) < primRootDensity 31 ∧ primRootDensity 31 < 0.259) ∧
      (∃ m n, primRootDiffSeq 31 m ≠ primRootDiffSeq 31 n) ∧
      3 ≤ Coding.linearComplexity (primRootDiffSeq 31) ∧
      Coding.twoAdicComplexity (primRootDiffSeq 31) = 6 := by
  have hT7 : Nat.Prime 7 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hp31 : Nat.Prime 31 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hper : primRootPeriod 31 = 7 :=
    primRootPeriod_eq_of_cert (p := 31) (T := 7) [(2, 1), (3, 1), (5, 1)] rfl rfl rfl rfl
  have hM7 : (2 ^ 7 - 1).Prime := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hord : orderOf (2 : ZMod 7) = 3 :=
    orderOf_two_eq_of_cert (T := 7) (ord := 3) [(3, 1)] (by norm_num) rfl rfl
      (by norm_num) rfl rfl
  exact ⟨hT7, hp31, hper, hM7, hord, fun _ ↦ le_thirtyOne_of_prime_primRootPeriod_eq_seven,
    primRootDensity_thirtyOne, primRootDensity_thirtyOne_bounds,
    exists_primRootDiffSeq_ne_thirtyOne, complexities_primRootDiffSeq_thirtyOne⟩

/-! ### Row 4: `(T, p) = (19, 67)` -/

/-- Largest-prime maximality for Table 1 Row 4 (`T = 19, p = 67`). -/
theorem le_sixtySeven_of_prime_primRootPeriod_eq_nineteen {p' : ℕ} (hp' : p'.Prime)
    (hT : primRootPeriod p' = 19) : p' ≤ 67 :=
  le_limit_of_totient_cert (T := 19) (limit := 67) (treeDepth := 5) (primeDepth := 12)
    (fuel := 6) (cands := [2, 3, 5, 11]) (by omega) (by norm_num) (by norm_num)
    rfl rfl rfl rfl hp' hT

/-- Exact density evaluation for `p = 67`: `primRootDensity 67 = 20 / 67`. -/
theorem primRootDensity_sixtySeven : primRootDensity 67 = 20 / 67 := by
  simpa using
    primRootDensity_eq_of_cert (p := 67) (tot := 20) [(2, 1), (3, 1), (11, 1)]
      rfl rfl rfl rfl

/-- Three-decimal enclosure `0.298 < primRootDensity 67 < 0.299`. -/
theorem primRootDensity_sixtySeven_bounds :
    (0.298 : ℝ) < primRootDensity 67 ∧ primRootDensity 67 < 0.299 := by
  rw [primRootDensity_sixtySeven]
  constructor <;> norm_num

/-- Complete Section 4 Table 1 Row 4 verification (`(T, p) = (19, 67)`). -/
theorem table1_row4 :
    Nat.Prime 19 ∧ Nat.Prime 67 ∧ primRootPeriod 67 = 19 ∧ (2 ^ 19 - 1).Prime ∧
      orderOf (2 : ZMod 19) = 18 ∧
      (∀ p' : ℕ, p'.Prime → primRootPeriod p' = 19 → p' ≤ 67) ∧
      primRootDensity 67 = 20 / 67 ∧
      ((0.298 : ℝ) < primRootDensity 67 ∧ primRootDensity 67 < 0.299) ∧
      (∃ m n, primRootDiffSeq 67 m ≠ primRootDiffSeq 67 n) ∧
      18 ≤ Coding.linearComplexity (primRootDiffSeq 67) ∧
      Coding.twoAdicComplexity (primRootDiffSeq 67) = 18 := by
  have hT19 : Nat.Prime 19 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hp67 : Nat.Prime 67 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hper : primRootPeriod 67 = 19 :=
    primRootPeriod_eq_of_cert (p := 67) (T := 19) [(2, 1), (3, 1), (11, 1)] rfl rfl rfl rfl
  have hM19 : (2 ^ 19 - 1).Prime := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hord : orderOf (2 : ZMod 19) = 18 :=
    orderOf_two_eq_of_cert (T := 19) (ord := 18) [(2, 1), (3, 2)] (by norm_num) rfl rfl
      (by norm_num) rfl rfl
  exact ⟨hT19, hp67, hper, hM19, hord, fun _ ↦ le_sixtySeven_of_prime_primRootPeriod_eq_nineteen,
    primRootDensity_sixtySeven, primRootDensity_sixtySeven_bounds,
    exists_primRootDiffSeq_ne_sixtySeven, complexities_primRootDiffSeq_sixtySeven⟩

/-! ### Row 5: `(T, p) = (31, 103)` -/

/-- Largest-prime maximality for Table 1 Row 5 (`T = 31, p = 103`). -/
theorem le_oneHundredThree_of_prime_primRootPeriod_eq_thirtyOne {p' : ℕ} (hp' : p'.Prime)
    (hT : primRootPeriod p' = 31) : p' ≤ 103 :=
  le_limit_of_totient_cert (T := 31) (limit := 103) (treeDepth := 6) (primeDepth := 12)
    (fuel := 6) (cands := [2, 3, 5, 17]) (by omega) (by norm_num) (by norm_num)
    rfl rfl rfl rfl hp' hT

/-- Exact density evaluation for `p = 103`: `primRootDensity 103 = 32 / 103`. -/
theorem primRootDensity_oneHundredThree : primRootDensity 103 = 32 / 103 := by
  simpa using
    primRootDensity_eq_of_cert (p := 103) (tot := 32) [(2, 1), (3, 1), (17, 1)]
      rfl rfl rfl rfl

/-- Three-decimal enclosure `0.310 < primRootDensity 103 < 0.311`. -/
theorem primRootDensity_oneHundredThree_bounds :
    (0.310 : ℝ) < primRootDensity 103 ∧ primRootDensity 103 < 0.311 := by
  rw [primRootDensity_oneHundredThree]
  constructor <;> norm_num

/-- Complete Section 4 Table 1 Row 5 verification (`(T, p) = (31, 103)`, bold `ord_31(2) = 5`).
-/
theorem table1_row5 :
    Nat.Prime 31 ∧ Nat.Prime 103 ∧ primRootPeriod 103 = 31 ∧ (2 ^ 31 - 1).Prime ∧
      orderOf (2 : ZMod 31) = 5 ∧ (5 : ℝ) < 31 / 4 ∧
      (∀ p' : ℕ, p'.Prime → primRootPeriod p' = 31 → p' ≤ 103) ∧
      primRootDensity 103 = 32 / 103 ∧
      ((0.310 : ℝ) < primRootDensity 103 ∧ primRootDensity 103 < 0.311) ∧
      (∃ m n, primRootDiffSeq 103 m ≠ primRootDiffSeq 103 n) ∧
      5 ≤ Coding.linearComplexity (primRootDiffSeq 103) ∧
      Coding.twoAdicComplexity (primRootDiffSeq 103) = 30 := by
  have hT31 : Nat.Prime 31 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hp103 : Nat.Prime 103 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hper : primRootPeriod 103 = 31 :=
    primRootPeriod_eq_of_cert (p := 103) (T := 31) [(2, 1), (3, 1), (17, 1)] rfl rfl rfl rfl
  have hM31 : (2 ^ 31 - 1).Prime := lucas_lehmer_sufficiency _ (by simp) (by norm_num)
  have hord : orderOf (2 : ZMod 31) = 5 :=
    orderOf_two_eq_of_cert (T := 31) (ord := 5) [(5, 1)] (by norm_num) rfl rfl
      (by norm_num) rfl rfl
  exact ⟨hT31, hp103, hper, hM31, hord, by norm_num,
    fun _ ↦ le_oneHundredThree_of_prime_primRootPeriod_eq_thirtyOne,
    primRootDensity_oneHundredThree, primRootDensity_oneHundredThree_bounds,
    exists_primRootDiffSeq_ne_oneHundredThree, complexities_primRootDiffSeq_oneHundredThree⟩

/-! ### Row 6: `(T, p) = (107, 379)` -/

/-- Largest-prime maximality for Table 1 Row 6 (`T = 107, p = 379`). -/
theorem le_379_of_prime_primRootPeriod_eq_107 {p' : ℕ} (hp' : p'.Prime)
    (hT : primRootPeriod p' = 107) : p' ≤ 379 :=
  le_limit_of_totient_cert (T := 107) (limit := 379) (treeDepth := 7) (primeDepth := 12)
    (fuel := 8) (cands := [2, 3, 5, 7, 13, 19, 37, 109]) (by omega) (by norm_num) (by norm_num)
    rfl rfl rfl rfl hp' hT

/-- Exact density evaluation for `p = 379`: `primRootDensity 379 = 108 / 379`. -/
theorem primRootDensity_379 : primRootDensity 379 = 108 / 379 := by
  simpa using
    primRootDensity_eq_of_cert (p := 379) (tot := 108) [(2, 1), (3, 3), (7, 1)]
      rfl rfl rfl rfl

/-- Three-decimal enclosure `0.284 < primRootDensity 379 < 0.285`. -/
theorem primRootDensity_379_bounds :
    (0.284 : ℝ) < primRootDensity 379 ∧ primRootDensity 379 < 0.285 := by
  rw [primRootDensity_379]
  constructor <;> norm_num

/-- Complete Section 4 Table 1 Row 6 verification (`(T, p) = (107, 379)`). -/
theorem table1_row6 :
    Nat.Prime 107 ∧ Nat.Prime 379 ∧ primRootPeriod 379 = 107 ∧ (2 ^ 107 - 1).Prime ∧
      orderOf (2 : ZMod 107) = 106 ∧
      (∀ p' : ℕ, p'.Prime → primRootPeriod p' = 107 → p' ≤ 379) ∧
      primRootDensity 379 = 108 / 379 ∧
      ((0.284 : ℝ) < primRootDensity 379 ∧ primRootDensity 379 < 0.285) ∧
      (∃ m n, primRootDiffSeq 379 m ≠ primRootDiffSeq 379 n) ∧
      106 ≤ Coding.linearComplexity (primRootDiffSeq 379) ∧
      Coding.twoAdicComplexity (primRootDiffSeq 379) = 106 := by
  have hT : Nat.Prime 107 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hp : Nat.Prime 379 := Fact.out
  have hper : primRootPeriod 379 = 107 :=
    primRootPeriod_eq_of_cert (p := 379) (T := 107) [(2, 1), (3, 3), (7, 1)] rfl rfl rfl rfl
  have hM : (mersenne 107).Prime := lucas_lehmer_sufficiency _ (by simp) (by norm_num)
  have hord : orderOf (2 : ZMod 107) = 106 :=
    orderOf_two_eq_of_cert (T := 107) (ord := 106) [(2, 1), (53, 1)] (by norm_num) rfl rfl
      (by norm_num) rfl rfl
  have hnc : ∃ m n, primRootDiffSeq 379 m ≠ primRootDiffSeq 379 n :=
    exists_primRootDiffSeq_ne_of_cert [(2, 1), (3, 3), (7, 1)] (a₁ := 10) (b₁ := 12)
      (a₂ := 2) (b₂ := 3) rfl rfl rfl (by norm_num) (by omega) (by omega)
      rfl rfl rfl rfl rfl rfl (by decide)
  obtain ⟨hL, hC⟩ := mersenne_period_bounds_of_nonconstant (p := 379) (by norm_num)
    (hper.symm ▸ hT) (hper.symm ▸ hM) hnc
  rw [hper, hord] at hL
  rw [hper, natLog_two_pow_sub_one (by omega)] at hC
  exact ⟨hT, hp, hper, hM, hord, fun _ ↦ le_379_of_prime_primRootPeriod_eq_107,
    primRootDensity_379, primRootDensity_379_bounds, hnc, by omega, hC⟩

/-! ### Row 7: `(T, p) = (127, 409)` -/

/-- Largest-prime maximality for Table 1 Row 7 (`T = 127, p = 409`). -/
theorem le_409_of_prime_primRootPeriod_eq_127 {p' : ℕ} (hp' : p'.Prime)
    (hT : primRootPeriod p' = 127) : p' ≤ 409 :=
  le_limit_of_totient_cert (T := 127) (limit := 409) (treeDepth := 8) (primeDepth := 12)
    (fuel := 8) (cands := [2, 3, 5, 17]) (by omega) (by norm_num) (by norm_num)
    rfl rfl rfl rfl hp' hT

/-- Exact density evaluation for `p = 409`: `primRootDensity 409 = 128 / 409`. -/
theorem primRootDensity_409 : primRootDensity 409 = 128 / 409 := by
  simpa using
    primRootDensity_eq_of_cert (p := 409) (tot := 128) [(2, 3), (3, 1), (17, 1)]
      rfl rfl rfl rfl

/-- Three-decimal enclosure `0.312 < primRootDensity 409 < 0.313`. -/
theorem primRootDensity_409_bounds :
    (0.312 : ℝ) < primRootDensity 409 ∧ primRootDensity 409 < 0.313 := by
  rw [primRootDensity_409]
  constructor <;> norm_num

/-- Complete Section 4 Table 1 Row 7 verification (`(T, p) = (127, 409)`, bold `ord_127(2) = 7`).
-/
theorem table1_row7 :
    Nat.Prime 127 ∧ Nat.Prime 409 ∧ primRootPeriod 409 = 127 ∧ (2 ^ 127 - 1).Prime ∧
      orderOf (2 : ZMod 127) = 7 ∧ (7 : ℝ) < 127 / 4 ∧
      (∀ p' : ℕ, p'.Prime → primRootPeriod p' = 127 → p' ≤ 409) ∧
      primRootDensity 409 = 128 / 409 ∧
      ((0.312 : ℝ) < primRootDensity 409 ∧ primRootDensity 409 < 0.313) ∧
      (∃ m n, primRootDiffSeq 409 m ≠ primRootDiffSeq 409 n) ∧
      8 ≤ Coding.linearComplexity (primRootDiffSeq 409) ∧
      Coding.twoAdicComplexity (primRootDiffSeq 409) = 126 := by
  have hT : Nat.Prime 127 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hp : Nat.Prime 409 := Fact.out
  have hper : primRootPeriod 409 = 127 :=
    primRootPeriod_eq_of_cert (p := 409) (T := 127) [(2, 3), (3, 1), (17, 1)] rfl rfl rfl rfl
  have hM : (mersenne 127).Prime := lucas_lehmer_sufficiency _ (by simp) (by norm_num)
  have hord : orderOf (2 : ZMod 127) = 7 :=
    orderOf_two_eq_of_cert (T := 127) (ord := 7) [(7, 1)] (by norm_num) rfl rfl
      (by norm_num) rfl rfl
  have hnc : ∃ m n, primRootDiffSeq 409 m ≠ primRootDiffSeq 409 n :=
    exists_primRootDiffSeq_ne_of_cert [(2, 3), (3, 1), (17, 1)] (a₁ := 26) (b₁ := 28)
      (a₂ := 21) (b₂ := 22) rfl rfl rfl (by norm_num) (by omega) (by omega)
      rfl rfl rfl rfl rfl rfl (by decide)
  obtain ⟨hL, hC⟩ := mersenne_period_eps_bounds_of_nonconstant (p := 409) (by norm_num)
    (hper.symm ▸ hT) (hper.symm ▸ hM) hnc
  rw [hper, hord] at hL
  norm_num at hL
  rw [hper, natLog_two_pow_sub_one (by omega)] at hC
  exact ⟨hT, hp, hper, hM, hord, by norm_num, fun _ ↦ le_409_of_prime_primRootPeriod_eq_127,
    primRootDensity_409, primRootDensity_409_bounds, hnc, hL, hC⟩

/-! ### Row 8: `(T, p) = (1279, 5281)` -/

/-- Largest-prime maximality for Table 1 Row 8 (`T = 1279, p = 5281`). -/
theorem le_5281_of_prime_primRootPeriod_eq_1279 {p' : ℕ} (hp' : p'.Prime)
    (hT : primRootPeriod p' = 1279) : p' ≤ 5281 :=
  le_limit_of_totient_cert (T := 1279) (limit := 5281) (treeDepth := 11) (primeDepth := 12)
    (fuel := 12) (cands := [2, 3, 5, 11, 17, 41, 257, 641])
    (by omega) (by norm_num) (by norm_num) rfl rfl rfl rfl hp' hT

/-- Exact density evaluation for `p = 5281`: `primRootDensity 5281 = 1280 / 5281`. -/
theorem primRootDensity_5281 : primRootDensity 5281 = 1280 / 5281 := by
  simpa using
    primRootDensity_eq_of_cert (p := 5281) (tot := 1280) [(2, 5), (3, 1), (5, 1), (11, 1)]
      rfl rfl rfl rfl

/-- Three-decimal enclosure `0.242 < primRootDensity 5281 < 0.243`. -/
theorem primRootDensity_5281_bounds :
    (0.242 : ℝ) < primRootDensity 5281 ∧ primRootDensity 5281 < 0.243 := by
  rw [primRootDensity_5281]
  constructor <;> norm_num

/-- Complete Section 4 Table 1 Row 8 verification (`(T, p) = (1279, 5281)`). -/
theorem table1_row8 :
    Nat.Prime 1279 ∧ Nat.Prime 5281 ∧ primRootPeriod 5281 = 1279 ∧ (2 ^ 1279 - 1).Prime ∧
      orderOf (2 : ZMod 1279) = 639 ∧
      (∀ p' : ℕ, p'.Prime → primRootPeriod p' = 1279 → p' ≤ 5281) ∧
      primRootDensity 5281 = 1280 / 5281 ∧
      ((0.242 : ℝ) < primRootDensity 5281 ∧ primRootDensity 5281 < 0.243) ∧
      (∃ m n, primRootDiffSeq 5281 m ≠ primRootDiffSeq 5281 n) ∧
      640 ≤ Coding.linearComplexity (primRootDiffSeq 5281) ∧
      Coding.twoAdicComplexity (primRootDiffSeq 5281) = 1278 := by
  have hT : Nat.Prime 1279 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hp : Nat.Prime 5281 := Fact.out
  have hper : primRootPeriod 5281 = 1279 :=
    primRootPeriod_eq_of_cert (p := 5281) (T := 1279)
      [(2, 5), (3, 1), (5, 1), (11, 1)] rfl rfl rfl rfl
  have hM : (mersenne 1279).Prime := lucas_lehmer_sufficiency _ (by simp) (by norm_num)
  have hord : orderOf (2 : ZMod 1279) = 639 :=
    orderOf_two_eq_of_cert (T := 1279) (ord := 639) [(3, 2), (71, 1)] (by norm_num) rfl rfl
      (by norm_num) rfl rfl
  have hnc : ∃ m n, primRootDiffSeq 5281 m ≠ primRootDiffSeq 5281 n :=
    exists_primRootDiffSeq_ne_of_cert [(2, 5), (3, 1), (5, 1), (11, 1)] (a₁ := 17) (b₁ := 19)
      (a₂ := 28) (b₂ := 29) rfl rfl rfl (by norm_num) (by omega) (by omega)
      rfl rfl rfl rfl rfl rfl (by decide)
  obtain ⟨hL, hC⟩ := mersenne_period_eps_bounds_of_nonconstant (p := 5281) (by norm_num)
    (hper.symm ▸ hT) (hper.symm ▸ hM) hnc
  rw [hper, hord] at hL
  norm_num at hL
  rw [hper, natLog_two_pow_sub_one (by omega)] at hC
  exact ⟨hT, hp, hper, hM, hord, fun _ ↦ le_5281_of_prime_primRootPeriod_eq_1279,
    primRootDensity_5281, primRootDensity_5281_bounds, hnc, hL, hC⟩

/-! ### Row 9: `(T, p) = (2203, 6619)` -/

/-- Largest-prime maximality for Table 1 Row 9 (`T = 2203, p = 6619`). -/
theorem le_6619_of_prime_primRootPeriod_eq_2203 {p' : ℕ} (hp' : p'.Prime)
    (hT : primRootPeriod p' = 2203) : p' ≤ 6619 :=
  le_limit_of_totient_cert (T := 2203) (limit := 6619) (treeDepth := 12) (primeDepth := 12)
    (fuel := 12) (cands := [2, 3, 5, 59, 1103])
    (by omega) (by norm_num) (by norm_num) rfl rfl rfl rfl hp' hT

/-- Complete Section 4 Table 1 Row 9 verification (`(T, p) = (2203, 6619)`), including the exact
enclosure `(0.332, 0.334)` correcting `0.331...` and non-boldface checks. -/
theorem table1_row9 :
    Nat.Prime 2203 ∧ Nat.Prime 6619 ∧ primRootPeriod 6619 = 2203 ∧ (2 ^ 2203 - 1).Prime ∧
      orderOf (2 : ZMod 2203) = 734 ∧ ¬ ((734 : ℝ) < 2203 / 4) ∧
      (∀ p' : ℕ, p'.Prime → primRootPeriod p' = 2203 → p' ≤ 6619) ∧
      primRootDensity 6619 = 2204 / 6619 ∧
      ((0.332 : ℝ) < primRootDensity 6619 ∧ primRootDensity 6619 < 0.334) ∧
      primRootDensity 6619 < 1 / 3 ∧
      (∃ m n, primRootDiffSeq 6619 m ≠ primRootDiffSeq 6619 n) ∧
      734 ≤ Coding.linearComplexity (primRootDiffSeq 6619) ∧
      Coding.twoAdicComplexity (primRootDiffSeq 6619) = 2202 := by
  have hT : Nat.Prime 2203 := prime_of_isPrimeCert (depth := 12) rfl (by norm_num)
  have hp : Nat.Prime 6619 := Fact.out
  have hper : primRootPeriod 6619 = 2203 :=
    primRootPeriod_eq_of_cert (p := 6619) (T := 2203) [(2, 1), (3, 1), (1103, 1)] rfl rfl rfl rfl
  have hM : (mersenne 2203).Prime := lucas_lehmer_sufficiency _ (by simp) (by norm_num)
  have hord : orderOf (2 : ZMod 2203) = 734 :=
    orderOf_two_eq_of_cert (T := 2203) (ord := 734) [(2, 1), (367, 1)] (by norm_num) rfl rfl
      (by norm_num) rfl rfl
  have hnc : ∃ m n, primRootDiffSeq 6619 m ≠ primRootDiffSeq 6619 n :=
    exists_primRootDiffSeq_ne_of_cert [(2, 1), (3, 1), (1103, 1)] (a₁ := 13) (b₁ := 15)
      (a₂ := 2) (b₂ := 3) rfl rfl rfl (by norm_num) (by omega) (by omega)
      rfl rfl rfl rfl rfl rfl (by decide)
  obtain ⟨hL, hC⟩ := mersenne_period_bounds_of_nonconstant (p := 6619) (by norm_num)
    (hper.symm ▸ hT) (hper.symm ▸ hM) hnc
  rw [hper, hord] at hL
  rw [hper, natLog_two_pow_sub_one (by omega)] at hC
  have hlt_third : primRootDensity 6619 < 1 / 3 := by
    rw [primRootDensity_6619]
    norm_num
  exact ⟨hT, hp, hper, hM, hord, by norm_num, fun _ ↦ le_6619_of_prime_primRootPeriod_eq_2203,
    primRootDensity_6619, primRootDensity_6619_bounds, hlt_third, hnc, by omega, hC⟩

end Papers.arxiv_2105_08003
