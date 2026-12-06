module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2103_13619.BalancedCount
public import Papers.arxiv_2103_13619.ZetaTotientRH

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2103_13619.NiederreiterFarey

/-!
# Main Box Asymptotics, Riemann Hypothesis Equivalence, and Second Main Term

This module completes Theorem 2 (`BalancedWords4.tex:106-121`, Eq. (2) at
`BalancedWords4.tex:116-119`), Corollary 4 (`BalancedWords4.tex:179-187`, Eq. (3) at
`BalancedWords4.tex:182-185`), and the conditional Section 3 second-main-term discussion for the
balanced-word counting function `Papers.arxiv_2103_13619.balancedBoxCount`:

1. **Theorem 2, part 2 (`BalancedWords4.tex:111-114`, Eq. (7) at `BalancedWords4.tex:376-379`)**:
   `Papers.arxiv_2103_13619.exists_balancedBoxCount_one_one_sub_isBigO` and
   `Papers.arxiv_2103_13619.exists_card_balancedWords_sub_isBigO` establish
   `B(n, 1, 1) = #(balancedWords n) = (n^3 + 3 n^2) / π^2 + O(n^2 exp(-c (log n)^{3/5}`
   `(log log n)^{-1/5}))`.
2. **Theorem 2, part 3 (Eq. (2) at `BalancedWords4.tex:116-119`, Eq. (13) at
   `BalancedWords4.tex:503-506`)**:
   `Papers.arxiv_2103_13619.exists_abs_balancedBoxCount_one_sub_le` and
   `Papers.arxiv_2103_13619.balancedBoxCount_one_sub_isBigO` prove
   `B(n, t, 1) = t n^3 / π^2 + O(n^2)` uniformly in `t ∈ [0, 1]`.
3. **Corollary 4 (`BalancedWords4.tex:179-187`, Eq. (3) at `BalancedWords4.tex:182-185`)**:
   `Papers.arxiv_2103_13619.balancedBoxCount_one_one_error_iff_riemannHypothesis` and
   `Papers.arxiv_2103_13619.card_balancedWords_error_iff_riemannHypothesis` directly link the
   balanced-word `O(n^{3/2 + ε})` remainder to `RiemannHypothesis`.
4. **Conditional second main term and Hecke's Dirichlet series $Z_t(s)$**:
   `Papers.arxiv_2103_13619.abs_balancedBoxCount_one_sub_secondMain_le`,
   `Papers.arxiv_2103_13619.balancedBoxCount_one_sub_isLittleO_of_moebiusFractCumul`,
   and `Papers.arxiv_2103_13619.heckeFractZeta` with convergence on `1 < s.re`.

## Main declarations

- `Papers.arxiv_2103_13619.balancedBoxCount_one_one_eq_totientTriangleSum`
- `Papers.arxiv_2103_13619.card_balancedWords_eq_totientTriangleSum`
- `Papers.arxiv_2103_13619.exists_balancedBoxCount_one_one_sub_isBigO`
- `Papers.arxiv_2103_13619.exists_card_balancedWords_sub_isBigO`
- `Papers.arxiv_2103_13619.exists_abs_balancedBoxCount_one_sub_le`
- `Papers.arxiv_2103_13619.balancedBoxCount_one_sub_isBigO`
- `Papers.arxiv_2103_13619.balancedBoxCount_one_one_error_iff_riemannHypothesis`
- `Papers.arxiv_2103_13619.card_balancedWords_error_iff_riemannHypothesis`
- `Papers.arxiv_2103_13619.abs_balancedBoxCount_one_sub_secondMain_le`
- `Papers.arxiv_2103_13619.balancedBoxCount_one_sub_isLittleO_of_moebiusFractCumul`
- `Papers.arxiv_2103_13619.heckeFractZeta`
- `Papers.arxiv_2103_13619.lSeriesSummable_heckeFractZeta`

## Source correspondence

- `BalancedWords4.tex`, Section 1 (Theorem 2, Eq. (2), `BalancedWords4.tex:111-121`;
  Corollary 4, Eq. (3), `BalancedWords4.tex:179-187`) and Section 3 (`BalancedWords4.tex:365-387`,
  Eq. (10)–(13) at `BalancedWords4.tex:458-506`, conditional second main term
  `BalancedWords4.tex:507-515`, and Hecke Dirichlet series $Z_t(s)$ at
  `BalancedWords4.tex:523-527`).

## Formalization Notes

None.
-/

public section

open Filter Asymptotics
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_2103_13619

section TotalCountAndRH

/-- Exact identification of `balancedBoxCount n 1 1` with `totientTriangleSum n`. -/
theorem balancedBoxCount_one_one_eq_totientTriangleSum (n : ℕ) :
    balancedBoxCount n 1 1 = totientTriangleSum n := by
  rw [balancedBoxCount_one_one, totientTriangleSum_def]

/-- Exact identification of `(balancedWords n).card` with `totientTriangleSum n`. -/
theorem card_balancedWords_eq_totientTriangleSum (n : ℕ) :
    (balancedWords n).card = totientTriangleSum n := by
  rw [card_balancedWords, totientTriangleSum_def]

/-- **Theorem 2, part 2 (`BalancedWords4.tex:111-114`)**: Korobov–Vinogradov contour-shift
asymptotic for the full-square box count: there exists `c > 0` such that
`B(n, 1, 1) - (n^3 + 3 n^2) / π^2 = O(n^2 exp(-c (log n)^(3/5) (log log n)^(-1/5)))`. -/
theorem exists_balancedBoxCount_one_one_sub_isBigO :
    ∃ c > (0 : ℝ),
      (fun n : ℕ ↦ (balancedBoxCount n 1 1 : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2)
        =O[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ 2 *
            Real.exp (-c * (Real.log n) ^ (3 / 5 : ℝ) *
              (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ)))) := by
  simpa only [balancedBoxCount_one_one_eq_totientTriangleSum] using
    exists_totientTriangleSum_sub_isBigO

/-- **Theorem 2, part 2 (`BalancedWords4.tex:111-114`)**: Korobov–Vinogradov contour-shift
asymptotic for the total count of balanced binary words of length `n`: there exists `c > 0` such
that `#(balancedWords n) - (n^3 + 3 n^2) / π^2 =`
`O(n^2 exp(-c (log n)^(3/5) (log log n)^(-1/5)))`. -/
theorem exists_card_balancedWords_sub_isBigO :
    ∃ c > (0 : ℝ),
      (fun n : ℕ ↦
          ((balancedWords n).card : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2)
        =O[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ 2 *
            Real.exp (-c * (Real.log n) ^ (3 / 5 : ℝ) *
              (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ)))) := by
  simpa only [card_balancedWords_eq_totientTriangleSum] using
    exists_totientTriangleSum_sub_isBigO

/-- **Corollary 4 (`BalancedWords4.tex:179-187`, Eq. (3) at `BalancedWords4.tex:182-185`)**:
equivalence between `RiemannHypothesis` and the `O(n^(3/2 + ε))` remainder bound for
`balancedBoxCount n 1 1`:
`(∀ ε > 0, B(n, 1, 1) - (n^3 + 3 n^2) / π^2 = O(n^(3/2 + ε))) ↔ RiemannHypothesis`. -/
theorem balancedBoxCount_one_one_error_iff_riemannHypothesis :
    (∀ ε > (0 : ℝ),
      (fun n : ℕ ↦ (balancedBoxCount n 1 1 : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2)
        =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((3 / 2 : ℝ) + ε))) ↔ RiemannHypothesis := by
  simpa only [balancedBoxCount_one_one_eq_totientTriangleSum] using
    totientTriangleSum_error_iff_riemannHypothesis

/-- **Corollary 4 (`BalancedWords4.tex:179-187`, Eq. (3) at `BalancedWords4.tex:182-185`)**:
equivalence between `RiemannHypothesis` and the `O(n^(3/2 + ε))` remainder bound for
`(balancedWords n).card`:
`(∀ ε > 0, #(balancedWords n) - (n^3 + 3 n^2) / π^2 = O(n^(3/2 + ε))) ↔ RiemannHypothesis`. -/
theorem card_balancedWords_error_iff_riemannHypothesis :
    (∀ ε > (0 : ℝ),
      (fun n : ℕ ↦
          ((balancedWords n).card : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2)
        =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((3 / 2 : ℝ) + ε))) ↔ RiemannHypothesis := by
  simpa only [card_balancedWords_eq_totientTriangleSum] using
    totientTriangleSum_error_iff_riemannHypothesis

end TotalCountAndRH

section UniformSlopeOneIntercept

private lemma one_add_sum_totientSummatory_cast_eq (n : ℕ) :
    1 + ∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ) = (totientTriangleSum n : ℝ) := by
  have h : 1 + ∑ m ∈ Finset.Icc 1 n, totientSummatory m = totientTriangleSum n := by
    rw [one_add_sum_totientSummatory, totientTriangleSum_def]
  exact_mod_cast h

private lemma exists_abs_totientTriangleSum_sub_secondMain_le :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      |(totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2| ≤
        C * (n : ℝ) ^ 2 := by
  obtain ⟨c, hc, hO⟩ := exists_totientTriangleSum_sub_isBigO
  obtain ⟨C₀, hC₀_pos, hbd⟩ := hO.exists_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbd.bound
  let M : ℕ := max N₀ 3
  let C_fin : ℝ :=
    (Finset.Icc 1 M).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun k ↦
      |(totientTriangleSum k : ℝ) - ((k : ℝ) ^ 3 + 3 * (k : ℝ) ^ 2) / Real.pi ^ 2|
  refine ⟨max C₀ C_fin + 1, by positivity, fun n hn ↦ ?_⟩
  rcases le_or_gt M n with hMn | hnM
  · have hN₀n : N₀ ≤ n := (le_max_left _ _).trans hMn
    have hn3 : 3 ≤ n := (le_max_right _ _).trans hMn
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlog3 : 1 ≤ Real.log (n : ℝ) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
        (by have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
            have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
            linarith))
    have hlln : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog3
    have hexp_le :
        Real.exp (-c * (Real.log n) ^ (3 / 5 : ℝ) * (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ))) ≤
          1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hprod : 0 ≤ c * (Real.log n) ^ (3 / 5 : ℝ) *
          (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ)) := by positivity
      linarith
    have hbound := hN₀ n hN₀n
    have hrhs_nn : 0 ≤ (n : ℝ) ^ 2 * Real.exp (-c * (Real.log n) ^ (3 / 5 : ℝ) *
        (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ))) := by positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn] at hbound
    calc |(totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2|
        ≤ C₀ * ((n : ℝ) ^ 2 * Real.exp (-c * (Real.log n) ^ (3 / 5 : ℝ) *
            (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ)))) := hbound
      _ ≤ C₀ * ((n : ℝ) ^ 2 * 1) := by gcongr
      _ = C₀ * (n : ℝ) ^ 2 := by ring
      _ ≤ (max C₀ C_fin + 1) * (n : ℝ) ^ 2 := by
          gcongr; exact (le_max_left C₀ C_fin).trans (le_add_of_nonneg_right zero_le_one)
  · have hmem : n ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hn, hnM.le⟩
    have hsup := Finset.le_sup' (fun k ↦
      |(totientTriangleSum k : ℝ) - ((k : ℝ) ^ 3 + 3 * (k : ℝ) ^ 2) / Real.pi ^ 2|) hmem
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1_le_sq : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hCfin_nn : 0 ≤ C_fin := (abs_nonneg _).trans hsup
    calc |(totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2|
        ≤ C_fin := hsup
      _ ≤ C_fin * (n : ℝ) ^ 2 := le_mul_of_one_le_right hCfin_nn h1_le_sq
      _ ≤ (max C₀ C_fin + 1) * (n : ℝ) ^ 2 := by
          gcongr; exact (le_max_right C₀ C_fin).trans (le_add_of_nonneg_right zero_le_one)

/-- Quantitative second-main-term decomposition for `u = 1` (`n ≥ 1`, `t ∈ [0, 1]`):
controls `|B(n, t, 1) - t (n^3 + 3 n^2) / π^2|` directly in terms of `moebiusFractCumul n t`,
linear boundary error `2 n + 1`, and the `totientTriangleSum n` remainder. -/
theorem abs_balancedBoxCount_one_sub_secondMain_le {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |(balancedBoxCount n t 1 : ℝ) - t * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2| ≤
      |moebiusFractCumul n t| + (2 * (n : ℝ) + 1) +
        |(totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2| := by
  have hu1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have htri_bd :
      |(totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2| ≥ 0 :=
    abs_nonneg _
  rcases eq_or_lt_of_le ht.2 with rfl | htlt
  · rw [balancedBoxCount_one_one_eq_totientTriangleSum, one_mul, moebiusFractCumul_one_right,
      abs_zero, zero_add]
    have hnn : 0 ≤ 2 * (n : ℝ) + 1 := by positivity
    linarith
  · have hbox := abs_balancedBoxCount_sub_one_add_sum_le n ht hu1
    have hsum := one_add_sum_coprimeFracSum_one_eq_of_lt_one n ht.1 htlt
    rw [one_add_sum_totientSummatory_cast_eq] at hsum
    have hsum_cast : (1 + ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t 1 : ℝ)) =
        (1 - t + (n : ℝ) - moebiusFractCumul n t) + t * (totientTriangleSum n : ℝ) := by
      linarith [hsum]
    have hsplit :
        (balancedBoxCount n t 1 : ℝ) - t * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2 =
          ((balancedBoxCount n t 1 : ℝ) -
            (1 + ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t 1 : ℝ))) +
          ((1 - t + (n : ℝ)) - moebiusFractCumul n t) +
          t * ((totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2) := by
      rw [hsum_cast]; ring
    have h1t : |1 - t| ≤ 1 := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
    have h1tn : |1 - t + (n : ℝ)| ≤ (n : ℝ) + 1 := by
      calc |1 - t + (n : ℝ)| ≤ |1 - t| + |(n : ℝ)| := abs_add_le _ _
        _ ≤ 1 + (n : ℝ) := add_le_add h1t (by rw [abs_of_nonneg (Nat.cast_nonneg n)])
        _ = (n : ℝ) + 1 := by ring
    have ht_term :
        |t * ((totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2)| ≤
          |(totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    have hmid :
        |(1 - t + (n : ℝ)) - moebiusFractCumul n t| ≤ (n : ℝ) + 1 + |moebiusFractCumul n t| :=
      (abs_sub _ _).trans (add_le_add h1tn le_rfl)
    calc |(balancedBoxCount n t 1 : ℝ) - t * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2|
        ≤ |(balancedBoxCount n t 1 : ℝ) -
              (1 + ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t 1 : ℝ))| +
            |(1 - t + (n : ℝ)) - moebiusFractCumul n t| +
            |t * ((totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2)| := by
          rw [hsplit]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (n : ℝ) + ((n : ℝ) + 1 + |moebiusFractCumul n t|) +
            |(totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2| :=
          add_le_add (add_le_add hbox hmid) ht_term
      _ = |moebiusFractCumul n t| + (2 * (n : ℝ) + 1) +
            |(totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2| := by
          ring

/-- **Theorem 2, part 3 (`BalancedWords4.tex:116-119`, Eq. (2), Eq. (13))**: uniform quadratic
remainder bound at `u = 1`: there exists `C > 0` such that for all `n ≥ 1` and all `t ∈ [0, 1]`,
`|B(n, t, 1) - t n^3 / π^2| ≤ C n^2`. -/
theorem exists_abs_balancedBoxCount_one_sub_le :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(balancedBoxCount n t 1 : ℝ) - t * (n : ℝ) ^ 3 / Real.pi ^ 2| ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁, htri⟩ := exists_abs_totientTriangleSum_sub_secondMain_le
  obtain ⟨C₂, hC₂, hmoeb⟩ := exists_abs_moebiusFractCumul_le
  refine ⟨C₁ + C₂ + 4, by positivity, fun n hn t ht ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1_le_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hsec := abs_balancedBoxCount_one_sub_secondMain_le hn ht
  have hrem3 : |t * (3 * (n : ℝ) ^ 2) / Real.pi ^ 2| ≤ (n : ℝ) ^ 2 := by
    have hpi2 : (3 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [abs_of_nonneg (by have := ht.1; positivity)]
    have hdiv : 3 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hpi2
    calc t * (3 * (n : ℝ) ^ 2) / Real.pi ^ 2
        = t * (3 / Real.pi ^ 2) * (n : ℝ) ^ 2 := by ring
      _ ≤ 1 * 1 * (n : ℝ) ^ 2 := by
          gcongr; exact ht.2
      _ = (n : ℝ) ^ 2 := by ring
  have hsplit :
      (balancedBoxCount n t 1 : ℝ) - t * (n : ℝ) ^ 3 / Real.pi ^ 2 =
        ((balancedBoxCount n t 1 : ℝ) - t * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2) +
          t * (3 * (n : ℝ) ^ 2) / Real.pi ^ 2 := by ring
  calc |(balancedBoxCount n t 1 : ℝ) - t * (n : ℝ) ^ 3 / Real.pi ^ 2|
      ≤ |(balancedBoxCount n t 1 : ℝ) - t * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2| +
          |t * (3 * (n : ℝ) ^ 2) / Real.pi ^ 2| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ (|moebiusFractCumul n t| + (2 * (n : ℝ) + 1) +
          |(totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2|) +
          (n : ℝ) ^ 2 := add_le_add hsec hrem3
    _ ≤ (C₂ * (n : ℝ) ^ 2 + (2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 2) + C₁ * (n : ℝ) ^ 2) +
          (n : ℝ) ^ 2 := by
        gcongr
        · exact hmoeb n t
        · exact htri n hn
    _ = (C₁ + C₂ + 4) * (n : ℝ) ^ 2 := by ring

/-- **Theorem 2, part 3 (`BalancedWords4.tex:116-119`, Eq. (2), Eq. (13))**: asymptotic formula
at `u = 1`: for every `t ∈ [0, 1]`, `B(n, t, 1) - t n^3 / π^2 = O(n^2)` as `n → ∞`. -/
theorem balancedBoxCount_one_sub_isBigO {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (fun n : ℕ ↦ (balancedBoxCount n t 1 : ℝ) - t * (n : ℝ) ^ 3 / Real.pi ^ 2)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_balancedBoxCount_one_sub_le
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
  exact hbd n hn t ht

end UniformSlopeOneIntercept

section ConditionalAndHecke

/-- Conditional second main term at `u = 1`: for any `t ∈ [0, 1]`, if
`moebiusFractCumul n t = o(n^2)` as `n → ∞`, then
`B(n, t, 1) - t (n^3 + 3 n^2) / π^2 = o(n^2)`. -/
theorem balancedBoxCount_one_sub_isLittleO_of_moebiusFractCumul {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hmoeb : (fun n : ℕ ↦ moebiusFractCumul n t) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)) :
    (fun n : ℕ ↦
        (balancedBoxCount n t 1 : ℝ) - t * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2)
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  have hu1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hbox_o :
      (fun n : ℕ ↦
          (balancedBoxCount n t 1 : ℝ) -
            (1 + ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t 1 : ℝ)))
        =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
    rw [isLittleO_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, htend.eventually (gt_mem_nhds hε)] with n hn hinv
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    have hmul : (n : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
      have h1 : 1 ≤ ε * (n : ℝ) := ((inv_lt_iff_one_lt_mul₀ hn_pos).mp hinv).le
      nlinarith
    exact (abs_balancedBoxCount_sub_one_add_sum_le n ht hu1).trans hmul
  have hcumul_o := isLittleO_cumul_coprimeFracSum_of_moebiusFractCumul ht.1 ht.2 hmoeb
  have htri_o :
      (fun n : ℕ ↦
          t * ((totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2))
        =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
    obtain ⟨c, hc, hO⟩ := exists_totientTriangleSum_sub_isBigO
    have hexp_o :
        (fun n : ℕ ↦
            (n : ℝ) ^ 2 *
              Real.exp (-c * (Real.log n) ^ (3 / 5 : ℝ) *
                (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ))))
          =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
      have harg_top : Tendsto
          (fun n : ℕ ↦ c * (Real.log n) ^ (3 / 5 : ℝ) *
            (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ)))
          atTop atTop := by
        have hsqrt_le : ∀ᶠ u : ℝ in atTop,
            u ^ (1 / 2 : ℝ) ≤ u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ)) := by
          have hrat : Tendsto (fun u : ℝ ↦ Real.log u / u ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
            (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
          filter_upwards [eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_gt_atTop 0,
            hrat.eventually (ge_mem_nhds one_pos)] with u hu1 hlog_pos hdiv
          have hu_pos : 0 < u := by positivity
          have h15_le : (Real.log u) ^ (1 / 5 : ℝ) ≤ u ^ (1 / 10 : ℝ) :=
            (Real.rpow_le_rpow hlog_pos.le ((div_le_one (by positivity)).mp hdiv)
              (by norm_num)).trans_eq (by rw [← Real.rpow_mul hu_pos.le]; norm_num)
          rw [Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv,
            le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
          calc u ^ (1 / 2 : ℝ) * (Real.log u) ^ (1 / 5 : ℝ)
              ≤ u ^ (1 / 2 : ℝ) * u ^ (1 / 10 : ℝ) := by gcongr
            _ = u ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add hu_pos]; norm_num
        have hE_top : Tendsto
            (fun u : ℝ ↦ u ^ (3 / 5 : ℝ) * (Real.log u) ^ (-(1 / 5 : ℝ))) atTop atTop :=
          tendsto_atTop_mono' atTop hsqrt_le (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
        exact ((hE_top.comp Real.tendsto_log_atTop |>.comp
          tendsto_natCast_atTop_atTop).const_mul_atTop hc).congr fun n ↦ by
            dsimp [Function.comp_apply]; ring
      have hexp0 : Tendsto
          (fun n : ℕ ↦
            Real.exp (-c * (Real.log n) ^ (3 / 5 : ℝ) *
              (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ))))
          atTop (nhds 0) :=
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg_top)).congr fun n ↦ by
          simp only [Function.comp_apply]; congr 1; ring
      rw [isLittleO_iff]
      intro ε hε
      filter_upwards [hexp0.eventually (Iio_mem_nhds hε), eventually_ge_atTop 3] with n hexp hn
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hlog3 : 1 ≤ Real.log (n : ℝ) :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
          (by have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
              have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith))
      have hlln : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog3
      have hnn : 0 ≤ (n : ℝ) ^ 2 * Real.exp (-c * (Real.log n) ^ (3 / 5 : ℝ) *
          (Real.log (Real.log n)) ^ (-(1 / 5 : ℝ))) := by positivity
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (sq_nonneg _), mul_comm ((n : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_right hexp.le (sq_nonneg _)
    exact (hO.trans_isLittleO hexp_o).const_mul_left t
  have hsum_eq :
      (fun n : ℕ ↦
          (balancedBoxCount n t 1 : ℝ) - t * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2) =
        fun n : ℕ ↦
          ((balancedBoxCount n t 1 : ℝ) -
            (1 + ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t 1 : ℝ))) +
          ((1 + ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t 1 : ℝ)) -
            t * (1 + ∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ))) +
          t * ((totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2) := by
    funext n
    rw [one_add_sum_totientSummatory_cast_eq]
    ring
  rw [hsum_eq]
  exact (hbox_o.add hcumul_o).add htri_o

/-- Hecke's fractional-part Dirichlet series
$Z_t(s) = \sum_{b=1}^\infty (\{b t\} - 1 / 2) b^{-s}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def heckeFractZeta (t : ℝ) (s : ℂ) : ℂ :=
  LSeries (fun b : ℕ ↦ ((Int.fract ((b : ℝ) * t) - 1 / 2 : ℝ) : ℂ)) s

/-- Definitional unfolding of `Papers.arxiv_2103_13619.heckeFractZeta`. -/
lemma heckeFractZeta_def (t : ℝ) (s : ℂ) :
    heckeFractZeta t s =
      LSeries (fun b : ℕ ↦ ((Int.fract ((b : ℝ) * t) - 1 / 2 : ℝ) : ℂ)) s := rfl

/-- Explicit series expansion of `Papers.arxiv_2103_13619.heckeFractZeta t s`:
`Z_t(s) = ∑' b : ℕ, if b = 0 then 0 else ({b t} - 1/2) / b^s`. -/
theorem heckeFractZeta_apply (t : ℝ) (s : ℂ) :
    heckeFractZeta t s =
      ∑' b : ℕ, if b = 0 then 0 else
        ((Int.fract ((b : ℝ) * t) - 1 / 2 : ℝ) : ℂ) / (b : ℂ) ^ s := by
  rw [heckeFractZeta_def, LSeries]
  refine tsum_congr fun b ↦ ?_
  rcases eq_or_ne b 0 with rfl | hb
  · simp [LSeries.term]
  · simp [hb]

/-- Absolute convergence of `heckeFractZeta t s` on the half-plane `1 < s.re`. -/
theorem lSeriesSummable_heckeFractZeta (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun b : ℕ ↦ ((Int.fract ((b : ℝ) * t) - 1 / 2 : ℝ) : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun b _ ↦ ?_) hs
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h0 : 0 ≤ Int.fract ((b : ℝ) * t) := Int.fract_nonneg _
  have h1 : Int.fract ((b : ℝ) * t) < 1 := Int.fract_lt_one _
  constructor <;> linarith

/-- Integer-shift periodicity of `heckeFractZeta`: `Z_{t + k}(s) = Z_t(s)` for `k : ℤ`. -/
theorem heckeFractZeta_add_int (t : ℝ) (k : ℤ) (s : ℂ) :
    heckeFractZeta (t + (k : ℝ)) s = heckeFractZeta t s := by
  simp only [heckeFractZeta_apply]
  refine tsum_congr fun b ↦ ?_
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hfr : Int.fract ((b : ℝ) * (t + (k : ℝ))) = Int.fract ((b : ℝ) * t) := by
      have heq : (b : ℝ) * (t + (k : ℝ)) = (b : ℝ) * t + ((b * k : ℤ) : ℝ) := by
        push_cast; ring
      rw [heq, Int.fract_add_intCast]
    simp [hb, hfr]

/-- Evaluation at `t = 0` on `1 < s.re`: `Z_0(s) = -(1 / 2) * ζ(s)`. -/
theorem heckeFractZeta_zero {s : ℂ} (hs : 1 < s.re) :
    heckeFractZeta 0 s = -(1 / 2 : ℂ) * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; linarith
  rw [heckeFractZeta_apply, zeta_eq_tsum_one_div_nat_cpow hs, ← tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  rcases eq_or_ne b 0 with rfl | hb
  · simp [Complex.zero_cpow hs0]
  · simp only [hb, ↓reduceIte, mul_zero, Int.fract_zero, zero_sub]
    push_cast
    ring

end ConditionalAndHecke

end Papers.arxiv_2103_13619
