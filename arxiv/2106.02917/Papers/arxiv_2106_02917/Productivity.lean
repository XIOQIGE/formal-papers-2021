module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikram Govindan, Wei Xie, "On the
   Stratification of Product Portfolios", arXiv:2106.02917, https://arxiv.org/abs/2106.02917.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Fractional.BlendedProductivity
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete and Continuous Portfolio Productivity

Formalizes Section "Productivity" and the Appendix of Vikram Govindan and Wei Xie, *On the
Stratification of Product Portfolios* (`arXiv:2106.02917v1`), under standard Lean axioms, reusing
`PaperLib.Optimization.Fractional.BlendedProductivity`.

## Main declarations

* `Papers.arxiv_2106_02917.prefixProductivity`,
  `Papers.arxiv_2106_02917.secondProductivity`,
  `Papers.arxiv_2106_02917.blendedProductivity`: prefix, second-portfolio, and blended
  productivities (`Optimization.prefixAverage`, `Optimization.blendedAverage`).
* `Papers.arxiv_2106_02917.literalEq10Productivity`,
  `Papers.arxiv_2106_02917.literalEq11Productivity`: literal `j * J` Eqs. (10)–(11) forms.
* `Papers.arxiv_2106_02917.isMaxOn_blendedProductivity_iff_crossing`,
  `Papers.arxiv_2106_02917.isMaxOn_blendedProductivity_of_eq`,
  `Papers.arxiv_2106_02917.exists_crossing_max_blendedProductivity`: discrete optimality.
* `Papers.arxiv_2106_02917.table5Revenue`, `Papers.arxiv_2106_02917.table6SecondRevenue`,
  `Papers.arxiv_2106_02917.table5_strict_max_at_five`,
  `Papers.arxiv_2106_02917.discrete_stationary_eq_counterexample`: Tables 5–6 verifications.
* `Papers.arxiv_2106_02917.continuousBlendedProductivity`,
  `Papers.arxiv_2106_02917.hasDerivAt_continuousBlendedProductivity`,
  `Papers.arxiv_2106_02917.deriv_continuousBlendedProductivity_eq_zero_iff`,
  `Papers.arxiv_2106_02917.isMaxOn_continuousBlendedProductivity_of_stationary`,
  `Papers.arxiv_2106_02917.strict_lt_continuousBlendedProductivity_of_stationary`,
  `Papers.arxiv_2106_02917.exists_stationary_max_continuousBlendedProductivity`,
  `Papers.arxiv_2106_02917.linear_profile_stationary_max_witness`: continuous optimality and
  closed-form witness (`Optimization.continuousBlendedAverage`).

## Source correspondence & formalization notes

* Eqs. (7)–(10): `prefixProductivity`, `secondProductivity`, `blendedProductivity`,
  `literalEq10Productivity`.
* Eqs. (11)–(13) & Appendix: `continuousBlendedProductivity`, `literalEq11Productivity`,
  `hasDerivAt_continuousBlendedProductivity`, `deriv_continuousBlendedProductivity_eq_zero_iff`,
  `isMaxOn_continuousBlendedProductivity_of_stationary`,
  `exists_stationary_max_continuousBlendedProductivity`.
* Tables 5 & 6: `table5Revenue`, `table6SecondRevenue`, `table5_prefixProductivity_values`,
  `table5_blendedProductivity_values`, `table5_strict_max_at_five`.
* Formalization notes: (i) Eqs. (10)–(11) and Appendix write `j * J` where `J` is already
  combined revenue (`eq10_extra_factor_counterexample`, `eq11_extra_factor_counterexample`);
  (ii) Table 5 has unique maximizer `p = 5` (`460 / 8`), yet `r_p ≠ T_p` on all integer indices
  (`discrete_stationary_eq_counterexample`), repaired by
  `isMaxOn_blendedProductivity_iff_crossing`.
-/

public section

namespace Papers.arxiv_2106_02917

/-! ### Part 1: Discrete Prefix Productivity -/

/-- Average revenue per item across the first `p` items of `r : Fin n → ℝ` (`0` when `p = 0`). -/
public noncomputable abbrev prefixProductivity {n : ℕ} (r : Fin n → ℝ) (p : ℕ) : ℝ :=
  Optimization.prefixAverage r p

/-- Definitional unfolding of `prefixProductivity`. -/
theorem prefixProductivity_def {n : ℕ} (r : Fin n → ℝ) (p : ℕ) :
    prefixProductivity r p = (∑ i : Fin n with i.val < p, r i) / (p : ℝ) := by
  rw [prefixProductivity, Optimization.prefixAverage_def, TauCeti.prefixSum_def]

theorem prefixProductivity_zero {n : ℕ} (r : Fin n → ℝ) : prefixProductivity r 0 = 0 :=
  Optimization.prefixAverage_zero r

/-- Multiplying `prefixProductivity r p` by `p` recovers the prefix revenue sum. -/
@[simp]
theorem mul_prefixProductivity {n : ℕ} (r : Fin n → ℝ) (p : ℕ) :
    (p : ℝ) * prefixProductivity r p = ∑ i : Fin n with i.val < p, r i := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [prefixProductivity_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp)]

/-- Over all `n` items, `prefixProductivity r n` equals total portfolio revenue divided by `n`. -/
theorem prefixProductivity_self {n : ℕ} (r : Fin n → ℝ) :
    prefixProductivity r n = (∑ i : Fin n, r i) / (n : ℝ) := by
  rw [prefixProductivity, Optimization.prefixAverage_def, TauCeti.prefixSum_of_le le_rfl]

/-- At `p = 1` (for `0 < n`), `prefixProductivity r 1` equals the top item's revenue `r ⟨0, hn⟩`. -/
theorem prefixProductivity_one {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) :
    prefixProductivity r 1 = r ⟨0, hn⟩ :=
  Optimization.prefixAverage_one hn r

/-- One-step recurrence for `prefixProductivity r (p + 1)`. -/
theorem prefixProductivity_succ {n p : ℕ} (r : Fin n → ℝ) (hp : p < n) :
    prefixProductivity r (p + 1) =
      ((p : ℝ) * prefixProductivity r p + r ⟨p, hp⟩) / ((p : ℝ) + 1) :=
  Optimization.prefixAverage_succ hp r

/-- For `Antitone r` and `1 ≤ p ≤ n`, `r ⟨p - 1, _⟩ ≤ prefixProductivity r p`. -/
theorem le_prefixProductivity_of_antitone {n p : ℕ} {r : Fin n → ℝ} (hr : Antitone r)
    (hp1 : 1 ≤ p) (hpn : p ≤ n) : r ⟨p - 1, by omega⟩ ≤ prefixProductivity r p :=
  Optimization.le_prefixAverage_of_antitone hr hp1 hpn

/-- For `Antitone r`, `prefixProductivity r` is antitone on `Set.Icc 1 n`. -/
theorem prefixProductivity_antitoneOn {n : ℕ} {r : Fin n → ℝ} (hr : Antitone r) :
    AntitoneOn (prefixProductivity r) (Set.Icc 1 n) :=
  Optimization.prefixAverage_antitoneOn hr

/-- For `Antitone r` and `1 ≤ p ≤ n`, `prefixProductivity r p ≤ r ⟨0, _⟩`. -/
theorem prefixProductivity_le_head_of_antitone {n p : ℕ} {r : Fin n → ℝ} (hr : Antitone r)
    (hp1 : 1 ≤ p) (hpn : p ≤ n) : prefixProductivity r p ≤ r ⟨0, by omega⟩ := by
  have hn : 0 < n := by omega
  simpa [prefixProductivity_one hn r] using
    prefixProductivity_antitoneOn hr ⟨le_rfl, hn⟩ ⟨hp1, hpn⟩ hp1

/-! ### Part 2: Second-Portfolio Productivity & Discrete Blended Productivity -/

/-- Average revenue per item of a second portfolio of `j` items with combined revenue `J`. -/
public noncomputable def secondProductivity (j : ℕ) (J : ℝ) : ℝ := J / (j : ℝ)

/-- Definitional unfolding of `secondProductivity`. -/
theorem secondProductivity_def (j : ℕ) (J : ℝ) : secondProductivity j J = J / (j : ℝ) := by rfl

/-- Multiplying `secondProductivity j J` by a nonzero item count `j` recovers `J`. -/
theorem mul_secondProductivity {j : ℕ} (hj : j ≠ 0) (J : ℝ) :
    (j : ℝ) * secondProductivity j J = J := by
  rw [secondProductivity_def]; exact mul_div_cancel₀ J (Nat.cast_ne_zero.mpr hj)

/-- Combined average revenue per item when blending the first `p` items of `r : Fin n → ℝ`
with all `j` items of a second portfolio having combined revenue `J`. -/
public noncomputable abbrev blendedProductivity {n : ℕ} (r : Fin n → ℝ) (j : ℕ) (J : ℝ) (p : ℕ) :
    ℝ :=
  Optimization.blendedAverage r j J p

/-- Definitional unfolding of `blendedProductivity`. -/
theorem blendedProductivity_def {n : ℕ} (r : Fin n → ℝ) (j : ℕ) (J : ℝ) (p : ℕ) :
    blendedProductivity r j J p =
      ((∑ i : Fin n with i.val < p, r i) + J) / ((p : ℝ) + (j : ℝ)) := by
  rw [blendedProductivity, Optimization.blendedAverage_def, TauCeti.prefixSum_def]

theorem blendedProductivity_zero {n : ℕ} (r : Fin n → ℝ) (j : ℕ) (J : ℝ) :
    blendedProductivity r j J 0 = secondProductivity j J := by
  rw [blendedProductivity, Optimization.blendedAverage_zero, secondProductivity_def]

/-- Expresses `blendedProductivity` via `prefixProductivity` and total revenue `J`. -/
theorem blendedProductivity_eq_of_prefixProductivity {n : ℕ} (r : Fin n → ℝ) (j : ℕ) (J : ℝ)
    (p : ℕ) :
    blendedProductivity r j J p = ((p : ℝ) * prefixProductivity r p + J) / ((p : ℝ) + (j : ℝ)) := by
  rw [mul_prefixProductivity, blendedProductivity_def]

/-- Expresses `blendedProductivity` as a weighted average of `prefixProductivity` and
`secondProductivity` when `j ≠ 0`. -/
theorem blendedProductivity_eq_of_secondProductivity {n : ℕ} (r : Fin n → ℝ) {j : ℕ} (hj : j ≠ 0)
    (J : ℝ) (p : ℕ) :
    blendedProductivity r j J p =
      ((p : ℝ) * prefixProductivity r p + (j : ℝ) * secondProductivity j J) /
        ((p : ℝ) + (j : ℝ)) := by
  rw [blendedProductivity,
    Optimization.blendedAverage_eq_weighted_prefixAverage r (Nat.pos_of_ne_zero hj) J p,
    secondProductivity_def]

/-- Genuine two-portfolio average-revenue identity. -/
theorem blendedProductivity_eq_combined_avg {n j : ℕ} (r₁ : Fin n → ℝ) (r₂ : Fin j → ℝ) (p : ℕ) :
    ((∑ i : Fin n with i.val < p, r₁ i) + ∑ m : Fin j, r₂ m) / ((p + j : ℕ) : ℝ) =
      blendedProductivity r₁ j (∑ m : Fin j, r₂ m) p := by
  rw [blendedProductivity_def, Nat.cast_add]

/-- Concatenated-carrier identity for `Fin.append`. -/
theorem blendedProductivity_eq_append_avg {n j p : ℕ} (r₁ : Fin n → ℝ) (r₂ : Fin j → ℝ)
    (hp : p ≤ n) :
    (∑ idx : Fin (p + j), Fin.append (fun k : Fin p ↦ r₁ (Fin.castLE hp k)) r₂ idx) /
        ((p + j : ℕ) : ℝ) =
      blendedProductivity r₁ j (∑ m : Fin j, r₂ m) p := by
  rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
  rw [← TauCeti.prefixSum_eq_sum_castLE hp, TauCeti.prefixSum_def,
    ← blendedProductivity_eq_combined_avg]

/-- Literal Eq. (10) expression placing `j * J` in the numerator. -/
noncomputable def literalEq10Productivity {n : ℕ} (r : Fin n → ℝ) (j : ℕ) (J : ℝ) (p : ℕ) : ℝ :=
  ((p : ℝ) * prefixProductivity r p + (j : ℝ) * J) / ((p : ℝ) + (j : ℝ))

/-- Definitional unfolding of `literalEq10Productivity`. -/
theorem literalEq10Productivity_def {n : ℕ} (r : Fin n → ℝ) (j : ℕ) (J : ℝ) (p : ℕ) :
    literalEq10Productivity r j J p =
      ((p : ℝ) * prefixProductivity r p + (j : ℝ) * J) / ((p : ℝ) + (j : ℝ)) := by rfl

/-- For `0 < p + j`, `literalEq10Productivity r j J p = blendedProductivity r j J p` iff
`j = 1 ∨ J = 0`. -/
theorem literalEq10Productivity_eq_blendedProductivity_iff {n : ℕ} (r : Fin n → ℝ) {j p : ℕ}
    (J : ℝ) (hpj : 0 < p + j) :
    literalEq10Productivity r j J p = blendedProductivity r j J p ↔ j = 1 ∨ J = 0 := by
  have hden : (p : ℝ) + (j : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hpj : (0 : ℝ) < p + j)
  rw [literalEq10Productivity_def, blendedProductivity_eq_of_prefixProductivity]
  constructor
  · intro h
    have hnum : (p : ℝ) * prefixProductivity r p + (j : ℝ) * J =
        (p : ℝ) * prefixProductivity r p + J := by
      simpa only [div_mul_cancel₀ _ hden] using congrArg (· * ((p : ℝ) + (j : ℝ))) h
    rcases mul_eq_zero.mp (by linear_combination hnum : ((j : ℝ) - 1) * J = 0) with hj1 | hJ
    · left; exact_mod_cast sub_eq_zero.mp hj1
    · exact Or.inr hJ
  · rintro (rfl | rfl) <;> simp

/-- Summed-portfolio specialization of `literalEq10Productivity_eq_blendedProductivity_iff`. -/
theorem literalEq10Productivity_eq_blendedProductivity_sum_iff {n j p : ℕ} (r₁ : Fin n → ℝ)
    (r₂ : Fin j → ℝ) (hpj : 0 < p + j) :
    literalEq10Productivity r₁ j (∑ m : Fin j, r₂ m) p =
        blendedProductivity r₁ j (∑ m : Fin j, r₂ m) p ↔
      j = 0 ∨ j = 1 ∨ ∑ m : Fin j, r₂ m = 0 := by
  rw [literalEq10Productivity_eq_blendedProductivity_iff r₁ (∑ m : Fin j, r₂ m) hpj]
  rcases eq_or_ne j 0 with rfl | hj <;> simp [*]

/-! ### Part 3: Discrete Step Identities, Unimodality & Sharp Crossing Optimality -/

/-- Exact one-step forward difference identity for `blendedProductivity`. -/
theorem blendedProductivity_succ_sub_left {n p j : ℕ} (r : Fin n → ℝ) (J : ℝ) (hp : p < n)
    (hpj : 0 < p + j) :
    blendedProductivity r j J (p + 1) - blendedProductivity r j J p =
      (r ⟨p, hp⟩ - blendedProductivity r j J p) / ((p : ℝ) + 1 + (j : ℝ)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hd : (p : ℝ) + (0 : ℕ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast hpj : (0 : ℝ) < (p : ℝ) + (0 : ℕ))
    have hd1 : (p : ℝ) + 1 + (0 : ℕ) ≠ 0 := by positivity
    rw [blendedProductivity, blendedProductivity, Optimization.blendedAverage_def,
      Optimization.blendedAverage_def, TauCeti.prefixSum_succ hp, Nat.cast_add, Nat.cast_one]
    field_simp [hd, hd1]; ring
  · convert Optimization.blendedAverage_succ_sub_left r hj J hp using 2; ring

/-- Exact one-step backward difference identity for `blendedProductivity`. -/
theorem blendedProductivity_succ_sub_right {n p j : ℕ} (r : Fin n → ℝ) (J : ℝ) (hp : p < n)
    (hpj : 0 < p + j) :
    blendedProductivity r j J (p + 1) - blendedProductivity r j J p =
      (r ⟨p, hp⟩ - blendedProductivity r j J (p + 1)) / ((p : ℝ) + (j : ℝ)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hd : (p : ℝ) + (0 : ℕ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast hpj : (0 : ℝ) < (p : ℝ) + (0 : ℕ))
    have hd1 : (p : ℝ) + 1 + (0 : ℕ) ≠ 0 := by positivity
    rw [blendedProductivity, blendedProductivity, Optimization.blendedAverage_def,
      Optimization.blendedAverage_def, TauCeti.prefixSum_succ hp, Nat.cast_add, Nat.cast_one]
    field_simp [hd, hd1]; ring
  · exact Optimization.blendedAverage_succ_sub_right r hj J hp

/-- `blendedProductivity` increases from `p` to `p + 1` iff `blendedProductivity r j J p ≤ r p`. -/
theorem blendedProductivity_le_succ_iff {n p j : ℕ} (r : Fin n → ℝ) (J : ℝ) (hp : p < n)
    (hpj : 0 < p + j) :
    blendedProductivity r j J p ≤ blendedProductivity r j J (p + 1) ↔
      blendedProductivity r j J p ≤ r ⟨p, hp⟩ := by
  have hd1 : (0 : ℝ) < (p : ℝ) + 1 + (j : ℝ) := by positivity
  rw [← sub_nonneg, blendedProductivity_succ_sub_left r J hp hpj, div_nonneg_iff]
  exact ⟨fun h ↦ by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith,
    fun h ↦ Or.inl ⟨by linarith, le_of_lt hd1⟩⟩

private lemma blendedProductivity_le_succ_iff_right {n p j : ℕ} (r : Fin n → ℝ) (J : ℝ)
    (hp : p < n) (hpj : 0 < p + j) :
    blendedProductivity r j J p ≤ blendedProductivity r j J (p + 1) ↔
      blendedProductivity r j J (p + 1) ≤ r ⟨p, hp⟩ := by
  have hd : (0 : ℝ) < (p : ℝ) + (j : ℝ) := by exact_mod_cast hpj
  rw [← sub_nonneg, blendedProductivity_succ_sub_right r J hp hpj, div_nonneg_iff]
  exact ⟨fun h ↦ by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith,
    fun h ↦ Or.inl ⟨by linarith, le_of_lt hd⟩⟩

/-- `blendedProductivity` decreases from `p` to `p + 1` iff `r p ≤ blendedProductivity r j J p`. -/
theorem blendedProductivity_succ_le_iff {n p j : ℕ} (r : Fin n → ℝ) (J : ℝ) (hp : p < n)
    (hpj : 0 < p + j) :
    blendedProductivity r j J (p + 1) ≤ blendedProductivity r j J p ↔
      r ⟨p, hp⟩ ≤ blendedProductivity r j J p := by
  have hd1 : (0 : ℝ) < (p : ℝ) + 1 + (j : ℝ) := by positivity
  rw [← sub_nonpos, blendedProductivity_succ_sub_left r J hp hpj, div_nonpos_iff]
  exact ⟨fun h ↦ by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith,
    fun h ↦ Or.inr ⟨by linarith, le_of_lt hd1⟩⟩

private lemma blendedProductivity_succ_le_iff_right {n p j : ℕ} (r : Fin n → ℝ) (J : ℝ)
    (hp : p < n) (hpj : 0 < p + j) :
    blendedProductivity r j J (p + 1) ≤ blendedProductivity r j J p ↔
      r ⟨p, hp⟩ ≤ blendedProductivity r j J (p + 1) := by
  have hd : (0 : ℝ) < (p : ℝ) + (j : ℝ) := by exact_mod_cast hpj
  rw [← sub_nonpos, blendedProductivity_succ_sub_right r J hp hpj, div_nonpos_iff]
  exact ⟨fun h ↦ by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith,
    fun h ↦ Or.inr ⟨by linarith, le_of_lt hd⟩⟩

/-- `blendedProductivity` is constant from `p` to `p + 1` iff `r p = blendedProductivity r j J p`.
-/
theorem blendedProductivity_succ_eq_iff {n p j : ℕ} (r : Fin n → ℝ) (J : ℝ) (hp : p < n)
    (hpj : 0 < p + j) :
    blendedProductivity r j J (p + 1) = blendedProductivity r j J p ↔
      r ⟨p, hp⟩ = blendedProductivity r j J p := by
  rw [le_antisymm_iff, blendedProductivity_succ_le_iff r J hp hpj,
    blendedProductivity_le_succ_iff r J hp hpj, le_antisymm_iff]

/-- Above a right crossing `pStar`, `blendedProductivity r j J` is antitone on `Set.Icc pStar n`. -/
theorem blendedProductivity_antitoneOn_above_crossing {n : ℕ} {r : Fin n → ℝ} (hr : Antitone r)
    {j : ℕ} (hj : 0 < j) (J : ℝ) {pStar : ℕ}
    (hright : ∀ hn : pStar < n, r ⟨pStar, hn⟩ ≤ blendedProductivity r j J pStar) :
    AntitoneOn (blendedProductivity r j J) (Set.Icc pStar n) := by
  have hprop : ∀ m, pStar ≤ m → ∀ hm : m < n, r ⟨m, hm⟩ ≤ blendedProductivity r j J m :=
    Nat.le_induction (fun hm ↦ hright hm) fun k _ ih hk1 ↦ by
      have hk : k < n := by omega
      have hstep := (blendedProductivity_succ_le_iff r J hk (by omega)).mpr (ih hk)
      exact le_trans (hr (by change k ≤ k + 1; omega))
        ((blendedProductivity_succ_le_iff_right r J hk (by omega)).mp hstep)
  rintro a ⟨hpa, -⟩ b ⟨-, hbn⟩ hab
  have haux : ∀ m, a ≤ m → m ≤ n → blendedProductivity r j J m ≤ blendedProductivity r j J a :=
    Nat.le_induction (fun _ ↦ le_rfl) fun m ham ih hm1n ↦ by
      have hm : m < n := Nat.lt_of_succ_le hm1n
      have hstep := (blendedProductivity_succ_le_iff r J hm (by omega)).mpr
        (hprop m (le_trans hpa ham) hm)
      exact le_trans hstep (ih (Nat.le_of_lt hm))
  exact haux b hab hbn

/-- Below a left crossing `pStar`, `blendedProductivity r j J` is monotone on `Set.Icc 0 pStar`. -/
theorem blendedProductivity_monotoneOn_below_crossing {n : ℕ} {r : Fin n → ℝ} (hr : Antitone r)
    {j : ℕ} (hj : 0 < j) (J : ℝ) {pStar : ℕ} (hpn : pStar ≤ n)
    (hleft : ∀ h0 : 0 < pStar, blendedProductivity r j J pStar ≤ r ⟨pStar - 1, by omega⟩) :
    MonotoneOn (blendedProductivity r j J) (Set.Icc 0 pStar) := by
  have hprop : ∀ d m : ℕ, m + d = pStar → 0 < m →
      ∀ hm1 : m - 1 < n, blendedProductivity r j J m ≤ r ⟨m - 1, hm1⟩ := by
    intro d; induction d with
    | zero => intro m hmd hm0 _; subst hmd; exact hleft hm0
    | succ d ih =>
      intro m hmd hm0 _
      have hm_lt : m < n := by omega
      have ih1 := ih (m + 1) (by omega) (by omega) hm_lt
      exact le_trans ((blendedProductivity_le_succ_iff_right r J hm_lt (by omega)).mpr ih1)
        (le_trans ih1 (hr (by change m - 1 ≤ m; omega)))
  rintro a ⟨-, -⟩ b ⟨-, hbp⟩ hab
  have haux : ∀ m, a ≤ m → m ≤ pStar → blendedProductivity r j J a ≤ blendedProductivity r j J m :=
    Nat.le_induction (fun _ ↦ le_rfl) fun m _ ih hm1p ↦ by
      have hm_lt : m < n := by omega
      have hcross := hprop (pStar - (m + 1)) (m + 1) (by omega) (by omega) hm_lt
      exact le_trans (ih (by omega))
        ((blendedProductivity_le_succ_iff_right r J hm_lt (by omega)).mpr hcross)
  exact haux b hab hbp

/-- Necessary and sufficient discrete crossing criterion for global optimality on `Set.Icc 0 n`. -/
theorem isMaxOn_blendedProductivity_iff_crossing {n : ℕ} {r : Fin n → ℝ} (hr : Antitone r)
    {j : ℕ} (hj : 0 < j) (J : ℝ) {pStar : ℕ} (hpStar : pStar ∈ Set.Icc 0 n) :
    IsMaxOn (blendedProductivity r j J) (Set.Icc 0 n) pStar ↔
      (∀ h0 : 0 < pStar,
          blendedProductivity r j J pStar ≤
            r ⟨pStar - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.one_pos) hpStar.2⟩) ∧
        (∀ hn : pStar < n, r ⟨pStar, hn⟩ ≤ blendedProductivity r j J pStar) := by
  have hIic : IsMaxOn (blendedProductivity r j J) (Set.Icc 0 n) pStar ↔
      IsMaxOn (Optimization.blendedAverage r j J) (Set.Iic n) pStar :=
    ⟨fun h q hq ↦ h ⟨Nat.zero_le q, hq⟩, fun h q hq ↦ h hq.2⟩
  rw [hIic, Optimization.isMaxOn_blendedAverage_iff_crossing hr hj J hpStar.2]
  constructor
  · rintro ⟨hright, hleft⟩
    exact ⟨fun h0 ↦ hleft (pStar - 1) (Nat.sub_lt h0 Nat.one_pos) _, hright⟩
  · rintro ⟨hleft, hright⟩
    refine ⟨hright, fun p' hp' _ ↦ (hleft (by omega)).trans (hr ?_)⟩
    change p' ≤ pStar - 1; omega

/-- Interior discrete crossing characterization for `1 ≤ pStar < n`. -/
theorem isMaxOn_blendedProductivity_iff_interior_crossing {n : ℕ} {r : Fin n → ℝ} (hr : Antitone r)
    {j : ℕ} (hj : 0 < j) (J : ℝ) {pStar : ℕ} (hp1 : 1 ≤ pStar) (hpn : pStar < n) :
    IsMaxOn (blendedProductivity r j J) (Set.Icc 0 n) pStar ↔
      r ⟨pStar, hpn⟩ ≤ blendedProductivity r j J pStar ∧
        blendedProductivity r j J pStar ≤ r ⟨pStar - 1, by omega⟩ := by
  rw [isMaxOn_blendedProductivity_iff_crossing hr hj J ⟨Nat.zero_le _, Nat.le_of_lt hpn⟩]
  exact ⟨fun ⟨hl, hr'⟩ ↦ ⟨hr' hpn, hl (by omega)⟩, fun ⟨hr', hl⟩ ↦ ⟨fun _ ↦ hl, fun _ ↦ hr'⟩⟩

/-- Sufficient discrete equality condition `r ⟨pStar - 1, _⟩ = blendedProductivity r j J pStar`
for global optimality on `Set.Icc 0 n`. -/
theorem isMaxOn_blendedProductivity_of_eq {n : ℕ} {r : Fin n → ℝ} (hr : Antitone r) {j : ℕ}
    (hj : 0 < j) (J : ℝ) {pStar : ℕ} (hp1 : 1 ≤ pStar) (hpn : pStar ≤ n)
    (heq : r ⟨pStar - 1, by omega⟩ = blendedProductivity r j J pStar) :
    IsMaxOn (blendedProductivity r j J) (Set.Icc 0 n) pStar := by
  rw [isMaxOn_blendedProductivity_iff_crossing hr hj J ⟨Nat.zero_le _, hpn⟩]
  refine ⟨fun _ ↦ le_of_eq heq.symm, fun hn ↦ ?_⟩
  rw [← heq]; exact hr (by change pStar - 1 ≤ pStar; omega)

/-- Sufficient discrete equality condition for global optimality over `Set.Icc 1 n`. -/
theorem isMaxOn_Icc_one_blendedProductivity_of_eq {n : ℕ} {r : Fin n → ℝ} (hr : Antitone r)
    {j : ℕ} (hj : 0 < j) (J : ℝ) {pStar : ℕ} (hp1 : 1 ≤ pStar) (hpn : pStar ≤ n)
    (heq : r ⟨pStar - 1, by omega⟩ = blendedProductivity r j J pStar) :
    IsMaxOn (blendedProductivity r j J) (Set.Icc 1 n) pStar :=
  fun _ hx ↦ isMaxOn_blendedProductivity_of_eq hr hj J hp1 hpn heq ⟨Nat.zero_le _, hx.2⟩

/-- Every sorted portfolio with `0 < j` admits a discrete crossing global maximizer on `[0, n]`. -/
theorem exists_crossing_max_blendedProductivity {n : ℕ} {r : Fin n → ℝ} (hr : Antitone r)
    {j : ℕ} (hj : 0 < j) (J : ℝ) :
    ∃ (pStar : ℕ) (hpStar : pStar ∈ Set.Icc 0 n),
      IsMaxOn (blendedProductivity r j J) (Set.Icc 0 n) pStar ∧
        (∀ h0 : 0 < pStar,
            blendedProductivity r j J pStar ≤
              r ⟨pStar - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.one_pos) hpStar.2⟩) ∧
        (∀ hn : pStar < n, r ⟨pStar, hn⟩ ≤ blendedProductivity r j J pStar) := by
  obtain ⟨pStar, hpStar_Iic, hmax_Iic⟩ := Optimization.exists_isMaxOn_blendedAverage r j J
  have hpStar_Icc : pStar ∈ Set.Icc 0 n := ⟨Nat.zero_le _, hpStar_Iic⟩
  have hmax : IsMaxOn (blendedProductivity r j J) (Set.Icc 0 n) pStar :=
    fun q hq ↦ hmax_Iic hq.2
  exact ⟨pStar, hpStar_Icc, hmax,
    (isMaxOn_blendedProductivity_iff_crossing hr hj J hpStar_Icc).mp hmax⟩

/-! ### Benchmark Verification & Discrete Discrepancy Witnesses -/

/-- Benchmark 9-item revenue vector `[100, 90, 80, 70, 60, 50, 40, 30, 20]`. -/
def table5Revenue : Fin 9 → ℝ := ![100, 90, 80, 70, 60, 50, 40, 30, 20]

/-- Definitional unfolding of `table5Revenue`. -/
theorem table5Revenue_def : table5Revenue = ![100, 90, 80, 70, 60, 50, 40, 30, 20] := by rfl

/-- Explicit affine formula `table5Revenue i = 100 - 10 * i` for all `i : Fin 9`. -/
theorem table5Revenue_apply (i : Fin 9) : table5Revenue i = 100 - 10 * (i : ℝ) := by
  fin_cases i <;> norm_num [table5Revenue]

/-- The benchmark 9-item revenue portfolio is strictly decreasing. -/
theorem table5Revenue_strictAnti : StrictAnti table5Revenue := by
  intro i j hij; rw [table5Revenue_apply, table5Revenue_apply]
  have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  linarith

/-- The benchmark 9-item revenue portfolio is antitone. -/
theorem table5Revenue_antitone : Antitone table5Revenue := table5Revenue_strictAnti.antitone

/-- Every item in `table5Revenue` has strictly positive revenue. -/
theorem table5Revenue_pos (i : Fin 9) : 0 < table5Revenue i := by
  fin_cases i <;> norm_num [table5Revenue]

/-- Three-item second portfolio `![20, 20, 20]` with total revenue `60` from Table 6. -/
def table6SecondRevenue : Fin 3 → ℝ := ![20, 20, 20]

/-- Definitional unfolding of `table6SecondRevenue`. -/
theorem table6SecondRevenue_def : table6SecondRevenue = ![20, 20, 20] := by rfl

private lemma table5_prefixSum_values :
    TauCeti.prefixSum 0 table5Revenue = 0 ∧ TauCeti.prefixSum 1 table5Revenue = 100 ∧
    TauCeti.prefixSum 2 table5Revenue = 190 ∧ TauCeti.prefixSum 3 table5Revenue = 270 ∧
    TauCeti.prefixSum 4 table5Revenue = 340 ∧ TauCeti.prefixSum 5 table5Revenue = 400 ∧
    TauCeti.prefixSum 6 table5Revenue = 450 ∧ TauCeti.prefixSum 7 table5Revenue = 490 ∧
    TauCeti.prefixSum 8 table5Revenue = 520 ∧ TauCeti.prefixSum 9 table5Revenue = 540 := by
  have h0 : TauCeti.prefixSum 0 table5Revenue = 0 := TauCeti.prefixSum_zero _
  have h1 : TauCeti.prefixSum 1 table5Revenue = 100 := by
    rw [TauCeti.prefixSum_succ (by decide : 0 < 9), h0]; norm_num [table5Revenue]
  have h2 : TauCeti.prefixSum 2 table5Revenue = 190 := by
    rw [TauCeti.prefixSum_succ (by decide : 1 < 9), h1]; norm_num [table5Revenue]
  have h3 : TauCeti.prefixSum 3 table5Revenue = 270 := by
    rw [TauCeti.prefixSum_succ (by decide : 2 < 9), h2]; norm_num [table5Revenue]
  have h4 : TauCeti.prefixSum 4 table5Revenue = 340 := by
    rw [TauCeti.prefixSum_succ (by decide : 3 < 9), h3]; norm_num [table5Revenue]
  have h5 : TauCeti.prefixSum 5 table5Revenue = 400 := by
    rw [TauCeti.prefixSum_succ (by decide : 4 < 9), h4]; norm_num [table5Revenue]
  have h6 : TauCeti.prefixSum 6 table5Revenue = 450 := by
    rw [TauCeti.prefixSum_succ (by decide : 5 < 9), h5]; norm_num [table5Revenue]
  have h7 : TauCeti.prefixSum 7 table5Revenue = 490 := by
    rw [TauCeti.prefixSum_succ (by decide : 6 < 9), h6]; norm_num [table5Revenue]
  have h8 : TauCeti.prefixSum 8 table5Revenue = 520 := by
    rw [TauCeti.prefixSum_succ (by decide : 7 < 9), h7]; norm_num [table5Revenue]
  have h9 : TauCeti.prefixSum 9 table5Revenue = 540 := by
    rw [TauCeti.prefixSum_succ (by decide : 8 < 9), h8]; norm_num [table5Revenue]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Exact prefix productivity values `100, 95, 90, 85, 80, 75, 70, 65, 60` for `table5Revenue`. -/
theorem table5_prefixProductivity_values :
    prefixProductivity table5Revenue 1 = 100 ∧ prefixProductivity table5Revenue 2 = 95 ∧
    prefixProductivity table5Revenue 3 = 90 ∧ prefixProductivity table5Revenue 4 = 85 ∧
    prefixProductivity table5Revenue 5 = 80 ∧ prefixProductivity table5Revenue 6 = 75 ∧
    prefixProductivity table5Revenue 7 = 70 ∧ prefixProductivity table5Revenue 8 = 65 ∧
    prefixProductivity table5Revenue 9 = 60 := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := table5_prefixSum_values
  simp only [prefixProductivity, Optimization.prefixAverage_def, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  norm_num

/-- Exact blended productivity values for `table5Revenue` combined with `j = 3` and `J = 60`. -/
theorem table5_blendedProductivity_values :
    blendedProductivity table5Revenue 3 60 0 = 20 ∧
    blendedProductivity table5Revenue 3 60 1 = 40 ∧
    blendedProductivity table5Revenue 3 60 2 = 50 ∧
    blendedProductivity table5Revenue 3 60 3 = 55 ∧
    blendedProductivity table5Revenue 3 60 4 = 400 / 7 ∧
    blendedProductivity table5Revenue 3 60 5 = 460 / 8 ∧
    blendedProductivity table5Revenue 3 60 6 = 510 / 9 ∧
    blendedProductivity table5Revenue 3 60 7 = 55 ∧
    blendedProductivity table5Revenue 3 60 8 = 580 / 11 ∧
    blendedProductivity table5Revenue 3 60 9 = 50 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := table5_prefixSum_values
  simp only [blendedProductivity, Optimization.blendedAverage_def,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  norm_num

/-- Counterexample to the extra factor `j` in literal Eq. (10) (`70 ≠ 40` at `p = 1`). -/
theorem eq10_extra_factor_counterexample :
    (∑ m : Fin 3, table6SecondRevenue m) = 60 ∧
    blendedProductivity table5Revenue 3 60 1 = 40 ∧
    literalEq10Productivity table5Revenue 3 60 1 = 70 ∧
    literalEq10Productivity table5Revenue 3 60 1 ≠
      blendedProductivity table5Revenue 3 60 1 := by
  have hsum : (∑ m : Fin 3, table6SecondRevenue m) = 60 := by
    rw [table6SecondRevenue_def, Fin.sum_univ_three]; norm_num
  have hblend : blendedProductivity table5Revenue 3 60 1 = 40 :=
    table5_blendedProductivity_values.2.1
  have hlit : literalEq10Productivity table5Revenue 3 60 1 = 70 := by
    rw [literalEq10Productivity_def, table5_prefixProductivity_values.1]; norm_num
  refine ⟨hsum, hblend, hlit, ?_⟩
  rw [hlit, hblend]; norm_num

/-- `p = 5` is the strict unique maximizer of `blendedProductivity table5Revenue 3 60` on
`Set.Icc 0 9`. -/
theorem table5_strict_max_at_five :
    ∀ p ∈ Set.Icc 0 9, p ≠ 5 →
      blendedProductivity table5Revenue 3 60 p <
        blendedProductivity table5Revenue 3 60 5 := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := table5_blendedProductivity_values
  rintro p ⟨_, hp9⟩ hp5
  interval_cases p <;> first | exact absurd rfl hp5 |
    (simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]; norm_num)

/-- `p = 5` maximizes `blendedProductivity table5Revenue 3 60` on `Set.Icc 0 9`. -/
theorem table5_isMaxOn_Icc_zero :
    IsMaxOn (blendedProductivity table5Revenue 3 60) (Set.Icc 0 9) 5 := by
  intro p hp
  rcases eq_or_ne p 5 with rfl | hp5
  · exact le_rfl
  · exact le_of_lt (table5_strict_max_at_five p hp hp5)

/-- `p = 5` maximizes `blendedProductivity table5Revenue 3 60` on `Set.Icc 1 9`. -/
theorem table5_isMaxOn_Icc_one :
    IsMaxOn (blendedProductivity table5Revenue 3 60) (Set.Icc 1 9) 5 :=
  fun _ hp ↦ table5_isMaxOn_Icc_zero ⟨Nat.zero_le _, hp.2⟩

/-- `p = 5` is the unique maximizer of `blendedProductivity table5Revenue 3 60` in `Set.Icc 0 9`. -/
theorem table5_unique_maximizer (p : ℕ) :
    (p ∈ Set.Icc 0 9 ∧ IsMaxOn (blendedProductivity table5Revenue 3 60) (Set.Icc 0 9) p) ↔
      p = 5 := by
  constructor
  · rintro ⟨hp, hmax⟩
    by_contra hp5
    have hlt := table5_strict_max_at_five p hp hp5
    have hge : blendedProductivity table5Revenue 3 60 5 ≤
        blendedProductivity table5Revenue 3 60 p := hmax ⟨by omega, by omega⟩
    linarith
  · rintro rfl
    exact ⟨⟨by omega, by omega⟩, table5_isMaxOn_Icc_zero⟩

/-- Counterexample to `r_p = T_p` on integer indices: `table5Revenue i ≠ T_{i+1}` for all `i`. -/
theorem discrete_stationary_eq_counterexample (i : Fin 9) :
    table5Revenue i ≠ blendedProductivity table5Revenue 3 60 (i.1 + 1) := by
  obtain ⟨_, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := table5_blendedProductivity_values
  fin_cases i <;> dsimp only
  · rw [b1]; norm_num [table5Revenue]
  · rw [b2]; norm_num [table5Revenue]
  · rw [b3]; norm_num [table5Revenue]
  · rw [b4]; norm_num [table5Revenue]
  · rw [b5]; norm_num [table5Revenue]
  · rw [b6]; norm_num [table5Revenue]
  · rw [b7]; norm_num [table5Revenue]
  · rw [b8]; norm_num [table5Revenue]
  · rw [b9]; norm_num [table5Revenue]

/-! ### Part 4: Continuous Integral Productivity & Calculus Optimization -/

/-- Continuous integral blended productivity `((∫ x in 0..p, r x) + J) / (p + j)`. -/
public noncomputable abbrev continuousBlendedProductivity (r : ℝ → ℝ) (j J p : ℝ) : ℝ :=
  Optimization.continuousBlendedAverage r j J p

/-- Definitional unfolding of `continuousBlendedProductivity`. -/
theorem continuousBlendedProductivity_def (r : ℝ → ℝ) (j J p : ℝ) :
    continuousBlendedProductivity r j J p = ((∫ x in (0 : ℝ)..p, r x) + J) / (p + j) :=
  Optimization.continuousBlendedAverage_def r j J p

theorem continuousBlendedProductivity_zero (r : ℝ → ℝ) (j J : ℝ) :
    continuousBlendedProductivity r j J 0 = J / j :=
  Optimization.continuousBlendedAverage_zero r j J

/-- Literal continuous Eq. (11) / Appendix expression placing `j * J` in the numerator. -/
noncomputable def literalEq11Productivity (r : ℝ → ℝ) (j J p : ℝ) : ℝ :=
  ((∫ x in (0 : ℝ)..p, r x) + j * J) / (p + j)

/-- Definitional unfolding of `literalEq11Productivity`. -/
theorem literalEq11Productivity_def (r : ℝ → ℝ) (j J p : ℝ) :
    literalEq11Productivity r j J p = ((∫ x in (0 : ℝ)..p, r x) + j * J) / (p + j) := by rfl

/-- For `p + j ≠ 0`, `literalEq11Productivity r j J p = continuousBlendedProductivity r j J p ↔
j = 1 ∨ J = 0`. -/
theorem literalEq11Productivity_eq_continuousBlendedProductivity_iff (r : ℝ → ℝ)
    {j J p : ℝ} (hpj : p + j ≠ 0) :
    literalEq11Productivity r j J p = continuousBlendedProductivity r j J p ↔ j = 1 ∨ J = 0 := by
  rw [literalEq11Productivity_def, continuousBlendedProductivity_def]
  constructor
  · intro h
    have hnum : (∫ x in (0 : ℝ)..p, r x) + j * J = (∫ x in (0 : ℝ)..p, r x) + J := by
      simpa only [div_mul_cancel₀ _ hpj] using congrArg (· * (p + j)) h
    rcases mul_eq_zero.mp (by linear_combination hnum : (j - 1) * J = 0) with hj1 | hJ
    · exact Or.inl (sub_eq_zero.mp hj1)
    · exact Or.inr hJ
  · rintro (rfl | rfl) <;> simp

/-- Local quotient-rule `HasDerivAt` for `continuousBlendedProductivity r j J` at `p`. -/
theorem hasDerivAt_continuousBlendedProductivity_of_continuousAt {r : ℝ → ℝ} {j J p : ℝ}
    (hint : IntervalIntegrable r MeasureTheory.volume 0 p)
    (hmeas : StronglyMeasurableAtFilter r (nhds p) MeasureTheory.volume)
    (hcont : ContinuousAt r p) (hpj : p + j ≠ 0) :
    HasDerivAt (continuousBlendedProductivity r j J)
      (((p + j) * r p - ((∫ x in (0 : ℝ)..p, r x) + J)) / (p + j) ^ 2) p :=
  Optimization.hasDerivAt_continuousBlendedAverage hint hmeas hcont hpj

/-- Quotient-rule `HasDerivAt` for `continuousBlendedProductivity r j J` for continuous `r`. -/
theorem hasDerivAt_continuousBlendedProductivity {r : ℝ → ℝ} (hr : Continuous r) {j J p : ℝ}
    (hpj : p + j ≠ 0) :
    HasDerivAt (continuousBlendedProductivity r j J)
      (((p + j) * r p - ((∫ x in (0 : ℝ)..p, r x) + J)) / (p + j) ^ 2) p :=
  hasDerivAt_continuousBlendedProductivity_of_continuousAt (hr.intervalIntegrable 0 p)
    hr.aestronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt hpj

/-- Reduced derivative `(r p - continuousBlendedProductivity r j J p) / (p + j)`. -/
theorem hasDerivAt_continuousBlendedProductivity_sub {r : ℝ → ℝ} (hr : Continuous r) {j J p : ℝ}
    (hpj : p + j ≠ 0) :
    HasDerivAt (continuousBlendedProductivity r j J)
      ((r p - continuousBlendedProductivity r j J p) / (p + j)) p := by
  refine (hasDerivAt_continuousBlendedProductivity hr hpj).congr_deriv ?_
  rw [continuousBlendedProductivity_def]; field_simp [hpj]

/-- Quotient-rule formula for `deriv (continuousBlendedProductivity r j J) p`. -/
theorem deriv_continuousBlendedProductivity {r : ℝ → ℝ} (hr : Continuous r) {j J p : ℝ}
    (hpj : p + j ≠ 0) :
    deriv (continuousBlendedProductivity r j J) p =
      (((p + j) * r p - ((∫ x in (0 : ℝ)..p, r x) + J)) / (p + j) ^ 2) :=
  (hasDerivAt_continuousBlendedProductivity hr hpj).deriv

/-- Reduced formula `(r p - continuousBlendedProductivity r j J p) / (p + j)` for `deriv`. -/
theorem deriv_continuousBlendedProductivity_eq_sub_div {r : ℝ → ℝ} (hr : Continuous r) {j J p : ℝ}
    (hpj : p + j ≠ 0) :
    deriv (continuousBlendedProductivity r j J) p =
      (r p - continuousBlendedProductivity r j J p) / (p + j) :=
  (hasDerivAt_continuousBlendedProductivity_sub hr hpj).deriv

/-- First-order stationarity equivalence `deriv T p = 0 ↔ r p = T p`. -/
theorem deriv_continuousBlendedProductivity_eq_zero_iff {r : ℝ → ℝ} (hr : Continuous r)
    {j J p : ℝ} (hpj : p + j ≠ 0) :
    deriv (continuousBlendedProductivity r j J) p = 0 ↔
      r p = continuousBlendedProductivity r j J p :=
  Optimization.deriv_continuousBlendedAverage_eq_zero_iff (hr.intervalIntegrable 0 p)
    hr.aestronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt hpj

/-- For `0 < p + j` and continuous `r`, `0 ≤ deriv T p ↔ T p ≤ r p`. -/
theorem deriv_continuousBlendedProductivity_nonneg_iff {r : ℝ → ℝ} (hr : Continuous r)
    {j J p : ℝ} (hpj : 0 < p + j) :
    0 ≤ deriv (continuousBlendedProductivity r j J) p ↔
      continuousBlendedProductivity r j J p ≤ r p := by
  rw [deriv_continuousBlendedProductivity_eq_sub_div hr (ne_of_gt hpj), div_nonneg_iff]
  exact ⟨fun h ↦ by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith,
    fun h ↦ Or.inl ⟨by linarith, le_of_lt hpj⟩⟩

/-- For `0 < p + j` and continuous `r`, `deriv T p ≤ 0 ↔ r p ≤ T p`. -/
theorem deriv_continuousBlendedProductivity_nonpos_iff {r : ℝ → ℝ} (hr : Continuous r)
    {j J p : ℝ} (hpj : 0 < p + j) :
    deriv (continuousBlendedProductivity r j J) p ≤ 0 ↔
      r p ≤ continuousBlendedProductivity r j J p := by
  rw [deriv_continuousBlendedProductivity_eq_sub_div hr (ne_of_gt hpj), div_nonpos_iff]
  exact ⟨fun h ↦ by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith,
    fun h ↦ Or.inr ⟨by linarith, le_of_lt hpj⟩⟩

/-- Continuity of `continuousBlendedProductivity r j J` on `[0, b]` for `0 < j`. -/
theorem continuousOn_continuousBlendedProductivity {r : ℝ → ℝ} {b j J : ℝ} (hj : 0 < j)
    (hr_cont : ContinuousOn r (Set.Icc 0 b)) :
    ContinuousOn (continuousBlendedProductivity r j J) (Set.Icc 0 b) :=
  Optimization.continuousOn_continuousBlendedAverage hr_cont hj J

/-- Global optimality of any stationary point for an antitone continuous profile on `[0, b]`. -/
theorem isMaxOn_continuousBlendedProductivity_of_stationary {r : ℝ → ℝ} {b j J pStar : ℝ}
    (hj : 0 < j) (hr_cont : ContinuousOn r (Set.Icc 0 b))
    (hr_anti : AntitoneOn r (Set.Icc 0 b)) (hpStar : pStar ∈ Set.Icc 0 b)
    (hstat : r pStar = continuousBlendedProductivity r j J pStar) :
    IsMaxOn (continuousBlendedProductivity r j J) (Set.Icc 0 b) pStar :=
  Optimization.isMaxOn_continuousBlendedAverage_of_stationary hr_cont hr_anti hj hpStar hstat

/-- Strict suboptimality away from a stationary point for strictly antitone `r` on `[0, b]`. -/
theorem strict_lt_continuousBlendedProductivity_of_stationary {r : ℝ → ℝ} {b j J pStar p : ℝ}
    (hr_cont : ContinuousOn r (Set.Icc 0 b)) (hr_strict : StrictAntiOn r (Set.Icc 0 b))
    (hj : 0 < j) (hpStar : pStar ∈ Set.Icc 0 b)
    (hstat : r pStar = continuousBlendedProductivity r j J pStar)
    (hp : p ∈ Set.Icc 0 b) (hne : p ≠ pStar) :
    continuousBlendedProductivity r j J p < continuousBlendedProductivity r j J pStar :=
  Optimization.strict_lt_continuousBlendedAverage_of_stationary hr_cont hr_strict hj hpStar hstat
    hp hne

/-- IVT existence of a stationary global maximizer on `[0, b]`. -/
theorem exists_stationary_max_continuousBlendedProductivity {r : ℝ → ℝ} {b j J : ℝ} (hb : 0 ≤ b)
    (hj : 0 < j) (hr_cont : ContinuousOn r (Set.Icc 0 b))
    (hr_anti : AntitoneOn r (Set.Icc 0 b)) (h0 : J / j ≤ r 0)
    (hb_end : r b ≤ continuousBlendedProductivity r j J b) :
    ∃ pStar ∈ Set.Icc 0 b,
      r pStar = continuousBlendedProductivity r j J pStar ∧
        IsMaxOn (continuousBlendedProductivity r j J) (Set.Icc 0 b) pStar :=
  Optimization.exists_stationary_max_continuousBlendedAverage hb hr_cont hr_anti hj h0 hb_end

/-! ### Concrete Non-Degenerate Continuous Benchmark Witness & Eq. (11) Counterexample -/

private lemma integral_linear_profile (p : ℝ) :
    (∫ x in (0 : ℝ)..p, (100 - 10 * x)) = 100 * p - 5 * p ^ 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) p,
      HasDerivAt (fun t : ℝ ↦ 100 * t - 5 * t ^ 2) (100 - 10 * x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ 100 * t) 100 x := by
      simpa using (hasDerivAt_id x).const_mul (100 : ℝ)
    exact h1.sub (((hasDerivAt_pow 2 x).const_mul (5 : ℝ)).congr_deriv (by ring))
  have hint : IntervalIntegrable (fun x : ℝ ↦ 100 - 10 * x) MeasureTheory.volume 0 p :=
    (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 p
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

/-- Closed-form evaluation of `continuousBlendedProductivity (fun x ↦ 100 - 10 * x) 3 60 p`. -/
theorem continuousBlendedProductivity_linear_profile (p : ℝ) :
    continuousBlendedProductivity (fun x : ℝ ↦ 100 - 10 * x) 3 60 p =
      (100 * p - 5 * p ^ 2 + 60) / (p + 3) := by
  rw [continuousBlendedProductivity_def, integral_linear_profile]

/-- Counterexample to the extra factor `j` in literal continuous Eq. (11) and the Appendix. -/
theorem eq11_extra_factor_counterexample :
    let r : ℝ → ℝ := fun x ↦ 100 - 10 * x
    continuousBlendedProductivity r 3 60 1 = 155 / 4 ∧
      literalEq11Productivity r 3 60 1 = 275 / 4 ∧
      literalEq11Productivity r 3 60 1 ≠ continuousBlendedProductivity r 3 60 1 := by
  dsimp only
  have hcont : continuousBlendedProductivity (fun x : ℝ ↦ 100 - 10 * x) 3 60 1 = 155 / 4 := by
    rw [continuousBlendedProductivity_linear_profile]; norm_num
  have hlit : literalEq11Productivity (fun x : ℝ ↦ 100 - 10 * x) 3 60 1 = 275 / 4 := by
    rw [literalEq11Productivity_def, integral_linear_profile]; norm_num
  refine ⟨hcont, hlit, ?_⟩
  rw [hlit, hcont]; norm_num

/-- Joint non-vacuity and closed-form optimizer `pStar = √57 - 3` for `r(x) = 100 - 10 * x` on
`[0, 9]` with `j = 3` and `J = 60`. -/
theorem linear_profile_stationary_max_witness :
    let r : ℝ → ℝ := fun x ↦ 100 - 10 * x
    let pStar : ℝ := Real.sqrt 57 - 3
    ContinuousOn r (Set.Icc 0 9) ∧ AntitoneOn r (Set.Icc 0 9) ∧
      (60 : ℝ) / 3 ≤ r 0 ∧ r 9 ≤ continuousBlendedProductivity r 3 60 9 ∧
      pStar ∈ Set.Ioo 4 5 ∧ pStar ∈ Set.Icc 0 9 ∧
      r pStar = continuousBlendedProductivity r 3 60 pStar ∧
      deriv (continuousBlendedProductivity r 3 60) pStar = 0 ∧
      IsMaxOn (continuousBlendedProductivity r 3 60) (Set.Icc 0 9) pStar ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 9, p ≠ pStar →
        continuousBlendedProductivity r 3 60 p <
          continuousBlendedProductivity r 3 60 pStar) := by
  dsimp only
  have hr_cont_global : Continuous (fun x : ℝ ↦ 100 - 10 * x) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hr_cont := hr_cont_global.continuousOn (s := Set.Icc 0 9)
  have hr_strict : StrictAntiOn (fun x : ℝ ↦ 100 - 10 * x) (Set.Icc 0 9) := by
    intro x _ y _ hxy; dsimp only; linarith
  have h0 : (60 : ℝ) / 3 ≤ 100 - 10 * (0 : ℝ) := by norm_num
  have hb_end : 100 - 10 * (9 : ℝ) ≤
      continuousBlendedProductivity (fun x : ℝ ↦ 100 - 10 * x) 3 60 9 := by
    rw [continuousBlendedProductivity_linear_profile]; norm_num
  have hgt7 : (7 : ℝ) < Real.sqrt 57 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt8 : Real.sqrt 57 < 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp_Ioo : Real.sqrt 57 - 3 ∈ Set.Ioo (4 : ℝ) 5 := ⟨by linarith, by linarith⟩
  have hnum_eq : (3 : ℝ) ^ 2 + 2 * (100 * 3 - 60) / 10 = 57 := by norm_num
  have hb_cf : Real.sqrt ((3 : ℝ) ^ 2 + 2 * (100 * 3 - 60) / 10) - 3 ≤ 9 := by
    rw [hnum_eq]; linarith
  have hcf := Optimization.linear_blendedAverage_stationary_closed_form (a := 100) (c := 10)
    (m := 3) (W := 60) (b := 9) (by norm_num) (by norm_num) (by norm_num) hb_cf
  rw [hnum_eq] at hcf
  obtain ⟨hp_Icc, hstat, hmax⟩ := hcf
  have hpj : (Real.sqrt 57 - 3) + 3 ≠ 0 := by linarith
  have hderiv0 := (deriv_continuousBlendedProductivity_eq_zero_iff hr_cont_global hpj).mpr hstat
  have hstrict :
      ∀ p ∈ Set.Icc (0 : ℝ) 9, p ≠ Real.sqrt 57 - 3 →
        continuousBlendedProductivity (fun x : ℝ ↦ 100 - 10 * x) 3 60 p <
          continuousBlendedProductivity (fun x : ℝ ↦ 100 - 10 * x) 3 60 (Real.sqrt 57 - 3) :=
    fun p hp hp_ne ↦ strict_lt_continuousBlendedProductivity_of_stationary hr_cont hr_strict
      (by norm_num) hp_Icc hstat hp hp_ne
  exact ⟨hr_cont, hr_strict.antitoneOn, h0, hb_end, hp_Ioo, hp_Icc, hstat, hderiv0, hmax, hstrict⟩

end Papers.arxiv_2106_02917

end
