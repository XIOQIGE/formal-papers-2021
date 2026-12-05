module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Kn\"odel walks in a
   B\"ohm-Hornik environment", arXiv:2111.02181, https://arxiv.org/abs/2111.02181. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02181.DoubleStepSubst
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Binomial
import PaperLib.Combinatorics.Analytic.AlgebraicSingularity
import PaperLib.Combinatorics.Analytic.SingularityTransfer
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Knödel Walks in a Böhm–Hornik Environment: Asymptotics

This module formalizes Section 4 ("Asymptotics") of Helmut Prodinger's *Knödel walks in a
Böhm–Hornik environment* under standard Lean axioms.

We define the expected ending state index `expectedEndIndex α m` after `m` double steps (`2 * m`
single steps), its formal generating function `expectedEndGF`, and its real analytic generating
function `expectedEndEval`. We prove the derivative representation in terms of `F(u^2, z)` and
`u * G(u^2, z)` at `u = 1`, the closed rational form under the Joukowsky substitution `z = z(v)`,
the exact algebraic closed form in `z` (and its `α = 1 / 2` specialization), all local singular
equivalences as `z → 1⁻` and `v → 1⁻`, and the Flajolet–Odlyzko asymptotic
`expectedEndIndex α n ~ 4 * √(α * (1 - α)) * √(n / π)` for every `α ∈ (0, 1)`.

## Main declarations

* `stateIndex`, `expectedEndIndex`, `expectedEndGF`, `expectedEndEval`: the state index function,
  exact expected ending index after `2 * m` steps, and its formal and analytic generating functions.
* `expectedEndEval_eq_tsum`, `expectedEndEval_zSubst`, `expectedEndEval_eq_deriv`: exact series
  identity, rational closed form in `v`, and derivative evaluation at `u = 1`.
* `expectedEndRat0`, `expectedEndGrat`, `expectedEndEval_eq_closed_form`: exact algebraic
  decomposition of `expectedEndEval α z` in terms of `z` and `√(1 - (2 * α - 1)^2 * z)`.
* `r2Root_half`, `r2Smooth_half_expansion`, `expectedEndEval_half`,
  `expectedEndEval_half_isEquivalent`, `neg_one_pow_mul_choose_neg_three_halves_isEquivalent`,
  `expectedEndIndex_half_isEquivalent`: the symmetric `α = 1 / 2` analysis.
* `one_sub_r2Smooth_isEquivalent`, `expectedEndEval_zSubst_isEquivalent`,
  `expectedEndEval_isEquivalent`, `expectedEndIndex_isEquivalent`: local singular behavior and the
  general asymptotic theorem `expectedEndIndex α n ~ 4 * √(α * (1 - α)) * √(n / π)`.

## Source correspondence

* Expected ending index & bivariate derivative formula: Section 4,
  `main.tex`, lines 818–829.
* Symmetric specialization `α = β = 1 / 2` and binomial asymptotic: Section 4,
  `main.tex`, lines 830–836.
* General `α ∈ (0, 1)` singular equivalences and Flajolet–Odlyzko asymptotic: Section 4,
  `main.tex`, lines 837–848.
-/

public section

open Filter Topology Asymptotics
open scoped PowerSeries

namespace Papers.arxiv_2111_02181

/-! ### 1. Expected ending state index and its generating function -/

/-- Numerical state index in the Knödel–Böhm–Hornik graph (`i` on `.upper i` and `.lower i`,
and `0` on the origin-adjacent extra states `.extraP`, `.extraQ`). -/
def stateIndex : KbhState → ℕ
  | .upper i => i
  | .lower i => i
  | .extraP => 0
  | .extraQ => 0

/-- Explicit definition of `stateIndex`. -/
theorem stateIndex_def (s : KbhState) : stateIndex s =
    match s with
    | .upper i => i
    | .lower i => i
    | .extraP => 0
    | .extraQ => 0 := by rfl

@[simp] theorem stateIndex_upper (i : ℕ) : stateIndex (.upper i) = i := by rw [stateIndex_def]
@[simp] theorem stateIndex_lower (i : ℕ) : stateIndex (.lower i) = i := by rw [stateIndex_def]
@[simp] theorem stateIndex_extraP : stateIndex .extraP = 0 := by rw [stateIndex_def]
@[simp] theorem stateIndex_extraQ : stateIndex .extraQ = 0 := by rw [stateIndex_def]

section FormalExpectedEnd

variable {R : Type*} [CommRing R]

/-- Expected ending state index after `m` double steps (`2 * m` single steps):
`∑_{k ≤ m} (2k) * P(upper 2k at 2m) + ∑_{k < m} (2k + 1) * P(lower (2k + 1) at 2m)`
(`main.tex` line 821). -/
def expectedEndIndex (α : R) (m : ℕ) : R :=
  (∑ k ∈ Finset.range (m + 1), ((2 * k : ℕ) : R) * reachProb α (2 * m) (.upper (2 * k))) +
    (∑ k ∈ Finset.range m, ((2 * k + 1 : ℕ) : R) * reachProb α (2 * m) (.lower (2 * k + 1)))

/-- Explicit definition of `expectedEndIndex`. -/
theorem expectedEndIndex_def (α : R) (m : ℕ) : expectedEndIndex α m =
    (∑ k ∈ Finset.range (m + 1), ((2 * k : ℕ) : R) * reachProb α (2 * m) (.upper (2 * k))) +
      (∑ k ∈ Finset.range m, ((2 * k + 1 : ℕ) : R) * reachProb α (2 * m) (.lower (2 * k + 1))) :=
  by rfl

/-- At `m = 0`, the walk starts at `.upper 0` so `expectedEndIndex α 0 = 0`. -/
@[simp] theorem expectedEndIndex_zero (α : R) : expectedEndIndex α 0 = 0 := by
  simp [expectedEndIndex_def]

/-- `expectedEndIndex α m` equals the expectation of `stateIndex` over `supportFinset (2 * m)`. -/
theorem expectedEndIndex_eq_sum_supportFinset (α : R) (m : ℕ) :
    expectedEndIndex α m =
      ∑ s ∈ supportFinset (2 * m), (stateIndex s : R) * reachProb α (2 * m) s := by
  rw [expectedEndIndex_def, supportFinset_def]
  have hdisj1 : Disjoint ({.extraP, .extraQ} : Finset KbhState)
      ((Finset.range (2 * m + 1)).image KbhState.upper) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hs1 hs2
    rcases hs1 with rfl | rfl <;> rcases hs2 with ⟨_, _, h⟩ <;> cases h
  have hdisj2 : Disjoint (({.extraP, .extraQ} : Finset KbhState) ∪
      ((Finset.range (2 * m + 1)).image KbhState.upper))
      ((Finset.range (2 * m + 1)).image KbhState.lower) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      at hs1 hs2
    rcases hs2 with ⟨_, _, rfl⟩
    rcases hs1 with (h | h) | ⟨_, _, h⟩ <;> cases h
  rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hextra : (∑ s ∈ ({.extraP, .extraQ} : Finset KbhState),
      (stateIndex s : R) * reachProb α (2 * m) s) = 0 := by
    rw [Finset.sum_pair (by intro h; cases h)]
    simp
  rw [hextra, zero_add]
  have hinjU : Function.Injective KbhState.upper := fun _ _ h ↦ KbhState.upper.inj h
  have hinjL : Function.Injective KbhState.lower := fun _ _ h ↦ KbhState.lower.inj h
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinjU h), Finset.sum_image (fun _ _ _ _ h ↦ hinjL h)]
  simp only [stateIndex_upper, stateIndex_lower]
  have hU : (∑ i ∈ Finset.range (2 * m + 1), (i : R) * reachProb α (2 * m) (.upper i)) =
      ∑ k ∈ Finset.range (m + 1), ((2 * k : ℕ) : R) * reachProb α (2 * m) (.upper (2 * k)) := by
    have hsub : (Finset.range (m + 1)).image (fun k ↦ 2 * k) ⊆ Finset.range (2 * m + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    · intro i hi hni
      have hodd : i % 2 = 1 := by
        by_contra h
        have hev : i % 2 = 0 := by omega
        apply hni
        rw [Finset.mem_image]
        refine ⟨i / 2, Finset.mem_range.mpr ?_, by omega⟩
        rw [Finset.mem_range] at hi
        omega
      have hi_eq : i = 2 * (i / 2) + 1 := by omega
      rw [hi_eq, reachProb_even_upper_odd, mul_zero]
  have hL : (∑ i ∈ Finset.range (2 * m + 1), (i : R) * reachProb α (2 * m) (.lower i)) =
      ∑ k ∈ Finset.range m, ((2 * k + 1 : ℕ) : R) * reachProb α (2 * m) (.lower (2 * k + 1)) := by
    have hsub : (Finset.range m).image (fun k ↦ 2 * k + 1) ⊆ Finset.range (2 * m + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    · intro i hi hni
      have hev : i % 2 = 0 := by
        by_contra h
        have hodd : i % 2 = 1 := by omega
        apply hni
        rw [Finset.mem_image]
        refine ⟨i / 2, Finset.mem_range.mpr ?_, by omega⟩
        rw [Finset.mem_range] at hi
        omega
      have hi_eq : i = 2 * (i / 2) := by omega
      rw [hi_eq, reachProb_even_lower_even, mul_zero]
  rw [hU, hL]

/-- Formal generating function of `expectedEndIndex α m` in `R⟦X⟧`. -/
def expectedEndGF (α : R) : R⟦X⟧ := PowerSeries.mk (expectedEndIndex α)

/-- Explicit definition of `expectedEndGF`. -/
theorem expectedEndGF_def (α : R) : expectedEndGF α = PowerSeries.mk (expectedEndIndex α) := by rfl

/-- `m`-th coefficient of `expectedEndGF α` is `expectedEndIndex α m`. -/
@[simp] theorem coeff_expectedEndGF (α : R) (m : ℕ) :
    PowerSeries.coeff m (expectedEndGF α) = expectedEndIndex α m := by
  simp [expectedEndGF_def]

end FormalExpectedEnd

/-- For `α ∈ [0, 1]`, `expectedEndIndex α m` is nonnegative. -/
theorem expectedEndIndex_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (m : ℕ) :
    0 ≤ expectedEndIndex α m := by
  rw [expectedEndIndex_eq_sum_supportFinset]
  exact Finset.sum_nonneg fun s _ ↦
    mul_nonneg (Nat.cast_nonneg _) (reachProb_nonneg hα0 hα1 (2 * m) s)

/-- For `α ∈ [0, 1]`, `expectedEndIndex α m ≤ 2 * m`. -/
theorem expectedEndIndex_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (m : ℕ) :
    expectedEndIndex α m ≤ 2 * (m : ℝ) := by
  rw [expectedEndIndex_eq_sum_supportFinset]
  have hle : (∑ s ∈ supportFinset (2 * m), (stateIndex s : ℝ) * reachProb α (2 * m) s) ≤
      ∑ s ∈ supportFinset (2 * m), (2 * (m : ℝ)) * reachProb α (2 * m) s := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (reachProb_nonneg hα0 hα1 (2 * m) s)
    rw [mem_supportFinset] at hs
    rcases s with i | i | _ | _ <;> simp only [stateIndex_upper, stateIndex_lower,
      stateIndex_extraP, stateIndex_extraQ, Nat.cast_zero]
    · exact_mod_cast hs
    · exact_mod_cast hs
    · positivity
    · positivity
  rw [← Finset.mul_sum, sum_supportFinset_reachProb, mul_one] at hle
  exact hle

/-- Real analytic generating function `∑' m, expectedEndIndex α m * z ^ m`. -/
noncomputable def expectedEndEval (α z : ℝ) : ℝ :=
  ∑' m : ℕ, expectedEndIndex α m * z ^ m

/-- Explicit definition of `expectedEndEval`. -/
theorem expectedEndEval_def (α z : ℝ) :
    expectedEndEval α z = ∑' m : ℕ, expectedEndIndex α m * z ^ m := by rfl

/-- At `z = 0`, `expectedEndEval α 0 = 0`. -/
@[simp] theorem expectedEndEval_zero (α : ℝ) : expectedEndEval α 0 = 0 := by
  rw [expectedEndEval_def, tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

/-- Summability of `expectedEndIndex α m * z ^ m` for `α ∈ [0, 1]` and `|z| < 1`. -/
theorem summable_expectedEndEval {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    Summable (fun m : ℕ ↦ expectedEndIndex α m * z ^ m) := by
  have hz_norm : ‖|z|‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  have hdom : Summable (fun m : ℕ ↦ 2 * ((m : ℝ) * |z| ^ m)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hz_norm).summable.mul_left 2
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (expectedEndIndex_nonneg hα0 hα1 m)]
  have hle := expectedEndIndex_le hα0 hα1 m
  nlinarith [pow_nonneg (abs_nonneg z) m]

/-- `expectedEndIndex α m` written as infinite `tsum`s over `k : ℕ`. -/
theorem expectedEndIndex_eq_tsum (α : ℝ) (m : ℕ) :
    expectedEndIndex α m =
      (∑' k : ℕ, (2 * k : ℝ) * reachProb α (2 * m) (.upper (2 * k))) +
        (∑' k : ℕ, (2 * k + 1 : ℝ) * reachProb α (2 * m) (.lower (2 * k + 1))) := by
  rw [expectedEndIndex_def]
  congr 1
  · rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [reachProb_upper_eq_zero_of_lt α (by omega), mul_zero]
  · rw [tsum_eq_sum (s := Finset.range m)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [reachProb_lower_eq_zero_of_lt α (by omega), mul_zero]

/-- Series identity (`main.tex` line 821):
`expectedEndEval α z` equals `∑' k, (2 * k) * evenUpperEval α z k` plus
`∑' k, (2 * k + 1) * evenLowerEval α z k` for `α ∈ [0, 1]` and `|z| < 1`. -/
theorem expectedEndEval_eq_tsum {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    expectedEndEval α z =
      (∑' k : ℕ, (2 * k : ℝ) * evenUpperEval α z k) +
        (∑' k : ℕ, (2 * k + 1 : ℝ) * evenLowerEval α z k) := by
  have hz_norm : ‖|z|‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  have hdom_m : Summable (fun m : ℕ ↦ 2 * ((m : ℝ) * |z| ^ m)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hz_norm).summable.mul_left 2
  have hU_abs : Summable (fun p : ℕ × ℕ ↦
      |(2 * (p.2 : ℝ)) * reachProb α (2 * p.1) (.upper (2 * p.2)) * z ^ p.1|) := by
    rw [summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)]
    refine ⟨fun m ↦ ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [reachProb_upper_eq_zero_of_lt α (by omega), mul_zero, zero_mul, abs_zero]
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
        hdom_m
      rw [tsum_eq_sum (s := Finset.range (m + 1))]
      · have hle : (∑ k ∈ Finset.range (m + 1),
            |(2 * (k : ℝ)) * reachProb α (2 * m) (.upper (2 * k)) * z ^ m|) ≤
            expectedEndIndex α m * |z| ^ m := by
          have h1 : (∑ k ∈ Finset.range (m + 1),
              |(2 * (k : ℝ)) * reachProb α (2 * m) (.upper (2 * k)) * z ^ m|) =
              (∑ k ∈ Finset.range (m + 1),
                ((2 * k : ℕ) : ℝ) * reachProb α (2 * m) (.upper (2 * k))) * |z| ^ m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity),
              abs_of_nonneg (reachProb_nonneg hα0 hα1 (2 * m) (.upper (2 * k)))]
            push_cast; ring
          rw [h1, expectedEndIndex_def]
          have hL_nn : 0 ≤ ∑ k ∈ Finset.range m,
              ((2 * k + 1 : ℕ) : ℝ) * reachProb α (2 * m) (.lower (2 * k + 1)) :=
            Finset.sum_nonneg fun k _ ↦
              mul_nonneg (Nat.cast_nonneg _) (reachProb_nonneg hα0 hα1 (2 * m) (.lower (2 * k + 1)))
          nlinarith [pow_nonneg (abs_nonneg z) m]
        have hle2 := expectedEndIndex_le hα0 hα1 m
        nlinarith [pow_nonneg (abs_nonneg z) m]
      · intro k hk
        rw [Finset.mem_range, not_lt] at hk
        rw [reachProb_upper_eq_zero_of_lt α (by omega), mul_zero, zero_mul, abs_zero]
  have hL_abs : Summable (fun p : ℕ × ℕ ↦
      |(2 * (p.2 : ℝ) + 1) * reachProb α (2 * p.1) (.lower (2 * p.2 + 1)) * z ^ p.1|) := by
    rw [summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)]
    refine ⟨fun m ↦ ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := Finset.range m) fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [reachProb_lower_eq_zero_of_lt α (by omega), mul_zero, zero_mul, abs_zero]
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
        hdom_m
      rw [tsum_eq_sum (s := Finset.range m)]
      · have hle : (∑ k ∈ Finset.range m,
            |(2 * (k : ℝ) + 1) * reachProb α (2 * m) (.lower (2 * k + 1)) * z ^ m|) ≤
            expectedEndIndex α m * |z| ^ m := by
          have h1 : (∑ k ∈ Finset.range m,
              |(2 * (k : ℝ) + 1) * reachProb α (2 * m) (.lower (2 * k + 1)) * z ^ m|) =
              (∑ k ∈ Finset.range m,
                ((2 * k + 1 : ℕ) : ℝ) * reachProb α (2 * m) (.lower (2 * k + 1))) * |z| ^ m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity),
              abs_of_nonneg (reachProb_nonneg hα0 hα1 (2 * m) (.lower (2 * k + 1)))]
            push_cast; ring
          rw [h1, expectedEndIndex_def]
          have hU_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
              ((2 * k : ℕ) : ℝ) * reachProb α (2 * m) (.upper (2 * k)) :=
            Finset.sum_nonneg fun k _ ↦
              mul_nonneg (Nat.cast_nonneg _) (reachProb_nonneg hα0 hα1 (2 * m) (.upper (2 * k)))
          nlinarith [pow_nonneg (abs_nonneg z) m]
        have hle2 := expectedEndIndex_le hα0 hα1 m
        nlinarith [pow_nonneg (abs_nonneg z) m]
      · intro k hk
        rw [Finset.mem_range, not_lt] at hk
        rw [reachProb_lower_eq_zero_of_lt α (by omega), mul_zero, zero_mul, abs_zero]
  have hU_prod : Summable (fun p : ℕ × ℕ ↦
      (2 * (p.2 : ℝ)) * reachProb α (2 * p.1) (.upper (2 * p.2)) * z ^ p.1) :=
    hU_abs.of_abs
  have hL_prod : Summable (fun p : ℕ × ℕ ↦
      (2 * (p.2 : ℝ) + 1) * reachProb α (2 * p.1) (.lower (2 * p.2 + 1)) * z ^ p.1) :=
    hL_abs.of_abs
  have hU_sum : Summable (fun m : ℕ ↦
      (∑' k : ℕ, (2 * (k : ℝ)) * reachProb α (2 * m) (.upper (2 * k))) * z ^ m) := by
    refine Summable.of_norm_bounded hdom_m fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, tsum_eq_sum (s := Finset.range (m + 1))]
    · have hnn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
          (2 * (k : ℝ)) * reachProb α (2 * m) (.upper (2 * k)) :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (by positivity) (reachProb_nonneg hα0 hα1 (2 * m) (.upper (2 * k)))
      rw [abs_of_nonneg hnn]
      have hle1 : (∑ k ∈ Finset.range (m + 1),
          (2 * (k : ℝ)) * reachProb α (2 * m) (.upper (2 * k))) ≤ expectedEndIndex α m := by
        rw [expectedEndIndex_def]
        have h1 : (∑ k ∈ Finset.range (m + 1),
            (2 * (k : ℝ)) * reachProb α (2 * m) (.upper (2 * k))) =
            ∑ k ∈ Finset.range (m + 1),
              ((2 * k : ℕ) : ℝ) * reachProb α (2 * m) (.upper (2 * k)) :=
          Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
        have hL_nn : 0 ≤ ∑ k ∈ Finset.range m,
            ((2 * k + 1 : ℕ) : ℝ) * reachProb α (2 * m) (.lower (2 * k + 1)) :=
          Finset.sum_nonneg fun k _ ↦
            mul_nonneg (Nat.cast_nonneg _) (reachProb_nonneg hα0 hα1 (2 * m) (.lower (2 * k + 1)))
        linarith
      have hle2 := expectedEndIndex_le hα0 hα1 m
      nlinarith [pow_nonneg (abs_nonneg z) m]
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [reachProb_upper_eq_zero_of_lt α (by omega), mul_zero]
  have hL_sum : Summable (fun m : ℕ ↦
      (∑' k : ℕ, (2 * (k : ℝ) + 1) * reachProb α (2 * m) (.lower (2 * k + 1))) * z ^ m) := by
    refine Summable.of_norm_bounded hdom_m fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, tsum_eq_sum (s := Finset.range m)]
    · have hnn : 0 ≤ ∑ k ∈ Finset.range m,
          (2 * (k : ℝ) + 1) * reachProb α (2 * m) (.lower (2 * k + 1)) :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (by positivity) (reachProb_nonneg hα0 hα1 (2 * m) (.lower (2 * k + 1)))
      rw [abs_of_nonneg hnn]
      have hle1 : (∑ k ∈ Finset.range m,
          (2 * (k : ℝ) + 1) * reachProb α (2 * m) (.lower (2 * k + 1))) ≤ expectedEndIndex α m := by
        rw [expectedEndIndex_def]
        have h1 : (∑ k ∈ Finset.range m,
            (2 * (k : ℝ) + 1) * reachProb α (2 * m) (.lower (2 * k + 1))) =
            ∑ k ∈ Finset.range m,
              ((2 * k + 1 : ℕ) : ℝ) * reachProb α (2 * m) (.lower (2 * k + 1)) :=
          Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
        have hU_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
            ((2 * k : ℕ) : ℝ) * reachProb α (2 * m) (.upper (2 * k)) :=
          Finset.sum_nonneg fun k _ ↦
            mul_nonneg (Nat.cast_nonneg _) (reachProb_nonneg hα0 hα1 (2 * m) (.upper (2 * k)))
        linarith
      have hle2 := expectedEndIndex_le hα0 hα1 m
      nlinarith [pow_nonneg (abs_nonneg z) m]
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [reachProb_lower_eq_zero_of_lt α (by omega), mul_zero]
  rw [expectedEndEval_def]
  have hsplit : (∑' m : ℕ, expectedEndIndex α m * z ^ m) =
      (∑' m : ℕ, (∑' k : ℕ, (2 * (k : ℝ)) * reachProb α (2 * m) (.upper (2 * k))) * z ^ m) +
        (∑' m : ℕ, (∑' k : ℕ, (2 * (k : ℝ) + 1) * reachProb α (2 * m) (.lower (2 * k + 1))) *
          z ^ m) := by
    rw [← Summable.tsum_add hU_sum hL_sum]
    refine tsum_congr fun m ↦ ?_
    rw [expectedEndIndex_eq_tsum, add_mul]
  rw [hsplit]
  congr 1
  · calc
      (∑' m : ℕ, (∑' k : ℕ, (2 * (k : ℝ)) * reachProb α (2 * m) (.upper (2 * k))) * z ^ m)
        = ∑' m : ℕ, ∑' k : ℕ, (2 * (k : ℝ)) * reachProb α (2 * m) (.upper (2 * k)) * z ^ m :=
          tsum_congr fun m ↦ tsum_mul_right.symm
      _ = ∑' k : ℕ, ∑' m : ℕ, (2 * (k : ℝ)) * reachProb α (2 * m) (.upper (2 * k)) * z ^ m :=
          (Summable.tsum_comm hU_prod).symm
      _ = ∑' k : ℕ, (2 * (k : ℝ)) * evenUpperEval α z k := by
          refine tsum_congr fun k ↦ ?_
          rw [evenUpperEval_def, ← tsum_mul_left]
          exact tsum_congr fun m ↦ by ring
  · calc
      (∑' m : ℕ, (∑' k : ℕ, (2 * (k : ℝ) + 1) * reachProb α (2 * m) (.lower (2 * k + 1))) *
          z ^ m)
        = ∑' m : ℕ, ∑' k : ℕ,
            (2 * (k : ℝ) + 1) * reachProb α (2 * m) (.lower (2 * k + 1)) * z ^ m :=
          tsum_congr fun m ↦ tsum_mul_right.symm
      _ = ∑' k : ℕ, ∑' m : ℕ,
            (2 * (k : ℝ) + 1) * reachProb α (2 * m) (.lower (2 * k + 1)) * z ^ m :=
          (Summable.tsum_comm hL_prod).symm
      _ = ∑' k : ℕ, (2 * (k : ℝ) + 1) * evenLowerEval α z k := by
          refine tsum_congr fun k ↦ ?_
          rw [evenLowerEval_def, ← tsum_mul_left]
          exact tsum_congr fun m ↦ by ring

/-! ### 2. Rational closed form in `v` and bivariate derivative identity -/

/-- Inverse relation `zSubst α (r2Smooth α z) = z` for `0 < α < 1` and `|z| < 1`, together with
`0 ≤ r2Smooth α z` when `0 ≤ z < 1`. -/
theorem zSubst_r2Smooth {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1) :
    zSubst α (r2Smooth α z) = z := by
  by_cases hz0 : z = 0
  · subst hz0; simp [zSubst_zero]
  · rw [r2Smooth_eq_r2Root hα0 hα1 hz hz0]
    have hq : z * α * (1 - α) * r2Root α z ^ 2 - (1 - z * (α ^ 2 + (1 - α) ^ 2)) * r2Root α z +
        z * α * (1 - α) = 0 := by
      have h0 := evenDenom_r2Root hα0 hα1 hz hz0
      rw [evenDenom_def] at h0
      have hneQ : -1 + z * α ^ 2 ≠ 0 := by
        have := one_sub_mul_sq_ne_zero hα0.le hα1.le hz; intro h; exact this (by linarith)
      have hfac : evenDenom α z (r2Root α z) = (-1 + z * α ^ 2) *
          (z * α * (1 - α) * r2Root α z ^ 2 - (1 - z * (α ^ 2 + (1 - α) ^ 2)) * r2Root α z +
            z * α * (1 - α)) := by rw [evenDenom_def]; ring
      rw [evenDenom_def] at hfac
      exact (mul_eq_zero.mp (hfac.symm.trans h0)).resolve_left hneQ
    have hprod : z * ((α + r2Root α z * (1 - α)) * ((1 - α) + r2Root α z * α)) = r2Root α z := by
      linarith
    have hr2_ne : r2Root α z ≠ 0 := by
      rw [← abs_pos]; exact (zero_lt_abs_r2Root_lt_one hα0 hα1 hz hz0).1
    have hden_ne : (α + r2Root α z * (1 - α)) * ((1 - α) + r2Root α z * α) ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hprod; exact hr2_ne hprod.symm
    rw [zSubst_def, div_eq_iff hden_ne]
    linarith

/-- For `0 < α < 1` and `0 ≤ z < 1`, `0 ≤ r2Smooth α z`. -/
theorem r2Smooth_nonneg {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ r2Smooth α z := by
  rw [r2Smooth_def]
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have hlin : 0 < 1 - z * α ^ 2 - z * (1 - α) ^ 2 := by
    have hsq : α ^ 2 + (1 - α) ^ 2 < 1 := by nlinarith
    nlinarith
  exact div_nonneg (by positivity) (add_nonneg hlin.le (Real.sqrt_nonneg _))

/-- Closed rational form for `expectedEndEval α (zSubst α v)` (`main.tex` lines 826–828). -/
theorem expectedEndEval_zSubst {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    expectedEndEval α (zSubst α v) =
      v * (v * α + (1 - α)) *
          (3 * v ^ 2 * (1 - α) + 3 * α + 3 * v * (1 - α) + v * α + α * v ^ 2 + α * v ^ 3) /
        (α * (1 - α) * (1 - v) ^ 3 * (1 + v + v ^ 2)) := by
  obtain ⟨_, hz0, hz1⟩ := zSubst_nonneg_and_lt_one hα0 hα1 hv0 hv1
  have hz : |zSubst α v| < 1 := by rw [abs_of_nonneg hz0]; exact hz1
  rw [expectedEndEval_eq_tsum hα0.le hα1.le hz]
  have hv_norm : ‖v‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hv0]; exact hv1
  have hgeom := hasSum_geometric_of_lt_one hv0 hv1
  have hlin := hasSum_coe_mul_geometric_of_norm_lt_one hv_norm
  set cU : ℝ := (α + v * (1 - α)) * (v * α + (1 - α)) /
    ((1 - α) * α * (1 - v) * (v ^ 2 + v + 1)) +
    v ^ 2 * (v * α + (1 - α)) / (α * (1 - v) * (v ^ 2 + v + 1))
  set cL : ℝ := v * (α + α * v ^ 2 + v * (1 - α)) * (v * α + (1 - α)) /
    ((1 - α) * α * (1 - v) * (v ^ 2 + v + 1))
  have hsumU : (∑' k : ℕ, (2 * (k : ℝ)) * evenUpperEval α (zSubst α v) k) =
      2 * cU * (v / (1 - v) ^ 2) := by
    have hcongr : (fun k : ℕ ↦ (2 * (k : ℝ)) * evenUpperEval α (zSubst α v) k) =
        fun k : ℕ ↦ (2 * cU) * ((k : ℝ) * v ^ k) := by
      ext k
      rcases k with _ | k'
      · simp
      · rw [evenUpperEval_zSubst_of_pos hα0 hα1 hv0 hv1 (Nat.succ_pos k')]
        have hp : v ^ (k' + 1 + 2) = v ^ (k' + 1) * v ^ 2 := by rw [pow_add]
        rw [hp]
        dsimp [cU]
        ring
    rw [hcongr, tsum_mul_left, hlin.tsum_eq]
  have hsumL : (∑' k : ℕ, (2 * (k : ℝ) + 1) * evenLowerEval α (zSubst α v) k) =
      2 * cL * (v / (1 - v) ^ 2) + cL * (1 - v)⁻¹ := by
    have hcongr : (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * evenLowerEval α (zSubst α v) k) =
        fun k : ℕ ↦ (2 * cL) * ((k : ℝ) * v ^ k) + cL * v ^ k := by
      ext k
      rw [evenLowerEval_zSubst hα0 hα1 hv0 hv1 k, pow_succ']
      dsimp [cL]
      ring
    rw [hcongr, Summable.tsum_add (hlin.summable.mul_left _) (hgeom.summable.mul_left _),
      tsum_mul_left, tsum_mul_left, hlin.tsum_eq, hgeom.tsum_eq]
  rw [hsumU, hsumL]
  have h1a : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
  have h1v : 1 - v ≠ 0 := sub_ne_zero.mpr hv1.ne'
  have hv2 : v ^ 2 + v + 1 ≠ 0 := by nlinarith
  have hv2' : 1 + v + v ^ 2 ≠ 0 := by nlinarith
  dsimp [cU, cL]
  field_simp [hα0.ne', h1a, h1v, hv2, hv2']
  ring

/-- Bivariate derivative formula (`main.tex` line 825):
`expectedEndEval α z = deriv (fun u ↦ evenBivarF α z (u ^ 2) + u * evenBivarG α z (u ^ 2)) 1`
for `0 < α < 1` and `0 ≤ z < 1`. -/
theorem expectedEndEval_eq_deriv {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    expectedEndEval α z =
      deriv (fun u : ℝ ↦ evenBivarF α z (u ^ 2) + u * evenBivarG α z (u ^ 2)) 1 := by
  have hz : |z| < 1 := by rw [abs_of_nonneg hz0]; exact hz1
  set v : ℝ := r2Smooth α z
  have hv0 : 0 ≤ v := r2Smooth_nonneg hα0 hα1 hz0 hz1
  have hv1 : v < 1 := (abs_lt.mp (abs_r2Smooth_lt_one hα0 hα1 hz)).2
  have hzv : zSubst α v = z := zSubst_r2Smooth hα0 hα1 hz
  rw [← hzv, expectedEndEval_zSubst hα0 hα1 hv0 hv1]
  have h1a : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
  have h1v : 1 - v ≠ 0 := sub_ne_zero.mpr hv1.ne'
  have hv2 : v ^ 2 + v + 1 ≠ 0 := by nlinarith
  have hv2' : 1 + v + v ^ 2 ≠ 0 := by nlinarith
  set P : ℝ := (1 - α) * α * (1 - v) * (v ^ 2 + v + 1)
  have hP : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h1a hα0.ne') h1v) hv2
  let g : ℝ → ℝ := fun u ↦
    ((u ^ 2 * v ^ 3 * (1 - α) + α + v * (1 - α)) * (v * α + (1 - α)) +
      u * (v * (α + α * v ^ 2 + v * (1 - α)) * (v * α + (1 - α)))) /
      (P * (1 - u ^ 2 * v))
  have hev : (fun u : ℝ ↦ evenBivarF α (zSubst α v) (u ^ 2) + u * evenBivarG α (zSubst α v) (u ^ 2))
      =ᶠ[𝓝 1] g := by
    have hcont : Continuous (fun u : ℝ ↦ |u ^ 2 * v|) := by fun_prop
    have hlt1 : |(1 : ℝ) ^ 2 * v| < 1 := by simpa [abs_of_nonneg hv0] using hv1
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hlt1] with u hu
    rw [evenBivarF_zSubst hα0 hα1 hv0 hv1 hu, evenBivarG_zSubst hα0 hα1 hv0 hv1 hu]
    have h1uv : 1 - u ^ 2 * v ≠ 0 := by linarith [abs_lt.mp hu]
    dsimp [g, P]
    field_simp [hα0.ne', h1a, h1v, hv2, h1uv]
  rw [hev.deriv_eq]
  have hnum : HasDerivAt
      (fun u : ℝ ↦
        (u ^ 2 * v ^ 3 * (1 - α) + α + v * (1 - α)) * (v * α + (1 - α)) +
          u * (v * (α + α * v ^ 2 + v * (1 - α)) * (v * α + (1 - α))))
      (((2 * (1 : ℝ) ^ (2 - 1) * v ^ 3 * (1 - α)) * (v * α + (1 - α))) +
        1 * (v * (α + α * v ^ 2 + v * (1 - α)) * (v * α + (1 - α)))) 1 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * (1 : ℝ) ^ (2 - 1)) 1 := hasDerivAt_pow 2 1
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 * v ^ 3 * (1 - α) + α + v * (1 - α))
        (2 * (1 : ℝ) ^ (2 - 1) * v ^ 3 * (1 - α)) 1 :=
      (((h1.mul_const (v ^ 3)).mul_const (1 - α)).add_const α).add_const (v * (1 - α))
    exact (h2.mul_const (v * α + (1 - α))).add
      ((hasDerivAt_id 1).mul_const (v * (α + α * v ^ 2 + v * (1 - α)) * (v * α + (1 - α))))
  have hden : HasDerivAt (fun u : ℝ ↦ P * (1 - u ^ 2 * v))
      (P * (0 - 2 * (1 : ℝ) ^ (2 - 1) * v)) 1 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * (1 : ℝ) ^ (2 - 1)) 1 := hasDerivAt_pow 2 1
    exact ((hasDerivAt_const 1 (1 : ℝ)).sub (h1.mul_const v)).const_mul P
  have hden_ne : P * (1 - (1 : ℝ) ^ 2 * v) ≠ 0 := by
    simpa [one_pow, one_mul] using mul_ne_zero hP h1v
  have hg : HasDerivAt g _ 1 := hnum.div hden hden_ne
  rw [hg.deriv]
  dsimp [P]
  field_simp [hα0.ne', h1a, h1v, hv2, hv2']
  ring

/-! ### 3. Exact algebraic closed form in `z` and symmetric `α = 1 / 2` specialization -/

/-- Rational part `R₀(α, z)` of `expectedEndEval α z`. -/
noncomputable def expectedEndRat0 (α z : ℝ) : ℝ :=
  α * (6 * α ^ 3 * z ^ 2 - 7 * α ^ 2 * z ^ 2 - 5 * α ^ 2 * z + 2 * α * z ^ 2 + 4 * α * z - z + 1) /
    (2 * (α - 1) * (z - 1) * (3 * α ^ 2 * z - 3 * α * z + z - 1))

/-- Explicit definition of `expectedEndRat0`. -/
theorem expectedEndRat0_def (α z : ℝ) : expectedEndRat0 α z =
    α * (6 * α ^ 3 * z ^ 2 - 7 * α ^ 2 * z ^ 2 - 5 * α ^ 2 * z + 2 * α * z ^ 2 +
        4 * α * z - z + 1) /
      (2 * (α - 1) * (z - 1) * (3 * α ^ 2 * z - 3 * α * z + z - 1)) := by rfl

/-- Algebraic coefficient `G_rat(α, z)` multiplying `√(1 - (2 * α - 1)^2 * z) / (1 - z)^(3 / 2)`
in `expectedEndEval α z`. -/
noncomputable def expectedEndGrat (α z : ℝ) : ℝ :=
  α * (3 * α ^ 2 * z ^ 2 + 3 * α ^ 2 * z - 2 * α * z ^ 2 - 10 * α * z + 5 * z + 1) /
    (2 * (α - 1) * (3 * α ^ 2 * z - 3 * α * z + z - 1))

/-- Explicit definition of `expectedEndGrat`. -/
theorem expectedEndGrat_def (α z : ℝ) : expectedEndGrat α z =
    α * (3 * α ^ 2 * z ^ 2 + 3 * α ^ 2 * z - 2 * α * z ^ 2 - 10 * α * z + 5 * z + 1) /
      (2 * (α - 1) * (3 * α ^ 2 * z - 3 * α * z + z - 1)) := by rfl

/-- At `z = 1`, `expectedEndGrat α 1 = 1` for every `α ∈ (0, 1)`. -/
theorem expectedEndGrat_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    expectedEndGrat α 1 = 1 := by
  rw [expectedEndGrat_def]
  have h1a : α - 1 ≠ 0 := sub_ne_zero.mpr hα1.ne
  have hden : 3 * α ^ 2 * 1 - 3 * α * 1 + 1 - 1 ≠ 0 := by
    have : 3 * α ^ 2 * 1 - 3 * α * 1 + 1 - 1 = 3 * α * (α - 1) := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero (by norm_num) hα0.ne') h1a
  field_simp [h1a, hden]
  ring

private theorem pole_denom_zSubst_eq {α v : ℝ} (hden : (α + v * (1 - α)) * ((1 - α) + v * α) ≠ 0) :
    3 * α ^ 2 * zSubst α v - 3 * α * zSubst α v + zSubst α v - 1 =
      -(α * (1 - α) * (v ^ 2 + v + 1)) / ((α + v * (1 - α)) * ((1 - α) + v * α)) := by
  set D : ℝ := (α + v * (1 - α)) * ((1 - α) + v * α)
  rw [zSubst_def]
  change 3 * α ^ 2 * (v / D) - 3 * α * (v / D) + v / D - 1 = -(α * (1 - α) * (v ^ 2 + v + 1)) / D
  field_simp [hden]
  dsimp [D]
  ring

/-- Exact closed algebraic form of `expectedEndEval α z` in terms of `z` and `√(r2Radicand α z)`
for `0 < α < 1` and `0 ≤ z < 1`. -/
theorem expectedEndEval_eq_closed_form {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    expectedEndEval α z =
      expectedEndRat0 α z + expectedEndGrat α z * Real.sqrt (r2Radicand α z) / (1 - z) ^ 2 := by
  have hz : |z| < 1 := by rw [abs_of_nonneg hz0]; exact hz1
  set v : ℝ := r2Smooth α z
  have hv0 : 0 ≤ v := r2Smooth_nonneg hα0 hα1 hz0 hz1
  have hv1 : v < 1 := (abs_lt.mp (abs_r2Smooth_lt_one hα0 hα1 hz)).2
  have hzv : zSubst α v = z := zSubst_r2Smooth hα0 hα1 hz
  obtain ⟨hD_pos, _, _⟩ := zSubst_nonneg_and_lt_one hα0 hα1 hv0 hv1
  have h1a : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
  have ha1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1.ne
  have h1v : 1 - v ≠ 0 := sub_ne_zero.mpr hv1.ne'
  have hv2 : v ^ 2 + v + 1 ≠ 0 := by nlinarith
  have hv2' : 1 + v + v ^ 2 ≠ 0 := by nlinarith
  have hden_a : α + v * (1 - α) ≠ 0 := by positivity
  have hden_b : (1 - α) + v * α ≠ 0 := by positivity
  have hsqrt : Real.sqrt (r2Radicand α (zSubst α v)) =
      α * (1 - α) * (1 - v ^ 2) / ((α + v * (1 - α)) * ((1 - α) + v * α)) := by
    rw [r2Radicand_zSubst hD_pos.ne', Real.sqrt_sq]
    have h1v2 : 0 ≤ 1 - v ^ 2 := by nlinarith
    exact div_nonneg (mul_nonneg (mul_nonneg hα0.le (sub_nonneg.mpr hα1.le)) h1v2) hD_pos.le
  rw [← hzv, expectedEndEval_zSubst hα0 hα1 hv0 hv1, hsqrt, expectedEndRat0_def,
    expectedEndGrat_def, one_sub_zSubst hD_pos.ne', pole_denom_zSubst_eq hD_pos.ne']
  have hz_sub : zSubst α v - 1 =
      -(α * (1 - α) * (1 - v) ^ 2) / ((α + v * (1 - α)) * ((1 - α) + v * α)) := by
    rw [neg_div, ← one_sub_zSubst hD_pos.ne']; ring
  rw [hz_sub, zSubst_def]
  field_simp [hα0.ne', h1a, ha1, h1v, hv2, hv2', hden_a, hden_b]
  ring

/-- Symmetric specialization of `r2Root` at `α = 1 / 2` (`main.tex` line 832):
`r2Root (1 / 2) z = (-z + 2 - 2 * √(1 - z)) / z`. -/
theorem r2Root_half {z : ℝ} (hz0 : z ≠ 0) :
    r2Root (1 / 2) z = (-z + 2 - 2 * Real.sqrt (1 - z)) / z := by
  have hrad : r2Radicand (1 / 2) z = 1 - z := by rw [r2Radicand_eq]; ring
  rw [r2Root_def, hrad]
  field_simp [hz0]
  ring

/-- Local expansion of `r2Smooth (1 / 2) z = z / 4 + z^2 / 8 + O(z^3)` near `z = 0`
(`main.tex` line 832). -/
theorem r2Smooth_half_expansion :
    (fun z : ℝ ↦ r2Smooth (1 / 2) z - (z / 4 + z ^ 2 / 8)) =O[𝓝 (0 : ℝ)] (fun z : ℝ ↦ z ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
  have h1mz_pos : 0 < 1 - z := by linarith [abs_lt.mp hz]
  set s : ℝ := Real.sqrt (1 - z)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mz_pos
  have hsq : s ^ 2 = 1 - z := Real.sq_sqrt h1mz_pos.le
  have hs_le : s ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [abs_lt.mp hz]
  have hrad : r2Radicand (1 / 2) z = 1 - z := by rw [r2Radicand_eq]; ring
  have hden1 : 0 < 2 - z + 2 * s := by linarith [abs_lt.mp hz]
  have hden2 : 0 < (1 + s) ^ 2 := by positivity
  have hr2 : r2Smooth (1 / 2) z = z / (2 - z + 2 * s) := by
    rw [r2Smooth_def, hrad]
    have hden_eq : 1 - z * (1 / 2 : ℝ) ^ 2 - z * (1 - 1 / 2) ^ 2 + s = (2 - z + 2 * s) / 2 := by
      ring
    change 2 * z * (1 / 2) * (1 - 1 / 2) / (1 - z * (1 / 2) ^ 2 - z * (1 - 1 / 2) ^ 2 + s) =
      z / (2 - z + 2 * s)
    rw [hden_eq]
    field_simp [hden1.ne']
    ring
  have hdiff : r2Smooth (1 / 2) z - (z / 4 + z ^ 2 / 8) =
      z ^ 3 * (6 + 4 * s - z) / (8 * (2 - z + 2 * s) * (1 + s) ^ 2) := by
    rw [hr2]
    have hz_eq : z = 1 - s ^ 2 := by linarith [hsq]
    field_simp [hden1.ne', hden2.ne']
    rw [hz_eq]
    ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (show 0 < 8 * (2 - z + 2 * s) * (1 + s) ^ 2 by positivity)]
  have hnum_le : |6 + 4 * s - z| ≤ 15 := by
    rw [abs_of_nonneg (by linarith [abs_lt.mp hz])]
    linarith [abs_lt.mp hz]
  have hden_ge : 8 ≤ 8 * (2 - z + 2 * s) * (1 + s) ^ 2 := by
    have h1 : 1 ≤ 2 - z + 2 * s := by linarith [abs_lt.mp hz]
    have h2 : 1 ≤ (1 + s) ^ 2 := by nlinarith
    nlinarith
  rw [div_le_iff₀ (show 0 < 8 * (2 - z + 2 * s) * (1 + s) ^ 2 by positivity)]
  have hz3 : 0 ≤ |z ^ 3| := abs_nonneg _
  nlinarith

/-- Symmetric specialization of `expectedEndEval` at `α = 1 / 2` (`main.tex` line 834):
`expectedEndEval (1 / 2) z = (z - 1 + (1 + z) * √(1 - z)) / (2 * (1 - z)^2)`. -/
theorem expectedEndEval_half {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    expectedEndEval (1 / 2) z = (z - 1 + (1 + z) * Real.sqrt (1 - z)) / (2 * (1 - z) ^ 2) := by
  rw [expectedEndEval_eq_closed_form (by norm_num) (by norm_num) hz0 hz1,
    expectedEndRat0_def, expectedEndGrat_def]
  have hrad : r2Radicand (1 / 2) z = 1 - z := by rw [r2Radicand_eq]; ring
  rw [hrad]
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.ne'
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1.ne
  have hden_simp : 3 * (1 / 2 : ℝ) ^ 2 * z - 3 * (1 / 2 : ℝ) * z + z - 1 = (z - 4) / 4 := by ring
  rw [hden_simp]
  have hz4 : z - 4 ≠ 0 := by linarith
  field_simp [h1z, hz1', hz4]
  ring

/-- Local singular equivalence at `α = 1 / 2` (`main.tex` line 834):
`expectedEndEval (1 / 2) z ~ 1 / (1 - z)^(3 / 2)` as `z → 1⁻`. -/
theorem expectedEndEval_half_isEquivalent :
    expectedEndEval (1 / 2) ~[𝓝[<] (1 : ℝ)] (fun z : ℝ ↦ 1 / (1 - z) ^ (3 / 2 : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · change Tendsto (fun z : ℝ ↦ expectedEndEval (1 / 2) z / (1 / (1 - z) ^ (3 / 2 : ℝ)))
      (𝓝[<] 1) (𝓝 1)
    have hev : (fun z : ℝ ↦ expectedEndEval (1 / 2) z / (1 / (1 - z) ^ (3 / 2 : ℝ))) =ᶠ[𝓝[<] 1]
        fun z : ℝ ↦ (-Real.sqrt (1 - z) + (1 + z)) / 2 := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
      rw [expectedEndEval_half hz.1.le hz.2]
      have h1z : 0 < 1 - z := sub_pos.mpr hz.2
      have h32 : (1 - z) ^ (3 / 2 : ℝ) = (1 - z) * Real.sqrt (1 - z) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' h1z.le (by norm_num)]; norm_num
      have hsq : Real.sqrt (1 - z) * Real.sqrt (1 - z) = 1 - z := Real.mul_self_sqrt h1z.le
      rw [h32]
      have hs_ne : Real.sqrt (1 - z) ≠ 0 := (Real.sqrt_pos.mpr h1z).ne'
      field_simp [h1z.ne', hs_ne]
      nlinarith [hsq]
    rw [Filter.tendsto_congr' hev]
    have hlim : Tendsto (fun z : ℝ ↦ (-Real.sqrt (1 - z) + (1 + z)) / 2) (𝓝[<] 1)
        (𝓝 ((-Real.sqrt (1 - 1) + (1 + 1)) / 2)) :=
      ((Continuous.continuousAt (by fun_prop)).tendsto).mono_left nhdsWithin_le_nhds
    simpa using hlim
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
    have h1z : 0 < 1 - z := sub_pos.mpr hz.2
    exact div_ne_zero one_ne_zero (Real.rpow_pos_of_pos h1z _).ne'

/-- Binomial identity `(-1)^n * choose (-3/2) n = multichoose (3/2) n` (`main.tex` line 836). -/
theorem neg_one_pow_mul_choose_neg_three_halves (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-(3 / 2 : ℝ)) n = Ring.multichoose (3 / 2 : ℝ) n := by
  rw [Ring.choose_neg', Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow, zpow_natCast,
    ← mul_assoc, ← mul_pow]
  norm_num

/-- Binomial asymptotic `(-1)^n * choose (-3/2) n ~ 2 * √(n / π)` (`main.tex` line 836). -/
theorem neg_one_pow_mul_choose_neg_three_halves_isEquivalent :
    (fun n : ℕ ↦ (-1 : ℝ) ^ n * Ring.choose (-(3 / 2 : ℝ)) n) ~[atTop]
      (fun n : ℕ ↦ 2 * Real.sqrt ((n : ℝ) / Real.pi)) := by
  have hmc := Real.isEquivalent_multichoose (α := (3 / 2 : ℝ)) (fun k hk ↦ by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith)
  have hGamma : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  refine (hmc.congr_left (Eventually.of_forall fun n ↦
    (neg_one_pow_mul_choose_neg_three_halves n).symm)).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [hGamma, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sqrt_div (Nat.cast_nonneg n)]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

/-! ### 4. General `α ∈ (0, 1)` singular equivalences and Flajolet–Odlyzko asymptotic -/

/-- Local singular behavior of `1 - r2Smooth α z` as `z → 1⁻` (`main.tex` line 839):
`1 - r2Smooth α z ~ (1 / √(α * (1 - α))) * √(1 - z)`. -/
theorem one_sub_r2Smooth_isEquivalent {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun z : ℝ ↦ 1 - r2Smooth α z) ~[𝓝[<] (1 : ℝ)]
      (fun z : ℝ ↦ (1 / Real.sqrt (α * (1 - α))) * Real.sqrt (1 - z)) := by
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have hab : 0 < α * (1 - α) := mul_pos hα0 h1a
  have hsab : Real.sqrt (α * (1 - α)) ≠ 0 := (Real.sqrt_pos.mpr hab).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · change Tendsto (fun z : ℝ ↦ (1 - r2Smooth α z) /
        ((1 / Real.sqrt (α * (1 - α))) * Real.sqrt (1 - z))) (𝓝[<] 1) (𝓝 1)
    have hev : (fun z : ℝ ↦ (1 - r2Smooth α z) /
        ((1 / Real.sqrt (α * (1 - α))) * Real.sqrt (1 - z))) =ᶠ[𝓝[<] 1]
        fun z : ℝ ↦ Real.sqrt (α * (1 - α)) *
          (Real.sqrt (1 - z) + Real.sqrt (1 - (2 * α - 1) ^ 2 * z)) /
          (1 - z * α ^ 2 - z * (1 - α) ^ 2 + Real.sqrt (r2Radicand α z)) := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
      have h1z : 0 < 1 - z := sub_pos.mpr hz.2
      have hden_pos : 0 < 1 - z * α ^ 2 - z * (1 - α) ^ 2 + Real.sqrt (r2Radicand α z) := by
        have hsq : α ^ 2 + (1 - α) ^ 2 < 1 := by nlinarith
        have hrad := Real.sqrt_nonneg (r2Radicand α z)
        nlinarith
      have hrad_split : Real.sqrt (r2Radicand α z) =
          Real.sqrt (1 - z) * Real.sqrt (1 - (2 * α - 1) ^ 2 * z) := by
        rw [r2Radicand_eq, Real.sqrt_mul h1z.le]
      have hnum_eq : 1 - r2Smooth α z =
          (1 - z + Real.sqrt (r2Radicand α z)) /
            (1 - z * α ^ 2 - z * (1 - α) ^ 2 + Real.sqrt (r2Radicand α z)) := by
        rw [r2Smooth_def]
        set D : ℝ := 1 - z * α ^ 2 - z * (1 - α) ^ 2 + Real.sqrt (r2Radicand α z)
        field_simp [hden_pos.ne']
        dsimp [D]
        ring
      rw [hnum_eq, hrad_split]
      set s1z : ℝ := Real.sqrt (1 - z)
      have hs1z : s1z ≠ 0 := (Real.sqrt_pos.mpr h1z).ne'
      have hsq1z : 1 - z = s1z * s1z := (Real.mul_self_sqrt h1z.le).symm
      set D : ℝ := 1 - z * α ^ 2 - z * (1 - α) ^ 2 + s1z * Real.sqrt (1 - (2 * α - 1) ^ 2 * z)
      have hD : D ≠ 0 := by dsimp [D, s1z]; rw [← hrad_split]; exact hden_pos.ne'
      change (1 - z + s1z * Real.sqrt (1 - (2 * α - 1) ^ 2 * z)) / D /
          (1 / Real.sqrt (α * (1 - α)) * s1z) =
        Real.sqrt (α * (1 - α)) * (s1z + Real.sqrt (1 - (2 * α - 1) ^ 2 * z)) / D
      rw [hsq1z]
      field_simp [hsab, hs1z, hD]
    rw [Filter.tendsto_congr' hev]
    have hlim_num : Tendsto (fun z : ℝ ↦ Real.sqrt (α * (1 - α)) *
        (Real.sqrt (1 - z) + Real.sqrt (1 - (2 * α - 1) ^ 2 * z)))
        (𝓝[<] 1) (𝓝 (2 * (α * (1 - α)))) := by
      have hc : Continuous (fun z : ℝ ↦ Real.sqrt (α * (1 - α)) *
          (Real.sqrt (1 - z) + Real.sqrt (1 - (2 * α - 1) ^ 2 * z))) := by
        fun_prop
      have hval : Real.sqrt (α * (1 - α)) *
          (Real.sqrt (1 - 1) + Real.sqrt (1 - (2 * α - 1) ^ 2 * 1)) = 2 * (α * (1 - α)) := by
        have h1 : 1 - (2 * α - 1) ^ 2 * 1 = 4 * (α * (1 - α)) := by ring
        have hsqrt4 : Real.sqrt (4 * (α * (1 - α))) = 2 * Real.sqrt (α * (1 - α)) := by
          have h4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
        rw [sub_self, Real.sqrt_zero, zero_add, h1, hsqrt4]
        have hsq := Real.mul_self_sqrt hab.le
        nlinarith
      have ht := (hc.continuousAt (x := 1)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      rwa [hval] at ht
    have hlim_den : Tendsto (fun z : ℝ ↦
        1 - z * α ^ 2 - z * (1 - α) ^ 2 + Real.sqrt (r2Radicand α z))
        (𝓝[<] 1) (𝓝 (2 * (α * (1 - α)))) := by
      have hc : Continuous (fun z : ℝ ↦
          1 - z * α ^ 2 - z * (1 - α) ^ 2 + Real.sqrt (r2Radicand α z)) := by
        simp_rw [r2Radicand_eq]; fun_prop
      have hval : 1 - (1 : ℝ) * α ^ 2 - 1 * (1 - α) ^ 2 + Real.sqrt (r2Radicand α 1) =
          2 * (α * (1 - α)) := by
        rw [r2Radicand_eq]; simp; ring
      have ht := (hc.continuousAt (x := 1)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      rwa [hval] at ht
    have hdiv : Tendsto (fun z : ℝ ↦
        Real.sqrt (α * (1 - α)) * (Real.sqrt (1 - z) + Real.sqrt (1 - (2 * α - 1) ^ 2 * z)) /
          (1 - z * α ^ 2 - z * (1 - α) ^ 2 + Real.sqrt (r2Radicand α z)))
        (𝓝[<] 1) (𝓝 (2 * (α * (1 - α)) / (2 * (α * (1 - α))))) :=
      hlim_num.div hlim_den (by positivity)
    simpa [div_self (show 2 * (α * (1 - α)) ≠ 0 by positivity)] using hdiv
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
    exact mul_ne_zero (div_ne_zero one_ne_zero hsab) (Real.sqrt_pos.mpr (sub_pos.mpr hz.2)).ne'

/-- Local singular behavior of `expectedEndEval α (zSubst α v)` as `v → 1⁻` (`main.tex` line 843):
`expectedEndEval α (zSubst α v) ~ (2 / (α * (1 - α))) * (1 / (1 - v)^3)`. -/
theorem expectedEndEval_zSubst_isEquivalent {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun v : ℝ ↦ expectedEndEval α (zSubst α v)) ~[𝓝[<] (1 : ℝ)]
      (fun v : ℝ ↦ (2 / (α * (1 - α))) * (1 / (1 - v) ^ 3)) := by
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have hab : 0 < α * (1 - α) := mul_pos hα0 h1a
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · change Tendsto (fun v : ℝ ↦ expectedEndEval α (zSubst α v) /
        ((2 / (α * (1 - α))) * (1 / (1 - v) ^ 3))) (𝓝[<] 1) (𝓝 1)
    have hev : (fun v : ℝ ↦ expectedEndEval α (zSubst α v) /
        ((2 / (α * (1 - α))) * (1 / (1 - v) ^ 3))) =ᶠ[𝓝[<] 1]
        fun v : ℝ ↦ v * (v * α + (1 - α)) *
          (3 * v ^ 2 * (1 - α) + 3 * α + 3 * v * (1 - α) + v * α + α * v ^ 2 + α * v ^ 3) /
          (2 * (1 + v + v ^ 2)) := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with v hv
      rw [expectedEndEval_zSubst hα0 hα1 hv.1.le hv.2]
      have h1v : 1 - v ≠ 0 := sub_ne_zero.mpr hv.2.ne'
      have hv2 : 1 + v + v ^ 2 ≠ 0 := by nlinarith [hv.1]
      field_simp [hα0.ne', h1a.ne', h1v, hv2]
    rw [Filter.tendsto_congr' hev]
    have hc : Continuous (fun v : ℝ ↦ v * (v * α + (1 - α)) *
        (3 * v ^ 2 * (1 - α) + 3 * α + 3 * v * (1 - α) + v * α + α * v ^ 2 + α * v ^ 3) /
        (2 * (1 + v + v ^ 2))) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun v ↦ by nlinarith [sq_nonneg (v + 1 / 2)]
    have hval : (1 : ℝ) * (1 * α + (1 - α)) *
        (3 * 1 ^ 2 * (1 - α) + 3 * α + 3 * 1 * (1 - α) + 1 * α + α * 1 ^ 2 + α * 1 ^ 3) /
        (2 * (1 + 1 + 1 ^ 2)) = 1 := by ring
    have ht := (hc.continuousAt (x := 1)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    rwa [hval] at ht
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with v hv
    exact mul_ne_zero (div_ne_zero (by norm_num) hab.ne')
      (div_ne_zero one_ne_zero (pow_ne_zero 3 (sub_ne_zero.mpr hv.2.ne')))

/-- Local singular behavior of `expectedEndEval α z` as `z → 1⁻` (`main.tex` line 843):
`expectedEndEval α z ~ 2 * √(α * (1 - α)) * (1 / (1 - z)^(3 / 2))`. -/
theorem expectedEndEval_isEquivalent {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    expectedEndEval α ~[𝓝[<] (1 : ℝ)]
      (fun z : ℝ ↦ 2 * Real.sqrt (α * (1 - α)) * (1 / (1 - z) ^ (3 / 2 : ℝ))) := by
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have hab : 0 < α * (1 - α) := mul_pos hα0 h1a
  have hsab : Real.sqrt (α * (1 - α)) ≠ 0 := (Real.sqrt_pos.mpr hab).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · change Tendsto (fun z : ℝ ↦ expectedEndEval α z /
        (2 * Real.sqrt (α * (1 - α)) * (1 / (1 - z) ^ (3 / 2 : ℝ)))) (𝓝[<] 1) (𝓝 1)
    have hev : (fun z : ℝ ↦ expectedEndEval α z /
        (2 * Real.sqrt (α * (1 - α)) * (1 / (1 - z) ^ (3 / 2 : ℝ)))) =ᶠ[𝓝[<] 1]
        fun z : ℝ ↦ (expectedEndRat0 α z * (1 - z) * Real.sqrt (1 - z) +
          expectedEndGrat α z * Real.sqrt (1 - (2 * α - 1) ^ 2 * z)) /
          (2 * Real.sqrt (α * (1 - α))) := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
      rw [expectedEndEval_eq_closed_form hα0 hα1 hz.1.le hz.2]
      have h1z : 0 < 1 - z := sub_pos.mpr hz.2
      have h32 : (1 - z) ^ (3 / 2 : ℝ) = (1 - z) * Real.sqrt (1 - z) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' h1z.le (by norm_num)]; norm_num
      have hrad : Real.sqrt (r2Radicand α z) =
          Real.sqrt (1 - z) * Real.sqrt (1 - (2 * α - 1) ^ 2 * z) := by
        rw [r2Radicand_eq, Real.sqrt_mul h1z.le]
      rw [h32, hrad]
      set s1z : ℝ := Real.sqrt (1 - z)
      have hs1z : s1z ≠ 0 := (Real.sqrt_pos.mpr h1z).ne'
      have hsq : 1 - z = s1z * s1z := (Real.mul_self_sqrt h1z.le).symm
      change (expectedEndRat0 α z +
          expectedEndGrat α z * (s1z * Real.sqrt (1 - (2 * α - 1) ^ 2 * z)) / (1 - z) ^ 2) /
          (2 * Real.sqrt (α * (1 - α)) * (1 / ((1 - z) * s1z))) =
        (expectedEndRat0 α z * (1 - z) * s1z +
          expectedEndGrat α z * Real.sqrt (1 - (2 * α - 1) ^ 2 * z)) /
          (2 * Real.sqrt (α * (1 - α)))
      rw [hsq]
      field_simp [hs1z, hsab]
    rw [Filter.tendsto_congr' hev]
    have hpole1 : 3 * α ^ 2 * (1 : ℝ) - 3 * α * 1 + 1 - 1 ≠ 0 := by
      have : 3 * α ^ 2 * (1 : ℝ) - 3 * α * 1 + 1 - 1 = -3 * (α * (1 - α)) := by ring
      rw [this]; linarith
    have hrat_lim : Tendsto (fun z : ℝ ↦ expectedEndRat0 α z * (1 - z) * Real.sqrt (1 - z))
        (𝓝[<] 1) (𝓝 0) := by
      have hev_r : (fun z : ℝ ↦ expectedEndRat0 α z * (1 - z) * Real.sqrt (1 - z)) =ᶠ[𝓝[<] 1]
          fun z : ℝ ↦
            (-(α * (6 * α ^ 3 * z ^ 2 - 7 * α ^ 2 * z ^ 2 - 5 * α ^ 2 * z + 2 * α * z ^ 2 +
              4 * α * z - z + 1)) / (2 * (α - 1) * (3 * α ^ 2 * z - 3 * α * z + z - 1))) *
              Real.sqrt (1 - z) := by
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
        rw [expectedEndRat0_def]
        have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2.ne
        have hp : 3 * α ^ 2 * z - 3 * α * z + z - 1 ≠ 0 := by
          have : 3 * α ^ 2 * z - 3 * α * z + z - 1 = (1 - 3 * α * (1 - α)) * z - 1 := by ring
          rw [this]
          have hc : 1 - 3 * α * (1 - α) < 1 := by linarith
          have hc0 : 0 ≤ 1 - 3 * α * (1 - α) := by nlinarith [sq_nonneg (2 * α - 1)]
          nlinarith [hz.1, hz.2]
        field_simp [hz1, sub_ne_zero.mpr hα1.ne, hp]
        ring
      rw [Filter.tendsto_congr' hev_r]
      have hcont : ContinuousAt (fun z : ℝ ↦
          (-(α * (6 * α ^ 3 * z ^ 2 - 7 * α ^ 2 * z ^ 2 - 5 * α ^ 2 * z + 2 * α * z ^ 2 +
            4 * α * z - z + 1)) / (2 * (α - 1) * (3 * α ^ 2 * z - 3 * α * z + z - 1))) *
            Real.sqrt (1 - z)) 1 := by
        refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) (by fun_prop)
        exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hα1.ne)) hpole1
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hgrat_lim : Tendsto (fun z : ℝ ↦ expectedEndGrat α z * Real.sqrt (1 - (2 * α - 1) ^ 2 * z))
        (𝓝[<] 1) (𝓝 (2 * Real.sqrt (α * (1 - α)))) := by
      have hcont : ContinuousAt
          (fun z : ℝ ↦ expectedEndGrat α z * Real.sqrt (1 - (2 * α - 1) ^ 2 * z)) 1 := by
        unfold expectedEndGrat
        refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) (by fun_prop)
        exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hα1.ne)) hpole1
      have hval : expectedEndGrat α 1 * Real.sqrt (1 - (2 * α - 1) ^ 2 * 1) =
          2 * Real.sqrt (α * (1 - α)) := by
        have hsqrt4 : Real.sqrt (4 * (α * (1 - α))) = 2 * Real.sqrt (α * (1 - α)) := by
          have h4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
        rw [expectedEndGrat_one hα0 hα1, one_mul,
          show 1 - (2 * α - 1) ^ 2 * 1 = 4 * (α * (1 - α)) by ring, hsqrt4]
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      rwa [hval] at ht
    have hsum := (hrat_lim.add hgrat_lim).div_const (2 * Real.sqrt (α * (1 - α)))
    simpa [zero_add, div_self (mul_ne_zero two_ne_zero hsab)] using hsum
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
    exact mul_ne_zero (mul_ne_zero two_ne_zero hsab)
      (div_ne_zero one_ne_zero (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _).ne')

/-! #### Complex analytic continuation and Flajolet–Odlyzko transfer -/

private noncomputable def expectedEndA_C (α : ℝ) (z : ℂ) : ℂ :=
  (α : ℂ) * (2 * (α : ℂ) - 1) * (3 * (α : ℂ) ^ 2 * z - 2 * (α : ℂ) * z - 1) /
    (2 * ((α : ℂ) - 1) * (3 * (α : ℂ) ^ 2 * z - 3 * (α : ℂ) * z + z - 1))

private noncomputable def expectedEndG_C (α : ℝ) (z : ℂ) : ℂ :=
  ((α : ℂ) * (3 * (α : ℂ) ^ 2 * z ^ 2 + 3 * (α : ℂ) ^ 2 * z - 2 * (α : ℂ) * z ^ 2 -
      10 * (α : ℂ) * z + 5 * z + 1) /
    (2 * ((α : ℂ) - 1) * (3 * (α : ℂ) ^ 2 * z - 3 * (α : ℂ) * z + z - 1))) *
    (1 - (((2 * α - 1) ^ 2 : ℝ) : ℂ) * z) ^ (1 / 2 : ℂ)

private theorem pole_denom_C_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ}
    (hz : ‖z‖ < (1 - 3 * α * (1 - α))⁻¹) :
    3 * (α : ℂ) ^ 2 * z - 3 * (α : ℂ) * z + z - 1 ≠ 0 := by
  have hc_pos : 0 < 1 - 3 * α * (1 - α) := by nlinarith [sq_nonneg (2 * α - 1)]
  have hlt : ‖((1 - 3 * α * (1 - α) : ℝ) : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have hmul := mul_lt_mul_of_pos_left hz hc_pos
    rwa [mul_inv_cancel₀ hc_pos.ne'] at hmul
  intro h
  have h1 : ((1 - 3 * α * (1 - α) : ℝ) : ℂ) * z = 1 := by
    push_cast; linear_combination h
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

private theorem sq_factor_mem_slitPlane {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ}
    (hz : ‖z‖ < (1 - 3 * α * (1 - α))⁻¹) :
    1 - (((2 * α - 1) ^ 2 : ℝ) : ℂ) * z ∈ Complex.slitPlane := by
  have hc_pos : 0 < 1 - 3 * α * (1 - α) := by nlinarith [sq_nonneg (2 * α - 1)]
  have hle : (2 * α - 1) ^ 2 ≤ 1 - 3 * α * (1 - α) := by nlinarith
  have hlt : ‖(((2 * α - 1) ^ 2 : ℝ) : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hmul := mul_lt_mul_of_pos_left hz hc_pos
    rw [mul_inv_cancel₀ hc_pos.ne'] at hmul
    calc (2 * α - 1) ^ 2 * ‖z‖ ≤ (1 - 3 * α * (1 - α)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg z)
      _ < 1 := hmul
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : ((((2 * α - 1) ^ 2 : ℝ) : ℂ) * z).re ≤ ‖(((2 * α - 1) ^ 2 : ℝ) : ℂ) * z‖ :=
    Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private theorem hasFPowerSeriesOnBall_of_hasSum_ball {a : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal r) := by
  refine ⟨?_, by positivity, ?_⟩
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hc_ne : c ≠ ⊤ := ne_top_of_lt (hc.trans ENNReal.ofReal_lt_top)
    set r' : NNReal := c.toNNReal
    have hr'_eq : (r' : ENNReal) = c := ENNReal.coe_toNNReal hc_ne
    rw [← hr'_eq]
    have hr'_lt : (r' : ℝ) < r := by
      have : ENNReal.ofReal (r' : ℝ) < ENNReal.ofReal r := by
        simpa [ENNReal.ofReal_coe_nnreal, hr'_eq] using hc
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp this
    have hmem : ((r' : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (NNReal.coe_nonneg r')] using hr'_lt
    have hsum := (hf ((r' : ℝ) : ℂ) hmem).summable
    have ht0 : Tendsto (fun n : ℕ ↦ ‖a n * ((r' : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
      have := hsum.tendsto_cofinite_zero.norm
      rw [Nat.cofinite_eq_atTop, norm_zero] at this
      exact this
    obtain ⟨C, hC⟩ := ht0.bddAbove_range
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    have hn : ‖a n * ((r' : ℝ) : ℂ) ^ n‖ ≤ C := hC ⟨n, rfl⟩
    simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (NNReal.coe_nonneg r')] using hn
  · intro y hy
    have hy_ball : y ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ENNReal.ofReal ‖y‖ < ENNReal.ofReal r := by
        simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hy
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp h1
    simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hf y hy_ball

/-- **Main asymptotic theorem (`main.tex` line 845)**: for every `α ∈ (0, 1)`, the expected ending
state index after `n` double steps (`2 * n` single steps) satisfies
`expectedEndIndex α n ~ 4 * √(α * (1 - α)) * √(n / π)` as `n → ∞`. -/
theorem expectedEndIndex_isEquivalent {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun n : ℕ ↦ expectedEndIndex α n) ~[atTop]
      (fun n : ℕ ↦ 4 * Real.sqrt (α * (1 - α)) * Real.sqrt ((n : ℝ) / Real.pi)) := by
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have hab : 0 < α * (1 - α) := mul_pos hα0 h1a
  have hc_pos : 0 < 1 - 3 * α * (1 - α) := by nlinarith [sq_nonneg (2 * α - 1)]
  have hc_lt1 : 1 - 3 * α * (1 - α) < 1 := by linarith
  set R_pole : ℝ := (1 - 3 * α * (1 - α))⁻¹
  have hR_pole : 1 < R_pole := (one_lt_inv₀ hc_pos).mpr hc_lt1
  set R₁ : ℝ := (1 + R_pole) / 2
  have h1_lt_R₁ : 1 < R₁ := by dsimp [R₁]; linarith
  have hR₁_lt_pole : R₁ < R_pole := by dsimp [R₁]; linarith
  have hR₁_pos : 0 < R₁ := by linarith
  have ha1_C : (α : ℂ) - 1 ≠ 0 := by
    intro h; exact hα1.ne (Complex.ofReal_injective (by simpa [sub_eq_zero] using h))
  have hA_diff_pole : DifferentiableOn ℂ (expectedEndA_C α) (Metric.ball 0 R_pole) := by
    intro z hz
    have hzn : ‖z‖ < R_pole := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hpd := pole_denom_C_ne_zero hα0 hα1 hzn
    have hden : 2 * ((α : ℂ) - 1) * (3 * (α : ℂ) ^ 2 * z - 3 * (α : ℂ) * z + z - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero ha1_C) hpd
    have hA : DifferentiableAt ℂ (fun w : ℂ ↦
        (α : ℂ) * (2 * (α : ℂ) - 1) * (3 * (α : ℂ) ^ 2 * w - 2 * (α : ℂ) * w - 1) /
          (2 * ((α : ℂ) - 1) * (3 * (α : ℂ) ^ 2 * w - 3 * (α : ℂ) * w + w - 1))) z :=
      DifferentiableAt.div (by fun_prop) (by fun_prop) hden
    exact hA.differentiableWithinAt
  have hG_diff_pole : DifferentiableOn ℂ (expectedEndG_C α) (Metric.ball 0 R_pole) := by
    intro z hz
    have hzn : ‖z‖ < R_pole := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hpd := pole_denom_C_ne_zero hα0 hα1 hzn
    have hden : 2 * ((α : ℂ) - 1) * (3 * (α : ℂ) ^ 2 * z - 3 * (α : ℂ) * z + z - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero ha1_C) hpd
    have hslit := sq_factor_mem_slitPlane hα0 hα1 hzn
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦
        (α : ℂ) * (3 * (α : ℂ) ^ 2 * w ^ 2 + 3 * (α : ℂ) ^ 2 * w - 2 * (α : ℂ) * w ^ 2 -
            10 * (α : ℂ) * w + 5 * w + 1) /
          (2 * ((α : ℂ) - 1) * (3 * (α : ℂ) ^ 2 * w - 3 * (α : ℂ) * w + w - 1))) z :=
      DifferentiableAt.div (by fun_prop) (by fun_prop) hden
    have h2 : DifferentiableAt ℂ
        (fun w : ℂ ↦ (1 - (((2 * α - 1) ^ 2 : ℝ) : ℂ) * w) ^ (1 / 2 : ℂ)) z :=
      DifferentiableAt.cpow_const (by fun_prop) (Complex.mem_slitPlane_iff.mp hslit)
    exact (h1.mul h2).differentiableWithinAt
  have hA_diff : DifferentiableOn ℂ (expectedEndA_C α) (Metric.ball 0 R₁) :=
    hA_diff_pole.mono (Metric.ball_subset_ball hR₁_lt_pole.le)
  have hG_diff : DifferentiableOn ℂ (expectedEndG_C α) (Metric.ball 0 R₁) :=
    hG_diff_pole.mono (Metric.ball_subset_ball hR₁_lt_pole.le)
  have hsub_cl : Metric.closedBall (0 : ℂ) R₁ ⊆ Metric.ball 0 R_pole :=
    Metric.closedBall_subset_ball hR₁_lt_pole
  obtain ⟨M_A, hMA_bdd⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
    (hA_diff_pole.continuousOn.mono hsub_cl)
  obtain ⟨M_G, hMG_bdd⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
    (hG_diff_pole.continuousOn.mono hsub_cl)
  let F_ext : ℂ → ℂ := fun z ↦
    expectedEndA_C α z + expectedEndG_C α z * (1 - z / 1) ^ (-(3 / 2 : ℂ))
  let f_ser : ℂ → ℂ := fun z ↦ ∑' n : ℕ, ((expectedEndIndex α n + α : ℝ) : ℂ) * z ^ n
  have hsum_ser : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ ((expectedEndIndex α n + α : ℝ) : ℂ) * z ^ n) (f_ser z) := by
    intro z hz
    have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have h1 : Summable (fun n : ℕ ↦ ((expectedEndIndex α n : ℝ) : ℂ) * z ^ n) := by
      have hzn_norm : ‖‖z‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg z)]
      have hdom : Summable (fun n : ℕ ↦ 2 * ((n : ℝ) * ‖z‖ ^ n)) :=
        (hasSum_coe_mul_geometric_of_norm_lt_one hzn_norm).summable.mul_left 2
      refine Summable.of_norm_bounded hdom fun n ↦ ?_
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (expectedEndIndex_nonneg hα0.le hα1.le n), norm_pow]
      have hle := expectedEndIndex_le hα0.le hα1.le n
      nlinarith [pow_nonneg (norm_nonneg z) n]
    have h2 : Summable (fun n : ℕ ↦ ((α : ℝ) : ℂ) * z ^ n) :=
      (hasSum_geometric_of_norm_lt_one hzn).summable.mul_left _
    have htot : Summable (fun n : ℕ ↦ ((expectedEndIndex α n + α : ℝ) : ℂ) * z ^ n) := by
      refine (h1.add h2).congr fun n ↦ ?_; push_cast; ring
    exact htot.hasSum
  have hfps_ser : HasFPowerSeriesOnBall f_ser
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ ((expectedEndIndex α n + α : ℝ) : ℂ))
      0 (ENNReal.ofReal 1) :=
    hasFPowerSeriesOnBall_of_hasSum_ball zero_lt_one hsum_ser
  have hf_an : AnalyticOnNhd ℂ f_ser (Metric.ball 0 1) := by
    intro z hz
    have hz' : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal 1) := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      simp only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.ofReal_one,
        ENNReal.coe_lt_one_iff]
      exact_mod_cast hz
    exact hfps_ser.analyticAt_of_mem hz'
  have hF_diff : DifferentiableOn ℂ F_ext (Metric.ball 0 1) := by
    intro z hz
    have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) R₁ := Metric.ball_subset_ball h1_lt_R₁.le hz
    have hslit1 : 1 - z / 1 ∈ Complex.slitPlane := by
      rw [div_one, Complex.mem_slitPlane_iff]
      left
      simp only [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm z]
    have hcp : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w / 1) ^ (-(3 / 2 : ℂ))) z :=
      DifferentiableAt.cpow_const (by fun_prop) (Complex.mem_slitPlane_iff.mp hslit1)
    exact ((hA_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz1)).add
      ((hG_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz1)).mul hcp)).differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ F_ext (Metric.ball 0 1) :=
    hF_diff.analyticOnNhd Metric.isOpen_ball
  have hreal_eq : ∀ x : ℝ, 0 < x → x < 1 → f_ser (x : ℂ) = F_ext (x : ℂ) := by
    intro x hx0 hx1
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact hx1
    have hser_eq : f_ser (x : ℂ) = ((expectedEndEval α x + α / (1 - x) : ℝ) : ℂ) := by
      have hx_abs : |x| < 1 := by rw [abs_of_nonneg hx0.le]; exact hx1
      have hE := (summable_expectedEndEval hα0.le hα1.le hx_abs).hasSum
      have hgeom := (hasSum_geometric_of_lt_one hx0.le hx1).mul_left α
      have htot : HasSum (fun n : ℕ ↦ (expectedEndIndex α n + α) * x ^ n)
          (expectedEndEval α x + α / (1 - x)) := by
        rw [div_eq_mul_inv]
        exact (hE.add hgeom).congr_fun fun n ↦ by ring
      have hC : HasSum (fun n : ℕ ↦ ((expectedEndIndex α n + α : ℝ) : ℂ) * (x : ℂ) ^ n)
          ((expectedEndEval α x + α / (1 - x) : ℝ) : ℂ) := by
        have := Complex.ofRealCLM.hasSum htot
        simpa [Complex.ofRealCLM_apply] using this
      exact (hsum_ser (x : ℂ) hx_ball).unique hC
    rw [hser_eq, expectedEndEval_eq_closed_form hα0 hα1 hx0.le hx1]
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have h1x_c : 0 < 1 - (2 * α - 1) ^ 2 * x := by
      have : (2 * α - 1) ^ 2 < 1 := by nlinarith
      nlinarith
    have hsqrt_rad : Real.sqrt (r2Radicand α x) =
        Real.sqrt (1 - x) * Real.sqrt (1 - (2 * α - 1) ^ 2 * x) := by
      rw [r2Radicand_eq, Real.sqrt_mul h1x.le]
    have hcp1 : ((1 - (2 * α - 1) ^ 2 * x : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (1 - (2 * α - 1) ^ 2 * x) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow h1x_c.le]
    have hcp2 : ((1 - x : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) =
        ((Real.sqrt (1 - x) / (1 - x) ^ 2 : ℝ) : ℂ) := by
      have hreal : (1 - x) ^ (-(3 / 2 : ℝ)) = Real.sqrt (1 - x) / (1 - x) ^ 2 := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg h1x.le]
        have h2 : (1 - x) ^ 2 = (1 - x) ^ (1 / 2 : ℝ) * (1 - x) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add h1x]; norm_num
        rw [h2, div_mul_eq_div_div, div_self (Real.rpow_pos_of_pos h1x _).ne', one_div]
      rw [← hreal, show -(3 / 2 : ℂ) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow h1x.le]
    have hF_real : F_ext (x : ℂ) =
        ((expectedEndRat0 α x + α / (1 - x) +
          expectedEndGrat α x * Real.sqrt (r2Radicand α x) / (1 - x) ^ 2 : ℝ) : ℂ) := by
      dsimp only [F_ext, expectedEndA_C, expectedEndG_C]
      rw [div_one]
      have hsub1 : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
      have hsub2 : (1 : ℂ) - (((2 * α - 1) ^ 2 : ℝ) : ℂ) * (x : ℂ) =
          ((1 - (2 * α - 1) ^ 2 * x : ℝ) : ℂ) := by push_cast; rfl
      rw [hsub1, hsub2, hcp1, hcp2]
      norm_cast
      rw [hsqrt_rad, expectedEndRat0_def, expectedEndGrat_def]
      have h1x_ne : 1 - x ≠ 0 := h1x.ne'
      have hx1_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1.ne
      have ha1_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1.ne
      set Q : ℝ := 3 * α ^ 2 * x - 3 * α * x + x - 1
      have hp_ne : Q ≠ 0 := by
        have : Q = (1 - 3 * α * (1 - α)) * x - 1 := by dsimp [Q]; ring
        rw [this]; nlinarith
      change α * (2 * α - 1) * (3 * α ^ 2 * x - 2 * α * x - 1) / (2 * (α - 1) * Q) +
          α * (3 * α ^ 2 * x ^ 2 + 3 * α ^ 2 * x - 2 * α * x ^ 2 - 10 * α * x + 5 * x + 1) /
            (2 * (α - 1) * Q) * Real.sqrt (1 - (2 * α - 1) ^ 2 * x) *
            (Real.sqrt (1 - x) / (1 - x) ^ 2) =
        α * (6 * α ^ 3 * x ^ 2 - 7 * α ^ 2 * x ^ 2 - 5 * α ^ 2 * x + 2 * α * x ^ 2 +
            4 * α * x - x + 1) / (2 * (α - 1) * (x - 1) * Q) +
          α / (1 - x) +
          α * (3 * α ^ 2 * x ^ 2 + 3 * α ^ 2 * x - 2 * α * x ^ 2 - 10 * α * x + 5 * x + 1) /
            (2 * (α - 1) * Q) * (Real.sqrt (1 - x) * Real.sqrt (1 - (2 * α - 1) ^ 2 * x)) /
            (1 - x) ^ 2
      field_simp [h1x_ne, hx1_ne, ha1_ne, hp_ne]
      dsimp [Q]
      ring
    rw [hF_real]
    congr 1; ring
  have heq_ball : Set.EqOn f_ser F_ext (Metric.ball 0 1) := by
    refine hf_an.eqOn_of_preconnected_of_frequently_eq hF_an (convex_ball 0 1).isPreconnected
      (by simp; norm_num : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1) ?_
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, hV_mem, hVU⟩ := hU
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open _ hV_mem
    let t : ℝ := 1 / 2 + min (δ / 2) (1 / 4)
    have ht0 : 0 < t := by dsimp [t]; positivity
    have ht1 : t < 1 := by dsimp [t]; linarith [min_le_right (δ / 2) (1 / 4)]
    have ht_ne : (t : ℂ) ≠ ((1 / 2 : ℝ) : ℂ) := by
      intro h
      have := Complex.ofReal_injective h
      dsimp [t] at this
      linarith [lt_min (half_pos hδ_pos) (show (0 : ℝ) < 1 / 4 by norm_num)]
    have ht_mem : (t : ℂ) ∈ V := by
      apply hδ_sub
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have : t - 1 / 2 = min (δ / 2) (1 / 4) := by dsimp [t]; ring
      rw [this, abs_of_pos (lt_min (half_pos hδ_pos) (by norm_num))]
      linarith [min_le_left (δ / 2) (1 / 4)]
    exact ⟨(t : ℂ), hVU ⟨ht_mem, ht_ne⟩, hreal_eq t ht0 ht1⟩
  have hcoeff_eq : ∀ n : ℕ,
      ((expectedEndIndex α n + α : ℝ) : ℂ) = iteratedDeriv n F_ext 0 / (Nat.factorial n : ℂ) := by
    intro n
    have hfps_F : HasFPowerSeriesOnBall F_ext
        (FormalMultilinearSeries.ofScalars ℂ fun k : ℕ ↦ ((expectedEndIndex α k + α : ℝ) : ℂ))
        0 (ENNReal.ofReal 1) := by
      refine hfps_ser.congr ?_
      intro z hz
      exact heq_ball (by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ENNReal.ofReal ‖z‖ < ENNReal.ofReal 1 := by
          simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hz
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp h1)
    have hser_eq := hfps_F.hasFPowerSeriesAt.eq_formalMultilinearSeries
      (hF_an 0 (Metric.mem_ball_self zero_lt_one)).hasFPowerSeriesAt
    have happ := congrArg (fun p ↦ p n (fun _ ↦ (1 : ℂ))) hser_eq
    simpa [FormalMultilinearSeries.ofScalars_apply_eq] using happ
  have hκ : ∀ k : ℕ, (3 / 2 : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.div_ofNat, Complex.re_ofNat, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨C_err, hC_pos, N₀, herr⟩ := Combinatorics.Analytic.exists_norm_taylorCoeff_add_cpow_sub_le
    (le_max_right M_A 0) (le_max_right M_G 0) (div_pos zero_lt_one hR₁_pos)
    ((div_lt_one hR₁_pos).mpr h1_lt_R₁) hκ
  have hbound := herr hA_diff hG_diff
    (fun z hz ↦ (hMA_bdd z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
    (fun z hz ↦ (hMG_bdd z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
    (ρ := (1 : ℂ)) (by simp) (by simp [inv_mul_cancel₀ hR₁_pos.ne'])
  have hG1 : expectedEndG_C α 1 = ((2 * Real.sqrt (α * (1 - α)) : ℝ) : ℂ) := by
    dsimp only [expectedEndG_C]
    have hrat : (α : ℂ) * (3 * (α : ℂ) ^ 2 * 1 ^ 2 + 3 * (α : ℂ) ^ 2 * 1 - 2 * (α : ℂ) * 1 ^ 2 -
          10 * (α : ℂ) * 1 + 5 * 1 + 1) /
        (2 * ((α : ℂ) - 1) * (3 * (α : ℂ) ^ 2 * 1 - 3 * (α : ℂ) * 1 + 1 - 1)) = 1 := by
      have h := expectedEndGrat_one hα0 hα1
      rw [expectedEndGrat_def] at h
      exact_mod_cast h
    have hsqrt4 : Real.sqrt (4 * (α * (1 - α))) = 2 * Real.sqrt (α * (1 - α)) := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
    rw [hrat, one_mul, mul_one,
      show (1 : ℂ) - (((2 * α - 1) ^ 2 : ℝ) : ℂ) = ((4 * (α * (1 - α)) : ℝ) : ℂ) by
        push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * (α * (1 - α)))]
    congr 1
    rw [← Real.sqrt_eq_rpow, hsqrt4]
  have hmc_cast : ∀ n : ℕ, Ring.multichoose (3 / 2 : ℂ) n =
      ((Ring.multichoose (3 / 2 : ℝ) n : ℝ) : ℂ) := fun n ↦ by
    rw [Ring.multichoose_eq_prod_range_div_factorial, Ring.multichoose_eq_prod_range_div_factorial]
    push_cast; rfl
  have hmc_pos : ∀ n : ℕ, 0 < Ring.multichoose (3 / 2 : ℝ) n := fun n ↦ by
    rw [Ring.multichoose_eq_prod_range_div_factorial]
    exact div_pos (Finset.prod_pos fun j _ ↦ by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hshift_eq : (fun n : ℕ ↦ expectedEndIndex α n + α) ~[atTop]
      (fun n : ℕ ↦ (2 * Real.sqrt (α * (1 - α))) * Ring.multichoose (3 / 2 : ℝ) n) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · change Tendsto (fun n : ℕ ↦ (expectedEndIndex α n + α) /
          ((2 * Real.sqrt (α * (1 - α))) * Ring.multichoose (3 / 2 : ℝ) n)) atTop (𝓝 1)
      have ht : Tendsto (fun n : ℕ ↦ (expectedEndIndex α n + α) /
          Ring.multichoose (3 / 2 : ℝ) n - 2 * Real.sqrt (α * (1 - α))) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun n : ℕ ↦ C_err / (n : ℝ)) ?_
          (tendsto_const_div_atTop_nhds_zero_nat C_err)
        filter_upwards [eventually_ge_atTop N₀] with n hn
        have hb := hbound n hn
        rw [← hcoeff_eq n, hG1, hmc_cast n, inv_one, one_pow, mul_one] at hb
        have hcast : ((expectedEndIndex α n + α : ℝ) : ℂ) /
              ((Ring.multichoose (3 / 2 : ℝ) n : ℝ) : ℂ) -
              ((2 * Real.sqrt (α * (1 - α)) : ℝ) : ℂ) =
            (((expectedEndIndex α n + α) / Ring.multichoose (3 / 2 : ℝ) n -
              2 * Real.sqrt (α * (1 - α)) : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real] at hb
        exact hb
      have ht2 := (ht.add_const (2 * Real.sqrt (α * (1 - α)))).div_const
        (2 * Real.sqrt (α * (1 - α)))
      have hne : 2 * Real.sqrt (α * (1 - α)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hab).ne'
      simp only [zero_add, div_self hne, sub_add_cancel] at ht2
      refine ht2.congr' (Eventually.of_forall fun n ↦ ?_)
      rw [div_div, mul_comm (Ring.multichoose (3 / 2 : ℝ) n)]
    · exact Eventually.of_forall fun n ↦
        mul_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hab).ne') (hmc_pos n).ne'
  have htarget_eq :
      (fun n : ℕ ↦ (2 * Real.sqrt (α * (1 - α))) * Ring.multichoose (3 / 2 : ℝ) n) ~[atTop]
        (fun n : ℕ ↦ 4 * Real.sqrt (α * (1 - α)) * Real.sqrt ((n : ℝ) / Real.pi)) := by
    have hmc_eq := neg_one_pow_mul_choose_neg_three_halves_isEquivalent.congr_left
      (Eventually.of_forall neg_one_pow_mul_choose_neg_three_halves)
    have hmul := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ 2 * Real.sqrt (α * (1 - α)))).mul
      hmc_eq
    refine hmul.congr_right (Eventually.of_forall fun n ↦ by dsimp [Pi.mul_apply]; ring)
  have hcomb := hshift_eq.trans htarget_eq
  have hconst_o : (fun _ : ℕ ↦ -α) =o[atTop]
      (fun n : ℕ ↦ 4 * Real.sqrt (α * (1 - α)) * Real.sqrt ((n : ℝ) / Real.pi)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hsq_top : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.pi)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const Real.pi_pos))
      have hden_top : Tendsto (fun n : ℕ ↦ 4 * Real.sqrt (α * (1 - α)) *
          Real.sqrt ((n : ℝ) / Real.pi)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) hsq_top
      exact tendsto_const_nhds.div_atTop hden_top
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      have hpos : 0 < 4 * Real.sqrt (α * (1 - α)) * Real.sqrt ((n : ℝ) / Real.pi) := by
        have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        exact mul_pos (by positivity) (Real.sqrt_pos.mpr (div_pos hn' Real.pi_pos))
      exact absurd h0 hpos.ne'
  exact (hcomb.add_isLittleO hconst_o).congr_left (Eventually.of_forall fun n ↦ by
    simp [Pi.add_apply])

/-- Symmetric `α = 1 / 2` asymptotic (`main.tex` line 836):
`expectedEndIndex (1 / 2) n ~ 2 * √(n / π)` as `n → ∞`. -/
theorem expectedEndIndex_half_isEquivalent :
    (fun n : ℕ ↦ expectedEndIndex (1 / 2) n) ~[atTop]
      (fun n : ℕ ↦ 2 * Real.sqrt ((n : ℝ) / Real.pi)) := by
  have h := expectedEndIndex_isEquivalent (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine h.congr_right (Eventually.of_forall fun n ↦ ?_)
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]; ring

end Papers.arxiv_2111_02181
