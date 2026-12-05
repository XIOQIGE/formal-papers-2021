module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Araujo-Voces, Víctor Quesada, "An
   exact, unconditional, nuisance-agnostic test for contingency tables", arXiv:2110.14315 (v1),
   https://arxiv.org/abs/2110.14315. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2110_14315.TwoByM
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-sided $2 \times 2$ m-test probabilities, recurrences, and normalization

This module formalizes the one-sided $2 \times 2$ contingency-table probability model of
Araujo-Voces and Quesada (`arXiv:2110.14315v1`, Section "One-sided 2 x 2 test", Section
"Methods: Calculation of p-values", and Supplementary Material Proofs 5–7 and Notes 6.3 and 7.4).

## Main definitions and results

* `Papers.arxiv_2110_14315.oneSidedTwoByTwoProb`: the unnormalized one-sided $2 \times 2$ m-test
  probability obtained by integrating `q` over `[0, θ]` and `θ` over `[0, 1]`.
* `Papers.arxiv_2110_14315.oneSidedTwoByTwoNormProb`: the normalized one-sided $2 \times 2$
  m-test probability `2 * oneSidedTwoByTwoProb s₁ f₁ s₂ f₂`.
* `Papers.arxiv_2110_14315.oneSidedTwoByTwoProb_eq_integral_regularizedIncompleteBeta`:
  single-integral representation in terms of `TauCeti.regularizedIncompleteBeta`.
* `Papers.arxiv_2110_14315.oneSidedTwoByTwoProb_zero_right`: exact boundary evaluation at
  `(0, n₁, n₂, 0)` (Proof 5).
* `Papers.arxiv_2110_14315.oneSidedTwoByTwoProb_step_left` and
  `Papers.arxiv_2110_14315.oneSidedTwoByTwoProb_step_right`: iterative recurrences linking
  one-sided $2 \times 2$ probabilities to two-sided $2 \times 2$ probabilities (Proofs 6–7).
* `Papers.arxiv_2110_14315.oneSidedTwoByTwoProb_pos`,
  `Papers.arxiv_2110_14315.oneSidedTwoByTwoProb_le_step_left`,
  `Papers.arxiv_2110_14315.oneSidedTwoByTwoProb_le_step_right`, and
  `Papers.arxiv_2110_14315.sum_oneSidedTwoByTwoNormProb_eq_one`: positivity, monotonicity, and
  normalization over fixed column marginals.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_14315

open scoped BigOperators
open Finset

/-! ### Unnormalized and normalized one-sided $2 \times 2$ probabilities -/

/-- Unnormalized one-sided $2 \times 2$ m-test probability for success counts `s₁, s₂` and failure
counts `f₁, f₂` (`arXiv:2110.14315v1`, equation `(4)` and Supplementary Definitions). -/
@[expose]
noncomputable def oneSidedTwoByTwoProb (s₁ f₁ s₂ f₂ : ℕ) : ℝ :=
  ((s₁ + f₁).choose s₁ : ℝ) * ((s₂ + f₂).choose s₂ : ℝ) *
    ∫ θ in (0 : ℝ)..1, θ ^ s₁ * (1 - θ) ^ f₁ * ∫ q in (0 : ℝ)..θ, q ^ s₂ * (1 - q) ^ f₂

/-- Definitional expansion of `oneSidedTwoByTwoProb`. -/
theorem oneSidedTwoByTwoProb_def (s₁ f₁ s₂ f₂ : ℕ) :
    oneSidedTwoByTwoProb s₁ f₁ s₂ f₂ =
      ((s₁ + f₁).choose s₁ : ℝ) * ((s₂ + f₂).choose s₂ : ℝ) *
        ∫ θ in (0 : ℝ)..1, θ ^ s₁ * (1 - θ) ^ f₁ * ∫ q in (0 : ℝ)..θ, q ^ s₂ * (1 - q) ^ f₂ :=
  rfl

/-- Normalized one-sided $2 \times 2$ m-test probability obtained by multiplying
`oneSidedTwoByTwoProb` by `2` (`arXiv:2110.14315v1`, Section "One-sided 2 x 2 test"). -/
@[expose]
noncomputable def oneSidedTwoByTwoNormProb (s₁ f₁ s₂ f₂ : ℕ) : ℝ :=
  2 * oneSidedTwoByTwoProb s₁ f₁ s₂ f₂

/-- Definitional expansion of `oneSidedTwoByTwoNormProb`. -/
theorem oneSidedTwoByTwoNormProb_def (s₁ f₁ s₂ f₂ : ℕ) :
    oneSidedTwoByTwoNormProb s₁ f₁ s₂ f₂ = 2 * oneSidedTwoByTwoProb s₁ f₁ s₂ f₂ :=
  rfl

/-- Simplification rule expanding `oneSidedTwoByTwoNormProb` at arguments `s₁`, `f₁`, `s₂`, `f₂`. -/
@[simp]
theorem oneSidedTwoByTwoNormProb_apply (s₁ f₁ s₂ f₂ : ℕ) :
    oneSidedTwoByTwoNormProb s₁ f₁ s₂ f₂ = 2 * oneSidedTwoByTwoProb s₁ f₁ s₂ f₂ :=
  rfl

/-! ### Connection to `TauCeti.regularizedIncompleteBeta` -/

private lemma rpow_natCast_sub_one_real (x : ℝ) (n : ℕ) :
    x ^ (((n : ℝ) + 1) - 1) = x ^ n := by
  rw [add_sub_cancel_right, Real.rpow_natCast]

/-- Evaluation of the inner integral `∫ q in (0 : ℝ)..θ, q ^ s₂ * (1 - q) ^ f₂` for `θ ∈ [0, 1]`
in terms of `TauCeti.regularizedIncompleteBeta`. -/
theorem innerIntegral_eq_beta_mul_regularizedIncompleteBeta (s₂ f₂ : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (∫ q in (0 : ℝ)..θ, q ^ s₂ * (1 - q) ^ f₂) =
      ProbabilityTheory.beta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) *
        TauCeti.regularizedIncompleteBeta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) θ := by
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc (by positivity) (by positivity) hθ]
  have hbeta : ProbabilityTheory.beta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) ≠ 0 :=
    (ProbabilityTheory.beta_pos (by positivity) (by positivity)).ne'
  rw [mul_div_cancel₀ _ hbeta]
  refine intervalIntegral.integral_congr fun q _ ↦ ?_
  rw [rpow_natCast_sub_one_real, rpow_natCast_sub_one_real]

/-- Single-integral representation of `oneSidedTwoByTwoProb` on `[0, 1]` in terms of
`TauCeti.regularizedIncompleteBeta`. -/
theorem oneSidedTwoByTwoProb_eq_integral_regularizedIncompleteBeta (s₁ f₁ s₂ f₂ : ℕ) :
    oneSidedTwoByTwoProb s₁ f₁ s₂ f₂ =
      ((s₁ + f₁).choose s₁ : ℝ) * ((s₂ + f₂).choose s₂ : ℝ) *
        ProbabilityTheory.beta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) *
        ∫ θ in (0 : ℝ)..1,
          θ ^ s₁ * (1 - θ) ^ f₁ *
            TauCeti.regularizedIncompleteBeta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) θ := by
  rw [oneSidedTwoByTwoProb_def]
  have hint :
      (∫ θ in (0 : ℝ)..1, θ ^ s₁ * (1 - θ) ^ f₁ * ∫ q in (0 : ℝ)..θ, q ^ s₂ * (1 - q) ^ f₂) =
        ProbabilityTheory.beta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) *
          ∫ θ in (0 : ℝ)..1,
            θ ^ s₁ * (1 - θ) ^ f₁ *
              TauCeti.regularizedIncompleteBeta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hθ
    rw [innerIntegral_eq_beta_mul_regularizedIncompleteBeta s₂ f₂ hθ]
    ring
  rw [hint]
  ring

/-! ### Boundary formula (`Proof 5`) -/

/-- Base boundary probability at `(0, n₁, n₂, 0)` (`arXiv:2110.14315v1`, equation `(5)` and
Supplementary Proof 5). -/
theorem oneSidedTwoByTwoProb_zero_right (n₁ n₂ : ℕ) :
    oneSidedTwoByTwoProb 0 n₁ n₂ 0 =
      1 / (((n₁ + n₂ + 1 : ℝ) * (n₁ + n₂ + 2 : ℝ)) * ((n₁ + n₂).choose n₁ : ℝ)) := by
  rw [oneSidedTwoByTwoProb_def]
  have hc1 : ((0 + n₁).choose 0 : ℝ) = 1 := by simp
  have hc2 : ((n₂ + 0).choose n₂ : ℝ) = 1 := by simp
  rw [hc1, hc2, one_mul, one_mul]
  have hinner :
      (∫ θ in (0 : ℝ)..1, θ ^ 0 * (1 - θ) ^ n₁ * ∫ q in (0 : ℝ)..θ, q ^ n₂ * (1 - q) ^ 0) =
        (1 / ((n₂ : ℝ) + 1)) *
          ProbabilityTheory.beta ((n₂ + 1 : ℕ) + 1) ((n₁ : ℝ) + 1) := by
    have hcongr :
        (∫ θ in (0 : ℝ)..1, θ ^ 0 * (1 - θ) ^ n₁ * ∫ q in (0 : ℝ)..θ, q ^ n₂ * (1 - q) ^ 0) =
          (1 / ((n₂ : ℝ) + 1)) *
            ∫ θ in (0 : ℝ)..1,
              θ ^ (((n₂ + 1 : ℕ) : ℝ) + 1 - 1) * (1 - θ) ^ (((n₁ : ℝ) + 1) - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hq : (∫ q in (0 : ℝ)..θ, q ^ n₂ * (1 - q) ^ 0) = θ ^ (n₂ + 1) / ((n₂ : ℝ) + 1) := by
        simp only [pow_zero, mul_one, integral_pow, zero_pow (Nat.succ_ne_zero n₂), sub_zero]
      rw [hq, rpow_natCast_sub_one_real, rpow_natCast_sub_one_real, pow_zero, one_mul]
      ring
    rw [hcongr, TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by positivity)]
  rw [hinner, ProbabilityTheory.beta]
  have hG1 : Real.Gamma (((n₂ + 1 : ℕ) : ℝ) + 1) = ((n₂ + 1).factorial : ℝ) :=
    Real.Gamma_nat_eq_factorial (n₂ + 1)
  have hG2 : Real.Gamma ((n₁ : ℝ) + 1) = (n₁.factorial : ℝ) :=
    Real.Gamma_nat_eq_factorial n₁
  have hG12_eq : (((n₂ + 1 : ℕ) : ℝ) + 1) + ((n₁ : ℝ) + 1) =
      ((n₁ + n₂ + 2 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  have hG12 : Real.Gamma ((((n₂ + 1 : ℕ) : ℝ) + 1) + ((n₁ : ℝ) + 1)) =
      ((n₁ + n₂ + 2).factorial : ℝ) := by
    rw [hG12_eq, Real.Gamma_nat_eq_factorial (n₁ + n₂ + 2)]
  rw [hG1, hG2, hG12]
  have hchoose_nat : (n₁ + n₂).choose n₁ * n₁.factorial * n₂.factorial = (n₁ + n₂).factorial := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n₁ n₂)
  have hfact_nat :
      (n₁ + n₂ + 2).factorial =
        (n₁ + n₂ + 1) * (n₁ + n₂ + 2) * ((n₁ + n₂).choose n₁ * n₁.factorial * n₂.factorial) := by
    rw [hchoose_nat, Nat.factorial_succ (n₁ + n₂ + 1), Nat.factorial_succ (n₁ + n₂)]
    ring
  have hfact_real :
      ((n₁ + n₂ + 2).factorial : ℝ) =
        ((n₁ + n₂ + 1 : ℝ) * (n₁ + n₂ + 2 : ℝ)) *
          (((n₁ + n₂).choose n₁ : ℝ) * (n₁.factorial : ℝ) * (n₂.factorial : ℝ)) := by
    exact_mod_cast hfact_nat
  have hsucc_nat : (n₂ + 1).factorial = (n₂ + 1) * n₂.factorial := Nat.factorial_succ n₂
  have hsucc_real : ((n₂ + 1).factorial : ℝ) = ((n₂ : ℝ) + 1) * (n₂.factorial : ℝ) := by
    exact_mod_cast hsucc_nat
  rw [hfact_real, hsucc_real]
  have hn1_pos : (n₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n₁)
  have hn2_pos : (n₂.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n₂)
  have hn21_pos : (n₂ : ℝ) + 1 ≠ 0 := by positivity
  have hsum1 : (n₁ + n₂ + 1 : ℝ) ≠ 0 := by positivity
  have hsum2 : (n₁ + n₂ + 2 : ℝ) ≠ 0 := by positivity
  have hch_ne : ((n₁ + n₂).choose n₁ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right n₁ n₂)).ne'
  field_simp

/-! ### Binomial identities (`Notes 6.3 and 7.4`) -/

/-- Binomial identity from `arXiv:2110.14315v1`, Note 6.3 (first identity):
`((s₁ + f₁).choose (s₁ + 1)) * ((s₁ + 1) / f₁) = (s₁ + f₁).choose s₁` for `1 ≤ f₁`. -/
theorem choose_add_one_mul_div_eq_choose (s₁ f₁ : ℕ) (hf₁ : 1 ≤ f₁) :
    ((s₁ + f₁).choose (s₁ + 1) : ℝ) * (((s₁ : ℝ) + 1) / (f₁ : ℝ)) =
      ((s₁ + f₁).choose s₁ : ℝ) := by
  rw [choose_add_one_eq_mul_choose hf₁]
  have hf1_ne : (f₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs1_ne : (s₁ : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Binomial identity from `arXiv:2110.14315v1`, Note 6.3 (second identity):
`((s₁ + f₁).choose (s₁ + 1)) / f₁ = ((s₁ + f₁ + 1).choose (s₁ + 1)) / (s₁ + f₁ + 1)`
for `1 ≤ f₁`. -/
theorem choose_add_one_div_eq_div_choose_succ (s₁ f₁ : ℕ) (hf₁ : 1 ≤ f₁) :
    ((s₁ + f₁).choose (s₁ + 1) : ℝ) / (f₁ : ℝ) =
      ((s₁ + f₁ + 1).choose (s₁ + 1) : ℝ) / ((s₁ + f₁ + 1 : ℕ) : ℝ) := by
  have h1 : (s₁ + f₁).choose (s₁ + 1) * (s₁ + 1) = (s₁ + f₁).choose s₁ * f₁ := by
    have h := Nat.choose_succ_right_eq (s₁ + f₁) s₁
    have hsub : s₁ + f₁ - s₁ = f₁ := Nat.add_sub_cancel_left s₁ f₁
    rw [hsub] at h
    omega
  have h2 : (s₁ + f₁ + 1) * (s₁ + f₁).choose s₁ = (s₁ + f₁ + 1).choose (s₁ + 1) * (s₁ + 1) :=
    Nat.add_one_mul_choose_eq (s₁ + f₁) s₁
  have hnat :
      (s₁ + f₁).choose (s₁ + 1) * (s₁ + f₁ + 1) = (s₁ + f₁ + 1).choose (s₁ + 1) * f₁ := by
    have hmul :
        (s₁ + 1) * ((s₁ + f₁).choose (s₁ + 1) * (s₁ + f₁ + 1)) =
          (s₁ + 1) * ((s₁ + f₁ + 1).choose (s₁ + 1) * f₁) := by
      calc
        (s₁ + 1) * ((s₁ + f₁).choose (s₁ + 1) * (s₁ + f₁ + 1)) =
            ((s₁ + f₁).choose (s₁ + 1) * (s₁ + 1)) * (s₁ + f₁ + 1) := by ring
        _ = ((s₁ + f₁).choose s₁ * f₁) * (s₁ + f₁ + 1) := by rw [h1]
        _ = ((s₁ + f₁ + 1) * (s₁ + f₁).choose s₁) * f₁ := by ring
        _ = ((s₁ + f₁ + 1).choose (s₁ + 1) * (s₁ + 1)) * f₁ := by rw [h2]
        _ = (s₁ + 1) * ((s₁ + f₁ + 1).choose (s₁ + 1) * f₁) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos s₁) hmul
  have hreal :
      ((s₁ + f₁).choose (s₁ + 1) : ℝ) * ((s₁ + f₁ + 1 : ℕ) : ℝ) =
        ((s₁ + f₁ + 1).choose (s₁ + 1) : ℝ) * (f₁ : ℝ) := by
    exact_mod_cast hnat
  have hf1_ne : (f₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htot_ne : ((s₁ + f₁ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hf1_ne htot_ne]
  exact hreal

/-- Binomial identity from `arXiv:2110.14315v1`, Note 7.4 (first identity):
`((s₂ + f₂).choose (s₂ - 1)) * ((f₂ + 1) / s₂) = (s₂ + f₂).choose s₂` for `1 ≤ s₂`. -/
theorem choose_sub_one_mul_div_eq_choose (s₂ f₂ : ℕ) (hs₂ : 1 ≤ s₂) :
    ((s₂ + f₂).choose (s₂ - 1) : ℝ) * (((f₂ : ℝ) + 1) / (s₂ : ℝ)) =
      ((s₂ + f₂).choose s₂ : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s₂ ≠ 0)
  have hsum : k + 1 + f₂ = k + (f₂ + 1) := by omega
  have hsub : k + 1 - 1 = k := rfl
  rw [hsum, hsub, choose_add_one_eq_mul_choose (s := k) (f := f₂ + 1) (by omega)]
  push_cast
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hf_ne : (f₂ : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Binomial identity from `arXiv:2110.14315v1`, Note 7.4 (second identity):
`((s₂ + f₂).choose (s₂ - 1)) / s₂ = ((s₂ + f₂ + 1).choose s₂) / (s₂ + f₂ + 1)`
for `1 ≤ s₂`. -/
theorem choose_sub_one_div_eq_div_choose_succ (s₂ f₂ : ℕ) (hs₂ : 1 ≤ s₂) :
    ((s₂ + f₂).choose (s₂ - 1) : ℝ) / (s₂ : ℝ) =
      ((s₂ + f₂ + 1).choose s₂ : ℝ) / ((s₂ + f₂ + 1 : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s₂ ≠ 0)
  have hsub : k + 1 - 1 = k := rfl
  rw [hsub]
  have hnat :
      (k + 1 + f₂).choose k * (k + 1 + f₂ + 1) = (k + 1 + f₂ + 1).choose (k + 1) * (k + 1) := by
    have h := Nat.add_one_mul_choose_eq (k + 1 + f₂) k
    linarith
  have hreal :
      ((k + 1 + f₂).choose k : ℝ) * ((k + 1 + f₂ + 1 : ℕ) : ℝ) =
        ((k + 1 + f₂ + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have htot_ne : ((k + 1 + f₂ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hk_ne htot_ne]
  exact hreal

/-! ### Iterative recurrences (`Proofs 6 and 7`) -/

private lemma twoSidedTwoByMProb_two_eq (s₁ f₁ s₂ f₂ : ℕ) :
    twoSidedTwoByMProb ![s₁, s₂] ![f₁, f₂] =
      ((s₁ + f₁).choose s₁ : ℝ) * ((s₂ + f₂).choose s₂ : ℝ) *
        ∫ θ in (0 : ℝ)..1, θ ^ (s₁ + s₂) * (1 - θ) ^ (f₁ + f₂) := by
  rw [twoSidedTwoByMProb_def]
  simp [Fin.prod_univ_two, Fin.sum_univ_two]

/-- First iterative recurrence for one-sided $2 \times 2$ probabilities when shifting one trial
in the first group from failure to success (`arXiv:2110.14315v1`, equation `(5)` and
Supplementary Proof 6). -/
theorem oneSidedTwoByTwoProb_step_left (s₁ f₁ s₂ f₂ : ℕ) (hf₁ : 1 ≤ f₁) :
    oneSidedTwoByTwoProb (s₁ + 1) (f₁ - 1) s₂ f₂ =
      oneSidedTwoByTwoProb s₁ f₁ s₂ f₂ +
        twoSidedTwoByMProb ![s₁ + 1, s₂] ![f₁, f₂] / ((s₁ + f₁ + 1 : ℕ) : ℝ) := by
  let F : ℝ → ℝ := fun θ ↦ ∫ q in (0 : ℝ)..θ, q ^ s₂ * (1 - q) ^ f₂
  have hcont_inner : Continuous (fun q : ℝ ↦ q ^ s₂ * (1 - q) ^ f₂) := by fun_prop
  have hF : ∀ θ : ℝ, HasDerivAt F (θ ^ s₂ * (1 - θ) ^ f₂) θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right
      (hcont_inner.intervalIntegrable 0 θ)
      (hcont_inner.stronglyMeasurableAtFilter _ _)
      hcont_inner.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  let u : ℝ → ℝ := fun θ ↦ θ ^ (s₁ + 1) * F θ
  let u' : ℝ → ℝ := fun θ ↦
    ((s₁ : ℝ) + 1) * θ ^ s₁ * F θ + θ ^ (s₁ + 1) * (θ ^ s₂ * (1 - θ) ^ f₂)
  let v : ℝ → ℝ := fun θ ↦ -((1 - θ) ^ f₁ / (f₁ : ℝ))
  let v' : ℝ → ℝ := fun θ ↦ (1 - θ) ^ (f₁ - 1)
  have hf1_ne : (f₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' θ) θ := by
    intro θ _
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ (s₁ + 1)) (((s₁ : ℝ) + 1) * θ ^ s₁) θ := by
      simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (s₁ + 1) θ
    exact hp.mul (hF θ)
  have hv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) θ := (hasDerivAt_id θ).const_sub 1
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ f₁) ((f₁ : ℝ) * (1 - θ) ^ (f₁ - 1) * (-1)) θ :=
      (hasDerivAt_pow f₁ (1 - θ)).comp θ h1
    have h3 : HasDerivAt v (-((f₁ : ℝ) * (1 - θ) ^ (f₁ - 1) * (-1) / (f₁ : ℝ))) θ :=
      (h2.div_const (f₁ : ℝ)).neg
    have hval : -((f₁ : ℝ) * (1 - θ) ^ (f₁ - 1) * (-1) / (f₁ : ℝ)) = v' θ := by
      dsimp [v']
      field_simp
    rwa [hval] at h3
  have hu'_int : IntervalIntegrable u' MeasureTheory.volume 0 1 := by
    have hc : Continuous u' := by
      dsimp [u']
      fun_prop
    exact hc.intervalIntegrable 0 1
  have hv'_int : IntervalIntegrable v' MeasureTheory.volume 0 1 := by
    have hc : Continuous v' := by
      dsimp [v']
      fun_prop
    exact hc.intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hu0 : u 0 = 0 := by
    simp [u, zero_pow (Nat.succ_ne_zero s₁)]
  have hv1 : v 1 = 0 := by
    simp [v, zero_pow (by omega : f₁ ≠ 0)]
  have hint_eq :
      (∫ θ in (0 : ℝ)..1, θ ^ (s₁ + 1) * (1 - θ) ^ (f₁ - 1) * F θ) =
        (((s₁ : ℝ) + 1) / (f₁ : ℝ)) * (∫ θ in (0 : ℝ)..1, θ ^ s₁ * (1 - θ) ^ f₁ * F θ) +
          (1 / (f₁ : ℝ)) * ∫ θ in (0 : ℝ)..1, θ ^ (s₁ + 1 + s₂) * (1 - θ) ^ (f₁ + f₂) := by
    have h_lhs :
        (∫ θ in (0 : ℝ)..1, θ ^ (s₁ + 1) * (1 - θ) ^ (f₁ - 1) * F θ) =
          ∫ θ in (0 : ℝ)..1, u θ * v' θ := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp [u, v']
      ring
    have h_rhs :
        -(∫ θ in (0 : ℝ)..1, u' θ * v θ) =
          (((s₁ : ℝ) + 1) / (f₁ : ℝ)) * (∫ θ in (0 : ℝ)..1, θ ^ s₁ * (1 - θ) ^ f₁ * F θ) +
            (1 / (f₁ : ℝ)) * ∫ θ in (0 : ℝ)..1, θ ^ (s₁ + 1 + s₂) * (1 - θ) ^ (f₁ + f₂) := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        dsimp [u', v]
        rw [pow_add θ (s₁ + 1) s₂, pow_add (1 - θ) f₁ f₂]
        ring
      · have hc1 : Continuous (fun θ : ℝ ↦
            (((s₁ : ℝ) + 1) / (f₁ : ℝ)) * (θ ^ s₁ * (1 - θ) ^ f₁ * F θ)) := by fun_prop
        exact hc1.intervalIntegrable 0 1
      · have hc2 : Continuous (fun θ : ℝ ↦
            (1 / (f₁ : ℝ)) * (θ ^ (s₁ + 1 + s₂) * (1 - θ) ^ (f₁ + f₂))) := by fun_prop
        exact hc2.intervalIntegrable 0 1
    rw [h_lhs, hibp, hu0, hv1, mul_zero, zero_mul, sub_self, zero_sub, h_rhs]
  have hsum_sf : s₁ + 1 + (f₁ - 1) = s₁ + f₁ := by omega
  rw [oneSidedTwoByTwoProb_def, oneSidedTwoByTwoProb_def, twoSidedTwoByMProb_two_eq, hsum_sf]
  change ((s₁ + f₁).choose (s₁ + 1) : ℝ) * ((s₂ + f₂).choose s₂ : ℝ) *
      (∫ θ in (0 : ℝ)..1, θ ^ (s₁ + 1) * (1 - θ) ^ (f₁ - 1) * F θ) =
    ((s₁ + f₁).choose s₁ : ℝ) * ((s₂ + f₂).choose s₂ : ℝ) *
      (∫ θ in (0 : ℝ)..1, θ ^ s₁ * (1 - θ) ^ f₁ * F θ) +
    ((s₁ + 1 + f₁).choose (s₁ + 1) : ℝ) * ((s₂ + f₂).choose s₂ : ℝ) *
      (∫ θ in (0 : ℝ)..1, θ ^ (s₁ + 1 + s₂) * (1 - θ) ^ (f₁ + f₂)) /
      ((s₁ + f₁ + 1 : ℕ) : ℝ)
  rw [hint_eq]
  have hnote4a := choose_add_one_mul_div_eq_choose s₁ f₁ hf₁
  have hnote4b := choose_add_one_div_eq_div_choose_succ s₁ f₁ hf₁
  have hadd1 : s₁ + 1 + f₁ = s₁ + f₁ + 1 := by omega
  rw [hadd1]
  calc
    ((s₁ + f₁).choose (s₁ + 1) : ℝ) * ((s₂ + f₂).choose s₂ : ℝ) *
        ((((s₁ : ℝ) + 1) / (f₁ : ℝ)) * (∫ θ in (0 : ℝ)..1, θ ^ s₁ * (1 - θ) ^ f₁ * F θ) +
          (1 / (f₁ : ℝ)) * ∫ θ in (0 : ℝ)..1, θ ^ (s₁ + 1 + s₂) * (1 - θ) ^ (f₁ + f₂)) =
      (((s₁ + f₁).choose (s₁ + 1) : ℝ) * (((s₁ : ℝ) + 1) / (f₁ : ℝ))) *
          ((s₂ + f₂).choose s₂ : ℝ) * (∫ θ in (0 : ℝ)..1, θ ^ s₁ * (1 - θ) ^ f₁ * F θ) +
        (((s₁ + f₁).choose (s₁ + 1) : ℝ) / (f₁ : ℝ)) *
          ((s₂ + f₂).choose s₂ : ℝ) *
          (∫ θ in (0 : ℝ)..1, θ ^ (s₁ + 1 + s₂) * (1 - θ) ^ (f₁ + f₂)) := by
      ring
    _ = ((s₁ + f₁).choose s₁ : ℝ) * ((s₂ + f₂).choose s₂ : ℝ) *
          (∫ θ in (0 : ℝ)..1, θ ^ s₁ * (1 - θ) ^ f₁ * F θ) +
        ((s₁ + f₁ + 1).choose (s₁ + 1) : ℝ) * ((s₂ + f₂).choose s₂ : ℝ) *
          (∫ θ in (0 : ℝ)..1, θ ^ (s₁ + 1 + s₂) * (1 - θ) ^ (f₁ + f₂)) /
          ((s₁ + f₁ + 1 : ℕ) : ℝ) := by
      rw [hnote4a, hnote4b]
      ring

private lemma choose_mul_beta_step_right (s₂ f₂ : ℕ) (hs₂ : 1 ≤ s₂) :
    ((s₂ - 1 + (f₂ + 1)).choose (s₂ - 1) : ℝ) *
        ProbabilityTheory.beta (((s₂ - 1 : ℕ) : ℝ) + 1) (((f₂ + 1 : ℕ) : ℝ) + 1) =
      ((s₂ + f₂).choose s₂ : ℝ) *
        ProbabilityTheory.beta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) := by
  have hsum : s₂ - 1 + (f₂ + 1) = s₂ + f₂ := by omega
  have hs2_cast : ((s₂ - 1 : ℕ) : ℝ) + 1 = (s₂ : ℝ) := by
    rw [Nat.cast_sub hs₂]
    ring
  have hf2_cast : ((f₂ + 1 : ℕ) : ℝ) + 1 = ((f₂ : ℝ) + 1) + 1 := by
    push_cast
    ring
  rw [hsum, hs2_cast, hf2_cast]
  have hb1 :
      ProbabilityTheory.beta (s₂ : ℝ) (((f₂ : ℝ) + 1) + 1) =
        ((f₂ : ℝ) + 1) / ((s₂ : ℝ) + ((f₂ : ℝ) + 1)) *
          ProbabilityTheory.beta (s₂ : ℝ) ((f₂ : ℝ) + 1) := by
    rw [ProbabilityTheory.beta_comm (s₂ : ℝ) (((f₂ : ℝ) + 1) + 1),
      ProbabilityTheory.beta_add_one_left (by positivity) (by positivity),
      ProbabilityTheory.beta_comm ((f₂ : ℝ) + 1) (s₂ : ℝ), add_comm ((f₂ : ℝ) + 1) (s₂ : ℝ)]
  have hb2 :
      ProbabilityTheory.beta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) =
        (s₂ : ℝ) / ((s₂ : ℝ) + ((f₂ : ℝ) + 1)) *
          ProbabilityTheory.beta (s₂ : ℝ) ((f₂ : ℝ) + 1) :=
    ProbabilityTheory.beta_add_one_left (by positivity) (by positivity)
  rw [hb1, hb2, ← choose_sub_one_mul_div_eq_choose s₂ f₂ hs₂]
  have hs2_ne : (s₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htot_ne : (s₂ : ℝ) + ((f₂ : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- Second iterative recurrence for one-sided $2 \times 2$ probabilities when shifting one trial
in the second group from success to failure (`arXiv:2110.14315v1`, equation `(5)` and
Supplementary Proof 7). -/
theorem oneSidedTwoByTwoProb_step_right (s₁ f₁ s₂ f₂ : ℕ) (hs₂ : 1 ≤ s₂) :
    oneSidedTwoByTwoProb s₁ f₁ (s₂ - 1) (f₂ + 1) =
      oneSidedTwoByTwoProb s₁ f₁ s₂ f₂ +
        twoSidedTwoByMProb ![s₁, s₂] ![f₁, f₂ + 1] / ((s₂ + f₂ + 1 : ℕ) : ℝ) := by
  rw [oneSidedTwoByTwoProb_eq_integral_regularizedIncompleteBeta s₁ f₁ (s₂ - 1) (f₂ + 1),
    oneSidedTwoByTwoProb_eq_integral_regularizedIncompleteBeta s₁ f₁ s₂ f₂,
    twoSidedTwoByMProb_two_eq]
  have hmul :
      ((s₁ + f₁).choose s₁ : ℝ) * ((s₂ - 1 + (f₂ + 1)).choose (s₂ - 1) : ℝ) *
          ProbabilityTheory.beta (((s₂ - 1 : ℕ) : ℝ) + 1) (((f₂ + 1 : ℕ) : ℝ) + 1) =
        ((s₁ + f₁).choose s₁ : ℝ) * ((s₂ + f₂).choose s₂ : ℝ) *
          ProbabilityTheory.beta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) := by
    rw [mul_assoc ((s₁ + f₁).choose s₁ : ℝ), choose_mul_beta_step_right s₂ f₂ hs₂, ← mul_assoc]
  rw [hmul]
  have hs2_cast : ((s₂ - 1 : ℕ) : ℝ) + 1 = (s₂ : ℝ) := by
    rw [Nat.cast_sub hs₂]
    ring
  have hf2_cast : ((f₂ + 1 : ℕ) : ℝ) + 1 = ((f₂ : ℝ) + 1) + 1 := by
    push_cast
    ring
  rw [hs2_cast, hf2_cast]
  set C : ℝ := ((s₂ + f₂).choose s₂ : ℝ) * ProbabilityTheory.beta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1)
  have hcont1 : Continuous (fun θ : ℝ ↦
      θ ^ s₁ * (1 - θ) ^ f₁ *
        TauCeti.regularizedIncompleteBeta (s₂ : ℝ) (((f₂ : ℝ) + 1) + 1) θ) := by
    have hrib := TauCeti.continuous_regularizedIncompleteBeta (a := (s₂ : ℝ))
      (b := ((f₂ : ℝ) + 1) + 1) (by positivity)
    fun_prop
  have hcont2 : Continuous (fun θ : ℝ ↦
      θ ^ s₁ * (1 - θ) ^ f₁ *
        TauCeti.regularizedIncompleteBeta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) θ) := by
    have hrib := TauCeti.continuous_regularizedIncompleteBeta (a := (s₂ : ℝ) + 1)
      (b := (f₂ : ℝ) + 1) (by positivity)
    fun_prop
  have hdiff_int :
      (∫ θ in (0 : ℝ)..1,
          θ ^ s₁ * (1 - θ) ^ f₁ *
            TauCeti.regularizedIncompleteBeta (s₂ : ℝ) (((f₂ : ℝ) + 1) + 1) θ) -
        (∫ θ in (0 : ℝ)..1,
          θ ^ s₁ * (1 - θ) ^ f₁ *
            TauCeti.regularizedIncompleteBeta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) θ) =
      (Real.Gamma ((s₂ : ℝ) + ((f₂ : ℝ) + 1) + 1) /
          (Real.Gamma ((s₂ : ℝ) + 1) * Real.Gamma (((f₂ : ℝ) + 1) + 1))) *
        ∫ θ in (0 : ℝ)..1, θ ^ (s₁ + s₂) * (1 - θ) ^ (f₁ + (f₂ + 1)) := by
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1)
        (hcont2.intervalIntegrable 0 1), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hθ
    have hrib_diff := TauCeti.regularizedIncompleteBeta_add_one_right_sub_add_one_left
      (a := (s₂ : ℝ)) (b := (f₂ : ℝ) + 1) (by positivity) (by positivity) hθ.1 hθ.2
    have hpow1 : θ ^ (s₂ : ℝ) = θ ^ s₂ := Real.rpow_natCast θ s₂
    have hpow2 : (1 - θ) ^ ((f₂ : ℝ) + 1) = (1 - θ) ^ (f₂ + 1) := by
      have hexp : ((f₂ : ℝ) + 1) = ((f₂ + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    calc
      θ ^ s₁ * (1 - θ) ^ f₁ *
          TauCeti.regularizedIncompleteBeta (s₂ : ℝ) (((f₂ : ℝ) + 1) + 1) θ -
        θ ^ s₁ * (1 - θ) ^ f₁ *
          TauCeti.regularizedIncompleteBeta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) θ =
        θ ^ s₁ * (1 - θ) ^ f₁ *
          (TauCeti.regularizedIncompleteBeta (s₂ : ℝ) (((f₂ : ℝ) + 1) + 1) θ -
            TauCeti.regularizedIncompleteBeta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) θ) := by ring
      _ = θ ^ s₁ * (1 - θ) ^ f₁ *
          (Real.Gamma ((s₂ : ℝ) + ((f₂ : ℝ) + 1) + 1) /
            (Real.Gamma ((s₂ : ℝ) + 1) * Real.Gamma (((f₂ : ℝ) + 1) + 1)) *
            (θ ^ (s₂ : ℝ) * (1 - θ) ^ ((f₂ : ℝ) + 1))) := by rw [hrib_diff]
      _ = Real.Gamma ((s₂ : ℝ) + ((f₂ : ℝ) + 1) + 1) /
          (Real.Gamma ((s₂ : ℝ) + 1) * Real.Gamma (((f₂ : ℝ) + 1) + 1)) *
          (θ ^ (s₁ + s₂) * (1 - θ) ^ (f₁ + (f₂ + 1))) := by
        rw [hpow1, hpow2, pow_add θ s₁ s₂, pow_add (1 - θ) f₁ (f₂ + 1)]
        ring
  have hC_gamma :
      C * (Real.Gamma ((s₂ : ℝ) + ((f₂ : ℝ) + 1) + 1) /
        (Real.Gamma ((s₂ : ℝ) + 1) * Real.Gamma (((f₂ : ℝ) + 1) + 1))) =
        ((s₂ + f₂ + 1).choose s₂ : ℝ) / ((s₂ + f₂ + 1 : ℕ) : ℝ) := by
    have hC_eq :
        C = ((s₂ + f₂).choose (s₂ - 1) : ℝ) *
          ProbabilityTheory.beta (s₂ : ℝ) (((f₂ : ℝ) + 1) + 1) := by
      have h := choose_mul_beta_step_right s₂ f₂ hs₂
      have hsum : s₂ - 1 + (f₂ + 1) = s₂ + f₂ := by omega
      rw [hsum, hs2_cast, hf2_cast] at h
      exact h.symm
    rw [hC_eq, ProbabilityTheory.beta, Real.Gamma_add_one (by positivity : (s₂ : ℝ) ≠ 0)]
    have hG1 : Real.Gamma (s₂ : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG2 : Real.Gamma (((f₂ : ℝ) + 1) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG12 : Real.Gamma ((s₂ : ℝ) + (((f₂ : ℝ) + 1) + 1)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG_arg : ((s₂ : ℝ) + ((f₂ : ℝ) + 1) + 1) = ((s₂ : ℝ) + (((f₂ : ℝ) + 1) + 1)) := by ring
    rw [hG_arg, ← choose_sub_one_div_eq_div_choose_succ s₂ f₂ hs₂]
    have hs2_ne : (s₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hsub_eq :
      ((s₁ + f₁).choose s₁ : ℝ) * C *
          (∫ θ in (0 : ℝ)..1,
            θ ^ s₁ * (1 - θ) ^ f₁ *
              TauCeti.regularizedIncompleteBeta (s₂ : ℝ) (((f₂ : ℝ) + 1) + 1) θ) -
        ((s₁ + f₁).choose s₁ : ℝ) * C *
          (∫ θ in (0 : ℝ)..1,
            θ ^ s₁ * (1 - θ) ^ f₁ *
              TauCeti.regularizedIncompleteBeta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) θ) =
      ((s₁ + f₁).choose s₁ : ℝ) * ((s₂ + (f₂ + 1)).choose s₂ : ℝ) *
        (∫ θ in (0 : ℝ)..1, θ ^ (s₁ + s₂) * (1 - θ) ^ (f₁ + (f₂ + 1))) /
        ((s₂ + f₂ + 1 : ℕ) : ℝ) := by
    have hcomb : s₂ + (f₂ + 1) = s₂ + f₂ + 1 := by omega
    rw [← mul_sub, hdiff_int, ← mul_assoc, mul_assoc ((s₁ + f₁).choose s₁ : ℝ) C, hC_gamma, hcomb]
    ring
  linarith

/-! ### Positivity, monotonicity, and normalization -/

/-- Every unnormalized one-sided $2 \times 2$ probability is strictly positive. -/
theorem oneSidedTwoByTwoProb_pos (s₁ f₁ s₂ f₂ : ℕ) :
    0 < oneSidedTwoByTwoProb s₁ f₁ s₂ f₂ := by
  rw [oneSidedTwoByTwoProb_eq_integral_regularizedIncompleteBeta]
  have hc1 : (0 : ℝ) < ((s₁ + f₁).choose s₁ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right s₁ f₁))
  have hc2 : (0 : ℝ) < ((s₂ + f₂).choose s₂ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right s₂ f₂))
  have hbeta : (0 : ℝ) < ProbabilityTheory.beta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) :=
    ProbabilityTheory.beta_pos (by positivity) (by positivity)
  refine mul_pos (mul_pos (mul_pos hc1 hc2) hbeta) ?_
  let g : ℝ → ℝ := fun θ ↦
    θ ^ s₁ * (1 - θ) ^ f₁ *
      TauCeti.regularizedIncompleteBeta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) θ
  have hg_cont : Continuous g := by
    have hrib := TauCeti.continuous_regularizedIncompleteBeta (a := (s₂ : ℝ) + 1)
      (b := (f₂ : ℝ) + 1) (by positivity)
    dsimp [g]
    fun_prop
  have hg_nonneg : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g θ := by
    intro θ hθ
    dsimp [g]
    have h1 : 0 ≤ θ ^ s₁ := pow_nonneg hθ.1.le s₁
    have h2 : 0 ≤ (1 - θ) ^ f₁ := pow_nonneg (sub_nonneg.mpr hθ.2) f₁
    have h3 : 0 ≤ TauCeti.regularizedIncompleteBeta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) θ :=
      TauCeti.regularizedIncompleteBeta_nonneg _ _ _
    positivity
  have hg_half : 0 < g (1 / 2) := by
    dsimp [g]
    have hrib_pos :
        0 < TauCeti.regularizedIncompleteBeta ((s₂ : ℝ) + 1) ((f₂ : ℝ) + 1) (1 / 2) :=
      (TauCeti.regularizedIncompleteBeta_pos_iff (by positivity) (by positivity)).mpr
        (by norm_num)
    positivity
  exact intervalIntegral.integral_pos zero_lt_one hg_cont.continuousOn hg_nonneg
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hg_half⟩

/-- Every unnormalized one-sided $2 \times 2$ probability is nonnegative. -/
theorem oneSidedTwoByTwoProb_nonneg (s₁ f₁ s₂ f₂ : ℕ) :
    0 ≤ oneSidedTwoByTwoProb s₁ f₁ s₂ f₂ :=
  (oneSidedTwoByTwoProb_pos s₁ f₁ s₂ f₂).le

/-- Every normalized one-sided $2 \times 2$ probability is strictly positive. -/
theorem oneSidedTwoByTwoNormProb_pos (s₁ f₁ s₂ f₂ : ℕ) :
    0 < oneSidedTwoByTwoNormProb s₁ f₁ s₂ f₂ := by
  rw [oneSidedTwoByTwoNormProb_apply]
  linarith [oneSidedTwoByTwoProb_pos s₁ f₁ s₂ f₂]

/-- Every normalized one-sided $2 \times 2$ probability is nonnegative. -/
theorem oneSidedTwoByTwoNormProb_nonneg (s₁ f₁ s₂ f₂ : ℕ) :
    0 ≤ oneSidedTwoByTwoNormProb s₁ f₁ s₂ f₂ :=
  (oneSidedTwoByTwoNormProb_pos s₁ f₁ s₂ f₂).le

/-- Shifting one trial in the first group from failure to success does not decrease the one-sided
$2 \times 2$ probability (`arXiv:2110.14315v1`, Section "Methods: Calculation of p-values"). -/
theorem oneSidedTwoByTwoProb_le_step_left (s₁ f₁ s₂ f₂ : ℕ) (hf₁ : 1 ≤ f₁) :
    oneSidedTwoByTwoProb s₁ f₁ s₂ f₂ ≤ oneSidedTwoByTwoProb (s₁ + 1) (f₁ - 1) s₂ f₂ := by
  rw [oneSidedTwoByTwoProb_step_left s₁ f₁ s₂ f₂ hf₁]
  have hpos : 0 < twoSidedTwoByMProb ![s₁ + 1, s₂] ![f₁, f₂] / ((s₁ + f₁ + 1 : ℕ) : ℝ) :=
    div_pos (twoSidedTwoByMProb_pos _ _) (by positivity)
  linarith

/-- Shifting one trial in the second group from success to failure does not decrease the one-sided
$2 \times 2$ probability (`arXiv:2110.14315v1`, Section "Methods: Calculation of p-values"). -/
theorem oneSidedTwoByTwoProb_le_step_right (s₁ f₁ s₂ f₂ : ℕ) (hs₂ : 1 ≤ s₂) :
    oneSidedTwoByTwoProb s₁ f₁ s₂ f₂ ≤ oneSidedTwoByTwoProb s₁ f₁ (s₂ - 1) (f₂ + 1) := by
  rw [oneSidedTwoByTwoProb_step_right s₁ f₁ s₂ f₂ hs₂]
  have hpos : 0 < twoSidedTwoByMProb ![s₁, s₂] ![f₁, f₂ + 1] / ((s₂ + f₂ + 1 : ℕ) : ℝ) :=
    div_pos (twoSidedTwoByMProb_pos _ _) (by positivity)
  linarith

/-- Global grid monotonicity of one-sided $2 \times 2$ probabilities for fixed column marginals
`n₁`, `n₂`: increasing `s₁` or decreasing `s₂` never lowers the probability
(`arXiv:2110.14315v1`, Section "Methods: Calculation of p-values"). -/
theorem oneSidedTwoByTwoProb_mono_grid {n₁ n₂ s₁ s₁' s₂ s₂' : ℕ}
    (hs₁ : s₁ ≤ s₁') (hs₁' : s₁' ≤ n₁) (hs₂' : s₂' ≤ s₂) (hs₂ : s₂ ≤ n₂) :
    oneSidedTwoByTwoProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) ≤
      oneSidedTwoByTwoProb s₁' (n₁ - s₁') s₂' (n₂ - s₂') := by
  have hleft : ∀ t₂ : ℕ,
      oneSidedTwoByTwoProb s₁ (n₁ - s₁) t₂ (n₂ - t₂) ≤
        oneSidedTwoByTwoProb s₁' (n₁ - s₁') t₂ (n₂ - t₂) := by
    intro t₂
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs₁
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : s₁ + k ≤ n₁ := by omega
      have hf_pos : 1 ≤ n₁ - (s₁ + k) := by omega
      have hsub : n₁ - (s₁ + k) - 1 = n₁ - (s₁ + (k + 1)) := by omega
      calc
        oneSidedTwoByTwoProb s₁ (n₁ - s₁) t₂ (n₂ - t₂) ≤
            oneSidedTwoByTwoProb (s₁ + k) (n₁ - (s₁ + k)) t₂ (n₂ - t₂) :=
          ih (Nat.le_add_right s₁ k) hk_le
        _ ≤ oneSidedTwoByTwoProb (s₁ + k + 1) (n₁ - (s₁ + k) - 1) t₂ (n₂ - t₂) :=
            oneSidedTwoByTwoProb_le_step_left (s₁ + k) (n₁ - (s₁ + k)) t₂ (n₂ - t₂) hf_pos
        _ = oneSidedTwoByTwoProb (s₁ + (k + 1)) (n₁ - (s₁ + (k + 1))) t₂ (n₂ - t₂) := by
            rw [Nat.add_assoc, hsub]
  have hright :
      oneSidedTwoByTwoProb s₁' (n₁ - s₁') s₂ (n₂ - s₂) ≤
        oneSidedTwoByTwoProb s₁' (n₁ - s₁') s₂' (n₂ - s₂') := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hs₂'
    induction l with
    | zero => simp
    | succ l ih =>
      have hl_le : s₂' + l ≤ n₂ := by omega
      have hs_pos : 1 ≤ s₂' + (l + 1) := by omega
      have hsub : s₂' + (l + 1) - 1 = s₂' + l := by omega
      have hadd : n₂ - (s₂' + (l + 1)) + 1 = n₂ - (s₂' + l) := by omega
      calc
        oneSidedTwoByTwoProb s₁' (n₁ - s₁') (s₂' + (l + 1)) (n₂ - (s₂' + (l + 1))) ≤
            oneSidedTwoByTwoProb s₁' (n₁ - s₁')
              (s₂' + (l + 1) - 1) (n₂ - (s₂' + (l + 1)) + 1) :=
          oneSidedTwoByTwoProb_le_step_right s₁' (n₁ - s₁')
            (s₂' + (l + 1)) (n₂ - (s₂' + (l + 1))) hs_pos
        _ = oneSidedTwoByTwoProb s₁' (n₁ - s₁') (s₂' + l) (n₂ - (s₂' + l)) := by
          rw [hsub, hadd]
        _ ≤ oneSidedTwoByTwoProb s₁' (n₁ - s₁') s₂' (n₂ - s₂') :=
          ih (Nat.le_add_right s₂' l) hl_le
  exact (hleft s₂).trans hright

private lemma sum_binom_pow_eq_one (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) = 1 := by
  have hbinom := add_pow x (1 - x) n
  rw [add_sub_cancel, one_pow] at hbinom
  calc
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) =
        ∑ k ∈ Finset.range (n + 1), x ^ k * (1 - x) ^ (n - k) * (n.choose k : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    _ = 1 := hbinom.symm

/-- The unnormalized one-sided $2 \times 2$ probabilities sum to `1 / 2` over all contingency
tables with fixed column marginals `n₁` and `n₂` (`arXiv:2110.14315v1`, Section "One-sided 2 x 2
test"). -/
theorem sum_oneSidedTwoByTwoProb_eq_half (n₁ n₂ : ℕ) :
    ∑ s₁ ∈ Finset.range (n₁ + 1), ∑ s₂ ∈ Finset.range (n₂ + 1),
      oneSidedTwoByTwoProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) = 1 / 2 := by
  have hinner_sum : ∀ θ : ℝ,
      (∑ s₂ ∈ Finset.range (n₂ + 1),
          ((s₂ + (n₂ - s₂)).choose s₂ : ℝ) * ∫ q in (0 : ℝ)..θ, q ^ s₂ * (1 - q) ^ (n₂ - s₂)) =
        θ := by
    intro θ
    have hcongr :
        (∑ s₂ ∈ Finset.range (n₂ + 1),
            ((s₂ + (n₂ - s₂)).choose s₂ : ℝ) * ∫ q in (0 : ℝ)..θ, q ^ s₂ * (1 - q) ^ (n₂ - s₂)) =
          ∑ s₂ ∈ Finset.range (n₂ + 1),
            ∫ q in (0 : ℝ)..θ, (n₂.choose s₂ : ℝ) * q ^ s₂ * (1 - q) ^ (n₂ - s₂) := by
      refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
      have hs₂_le : s₂ ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₂)
      rw [Nat.add_sub_of_le hs₂_le, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun q _ ↦ ?_
      ring
    rw [hcongr, ← intervalIntegral.integral_finsetSum]
    · simp_rw [sum_binom_pow_eq_one n₂]
      simp
    · intro s₂ _
      have hc : Continuous (fun q : ℝ ↦
          (n₂.choose s₂ : ℝ) * q ^ s₂ * (1 - q) ^ (n₂ - s₂)) := by fun_prop
      exact hc.intervalIntegrable 0 θ
  have hterm : ∀ s₁ ∈ Finset.range (n₁ + 1),
      (∑ s₂ ∈ Finset.range (n₂ + 1), oneSidedTwoByTwoProb s₁ (n₁ - s₁) s₂ (n₂ - s₂)) =
        ∫ θ in (0 : ℝ)..1, (n₁.choose s₁ : ℝ) * θ ^ s₁ * (1 - θ) ^ (n₁ - s₁) * θ := by
    intro s₁ hs₁
    have hs₁_le : s₁ ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
    have hcongr :
        (∑ s₂ ∈ Finset.range (n₂ + 1), oneSidedTwoByTwoProb s₁ (n₁ - s₁) s₂ (n₂ - s₂)) =
          ∑ s₂ ∈ Finset.range (n₂ + 1),
            ∫ θ in (0 : ℝ)..1,
              (n₁.choose s₁ : ℝ) * θ ^ s₁ * (1 - θ) ^ (n₁ - s₁) *
                (((s₂ + (n₂ - s₂)).choose s₂ : ℝ) *
                  ∫ q in (0 : ℝ)..θ, q ^ s₂ * (1 - q) ^ (n₂ - s₂)) := by
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      rw [oneSidedTwoByTwoProb_def, Nat.add_sub_of_le hs₁_le, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      ring
    rw [hcongr, ← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [← Finset.mul_sum, hinner_sum θ]
    · intro s₂ _
      have hcont_q : Continuous (fun q : ℝ ↦ q ^ s₂ * (1 - q) ^ (n₂ - s₂)) := by fun_prop
      have hderiv_int : ∀ x : ℝ,
          HasDerivAt (fun u : ℝ ↦ ∫ q in (0 : ℝ)..u, q ^ s₂ * (1 - q) ^ (n₂ - s₂))
            (x ^ s₂ * (1 - x) ^ (n₂ - s₂)) x := fun x ↦
        intervalIntegral.integral_hasDerivAt_right
          (hcont_q.intervalIntegrable 0 x)
          (hcont_q.stronglyMeasurableAtFilter _ _)
          hcont_q.continuousAt
      have hcont_int : Continuous (fun θ : ℝ ↦ ∫ q in (0 : ℝ)..θ, q ^ s₂ * (1 - q) ^ (n₂ - s₂)) :=
        continuous_iff_continuousAt.mpr fun x ↦ (hderiv_int x).continuousAt
      have hc : Continuous (fun θ : ℝ ↦
          (n₁.choose s₁ : ℝ) * θ ^ s₁ * (1 - θ) ^ (n₁ - s₁) *
            (((s₂ + (n₂ - s₂)).choose s₂ : ℝ) *
              ∫ q in (0 : ℝ)..θ, q ^ s₂ * (1 - q) ^ (n₂ - s₂))) := by fun_prop
      exact hc.intervalIntegrable 0 1
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum]
  · have hsum_outer :
        (∫ θ in (0 : ℝ)..1,
            ∑ s₁ ∈ Finset.range (n₁ + 1),
              (n₁.choose s₁ : ℝ) * θ ^ s₁ * (1 - θ) ^ (n₁ - s₁) * θ) =
          ∫ θ in (0 : ℝ)..1, θ := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [← Finset.sum_mul, sum_binom_pow_eq_one n₁ θ, one_mul]
    rw [hsum_outer, integral_id]
    norm_num
  · intro s₁ _
    have hc : Continuous (fun θ : ℝ ↦
        (n₁.choose s₁ : ℝ) * θ ^ s₁ * (1 - θ) ^ (n₁ - s₁) * θ) := by fun_prop
    exact hc.intervalIntegrable 0 1

/-- The normalized one-sided $2 \times 2$ probabilities sum to `1` over all contingency tables
with fixed column marginals `n₁` and `n₂` (`arXiv:2110.14315v1`, Section "One-sided 2 x 2
test"). -/
theorem sum_oneSidedTwoByTwoNormProb_eq_one (n₁ n₂ : ℕ) :
    ∑ s₁ ∈ Finset.range (n₁ + 1), ∑ s₂ ∈ Finset.range (n₂ + 1),
      oneSidedTwoByTwoNormProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) = 1 := by
  simp_rw [oneSidedTwoByTwoNormProb_apply, ← Finset.mul_sum]
  rw [sum_oneSidedTwoByTwoProb_eq_half]
  norm_num

/-- Every normalized one-sided $2 \times 2$ probability with column marginals `n₁`, `n₂` is at
most `1`. -/
theorem oneSidedTwoByTwoNormProb_le_one {n₁ n₂ s₁ s₂ : ℕ} (hs₁ : s₁ ≤ n₁) (hs₂ : s₂ ≤ n₂) :
    oneSidedTwoByTwoNormProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) ≤ 1 := by
  have hmem₁ : s₁ ∈ Finset.range (n₁ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hs₁)
  have hmem₂ : s₂ ∈ Finset.range (n₂ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hs₂)
  calc
    oneSidedTwoByTwoNormProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) ≤
        ∑ t₂ ∈ Finset.range (n₂ + 1),
          oneSidedTwoByTwoNormProb s₁ (n₁ - s₁) t₂ (n₂ - t₂) :=
      Finset.single_le_sum
        (fun t₂ _ ↦ oneSidedTwoByTwoNormProb_nonneg s₁ (n₁ - s₁) t₂ (n₂ - t₂)) hmem₂
    _ ≤ ∑ t₁ ∈ Finset.range (n₁ + 1), ∑ t₂ ∈ Finset.range (n₂ + 1),
          oneSidedTwoByTwoNormProb t₁ (n₁ - t₁) t₂ (n₂ - t₂) :=
      Finset.single_le_sum
        (fun t₁ _ ↦ Finset.sum_nonneg fun t₂ _ ↦
          oneSidedTwoByTwoNormProb_nonneg t₁ (n₁ - t₁) t₂ (n₂ - t₂)) hmem₁
    _ = 1 := sum_oneSidedTwoByTwoNormProb_eq_one n₁ n₂

end Papers.arxiv_2110_14315
