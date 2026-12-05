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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-sided $2 \times m$ m-test probabilities and recurrences

This module formalizes the two-sided $2 \times m$ contingency-table probability model of
Araujo-Voces and Quesada (`arXiv:2110.14315v1`, Section "Two-sided 2 x m test" and Supplementary
Material Proofs 1–2 and Note 2.1).

## Main definitions and results

* `Papers.arxiv_2110_14315.twoSidedTwoByMCondProb`: the conditional probability of observing
  success counts `s` and failure counts `f` across `m` independent Bernoulli experiments with
  common success probability `θ`.
* `Papers.arxiv_2110_14315.twoSidedTwoByMProb`: the marginalized two-sided $2 \times m$ m-test
  probability obtained by integrating `twoSidedTwoByMCondProb s f θ` over `θ ∈ [0, 1]`.
* `Papers.arxiv_2110_14315.twoSidedTwoByMProb_eq_beta` and
  `Papers.arxiv_2110_14315.twoSidedTwoByMProb_eq_factorial`: closed-form evaluations in terms
  of Euler's beta function and factorials.
* `Papers.arxiv_2110_14315.twoSidedTwoByMProb_zero_left`: the base boundary value
  `(1 + ∑ i, n i)⁻¹` when all success counts vanish (Proof 1).
* `Papers.arxiv_2110_14315.twoSidedTwoByMProb_step`: the iterative recurrence shifting one trial
  in column `j` from failure to success (Proof 2).
* `Papers.arxiv_2110_14315.sum_twoSidedTwoByMProb_eq_one`: normalization of the two-sided
  probabilities over all tables with fixed column marginals `n`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_14315

open scoped BigOperators
open Finset

/-! ### Conditional and marginalized two-sided $2 \times m$ probabilities -/

/-- The conditional probability of observing `s i` successes and `f i` failures in each of `m`
independent experiments with common Bernoulli success parameter `θ` (`arXiv:2110.14315v1`,
equation `(1)`). -/
@[expose]
def twoSidedTwoByMCondProb {m : ℕ} (s f : Fin m → ℕ) (θ : ℝ) : ℝ :=
  (∏ i : Fin m, ((s i + f i).choose (s i) : ℝ)) *
    θ ^ (∑ i : Fin m, s i) * (1 - θ) ^ (∑ i : Fin m, f i)

/-- Definitional expansion of `twoSidedTwoByMCondProb`. -/
theorem twoSidedTwoByMCondProb_def {m : ℕ} (s f : Fin m → ℕ) (θ : ℝ) :
    twoSidedTwoByMCondProb s f θ =
      (∏ i : Fin m, ((s i + f i).choose (s i) : ℝ)) *
        θ ^ (∑ i : Fin m, s i) * (1 - θ) ^ (∑ i : Fin m, f i) :=
  rfl

/-- Simplification rule expanding `twoSidedTwoByMCondProb` at arguments `s`, `f`, and `θ`. -/
@[simp]
theorem twoSidedTwoByMCondProb_apply {m : ℕ} (s f : Fin m → ℕ) (θ : ℝ) :
    twoSidedTwoByMCondProb s f θ =
      (∏ i : Fin m, ((s i + f i).choose (s i) : ℝ)) *
        θ ^ (∑ i : Fin m, s i) * (1 - θ) ^ (∑ i : Fin m, f i) :=
  rfl

/-- For `θ ∈ [0, 1]`, the conditional $2 \times m$ probability is nonnegative. -/
theorem twoSidedTwoByMCondProb_nonneg {m : ℕ} (s f : Fin m → ℕ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    0 ≤ twoSidedTwoByMCondProb s f θ := by
  rw [twoSidedTwoByMCondProb_apply]
  have hprod : 0 ≤ ∏ i : Fin m, ((s i + f i).choose (s i) : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hsub : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  positivity

/-- The marginalized two-sided $2 \times m$ m-test probability obtained by integrating the
nuisance parameter `θ` uniformly over `[0, 1]` (`arXiv:2110.14315v1`, equation `(2)` and
Supplementary Definitions). -/
@[expose]
noncomputable def twoSidedTwoByMProb {m : ℕ} (s f : Fin m → ℕ) : ℝ :=
  (∏ i : Fin m, ((s i + f i).choose (s i) : ℝ)) *
    ∫ θ in (0 : ℝ)..1, θ ^ (∑ i : Fin m, s i) * (1 - θ) ^ (∑ i : Fin m, f i)

/-- Definitional expansion of `twoSidedTwoByMProb`. -/
theorem twoSidedTwoByMProb_def {m : ℕ} (s f : Fin m → ℕ) :
    twoSidedTwoByMProb s f =
      (∏ i : Fin m, ((s i + f i).choose (s i) : ℝ)) *
        ∫ θ in (0 : ℝ)..1, θ ^ (∑ i : Fin m, s i) * (1 - θ) ^ (∑ i : Fin m, f i) :=
  rfl

/-- The marginalized two-sided $2 \times m$ probability equals the interval integral of the
conditional probability `twoSidedTwoByMCondProb s f θ` over `0..1`. -/
theorem twoSidedTwoByMProb_eq_integral_condProb {m : ℕ} (s f : Fin m → ℕ) :
    twoSidedTwoByMProb s f = ∫ θ in (0 : ℝ)..1, twoSidedTwoByMCondProb s f θ := by
  rw [twoSidedTwoByMProb_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [twoSidedTwoByMCondProb_apply, mul_assoc]

/-! ### Closed-form Beta and factorial representations -/

private lemma rpow_natCast_sub_one (x : ℝ) (n : ℕ) :
    x ^ (((n : ℝ) + 1) - 1) = x ^ n := by
  rw [add_sub_cancel_right, Real.rpow_natCast]

/-- Closed-form evaluation of `twoSidedTwoByMProb` via Euler's beta function
(`arXiv:2110.14315v1`, Note 5.3). -/
theorem twoSidedTwoByMProb_eq_beta {m : ℕ} (s f : Fin m → ℕ) :
    twoSidedTwoByMProb s f =
      (∏ i : Fin m, ((s i + f i).choose (s i) : ℝ)) *
        ProbabilityTheory.beta ((∑ i : Fin m, s i : ℕ) + 1)
          ((∑ i : Fin m, f i : ℕ) + 1) := by
  rw [twoSidedTwoByMProb_def]
  congr 1
  have hs : (0 : ℝ) < (∑ i : Fin m, s i : ℕ) + 1 := by positivity
  have hf : (0 : ℝ) < (∑ i : Fin m, f i : ℕ) + 1 := by positivity
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow hs hf]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [rpow_natCast_sub_one, rpow_natCast_sub_one]

/-- Closed-form factorial evaluation of `twoSidedTwoByMProb`. -/
theorem twoSidedTwoByMProb_eq_factorial {m : ℕ} (s f : Fin m → ℕ) :
    twoSidedTwoByMProb s f =
      (∏ i : Fin m, ((s i + f i).choose (s i) : ℝ)) *
        ((∑ i : Fin m, s i).factorial * (∑ i : Fin m, f i).factorial : ℝ) /
        ((∑ i : Fin m, s i + ∑ i : Fin m, f i + 1).factorial : ℝ) := by
  rw [twoSidedTwoByMProb_eq_beta, ProbabilityTheory.beta]
  set S : ℕ := ∑ i : Fin m, s i
  set F : ℕ := ∑ i : Fin m, f i
  have hS : Real.Gamma ((S : ℝ) + 1) = (S.factorial : ℝ) :=
    Real.Gamma_nat_eq_factorial S
  have hF : Real.Gamma ((F : ℝ) + 1) = (F.factorial : ℝ) :=
    Real.Gamma_nat_eq_factorial F
  have hSF_eq : ((S : ℝ) + 1) + ((F : ℝ) + 1) = ((S + F + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  have hSF : Real.Gamma (((S : ℝ) + 1) + ((F : ℝ) + 1)) = ((S + F + 1).factorial : ℝ) := by
    rw [hSF_eq, Real.Gamma_nat_eq_factorial (S + F + 1)]
  rw [hS, hF, hSF]
  ring

/-- Every two-sided $2 \times m$ probability is strictly positive. -/
theorem twoSidedTwoByMProb_pos {m : ℕ} (s f : Fin m → ℕ) :
    0 < twoSidedTwoByMProb s f := by
  rw [twoSidedTwoByMProb_eq_beta]
  refine mul_pos ?_ (ProbabilityTheory.beta_pos (by positivity) (by positivity))
  refine Finset.prod_pos fun i _ ↦ ?_
  exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right (s i) (f i)))

/-- Every two-sided $2 \times m$ probability is nonnegative. -/
theorem twoSidedTwoByMProb_nonneg {m : ℕ} (s f : Fin m → ℕ) :
    0 ≤ twoSidedTwoByMProb s f :=
  (twoSidedTwoByMProb_pos s f).le

/-- Swapping the success and failure rows preserves the two-sided $2 \times m$ probability. -/
theorem twoSidedTwoByMProb_swap {m : ℕ} (s f : Fin m → ℕ) :
    twoSidedTwoByMProb f s = twoSidedTwoByMProb s f := by
  rw [twoSidedTwoByMProb_eq_beta, twoSidedTwoByMProb_eq_beta, ProbabilityTheory.beta_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hchoose : (f i + s i).choose (f i) = (s i + f i).choose (s i) := by
    rw [add_comm (f i) (s i), ← Nat.choose_symm (Nat.le_add_right (s i) (f i)),
      Nat.add_sub_cancel_left]
  exact congrArg Nat.cast hchoose

/-! ### Base boundary value and iterative recurrence -/

/-- Base boundary probability when all success counts vanish (`arXiv:2110.14315v1`,
equation `(3)` and Supplementary Proof 1). -/
theorem twoSidedTwoByMProb_zero_left {m : ℕ} (n : Fin m → ℕ) :
    twoSidedTwoByMProb (fun _ ↦ 0) n = 1 / (1 + (∑ i : Fin m, n i : ℕ) : ℝ) := by
  rw [twoSidedTwoByMProb_eq_beta]
  have hprod : (∏ i : Fin m, ((0 + n i).choose 0 : ℝ)) = 1 := by
    simp
  have hsum : (∑ _ : Fin m, (0 : ℕ)) = 0 := by simp
  rw [hprod, one_mul, hsum, Nat.cast_zero, zero_add,
    ProbabilityTheory.beta_one_left (by positivity), add_comm (1 : ℝ)]

/-- Symmetric base boundary probability when all failure counts vanish. -/
theorem twoSidedTwoByMProb_zero_right {m : ℕ} (n : Fin m → ℕ) :
    twoSidedTwoByMProb n (fun _ ↦ 0) = 1 / (1 + (∑ i : Fin m, n i : ℕ) : ℝ) := by
  rw [← twoSidedTwoByMProb_swap, twoSidedTwoByMProb_zero_left]

/-- Binomial coefficient ratio when shifting one trial from failure to success
(`arXiv:2110.14315v1`, Note 2.1). -/
theorem choose_add_one_eq_mul_choose {s f : ℕ} (hf : 1 ≤ f) :
    ((s + f).choose (s + 1) : ℝ) = (f : ℝ) / (s + 1 : ℝ) * ((s + f).choose s : ℝ) := by
  have hf1 : f - 1 + 1 = f := Nat.sub_add_cancel hf
  have hnat : (s + f).choose (s + 1) * (s + 1) = (s + f).choose s * f := by
    have h1 := Nat.choose_succ_right_eq (s + f) s
    have hsub : s + f - s = f := Nat.add_sub_cancel_left s f
    rw [hsub] at h1
    omega
  have hreal : ((s + f).choose (s + 1) : ℝ) * ((s : ℝ) + 1) =
      ((s + f).choose s : ℝ) * (f : ℝ) := by
    exact_mod_cast hnat
  have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hs1]
  linarith

private lemma prod_choose_update {m : ℕ} (s f : Fin m → ℕ) (j : Fin m) (hfj : 1 ≤ f j) :
    (∏ i : Fin m,
        ((Function.update s j (s j + 1) i + Function.update f j (f j - 1) i).choose
          (Function.update s j (s j + 1) i) : ℝ)) =
      ((f j : ℝ) / (s j + 1 : ℝ)) * ∏ i : Fin m, ((s i + f i).choose (s i) : ℝ) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hj_sum : Function.update s j (s j + 1) j + Function.update f j (f j - 1) j =
      s j + f j := by
    simp only [Function.update_self]
    omega
  have hj_term :
      ((Function.update s j (s j + 1) j + Function.update f j (f j - 1) j).choose
        (Function.update s j (s j + 1) j) : ℝ) =
        ((f j : ℝ) / (s j + 1 : ℝ)) * ((s j + f j).choose (s j) : ℝ) := by
    rw [hj_sum, Function.update_self]
    exact choose_add_one_eq_mul_choose hfj
  have herase :
      (∏ i ∈ Finset.univ.erase j,
          ((Function.update s j (s j + 1) i + Function.update f j (f j - 1) i).choose
            (Function.update s j (s j + 1) i) : ℝ)) =
        ∏ i ∈ Finset.univ.erase j, ((s i + f i).choose (s i) : ℝ) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [Function.update_of_ne hij]
  rw [hj_term, herase, mul_assoc]

private lemma sum_update_add_one {m : ℕ} (s : Fin m → ℕ) (j : Fin m) :
    (∑ i : Fin m, Function.update s j (s j + 1) i) = (∑ i : Fin m, s i) + 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have herase :
      (∑ i ∈ Finset.univ.erase j, Function.update s j (s j + 1) i) =
        ∑ i ∈ Finset.univ.erase j, s i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  simp only [Function.update_self, herase]
  ring

private lemma sum_update_sub_one {m : ℕ} (f : Fin m → ℕ) (j : Fin m) (hfj : 1 ≤ f j) :
    (∑ i : Fin m, Function.update f j (f j - 1) i) + 1 = ∑ i : Fin m, f i := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have herase :
      (∑ i ∈ Finset.univ.erase j, Function.update f j (f j - 1) i) =
        ∑ i ∈ Finset.univ.erase j, f i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  simp only [Function.update_self, herase]
  omega

/-- Iterative recurrence for two-sided $2 \times m$ probabilities when moving one observation
in column `j` from failure to success (`arXiv:2110.14315v1`, equation `(3)` and
Supplementary Proof 2). -/
theorem twoSidedTwoByMProb_step {m : ℕ} (s f : Fin m → ℕ) (j : Fin m) (hfj : 1 ≤ f j) :
    twoSidedTwoByMProb (Function.update s j (s j + 1)) (Function.update f j (f j - 1)) =
      ((f j : ℝ) * (1 + (∑ i : Fin m, s i : ℕ) : ℝ)) /
        (((s j + 1 : ℝ)) * (∑ i : Fin m, f i : ℕ)) * twoSidedTwoByMProb s f := by
  rw [twoSidedTwoByMProb_eq_beta, twoSidedTwoByMProb_eq_beta, prod_choose_update s f j hfj]
  set S : ℕ := ∑ i : Fin m, s i
  set F : ℕ := ∑ i : Fin m, f i
  have hF_pos_nat : 1 ≤ F :=
    le_trans hfj (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j))
  have hF_pos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr hF_pos_nat
  have hS_arg : ((∑ i : Fin m, Function.update s j (s j + 1) i : ℕ) : ℝ) + 1 =
      ((S : ℝ) + 1) + 1 := by
    rw [sum_update_add_one, Nat.cast_add, Nat.cast_one]
  have hF_sub_nat : (∑ i : Fin m, Function.update f j (f j - 1) i) + 1 = F :=
    sum_update_sub_one f j hfj
  have hF_arg : ((∑ i : Fin m, Function.update f j (f j - 1) i : ℕ) : ℝ) + 1 =
      ((F : ℝ) + 1) - 1 := by
    have hcast : ((∑ i : Fin m, Function.update f j (f j - 1) i : ℕ) : ℝ) + 1 = (F : ℝ) := by
      exact_mod_cast hF_sub_nat
    linarith
  have hbeta_ratio :
      ProbabilityTheory.beta (((S : ℝ) + 1) + 1) (((F : ℝ) + 1) - 1) /
        ProbabilityTheory.beta ((S : ℝ) + 1) ((F : ℝ) + 1) =
        ((S : ℝ) + 1) / (((F : ℝ) + 1) - 1) :=
    ProbabilityTheory.beta_add_one_sub_one_div (by positivity) (by linarith)
  have hbeta_ne : ProbabilityTheory.beta ((S : ℝ) + 1) ((F : ℝ) + 1) ≠ 0 :=
    (ProbabilityTheory.beta_pos (by positivity) (by positivity)).ne'
  have hbeta_step :
      ProbabilityTheory.beta ((∑ i : Fin m, Function.update s j (s j + 1) i : ℕ) + 1)
        ((∑ i : Fin m, Function.update f j (f j - 1) i : ℕ) + 1) =
        ((1 + (S : ℝ)) / (F : ℝ)) *
          ProbabilityTheory.beta ((S : ℝ) + 1) ((F : ℝ) + 1) := by
    rw [hS_arg, hF_arg, ← div_mul_cancel₀
      (ProbabilityTheory.beta (((S : ℝ) + 1) + 1) (((F : ℝ) + 1) - 1)) hbeta_ne,
      hbeta_ratio]
    have h1 : (((F : ℝ) + 1) - 1) = (F : ℝ) := by ring
    have h2 : ((S : ℝ) + 1) = 1 + (S : ℝ) := by ring
    rw [h1, h2]
  rw [hbeta_step]
  field_simp

/-! ### Normalization over fixed column marginals -/

private lemma condProb_eq_prod_of_le {m : ℕ} (n s : Fin m → ℕ)
    (hs : ∀ j : Fin m, s j ≤ n j) (θ : ℝ) :
    twoSidedTwoByMCondProb s (fun j ↦ n j - s j) θ =
      ∏ j : Fin m, ((n j).choose (s j) : ℝ) * θ ^ (s j) * (1 - θ) ^ (n j - s j) := by
  rw [twoSidedTwoByMCondProb_apply, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Nat.add_sub_of_le (hs j)]

private lemma sum_condProb_fixed_marginals {m : ℕ} (n : Fin m → ℕ) (θ : ℝ) :
    (∑ s ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.range (n j + 1)),
        twoSidedTwoByMCondProb s (fun j ↦ n j - s j) θ) = 1 := by
  have hcongr :
      (∑ s ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.range (n j + 1)),
          twoSidedTwoByMCondProb s (fun j ↦ n j - s j) θ) =
        ∑ s ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.range (n j + 1)),
          ∏ j : Fin m, ((n j).choose (s j) : ℝ) * θ ^ (s j) * (1 - θ) ^ (n j - s j) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : ∀ j : Fin m, s j ≤ n j := fun j ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hs j))
    exact condProb_eq_prod_of_le n s hs_le θ
  rw [hcongr, ← Finset.prod_univ_sum (fun j : Fin m ↦ Finset.range (n j + 1))
    (fun j k ↦ ((n j).choose k : ℝ) * θ ^ k * (1 - θ) ^ (n j - k))]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have hbinom := add_pow θ (1 - θ) (n j)
  rw [add_sub_cancel, one_pow] at hbinom
  calc
    ∑ k ∈ Finset.range (n j + 1),
        ((n j).choose k : ℝ) * θ ^ k * (1 - θ) ^ (n j - k) =
      ∑ k ∈ Finset.range (n j + 1),
        θ ^ k * (1 - θ) ^ (n j - k) * ((n j).choose k : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    _ = 1 := hbinom.symm

/-- The two-sided $2 \times m$ probabilities sum to `1` over all contingency tables with fixed
column marginals `n` (`arXiv:2110.14315v1`, Section "Two-sided 2 x m test" and Methods). -/
theorem sum_twoSidedTwoByMProb_eq_one {m : ℕ} (n : Fin m → ℕ) :
    ∑ s ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.range (n j + 1)),
      twoSidedTwoByMProb s (fun j ↦ n j - s j) = 1 := by
  simp_rw [twoSidedTwoByMProb_eq_integral_condProb]
  rw [← intervalIntegral.integral_finsetSum]
  · simp_rw [sum_condProb_fixed_marginals]
    simp
  · intro s _
    have hcont : Continuous (fun θ : ℝ ↦ twoSidedTwoByMCondProb s (fun j ↦ n j - s j) θ) := by
      simp only [twoSidedTwoByMCondProb_apply]
      fun_prop
    exact hcont.intervalIntegrable 0 1

/-- Any two-sided $2 \times m$ probability with column marginals `n` is at most `1`. -/
theorem twoSidedTwoByMProb_le_one {m : ℕ} (n s : Fin m → ℕ) (hs : ∀ j : Fin m, s j ≤ n j) :
    twoSidedTwoByMProb s (fun j ↦ n j - s j) ≤ 1 := by
  have hmem : s ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.range (n j + 1)) :=
    Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hs j))
  calc
    twoSidedTwoByMProb s (fun j ↦ n j - s j) ≤
        ∑ t ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.range (n j + 1)),
          twoSidedTwoByMProb t (fun j ↦ n j - t j) :=
      Finset.single_le_sum (fun t _ ↦ twoSidedTwoByMProb_nonneg t (fun j ↦ n j - t j)) hmem
    _ = 1 := sum_twoSidedTwoByMProb_eq_one n

end Papers.arxiv_2110_14315
