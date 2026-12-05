module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Pattern
   occurrences in k-ary words revisited: A few new and old observations", arXiv:2102.00443,
   https://arxiv.org/abs/2102.00443, DOI: https://doi.org/10.1016/j.jcta.2022.105596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2102_00443.PermutationSieve

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Formal and Analytic Exact-Occurrence Exponential Generating Functions

Formalizes Theorem 1.2(b) (`\label{exp_relations}`, Eq. (4), lines 211--218 and 585--595) of
`main.tex` (`arXiv:2102.00443`) under standard Lean axioms, both as
formal power-series identities in `PowerSeries.WithPiTopology` (including the literal chain-rule
derivative form) and as an analytic real-variable identity on `|x| < (2 * Real.exp 1)⁻¹`.

## Main declarations

- `permExactOccEgf`, `wordExactOccEgf`, `wordExactOccEgf_zero`, `coeff_permExactOccEgf_eq_sum`,
  `hasSum_permExactOccEgf`, `iterate_derivative_rescale_neg_one`,
  `hasSum_permExactOccEgf_chainRule`.
- `permExactOccEgfReal`, `wordExactOccEgfReal`, `summable_permExactOccEgfReal`,
  `summable_wordExactOccEgfReal`, `iteratedDeriv_wordExactOccEgfReal_neg`,
  `hasSum_permExactOccEgfReal`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.00443`) Section 1
(`\label{i^nSn}`, `\label{exp_relations}`, lines 211--218) and Section 4 (lines 585--595).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_00443

open PowerSeries

section ExactOccEGF

open scoped PowerSeries.WithPiTopology
variable {α : Type*} [LinearOrder α]

/-- Exponential generating series `∑_{n ≥ 1} |(exactOccPerm v r n)| X^n / n!` (zero constant
term) enumerating permutations with exact occurrence count `r` of `v`. -/
noncomputable def permExactOccEgf (R : Type*) [CommRing R] [Algebra ℚ R] (v : List α) (r : ℕ) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0
    else algebraMap ℚ R (1 / (n.factorial : ℚ)) * ((List.exactOccPerm v r n).card : R)
lemma permExactOccEgf_def (R : Type*) [CommRing R] [Algebra ℚ R] (v : List α) (r : ℕ) :
    permExactOccEgf R v r =
      PowerSeries.mk fun n ↦
        if n = 0 then 0
        else algebraMap ℚ R (1 / (n.factorial : ℚ)) * ((List.exactOccPerm v r n).card : R) := rfl
@[simp, grind =] theorem coeff_permExactOccEgf_zero (R : Type*) [CommRing R] [Algebra ℚ R]
    (v : List α) (r : ℕ) : coeff 0 (permExactOccEgf R v r) = 0 := by simp [permExactOccEgf_def]
@[simp, grind =] theorem constantCoeff_permExactOccEgf (R : Type*) [CommRing R] [Algebra ℚ R]
    (v : List α) (r : ℕ) : constantCoeff (permExactOccEgf R v r) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_permExactOccEgf_zero]
@[simp, grind =] theorem coeff_permExactOccEgf_succ (R : Type*) [CommRing R] [Algebra ℚ R]
    (v : List α) (r n : ℕ) :
    coeff (n + 1) (permExactOccEgf R v r) =
      algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
        ((List.exactOccPerm v r (n + 1)).card : R) := by simp [permExactOccEgf_def]
theorem coeff_permExactOccEgf (R : Type*) [CommRing R] [Algebra ℚ R] (v : List α) (r n : ℕ) :
    coeff n (permExactOccEgf R v r) = if n = 0 then 0
      else algebraMap ℚ R (1 / (n.factorial : ℚ)) * ((List.exactOccPerm v r n).card : R) := by
  cases n <;> simp

/-- Exponential generating series `∑_{n ≥ 1} |(exactOccWords v r Finset.univ n)| X^n / n!`
(zero constant term) enumerating words over `Fin k` with exact occurrence count `r` of `v`. -/
noncomputable def wordExactOccEgf (R : Type*) [CommRing R] [Algebra ℚ R] (v : List α) (r k : ℕ) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0
    else algebraMap ℚ R (1 / (n.factorial : ℚ)) *
      ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : R)
lemma wordExactOccEgf_def (R : Type*) [CommRing R] [Algebra ℚ R] (v : List α) (r k : ℕ) :
    wordExactOccEgf R v r k =
      PowerSeries.mk fun n ↦
        if n = 0 then 0
        else algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : R) := rfl
@[simp, grind =] theorem coeff_wordExactOccEgf_zero (R : Type*) [CommRing R] [Algebra ℚ R]
    (v : List α) (r k : ℕ) : coeff 0 (wordExactOccEgf R v r k) = 0 := by
  simp [wordExactOccEgf_def]
@[simp, grind =] theorem constantCoeff_wordExactOccEgf (R : Type*) [CommRing R] [Algebra ℚ R]
    (v : List α) (r k : ℕ) : constantCoeff (wordExactOccEgf R v r k) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_wordExactOccEgf_zero]
@[simp, grind =] theorem coeff_wordExactOccEgf_succ (R : Type*) [CommRing R] [Algebra ℚ R]
    (v : List α) (r k n : ℕ) : coeff (n + 1) (wordExactOccEgf R v r k) =
      algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
        ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) (n + 1)).card : R) := by
  simp [wordExactOccEgf_def]
theorem coeff_wordExactOccEgf (R : Type*) [CommRing R] [Algebra ℚ R] (v : List α) (r k n : ℕ) :
    coeff n (wordExactOccEgf R v r k) =
      if n = 0 then 0
      else algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : R) := by
  cases n <;> simp

@[simp, grind =] theorem wordExactOccEgf_zero (R : Type*) [CommRing R] [Algebra ℚ R]
    (v : List α) (r : ℕ) : wordExactOccEgf R v r 0 = 0 := by
  ext n; cases n with
  | zero => simp
  | succ n =>
    rw [coeff_wordExactOccEgf_succ, show (Finset.univ : Finset (Fin 0)) = ∅ from rfl]
    simp [List.exactOccWords_def]

private lemma coeff_egf_term (R : Type*) [CommRing R] [Algebra ℚ R] (v : List α) (r k n : ℕ) :
    coeff n (C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
        (X ^ k * rescale (-1 : R) ((d⁄dX)^[k] (wordExactOccEgf R v r k)))) =
      if k = 0 ∨ n < k then 0 else algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        ((-1 : R) ^ (n - k) * (n.choose k : R) *
          ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : R)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  rw [coeff_C_mul, coeff_X_pow_mul']
  by_cases hkn : k ≤ n
  · have hno : ¬ (k = 0 ∨ n < k) := by omega
    have hnpos : n ≠ 0 := by omega
    simp only [hkn, ↓reduceIte, hno, coeff_rescale, coeff_iterate_derivative_eq_descFactorial,
      Nat.sub_add_cancel hkn, coeff_wordExactOccEgf, hnpos]
    have hfac : algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          ((n.descFactorial k : R) * algebraMap ℚ R (1 / (n.factorial : ℚ))) =
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.choose k : R) := by
      have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hdesc : (n.descFactorial k : ℚ) = (n.choose k : ℚ) * (k.factorial : ℚ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k).trans (mul_comm _ _)
      rw [← map_natCast (algebraMap ℚ R) (n.descFactorial k),
        ← map_natCast (algebraMap ℚ R) (n.choose k), ← map_mul, ← map_mul, ← map_mul]
      congr 1; rw [hdesc]; field_simp
    calc
      _ = (-1 : R) ^ (n - k) * (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            ((n.descFactorial k : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)))) *
            ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : R) := by ring
      _ = _ := by rw [hfac]; ring
  · simp [hkn, Or.inr (lt_of_not_ge hkn)]

/-- Exact finite partial-sum coefficient identity linking permutation and word exact-occurrence EGFs
for all `n ≤ N`. -/
theorem coeff_permExactOccEgf_eq_sum (R : Type*) [CommRing R] [Algebra ℚ R]
    (v : List α) (r : ℕ) {n N : ℕ} (hn : n ≤ N) :
    coeff n (permExactOccEgf R v r) =
      coeff n (∑ k ∈ Finset.Icc 1 N, C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
        (X ^ k * rescale (-1 : R) ((d⁄dX)^[k] (wordExactOccEgf R v r k)))) := by
  rw [map_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · rw [coeff_permExactOccEgf_zero]
    exact (Finset.sum_eq_zero fun k hk ↦ by
      rw [coeff_egf_term]; have hk1 := (Finset.mem_Icc.mp hk).1
      simp [show k = 0 ∨ 0 < k by omega]).symm
  · rw [coeff_permExactOccEgf]; simp only [hnpos.ne', ↓reduceIte]
    have hsplit : (∑ k ∈ Finset.Icc 1 N,
        coeff n (C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
          (X ^ k * rescale (-1 : R) ((d⁄dX)^[k] (wordExactOccEgf R v r k))))) =
        ∑ k ∈ Finset.Icc 1 n, algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ((-1 : R) ^ (n - k) * (n.choose k : R) *
            ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : R)) := by
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hn) fun k hk hkn ↦ ?_]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        rw [coeff_egf_term]; simp [show ¬(k = 0 ∨ n < k) by omega]
      · have hnk : n < k := by rw [Finset.mem_Icc] at hk hkn; omega
        rw [coeff_egf_term]; simp [hnk]
    rw [hsplit, ← Finset.mul_sum]; congr 1
    simpa [Int.cast_sum] using
      congrArg (Int.cast (R := R)) (card_exactOccPerm_eq_alt_sum v r hnpos)

/-- In `PowerSeries.WithPiTopology`, the exact-occurrence permutation EGF equals the formal sum
over `k` of `(X ^ k / k!) * ((d⁄dX)^[k] (wordExactOccEgf R v r k))(-X)`. -/
theorem hasSum_permExactOccEgf (R : Type*) [CommRing R] [Algebra ℚ R] [TopologicalSpace R]
    (v : List α) (r : ℕ) :
    HasSum (fun k : ℕ ↦ C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
        (X ^ k * rescale (-1 : R) ((d⁄dX)^[k] (wordExactOccEgf R v r k))))
      (permExactOccEgf R v r) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  have hsum_eq : (∑ k ∈ Finset.Icc 1 n,
      coeff n (C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
        (X ^ k * rescale (-1 : R) ((d⁄dX)^[k] (wordExactOccEgf R v r k))))) =
      coeff n (permExactOccEgf R v r) := by
    rw [coeff_permExactOccEgf_eq_sum R v r le_rfl, map_sum]
  rw [← hsum_eq]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [coeff_egf_term]; simp [show k = 0 ∨ n < k by rw [Finset.mem_Icc] at hk; omega]

end ExactOccEGF

section FormalChainRuleEGF

open scoped PowerSeries.WithPiTopology

/-- Iterated formal differentiation intertwines rescaling by `-1`:
`(d⁄dX)^[k] (f(-X)) = (-1)^k • ((d⁄dX)^[k] f)(-X)`. -/
theorem iterate_derivative_rescale_neg_one (R : Type*) [CommRing R] (k : ℕ) (f : PowerSeries R) :
    (d⁄dX)^[k] (PowerSeries.rescale (-1 : R) f) =
      (-1 : R) ^ k • PowerSeries.rescale (-1 : R) ((d⁄dX)^[k] f) := by
  ext n
  simp only [coeff_iterate_derivative_eq_descFactorial, coeff_rescale, map_smul, smul_eq_mul]
  rw [pow_add]
  ring

/-- Literal formal chain-rule form of the exact-occurrence EGF identity in
`PowerSeries.WithPiTopology`:
`S_r^v(X) = ∑' k, (1 / k!) * ((-X)^k * (d⁄dX)^[k] (W_{r,k}^v(-X)))`. -/
theorem hasSum_permExactOccEgf_chainRule (R : Type*) [CommRing R] [Algebra ℚ R]
    [TopologicalSpace R] {α : Type*} [LinearOrder α] (v : List α) (r : ℕ) :
    HasSum (fun k : ℕ ↦
        PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
          ((-PowerSeries.X) ^ k *
            (d⁄dX)^[k] (PowerSeries.rescale (-1 : R) (wordExactOccEgf R v r k))))
      (permExactOccEgf R v r) := by
  refine (hasSum_permExactOccEgf R v r).congr_fun fun k ↦ ?_
  have hneg_X : (-PowerSeries.X : PowerSeries R) ^ k = (-1 : R) ^ k • (PowerSeries.X ^ k) := by
    rw [← neg_one_smul R PowerSeries.X, smul_pow]
  have hneg : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [iterate_derivative_rescale_neg_one, hneg_X, smul_mul_smul_comm, hneg, one_smul]

end FormalChainRuleEGF

section AnalyticRealEGF

variable {α : Type*} [LinearOrder α]

/-- Real-valued exponential generating function
`S_r^v(x) = ∑_{n ≥ 1} (|(exactOccPerm v r n)| / n!) * x^n`. -/
noncomputable def permExactOccEgfReal (v : List α) (r : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else ((List.exactOccPerm v r n).card : ℝ) / (n.factorial : ℝ) * x ^ n

lemma permExactOccEgfReal_def (v : List α) (r : ℕ) (x : ℝ) :
    permExactOccEgfReal v r x =
      ∑' n : ℕ, if n = 0 then 0
        else ((List.exactOccPerm v r n).card : ℝ) / (n.factorial : ℝ) * x ^ n := rfl

@[simp, grind =]
theorem permExactOccEgfReal_zero (v : List α) (r : ℕ) : permExactOccEgfReal v r 0 = 0 := by
  rw [permExactOccEgfReal_def]
  exact (tsum_congr fun n ↦ by cases n <;> simp).trans tsum_zero

/-- Real-valued exponential generating function
`W_{r,k}^v(x) = ∑_{n ≥ 1} (|(exactOccWords v r Finset.univ n)| / n!) * x^n`. -/
noncomputable def wordExactOccEgfReal (v : List α) (r k : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0
    else ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) /
      (n.factorial : ℝ) * x ^ n

lemma wordExactOccEgfReal_def (v : List α) (r k : ℕ) (x : ℝ) :
    wordExactOccEgfReal v r k x =
      ∑' n : ℕ, if n = 0 then 0
        else ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) /
          (n.factorial : ℝ) * x ^ n := rfl

@[simp, grind =]
theorem wordExactOccEgfReal_zero_arg (v : List α) (r k : ℕ) :
    wordExactOccEgfReal v r k 0 = 0 := by
  rw [wordExactOccEgfReal_def]
  exact (tsum_congr fun n ↦ by cases n <;> simp).trans tsum_zero

@[simp, grind =]
theorem wordExactOccEgfReal_zero_alphabet (v : List α) (r : ℕ) (x : ℝ) :
    wordExactOccEgfReal v r 0 x = 0 := by
  rw [wordExactOccEgfReal_def]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  cases n with
  | zero => simp
  | succ n =>
    have hemp : List.exactOccWords v r (Finset.univ : Finset (Fin 0)) (n + 1) = ∅ := by
      ext w
      simp only [List.mem_exactOccWords, List.mem_wordsOn, Finset.notMem_empty, iff_false,
        not_and]
      intro hw _
      cases w with
      | nil => simp at hw
      | cons a _ => exact Fin.elim0 a
    rw [hemp]; simp

private lemma card_exactOccPerm_le_factorial (v : List α) (r n : ℕ) :
    (List.exactOccPerm v r n).card ≤ n.factorial := by
  calc
    (List.exactOccPerm v r n).card ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private lemma card_exactOccWords_univ_le_pow (v : List α) (r k n : ℕ) :
    (List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card ≤ k ^ n := by
  calc
    (List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card
      ≤ (List.wordsOn (Finset.univ : Finset (Fin k)) n).card :=
        Finset.card_le_card fun w hw ↦ (List.mem_exactOccWords.mp hw).1
    _ = k ^ n := by rw [List.card_wordsOn, Finset.card_univ, Fintype.card_fin]

/-- The series defining `permExactOccEgfReal v r x` converges absolutely whenever `|x| < 1`. -/
theorem summable_permExactOccEgfReal (v : List α) (r : ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦
      if n = 0 then 0 else ((List.exactOccPerm v r n).card : ℝ) / (n.factorial : ℝ) * x ^ n := by
  refine (summable_geometric_of_lt_one (abs_nonneg x) hx).of_norm_bounded fun n ↦ ?_
  split_ifs with hn
  · simp [pow_nonneg (abs_nonneg x)]
  · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, Nat.abs_cast]
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hdiv_le : ((List.exactOccPerm v r n).card : ℝ) / (n.factorial : ℝ) ≤ 1 :=
      (div_le_one hfac_pos).mpr (Nat.cast_le.mpr (card_exactOccPerm_le_factorial v r n))
    calc
      ((List.exactOccPerm v r n).card : ℝ) / (n.factorial : ℝ) * |x| ^ n
        ≤ 1 * |x| ^ n := mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg (abs_nonneg x) n)
      _ = |x| ^ n := one_mul _

/-- The series defining `wordExactOccEgfReal v r k x` converges absolutely for every `x : ℝ`. -/
theorem summable_wordExactOccEgfReal (v : List α) (r k : ℕ) (x : ℝ) :
    Summable fun n : ℕ ↦
      if n = 0 then 0
      else ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) /
        (n.factorial : ℝ) * x ^ n := by
  refine (Real.summable_pow_div_factorial ((k : ℝ) * |x|)).of_norm_bounded fun n ↦ ?_
  split_ifs with hn
  · rw [norm_zero]
    exact div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg k) (abs_nonneg x)) n)
      (Nat.cast_nonneg _)
  · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, Nat.abs_cast, mul_pow,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_exactOccWords_univ_le_pow v r k n)
        (pow_nonneg (abs_nonneg x) n))
      (Nat.cast_nonneg _)

private noncomputable def egfShifted (c : ℕ → ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  ∑' n : ℕ, c (n + m) / (n.factorial : ℝ) * y ^ n

private lemma hasDerivAt_egfShifted {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, |c n| ≤ C ^ n) (m : ℕ) (y : ℝ) :
    HasDerivAt (egfShifted c m) (egfShifted c (m + 1) y) y := by
  let R : ℝ := |y| + 1
  let g : ℕ → ℝ → ℝ := fun n t ↦ c (n + m) / (n.factorial : ℝ) * t ^ n
  let g' : ℕ → ℝ → ℝ := fun n t ↦
    if n = 0 then 0 else c (n + m) / ((n - 1).factorial : ℝ) * t ^ (n - 1)
  let u : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else C ^ (m + 1) * ((C * R) ^ (n - 1) / ((n - 1).factorial : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hshift : (fun n ↦ u (n + 1)) =
        fun n ↦ C ^ (m + 1) * ((C * R) ^ n / (n.factorial : ℝ)) := funext fun n ↦ by simp [u]
    rw [hshift]; exact (Real.summable_pow_div_factorial (C * R)).mul_left (C ^ (m + 1))
  have hg : ∀ (n : ℕ) (t : ℝ), t ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g n) (g' n t) t := by
    intro n t _
    cases n with
    | zero => simpa [g, g'] using hasDerivAt_const t (c m)
    | succ n =>
      have hmul := (hasDerivAt_pow (n + 1) t).const_mul (c (n + 1 + m) / ((n + 1).factorial : ℝ))
      have heq : c (n + 1 + m) / ((n + 1).factorial : ℝ) * (((n + 1 : ℕ) : ℝ) * t ^ n) =
          g' (n + 1) t := by
        simp only [g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hn1]
      exact heq ▸ hmul
  have hg' : ∀ (n : ℕ) (t : ℝ), t ∈ Metric.ball (0 : ℝ) R → ‖g' n t‖ ≤ u n := by
    intro n t ht
    have htR : |t| ≤ R := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact ht.le
    cases n with
    | zero => simp [g', u]
    | succ n =>
      simp only [g', u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      have hbound : |c (n + 1 + m)| / (n.factorial : ℝ) * |t| ^ n ≤
          C ^ (n + 1 + m) / (n.factorial : ℝ) * R ^ n :=
        mul_le_mul (div_le_div_of_nonneg_right (hc (n + 1 + m)) (Nat.cast_nonneg _))
          (pow_le_pow_left₀ (abs_nonneg t) htR n) (pow_nonneg (abs_nonneg t) n)
          (div_nonneg (pow_nonneg hC _) (Nat.cast_nonneg _))
      exact hbound.trans_eq <| by
        rw [mul_pow, show n + 1 + m = m + 1 + n by omega, pow_add]; ring
  have hg0 : Summable fun n ↦ g n 0 := summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    cases n with
    | zero => exact absurd (Finset.mem_singleton_self 0) hn
    | succ n => simp [g]
  have hy_mem : y ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
  have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_zero]; positivity
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hg hg' h0_mem hg0 hy_mem
  have htsum_eq : ∑' n : ℕ, g' n y = egfShifted c (m + 1) y := by
    rw [(hu.of_norm_bounded fun n ↦ hg' n y hy_mem).tsum_eq_zero_add]
    simp only [g', ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, egfShifted, show ∀ n, n + 1 + m = n + (m + 1) by intro n; omega]
  exact htsum_eq ▸ hderiv

private lemma iteratedDeriv_egfShifted {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, |c n| ≤ C ^ n) (m : ℕ) :
    iteratedDeriv m (egfShifted c 0) = egfShifted c m := by
  induction m with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih => ext y; rw [iteratedDeriv_succ, ih]; exact (hasDerivAt_egfShifted hC hc m y).deriv

/-- For every `k ≥ 1` and `x : ℝ`, the `k`-th derivative of `t ↦ wordExactOccEgfReal v r k (-t)` at
`x` equals `(-1)^k * ∑_{n ≥ k} |(exactOccWords v r Finset.univ n)| / (n - k)! * (-x)^(n - k)`. -/
theorem iteratedDeriv_wordExactOccEgfReal_neg (v : List α) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ wordExactOccEgfReal v r k (-t)) x =
      (-1 : ℝ) ^ k * ∑' n : ℕ,
        if n < k then 0
        else ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) /
          ((n - k).factorial : ℝ) * (-x) ^ (n - k) := by
  let c : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ)
  have hc : ∀ n : ℕ, |c n| ≤ (k : ℝ) ^ n := fun n ↦ by
    dsimp only [c]; split_ifs with hn
    · rw [abs_zero]; exact pow_nonneg (Nat.cast_nonneg (α := ℝ) k) n
    · rw [Nat.abs_cast]; exact_mod_cast card_exactOccWords_univ_le_pow v r k n
  have hW_eq : wordExactOccEgfReal v r k = egfShifted c 0 := funext fun t ↦ by
    rw [wordExactOccEgfReal_def, egfShifted]; exact tsum_congr fun n ↦ by cases n <;> simp [c]
  rw [iteratedDeriv_comp_neg, smul_eq_mul, hW_eq,
    iteratedDeriv_egfShifted (Nat.cast_nonneg k) hc k]
  congr 1
  let F : ℕ → ℝ := fun n ↦
    if n < k then 0
    else ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) /
      ((n - k).factorial : ℝ) * (-x) ^ (n - k)
  have hF_shift : ∀ m : ℕ, F (m + k) = c (m + k) / (m.factorial : ℝ) * (-x) ^ m := fun m ↦ by
    simp only [F, c, show ¬ m + k < k by omega, show m + k ≠ 0 by omega, ↓reduceIte,
      Nat.add_sub_cancel]
  have hF_summ : Summable F := by
    rw [← summable_nat_add_iff k]; simp_rw [hF_shift]
    refine ((Real.summable_pow_div_factorial ((k : ℝ) * |x|)).mul_left
        ((k : ℝ) ^ k)).of_norm_bounded fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast]
    have hle : |c (m + k)| / (m.factorial : ℝ) * |x| ^ m ≤
        (k : ℝ) ^ (m + k) / (m.factorial : ℝ) * |x| ^ m :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hc (m + k)) (Nat.cast_nonneg _))
        (pow_nonneg (abs_nonneg x) m)
    exact hle.trans_eq <| by rw [mul_pow, pow_add]; ring
  have hsplit := hF_summ.sum_add_tsum_nat_add k
  rw [Finset.sum_eq_zero fun i hi ↦ by simp [F, Finset.mem_range.mp hi], zero_add] at hsplit
  rw [← hsplit, egfShifted]
  exact tsum_congr fun m ↦ (hF_shift m).symm

private lemma one_div_factorial_mul_sub {k n : ℕ} (hkn : k ≤ n) :
    (1 : ℝ) / (k.factorial : ℝ) * ((1 : ℝ) / ((n - k).factorial : ℝ)) =
      (n.choose k : ℝ) / (n.factorial : ℝ) := by
  have hnat : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hk_ne, hnk_ne, hn_ne]; linarith

private lemma pow_self_div_factorial_le_exp_pow (n : ℕ) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ (Real.exp 1) ^ n := by
  have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ (n : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg n) i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  calc (n : ℝ) ^ n / (n.factorial : ℝ)
    _ ≤ Real.exp (n : ℝ) := hterm.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1))
    _ = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul, mul_one]

private noncomputable def egfDoubleTerm (v : List α) (r : ℕ) (x : ℝ) (k n : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ n then
    x ^ k / (k.factorial : ℝ) *
      (((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) /
        ((n - k).factorial : ℝ) * (-x) ^ (n - k))
  else 0

private lemma egfDoubleTerm_eq_zero_of_notMem_Icc (v : List α) (r : ℕ) (x : ℝ) {k n : ℕ}
    (hk : k ∉ Finset.Icc 1 n) : egfDoubleTerm v r x k n = 0 := by
  have hnot : ¬ (1 ≤ k ∧ k ≤ n) := by simpa [Finset.mem_Icc] using hk
  simp [egfDoubleTerm, hnot]

private lemma norm_egfDoubleTerm_row_sum_le (v : List α) (r : ℕ) (x : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ‖egfDoubleTerm v r x k n‖ ≤ (2 * Real.exp 1 * |x|) ^ n := by
  have hle_each : ∀ k ∈ Finset.Icc 1 n,
      ‖egfDoubleTerm v r x k n‖ ≤
        |x| ^ n / (n.factorial : ℝ) * (n.choose k : ℝ) * (n : ℝ) ^ n := fun k hk ↦ by
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    simp only [egfDoubleTerm, hk1, hkn, and_self, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_div,
      abs_pow, abs_neg, Nat.abs_cast]
    have hpow_x : |x| ^ k * |x| ^ (n - k) = |x| ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
    have hcard : ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) ≤
        (n : ℝ) ^ n :=
      (by exact_mod_cast card_exactOccWords_univ_le_pow v r k n :
        ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) ≤ (k : ℝ) ^ n).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hkn) n)
    calc |x| ^ k / (k.factorial : ℝ) *
          (((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) /
            ((n - k).factorial : ℝ) * |x| ^ (n - k))
      _ = (|x| ^ k * |x| ^ (n - k)) *
            ((1 / (k.factorial : ℝ)) * (1 / ((n - k).factorial : ℝ))) *
            ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) := by ring
      _ = |x| ^ n / (n.factorial : ℝ) * (n.choose k : ℝ) *
            ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) := by
          rw [hpow_x, one_div_factorial_mul_sub hkn]; ring
      _ ≤ |x| ^ n / (n.factorial : ℝ) * (n.choose k : ℝ) * (n : ℝ) ^ n := by gcongr
  have hsum_choose : ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) ≤ 2 ^ n :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
      fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq (by exact_mod_cast Nat.sum_range_choose n)
  calc ∑ k ∈ Finset.Icc 1 n, ‖egfDoubleTerm v r x k n‖
    _ ≤ ∑ k ∈ Finset.Icc 1 n, |x| ^ n / (n.factorial : ℝ) * (n.choose k : ℝ) * (n : ℝ) ^ n :=
        Finset.sum_le_sum hle_each
    _ = |x| ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ |x| ^ n * (Real.exp 1) ^ n * 2 ^ n :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_self_div_factorial_le_exp_pow n)
            (pow_nonneg (abs_nonneg x) n))
          hsum_choose (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          (mul_nonneg (pow_nonneg (abs_nonneg x) n) (pow_nonneg (Real.exp_pos 1).le n))
    _ = (2 * Real.exp 1 * |x|) ^ n := by rw [mul_pow, mul_pow]; ring

/-- Analytic real-variable exact-occurrence EGF identity: for every `x : ℝ` with
`|x| < (2 * Real.exp 1)⁻¹`, the series
`∑_{k ≥ 1} ((-x)^k / k!) * (d/dx)^k (W_{r,k}^v(-x))` converges to `S_r^v(x)`. -/
theorem hasSum_permExactOccEgfReal (v : List α) (r : ℕ) {x : ℝ}
    (hx : |x| < (2 * Real.exp 1)⁻¹) :
    HasSum (fun k : ℕ ↦
        if k = 0 then 0
        else (-x) ^ k / (k.factorial : ℝ) *
          iteratedDeriv k (fun t : ℝ ↦ wordExactOccEgfReal v r k (-t)) x)
      (permExactOccEgfReal v r x) := by
  let A := egfDoubleTerm v r x
  have h2ex_lt : 2 * Real.exp 1 * |x| < 1 := by
    have hpos : 0 < 2 * Real.exp 1 := by positivity
    exact (mul_lt_mul_of_pos_left hx hpos).trans_eq (mul_inv_cancel₀ hpos.ne')
  have hsumm_norm_swap : Summable (fun p : ℕ × ℕ ↦ ‖A p.2 p.1‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun n ↦ summable_of_ne_finset_zero (s := Finset.Icc 1 n) fun k hk ↦ by
      dsimp only [A]; rw [egfDoubleTerm_eq_zero_of_notMem_Icc v r x hk, norm_zero], ?_⟩
    refine (summable_geometric_of_lt_one (by positivity) h2ex_lt).of_nonneg_of_le
      (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [tsum_eq_sum (s := Finset.Icc 1 n) fun k hk ↦ by
      dsimp only [A]; rw [egfDoubleTerm_eq_zero_of_notMem_Icc v r x hk, norm_zero]]
    exact norm_egfDoubleTerm_row_sum_le v r x n
  have hsumm_prod : Summable (Function.uncurry A) := by
    have hnorm : Summable (fun p : ℕ × ℕ ↦ ‖Function.uncurry A p‖) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mp hsumm_norm_swap
    exact hnorm.of_norm
  have hlhs : ∀ k : ℕ,
      (if k = 0 then 0
        else (-x) ^ k / (k.factorial : ℝ) *
          iteratedDeriv k (fun t : ℝ ↦ wordExactOccEgfReal v r k (-t)) x) = ∑' n : ℕ, A k n := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [A, egfDoubleTerm]
    · have hk1 : 1 ≤ k := hk
      simp only [hk.ne', ↓reduceIte]
      rw [iteratedDeriv_wordExactOccEgfReal_neg v r hk1 x, ← mul_assoc, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hsign : (-x) ^ k / (k.factorial : ℝ) * (-1 : ℝ) ^ k = x ^ k / (k.factorial : ℝ) := by
        rw [div_mul_eq_mul_div, ← mul_pow]; simp
      by_cases hkn : k ≤ n
      · simp only [A, egfDoubleTerm, hk1, hkn, and_self, ↓reduceIte, not_lt.mpr hkn, hsign]
      · simp [A, egfDoubleTerm, hkn, lt_of_not_ge hkn]
  have hrhs : ∀ n : ℕ,
      ∑' k : ℕ, A k n =
        if n = 0 then 0 else ((List.exactOccPerm v r n).card : ℝ) / (n.factorial : ℝ) * x ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [↓reduceIte]
      refine (tsum_congr fun k ↦ ?_).trans tsum_zero
      simp only [A, egfDoubleTerm]; split_ifs with h <;> first | omega | rfl
    · simp only [hn.ne', ↓reduceIte]
      rw [tsum_eq_sum (s := Finset.Icc 1 n) fun k hk ↦
        egfDoubleTerm_eq_zero_of_notMem_Icc v r x hk]
      have hterm : ∀ k ∈ Finset.Icc 1 n,
          A k n = x ^ n / (n.factorial : ℝ) *
            ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
              ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ)) := by
        intro k hk
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        have hpow : x ^ k * (-x) ^ (n - k) = (-1 : ℝ) ^ (n - k) * x ^ n := by
          rw [neg_eq_neg_one_mul, mul_pow, ← mul_assoc, mul_comm (x ^ k), mul_assoc, ← pow_add,
            Nat.add_sub_of_le hkn]
        simp only [A, egfDoubleTerm, hk1, hkn, and_self, ↓reduceIte]
        calc x ^ k / (k.factorial : ℝ) *
              (((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) /
                ((n - k).factorial : ℝ) * (-x) ^ (n - k))
          _ = (x ^ k * (-x) ^ (n - k)) *
                ((1 / (k.factorial : ℝ)) * (1 / ((n - k).factorial : ℝ))) *
                ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) := by ring
          _ = x ^ n / (n.factorial : ℝ) *
                ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
                  ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ)) := by
              rw [hpow, one_div_factorial_mul_sub hkn]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have halt : (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
            ((List.exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ)) =
          ((List.exactOccPerm v r n).card : ℝ) := by
        simpa [Int.cast_sum] using
          (congrArg (Int.cast (R := ℝ)) (card_exactOccPerm_eq_alt_sum v r hn)).symm
      rw [halt]; ring
  have hhas : HasSum (fun k : ℕ ↦ ∑' n : ℕ, A k n) (permExactOccEgfReal v r x) := by
    rw [permExactOccEgfReal_def, ← tsum_congr hrhs, hsumm_prod.tsum_comm]
    exact hsumm_prod.prod.hasSum
  exact hhas.congr_fun hlhs

end AnalyticRealEGF

end Papers.arxiv_2102_00443
