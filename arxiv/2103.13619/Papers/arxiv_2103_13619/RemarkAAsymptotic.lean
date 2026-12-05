module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2103_13619.TotientFareyCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Harmonic.Bounds
import Papers.arxiv_2103_13619.DirichletGcd
import Papers.arxiv_2103_13619.NiederreiterFarey
import Papers.arxiv_2103_13619.VinogradovLargeSieve

/-!
# Single-Level Coprime Fraction Asymptotic

This module proves the asymptotic formula for the single-level coprime fraction counting function
`Papers.arxiv_2103_13619.coprimeFracSum` ($A(m, t, u)$):
$$A(m, t, u) = \frac{3 t u m^2}{\pi^2} + O\bigl(m^{3/2} (\log m)^{9/2}\bigr),$$
established uniformly for all $t, u \in [0, 1]$ and specialized to fixed $t, u \in [0, 1]$.

## Main declarations

- `Papers.arxiv_2103_13619.exists_abs_coprimeFracSum_sub_le`: uniform quantitative error bound
  $|A(m, t, u) - 3 t u m^2 / \pi^2| \le C m^{3/2} (\log m)^{9/2}$ for all $m \ge 2$ and
  $t, u \in [0, 1]$.
- `Papers.arxiv_2103_13619.coprimeFracSum_sub_isBigO`: asymptotic `BigO` formulation for fixed
  $t, u \in [0, 1]$.

## Source correspondence

- `BalancedWords4.tex`, Section 5, Remark 10 (``,
  lines 832–840):
  `Papers.arxiv_2103_13619.exists_abs_coprimeFracSum_sub_le`,
  `Papers.arxiv_2103_13619.coprimeFracSum_sub_isBigO`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter CircleMethod
open scoped Finset Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_2103_13619

section ElementaryHelpers

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | h
  · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma rpow_nine_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ (9 / 2 : ℝ) = x ^ 4 * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | h
  · simp [Real.zero_rpow (by norm_num : (9 / 2 : ℝ) ≠ 0)]
  · rw [show (9 / 2 : ℝ) = ((4 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add h,
      Real.rpow_natCast, Real.sqrt_eq_rpow]

private lemma one_le_log_of_ge_hundred {m : ℕ} (hm : 100 ≤ m) : (1 : ℝ) ≤ Real.log (m : ℝ) := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

private lemma log_two_mul_le_two_log {m : ℕ} (hm : 100 ≤ m) :
    Real.log (2 * (m : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [Real.log_mul two_ne_zero hm_pos.ne']
  linarith [Real.log_le_log two_pos (by exact_mod_cast (by omega : 2 ≤ m) : (2 : ℝ) ≤ (m : ℝ))]

private lemma sum_Icc_inv_le_two_log {m : ℕ} (hm : 100 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, ((k : ℝ))⁻¹ ≤ 2 * Real.log (m : ℝ) := by
  have hharm : (harmonic m : ℝ) = ∑ k ∈ Finset.Icc 1 m, ((k : ℝ))⁻¹ := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]
  rw [← hharm]; linarith [harmonic_le_one_add_log m, one_le_log_of_ge_hundred hm]

private lemma sum_Icc_eq_sum_dyadic {E : Type*} [AddCommMonoid E] (U : ℕ) (f : ℕ → E) :
    ∑ n ∈ Finset.Icc 1 U, f n = ∑ j ∈ Finset.range (Nat.log 2 U + 1),
      ∑ n ∈ Finset.Icc 1 U ∩ Finset.Ico (2 ^ j) (2 * 2 ^ j), f n := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.log_mono_right (Finset.mem_Icc.mp hn).2)))]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext n; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc, Finset.mem_Ico]
  refine ⟨fun ⟨⟨h1, hU⟩, hl⟩ ↦ ⟨⟨h1, hU⟩, by rw [← hl]; exact Nat.pow_log_le_self 2 (by omega),
    by rw [← hl, mul_comm, ← pow_succ]; exact Nat.lt_pow_succ_log_self one_lt_two n⟩,
    fun ⟨⟨h1, hU⟩, hlo, hhi⟩ ↦ ⟨⟨h1, hU⟩,
      Nat.log_eq_of_pow_le_of_lt_pow hlo (by rwa [pow_succ, mul_comm])⟩⟩

private lemma nat_log_two_add_one_le {U m : ℕ} (hU : 1 ≤ U) (hUm : U ≤ m) (hm : 100 ≤ m) :
    ((Nat.log 2 U + 1 : ℕ) : ℝ) ≤ 3 * Real.log (m : ℝ) := by
  have hlog : ((Nat.log 2 U : ℕ) : ℝ) * Real.log 2 ≤ Real.log (U : ℝ) := by
    have := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : ((2 : ℝ) ^ (Nat.log 2 U)) ≤ (U : ℝ))
    rwa [Real.log_pow] at this
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogU : Real.log (U : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hU) (by exact_mod_cast hUm)
  have : ((Nat.log 2 U : ℕ) : ℝ) ≤ 2 * Real.log (m : ℝ) := by nlinarith only [hlog, hlog2, hlogU]
  push_cast; linarith [one_le_log_of_ge_hundred hm]

private lemma sum_range_pow_two_le {U : ℕ} (hU : 1 ≤ U) :
    ∑ j ∈ Finset.range (Nat.log 2 U + 1), ((2 ^ j : ℕ) : ℝ) ≤ 2 * (U : ℝ) := by
  have hcast : (∑ j ∈ Finset.range (Nat.log 2 U + 1), ((2 ^ j : ℕ) : ℝ)) =
      (2 : ℝ) ^ (Nat.log 2 U + 1) - 1 := by
    have := geom_sum_mul (2 : ℝ) (Nat.log 2 U + 1)
    norm_num at this; simpa [Nat.cast_pow] using this
  have hpow : (2 : ℝ) ^ (Nat.log 2 U) ≤ (U : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  rw [hcast, pow_succ]; linarith

private lemma sqrt_two_pow (j : ℕ) : Real.sqrt ((2 ^ j : ℕ) : ℝ) = (Real.sqrt 2) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity), ih, pow_succ]

private lemma sum_range_sqrt_pow_two_le {U : ℕ} (hU : 1 ≤ U) :
    ∑ j ∈ Finset.range (Nat.log 2 U + 1), Real.sqrt ((2 ^ j : ℕ) : ℝ) ≤ 4 * Real.sqrt (U : ℝ) := by
  have hrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hrt2_gt : (1 : ℝ) < Real.sqrt 2 := by nlinarith only [hrt2, Real.sqrt_nonneg 2]
  simp_rw [sqrt_two_pow]
  have hle_U : (Real.sqrt 2) ^ (Nat.log 2 U) ≤ Real.sqrt (U : ℝ) :=
    sqrt_two_pow _ ▸ Real.sqrt_le_sqrt (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have h1 := geom_sum_mul (Real.sqrt 2) (Nat.log 2 U + 1); rw [pow_succ] at h1
  have hc : Real.sqrt 2 ≤ 4 * (Real.sqrt 2 - 1) := by nlinarith only [hrt2, hrt2_gt]
  have hmul := mul_le_mul hle_U hc (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _)
  exact le_of_mul_le_mul_right (by linarith) (sub_pos.mpr hrt2_gt)

private lemma sum_range_inv_sqrt_pow_two_le (r : ℕ) :
    ∑ j ∈ Finset.range r, (Real.sqrt ((2 ^ j : ℕ) : ℝ))⁻¹ ≤ 4 := by
  have hrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hrt2_gt : (1 : ℝ) < Real.sqrt 2 := by nlinarith only [hrt2, hrt2_pos]
  simp_rw [sqrt_two_pow, ← inv_pow]
  have hinv_le : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
    rw [inv_le_comm₀ hrt2_pos (by norm_num)]; nlinarith only [hrt2, hrt2_pos]
  have hg := geom_sum_mul (Real.sqrt 2)⁻¹ r
  exact le_of_mul_le_mul_right
    (by linarith [show (0 : ℝ) ≤ ((Real.sqrt 2)⁻¹) ^ r by positivity])
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hrt2_gt))

private lemma coprimeFracSum_zero_right (m : ℕ) (t : ℝ) : coprimeFracSum m t 0 = 0 := by
  rw [coprimeFracSum_def]; exact Finset.sum_eq_zero fun j _ ↦ Finset.card_eq_zero.mpr
    (Finset.filter_eq_empty_iff.mpr fun i _ h ↦ by
      linarith [Int.fract_nonneg ((m : ℝ) * (i : ℝ) / (j : ℝ)), h.2.2])

private lemma coprimeFracSum_mono_t {m : ℕ} {t₁ t₂ u : ℝ} (ht : t₁ ≤ t₂) :
    coprimeFracSum m t₁ u ≤ coprimeFracSum m t₂ u := by
  rw [coprimeFracSum_def, coprimeFracSum_def]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card fun _ hi ↦ by
    simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1, hi.2.2.1.trans ht, hi.2.2.2⟩

private lemma coprimeFracSum_le_sq (m : ℕ) (t u : ℝ) : coprimeFracSum m t u ≤ m ^ 2 := by
  rw [coprimeFracSum_def]
  calc _ ≤ ∑ j ∈ Finset.Icc 1 m, (Finset.range j).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_le _ _
    _ ≤ ∑ _j ∈ Finset.Icc 1 m, m :=
          Finset.sum_le_sum fun j hj ↦ by rw [Finset.card_range]; exact (Finset.mem_Icc.mp hj).2
    _ = m ^ 2 := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp [sq]

private lemma coprimeFracSum_le_one_of_lt_inv {m : ℕ} (hm : 1 ≤ m) {t u : ℝ}
    (ht : t < 1 / (m : ℝ)) : coprimeFracSum m t u ≤ 1 := by
  rw [coprimeFracSum_def]
  refine (Finset.sum_le_sum (g := fun j ↦ if j = 1 then 1 else 0) fun j hj ↦ ?_).trans_eq
    (by rw [Finset.sum_ite_eq']; simp [hm])
  have hj1 := (Finset.mem_Icc.mp hj).1; have hjm := (Finset.mem_Icc.mp hj).2
  refine (Finset.card_le_card (t := if j = 1 then {0} else ∅) fun i hi ↦ ?_).trans_eq
    (by split_ifs <;> simp)
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  have hi0 : i = 0 := by
    by_contra hne
    have hle : 1 / (m : ℝ) ≤ (i : ℝ) / (j : ℝ) :=
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr hj1) (by exact_mod_cast hjm)).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.pos_of_ne_zero hne) (Nat.cast_nonneg j))
    linarith [hi.2.2.1]
  subst hi0; have : j = 1 := by simpa using hi.2.1
  simp [this]

private lemma coprimeFracSum_eq_of_ge_sub_inv {m p : ℕ} (hm : 2 ≤ m) (hp : m ^ 2 < p)
    {t u : ℝ} (ht1 : ((p - 1 : ℕ) : ℝ) / (p : ℝ) ≤ t) :
    coprimeFracSum m t u = coprimeFracSum m (((p - 1 : ℕ) : ℝ) / (p : ℝ)) u := by
  rw [coprimeFracSum_def, coprimeFracSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ congrArg Finset.card ?_
  have hj1 := (Finset.mem_Icc.mp hj).1; have hjm := (Finset.mem_Icc.mp hj).2
  ext i; simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hij, hcop, _, hfr⟩ ↦ ⟨hij, hcop, ?_, hfr⟩,
    fun ⟨hij, hcop, hle, hfr⟩ ↦ ⟨hij, hcop, hle.trans ht1, hfr⟩⟩
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hj1) (by exact_mod_cast (by nlinarith : 0 < p))]
  have h1 : i * p + p ≤ j * p := by nlinarith
  have hjp : j ≤ p := by nlinarith
  have h2 : (p - 1) * j + j = j * p := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j (by nlinarith)),
      mul_comm]
  exact_mod_cast (by omega : i * p ≤ (p - 1) * j)

private lemma exists_abs_coprimeFracSum_one_sub_main_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(coprimeFracSum m t 1 : ℝ) - 3 * t * (m : ℝ) ^ 2 / Real.pi ^ 2| ≤
        C * (m : ℝ) * Real.log (m : ℝ) := by
  obtain ⟨C₁, hC₁, hFar⟩ := exists_abs_coprimeFracSum_one_sub_le
  obtain ⟨C₂, hC₂, hTot⟩ := exists_abs_totientSummatory_sub_le
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₁ / Real.log 2 + C₂, by positivity, fun m hm t ⟨ht0, ht1⟩ ↦ ?_⟩
  have hlogm : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log two_pos (by exact_mod_cast hm)
  have hC1_le : C₁ * (m : ℝ) ≤ (C₁ / Real.log 2) * (m : ℝ) * Real.log (m : ℝ) :=
    (by field_simp [hlog2.ne'] : C₁ * (m : ℝ) = (C₁ / Real.log 2) * (m : ℝ) * Real.log 2).trans_le
      (by gcongr)
  rw [show (coprimeFracSum m t 1 : ℝ) - 3 * t * (m : ℝ) ^ 2 / Real.pi ^ 2 =
      ((coprimeFracSum m t 1 : ℝ) - t * (totientSummatory m : ℝ)) +
        t * ((totientSummatory m : ℝ) - 3 * (m : ℝ) ^ 2 / Real.pi ^ 2) by ring]
  calc _ ≤ |(coprimeFracSum m t 1 : ℝ) - t * (totientSummatory m : ℝ)| +
            |t * ((totientSummatory m : ℝ) - 3 * (m : ℝ) ^ 2 / Real.pi ^ 2)| := abs_add_le _ _
    _ ≤ C₁ * (m : ℝ) + 1 * (C₂ * (m : ℝ) * Real.log (m : ℝ)) := by
        rw [abs_mul, abs_of_nonneg ht0]
        exact add_le_add (hFar m (by omega) t ⟨ht0, ht1⟩)
          (mul_le_mul ht1 (hTot m hm) (abs_nonneg _) zero_le_one)
    _ ≤ (C₁ / Real.log 2 + C₂) * (m : ℝ) * Real.log (m : ℝ) := by linarith

end ElementaryHelpers

section FourierTruncation

private lemma vinogradovCoeff_neg (α β J : ℝ) (h : ℤ) :
    vinogradovCoeff α β J (-h) = star (vinogradovCoeff α β J h) := by
  rw [vinogradovCoeff_def, vinogradovCoeff_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, Complex.star_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_stdExp]; congr 2; push_cast; ring

private lemma norm_vinogradovCoeff_le_inv {α β J : ℝ} (hαβ : α ≤ β) (hJ : 0 < J)
    (hW : β - α + 1 / J < 1) {h : ℕ} (hh : 1 ≤ h) :
    ‖vinogradovCoeff α β J (h : ℤ)‖ ≤ ((h : ℝ))⁻¹ := by
  have hbd := (norm_vinogradovCoeff_le hαβ hJ hW (by omega : (h : ℤ) ≠ 0)).trans (min_le_left _ _)
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h)] at hbd
  have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  calc _ ≤ 2 / (Real.pi * (h : ℝ)) := hbd
    _ ≤ 1 / (h : ℝ) := by rw [div_le_div_iff₀ (by positivity) hh_pos]; nlinarith only [hpi, hh_pos]
    _ = ((h : ℝ))⁻¹ := one_div _

private lemma sum_Ioc_inv_sq_le {m N : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Ioc m N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (m : ℝ) := by
  rcases le_or_gt N m with hNm | hmN
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have htele : ∀ k : ℕ, ∑ n ∈ Finset.Ioc m (m + k), (1 : ℝ) / (n : ℝ) ^ 2 ≤
        1 / (m : ℝ) - 1 / ((m + k : ℕ) : ℝ) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hIoc : Finset.Ioc m (m + (k + 1)) = insert (m + k + 1) (Finset.Ioc m (m + k)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp)]
        have ha : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k)
        have hb : (0 : ℝ) < ((m + (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k + 1)
        have hstep : (1 : ℝ) / ((m + k + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / ((m + k : ℕ) : ℝ) - 1 / ((m + (k + 1) : ℕ) : ℝ) := by
          rw [show 1 / ((m + k : ℕ) : ℝ) - 1 / ((m + (k + 1) : ℕ) : ℝ) =
              1 / (((m + k : ℕ) : ℝ) * ((m + (k + 1) : ℕ) : ℝ)) by
                field_simp [ha.ne', hb.ne']; push_cast; ring]
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith only [ha])
        linarith
    rw [show N = m + (N - m) by omega]
    linarith [htele (N - m), show (0 : ℝ) ≤ 1 / ((m + (N - m) : ℕ) : ℝ) by positivity]

private lemma norm_vinogradovWindow_sub_trunc_le {α β J : ℝ} (hαβ : α ≤ β) (hJ : 0 < J)
    (hW : β - α + 1 / J < 1) {m : ℕ} (hm : 1 ≤ m) (z : ℝ) :
    ‖(vinogradovWindow α β J z : ℂ) - ((β - α + 1 / J : ℝ) : ℂ) -
        ∑ h ∈ Finset.Icc 1 m, vinogradovCoeff α β J (h : ℤ) * stdExp ((h : ℝ) * z) -
        star (∑ h ∈ Finset.Icc 1 m, vinogradovCoeff α β J (h : ℤ) * stdExp ((h : ℝ) * z))‖ ≤
      J / (m : ℝ) := by
  let f : ℤ → ℂ := fun h ↦ vinogradovCoeff α β J h * stdExp ((h : ℝ) * z)
  let φ : ℕ → Finset ℤ := fun N ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsum_pm : ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n) →
      ∑ h ∈ s.image (fun n : ℕ ↦ (n : ℤ)) ∪ s.image (fun n : ℕ ↦ -(n : ℤ)), f h =
        (∑ n ∈ s, f (n : ℤ)) + ∑ n ∈ s, f (-(n : ℤ)) := fun s hs ↦ by
    have hd : Disjoint (s.image (fun n : ℕ ↦ (n : ℤ))) (s.image (fun n : ℕ ↦ -(n : ℤ))) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases Finset.mem_image.mp h1 with ⟨n₁, hn₁, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨n₂, hn₂, heq⟩
        have := hs n₁ hn₁; have := hs n₂ hn₂; omega
    rw [Finset.sum_union hd, Finset.sum_image (fun _ _ _ _ h ↦ by omega),
      Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  have hφ_tend : Tendsto φ atTop atTop := Filter.tendsto_atTop_atTop.mpr fun s ↦
    ⟨s.sup Int.natAbs, fun N hN h hh ↦ by
      have : h.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hh).trans hN
      rw [Finset.mem_Icc]; omega⟩
  have hlim := (((hasSum_vinogradovCoeff_mul_stdExp hαβ hJ hW z).comp hφ_tend).sub_const
    (∑ h ∈ φ m, f h)).norm
  have htail : ∀ N : ℕ, m ≤ N → ‖(∑ h ∈ φ N, f h) - (∑ h ∈ φ m, f h)‖ ≤ J / (m : ℝ) := fun N hN ↦ by
    rw [← Finset.sum_sdiff (fun h hh ↦ by rw [Finset.mem_Icc] at hh ⊢; omega : φ m ⊆ φ N),
      add_sub_cancel_right]
    have hsdiff : φ N \ φ m = (Finset.Ioc m N).image (fun n : ℕ ↦ (n : ℤ)) ∪
        (Finset.Ioc m N).image (fun n : ℕ ↦ -(n : ℤ)) := by
      ext h; simp only [φ, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union, Finset.mem_image,
        Finset.mem_Ioc]
      refine ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ?_,
        fun h' ↦ by rcases h' with ⟨_, ⟨_, _⟩, rfl⟩ | ⟨_, ⟨_, _⟩, rfl⟩ <;> omega⟩
      rcases lt_or_ge h 0 with _ | _
      · exact Or.inr ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inl ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
    have hbd_n : ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) → ∀ n ∈ Finset.Ioc m N,
        ‖f (sgn * (n : ℤ))‖ ≤ (2 * J / Real.pi ^ 2) * (1 / (n : ℝ) ^ 2) := fun sgn hs n hn ↦ by
      have hn0 : sgn * (n : ℤ) ≠ 0 := by
        have := (Finset.mem_Ioc.mp hn).1; rcases hs with rfl | rfl <;> omega
      dsimp only [f]; rw [norm_mul, norm_stdExp, mul_one]
      have hsq : ((sgn * (n : ℤ) : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
        rcases hs with rfl | rfl <;> push_cast <;> ring
      calc _ ≤ 2 * J / (Real.pi * ((sgn * (n : ℤ) : ℤ) : ℝ)) ^ 2 :=
            (norm_vinogradovCoeff_le hαβ hJ hW hn0).trans (min_le_right _ _)
        _ = (2 * J / Real.pi ^ 2) * (1 / (n : ℝ) ^ 2) := by rw [mul_pow, hsq]; ring
    rw [hsdiff, hsum_pm (Finset.Ioc m N) fun _ hn ↦ by have := (Finset.mem_Ioc.mp hn).1; omega]
    have hpi : (4 : ℝ) / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    calc _ ≤ (∑ n ∈ Finset.Ioc m N, ‖f (n : ℤ)‖) + (∑ n ∈ Finset.Ioc m N, ‖f (-(n : ℤ))‖) :=
          (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
      _ ≤ (∑ n ∈ Finset.Ioc m N, (2 * J / Real.pi ^ 2) * (1 / (n : ℝ) ^ 2)) +
            (∑ n ∈ Finset.Ioc m N, (2 * J / Real.pi ^ 2) * (1 / (n : ℝ) ^ 2)) :=
          add_le_add (Finset.sum_le_sum fun n hn ↦ by simpa using hbd_n 1 (Or.inl rfl) n hn)
            (Finset.sum_le_sum fun n hn ↦ by simpa using hbd_n (-1) (Or.inr rfl) n hn)
      _ = (4 / Real.pi ^ 2) * J * ∑ n ∈ Finset.Ioc m N, (1 : ℝ) / (n : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 1 * J * (1 / (m : ℝ)) := by have := sum_Ioc_inv_sq_le (N := N) hm; gcongr
      _ = J / (m : ℝ) := by ring
  have hle : ‖(vinogradovWindow α β J z : ℂ) - ∑ h ∈ φ m, f h‖ ≤ J / (m : ℝ) :=
    le_of_tendsto hlim (eventually_atTop.mpr ⟨m, htail⟩)
  have hsplit : ∑ h ∈ φ m, f h = ((β - α + 1 / J : ℝ) : ℂ) +
      ∑ h ∈ Finset.Icc 1 m, vinogradovCoeff α β J (h : ℤ) * stdExp ((h : ℝ) * z) +
      star (∑ h ∈ Finset.Icc 1 m, vinogradovCoeff α β J (h : ℤ) * stdExp ((h : ℝ) * z)) := by
    have hset : φ m = insert (0 : ℤ) ((Finset.Icc 1 m).image (fun n : ℕ ↦ (n : ℤ)) ∪
        (Finset.Icc 1 m).image (fun n : ℕ ↦ -(n : ℤ))) := by
      ext h; simp only [φ, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      refine ⟨fun ⟨_, _⟩ ↦ ?_,
        fun h' ↦ by rcases h' with rfl | ⟨_, ⟨_, _⟩, rfl⟩ | ⟨_, ⟨_, _⟩, rfl⟩ <;> omega⟩
      rcases lt_trichotomy h 0 with _ | rfl | _
      · exact Or.inr (Or.inr ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩)
    have h0not : (0 : ℤ) ∉ (Finset.Icc 1 m).image (fun n : ℕ ↦ (n : ℤ)) ∪
        (Finset.Icc 1 m).image (fun n : ℕ ↦ -(n : ℤ)) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
      exact ⟨fun _ hn _ ↦ by omega, fun _ hn _ ↦ by omega⟩
    rw [hset, Finset.sum_insert h0not, hsum_pm (Finset.Icc 1 m) fun _ hn ↦ (Finset.mem_Icc.mp hn).1,
      add_assoc]
    have hstar : ∑ n ∈ Finset.Icc 1 m, f (-(n : ℤ)) =
        star (∑ h ∈ Finset.Icc 1 m, vinogradovCoeff α β J (h : ℤ) * stdExp ((h : ℝ) * z)) := by
      rw [star_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [f]
      rw [vinogradovCoeff_neg, Complex.star_def, map_mul, ← Complex.star_def, star_stdExp]
      congr 2; push_cast; ring
    rw [show f 0 = ((β - α + 1 / J : ℝ) : ℂ) by simp [f, vinogradovCoeff_zero hαβ hJ hW], hstar]
    rfl
  rw [hsplit] at hle; simpa only [sub_add_eq_sub_sub] using hle

end FourierTruncation

section DyadicLargeSieve

private noncomputable def cexp (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ : ℂ))

private lemma norm_cexp (θ : ℝ) : ‖cexp θ‖ = 1 := by
  dsimp only [cexp]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

private lemma sum_near_mul_le {m L M : ℕ} (hm : 100 ≤ m) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hLm : L ≤ m) {α β J Y : ℝ} (hαβ : α ≤ β) (hJ : 0 < J) (hW : β - α + 1 / J < 1)
    (hY : 1 / Y ≤ 1) {S_H S_A : Finset ℕ} (hSH : S_H ⊆ Finset.Ico L (2 * L))
    (hSA : S_A ⊆ Finset.Ico M (2 * M)) (x : ℝ) :
    ∑ p ∈ ((S_H ×ˢ S_A) ×ˢ (S_H ×ˢ S_A)).filter
        (fun p ↦ |(p.1.1 : ℝ) * (p.1.2 : ℝ) - (p.2.1 : ℝ) * (p.2.2 : ℝ)| < 1 / Y),
        ‖(vinogradovCoeff α β J (p.1.1 : ℤ) * cexp (Real.log (p.1.2 : ℝ) * x)) *
          (vinogradovCoeff α β J (p.2.1 : ℤ) * cexp (Real.log (p.2.2 : ℝ) * x))‖ ≤
      75 * (M : ℝ) / (L : ℝ) * Real.log (m : ℝ) := by
  classical
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hv_le : ∀ h ∈ S_H, ‖vinogradovCoeff α β J (h : ℤ)‖ ≤ 1 / (L : ℝ) := fun h hh ↦ by
    have hlo : L ≤ h := (Finset.mem_Ico.mp (hSH hh)).1
    exact (norm_vinogradovCoeff_le_inv hαβ hJ hW (hL.trans hlo)).trans
      (by rw [← one_div]; exact one_div_le_one_div_of_le hL_pos (by exact_mod_cast hlo))
  let F := ((S_H ×ˢ S_A) ×ˢ (S_H ×ˢ S_A)).filter
    (fun p ↦ |(p.1.1 : ℝ) * (p.1.2 : ℝ) - (p.2.1 : ℝ) * (p.2.2 : ℝ)| < 1 / Y)
  let T := (Finset.Ico L (2 * L) ×ˢ Finset.Ico M (2 * M)).sigma fun q ↦
    (Finset.Ico M (2 * M) ×ˢ Finset.Ico L (2 * L)).filter
      (fun r : ℕ × ℕ ↦ (q.1 : ℤ) * (r.1 : ℤ) - (q.2 : ℤ) * (r.2 : ℤ) = 0)
  have hcard_le : F.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (⟨(p.1.1, p.2.2), (p.1.2, p.2.1)⟩ :
      Σ _ : ℕ × ℕ, ℕ × ℕ)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
    · simp only [F, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_sigma] at hp ⊢
      refine ⟨⟨hSH hp.1.1.1, hSA hp.1.2.2⟩, ⟨hSA hp.1.1.2, hSH hp.1.2.1⟩, ?_⟩
      have hlt1 : |(((p.1.1 : ℤ) * (p.1.2 : ℤ) - (p.2.2 : ℤ) * (p.2.1 : ℤ) : ℤ) : ℝ)| < 1 := by
        rw [show (((p.1.1 : ℤ) * (p.1.2 : ℤ) - (p.2.2 : ℤ) * (p.2.1 : ℤ) : ℤ) : ℝ) =
            (p.1.1 : ℝ) * (p.1.2 : ℝ) - (p.2.1 : ℝ) * (p.2.2 : ℝ) by push_cast; ring]
        exact hp.2.trans_le hY
      have hlt_int : |(p.1.1 : ℤ) * (p.1.2 : ℤ) - (p.2.2 : ℤ) * (p.2.1 : ℤ)| < 1 := by
        exact_mod_cast hlt1
      rw [abs_lt] at hlt_int; omega
    · simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
      rcases p₁ with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases p₂ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
  have hT_card : (T.card : ℝ) ≤ 75 * (L : ℝ) * (M : ℝ) * Real.log (m : ℝ) := by
    have hT_nat : T.card ≤
        ∑ h₁ ∈ Finset.Ico L (2 * L), ∑ a₂ ∈ Finset.Ico M (2 * M), Nat.gcd h₁ a₂ := by
      rw [Finset.card_sigma, Finset.sum_product]
      exact Finset.sum_le_sum fun _ hh₁ ↦ Finset.sum_le_sum fun _ ha₂ ↦
        card_Ico_linear_eq_le_gcd hL hM hh₁ ha₂ 0
    have hmin_le : (min L M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (min_le_left L M).trans hLm
    have hmin_pos : (0 : ℝ) < (min L M : ℝ) := by exact_mod_cast lt_min hL hM
    have hlog_le : 1 + Real.log (2 * (min L M : ℝ)) ≤ 3 * Real.log (m : ℝ) := by
      have h1 : Real.log (2 * (min L M : ℝ)) ≤ Real.log (2 * (m : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith [log_two_mul_le_two_log hm, one_le_log_of_ge_hundred hm]
    calc (T.card : ℝ) ≤ 25 * (L : ℝ) * (M : ℝ) * (1 + Real.log (2 * (min L M : ℝ))) :=
          (by exact_mod_cast hT_nat : (T.card : ℝ) ≤ _).trans (sum_Ico_gcd_le hL hM)
      _ ≤ 25 * (L : ℝ) * (M : ℝ) * (3 * Real.log (m : ℝ)) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ _p ∈ F, (1 / (L : ℝ) ^ 2) := Finset.sum_le_sum fun p hp ↦ by
        have hp_m := (Finset.mem_filter.mp hp).1
        rw [Finset.mem_product, Finset.mem_product, Finset.mem_product] at hp_m
        rw [norm_mul, norm_mul, norm_mul, norm_cexp, norm_cexp, mul_one, mul_one]
        exact (mul_le_mul (hv_le _ hp_m.1.1) (hv_le _ hp_m.2.1) (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
    _ = (F.card : ℝ) * (1 / (L : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (75 * (L : ℝ) * (M : ℝ) * Real.log (m : ℝ)) * (1 / (L : ℝ) ^ 2) := by
        have : (F.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard_le
        gcongr; exact this.trans hT_card
    _ = _ := by field_simp [hL_pos.ne']

private lemma sum_near_inv_le {m L M N : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (hM : 1 ≤ M) (hN : 1 ≤ N)
    {S_B : Finset ℕ} (hSB : S_B ⊆ Finset.Ico N (2 * N)) (x : ℝ) :
    ∑ q ∈ (S_B ×ˢ S_B).filter
        (fun q ↦ |(m : ℝ) / (q.1 : ℝ) - (m : ℝ) / (q.2 : ℝ)| < 1 / (4 * (L : ℝ) * (M : ℝ))),
        ‖cexp (-(Real.log (q.1 : ℝ) * x)) * cexp (-(Real.log (q.2 : ℝ) * x))‖ ≤
      (N : ℝ) * (1 + 2 * (N : ℝ) ^ 2 / ((m : ℝ) * (L : ℝ) * (M : ℝ))) := by
  classical
  let F := (S_B ×ˢ S_B).filter
    (fun q ↦ |(m : ℝ) / (q.1 : ℝ) - (m : ℝ) / (q.2 : ℝ)| < 1 / (4 * (L : ℝ) * (M : ℝ)))
  rw [Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, norm_cexp, norm_cexp, mul_one],
    Finset.sum_const, nsmul_eq_mul, mul_one]
  let R : ℝ := (N : ℝ) ^ 2 / ((m : ℝ) * (L : ℝ) * (M : ℝ)); let D : ℕ := ⌊R⌋₊
  let T := S_B.sigma fun b₁ ↦ Finset.Icc (b₁ - D) (b₁ + D)
  have hcard : F.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun q ↦ ⟨q.1, q.2⟩) (fun q hq ↦ ?_)
      (fun _ _ _ _ h ↦ by simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.1 h.2)
    simp only [F, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
      Finset.mem_Icc] at hq ⊢
    refine ⟨hq.1.1, ?_⟩
    have hb₁ := Finset.mem_Ico.mp (hSB hq.1.1); have hb₂ := Finset.mem_Ico.mp (hSB hq.1.2)
    have hb₁_pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast (by omega : 0 < q.1)
    have hb₂_pos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast (by omega : 0 < q.2)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [show (m : ℝ) / (q.1 : ℝ) - (m : ℝ) / (q.2 : ℝ) =
        (m : ℝ) * ((q.2 : ℝ) - (q.1 : ℝ)) / ((q.1 : ℝ) * (q.2 : ℝ)) by
          field_simp [hb₁_pos.ne', hb₂_pos.ne'],
      abs_div, abs_mul, abs_of_pos hm_pos, abs_of_pos (mul_pos hb₁_pos hb₂_pos)] at hq
    have hprod_le : (q.1 : ℝ) * (q.2 : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
      have h1 : (q.1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hb₁.2.le
      have h2 : (q.2 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hb₂.2.le
      nlinarith only [h1, h2, hb₁_pos, hb₂_pos]
    have h1 := (div_lt_iff₀ (mul_pos hb₁_pos hb₂_pos)).mp hq.2
    have h2 : (1 / (4 * (L : ℝ) * (M : ℝ))) * ((q.1 : ℝ) * (q.2 : ℝ)) ≤
        (N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ)) :=
      (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (by ring)
    have hdiff_lt : |(q.2 : ℝ) - (q.1 : ℝ)| < R :=
      ((lt_div_iff₀' hm_pos).mpr (lt_of_lt_of_le h1 h2)).trans_eq (by dsimp only [R]; ring)
    have hnat_le : Int.natAbs ((q.2 : ℤ) - (q.1 : ℤ)) ≤ D := Nat.le_floor <| by
      have hcast : ((Int.natAbs ((q.2 : ℤ) - (q.1 : ℤ)) : ℕ) : ℝ) = |(q.2 : ℝ) - (q.1 : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
      rw [hcast]; exact hdiff_lt.le
    omega
  have hT_nat : T.card ≤ N * (2 * D + 1) := by
    rw [Finset.card_sigma]
    calc _ ≤ ∑ _b₁ ∈ S_B, (2 * D + 1) := Finset.sum_le_sum fun _ _ ↦ by rw [Nat.card_Icc]; omega
      _ = S_B.card * (2 * D + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N * (2 * D + 1) := by
          have := Finset.card_le_card hSB; rw [Nat.card_Ico, show 2 * N - N = N by omega] at this
          exact Nat.mul_le_mul_right _ this
  have hD_le : (D : ℝ) ≤ R := Nat.floor_le (by dsimp only [R]; positivity)
  calc (F.card : ℝ) ≤ (N : ℝ) * (2 * (D : ℝ) + 1) := by exact_mod_cast hcard.trans hT_nat
    _ ≤ (N : ℝ) * (2 * R + 1) := by gcongr
    _ = _ := by dsimp only [R]; ring

private lemma dyadic_ls_alg {L M N m lg : ℝ} (hL : 1 ≤ L) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hNm : N ≤ m) (hlg : 0 ≤ lg) :
    25 * (1 + 4 * L * M * m / N) * ((75 * M / L * lg) * (N * (1 + 2 * N ^ 2 / (m * L * M)))) ≤
      (150 * Real.sqrt lg * (M * Real.sqrt m + Real.sqrt M * N / Real.sqrt L)) ^ 2 := by
  have hm : 0 < m := by linarith
  have hL0 : 0 < L := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hexp : (1 + 4 * L * M * m / N) * (M / L * (N * (1 + 2 * N ^ 2 / (m * L * M)))) =
      M * N / L + 2 * N ^ 3 / (m * L ^ 2) + 4 * M ^ 2 * m + 8 * M * N ^ 2 / L := by
    field_simp [hL0.ne', hM0.ne', hN0.ne', hm.ne']; ring
  have ht1 : M * N / L ≤ M * N ^ 2 / L := by
    have : N ≤ N ^ 2 := by nlinarith only [hN]
    gcongr
  have ht2 : 2 * N ^ 3 / (m * L ^ 2) ≤ 2 * M * N ^ 2 / L := by
    rw [div_le_div_iff₀ (by positivity) hL0]
    have h1 : m ≤ m * L := by nlinarith only [hL, hm]
    have hN_le : N ≤ m * L * M := by nlinarith only [h1, hM, hNm, hm]
    nlinarith only [hN_le, show 0 ≤ 2 * N ^ 2 * L by positivity]
  have hsum4 : M * N / L + 2 * N ^ 3 / (m * L ^ 2) + 4 * M ^ 2 * m + 8 * M * N ^ 2 / L ≤
      4 * M ^ 2 * m + 11 * (M * N ^ 2 / L) := by
    linarith [show M * N ^ 2 / L + 2 * M * N ^ 2 / L + 8 * M * N ^ 2 / L =
      11 * (M * N ^ 2 / L) by ring]
  rw [mul_pow, mul_pow, Real.sq_sqrt hlg, add_sq, mul_pow, Real.sq_sqrt hm.le, div_pow, mul_pow,
    Real.sq_sqrt hM0.le, Real.sq_sqrt hL0.le]
  have hcross : 0 ≤ 2 * (M * Real.sqrt m) * (Real.sqrt M * N / Real.sqrt L) := by positivity
  have ha : 0 ≤ M ^ 2 * m := by positivity
  have hb : 0 ≤ M * N ^ 2 / L := by positivity
  calc 25 * (1 + 4 * L * M * m / N) * ((75 * M / L * lg) * (N * (1 + 2 * N ^ 2 / (m * L * M))))
      = 1875 * lg * ((1 + 4 * L * M * m / N) * (M / L * (N * (1 + 2 * N ^ 2 / (m * L * M))))) := by
        ring
    _ ≤ 1875 * lg * (4 * M ^ 2 * m + 11 * (M * N ^ 2 / L)) := by rw [hexp]; gcongr
    _ ≤ _ := by nlinarith only [hlg, ha, hb, hcross]

private lemma norm_dyadic_block_le {m L M N : ℕ} (hm : 100 ≤ m) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hN : 1 ≤ N) (hLm : L ≤ m) (hNm : N ≤ m) {α β J : ℝ} (hαβ : α ≤ β)
    (hJ : 0 < J) (hW : β - α + 1 / J < 1) {S_H S_A S_B : Finset ℕ}
    (hSH : S_H ⊆ Finset.Ico L (2 * L)) (hSA : S_A ⊆ Finset.Ico M (2 * M))
    (hSB : S_B ⊆ Finset.Ico N (2 * N)) (x : ℝ) :
    ‖∑ h ∈ S_H, ∑ a ∈ S_A, ∑ b ∈ S_B,
        vinogradovCoeff α β J (h : ℤ) * cexp (Real.log (a : ℝ) * x) *
          cexp (-(Real.log (b : ℝ) * x)) * stdExp ((h : ℝ) * (m : ℝ) * (a : ℝ) / (b : ℝ))‖ ≤
      150 * Real.sqrt (Real.log (m : ℝ)) *
        ((M : ℝ) * Real.sqrt (m : ℝ) + Real.sqrt (M : ℝ) * (N : ℝ) / Real.sqrt (L : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let xf : ℕ × ℕ → ℝ := fun p ↦ (p.1 : ℝ) * (p.2 : ℝ)
  let yf : ℕ → ℝ := fun b ↦ (m : ℝ) / (b : ℝ)
  let αf : ℕ × ℕ → ℂ := fun p ↦ vinogradovCoeff α β J (p.1 : ℤ) * cexp (Real.log (p.2 : ℝ) * x)
  let βf : ℕ → ℂ := fun b ↦ cexp (-(Real.log (b : ℝ) * x))
  rw [show (∑ h ∈ S_H, ∑ a ∈ S_A, ∑ b ∈ S_B, vinogradovCoeff α β J (h : ℤ) *
        cexp (Real.log (a : ℝ) * x) * cexp (-(Real.log (b : ℝ) * x)) *
        stdExp ((h : ℝ) * (m : ℝ) * (a : ℝ) / (b : ℝ))) =
      ∑ p ∈ S_H ×ˢ S_A, ∑ b ∈ S_B, αf p * βf b * stdExp (xf p * yf b) by
        rw [Finset.sum_product]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by dsimp only [αf, βf, xf, yf]; congr 2; ring]
  have hLS := norm_sum_mul_stdExp_le_largeSieve (S_H ×ˢ S_A) S_B
    (by positivity : (0 : ℝ) < 4 * (L : ℝ) * (M : ℝ)) (by positivity : (0 : ℝ) < (m : ℝ) / (N : ℝ))
    xf yf αf βf (fun p hp ↦ by
      rw [Finset.mem_product] at hp; dsimp only [xf]; rw [abs_of_nonneg (by positivity)]
      have h1 : (p.1 : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (hSH hp.1)).2.le
      have h2 : (p.2 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (hSA hp.2)).2.le
      nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2])
    (fun b hb ↦ by
      dsimp only [yf]; rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left hm_pos.le (Nat.cast_pos.mpr hN)
        (by exact_mod_cast (Finset.mem_Ico.mp (hSB hb)).1))
  have h1Y : 1 / ((m : ℝ) / (N : ℝ)) ≤ 1 := by
    rw [one_div_div, div_le_one hm_pos]; exact_mod_cast hNm
  let SA := ∑ p ∈ ((S_H ×ˢ S_A) ×ˢ (S_H ×ˢ S_A)).filter
    (fun p ↦ |xf p.1 - xf p.2| < 1 / ((m : ℝ) / (N : ℝ))), ‖αf p.1 * αf p.2‖
  let SB := ∑ q ∈ (S_B ×ˢ S_B).filter
    (fun q ↦ |yf q.1 - yf q.2| < 1 / (4 * (L : ℝ) * (M : ℝ))), ‖βf q.1 * βf q.2‖
  have hSA_bd : SA ≤ 75 * (M : ℝ) / (L : ℝ) * Real.log (m : ℝ) :=
    sum_near_mul_le hm hL hM hLm hαβ hJ hW h1Y hSH hSA x
  have hSB_bd : SB ≤ (N : ℝ) * (1 + 2 * (N : ℝ) ^ 2 / ((m : ℝ) * (L : ℝ) * (M : ℝ))) :=
    sum_near_inv_le (by omega : 1 ≤ m) hL hM hN hSB x
  have hSA_nn : 0 ≤ SA := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hSB_nn : 0 ≤ SB := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have halg := dyadic_ls_alg (L := (L : ℝ)) (M := (M : ℝ)) (N := (N : ℝ)) (m := (m : ℝ))
    (by exact_mod_cast hL) (by exact_mod_cast hM) (by exact_mod_cast hN) (by exact_mod_cast hNm)
    ((one_le_log_of_ge_hundred hm).trans' zero_le_one)
  have hprod := mul_le_mul hSA_bd hSB_bd hSB_nn (by positivity)
  have hsq : (5 * Real.sqrt (1 + 4 * (L : ℝ) * (M : ℝ) * ((m : ℝ) / (N : ℝ))) *
      Real.sqrt (SA * SB)) ^ 2 ≤ (150 * Real.sqrt (Real.log (m : ℝ)) *
        ((M : ℝ) * Real.sqrt (m : ℝ) + Real.sqrt (M : ℝ) * (N : ℝ) / Real.sqrt (L : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (mul_nonneg hSA_nn hSB_nn),
      show (5 : ℝ) ^ 2 = 25 by norm_num]
    exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans
      (by rw [show 1 + 4 * (L : ℝ) * (M : ℝ) * ((m : ℝ) / (N : ℝ)) =
        1 + 4 * (L : ℝ) * (M : ℝ) * (m : ℝ) / (N : ℝ) by ring]; exact halg)
  exact hLS.trans (le_of_sq_le_sq hsq (by positivity))

private lemma norm_freqSum_le {m k : ℕ} (hm : 100 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {α β J : ℝ} (hαβ : α ≤ β) (hJ : 0 < J) (hW : β - α + 1 / J < 1) (x : ℝ) :
    ‖∑ h ∈ Finset.Icc 1 m, vinogradovCoeff α β J (h : ℤ) *
        ∑ a ∈ Finset.Icc 1 (m / k), ∑ b ∈ Finset.Icc 1 (m / k),
          cexp (Real.log (a : ℝ) * x) * cexp (-(Real.log (b : ℝ) * x)) *
          stdExp ((h : ℝ) * (m : ℝ) * (a : ℝ) / (b : ℝ))‖ ≤
      7500 * ((m : ℝ) * Real.sqrt (m : ℝ) / (k : ℝ)) *
        (Real.log (m : ℝ)) ^ 2 * Real.sqrt (Real.log (m : ℝ)) := by
  let K : ℕ := m / k; let rL := Finset.range (Nat.log 2 m + 1)
  let rK := Finset.range (Nat.log 2 K + 1); let M0 : ℝ := (m : ℝ) * Real.sqrt (m : ℝ) / (k : ℝ)
  have hK1 : 1 ≤ K := Nat.div_pos hkm hk1; have hKm : K ≤ m := Nat.div_le_self m k
  have hK_le : (K : ℝ) ≤ (m : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hk1)]; exact_mod_cast Nat.div_mul_le_self m k
  let term : ℕ → ℕ → ℕ → ℂ := fun h a b ↦ vinogradovCoeff α β J (h : ℤ) *
    cexp (Real.log (a : ℝ) * x) * cexp (-(Real.log (b : ℝ) * x)) *
    stdExp ((h : ℝ) * (m : ℝ) * (a : ℝ) / (b : ℝ))
  let BH : ℕ → Finset ℕ := fun j ↦ Finset.Icc 1 m ∩ Finset.Ico (2 ^ j) (2 * 2 ^ j)
  let BK : ℕ → Finset ℕ := fun j ↦ Finset.Icc 1 K ∩ Finset.Ico (2 ^ j) (2 * 2 ^ j)
  have hpull : (∑ h ∈ Finset.Icc 1 m, vinogradovCoeff α β J (h : ℤ) *
        ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 K,
          cexp (Real.log (a : ℝ) * x) * cexp (-(Real.log (b : ℝ) * x)) *
          stdExp ((h : ℝ) * (m : ℝ) * (a : ℝ) / (b : ℝ))) =
      ∑ jL ∈ rL, ∑ jM ∈ rK, ∑ jN ∈ rK, ∑ h ∈ BH jL, ∑ a ∈ BK jM, ∑ b ∈ BK jN, term h a b := by
    calc _ = ∑ h ∈ Finset.Icc 1 m, ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 K, term h a b :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [term]; ring
      _ = ∑ jL ∈ rL, ∑ h ∈ BH jL, ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 K, term h a b :=
          sum_Icc_eq_sum_dyadic m _
      _ = _ := Finset.sum_congr rfl fun jL _ ↦ by
          calc _ = ∑ h ∈ BH jL, ∑ jM ∈ rK, ∑ a ∈ BK jM, ∑ jN ∈ rK, ∑ b ∈ BK jN, term h a b :=
                Finset.sum_congr rfl fun _ _ ↦ by
                  rw [sum_Icc_eq_sum_dyadic K]; exact Finset.sum_congr rfl fun _ _ ↦
                    Finset.sum_congr rfl fun _ _ ↦ sum_Icc_eq_sum_dyadic K _
            _ = ∑ jM ∈ rK, ∑ h ∈ BH jL, ∑ jN ∈ rK, ∑ a ∈ BK jM, ∑ b ∈ BK jN, term h a b :=
                Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
            _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hpull]
  have hsum1 : ∑ _jL ∈ rL, ∑ jM ∈ rK, ∑ _jN ∈ rK, ((2 ^ jM : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤
      18 * M0 * (Real.log (m : ℝ)) ^ 2 := by
    rw [show (∑ _jL ∈ rL, ∑ jM ∈ rK, ∑ _jN ∈ rK, ((2 ^ jM : ℕ) : ℝ) * Real.sqrt (m : ℝ)) =
        ((Nat.log 2 m + 1 : ℕ) : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
          ∑ jM ∈ rK, ((2 ^ jM : ℕ) : ℝ) by
        simp_rw [rL, rK, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
          ← Finset.sum_mul]; ring]
    have h1 := nat_log_two_add_one_le (by omega : 1 ≤ m) le_rfl hm
    have h2 := nat_log_two_add_one_le hK1 hKm hm
    have h3 := (sum_range_pow_two_le hK1).trans (by gcongr : 2 * (K : ℝ) ≤ 2 * ((m : ℝ) / (k : ℝ)))
    calc _ ≤ (3 * Real.log (m : ℝ)) * (3 * Real.log (m : ℝ)) * Real.sqrt (m : ℝ) *
            (2 * ((m : ℝ) / (k : ℝ))) := by gcongr
      _ = _ := by dsimp only [M0]; ring
  have hsum2 : ∑ jL ∈ rL, ∑ jM ∈ rK, ∑ jN ∈ rK,
        Real.sqrt ((2 ^ jM : ℕ) : ℝ) * ((2 ^ jN : ℕ) : ℝ) / Real.sqrt ((2 ^ jL : ℕ) : ℝ) ≤
      32 * M0 * (Real.log (m : ℝ)) ^ 2 := by
    rw [show (∑ jL ∈ rL, ∑ jM ∈ rK, ∑ jN ∈ rK,
          Real.sqrt ((2 ^ jM : ℕ) : ℝ) * ((2 ^ jN : ℕ) : ℝ) / Real.sqrt ((2 ^ jL : ℕ) : ℝ)) =
        (∑ jL ∈ rL, (Real.sqrt ((2 ^ jL : ℕ) : ℝ))⁻¹) *
        (∑ jM ∈ rK, Real.sqrt ((2 ^ jM : ℕ) : ℝ)) * (∑ jN ∈ rK, ((2 ^ jN : ℕ) : ℝ)) by
        simp_rw [div_eq_mul_inv, mul_comm _ ((Real.sqrt ((2 ^ _ : ℕ) : ℝ))⁻¹), mul_assoc,
          ← Finset.mul_sum, ← Finset.sum_mul]]
    have h1 := sum_range_inv_sqrt_pow_two_le (Nat.log 2 m + 1)
    have h2 : ∑ jM ∈ rK, Real.sqrt ((2 ^ jM : ℕ) : ℝ) ≤ 4 * Real.sqrt (m : ℝ) :=
      (sum_range_sqrt_pow_two_le hK1).trans (by gcongr)
    have h3 := (sum_range_pow_two_le hK1).trans (by gcongr : 2 * (K : ℝ) ≤ 2 * ((m : ℝ) / (k : ℝ)))
    have hlog1 : (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by
      have := one_le_log_of_ge_hundred hm; nlinarith only [this]
    calc _ ≤ 4 * (4 * Real.sqrt (m : ℝ)) * (2 * ((m : ℝ) / (k : ℝ))) := by gcongr
      _ = 32 * M0 * 1 := by dsimp only [M0]; ring
      _ ≤ 32 * M0 * (Real.log (m : ℝ)) ^ 2 := by gcongr
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := (one_le_log_of_ge_hundred hm).trans' zero_le_one
  calc _ ≤ ∑ jL ∈ rL, ∑ jM ∈ rK, ∑ jN ∈ rK, 150 * Real.sqrt (Real.log (m : ℝ)) *
            (((2 ^ jM : ℕ) : ℝ) * Real.sqrt (m : ℝ) +
              Real.sqrt ((2 ^ jM : ℕ) : ℝ) * ((2 ^ jN : ℕ) : ℝ) / Real.sqrt ((2 ^ jL : ℕ) : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun jL hjL ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun jN hjN ↦
              norm_dyadic_block_le hm Nat.one_le_two_pow Nat.one_le_two_pow Nat.one_le_two_pow
                ((Nat.pow_le_pow_right (by norm_num)
                  (Nat.lt_succ_iff.mp (Finset.mem_range.mp hjL))).trans
                  (Nat.pow_log_le_self 2 (by omega)))
                (((Nat.pow_le_pow_right (by norm_num)
                  (Nat.lt_succ_iff.mp (Finset.mem_range.mp hjN))).trans
                  (Nat.pow_log_le_self 2 (by omega))).trans hKm)
                hαβ hJ hW Finset.inter_subset_right Finset.inter_subset_right
                Finset.inter_subset_right x)))
    _ = 150 * Real.sqrt (Real.log (m : ℝ)) *
          ((∑ _jL ∈ rL, ∑ jM ∈ rK, ∑ _jN ∈ rK, ((2 ^ jM : ℕ) : ℝ) * Real.sqrt (m : ℝ)) +
           (∑ jL ∈ rL, ∑ jM ∈ rK, ∑ jN ∈ rK,
             Real.sqrt ((2 ^ jM : ℕ) : ℝ) * ((2 ^ jN : ℕ) : ℝ) /
               Real.sqrt ((2 ^ jL : ℕ) : ℝ))) := by
        rw [mul_add]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_add]
    _ ≤ 150 * Real.sqrt (Real.log (m : ℝ)) *
          (18 * M0 * (Real.log (m : ℝ)) ^ 2 + 32 * M0 * (Real.log (m : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity)
    _ = _ := by dsimp only [M0]; ring

end DyadicLargeSieve

section DirichletMoebius

private noncomputable def coprimeSet (t : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Ico 1 j).filter fun i ↦ Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t

private noncomputable def errBound (m : ℕ) : ℝ :=
  (m : ℝ) ^ (3 / 2 : ℝ) * (Real.log (m : ℝ)) ^ (9 / 2 : ℝ)

private lemma abs_log_ge_abs_sub_one_div_max {y : ℝ} (hy : 0 < y) :
    |y - 1| / max y 1 ≤ |Real.log y| := by
  rcases le_total 1 y with h1y | hy1
  · rw [max_eq_left h1y, abs_of_nonneg (sub_nonneg.mpr h1y), abs_of_nonneg (Real.log_nonneg h1y)]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hy); rw [Real.log_inv] at hinv
    linarith [show (y - 1) / y = 1 - y⁻¹ by field_simp [hy.ne']]
  · rw [max_eq_right hy1, div_one, abs_of_nonpos (sub_nonpos.mpr hy1),
      abs_of_nonpos (Real.log_nonpos hy.le hy1)]
    linarith [Real.log_le_sub_one_of_pos hy]

private lemma abs_log_div_ge {m p r a b : ℕ} (hp : p.Prime) (hp_lo : m ^ 2 < p)
    (hp_hi : p ≤ 2 * m ^ 2) (hr1 : 1 ≤ r) (hrp : r < p) (ha1 : 1 ≤ a) (ham : a ≤ m)
    (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    (a : ℝ) / (b : ℝ) ≠ (r : ℝ) / (p : ℝ) ∧
      1 / (2 * (m : ℝ) ^ 3) ≤ |Real.log (((r : ℝ) / (p : ℝ)) * (b : ℝ) / (a : ℝ))| := by
  have hp_pos : 0 < p := hp.pos
  have hrb_ne_ap : r * b ≠ a * p := fun heq ↦ by
    have hdvd : p ∣ r * b := ⟨a, by rw [mul_comm p]; exact heq⟩
    rcases hp.dvd_mul.mp hdvd with hpr | hpb
    · exact absurd (Nat.le_of_dvd hr1 hpr) (not_le.mpr hrp)
    · exact absurd (Nat.le_of_dvd hb1 hpb) (not_le.mpr (lt_of_le_of_lt hbm (by nlinarith)))
  refine ⟨fun heq ↦ hrb_ne_ap (by
    exact_mod_cast ((div_eq_div_iff (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr hp_pos.ne')).mp heq).symm), ?_⟩
  let rb : ℝ := (r : ℝ) * (b : ℝ); let ap : ℝ := (a : ℝ) * (p : ℝ)
  let y : ℝ := ((r : ℝ) / (p : ℝ)) * (b : ℝ) / (a : ℝ)
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hy_eq : y = rb / ap := by dsimp only [y, rb, ap]; ring
  have hap_pos : 0 < ap := by dsimp only [ap]; positivity
  have hsub_ge : (1 : ℝ) ≤ |rb - ap| := by
    rcases lt_or_gt_of_ne hrb_ne_ap with hlt | hgt
    · have : rb + 1 ≤ ap := by dsimp only [rb, ap]; exact_mod_cast hlt
      exact (by linarith : (1 : ℝ) ≤ -(rb - ap)).trans (neg_le_abs _)
    · have : ap + 1 ≤ rb := by dsimp only [rb, ap]; exact_mod_cast hgt
      exact (by linarith : (1 : ℝ) ≤ rb - ap).trans (le_abs_self _)
  have hmax_le : max rb ap ≤ 2 * (m : ℝ) ^ 3 := by
    have hmp : (m : ℝ) * (p : ℝ) ≤ 2 * (m : ℝ) ^ 3 := by
      have : (p : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by exact_mod_cast hp_hi
      nlinarith only [this, Nat.cast_nonneg (α := ℝ) m]
    have hrb_le : rb ≤ (m : ℝ) * (p : ℝ) := by
      have : (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast hrp.le
      have : (b : ℝ) ≤ (m : ℝ) := by exact_mod_cast hbm
      dsimp only [rb]; nlinarith only [‹(r : ℝ) ≤ (p : ℝ)›, ‹(b : ℝ) ≤ (m : ℝ)›,
        Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) b]
    have hap_le : ap ≤ (m : ℝ) * (p : ℝ) := by
      have : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ham
      dsimp only [ap]; nlinarith only [this, Nat.cast_nonneg (α := ℝ) p]
    exact max_le (hrb_le.trans hmp) (hap_le.trans hmp)
  have hratio : |y - 1| / max y 1 = |rb - ap| / max rb ap := by
    rw [hy_eq, show rb / ap - 1 = (rb - ap) / ap by field_simp [hap_pos.ne'],
      show max (rb / ap) 1 = max rb ap / ap by
        rw [← div_self hap_pos.ne', max_div_div_right hap_pos.le],
      abs_div, abs_of_pos hap_pos, div_div_div_cancel_right₀ hap_pos.ne']
  calc 1 / (2 * (m : ℝ) ^ 3) ≤ |rb - ap| / max rb ap :=
        div_le_div₀ (by positivity) hsub_ge (lt_of_lt_of_le hap_pos (le_max_right _ _)) hmax_le
    _ = |y - 1| / max y 1 := hratio.symm
    _ ≤ |Real.log y| := abs_log_ge_abs_sub_one_div_max hy_pos

private lemma intervalIntegrable_abs_sin_mul_div (β₀ a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |Real.sin (β₀ * x) / x|) volume a b := by
  refine (Continuous.intervalIntegrable (by fun_prop :
    Continuous fun x : ℝ ↦ |β₀ * Real.sinc (β₀ * x)|) a b).congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  by_cases hβ : β₀ = 0
  · subst hβ; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hβ hx)]; congr 1; field_simp [hβ]

private lemma integral_abs_sin_mul_div_le {m : ℕ} (hm : 100 ≤ m) {β₀ : ℝ} (hβ_pos : 0 < β₀)
    (hβ_le : β₀ ≤ Real.log (2 * (m : ℝ))) :
    (1 / Real.pi) * (∫ x in (-((m : ℝ) ^ 4))..((m : ℝ) ^ 4), |Real.sin (β₀ * x) / x|) ≤
      4 * Real.log (m : ℝ) := by
  let T : ℝ := (m : ℝ) ^ 4; let f : ℝ → ℝ := fun x ↦ |Real.sin (β₀ * x) / x|
  have hT1 : (1 : ℝ) ≤ T := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
  let hi := intervalIntegrable_abs_sin_mul_div β₀
  have hsplit : (∫ x in (-T)..T, f x) =
      (∫ x in (-T)..(-1 : ℝ), f x) + (∫ x in (-1 : ℝ)..1, f x) + (∫ x in (1 : ℝ)..T, f x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-T) 1) (hi 1 T),
        ← intervalIntegral.integral_add_adjacent_intervals (hi (-T) (-1)) (hi (-1) 1)]
  have hmid : (∫ x in (-1 : ℝ)..1, f x) ≤ 4 * Real.log (m : ℝ) :=
    calc _ ≤ ∫ _x in (-1 : ℝ)..1, β₀ := intervalIntegral.integral_mono_on (by norm_num)
            (intervalIntegrable_abs_sin_mul_div β₀ (-1) 1) intervalIntegrable_const fun x _ ↦ by
              rcases eq_or_ne x 0 with rfl | hx
              · simp [hβ_pos.le]
              · rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
                simpa [abs_mul, abs_of_pos hβ_pos] using Real.abs_sin_le_abs (x := β₀ * x)
      _ = 2 * β₀ := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 2 * Real.log (2 * (m : ℝ)) := by gcongr
      _ ≤ 4 * Real.log (m : ℝ) := by linarith [log_two_mul_le_two_log hm]
  have hright : (∫ x in (1 : ℝ)..T, f x) ≤ 4 * Real.log (m : ℝ) :=
    calc _ ≤ ∫ x in (1 : ℝ)..T, x⁻¹ := intervalIntegral.integral_mono_on hT1
            (intervalIntegrable_abs_sin_mul_div β₀ 1 T)
            (intervalIntegral.intervalIntegrable_inv (fun x hx ↦ by
              rw [Set.uIcc_of_le hT1] at hx; linarith [hx.1]) continuousOn_id) fun x hx ↦ by
              have hx_pos : 0 < x := by linarith [hx.1]
              rw [abs_div, abs_of_pos hx_pos, div_eq_mul_inv]
              exact mul_le_of_le_one_left (inv_nonneg.mpr hx_pos.le) (Real.abs_sin_le_one _)
      _ = Real.log (T / 1) := integral_inv_of_pos zero_lt_one (by linarith)
      _ = 4 * Real.log (m : ℝ) := by rw [div_one]; dsimp only [T]; rw [Real.log_pow]; ring
  have hleft : (∫ x in (-T)..(-1 : ℝ), f x) = ∫ x in (1 : ℝ)..T, f x := by
    rw [← intervalIntegral.integral_comp_neg (f := f)]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [f]; rw [mul_neg, Real.sin_neg, neg_div_neg_eq]
  change (1 / Real.pi) * (∫ x in (-T)..T, f x) ≤ 4 * Real.log (m : ℝ); rw [hsplit, hleft]
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := (one_le_log_of_ge_hundred hm).trans' zero_le_one
  have h12 : (12 : ℝ) / Real.pi ≤ 4 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  calc _ ≤ (1 / Real.pi) * (12 * Real.log (m : ℝ)) := by gcongr; linarith
    _ = (12 / Real.pi) * Real.log (m : ℝ) := by ring
    _ ≤ 4 * Real.log (m : ℝ) := by gcongr

private lemma norm_levelSum_le {m k p r : ℕ} (hm : 100 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hp : p.Prime) (hp_lo : m ^ 2 < p) (hp_hi : p ≤ 2 * m ^ 2) (hr1 : 1 ≤ r) (hrp : r < p)
    (ht_lo : 1 / (m : ℝ) ≤ (r : ℝ) / (p : ℝ))
    {α β J : ℝ} (hαβ : α ≤ β) (hJ : 0 < J) (hW : β - α + 1 / J < 1) :
    ‖∑ h ∈ Finset.Icc 1 m, vinogradovCoeff α β J (h : ℤ) *
        ∑ a ∈ Finset.Icc 1 (m / k),
          ∑ b ∈ (Finset.Icc 1 (m / k)).filter (fun b : ℕ ↦ (a : ℝ) / (b : ℝ) ≤ (r : ℝ) / (p : ℝ)),
            stdExp ((h : ℝ) * (m : ℝ) * (a : ℝ) / (b : ℝ))‖ ≤
      30008 * ((m : ℝ) * Real.sqrt (m : ℝ) / (k : ℝ)) *
        (Real.log (m : ℝ)) ^ 3 * Real.sqrt (Real.log (m : ℝ)) := by
  let t : ℝ := (r : ℝ) / (p : ℝ); let K : ℕ := m / k; let T : ℝ := (m : ℝ) ^ 4
  let Im := Finset.Icc 1 m; let IK := Finset.Icc 1 K
  let c : ℕ → ℂ := fun h ↦ vinogradovCoeff α β J (h : ℤ)
  let e : ℕ → ℕ → ℕ → ℂ := fun h a b ↦ stdExp ((h : ℝ) * (m : ℝ) * (a : ℝ) / (b : ℝ))
  let β₀ : ℝ := Real.log (2 * (m : ℝ) * t)
  let αab : ℕ → ℕ → ℝ := fun a b ↦ Real.log (2 * (m : ℝ) * (a : ℝ) / (b : ℝ))
  let M0 : ℝ := (m : ℝ) * Real.sqrt (m : ℝ) / (k : ℝ)
  let L3 : ℝ := (Real.log (m : ℝ)) ^ 3 * Real.sqrt (Real.log (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hT_pos : 0 < T := by positivity
  have ht_pos : 0 < t := div_pos (Nat.cast_pos.mpr hr1) (Nat.cast_pos.mpr hp.pos)
  have ht_lt1 : t < 1 := (div_lt_one (Nat.cast_pos.mpr hp.pos)).mpr (by exact_mod_cast hrp)
  have h2mt_ge : (2 : ℝ) ≤ 2 * (m : ℝ) * t := by
    have := mul_le_mul_of_nonneg_left ht_lo (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
    have : 2 * (m : ℝ) * (1 / (m : ℝ)) = 2 := by field_simp [hm_pos.ne']
    linarith
  have hβ_pos : 0 < β₀ := lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos h2mt_ge)
  have hβ_le : β₀ ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log (by positivity) (by nlinarith)
  let g : ℕ → ℕ → ℝ → ℂ := fun a b x ↦
    Complex.exp (Complex.I * (αab a b : ℂ) * (x : ℂ)) * ((Real.sin (β₀ * x) / x : ℝ) : ℂ)
  let Fk : ℝ → ℂ := fun x ↦ ∑ h ∈ Im, c h * ∑ a ∈ IK, ∑ b ∈ IK,
    cexp (Real.log (a : ℝ) * x) * cexp (-(Real.log (b : ℝ) * x)) * e h a b
  let S : ℂ := ∑ h ∈ Im, c h * ∑ a ∈ IK,
    ∑ b ∈ IK.filter (fun b : ℕ ↦ (a : ℝ) / (b : ℝ) ≤ t), e h a b
  let I : ℂ := (1 / (Real.pi : ℂ)) *
    ∫ x in (-T)..T, cexp (Real.log (2 * (m : ℝ)) * x) * ((Real.sin (β₀ * x) / x : ℝ) : ℂ) * Fk x
  have hint_g : ∀ a b : ℕ, IntervalIntegrable (g a b) volume (-T) T := fun a b ↦ by
    refine (Continuous.intervalIntegrable (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * (αab a b : ℂ) * (x : ℂ)) *
        ((β₀ * Real.sinc (β₀ * x) : ℝ) : ℂ)) (-T) T).congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    dsimp only [g]; congr 2; rw [Real.sinc_of_ne_zero (mul_ne_zero hβ_pos.ne' hx)]
    field_simp [hβ_pos.ne']
  have hI_eq : I = ∑ h ∈ Im, c h * ∑ a ∈ IK, ∑ b ∈ IK,
      e h a b * ((1 / (Real.pi : ℂ)) * ∫ x in (-T)..T, g a b x) := by
    have hpt : ∀ x : ℝ, cexp (Real.log (2 * (m : ℝ)) * x) * ((Real.sin (β₀ * x) / x : ℝ) : ℂ) *
        Fk x = ∑ h ∈ Im, ∑ a ∈ IK, ∑ b ∈ IK, (c h * e h a b) * g a b x := fun x ↦ by
      dsimp only [Fk, g]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
          have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hb).1
          have hlog : αab a b = Real.log (2 * (m : ℝ)) + Real.log (a : ℝ) - Real.log (b : ℝ) := by
            dsimp only [αab]
            rw [Real.log_div (by positivity) hb_pos.ne', Real.log_mul (by positivity) ha_pos.ne']
          have hexp : Complex.exp (Complex.I * (αab a b : ℂ) * (x : ℂ)) =
              cexp (Real.log (2 * (m : ℝ)) * x) * cexp (Real.log (a : ℝ) * x) *
                cexp (-(Real.log (b : ℝ) * x)) := by
            dsimp only [cexp]; rw [← Complex.exp_add, ← Complex.exp_add, hlog]
            congr 1; push_cast; ring
          rw [hexp]; ring
    have his : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ), (∀ i ∈ s, IntervalIntegrable (f i) volume (-T) T) →
        IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume (-T) T := fun s f hf ↦
      (funext fun x ↦ (Finset.sum_apply x s f).symm) ▸ IntervalIntegrable.sum s hf
    dsimp only [I]; simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦ his IK _ fun _ _ ↦
          his IK _ fun _ _ ↦ (hint_g _ _).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦ his IK _ fun _ _ ↦
          (hint_g _ _).const_mul _, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦ (hint_g _ _).const_mul _,
        Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
  have hsub_log : ∀ a ∈ IK, ∀ b ∈ IK, β₀ - αab a b = Real.log (t * (b : ℝ) / (a : ℝ)) :=
    fun a ha b hb ↦ by
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hb).1
      dsimp only [β₀, αab]; rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp [hm_pos.ne', ha_pos.ne', hb_pos.ne']
  have hS_eq : S = ∑ h ∈ Im, c h * ∑ a ∈ IK, ∑ b ∈ IK,
      e h a b * (dirichletStep (β₀ - αab a b) : ℂ) := by
    dsimp only [S]
    refine Finset.sum_congr rfl fun h _ ↦ congrArg (c h * ·) (Finset.sum_congr rfl fun a ha ↦ by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
      have hne := (abs_log_div_ge hp hp_lo hp_hi hr1 hrp ha1
        ((Finset.mem_Icc.mp ha).2.trans (Nat.div_le_self m k)) hb1
        ((Finset.mem_Icc.mp hb).2.trans (Nat.div_le_self m k))).1
      rw [hsub_log a ha b hb]; split_ifs with hab
      · have hgt1 : 1 < t * (b : ℝ) / (a : ℝ) := by
          rw [one_lt_div ha_pos]; exact (div_lt_iff₀ hb_pos).mp (lt_of_le_of_ne hab hne)
        rw [dirichletStep_of_pos (Real.log_pos hgt1), Complex.ofReal_one, mul_one]
      · push Not at hab
        have hlt1 : t * (b : ℝ) / (a : ℝ) < 1 := by
          rw [div_lt_one ha_pos]; exact (lt_div_iff₀ hb_pos).mp hab
        rw [dirichletStep_of_neg (Real.log_neg (by positivity) hlt1), Complex.ofReal_zero,
          mul_zero])
  have hdiff_le : ‖I - S‖ ≤ 8 * M0 * L3 := by
    have hsep_err : ∀ a ∈ IK, ∀ b ∈ IK, ‖(1 / (Real.pi : ℂ)) * (∫ x in (-T)..T, g a b x) -
        (dirichletStep (β₀ - αab a b) : ℂ)‖ ≤ 4 / (m : ℝ) := fun a ha b hb ↦ by
      have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1
      have hbm : b ≤ m := (Finset.mem_Icc.mp hb).2.trans (Nat.div_le_self m k)
      have hα_pos : 0 < αab a b := by
        dsimp only [αab]
        refine lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos ?_)
        rw [le_div_iff₀ (Nat.cast_pos.mpr hb1)]
        have h1 : (b : ℝ) ≤ (m : ℝ) := by exact_mod_cast hbm
        have h2 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        nlinarith only [h1, h2, hm_pos]
      have hgap := (abs_log_div_ge hp hp_lo hp_hi hr1 hrp ha1
        ((Finset.mem_Icc.mp ha).2.trans (Nat.div_le_self m k)) hb1 hbm).2
      have hne : β₀ ≠ αab a b := fun heq ↦ by
        have h0 : |Real.log (t * (b : ℝ) / (a : ℝ))| = 0 := by
          rw [← hsub_log a ha b hb, heq, sub_self, abs_zero]
        linarith [show (0 : ℝ) < 1 / (2 * (m : ℝ) ^ 3) by positivity]
      have hstep := (norm_dirichletSepIntegral_sub_step_le_of_ne hT_pos hα_pos hβ_pos hne).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
      have hTgap : (m : ℝ) / 2 ≤ T * |β₀ - αab a b| := by
        rw [hsub_log a ha b hb]
        calc (m : ℝ) / 2 = T * (1 / (2 * (m : ℝ) ^ 3)) := by dsimp only [T]; field_simp [hm_pos.ne']
          _ ≤ T * |Real.log (t * (b : ℝ) / (a : ℝ))| := by gcongr
      calc _ ≤ 2 * (1 / (T * |β₀ - αab a b|)) := hstep
        _ ≤ 2 * (1 / ((m : ℝ) / 2)) := by gcongr
        _ = 4 / (m : ℝ) := by field_simp [hm_pos.ne']; norm_num
    have hv_sum : ∑ h ∈ Im, ‖c h‖ ≤ 2 * Real.log (m : ℝ) :=
      (Finset.sum_le_sum fun _ hh ↦ norm_vinogradovCoeff_le_inv hαβ hJ hW
        (Finset.mem_Icc.mp hh).1).trans (sum_Icc_inv_le_two_log hm)
    have hK_le : (K : ℝ) ≤ (m : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hk1)]; exact_mod_cast Nat.div_mul_le_self m k
    have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_ge_hundred hm
    have h1 : (m : ℝ) / (k : ℝ) ≤ M0 := by
      have hrt : (1 : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ m))
      dsimp only [M0]; gcongr; nlinarith only [hrt, hm_pos]
    have h2 : 1 / (k : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hk1)).mpr (by exact_mod_cast hk1)
    have h3 : Real.log (m : ℝ) ≤ L3 := by
      have hrt : (1 : ℝ) ≤ Real.sqrt (Real.log (m : ℝ)) := Real.sqrt_one ▸ Real.sqrt_le_sqrt hlog1
      have hsq : Real.log (m : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by nlinarith only [hlog1]
      have hcb : Real.log (m : ℝ) ≤ (Real.log (m : ℝ)) ^ 3 :=
        (by ring : Real.log (m : ℝ) = Real.log (m : ℝ) * 1).trans_le
          ((mul_le_mul hsq hlog1 zero_le_one (by positivity)).trans_eq (by ring))
      dsimp only [L3]; nlinarith only [hcb, hrt, hlog1]
    rw [show I - S = ∑ h ∈ Im, c h * ∑ a ∈ IK, ∑ b ∈ IK, e h a b *
        ((1 / (Real.pi : ℂ)) * (∫ x in (-T)..T, g a b x) - (dirichletStep (β₀ - αab a b) : ℂ)) by
      rw [hI_eq, hS_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)]
    calc _ ≤ ∑ h ∈ Im, ‖c h‖ * ((K : ℝ) * ((K : ℝ) * (4 / (m : ℝ)))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
            rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc _ ≤ ∑ _a ∈ IK, ∑ _b ∈ IK, (4 / (m : ℝ)) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb ↦ by
                      rw [norm_mul, show ‖e _ a b‖ = 1 from norm_stdExp _, one_mul]
                      exact hsep_err a ha b hb))
              _ = _ := by
                  simp only [IK, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel])
      _ = (∑ h ∈ Im, ‖c h‖) * ((K : ℝ) ^ 2 * (4 / (m : ℝ))) := by rw [← Finset.sum_mul]; ring
      _ ≤ (2 * Real.log (m : ℝ)) * (((m : ℝ) / (k : ℝ)) ^ 2 * (4 / (m : ℝ))) := by gcongr
      _ = 8 * ((m : ℝ) / (k : ℝ)) * (1 / (k : ℝ)) * Real.log (m : ℝ) := by
          field_simp [hm_pos.ne', (Nat.cast_ne_zero.mpr (by omega : k ≠ 0))]; ring
      _ ≤ 8 * M0 * 1 * L3 := by gcongr
      _ = _ := by ring
  have hI_le : ‖I‖ ≤ 30000 * M0 * L3 := by
    let B : ℝ := 7500 * M0 * (Real.log (m : ℝ)) ^ 2 * Real.sqrt (Real.log (m : ℝ))
    have hint_f : IntervalIntegrable (fun x : ℝ ↦
        ‖cexp (Real.log (2 * (m : ℝ)) * x) * ((Real.sin (β₀ * x) / x : ℝ) : ℂ) * Fk x‖)
        volume (-T) T := by
      have hcont_F : Continuous Fk := by dsimp only [Fk, cexp]; fun_prop
      refine (Continuous.intervalIntegrable (by dsimp only [cexp]; fun_prop : Continuous fun x : ℝ ↦
        ‖cexp (Real.log (2 * (m : ℝ)) * x) * ((β₀ * Real.sinc (β₀ * x) : ℝ) : ℂ) * Fk x‖)
        (-T) T).congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
      congr 3; rw [Real.sinc_of_ne_zero (mul_ne_zero hβ_pos.ne' hx)]; field_simp [hβ_pos.ne']
    dsimp only [I]; rw [norm_mul, norm_div, norm_one, Complex.norm_of_nonneg Real.pi_pos.le]
    calc (1 / Real.pi) * ‖∫ x in (-T)..T, _‖
        ≤ (1 / Real.pi) * ∫ x in (-T)..T, ‖_‖ := by
          gcongr; exact intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ (1 / Real.pi) * ∫ x in (-T)..T, (|Real.sin (β₀ * x) / x| * B) := by
          gcongr; exact intervalIntegral.integral_mono_on (by linarith) hint_f
            ((intervalIntegrable_abs_sin_mul_div β₀ (-T) T).mul_const B) fun x _ ↦ by
              rw [norm_mul, norm_mul, norm_cexp, one_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (norm_freqSum_le hm hk1 hkm hαβ hJ hW x)
                (abs_nonneg _)
      _ = ((1 / Real.pi) * ∫ x in (-T)..T, |Real.sin (β₀ * x) / x|) * B := by
          rw [intervalIntegral.integral_mul_const]; ring
      _ ≤ (4 * Real.log (m : ℝ)) * B :=
          mul_le_mul_of_nonneg_right (integral_abs_sin_mul_div_le hm hβ_pos hβ_le)
            (by dsimp only [B, M0]; positivity)
      _ = _ := by dsimp only [B, L3]; ring
  have htri : ‖S‖ ≤ ‖I‖ + ‖I - S‖ := by simpa only [sub_sub_cancel] using norm_sub_le I (I - S)
  exact (show ‖S‖ ≤ 30008 * M0 * L3 by linarith).trans_eq (by dsimp only [M0, L3]; ring)

private lemma norm_coprime_expSum_le {m p r : ℕ} (hm : 100 ≤ m) (hp : p.Prime) (hp_lo : m ^ 2 < p)
    (hp_hi : p ≤ 2 * m ^ 2) (hr1 : 1 ≤ r) (hrp : r < p) (ht_lo : 1 / (m : ℝ) ≤ (r : ℝ) / (p : ℝ))
    {α β J : ℝ} (hαβ : α ≤ β) (hJ : 0 < J) (hW : β - α + 1 / J < 1) :
    ‖∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeSet ((r : ℝ) / (p : ℝ)) j,
        ∑ h ∈ Finset.Icc 1 m, vinogradovCoeff α β J (h : ℤ) *
          stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ)))‖ ≤
      60016 * errBound m := by
  let t : ℝ := (r : ℝ) / (p : ℝ); let Im := Finset.Icc 1 m
  have ht_lt1 : t < 1 := (div_lt_one (Nat.cast_pos.mpr hp.pos)).mpr (by exact_mod_cast hrp)
  let phi : ℕ → ℕ → ℂ := fun i j ↦ ∑ h ∈ Im,
    vinogradovCoeff α β J (h : ℤ) * stdExp ((h : ℝ) * (m : ℝ) * (i : ℝ) / (j : ℝ))
  have hE_Icc : (∑ j ∈ Im, ∑ i ∈ coprimeSet t j, ∑ h ∈ Im, vinogradovCoeff α β J (h : ℤ) *
        stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ)))) =
      ∑ i ∈ Im, ∑ j ∈ Im, if Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t then phi i j else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 := (Finset.mem_Icc.mp hj).1; have hjm := (Finset.mem_Icc.mp hj).2
    have hfilt : coprimeSet t j =
        Im.filter (fun i : ℕ ↦ Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t) := by
      ext i; simp only [coprimeSet, Im, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
      exact ⟨fun ⟨⟨hi1, hij⟩, h⟩ ↦ ⟨⟨hi1, hij.le.trans hjm⟩, h⟩,
        fun ⟨⟨hi1, _⟩, hcop, hle⟩ ↦ ⟨⟨hi1, by
          exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hj1)).mp (hle.trans_lt ht_lt1)⟩, hcop, hle⟩⟩
    rw [hfilt, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs
      · exact Finset.sum_congr rfl fun _ _ ↦ by congr 2; ring
      · rfl
  have hcop_moeb : ∀ i ∈ Im, ∀ j ∈ Im, (if Nat.Coprime i j then (1 : ℂ) else 0) =
      ∑ k ∈ Im, if k ∣ i ∧ k ∣ j then (μ k : ℂ) else 0 := fun i hi j _ ↦ by
    have hi1 := (Finset.mem_Icc.mp hi).1; have him := (Finset.mem_Icc.mp hi).2
    have hg_pos : 0 < Nat.gcd i j := Nat.gcd_pos_of_pos_left j hi1
    have h1 := congrFun (congrArg DFunLike.coe
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))) (Nat.gcd i j)
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
    rw [show (if Nat.Coprime i j then (1 : ℂ) else 0) = if Nat.gcd i j = 1 then 1 else 0 by
      by_cases h : Nat.Coprime i j <;> simp [h], ← h1, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ h) (fun k hk ↦ ?_)
      (fun _ _ ↦ rfl)
    · have hd := Nat.dvd_of_mem_divisors hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hg_pos,
        ((Nat.le_of_dvd hg_pos hd).trans (Nat.gcd_le_left j hi1)).trans him⟩, Nat.dvd_gcd_iff.mp hd⟩
    · rw [Finset.mem_filter, Finset.mem_Icc] at hk
      exact ⟨k, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd_iff.mpr hk.2, hg_pos.ne'⟩, rfl⟩
  have hE_moeb : (∑ j ∈ Im, ∑ i ∈ coprimeSet t j, ∑ h ∈ Im, vinogradovCoeff α β J (h : ℤ) *
        stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ)))) =
      ∑ k ∈ Im, (μ k : ℂ) * (∑ h ∈ Im, vinogradovCoeff α β J (h : ℤ) *
        ∑ a ∈ Finset.Icc 1 (m / k),
          ∑ b ∈ (Finset.Icc 1 (m / k)).filter (fun b : ℕ ↦ (a : ℝ) / (b : ℝ) ≤ t),
            stdExp ((h : ℝ) * (m : ℝ) * (a : ℝ) / (b : ℝ))) := by
    rw [hE_Icc]
    have hstep1 : (∑ i ∈ Im, ∑ j ∈ Im,
          if Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t then phi i j else 0) =
        ∑ k ∈ Im, (μ k : ℂ) * ∑ i ∈ Im.filter (fun i : ℕ ↦ k ∣ i),
          ∑ j ∈ Im.filter (fun j : ℕ ↦ k ∣ j ∧ (i : ℝ) / (j : ℝ) ≤ t), phi i j := by
      calc _ = ∑ i ∈ Im, ∑ j ∈ Im, ∑ k ∈ Im,
              (if k ∣ i ∧ k ∣ j ∧ (i : ℝ) / (j : ℝ) ≤ t then (μ k : ℂ) * phi i j else 0) :=
            Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
              by_cases hle : (i : ℝ) / (j : ℝ) ≤ t
              · have hmul := congrArg (· * phi i j) (hcop_moeb i hi j hj)
                rw [Finset.sum_mul] at hmul; simp only [hle, and_true]
                convert hmul using 1
                · split_ifs <;> simp
                · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
              · simp [hle]
        _ = ∑ k ∈ Im, ∑ i ∈ Im, ∑ j ∈ Im,
              (if k ∣ i ∧ k ∣ j ∧ (i : ℝ) / (j : ℝ) ≤ t then (μ k : ℂ) * phi i j else 0) :=
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hki : k ∣ i
            · simp only [hki, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
            · simp only [hki, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hstep1]; refine Finset.sum_congr rfl fun k hk ↦ congrArg ((μ k : ℂ) * ·) ?_
    have hk1 := (Finset.mem_Icc.mp hk).1; have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmem : ∀ x : ℕ, (x ∈ Im ∧ k ∣ x) ↔ ∃ a ∈ Finset.Icc 1 (m / k), k * a = x := fun x ↦ by
      simp only [Im, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hx1, hxm⟩, ⟨a, hx⟩⟩ ↦ ⟨a, ⟨by nlinarith,
          (Nat.le_div_iff_mul_le hk1).mpr (by linarith)⟩, hx.symm⟩,
        fun ⟨a, ⟨ha1, ham⟩, hEq⟩ ↦ hEq ▸ ⟨⟨Nat.mul_pos hk1 ha1,
          by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk1).mp ham⟩, ⟨a, rfl⟩⟩⟩
    have hbij_i : Im.filter (fun i : ℕ ↦ k ∣ i) = (Finset.Icc 1 (m / k)).image (fun a ↦ k * a) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_image]; exact hmem i
    have hbij_j : ∀ a ∈ Finset.Icc 1 (m / k),
        Im.filter (fun j : ℕ ↦ k ∣ j ∧ ((k * a : ℕ) : ℝ) / (j : ℝ) ≤ t) =
        ((Finset.Icc 1 (m / k)).filter (fun b : ℕ ↦ (a : ℝ) / (b : ℝ) ≤ t)).image (fun b ↦ k * b) :=
      fun a _ ↦ by
        ext j; simp only [Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨hjm, hkj, hle⟩ ↦ by
            obtain ⟨b, hb, rfl⟩ := (hmem j).mp ⟨hjm, hkj⟩
            refine ⟨b, ⟨hb, ?_⟩, rfl⟩; push_cast at hle; rwa [mul_div_mul_left _ _ hkR] at hle,
          fun ⟨b, ⟨hb, hle⟩, hEq⟩ ↦ hEq ▸ ⟨((hmem _).mpr ⟨b, hb, rfl⟩).1, ⟨b, rfl⟩,
            by push_cast; rwa [mul_div_mul_left _ _ hkR]⟩⟩
    rw [hbij_i, Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ (by omega) h)]
    calc _ = ∑ a ∈ Finset.Icc 1 (m / k),
            ∑ b ∈ (Finset.Icc 1 (m / k)).filter (fun b : ℕ ↦ (a : ℝ) / (b : ℝ) ≤ t), phi a b :=
          Finset.sum_congr rfl fun a ha ↦ by
            rw [hbij_j a ha, Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ (by omega) h)]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              congr 2; push_cast; field_simp [hkR]
      _ = ∑ h ∈ Im, ∑ a ∈ Finset.Icc 1 (m / k),
            ∑ b ∈ (Finset.Icc 1 (m / k)).filter (fun b : ℕ ↦ (a : ℝ) / (b : ℝ) ≤ t),
              vinogradovCoeff α β J (h : ℤ) * stdExp ((h : ℝ) * (m : ℝ) * (a : ℝ) / (b : ℝ)) :=
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := (one_le_log_of_ge_hundred hm).trans' zero_le_one
  rw [hE_moeb, errBound, rpow_three_halves_eq (Nat.cast_nonneg m), rpow_nine_halves_eq hlog_nn]
  calc _ ≤ ∑ k ∈ Im, 30008 * ((m : ℝ) * Real.sqrt (m : ℝ) / (k : ℝ)) *
            (Real.log (m : ℝ)) ^ 3 * Real.sqrt (Real.log (m : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ by
          rw [norm_mul]
          have hmu : ‖(μ k : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
          exact (mul_le_mul hmu (norm_levelSum_le hm (Finset.mem_Icc.mp hk).1
            (Finset.mem_Icc.mp hk).2 hp hp_lo hp_hi hr1 hrp ht_lo hαβ hJ hW)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    _ = 30008 * ((m : ℝ) * Real.sqrt (m : ℝ)) * (Real.log (m : ℝ)) ^ 3 *
          Real.sqrt (Real.log (m : ℝ)) * ∑ k ∈ Im, ((k : ℝ))⁻¹ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 30008 * ((m : ℝ) * Real.sqrt (m : ℝ)) * (Real.log (m : ℝ)) ^ 3 *
          Real.sqrt (Real.log (m : ℝ)) * (2 * Real.log (m : ℝ)) := by
        gcongr; exact sum_Icc_inv_le_two_log hm
    _ = _ := by ring

end DirichletMoebius

section MainAsymptotic

private lemma vinogradovWindow_eq_fract (α β J z : ℝ) :
    vinogradovWindow α β J z = vinogradovWindow α β J (Int.fract z) := by
  have hper := (periodic_vinogradovWindow α β J).int_mul ⌊z⌋ (Int.fract z)
  rwa [mul_one, Int.fract_add_floor] at hper

private lemma torusIntervalDist_ge_inv_of_fract_ge {J u z : ℝ} (hu : 2 / J ≤ u)
    (hz : u ≤ Int.fract z) : 1 / J ≤ torusIntervalDist (Int.fract z) (1 / J) (u - 1 / J) := by
  have h2J : 1 / J + 1 / J = 2 / J := by ring
  rw [torusIntervalDist_def]
  refine le_csInf ⟨_, 1 / J, Set.left_mem_Icc.mpr (by linarith), rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  dsimp only; obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (Int.fract z - y); rw [hk]
  have hlt1 : Int.fract z < 1 := Int.fract_lt_one z
  rcases le_or_gt k 0 with hk0 | hk1
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    exact (by linarith [hy.2] : 1 / J ≤ Int.fract z - y - (k : ℝ)).trans (le_abs_self _)
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    exact (by linarith [hy.1] : 1 / J ≤ -((Int.fract z - y) - (k : ℝ))).trans (neg_le_abs _)

private lemma abs_smoothWindowSum_sub_le {m p r : ℕ} (hm : 100 ≤ m) (hp : p.Prime)
    (hp_lo : m ^ 2 < p) (hp_hi : p ≤ 2 * m ^ 2) (hr1 : 1 ≤ r) (hrp : r < p)
    (ht_lo : 1 / (m : ℝ) ≤ (r : ℝ) / (p : ℝ))
    {α β : ℝ} (hαβ : α ≤ β) (hW : β - α + 1 / Real.sqrt (m : ℝ) < 1) :
    |(∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeSet ((r : ℝ) / (p : ℝ)) j,
          vinogradovWindow α β (Real.sqrt (m : ℝ)) ((m : ℝ) * (i : ℝ) / (j : ℝ))) -
      (β - α + 1 / Real.sqrt (m : ℝ)) * ((coprimeFracSum m ((r : ℝ) / (p : ℝ)) 1 : ℝ) - 1)| ≤
      120033 * errBound m := by
  let t : ℝ := (r : ℝ) / (p : ℝ); let J : ℝ := Real.sqrt (m : ℝ)
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hJ : 0 < J := Real.sqrt_pos.mpr hm_pos
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have hcard_eq : (∑ j ∈ Finset.Icc 1 m, ((coprimeSet t j).card : ℝ)) =
      (coprimeFracSum m t 1 : ℝ) - 1 := by
    have hnat : coprimeFracSum m t 1 = 1 + ∑ j ∈ Finset.Icc 1 m, (coprimeSet t j).card := by
      rw [coprimeFracSum_eq_one_add_Ico hm1 ht0 zero_lt_one]; congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ congrArg Finset.card ?_
      ext i; simp [coprimeSet, Int.fract_lt_one]
    have : (coprimeFracSum m t 1 : ℝ) =
        1 + ∑ j ∈ Finset.Icc 1 m, ((coprimeSet t j).card : ℝ) := by exact_mod_cast hnat
    linarith
  let E : ℂ := ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeSet t j, ∑ h ∈ Finset.Icc 1 m,
    vinogradovCoeff α β J (h : ℤ) * stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ)))
  let R : ℂ := ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeSet t j,
    ((vinogradovWindow α β J ((m : ℝ) * (i : ℝ) / (j : ℝ)) : ℂ) - ((β - α + 1 / J : ℝ) : ℂ) -
      ∑ h ∈ Finset.Icc 1 m, vinogradovCoeff α β J (h : ℤ) *
        stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ))) -
      star (∑ h ∈ Finset.Icc 1 m, vinogradovCoeff α β J (h : ℤ) *
        stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ)))))
  have hdecomp : (((∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeSet t j,
          vinogradovWindow α β J ((m : ℝ) * (i : ℝ) / (j : ℝ))) -
        (β - α + 1 / J) * ((coprimeFracSum m t 1 : ℝ) - 1) : ℝ) : ℂ) = E + star E + R := by
    have hmain_c : (((β - α + 1 / J) * ((coprimeFracSum m t 1 : ℝ) - 1) : ℝ) : ℂ) =
        ∑ j ∈ Finset.Icc 1 m, ∑ _i ∈ coprimeSet t j, ((β - α + 1 / J : ℝ) : ℂ) := by
      rw [← hcard_eq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; simp
    rw [Complex.ofReal_sub, Complex.ofReal_sum, hmain_c]; simp_rw [Complex.ofReal_sum]
    dsimp only [E, R]; simp_rw [star_sum, Finset.sum_sub_distrib]; ring
  have hR_le : ‖R‖ ≤ errBound m := by
    have hcard_le : (coprimeFracSum m t 1 : ℝ) - 1 ≤ (m : ℝ) ^ 2 := by
      have hsq : (coprimeFracSum m t 1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast coprimeFracSum_le_sq m t 1
      linarith
    have hlog1 : (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ (9 / 2 : ℝ) :=
      Real.one_le_rpow (one_le_log_of_ge_hundred hm) (by norm_num)
    calc ‖R‖ ≤ ∑ j ∈ Finset.Icc 1 m, ∑ _i ∈ coprimeSet t j, (J / (m : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
              norm_vinogradovWindow_sub_trunc_le hαβ hJ hW hm1 _))
      _ = ((coprimeFracSum m t 1 : ℝ) - 1) * (J / (m : ℝ)) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hcard_eq]
      _ ≤ (m : ℝ) ^ 2 * (J / (m : ℝ)) := by gcongr
      _ = (m : ℝ) ^ (3 / 2 : ℝ) * 1 := by
          dsimp only [J]; rw [rpow_three_halves_eq hm_pos.le]; field_simp [hm_pos.ne']
      _ ≤ errBound m := by rw [errBound]; gcongr
  have hE_le : ‖E‖ ≤ 60016 * errBound m :=
    norm_coprime_expSum_le hm hp hp_lo hp_hi hr1 hrp ht_lo hαβ hJ hW
  rw [show |(∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeSet t j,
        vinogradovWindow α β J ((m : ℝ) * (i : ℝ) / (j : ℝ))) -
      (β - α + 1 / J) * ((coprimeFracSum m t 1 : ℝ) - 1)| = ‖E + star E + R‖ by
        rw [← hdecomp, Complex.norm_real, Real.norm_eq_abs]]
  have htri : ‖E + star E + R‖ ≤ ‖E‖ + ‖E‖ + ‖R‖ :=
    calc _ ≤ ‖E + star E‖ + ‖R‖ := norm_add_le _ _
      _ ≤ ‖E‖ + ‖star E‖ + ‖R‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_star]
  linarith

private lemma abs_coprimeFracSum_sub_le_of_prime_rat {m p r : ℕ} (hm : 100 ≤ m) (hp : p.Prime)
    (hp_lo : m ^ 2 < p) (hp_hi : p ≤ 2 * m ^ 2) (hr1 : 1 ≤ r) (hrp : r < p)
    (ht_lo : 1 / (m : ℝ) ≤ (r : ℝ) / (p : ℝ)) {C_far : ℝ} (hC_far : 0 < C_far)
    (hFar : |(coprimeFracSum m ((r : ℝ) / (p : ℝ)) 1 : ℝ) -
        3 * ((r : ℝ) / (p : ℝ)) * (m : ℝ) ^ 2 / Real.pi ^ 2| ≤ C_far * (m : ℝ) * Real.log (m : ℝ))
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |(coprimeFracSum m ((r : ℝ) / (p : ℝ)) u : ℝ) -
        3 * ((r : ℝ) / (p : ℝ)) * u * (m : ℝ) ^ 2 / Real.pi ^ 2| ≤
      (120035 + C_far) * errBound m := by
  rcases hu with ⟨hu0, hu1⟩
  let t : ℝ := (r : ℝ) / (p : ℝ); let J : ℝ := Real.sqrt (m : ℝ)
  let A1 : ℝ := (coprimeFracSum m t 1 : ℝ) - 1
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hJ_ge10 : (10 : ℝ) ≤ J :=
    (by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] :
      (10 : ℝ) = Real.sqrt 100).trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hm))
  have hJ : 0 < J := by linarith
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_ge_hundred hm
  have hErr_m32 : (m : ℝ) * Real.sqrt (m : ℝ) ≤ errBound m := by
    have hp := Real.one_le_rpow hlog1 (by norm_num : (0 : ℝ) ≤ 9 / 2)
    rw [errBound, rpow_three_halves_eq hm_pos.le]
    nlinarith only [hp, mul_nonneg hm_pos.le (Real.sqrt_nonneg (m : ℝ))]
  have hErr_1 : (1 : ℝ) ≤ errBound m := by
    have : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 10 ≤ m)
    nlinarith only [this, hJ_ge10, hErr_m32]
  have hErr_mlog : (m : ℝ) * Real.log (m : ℝ) ≤ errBound m := by
    rw [errBound, rpow_three_halves_eq hm_pos.le, rpow_nine_halves_eq (by linarith)]
    have hrt : (1 : ℝ) ≤ Real.sqrt (Real.log (m : ℝ)) := Real.sqrt_one ▸ Real.sqrt_le_sqrt hlog1
    have hsq : Real.log (m : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by nlinarith only [hlog1]
    have hp4 : Real.log (m : ℝ) ≤ (Real.log (m : ℝ)) ^ 4 := by nlinarith only [hsq, hlog1]
    exact mul_le_mul (by nlinarith only [hm_pos, hJ_ge10])
      (by nlinarith only [hp4, hrt, hlog1]) (by linarith) (by positivity)
  have hA1_le : A1 ≤ (m : ℝ) ^ 2 := by
    dsimp only [A1]; linarith [show (coprimeFracSum m t 1 : ℝ) ≤ (m : ℝ) ^ 2 by
      exact_mod_cast coprimeFracSum_le_sq m t 1]
  have hA1_nn : 0 ≤ A1 := by
    have h1 := coprimeFracSum_eq_one_add_Ico hm1 ht0 zero_lt_one
    dsimp only [A1]; linarith [show (1 : ℝ) ≤ (coprimeFracSum m t 1 : ℝ) by
      exact_mod_cast (by omega : 1 ≤ coprimeFracSum m t 1)]
  have hm2_J : (1 / J) * A1 ≤ (m : ℝ) * Real.sqrt (m : ℝ) :=
    (mul_le_mul_of_nonneg_left hA1_le (by positivity)).trans_eq
      (by dsimp only [J]; field_simp [hJ.ne']; exact (Real.sq_sqrt hm_pos.le).symm)
  rcases hu0.eq_or_lt with rfl | hu_pos
  · rw [coprimeFracSum_zero_right]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_self, abs_zero]; positivity
  let z : ℕ → ℕ → ℝ := fun i j ↦ (m : ℝ) * (i : ℝ) / (j : ℝ)
  let Su : ℕ → Finset ℕ := fun j ↦ (coprimeSet t j).filter fun i : ℕ ↦ Int.fract (z i j) < u
  let Aplus : ℝ := ∑ j ∈ Finset.Icc 1 m, ((Su j).card : ℝ)
  have hA_eq : (coprimeFracSum m t u : ℝ) = 1 + Aplus := by
    have hnat : coprimeFracSum m t u = 1 + ∑ j ∈ Finset.Icc 1 m, (Su j).card := by
      rw [coprimeFracSum_eq_one_add_Ico hm1 ht0 hu_pos]; congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ congrArg Finset.card ?_
      ext i; simp only [Su, z, coprimeSet, Finset.mem_filter]; tauto
    rw [hnat, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  have hAplus_le_A1 : Aplus ≤ A1 := by
    have hle : coprimeFracSum m t u ≤ coprimeFracSum m t 1 := by
      rw [coprimeFracSum_def, coprimeFracSum_def]
      exact Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card fun _ hi ↦ by
        simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1, hi.2.2.1, Int.fract_lt_one _⟩
    dsimp only [A1]; linarith [show (coprimeFracSum m t u : ℝ) ≤ (coprimeFracSum m t 1 : ℝ) by
      exact_mod_cast hle]
  have hup : Aplus - u * A1 ≤ 120034 * errBound m := by
    by_cases hhi : u ≤ 1 - 2 / J
    · have hW_lt : u - 0 + 1 / J < 1 := by
        linarith [show 0 < 1 / J by positivity, show 1 / J + 1 / J = 2 / J by ring]
      have hbd := (abs_le.mp (abs_smoothWindowSum_sub_le hm hp hp_lo hp_hi hr1 hrp ht_lo
        hu0 hW_lt)).2
      have hA_W : Aplus ≤ ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeSet t j,
          vinogradovWindow 0 u J (z i j) := Finset.sum_le_sum fun j _ ↦ by
        calc ((Su j).card : ℝ) = ∑ i ∈ Su j, vinogradovWindow 0 u J (z i j) := by
              rw [show ((Su j).card : ℝ) = ∑ _i ∈ Su j, (1 : ℝ) by simp]
              exact Finset.sum_congr rfl fun i hi ↦ by
                rw [vinogradovWindow_eq_fract]
                exact (vinogradovWindow_eq_one_of_mem_Icc hJ ⟨Int.fract_nonneg _,
                  (Finset.mem_filter.mp hi).2.le⟩).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              vinogradovWindow_nonneg _ _ _ _
      dsimp only [A1, z] at hA_W hm2_J ⊢
      linarith [show (u - 0 + 1 / J) * A1 = u * A1 + (1 / J) * A1 by ring]
    · push Not at hhi
      have h1 : (1 - u) * A1 ≤ (2 / J) * A1 := mul_le_mul_of_nonneg_right (by linarith) hA1_nn
      linarith [show (2 / J) * A1 = 2 * ((1 / J) * A1) by ring]
  have hlo : -(120034 * errBound m) ≤ Aplus - u * A1 := by
    by_cases hlo_u : 2 / J ≤ u
    · have hαβ : 1 / J ≤ u - 1 / J := by linarith [show 1 / J + 1 / J = 2 / J by ring]
      have hW_lt : (u - 1 / J) - 1 / J + 1 / J < 1 := by linarith [show 0 < 1 / J by positivity]
      have hbd := (abs_le.mp (abs_smoothWindowSum_sub_le hm hp hp_lo hp_hi hr1 hrp ht_lo
        hαβ hW_lt)).1
      have hW_A : (∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeSet t j,
          vinogradovWindow (1 / J) (u - 1 / J) J (z i j)) ≤ Aplus := Finset.sum_le_sum fun j _ ↦ by
        calc _ = ∑ i ∈ Su j, vinogradovWindow (1 / J) (u - 1 / J) J (z i j) :=
              (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ by
                have hge : u ≤ Int.fract (z i j) := by
                  by_contra hlt; push Not at hlt; exact hnot (Finset.mem_filter.mpr ⟨hi, hlt⟩)
                rw [vinogradovWindow_eq_fract]
                exact vinogradovWindow_eq_zero_of_ge_inv hαβ hJ
                  (torusIntervalDist_ge_inv_of_fract_ge hlo_u hge)).symm
          _ ≤ ∑ _i ∈ Su j, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ vinogradovWindow_le_one _ _ _ _
          _ = ((Su j).card : ℝ) := by simp
      dsimp only [A1, z] at hW_A hm2_J ⊢
      linarith [show ((u - 1 / J) - 1 / J + 1 / J) * A1 = u * A1 - (1 / J) * A1 by ring]
    · push Not at hlo_u
      have hA_nn : 0 ≤ Aplus := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have h1 : u * A1 ≤ (2 / J) * A1 := mul_le_mul_of_nonneg_right hlo_u.le hA1_nn
      linarith [show (2 / J) * A1 = 2 * ((1 / J) * A1) by ring]
  have hFar_le : |(coprimeFracSum m t 1 : ℝ) - 3 * t * (m : ℝ) ^ 2 / Real.pi ^ 2| ≤
      C_far * errBound m :=
    hFar.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hErr_mlog hC_far.le)
  rw [show (coprimeFracSum m t u : ℝ) - 3 * t * u * (m : ℝ) ^ 2 / Real.pi ^ 2 =
      (1 - u) + (Aplus - u * A1) + u * ((coprimeFracSum m t 1 : ℝ) - 3 * t * (m : ℝ) ^ 2 /
        Real.pi ^ 2) by dsimp only [A1]; rw [hA_eq]; ring]
  have h1u : |1 - u| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hmid : |Aplus - u * A1| ≤ 120034 * errBound m := abs_le.mpr ⟨hlo, hup⟩
  have huFar : |u * ((coprimeFracSum m t 1 : ℝ) - 3 * t * (m : ℝ) ^ 2 / Real.pi ^ 2)| ≤
      C_far * errBound m := by
    rw [abs_mul, abs_of_nonneg hu0]
    exact (mul_le_mul hu1 hFar_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  linarith [abs_add_le ((1 - u) + (Aplus - u * A1))
      (u * ((coprimeFracSum m t 1 : ℝ) - 3 * t * (m : ℝ) ^ 2 / Real.pi ^ 2)),
    abs_add_le (1 - u) (Aplus - u * A1)]

/-- Uniform quantitative asymptotic error bound for the single-level coprime fraction counting
function `Papers.arxiv_2103_13619.coprimeFracSum` ($A(m, t, u)$): there exists an absolute
constant $C > 0$ such that for all $m \ge 2$ and all $t, u \in [0, 1]$,
$$|A(m, t, u) - 3 t u m^2 / \pi^2| \le C m^{3/2} (\log m)^{9/2}.$$ -/
theorem exists_abs_coprimeFracSum_sub_le :
    ∃ C > (0 : ℝ), ∀ (m : ℕ), 2 ≤ m → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(coprimeFracSum m t u : ℝ) - 3 * t * u * (m : ℝ) ^ 2 / Real.pi ^ 2| ≤
        C * (m : ℝ) ^ (3 / 2 : ℝ) * (Real.log (m : ℝ)) ^ (9 / 2 : ℝ) := by
  obtain ⟨C_far, hC_far, hFar⟩ := exists_abs_coprimeFracSum_one_sub_main_le
  let C_big : ℝ := 120037 + C_far
  let C_small : ℝ := 20000 / ((2 : ℝ) ^ (3 / 2 : ℝ) * (Real.log 2) ^ (9 / 2 : ℝ))
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hden_pos : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) * (Real.log 2) ^ (9 / 2 : ℝ) := by positivity
  refine ⟨max C_big C_small, lt_of_lt_of_le (by dsimp only [C_big]; positivity) (le_max_left _ _),
    fun m hm t ⟨ht0, ht1⟩ u ⟨hu0, hu1⟩ ↦ ?_⟩
  let M : ℝ → ℝ := fun s ↦ 3 * s * u * (m : ℝ) ^ 2 / Real.pi ^ 2
  have hErr_pos : 0 < errBound m := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlm : 0 < Real.log (m : ℝ) :=
      lt_of_lt_of_le hlog2 (Real.log_le_log two_pos (by exact_mod_cast hm))
    rw [errBound]; positivity
  have h3pi : 3 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  rcases lt_or_ge m 100 with hm_lt | hm_ge
  · have hA_le : (coprimeFracSum m t u : ℝ) ≤ 10000 := by
      exact_mod_cast (coprimeFracSum_le_sq m t u).trans (by nlinarith)
    have hM_le : M t ≤ 10000 := by
      have : (m : ℝ) ^ 2 ≤ 10000 := by exact_mod_cast (by nlinarith : m ^ 2 ≤ 10000)
      calc M t = (3 / Real.pi ^ 2) * (t * (u * (m : ℝ) ^ 2)) := by dsimp only [M]; ring
        _ ≤ 1 * (1 * (1 * 10000)) := by gcongr
        _ = 10000 := by ring
    have habs : |(coprimeFracSum m t u : ℝ) - M t| ≤ 20000 := by
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (coprimeFracSum m t u),
        show (0 : ℝ) ≤ M t by dsimp only [M]; positivity]
    have hErr_ge : (2 : ℝ) ^ (3 / 2 : ℝ) * (Real.log 2) ^ (9 / 2 : ℝ) ≤ errBound m := by
      have : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log two_pos (by exact_mod_cast hm)
      rw [errBound]; gcongr; exact_mod_cast hm
    calc _ ≤ C_small * ((2 : ℝ) ^ (3 / 2 : ℝ) * (Real.log 2) ^ (9 / 2 : ℝ)) :=
          habs.trans_eq (by dsimp only [C_small]; field_simp [hden_pos.ne'])
      _ ≤ max C_big C_small * errBound m := mul_le_mul (le_max_right _ _) hErr_ge hden_pos.le
          (le_trans (by positivity) (le_max_right _ _))
      _ = _ := by rw [errBound]; ring
  · suffices hmain : |(coprimeFracSum m t u : ℝ) - M t| ≤ C_big * errBound m from
      hmain.trans (by
        have := mul_le_mul_of_nonneg_right (le_max_left C_big C_small) hErr_pos.le
        rw [errBound] at this ⊢; linarith)
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hErr_ge_m : (m : ℝ) ≤ errBound m := by
      have hlog1 : (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ (9 / 2 : ℝ) :=
        Real.one_le_rpow (one_le_log_of_ge_hundred hm_ge) (by norm_num)
      have hrt : (1 : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hm1)
      have h1 : (m : ℝ) ≤ (m : ℝ) * Real.sqrt (m : ℝ) := by nlinarith only [hm_pos, hrt]
      rw [errBound, rpow_three_halves_eq hm_pos.le]; nlinarith only [h1, hlog1, hm_pos]
    have hErr_ge_1 : (1 : ℝ) ≤ errBound m := le_trans (by exact_mod_cast hm1) hErr_ge_m
    have hsmall_t : ∀ s : ℝ, 0 ≤ s → s < 1 / (m : ℝ) →
        |(coprimeFracSum m s u : ℝ) - M s| ≤ (120035 + C_far) * errBound m := fun s hs0 hslt ↦ by
      have hA1 : (coprimeFracSum m s u : ℝ) ≤ 1 := by
        exact_mod_cast coprimeFracSum_le_one_of_lt_inv hm1 hslt
      have hM_le : M s ≤ (m : ℝ) :=
        calc M s = (3 / Real.pi ^ 2) * (u * (s * (m : ℝ) ^ 2)) := by dsimp only [M]; ring
          _ ≤ 1 * (1 * ((1 / (m : ℝ)) * (m : ℝ) ^ 2)) := by gcongr
          _ = (m : ℝ) := by field_simp [hm_pos.ne']
      have habs : |(coprimeFracSum m s u : ℝ) - M s| ≤ (m : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (coprimeFracSum m s u),
          show (0 : ℝ) ≤ M s by dsimp only [M]; positivity]
      nlinarith only [habs, hErr_ge_m, hC_far, hErr_pos]
    obtain ⟨p, hp, hp_lo, hp_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (m ^ 2) (by positivity)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hm2_lt_p : (m : ℝ) ^ 2 < (p : ℝ) := by exact_mod_cast hp_lo
    have hM_mono : ∀ {a b : ℝ}, a ≤ b → M a ≤ M b := fun {a b} hab ↦ by dsimp only [M]; gcongr
    have hM_step : ∀ {a b : ℝ}, b - a ≤ 1 / (p : ℝ) → M b - M a ≤ 1 := fun {a b} hba ↦ by
      have hpi2 : (3 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
      calc M b - M a = (b - a) * (3 * u * (m : ℝ) ^ 2 / Real.pi ^ 2) := by dsimp only [M]; ring
        _ ≤ (1 / (p : ℝ)) * (3 * u * (m : ℝ) ^ 2 / Real.pi ^ 2) := by gcongr
        _ = 3 * u * (m : ℝ) ^ 2 / (Real.pi ^ 2 * (p : ℝ)) := by ring
        _ ≤ 1 := (div_le_one (by positivity)).mpr <| by
            have h1 : 3 * u * (m : ℝ) ^ 2 ≤ 3 * (p : ℝ) := by nlinarith only [hm2_lt_p, hu0, hu1]
            nlinarith only [h1, hpi2, hp_pos]
    have hrat : ∀ r : ℕ, r < p → |(coprimeFracSum m ((r : ℝ) / (p : ℝ)) u : ℝ) -
        M ((r : ℝ) / (p : ℝ))| ≤ (120035 + C_far) * errBound m := fun r hrp ↦ by
      rcases lt_or_ge ((r : ℝ) / (p : ℝ)) (1 / (m : ℝ)) with hlt | hge
      · exact hsmall_t _ (by positivity) hlt
      · have hr1 : 1 ≤ r := by
          by_contra h0; push Not at h0
          have : (r : ℝ) / (p : ℝ) = 0 := by simp [show r = 0 by omega]
          linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
        exact abs_coprimeFracSum_sub_le_of_prime_rat hm_ge hp hp_lo hp_hi hr1 hrp hge hC_far
          (hFar m hm _ ⟨by positivity, (div_le_one hp_pos).mpr (by exact_mod_cast hrp.le)⟩)
          ⟨hu0, hu1⟩
    by_cases ht_top : ((p - 1 : ℕ) : ℝ) / (p : ℝ) ≤ t
    · let t' : ℝ := ((p - 1 : ℕ) : ℝ) / (p : ℝ)
      have hbd := hrat (p - 1) (by have := hp.two_le; omega)
      have hsub : 1 - t' = 1 / (p : ℝ) := by
        dsimp only [t']; rw [Nat.cast_sub hp.pos, Nat.cast_one]; field_simp [hp_pos.ne']; ring
      rw [coprimeFracSum_eq_of_ge_sub_inv hm hp_lo (u := u) ht_top, abs_le]
      rw [abs_le] at hbd; dsimp only [C_big] at hbd ⊢
      constructor <;> linarith [hM_step (by linarith : t - t' ≤ 1 / (p : ℝ)), hM_mono ht_top]
    · push Not at ht_top
      let q : ℕ := ⌊(p : ℝ) * t⌋₊
      let t₁ : ℝ := (q : ℝ) / (p : ℝ); let t₂ : ℝ := ((q + 1 : ℕ) : ℝ) / (p : ℝ)
      have hq_lt : q < p - 1 := (Nat.floor_lt (mul_nonneg hp_pos.le ht0)).mpr
        (by rwa [lt_div_iff₀ hp_pos, mul_comm t] at ht_top)
      have ht1_le : t₁ ≤ t := by
        dsimp only [t₁, q]; rw [div_le_iff₀ hp_pos, mul_comm t]
        exact Nat.floor_le (mul_nonneg hp_pos.le ht0)
      have ht_le_t2 : t ≤ t₂ := by
        dsimp only [t₂, q]; rw [le_div_iff₀ hp_pos, mul_comm t]
        push_cast; exact (Nat.lt_floor_add_one _).le
      have hbd1 := hrat q (by omega); have hbd2 := hrat (q + 1) (by omega)
      have hA_lo : (coprimeFracSum m t₁ u : ℝ) ≤ (coprimeFracSum m t u : ℝ) := by
        exact_mod_cast coprimeFracSum_mono_t ht1_le
      have hA_hi : (coprimeFracSum m t u : ℝ) ≤ (coprimeFracSum m t₂ u : ℝ) := by
        exact_mod_cast coprimeFracSum_mono_t ht_le_t2
      have hM_gap : M t₂ - M t₁ ≤ 1 := hM_step (by
        dsimp only [t₁, t₂]; push_cast; field_simp [hp_pos.ne']; linarith)
      rw [abs_le] at hbd1 hbd2 ⊢; dsimp only [C_big] at *
      constructor <;> linarith [hM_mono ht1_le, hM_mono ht_le_t2]

/-- Asymptotic formula for the single-level coprime fraction counting function
`Papers.arxiv_2103_13619.coprimeFracSum`: for any fixed $t, u \in [0, 1]$,
$$A(m, t, u) - \frac{3 t u m^2}{\pi^2} = O\bigl(m^{3/2} (\log m)^{9/2}\bigr)$$
as $m \to \infty$. -/
theorem coprimeFracSum_sub_isBigO {t u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (fun m : ℕ ↦ (coprimeFracSum m t u : ℝ) - 3 * t * u * (m : ℝ) ^ 2 / Real.pi ^ 2)
      =O[Filter.atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) * (Real.log (m : ℝ)) ^ (9 / 2 : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_coprimeFracSum_sub_le
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hrhs_nn : 0 ≤ (m : ℝ) ^ (3 / 2 : ℝ) * (Real.log (m : ℝ)) ^ (9 / 2 : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn, ← mul_assoc]
  exact hbd m hm t ht u hu

end MainAsymptotic

end Papers.arxiv_2103_13619
