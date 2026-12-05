module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser,
   "Asymptotic expansion of Fourier coefficients of reciprocals of Eisenstein series",
   arXiv:2101.07309, https://arxiv.org/abs/2101.07309, DOI:
   https://doi.org/10.1007/s11139-022-00563-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07309.Defs

import PaperLib.NumberTheory.ModularForms.EisensteinZeros.SpecialValues
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Explicit Recurrence Bounds for $k \equiv 2 \pmod{4}$

Formalization of the explicit upper and lower bounds for the Fourier coefficients $\beta_k(n)$ of
the reciprocal level-one Eisenstein series $\mathrm{E}_k(q)^{-1}$ when $k \equiv 2 \pmod{4}$
($k > 0$), together with the divisor-sum and logarithmic-derivative estimates and the
Hardy–Ramanujan weight-$6$ example from Bernhard Heim and Markus Neuhauser, *Asymptotic expansion of
Fourier coefficients of reciprocals of Eisenstein series* (`arXiv:2101.07309`), proven under
standard Lean axioms.

## Main declarations

(All declarations live inside `namespace Papers.arxiv_2101_07309`.)

* **Divisor-sum and auxiliary analytic estimates**:
  `lemma_sigma_gt_one`, `lemma_sigma_nat_gt_one`, `lemma_sigma_one`, `lemma_abschaetzung`,
  `lemma_abschaetzung_nat`.
* **Theorem 2 parameters and closed-form bounds**:
  `th2X0`, `th2X0_def`, `th2Delta`, `th2Delta_def`, `th2A`, `th2A_def`, `th2A_two`,
  `th2A_of_ne_two`, `th2B`, `th2B_def`, `th2C`, `th2C_def`, `th2Disc`, `th2Disc_def`, `th2Alpha`,
  `th2Alpha_def`, `th2Gamma`, `th2Gamma_def`, `th2_bounds`.
* **Weight-$6$ Hardy–Ramanujan comparison**:
  `th2X0_six`, `th2Delta_six`, `th2A_six`, `th2B_six`, `th2C_six`, `th2Disc_six`, `th2Alpha_six`,
  `th2Gamma_six`, `example_HRbounds`, `example_HRbounds_sqrt_approx`.
* **Proof-step counterexample**:
  `erratum_proof_th2_step_counterexample`.

## Source correspondence

* Section 2, Theorem 2: `th2X0`, `th2Delta`, `th2A`,
  `th2B`, `th2C`, `th2Disc`, `th2Alpha`, `th2Gamma`, `th2_bounds`.
* Section 3.2 (`Proof of Theorem \ref{th2}`):
  * Lemma `\label{sigma}`: `lemma_sigma_gt_one`, `lemma_sigma_nat_gt_one`, `lemma_sigma_one`.
  * Lemma `\label{abschaetzung}` / `\label{unten}`: `lemma_abschaetzung`,
    `lemma_abschaetzung_nat`.
  * Intermediate inequality in the proof of Theorem 2 at $k = 6, n = 5$:
    `erratum_proof_th2_step_counterexample`.
  * Example: `th2X0_six`, `th2Delta_six`, `th2A_six`, `th2B_six`, `th2C_six`,
    `th2Disc_six`, `th2Alpha_six`, `th2Gamma_six`, `example_HRbounds`,
    `example_HRbounds_sqrt_approx`.

## Formalization Notes

* Intermediate inequality at `main.tex:908-910` (Section 3.2): the proof claims
  $\sqrt[k-1]{\frac{B_k}{2k}\delta_k(n)} > 2.98\,(3/2)^{n-3}$ for $k \ge 6$ and $n \ge 4$, which
  fails for $k = 6, n \ge 5$ (formalized in `erratum_proof_th2_step_counterexample`) because the
  factor $(1 + 3^{1-k})/(1 + 2^{1-k}) < 1$ carries exponent $n - 3$. The theorem statement
  `th2_bounds` itself holds unchanged by induction from $n = 4$.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ArithmeticFunction.sigma Real

namespace Papers.arxiv_2101_07309

/-! ### 1. Divisor-Sum Bounds -/

private lemma sum_divisors_rpow_eq {l : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, (d : ℝ) ^ l) = (n : ℝ) ^ l * ∑ d ∈ n.divisors, (d : ℝ) ^ (-l) := by
  have hflip :
      (∑ d ∈ n.divisors, (d : ℝ) ^ l) = ∑ d ∈ n.divisors, ((n / d : ℕ) : ℝ) ^ l :=
    (Nat.sum_div_divisors (n := n) (fun d ↦ (d : ℝ) ^ l)).symm
  rw [hflip, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_div hd_dvd hd_pos.ne', Real.div_rpow hn_pos.le hd_pos.le,
    Real.rpow_neg hd_pos.le, div_eq_mul_inv]

private lemma sum_Icc_rpow_neg_le_integral {l : ℝ} (hl : 0 < l) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-l)) ≤
      1 + ∫ t in (1 : ℝ)..(n : ℝ), t ^ (-l) := by
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
  refine add_le_add le_rfl ?_
  have himage : Finset.Icc 2 n = (Finset.Ico 1 n).image (· + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
    constructor
    · intro hk
      exact ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [himage, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
  have hint : ∀ k ∈ Set.Ico 1 n,
      IntervalIntegrable (fun t : ℝ ↦ t ^ (-l)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Set.mem_Ico.mp hk).1
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_cast; omega)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1, (Nat.cast_pos.mpr hk1 : (0 : ℝ) < k)]
    exact (ContinuousAt.rpow_const continuousAt_id (Or.inl ht0)).continuousWithinAt
  have hterm : ∀ k ∈ Finset.Ico 1 n,
      ((k + 1 : ℕ) : ℝ) ^ (-l) ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-l) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hc : ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-l) =
        ((k + 1 : ℕ) : ℝ) ^ (-l) := by simp [Nat.cast_add, Nat.cast_one]
    rw [← hc]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hint k (Finset.mem_Ico.mp hk)) ?_
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le (Nat.cast_pos.mpr hk1) ht.1
    exact Real.rpow_le_rpow_of_nonpos htpos ht.2 (by linarith)
  calc
    ∑ k ∈ Finset.Ico 1 n, ((k + 1 : ℕ) : ℝ) ^ (-l)
        ≤ ∑ k ∈ Finset.Ico 1 n, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-l) :=
      Finset.sum_le_sum hterm
    _ = ∫ t in ((1 : ℕ) : ℝ)..(n : ℝ), t ^ (-l) :=
      intervalIntegral.sum_integral_adjacent_intervals_Ico hn hint
    _ = ∫ t in (1 : ℝ)..(n : ℝ), t ^ (-l) := by simp

private lemma divisors_subset_Icc {n : ℕ} (hn : 1 ≤ n) : n.divisors ⊆ Finset.Icc 1 n :=
  fun _ hd ↦ Finset.mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩

/-- Upper bound $\sigma_\ell(n) < \frac{\ell}{\ell - 1} n^\ell$ for real exponent $\ell > 1$ and
positive integer $n \ge 1$. -/
theorem lemma_sigma_gt_one {l : ℝ} (hl : 1 < l) {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, (d : ℝ) ^ l) < (l / (l - 1)) * (n : ℝ) ^ l := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_le :
      (∑ d ∈ n.divisors, (d : ℝ) ^ (-l)) ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-l) :=
    Finset.sum_le_sum_of_subset_of_nonneg (divisors_subset_Icc hn)
      fun k _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (n : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast hn)]
    exact fun h ↦ by linarith [h.1]
  have hint_eq :
      ∫ t in (1 : ℝ)..(n : ℝ), t ^ (-l) =
        ((n : ℝ) ^ (-l + 1) - (1 : ℝ) ^ (-l + 1)) / (-l + 1) :=
    integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩)
  have hint_lt : 1 + ∫ t in (1 : ℝ)..(n : ℝ), t ^ (-l) < l / (l - 1) := by
    rw [hint_eq, Real.one_rpow]
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (-l + 1) := Real.rpow_pos_of_pos hn_pos _
    have hl1 : 0 < l - 1 := by linarith
    have heq : ((n : ℝ) ^ (-l + 1) - 1) / (-l + 1) = (1 - (n : ℝ) ^ (-l + 1)) / (l - 1) := by
      have hne' : -l + 1 ≠ 0 := by linarith
      field_simp [hl1.ne']
      ring
    have hfrac : (1 - (n : ℝ) ^ (-l + 1)) / (l - 1) < 1 / (l - 1) :=
      div_lt_div_of_pos_right (by linarith) hl1
    have hsum_eq : 1 + 1 / (l - 1) = l / (l - 1) := by field_simp [hl1.ne']; ring
    linarith
  have hcoeff_lt : (∑ d ∈ n.divisors, (d : ℝ) ^ (-l)) < l / (l - 1) :=
    lt_of_le_of_lt (hsum_le.trans (sum_Icc_rpow_neg_le_integral (by linarith) hn)) hint_lt
  rw [sum_divisors_rpow_eq hn, mul_comm ((n : ℝ) ^ l)]
  exact mul_lt_mul_of_pos_right hcoeff_lt (Real.rpow_pos_of_pos hn_pos l)

/-- Natural-exponent divisor-sum bound $\sigma_\ell(n) < \frac{\ell}{\ell - 1} n^\ell$ for
$\ell \ge 2$ and $n \ge 1$. -/
theorem lemma_sigma_nat_gt_one {l n : ℕ} (hl : 2 ≤ l) (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma l n : ℝ) < ((l : ℝ) / ((l : ℝ) - 1)) * (n : ℝ) ^ l := by
  have hcast :
      (ArithmeticFunction.sigma l n : ℝ) = ∑ d ∈ n.divisors, (d : ℝ) ^ (l : ℝ) := by
    rw [ArithmeticFunction.sigma_apply, Nat.cast_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [Nat.cast_pow, Real.rpow_natCast]
  rw [hcast, ← Real.rpow_natCast (n : ℝ) l]
  exact lemma_sigma_gt_one (by exact_mod_cast (by omega : 1 < l)) hn

/-- Divisor-sum bound $\sigma_1(n) \le (1 + \ln n) n$ for $n \ge 1$. -/
theorem lemma_sigma_one {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ (1 + Real.log n) * n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast :
      (ArithmeticFunction.sigma 1 n : ℝ) = ∑ d ∈ n.divisors, (d : ℝ) ^ (1 : ℝ) := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
    exact Finset.sum_congr rfl fun d _ ↦ (Real.rpow_one _).symm
  rw [hcast, sum_divisors_rpow_eq hn, Real.rpow_one]
  have hsum_le :
      (∑ d ∈ n.divisors, (d : ℝ) ^ (-1 : ℝ)) ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-1 : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (divisors_subset_Icc hn)
      fun k _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hint : ∫ t in (1 : ℝ)..(n : ℝ), t ^ (-1 : ℝ) = Real.log n := by
    have hfun : (fun t : ℝ ↦ t ^ (-1 : ℝ)) = fun t : ℝ ↦ t⁻¹ := funext Real.rpow_neg_one
    rw [hfun, integral_inv_of_pos zero_lt_one hn_pos, div_one]
  have hle_int := hsum_le.trans (sum_Icc_rpow_neg_le_integral zero_lt_one hn)
  rw [hint] at hle_int
  rw [mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_right hle_int hn_pos.le

/-! ### 2. Logarithmic-Derivative Estimate -/

private noncomputable def ratioLogAvg (x : ℝ) : ℝ :=
  (1 / x) * Real.log ((1 + (3 : ℝ) ^ (-x)) / (1 + (2 : ℝ) ^ (-x)))

private lemma ratioLogAvg_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt ratioLogAvg
      ((-1 / x ^ 2) * Real.log ((1 + (3 : ℝ) ^ (-x)) / (1 + (2 : ℝ) ^ (-x))) +
        (1 / x) * (Real.log 2 / ((2 : ℝ) ^ x + 1) - Real.log 3 / ((3 : ℝ) ^ x + 1))) x := by
  have h3_pos : ∀ y : ℝ, 0 < 1 + (3 : ℝ) ^ (-y) := fun y ↦ by positivity
  have h2_pos : ∀ y : ℝ, 0 < 1 + (2 : ℝ) ^ (-y) := fun y ↦ by positivity
  have hfun : ratioLogAvg = fun y : ℝ ↦
      (1 / y) * (Real.log (1 + (3 : ℝ) ^ (-y)) - Real.log (1 + (2 : ℝ) ^ (-y))) := by
    ext y; rw [ratioLogAvg, Real.log_div (h3_pos y).ne' (h2_pos y).ne']
  rw [hfun]
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / y) (-1 / x ^ 2) x := by
    simpa only [one_div, neg_div] using hasDerivAt_inv hx.ne'
  have hd_pow3 :
      HasDerivAt (fun y : ℝ ↦ 1 + (3 : ℝ) ^ (-y)) (-Real.log 3 * (3 : ℝ) ^ (-x)) x := by
    convert ((hasDerivAt_neg x).const_rpow (by norm_num : (0 : ℝ) < 3)).const_add 1 using 1; ring
  have hd_pow2 :
      HasDerivAt (fun y : ℝ ↦ 1 + (2 : ℝ) ^ (-y)) (-Real.log 2 * (2 : ℝ) ^ (-x)) x := by
    convert ((hasDerivAt_neg x).const_rpow (by norm_num : (0 : ℝ) < 2)).const_add 1 using 1; ring
  have hd_prod := hd_inv.mul ((hd_pow3.log (h3_pos x).ne').sub (hd_pow2.log (h2_pos x).ne'))
  have hlog_sub :
      Real.log (1 + (3 : ℝ) ^ (-x)) - Real.log (1 + (2 : ℝ) ^ (-x)) =
        Real.log ((1 + (3 : ℝ) ^ (-x)) / (1 + (2 : ℝ) ^ (-x))) :=
    (Real.log_div (h3_pos x).ne' (h2_pos x).ne').symm
  have h3_simp :
      (-Real.log 3 * (3 : ℝ) ^ (-x)) / (1 + (3 : ℝ) ^ (-x)) = -Real.log 3 / ((3 : ℝ) ^ x + 1) := by
    have h3p : (0 : ℝ) < (3 : ℝ) ^ x := by positivity
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [h3p.ne']
  have h2_simp :
      (-Real.log 2 * (2 : ℝ) ^ (-x)) / (1 + (2 : ℝ) ^ (-x)) = -Real.log 2 / ((2 : ℝ) ^ x + 1) := by
    have h2p : (0 : ℝ) < (2 : ℝ) ^ x := by positivity
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [h2p.ne']
  convert hd_prod using 1
  dsimp only [Pi.sub_apply]
  rw [hlog_sub, h3_simp, h2_simp]
  ring

private lemma ratioLogAvg_deriv_pos {x : ℝ} (hx : 5 < x) :
    0 < (-1 / x ^ 2) * Real.log ((1 + (3 : ℝ) ^ (-x)) / (1 + (2 : ℝ) ^ (-x))) +
      (1 / x) * (Real.log 2 / ((2 : ℝ) ^ x + 1) - Real.log 3 / ((3 : ℝ) ^ x + 1)) := by
  have hx0 : 0 < x := by linarith
  have h2x_pos : (0 : ℝ) < (2 : ℝ) ^ x := by positivity
  have h3x_pos : (0 : ℝ) < (3 : ℝ) ^ x := by positivity
  have h3neg_lt_2neg : (3 : ℝ) ^ (-x) < (2 : ℝ) ^ (-x) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_strictAnti₀ h2x_pos (Real.rpow_lt_rpow (by norm_num) (by norm_num) hx0)
  have hlog_neg : Real.log ((1 + (3 : ℝ) ^ (-x)) / (1 + (2 : ℝ) ^ (-x))) < 0 :=
    Real.log_neg (by positivity) ((div_lt_one (by positivity)).2 (by linarith))
  have hterm1 :
      0 < (-1 / x ^ 2) * Real.log ((1 + (3 : ℝ) ^ (-x)) / (1 + (2 : ℝ) ^ (-x))) :=
    mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hx0)) hlog_neg
  have h2_gt_one : (1 : ℝ) < (2 : ℝ) ^ x :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < (2 : ℝ) ^ (5 : ℝ))
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hx.le)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2_bound : Real.log 2 / (2 * (2 : ℝ) ^ x) < Real.log 2 / ((2 : ℝ) ^ x + 1) :=
    div_lt_div_of_pos_left hlog2_pos (by positivity) (by linarith)
  have h3_bound : Real.log 3 / ((3 : ℝ) ^ x + 1) < Real.log 3 / (3 : ℝ) ^ x :=
    div_lt_div_of_pos_left hlog3_pos h3x_pos (by linarith)
  have hratio_pow : (4 : ℝ) < (3 / 2 : ℝ) ^ x :=
    lt_of_lt_of_le (by norm_num : (4 : ℝ) < (3 / 2 : ℝ) ^ (5 : ℝ))
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hx.le)
  have hlog_cmp : 2 * Real.log 3 < 4 * Real.log 2 := by
    have h3lt4 : Real.log 3 < Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h3lt4
    push_cast at h3lt4
    linarith
  have hdiff_pos : 0 < Real.log 2 / (2 * (2 : ℝ) ^ x) - Real.log 3 / (3 : ℝ) ^ x := by
    rw [sub_pos, div_lt_div_iff₀ h3x_pos (by positivity)]
    have hmul : 2 * Real.log 3 * (2 : ℝ) ^ x < (3 / 2 : ℝ) ^ x * Real.log 2 * (2 : ℝ) ^ x :=
      mul_lt_mul_of_pos_right (lt_trans hlog_cmp (mul_lt_mul_of_pos_right hratio_pow hlog2_pos))
        h2x_pos
    have hdiv :
        (3 : ℝ) ^ x / (2 : ℝ) ^ x * Real.log 2 * (2 : ℝ) ^ x = Real.log 2 * (3 : ℝ) ^ x := by
      field_simp [h2x_pos.ne']
    rw [Real.div_rpow (by norm_num) (by norm_num), hdiv] at hmul
    linarith
  have hterm2 :
      0 < (1 / x) * (Real.log 2 / ((2 : ℝ) ^ x + 1) - Real.log 3 / ((3 : ℝ) ^ x + 1)) :=
    mul_pos (one_div_pos.mpr hx0) (by linarith)
  linarith

private lemma ratioLogAvg_five_le {l : ℝ} (hl : 5 ≤ l) :
    ratioLogAvg 5 ≤ ratioLogAvg l := by
  have hcont : ContinuousOn ratioLogAvg (Set.Ici 5) := fun x hx ↦
    (ratioLogAvg_hasDerivAt (lt_of_lt_of_le (by norm_num) hx)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn ratioLogAvg (Set.Ici 5) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 5) hcont fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(ratioLogAvg_hasDerivAt (lt_trans (by norm_num) hx)).deriv]
    exact ratioLogAvg_deriv_pos hx
  exact hmono.monotoneOn (by simp) hl hl

/-- Lower bound $3 \sqrt[\ell]{\frac{1 + 3^{-\ell}}{1 + 2^{-\ell}}} > 2.98$ for real
$\ell \ge 5$. -/
theorem lemma_abschaetzung {l : ℝ} (hl : 5 ≤ l) :
    (2.98 : ℝ) < 3 * ((1 + (3 : ℝ) ^ (-l)) / (1 + (2 : ℝ) ^ (-l))) ^ (1 / l) := by
  have h5_pos : (0 : ℝ) < (1 + (3 : ℝ) ^ (-5 : ℝ)) / (1 + (2 : ℝ) ^ (-5 : ℝ)) := by positivity
  have hl_pos : (0 : ℝ) < (1 + (3 : ℝ) ^ (-l)) / (1 + (2 : ℝ) ^ (-l)) := by positivity
  have h5_root : (2.98 / 3 : ℝ) <
      ((1 + (3 : ℝ) ^ (-5 : ℝ)) / (1 + (2 : ℝ) ^ (-5 : ℝ))) ^ (1 / (5 : ℝ)) := by
    rw [← Real.rpow_lt_rpow_iff (by norm_num) (Real.rpow_pos_of_pos h5_pos _).le
      (by norm_num : (0 : ℝ) < 5), ← Real.rpow_mul h5_pos.le]
    norm_num
  have hexp :
      ((1 + (3 : ℝ) ^ (-5 : ℝ)) / (1 + (2 : ℝ) ^ (-5 : ℝ))) ^ (1 / (5 : ℝ)) ≤
        ((1 + (3 : ℝ) ^ (-l)) / (1 + (2 : ℝ) ^ (-l))) ^ (1 / l) := by
    rw [Real.rpow_def_of_pos h5_pos, Real.rpow_def_of_pos hl_pos, mul_comm _ (1 / (5 : ℝ)),
      mul_comm _ (1 / l)]
    exact Real.exp_le_exp.mpr (ratioLogAvg_five_le hl)
  have h3 : (2.98 / 3 : ℝ) < ((1 + (3 : ℝ) ^ (-l)) / (1 + (2 : ℝ) ^ (-l))) ^ (1 / l) :=
    lt_of_lt_of_le h5_root hexp
  linarith

/-- Lower bound $3 \sqrt[\ell]{\frac{1 + 3^{-\ell}}{1 + 2^{-\ell}}} > 2.98$ for natural exponent
$\ell \ge 5$. -/
theorem lemma_abschaetzung_nat {l : ℕ} (hl : 5 ≤ l) :
    (2.98 : ℝ) <
      3 * ((1 + (3 : ℝ) ^ (-(l : ℝ))) / (1 + (2 : ℝ) ^ (-(l : ℝ)))) ^ (1 / (l : ℝ)) :=
  lemma_abschaetzung (by exact_mod_cast hl)

/-! ### 3. Recurrence Bounds for $k \equiv 2 \pmod{4}$ -/

private lemma bernoulli_six : bernoulli 6 = 1 / 42 := by decide +kernel

private lemma k_mod_four_two_props {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) :
    2 ≤ k ∧ Even k ∧ 0 < (bernoulli k : ℝ) := by
  let m := k / 4
  have hkm : k = 4 * m + 2 := by omega
  refine ⟨by omega, ⟨2 * m + 1, by omega⟩, ?_⟩
  rw [hkm]
  exact Rat.cast_pos.mpr (Bernoulli.four_mul_add_two_pos m)

/-- Reciprocal scaling factor $x_0 = \frac{2k}{B_k}$. -/
def th2X0 (k : ℕ) : ℝ :=
  2 * (k : ℝ) / (bernoulli k : ℝ)

/-- Definitional unfolding of `th2X0`. -/
theorem th2X0_def (k : ℕ) : th2X0 k = 2 * (k : ℝ) / (bernoulli k : ℝ) := by
  rw [th2X0]

/-- Lower-bound discriminant $\Delta_k = x_0^2 + 4 (2^{k-1} + 1) x_0$. -/
def th2Delta (k : ℕ) : ℝ :=
  th2X0 k ^ 2 + 4 * ((2 : ℝ) ^ (k - 1) + 1) * th2X0 k

/-- Definitional unfolding of `th2Delta`. -/
theorem th2Delta_def (k : ℕ) :
    th2Delta k = th2X0 k ^ 2 + 4 * ((2 : ℝ) ^ (k - 1) + 1) * th2X0 k := by
  rw [th2Delta]

/-- Geometric comparison ratio $a_k$: $a_2 = \sqrt{7/3}$ and
$a_k = \frac{3^{k-1} + 1}{2^{k-1} + 1}$ for $k \ne 2$. -/
def th2A (k : ℕ) : ℝ :=
  if k = 2 then Real.sqrt (7 / 3) else ((3 : ℝ) ^ (k - 1) + 1) / ((2 : ℝ) ^ (k - 1) + 1)

/-- Definitional unfolding of `th2A`. -/
theorem th2A_def (k : ℕ) :
    th2A k =
      if k = 2 then Real.sqrt (7 / 3) else ((3 : ℝ) ^ (k - 1) + 1) / ((2 : ℝ) ^ (k - 1) + 1) := by
  rw [th2A]

/-- Value of `th2A` at weight $k = 2$: $a_2 = \sqrt{7/3}$. -/
@[simp]
theorem th2A_two : th2A 2 = Real.sqrt (7 / 3) := by
  rw [th2A_def, ite_eq_left rfl]

/-- Value of `th2A` for weights $k \ne 2$: $a_k = \frac{3^{k-1} + 1}{2^{k-1} + 1}$. -/
theorem th2A_of_ne_two {k : ℕ} (hk : k ≠ 2) :
    th2A k = ((3 : ℝ) ^ (k - 1) + 1) / ((2 : ℝ) ^ (k - 1) + 1) := by
  rw [th2A_def, ite_eq_right hk]

/-- Characteristic linear coefficient $b_k = x_0 + a_k$. -/
def th2B (k : ℕ) : ℝ :=
  th2X0 k + th2A k

/-- Definitional unfolding of `th2B`. -/
theorem th2B_def (k : ℕ) : th2B k = th2X0 k + th2A k := by
  rw [th2B]

/-- Characteristic constant coefficient $c_k = (2^{k-1} + 1 - a_k) x_0$. -/
def th2C (k : ℕ) : ℝ :=
  ((2 : ℝ) ^ (k - 1) + 1 - th2A k) * th2X0 k

/-- Definitional unfolding of `th2C`. -/
theorem th2C_def (k : ℕ) : th2C k = ((2 : ℝ) ^ (k - 1) + 1 - th2A k) * th2X0 k := by
  rw [th2C]

/-- Upper-bound discriminant $D_k = b_k^2 + 4 c_k$. -/
def th2Disc (k : ℕ) : ℝ :=
  th2B k ^ 2 + 4 * th2C k

/-- Definitional unfolding of `th2Disc`. -/
theorem th2Disc_def (k : ℕ) : th2Disc k = th2B k ^ 2 + 4 * th2C k := by
  rw [th2Disc]

/-- Closed-form lower bound $\alpha_k(n)$ on the reciprocal Fourier coefficients $\beta_k(n)$. -/
def th2Alpha (k n : ℕ) : ℝ :=
  (((th2X0 k + Real.sqrt (th2Delta k)) / 2) ^ (n + 1) -
      ((th2X0 k - Real.sqrt (th2Delta k)) / 2) ^ (n + 1)) /
    Real.sqrt (th2Delta k)

/-- Definitional unfolding of `th2Alpha`. -/
theorem th2Alpha_def (k n : ℕ) :
    th2Alpha k n =
      (((th2X0 k + Real.sqrt (th2Delta k)) / 2) ^ (n + 1) -
          ((th2X0 k - Real.sqrt (th2Delta k)) / 2) ^ (n + 1)) /
        Real.sqrt (th2Delta k) := by
  rw [th2Alpha]

/-- Closed-form upper bound $\gamma_k(n)$ on the reciprocal Fourier coefficients $\beta_k(n)$. -/
def th2Gamma (k n : ℕ) : ℝ :=
  ((th2X0 k - (th2B k - Real.sqrt (th2Disc k)) / 2) *
        ((th2B k + Real.sqrt (th2Disc k)) / 2) ^ n +
      ((th2B k + Real.sqrt (th2Disc k)) / 2 - th2X0 k) *
        ((th2B k - Real.sqrt (th2Disc k)) / 2) ^ n) /
    Real.sqrt (th2Disc k)

/-- Definitional unfolding of `th2Gamma`. -/
theorem th2Gamma_def (k n : ℕ) :
    th2Gamma k n =
      ((th2X0 k - (th2B k - Real.sqrt (th2Disc k)) / 2) *
            ((th2B k + Real.sqrt (th2Disc k)) / 2) ^ n +
          ((th2B k + Real.sqrt (th2Disc k)) / 2 - th2X0 k) *
            ((th2B k - Real.sqrt (th2Disc k)) / 2) ^ n) /
        Real.sqrt (th2Disc k) := by
  rw [th2Gamma]

private def th2Eps (k n : ℕ) : ℝ :=
  th2X0 k * (ArithmeticFunction.sigma (k - 1) n : ℝ)

private def th2SeqDelta (k n : ℕ) : ℝ :=
  if n = 0 then 0
  else if n = 1 then th2X0 k
  else ((2 : ℝ) ^ (k - 1) + 1) * th2X0 k * th2A k ^ (n - 2)

private lemma th2X0_pos {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) : 0 < th2X0 k := by
  obtain ⟨_, _, hb⟩ := k_mod_four_two_props hk hk4
  rw [th2X0_def]
  exact div_pos (by positivity) hb

private lemma th2Delta_pos {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) : 0 < th2Delta k := by
  have hx0 := th2X0_pos hk hk4
  rw [th2Delta_def]; positivity

private lemma th2A_pos {k : ℕ} : 0 < th2A k := by
  rw [th2A_def]
  split_ifs
  · exact Real.sqrt_pos.mpr (by norm_num)
  · positivity

private lemma th2Disc_pos {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) : 0 < th2Disc k := by
  have hx0 := th2X0_pos hk hk4
  rw [th2Disc_def, th2B_def, th2C_def]
  have hid :
      (th2X0 k + th2A k) ^ 2 + 4 * (((2 : ℝ) ^ (k - 1) + 1 - th2A k) * th2X0 k) =
        (th2X0 k - th2A k) ^ 2 + 4 * ((2 : ℝ) ^ (k - 1) + 1) * th2X0 k := by ring
  rw [hid]; positivity

private lemma sigma_two_nat (k : ℕ) :
    (ArithmeticFunction.sigma (k - 1) 2 : ℝ) = (2 : ℝ) ^ (k - 1) + 1 := by
  rw [ArithmeticFunction.sigma_apply, Nat.Prime.divisors Nat.prime_two]
  simp [Finset.sum_insert, Finset.sum_singleton]; ring

private lemma sigma_three_nat (k : ℕ) :
    (ArithmeticFunction.sigma (k - 1) 3 : ℝ) = (3 : ℝ) ^ (k - 1) + 1 := by
  rw [ArithmeticFunction.sigma_apply, Nat.Prime.divisors Nat.prime_three]
  simp [Finset.sum_insert, Finset.sum_singleton]; ring

private lemma th2Alpha_zero {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) : th2Alpha k 0 = 1 := by
  have hsd : Real.sqrt (th2Delta k) ≠ 0 := (Real.sqrt_pos.mpr (th2Delta_pos hk hk4)).ne'
  rw [th2Alpha_def]; simp only [zero_add, pow_one]; field_simp [hsd]; ring

private lemma th2Alpha_one {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) : th2Alpha k 1 = th2X0 k := by
  have hsd : Real.sqrt (th2Delta k) ≠ 0 := (Real.sqrt_pos.mpr (th2Delta_pos hk hk4)).ne'
  rw [th2Alpha_def]; field_simp [hsd]; ring

private lemma th2Alpha_rec {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) (n : ℕ) :
    th2Alpha k (n + 2) =
      th2X0 k * th2Alpha k (n + 1) + ((2 : ℝ) ^ (k - 1) + 1) * th2X0 k * th2Alpha k n := by
  have hD : 0 ≤ th2Delta k := (th2Delta_pos hk hk4).le
  set s := Real.sqrt (th2Delta k)
  have hs2 : s ^ 2 = th2X0 k ^ 2 + 4 * ((2 : ℝ) ^ (k - 1) + 1) * th2X0 k := by
    rw [show s ^ 2 = Real.sqrt (th2Delta k) ^ 2 by rfl, Real.sq_sqrt hD, th2Delta_def]
  set lp := (th2X0 k + s) / 2
  set lm := (th2X0 k - s) / 2
  have hlp : lp ^ 2 = th2X0 k * lp + ((2 : ℝ) ^ (k - 1) + 1) * th2X0 k := by
    dsimp [lp]; linear_combination hs2 / 4
  have hlm : lm ^ 2 = th2X0 k * lm + ((2 : ℝ) ^ (k - 1) + 1) * th2X0 k := by
    dsimp [lm]; linear_combination hs2 / 4
  rw [th2Alpha_def, th2Alpha_def, th2Alpha_def]
  change (lp ^ (n + 2 + 1) - lm ^ (n + 2 + 1)) / s =
    th2X0 k * ((lp ^ (n + 1 + 1) - lm ^ (n + 1 + 1)) / s) +
      ((2 : ℝ) ^ (k - 1) + 1) * th2X0 k * ((lp ^ (n + 1) - lm ^ (n + 1)) / s)
  rw [show lp ^ (n + 2 + 1) = lp ^ (n + 1) * lp ^ 2 by rw [← pow_add],
    show lm ^ (n + 2 + 1) = lm ^ (n + 1) * lm ^ 2 by rw [← pow_add], hlp, hlm]
  ring

private lemma eisensteinRecipReal_nonneg {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) (n : ℕ) :
    0 ≤ eisensteinRecipReal k n := by
  obtain ⟨hk2, hkeven, _⟩ := k_mod_four_two_props hk hk4
  have hx0 := (th2X0_pos hk hk4).le
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [eisensteinRecipReal_zero hk2 hkeven]; norm_num
    · rw [eisensteinRecipReal_rec hk2 hkeven (Nat.succ_pos m)]
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hprev := ih (m + 1 - j) (by omega)
      have hsig : (0 : ℝ) ≤ (ArithmeticFunction.sigma (k - 1) j : ℝ) := Nat.cast_nonneg _
      have hx0' : (0 : ℝ) ≤ 2 * (k : ℝ) / (bernoulli k : ℝ) := by
        simpa only [th2X0_def] using hx0
      positivity

private lemma th2Alpha_le_eisensteinRecipReal {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) (n : ℕ) :
    th2Alpha k n ≤ eisensteinRecipReal k n := by
  obtain ⟨hk2, hkeven, _⟩ := k_mod_four_two_props hk hk4
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [th2Alpha_zero hk hk4, eisensteinRecipReal_zero hk2 hkeven]
    · rw [th2Alpha_one hk hk4, eisensteinRecipReal_rec hk2 hkeven le_rfl]
      simp [eisensteinRecipReal_zero hk2 hkeven, th2X0_def]
    · rw [th2Alpha_rec hk hk4, eisensteinRecipReal_rec hk2 hkeven (by omega : 1 ≤ m + 2)]
      have h2_mem : 2 ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩
      have h1_mem : 1 ∈ (Finset.Icc 1 (m + 2)).erase 2 :=
        Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      let f : ℕ → ℝ := fun j ↦
        (2 * (k : ℝ) / (bernoulli k : ℝ)) * (ArithmeticFunction.sigma (k - 1) j : ℝ) *
          eisensteinRecipReal k (m + 2 - j)
      have hf_nonneg : ∀ j ∈ Finset.Icc 1 (m + 2), 0 ≤ f j := fun j _ ↦ by
        have hx0' : (0 : ℝ) ≤ 2 * (k : ℝ) / (bernoulli k : ℝ) := by
          simpa only [th2X0_def] using (th2X0_pos hk hk4).le
        exact mul_nonneg (mul_nonneg hx0' (Nat.cast_nonneg _))
          (eisensteinRecipReal_nonneg hk hk4 _)
      have hsum_ge : f 1 + f 2 ≤ ∑ j ∈ Finset.Icc 1 (m + 2), f j := by
        rw [← Finset.add_sum_erase (Finset.Icc 1 (m + 2)) f h2_mem,
          ← Finset.add_sum_erase _ f h1_mem]
        have hrest : 0 ≤ ∑ j ∈ ((Finset.Icc 1 (m + 2)).erase 2).erase 1, f j :=
          Finset.sum_nonneg fun j hj ↦
            hf_nonneg j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
        linarith
      have hf1 : f 1 = th2X0 k * eisensteinRecipReal k (m + 1) := by
        dsimp [f]; rw [ArithmeticFunction.sigma_one, Nat.cast_one, mul_one, th2X0_def]
      have hf2 : f 2 = ((2 : ℝ) ^ (k - 1) + 1) * th2X0 k * eisensteinRecipReal k m := by
        dsimp [f]; rw [sigma_two_nat k, th2X0_def]; simp only [Nat.add_sub_cancel]; ring
      have h1 := mul_le_mul_of_nonneg_left (ih (m + 1) (by omega)) (th2X0_pos hk hk4).le
      have h2 :
          ((2 : ℝ) ^ (k - 1) + 1) * th2X0 k * th2Alpha k m ≤
            ((2 : ℝ) ^ (k - 1) + 1) * th2X0 k * eisensteinRecipReal k m :=
        mul_le_mul_of_nonneg_left (ih m (by omega))
          (mul_nonneg (add_nonneg (pow_nonneg (by norm_num) _) zero_le_one) (th2X0_pos hk hk4).le)
      linarith

private lemma th2Gamma_zero {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) : th2Gamma k 0 = 1 := by
  have hsd : Real.sqrt (th2Disc k) ≠ 0 := (Real.sqrt_pos.mpr (th2Disc_pos hk hk4)).ne'
  rw [th2Gamma_def]; simp only [pow_zero, mul_one]; field_simp [hsd]; ring

private lemma th2Gamma_one {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) : th2Gamma k 1 = th2X0 k := by
  have hsd : Real.sqrt (th2Disc k) ≠ 0 := (Real.sqrt_pos.mpr (th2Disc_pos hk hk4)).ne'
  rw [th2Gamma_def]; simp only [pow_one]; field_simp [hsd]; ring

private lemma th2Gamma_rec {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) (n : ℕ) :
    th2Gamma k (n + 2) = th2B k * th2Gamma k (n + 1) + th2C k * th2Gamma k n := by
  have hD : 0 ≤ th2Disc k := (th2Disc_pos hk hk4).le
  set s := Real.sqrt (th2Disc k)
  have hs2 : s ^ 2 = th2B k ^ 2 + 4 * th2C k := by
    rw [show s ^ 2 = Real.sqrt (th2Disc k) ^ 2 by rfl, Real.sq_sqrt hD, th2Disc_def]
  set mp := (th2B k + s) / 2
  set mm := (th2B k - s) / 2
  have hmp : mp ^ 2 = th2B k * mp + th2C k := by dsimp [mp]; linear_combination hs2 / 4
  have hmm : mm ^ 2 = th2B k * mm + th2C k := by dsimp [mm]; linear_combination hs2 / 4
  rw [th2Gamma_def, th2Gamma_def, th2Gamma_def]
  change ((th2X0 k - mm) * mp ^ (n + 2) + (mp - th2X0 k) * mm ^ (n + 2)) / s =
    th2B k * (((th2X0 k - mm) * mp ^ (n + 1) + (mp - th2X0 k) * mm ^ (n + 1)) / s) +
      th2C k * (((th2X0 k - mm) * mp ^ n + (mp - th2X0 k) * mm ^ n) / s)
  rw [show mp ^ (n + 2) = mp ^ n * mp ^ 2 by rw [← pow_add],
    show mm ^ (n + 2) = mm ^ n * mm ^ 2 by rw [← pow_add], hmp, hmm]
  ring

private lemma th2Gamma_conv_rec {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) {n : ℕ} (hn : 1 ≤ n) :
    th2Gamma k n = ∑ j ∈ Finset.Icc 1 n, th2SeqDelta k j * th2Gamma k (n - j) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, th2Gamma_one hk hk4,
      th2Gamma_zero hk hk4, th2SeqDelta]
    simp
  | succ m hm ih =>
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
        th2Gamma_rec hk hk4 0, zero_add, th2Gamma_one hk hk4, th2Gamma_zero hk hk4, th2B_def,
        th2C_def, th2SeqDelta, ite_eq_right (by decide), ite_eq_left rfl, th2SeqDelta,
        ite_eq_right (by decide), ite_eq_right (by decide)]
      simp only [Nat.sub_self, pow_zero, mul_one]
      ring
    · let S : ℕ → ℝ := fun r ↦ ∑ j ∈ Finset.Icc 1 r, th2SeqDelta k j * th2Gamma k (r - j)
      have hS_split :
          S (m + 1) = th2SeqDelta k 1 * th2Gamma k m + th2SeqDelta k 2 * th2Gamma k (m - 1) +
            ∑ j ∈ Finset.Icc 3 (m + 1), th2SeqDelta k j * th2Gamma k (m + 1 - j) := by
        dsimp [S]
        have h1 : 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have h2 : 2 ∈ (Finset.Icc 1 (m + 1)).erase 1 :=
          Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩⟩
        rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
        have hrest : ((Finset.Icc 1 (m + 1)).erase 1).erase 2 = Finset.Icc 3 (m + 1) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [hrest, Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega, add_assoc]
      have hshift :
          ∑ j ∈ Finset.Icc 3 (m + 1), th2SeqDelta k j * th2Gamma k (m + 1 - j) =
            th2A k * (S m - th2SeqDelta k 1 * th2Gamma k (m - 1)) := by
        have hSm_split :
            S m = th2SeqDelta k 1 * th2Gamma k (m - 1) +
              ∑ i ∈ Finset.Icc 2 m, th2SeqDelta k i * th2Gamma k (m - i) := by
          dsimp [S]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
          have heq : (Finset.Icc 1 m).erase 1 = Finset.Icc 2 m := by
            ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
          rw [heq]
        rw [hSm_split, add_sub_cancel_left, Finset.mul_sum]
        have himage : Finset.Icc 3 (m + 1) = (Finset.Icc 2 m).image (· + 1) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_image]
          exact ⟨fun hj ↦ ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩, fun ⟨_, hi, h⟩ ↦ by omega⟩
        rw [himage, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        have hdelta : th2SeqDelta k (i + 1) = th2A k * th2SeqDelta k i := by
          rw [th2SeqDelta, ite_eq_right (by omega), ite_eq_right (by omega),
            th2SeqDelta, ite_eq_right (by omega), ite_eq_right (by omega),
            show i + 1 - 2 = (i - 2) + 1 by omega, pow_succ]
          ring
        rw [hdelta, show m + 1 - (i + 1) = m - i by omega]; ring
      have hd1 : th2SeqDelta k 1 = th2X0 k := by simp [th2SeqDelta]
      have hd2 : th2SeqDelta k 2 = ((2 : ℝ) ^ (k - 1) + 1) * th2X0 k := by simp [th2SeqDelta]
      have hG : th2Gamma k (m + 1) = th2B k * th2Gamma k m + th2C k * th2Gamma k (m - 1) := by
        rw [show m + 1 = (m - 1) + 2 by omega, th2Gamma_rec hk hk4 (m - 1),
          show (m - 1) + 1 = m by omega]
      have hSm : S m = th2Gamma k m := ih.symm
      change th2Gamma k (m + 1) = S (m + 1)
      rw [hS_split, hshift, hSm, hd1, hd2, hG, th2B_def, th2C_def]; ring

private lemma th2SeqDelta_pos {k n : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) (hn : 1 ≤ n) :
    0 < th2SeqDelta k n := by
  have hx0 := th2X0_pos hk hk4
  have ha := th2A_pos (k := k)
  rw [th2SeqDelta]
  split_ifs
  · omega
  · exact hx0
  · positivity

private lemma sigma_one_le_delta_two (n : ℕ) (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma 1 n : ℝ) ≤
      if n = 1 then 1 else 3 * Real.sqrt (7 / 3) ^ (n - 2) := by
  rcases Nat.lt_or_ge n 7 with hn7 | hn7
  · interval_cases n
    · simp [ArithmeticFunction.sigma_one]
    · have h2 : ArithmeticFunction.sigma 1 2 = 3 := by rw [ArithmeticFunction.sigma_apply]; decide
      simp [h2]
    · have h3 : ArithmeticFunction.sigma 1 3 = 4 := by rw [ArithmeticFunction.sigma_apply]; decide
      simp only [h3, Nat.cast_ofNat, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte,
        show (3 : ℕ) - 2 = 1 by decide, pow_one]
      have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt (7 / 3)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (7 / 3)]
    · have h4 : ArithmeticFunction.sigma 1 4 = 7 := by rw [ArithmeticFunction.sigma_apply]; decide
      simp only [h4, Nat.cast_ofNat, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte,
        show (4 : ℕ) - 2 = 2 by decide]
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    · have h5 : ArithmeticFunction.sigma 1 5 = 6 := by rw [ArithmeticFunction.sigma_apply]; decide
      simp only [h5, Nat.cast_ofNat, show (5 : ℕ) ≠ 1 by decide, ↓reduceIte,
        show (5 : ℕ) - 2 = 3 by decide]
      rw [pow_succ, Real.sq_sqrt (by norm_num)]
      have hsq : (6 : ℝ) ^ 2 ≤ (3 * ((7 / 3) * Real.sqrt (7 / 3))) ^ 2 := by
        have h1 : (3 * ((7 / 3) * Real.sqrt (7 / 3))) ^ 2 = 49 * Real.sqrt (7 / 3) ^ 2 := by ring
        rw [h1, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (7 / 3)]
    · have h6 : ArithmeticFunction.sigma 1 6 = 12 := by rw [ArithmeticFunction.sigma_apply]; decide
      simp only [h6, Nat.cast_ofNat, show (6 : ℕ) ≠ 1 by decide, ↓reduceIte,
        show (6 : ℕ) - 2 = 4 by decide]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  · have hbound : ∀ m : ℕ, 7 ≤ m → (1 + Real.log m) * m ≤ 3 * Real.sqrt (7 / 3) ^ (m - 2) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have h7_lt_e2 : (7 : ℝ) < Real.exp 2 := by
          have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have hsq : (2.7 : ℝ) ^ 2 < Real.exp 2 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            nlinarith
          linarith [show (7 : ℝ) < (2.7 : ℝ) ^ 2 by norm_num]
        have hlog7 : Real.log 7 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h7_lt_e2
        have hlhs : (1 + Real.log 7) * 7 < 21 := by linarith
        have hrhs : (21 : ℝ) ≤ 3 * Real.sqrt (7 / 3) ^ (7 - 2) := by
          have h5 : Real.sqrt (7 / 3) ^ (7 - 2) = (7 / 3) ^ 2 * Real.sqrt (7 / 3) := by
            rw [show (7 - 2 : ℕ) = 4 + 1 by decide, pow_succ, show (4 : ℕ) = 2 * 2 by decide,
              pow_mul, Real.sq_sqrt (by norm_num)]
          rw [h5]
          have hsq : (21 : ℝ) ^ 2 ≤ (3 * ((7 / 3) ^ 2 * Real.sqrt (7 / 3))) ^ 2 := by
            have hp : (3 * ((7 / 3) ^ 2 * Real.sqrt (7 / 3))) ^ 2 =
                3 ^ 2 * (7 / 3) ^ 4 * Real.sqrt (7 / 3) ^ 2 := by ring
            rw [hp, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg (7 / 3)]
        exact (hlhs.trans_le hrhs).le
      | succ m hm ih =>
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_m : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
        have hlog_step : Real.log ((m : ℝ) + 1) ≤ Real.log m + 1 / 7 := by
          have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast hm
          have hratio : ((m : ℝ) + 1) / (m : ℝ) ≤ 8 / 7 := by
            rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
          have hlog_rat : Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ 1 / 7 := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos (add_pos hm_pos zero_lt_one) hm_pos)
            linarith
          rw [Real.log_div (add_pos hm_pos zero_lt_one).ne' hm_pos.ne'] at hlog_rat
          linarith
        have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast hm
        have hlog_mul : 1 + Real.log ((m : ℝ) + 1) ≤ (8 / 7 : ℝ) * (1 + Real.log m) := by linarith
        have hm_step : (m : ℝ) + 1 ≤ (8 / 7 : ℝ) * (m : ℝ) := by linarith
        have hprod :
            (1 + Real.log ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ≤
              (64 / 49 : ℝ) * ((1 + Real.log m) * m) := by
          push_cast
          have h0a : 0 ≤ 1 + Real.log ((m : ℝ) + 1) :=
            add_nonneg zero_le_one (Real.log_nonneg (by linarith))
          nlinarith
        have h64 : (64 / 49 : ℝ) ≤ Real.sqrt (7 / 3) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 64 / 49)]
          exact Real.sqrt_le_sqrt (by norm_num)
        rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]
        have hnonneg : 0 ≤ (1 + Real.log m) * m := by positivity
        calc
          (1 + Real.log ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ)
              ≤ (64 / 49 : ℝ) * ((1 + Real.log m) * m) := hprod
          _ ≤ Real.sqrt (7 / 3) * ((1 + Real.log m) * m) := mul_le_mul_of_nonneg_right h64 hnonneg
          _ ≤ Real.sqrt (7 / 3) * (3 * Real.sqrt (7 / 3) ^ (m - 2)) :=
            mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)
          _ = 3 * (Real.sqrt (7 / 3) ^ (m - 2) * Real.sqrt (7 / 3)) := by ring
    rw [ite_eq_right (by omega)]
    exact (lemma_sigma_one hn).trans (hbound n hn7)

private lemma sigma_ge_six_le_delta {k : ℕ} (hk : 6 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma (k - 1) n : ℝ) ≤
      if n = 1 then 1
      else ((2 : ℝ) ^ (k - 1) + 1) *
        (((3 : ℝ) ^ (k - 1) + 1) / ((2 : ℝ) ^ (k - 1) + 1)) ^ (n - 2) := by
  rcases le_or_gt n 3 with hn3 | hn4
  · interval_cases n
    · simp [ArithmeticFunction.sigma_one]
    · simp [sigma_two_nat k]
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) + 1 := by positivity
      simp [sigma_three_nat k, mul_div_cancel₀ _ h2pos.ne']
  · rw [ite_eq_right (by omega)]
    set l := k - 1
    have hl : 5 ≤ l := by omega
    have hsig_lt : (ArithmeticFunction.sigma l n : ℝ) < (5 / 4 : ℝ) * (n : ℝ) ^ l := by
      have h1 := lemma_sigma_nat_gt_one (by omega : 2 ≤ l) hn
      have hl5 : (5 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      have hfrac : (l : ℝ) / ((l : ℝ) - 1) ≤ 5 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hfrac (by positivity))
    let ak : ℝ := ((3 : ℝ) ^ l + 1) / ((2 : ℝ) ^ l + 1)
    have hak_abs : (2.98 : ℝ) ^ (l : ℝ) < (2 : ℝ) ^ (l : ℝ) * ak := by
      have hpos_in : (0 : ℝ) < (1 + (3 : ℝ) ^ (-(l : ℝ))) / (1 + (2 : ℝ) ^ (-(l : ℝ))) := by
        positivity
      have hpos_l : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
      have hpow := Real.rpow_lt_rpow (by norm_num) (lemma_abschaetzung_nat hl) hpos_l
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hpos_in.le _),
        ← Real.rpow_mul hpos_in.le, one_div_mul_cancel hpos_l.ne', Real.rpow_one] at hpow
      have hid :
          (3 : ℝ) ^ (l : ℝ) * ((1 + (3 : ℝ) ^ (-(l : ℝ))) / (1 + (2 : ℝ) ^ (-(l : ℝ)))) =
            (2 : ℝ) ^ (l : ℝ) * ak := by
        have h3p : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
        have h2p : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
        have h21p : (0 : ℝ) < (2 : ℝ) ^ l + 1 := by positivity
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Real.rpow_natCast]
        dsimp [ak]; field_simp [h3p.ne', h2p.ne', h21p.ne']
      rwa [hid] at hpow
    have hstep_ak : (5 / 4 : ℝ) ^ l < ak := by
      have h1 : (5 / 4 : ℝ) ^ (l : ℝ) < (2.98 / 2 : ℝ) ^ (l : ℝ) :=
        Real.rpow_lt_rpow (by positivity) (by norm_num) (by exact_mod_cast (by omega : 0 < l))
      have h2 : (2.98 / 2 : ℝ) ^ (l : ℝ) < ak := by
        rw [Real.div_rpow (by norm_num) (by norm_num)]
        exact (div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).2 (by linarith)
      rw [← Real.rpow_natCast (5 / 4 : ℝ) l]
      exact lt_trans h1 h2
    have hbase4 : (5 / 4 : ℝ) * (4 : ℝ) ^ l ≤ ((2 : ℝ) ^ l + 1) * ak ^ (4 - 2) := by
      have h21_ne : (2 : ℝ) ^ l + 1 ≠ 0 := by positivity
      have hrhs_eq : ((2 : ℝ) ^ l + 1) * ak ^ (4 - 2) = ((3 : ℝ) ^ l + 1) * ak := by
        dsimp [ak]; field_simp [h21_ne]
      rw [hrhs_eq]
      have h447 : (5 / 4 : ℝ) * (4 : ℝ) ^ (l : ℝ) < (4.47 : ℝ) ^ (l : ℝ) := by
        have hpow5 : (5 / 4 : ℝ) < (4.47 / 4 : ℝ) ^ (5 : ℝ) := by
          rw [← show ((5 : ℕ) : ℝ) = 5 by norm_num, Real.rpow_natCast]; norm_num
        have hlt : (5 / 4 : ℝ) < (4.47 / 4 : ℝ) ^ (l : ℝ) :=
          lt_of_lt_of_le hpow5
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hl))
        rw [Real.div_rpow (by norm_num) (by norm_num)] at hlt
        exact (lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).1 hlt
      have h447_lt : (4.47 : ℝ) ^ (l : ℝ) < ((3 : ℝ) ^ l + 1) * ak := by
        have hsplit : (4.47 : ℝ) ^ (l : ℝ) = (3 / 2 : ℝ) ^ (l : ℝ) * (2.98 : ℝ) ^ (l : ℝ) := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        have hmul1 :
            (3 / 2 : ℝ) ^ (l : ℝ) * (2.98 : ℝ) ^ (l : ℝ) <
              (3 / 2 : ℝ) ^ (l : ℝ) * ((2 : ℝ) ^ (l : ℝ) * ak) :=
          mul_lt_mul_of_pos_left hak_abs (Real.rpow_pos_of_pos (by norm_num) _)
        have hsimp : (3 / 2 : ℝ) ^ (l : ℝ) * ((2 : ℝ) ^ (l : ℝ) * ak) = (3 : ℝ) ^ l * ak := by
          rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        have hlt2 : (3 : ℝ) ^ l * ak < ((3 : ℝ) ^ l + 1) * ak :=
          mul_lt_mul_of_pos_right (by linarith) (by dsimp [ak]; positivity)
        rw [hsplit]; linarith
      rw [← Real.rpow_natCast 4 l]
      exact (lt_trans h447 h447_lt).le
    have hind : ∀ m : ℕ, 4 ≤ m → (5 / 4 : ℝ) * (m : ℝ) ^ l ≤ ((2 : ℝ) ^ l + 1) * ak ^ (m - 2) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact hbase4
      | succ m hm ih =>
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hratio : ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 5 / 4 := by
          push_cast; rw [div_le_iff₀ hm_pos]
          linarith [show (4 : ℝ) ≤ m from by exact_mod_cast hm]
        have hpow_le : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ l ≤ (5 / 4 : ℝ) ^ l :=
          pow_le_pow_left₀ (by positivity) hratio l
        have hpow_le2 : ((m + 1 : ℕ) : ℝ) ^ l ≤ (5 / 4 : ℝ) ^ l * (m : ℝ) ^ l := by
          rw [div_pow] at hpow_le; exact (div_le_iff₀ (pow_pos hm_pos l)).1 hpow_le
        have hnext :
            (5 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ l ≤
              (5 / 4 : ℝ) ^ l * ((5 / 4 : ℝ) * (m : ℝ) ^ l) := by
          linarith [mul_le_mul_of_nonneg_left hpow_le2 (by norm_num : (0 : ℝ) ≤ 5 / 4)]
        rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]
        have hnonneg : 0 ≤ (5 / 4 : ℝ) * (m : ℝ) ^ l := by positivity
        calc
          (5 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ l
              ≤ (5 / 4 : ℝ) ^ l * ((5 / 4 : ℝ) * (m : ℝ) ^ l) := hnext
          _ ≤ ak * ((5 / 4 : ℝ) * (m : ℝ) ^ l) := mul_le_mul_of_nonneg_right hstep_ak.le hnonneg
          _ ≤ ak * (((2 : ℝ) ^ l + 1) * ak ^ (m - 2)) :=
            mul_le_mul_of_nonneg_left ih (by dsimp [ak]; positivity)
          _ = ((2 : ℝ) ^ l + 1) * (ak ^ (m - 2) * ak) := by ring
    exact (hsig_lt.trans_le (hind n hn4)).le

private lemma th2Eps_le_th2SeqDelta {k n : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) (hn : 1 ≤ n) :
    th2Eps k n ≤ th2SeqDelta k n := by
  have hx0 := (th2X0_pos hk hk4).le
  obtain ⟨hk2, _, _⟩ := k_mod_four_two_props hk hk4
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · have hsig := sigma_one_le_delta_two n hn
    rw [th2Eps, th2SeqDelta, ite_eq_right (by omega)]
    split_ifs with hn1
    · subst hn1; simp [ArithmeticFunction.sigma_one]
    · simp only [th2A_two]
      simp only [ite_eq_right hn1] at hsig
      nlinarith
  · have hsig := sigma_ge_six_le_delta (by omega : 6 ≤ k) n hn
    rw [th2Eps, th2SeqDelta, ite_eq_right (by omega)]
    split_ifs with hn1
    · subst hn1; simp [ArithmeticFunction.sigma_one]
    · rw [th2A_of_ne_two (by omega)]
      simp only [ite_eq_right hn1] at hsig
      calc
        th2X0 k * (ArithmeticFunction.sigma (k - 1) n : ℝ)
            ≤ th2X0 k * (((2 : ℝ) ^ (k - 1) + 1) *
                (((3 : ℝ) ^ (k - 1) + 1) / ((2 : ℝ) ^ (k - 1) + 1)) ^ (n - 2)) :=
          mul_le_mul_of_nonneg_left hsig hx0
        _ = ((2 : ℝ) ^ (k - 1) + 1) * th2X0 k *
              (((3 : ℝ) ^ (k - 1) + 1) / ((2 : ℝ) ^ (k - 1) + 1)) ^ (n - 2) := by ring

private lemma eisensteinRecipReal_le_th2Gamma {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) (n : ℕ) :
    eisensteinRecipReal k n ≤ th2Gamma k n := by
  obtain ⟨hk2, hkeven, _⟩ := k_mod_four_two_props hk hk4
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [eisensteinRecipReal_zero hk2 hkeven, th2Gamma_zero hk hk4]
    · rw [eisensteinRecipReal_rec hk2 hkeven (Nat.succ_pos m),
        th2Gamma_conv_rec hk hk4 (Nat.succ_pos m)]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_le : j ≤ m + 1 := (Finset.mem_Icc.mp hj).2
      have heps :
          (2 * (k : ℝ) / (bernoulli k : ℝ)) * (ArithmeticFunction.sigma (k - 1) j : ℝ) =
            th2Eps k j := by
        rw [th2Eps, th2X0_def]
      rw [heps]
      exact mul_le_mul (th2Eps_le_th2SeqDelta hk hk4 hj1) (ih (m + 1 - j) (by omega))
        (eisensteinRecipReal_nonneg hk hk4 (m + 1 - j)) (th2SeqDelta_pos hk hk4 hj1).le

/-- Explicit two-sided recurrence bounds for every positive integer $k \equiv 2 \pmod{4}$ and
every $n \in \mathbb{N}$:
$$\alpha_k(n) \le \beta_k(n) \le \gamma_k(n).$$ -/
theorem th2_bounds {k : ℕ} (hk : 0 < k) (hk4 : k % 4 = 2) (n : ℕ) :
    th2Alpha k n ≤ eisensteinRecipReal k n ∧ eisensteinRecipReal k n ≤ th2Gamma k n :=
  ⟨th2Alpha_le_eisensteinRecipReal hk hk4 n, eisensteinRecipReal_le_th2Gamma hk hk4 n⟩

/-! ### 4. Weight-6 Hardy–Ramanujan Example and Proof-Step Counterexample -/

/-- Exact value $x_0 = 504$ at weight $k = 6$. -/
theorem th2X0_six : th2X0 6 = 504 := by
  rw [th2X0_def, bernoulli_six]; norm_num

/-- Exact value $\Delta_6 = 320544$ at weight $k = 6$. -/
theorem th2Delta_six : th2Delta 6 = 320544 := by
  rw [th2Delta_def, th2X0_six]; norm_num

/-- Exact value $a_6 = 244 / 33$ at weight $k = 6$. -/
theorem th2A_six : th2A 6 = 244 / 33 := by
  rw [th2A_of_ne_two (by decide)]; norm_num

/-- Exact value $b_6 = 16876 / 33$ at weight $k = 6$. -/
theorem th2B_six : th2B 6 = 16876 / 33 := by
  rw [th2B_def, th2X0_six, th2A_six]; norm_num

/-- Exact value $c_6 = 141960 / 11$ at weight $k = 6$. -/
theorem th2C_six : th2C 6 = 141960 / 11 := by
  rw [th2C_def, th2X0_six, th2A_six]; norm_num

/-- Exact value $D_6 = 341015536 / 1089$ at weight $k = 6$. -/
theorem th2Disc_six : th2Disc 6 = 341015536 / 1089 := by
  rw [th2Disc_def, th2B_six, th2C_six]; norm_num

/-- Explicit closed form for the lower bound $\alpha_6(n)$ at weight $k = 6$. -/
theorem th2Alpha_six (n : ℕ) :
    th2Alpha 6 n =
      (((504 + Real.sqrt 320544) / 2) ^ (n + 1) -
          ((504 - Real.sqrt 320544) / 2) ^ (n + 1)) /
        Real.sqrt 320544 := by
  rw [th2Alpha_def, th2X0_six, th2Delta_six]

/-- Explicit closed form for the upper bound $\gamma_6(n)$ at weight $k = 6$. -/
theorem th2Gamma_six (n : ℕ) :
    th2Gamma 6 n =
      ((504 - (16876 / 33 - Real.sqrt (341015536 / 1089)) / 2) *
            ((16876 / 33 + Real.sqrt (341015536 / 1089)) / 2) ^ n +
          ((16876 / 33 + Real.sqrt (341015536 / 1089)) / 2 - 504) *
            ((16876 / 33 - Real.sqrt (341015536 / 1089)) / 2) ^ n) /
        Real.sqrt (341015536 / 1089) := by
  rw [th2Gamma_def, th2X0_six, th2B_six, th2Disc_six]

/-- Weight-$6$ bounds $\alpha_6(n) \le \beta_6(n) \le \gamma_6(n)$ for all $n \in \mathbb{N}$. -/
theorem example_HRbounds (n : ℕ) :
    th2Alpha 6 n ≤ eisensteinRecipReal 6 n ∧ eisensteinRecipReal 6 n ≤ th2Gamma 6 n :=
  th2_bounds (by decide) (by decide) n

/-- Radical approximations $\sqrt{320544} \in (566.16, 566.17)$ and
$\sqrt{D_6} \in (559.59, 559.60)$ at weight $k = 6$. -/
theorem example_HRbounds_sqrt_approx :
    (566.16 < Real.sqrt 320544 ∧ Real.sqrt 320544 < 566.17) ∧
      (559.59 < Real.sqrt (341015536 / 1089) ∧ Real.sqrt (341015536 / 1089) < 559.60) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 566.16)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 566.17)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 559.59)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 559.60)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Counterexample at $k = 6$ and $n = 5$ showing that
$$\sqrt[k-1]{\frac{B_k}{2k} \delta_k(n)} < 2.98 \left(\frac{3}{2}\right)^{n-3}$$
with $\delta_k(n) = x_0 (3^{k-1} + 1) a_k^{n-3}$, reversing the intermediate lower bound
$2.98 (3/2)^{n-3}$ when $n \ge 5$ due to the omitted factor $(1 + 3^{1-k})/(1 + 2^{1-k}) < 1$
raised to exponent $(n - 4)/(k - 1)$. -/
theorem erratum_proof_th2_step_counterexample :
    ((bernoulli 6 : ℝ) / (2 * 6) * (th2X0 6 * ((3 : ℝ) ^ 5 + 1) * th2A 6 ^ (5 - 3))) ^
        (1 / ((6 : ℝ) - 1)) <
      2.98 * (3 / 2 : ℝ) ^ (5 - 3) := by
  have hb6 : (bernoulli 6 : ℝ) = 1 / 42 := by rw [bernoulli_six]; norm_num
  rw [hb6, th2X0_six, th2A_six]
  have hpow :
      (1 / 42 : ℝ) / (2 * 6) * (504 * ((3 : ℝ) ^ 5 + 1) * (244 / 33) ^ (5 - 3)) <
        (2.98 * (3 / 2 : ℝ) ^ (5 - 3)) ^ (5 : ℝ) := by norm_num
  have h5 : ((6 : ℝ) - 1) = 5 := by norm_num
  rw [h5, ← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      (by norm_num : (0 : ℝ) < 5),
    ← Real.rpow_mul (by norm_num), one_div_mul_cancel (by norm_num), Real.rpow_one]
  exact hpow

end Papers.arxiv_2101_07309

end
