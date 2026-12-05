module

/- Source paper attribution (adapted work):
Dae San Kim, Hye Kyung Kim, Taekyun Kim, Hyunseok Lee, and Seongho Park,
"Multi-Lah numbers and multi-Stirling numbers of the first kind", arXiv:2106.10917 (2021-06-21),
https://arxiv.org/abs/2106.10917. Copyright (c) 2021 the authors.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2106_10917.MultiLog
public import Papers.arxiv_2106_10917.Preliminaries

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.InfiniteSum
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Multi-Lah Numbers and Generating Series

This module defines the formal exponential generating series `multiLahSeries` and rational
multi-Lah numbers `multiLah` for arbitrary integer weight lists $k : \mathrm{List}\,\mathbb{Z}$
(Equations `(18)`–`(19)` of `arXiv:2106.10917`), proves their algebraic properties, vanishing below
depth $|k|$, and all-ones specialization to unsigned Lah numbers `Nat.lahNumber` /
`PowerSeries.lahPow`, establishes convergent complex and real Taylor series expansions on
$\|t\| < \log 2$ and $(-\log 2, \log 2)$, and provides a concrete rational witness.

## Main declarations

- `multiLahSeries`, `multiLahSeries_def`, `map_multiLahSeries`, `multiLahSeries_nil`,
  `constantCoeff_multiLahSeries`, `multiLahSeries_replicate_one`: formal multi-Lah generating
  series $\frac{\mathrm{Li}_k(1 - e^{-X})}{(1 - X)^{|k|}}$ over commutative
  $\mathbb{Q}$-algebras and its all-ones specialization to `PowerSeries.lahPow`.
- `multiLah`, `multiLah_def`, `multiLah_nil`, `multiLah_eq_zero_of_lt`,
  `multiLah_replicate_one`, `coeff_multiLahSeries`, `multiLahSeries_eq_mk`: rational multi-Lah
  numbers $L^{(k)}(n, |k|)$ and coefficient identities.
- `hasSum_multiLah_div_factorial_complex`, `hasSum_multiLah_div_factorial_add_complex`,
  `hasSum_multiLah_div_factorial_real`, `hasSum_multiLah_div_factorial_add_real`: convergent
  complex and real exponential generating series for multi-Lah numbers on $\|t\| < \log 2$ and
  $|t| < \log 2$.
- `exists_multiLah_witness`: concrete numerical witness on $\mathbb{Q}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_10917

open Finset PaperLib
open scoped PowerSeries NNReal ENNReal

/-! ### Formal and rational Multi-Lah numbers (Eqs. (18)–(19)) -/

section FormalMultiLah

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal exponential generating series
$\frac{\mathrm{Li}_k(1 - e^{-X})}{(1 - X)^{|k|}} \in R\llbracket X \rrbracket$ of the multi-Lah
numbers $L^{(k)}(n, |k|)$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def multiLahSeries (k : List ℤ) : R⟦X⟧ :=
  (PowerSeries.invOneSubPow R k.length).val * (PowerSeries.multiLog R k).subst (oneSubExpNeg R)

variable {R}

/-- Definitional unfolding of `multiLahSeries`. -/
theorem multiLahSeries_def (k : List ℤ) :
    multiLahSeries R k =
      (PowerSeries.invOneSubPow R k.length).val *
        (PowerSeries.multiLog R k).subst (oneSubExpNeg R) := by
  rw [multiLahSeries]

omit [Algebra ℚ R] in
private lemma map_invOneSubPow_val {S : Type*} [CommRing S] (f : R →+* S) (d : ℕ) :
    PowerSeries.map f (PowerSeries.invOneSubPow R d).val =
      (PowerSeries.invOneSubPow S d).val := by
  cases d with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ d =>
    ext n
    simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]

private lemma map_subst_oneSubExpNeg {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (g : R⟦X⟧) :
    PowerSeries.map f (g.subst (oneSubExpNeg R)) =
      (PowerSeries.map f g).subst (oneSubExpNeg S) :=
  (PowerSeries.map_subst hasSubst_oneSubExpNeg g).trans (by rw [← map_oneSubExpNeg f]; rfl)

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `multiLahSeries`. -/
@[simp]
theorem map_multiLahSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : List ℤ) :
    PowerSeries.map f (multiLahSeries R k) = multiLahSeries S k := by
  rw [multiLahSeries_def, map_mul, map_invOneSubPow_val, map_subst_oneSubExpNeg,
    PowerSeries.map_multiLog, multiLahSeries_def]

/-- Empty-index identity `multiLahSeries R [] = 1`. -/
@[simp]
theorem multiLahSeries_nil : multiLahSeries R [] = 1 := by
  rw [multiLahSeries_def, List.length_nil, PowerSeries.invOneSubPow_zero, Units.val_one, one_mul,
    PowerSeries.multiLog_nil, ← map_one (PowerSeries.C (R := R)), PowerSeries.subst_C]
  rfl

/-- Constant coefficient of `multiLahSeries R k`. -/
@[simp]
theorem constantCoeff_multiLahSeries (k : List ℤ) :
    PowerSeries.constantCoeff (multiLahSeries R k) = if k = [] then 1 else 0 := by
  cases k with
  | nil => simp
  | cons a rest =>
    have hc : PowerSeries.constantCoeff
        ((PowerSeries.multiLog R (a :: rest)).subst (oneSubExpNeg R)) = 0 :=
      (PowerSeries.constantCoeff_subst_of_constantCoeff_zero constantCoeff_oneSubExpNeg _).trans
        (by simp)
    rw [multiLahSeries_def, map_mul, hc, mul_zero, ite_eq_right (List.cons_ne_nil a rest)]

private lemma subst_oneSubExpNeg_multiLog_replicate_one (r : ℕ) :
    (PowerSeries.multiLog R (List.replicate r 1)).subst (oneSubExpNeg R) =
      algebraMap ℚ R (1 / (r.factorial : ℚ)) • (PowerSeries.X : R⟦X⟧) ^ r := by
  have hneg : (-1 : R) • oneSubExpNeg R = PowerSeries.rescale (-1 : R) (PowerSeries.exp R - 1) := by
    rw [oneSubExpNeg_def, map_sub, map_one, neg_one_smul, neg_sub]
  rw [PowerSeries.multiLog_replicate_one_eq_stirlingFirstPow,
    PowerSeries.subst_smul hasSubst_oneSubExpNeg,
    PowerSeries.rescale_eq_subst (-1 : R) (PowerSeries.stirlingFirstPow R r),
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' (-1 : R))
      hasSubst_oneSubExpNeg,
    PowerSeries.subst_smul hasSubst_oneSubExpNeg, PowerSeries.subst_X hasSubst_oneSubExpNeg, hneg,
    PowerSeries.rescale_eq_subst (-1 : R) (PowerSeries.exp R - 1),
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one
      (PowerSeries.HasSubst.smul_X' (-1 : R)),
    PowerSeries.subst_stirlingFirstPow_exp_sub_one,
    PowerSeries.subst_smul (PowerSeries.HasSubst.smul_X' (-1 : R)),
    PowerSeries.subst_pow (PowerSeries.HasSubst.smul_X' (-1 : R)),
    PowerSeries.subst_X (PowerSeries.HasSubst.smul_X' (-1 : R)),
    smul_pow, smul_comm ((-1 : R) ^ r) (algebraMap ℚ R (1 / (r.factorial : ℚ))),
    smul_smul, smul_smul, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]

/-- All-ones specialization `multiLahSeries R (List.replicate r 1) = PowerSeries.lahPow R r`. -/
theorem multiLahSeries_replicate_one (r : ℕ) :
    multiLahSeries R (List.replicate r 1) = PowerSeries.lahPow R r := by
  rw [multiLahSeries_def, List.length_replicate, subst_oneSubExpNeg_multiLog_replicate_one,
    PowerSeries.smul_eq_C_mul, mul_left_comm,
    mul_comm (PowerSeries.invOneSubPow R r).val ((PowerSeries.X : R⟦X⟧) ^ r),
    ← factorial_smul_lahPow, PowerSeries.smul_eq_C_mul, ← mul_assoc,
    ← map_mul (PowerSeries.C (R := R)), ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), map_one, map_one,
    one_mul]

end FormalMultiLah

/-- The $n$-th multi-Lah number $L^{(k)}(n, |k|) \in \mathbb{Q}$ for an integer weight list
$k : \mathrm{List}\,\mathbb{Z}$, defined by the formal exponential generating series
$\frac{\mathrm{Li}_k(1 - e^{-X})}{(1 - X)^{|k|}} = \sum_{n=0}^{\infty} L^{(k)}(n, |k|)
\frac{X^n}{n!}$. -/
noncomputable def multiLah (k : List ℤ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (multiLahSeries ℚ k)

/-- Definitional unfolding of `multiLah`. -/
theorem multiLah_def (k : List ℤ) (n : ℕ) :
    multiLah k n = (n.factorial : ℚ) * PowerSeries.coeff n (multiLahSeries ℚ k) := by
  rw [multiLah]

/-- Empty-index evaluation `multiLah [] n = if n = 0 then 1 else 0`. -/
@[simp, grind =]
theorem multiLah_nil (n : ℕ) : multiLah [] n = if n = 0 then 1 else 0 := by
  rw [multiLah_def, multiLahSeries_nil, PowerSeries.coeff_one]
  cases n <;> simp

/-- Vanishing of `multiLah k n` below the depth $n < |k|$. -/
theorem multiLah_eq_zero_of_lt {k : List ℤ} {n : ℕ} (hn : n < k.length) :
    multiLah k n = 0 := by
  have hmul :
      multiLahSeries ℚ k =
        (PowerSeries.X : PowerSeries ℚ) ^ k.length *
          ((PowerSeries.invOneSubPow ℚ k.length).val *
            (oneSubExpNegDivX ℚ) ^ k.length *
              (multiLogDivXPow ℚ k).subst (oneSubExpNeg ℚ)) := by
    rw [multiLahSeries_def, multiLog_eq_X_pow_mul_divXPow,
      PowerSeries.subst_mul hasSubst_oneSubExpNeg,
      PowerSeries.subst_pow hasSubst_oneSubExpNeg,
      PowerSeries.subst_X hasSubst_oneSubExpNeg,
      oneSubExpNeg_eq_X_mul_divX, mul_pow]
    ring
  have hcoeff : PowerSeries.coeff n (multiLahSeries ℚ k) = 0 := by
    rw [hmul, PowerSeries.coeff_X_pow_mul']
    simp [Nat.not_le.mpr hn]
  rw [multiLah_def, hcoeff, mul_zero]

/-- All-ones specialization $L^{(1, \dots, 1)}(n, r) = L(n, r)$ to the unsigned Lah numbers for
all $n, r \in \mathbb{N}$. -/
theorem multiLah_replicate_one (n r : ℕ) :
    multiLah (List.replicate r 1) n = (Nat.lahNumber n r : ℚ) := by
  have h := congrArg (PowerSeries.coeff n) (multiLahSeries_replicate_one (R := ℚ) r)
  simp only [PowerSeries.coeff_lahPow, Algebra.algebraMap_self, RingHom.id_apply] at h
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [multiLah_def, h, mul_div_cancel₀ _ hn0]

section MultiLahCoeff

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Coefficient of $X^n$ in `multiLahSeries R k`. -/
@[simp, grind =]
theorem coeff_multiLahSeries (k : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (multiLahSeries R k) =
      algebraMap ℚ R (multiLah k n / (n.factorial : ℚ)) := by
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← map_multiLahSeries (algebraMap ℚ R), PowerSeries.coeff_map, multiLah_def,
    mul_div_cancel_left₀ _ hn0]

/-- Power-series reconstruction of `multiLahSeries R k` from `multiLah`. -/
theorem multiLahSeries_eq_mk (k : List ℤ) :
    multiLahSeries R k =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (multiLah k n / (n.factorial : ℚ)) := by
  ext n
  simp

end MultiLahCoeff

/-! ### Analytic Multi-Lah generating series Eq. (18) and concrete witness -/

private lemma hasFPowerSeriesOnBall_subst_oneSubExpNeg_multiLog (k : List ℤ) {R : ℝ≥0}
    (hR0 : 0 < R) (hr0 : 0 < Real.exp (R : ℝ) - 1) (hr1 : Real.exp (R : ℝ) - 1 < 1) :
    HasFPowerSeriesOnBall
      (fun z : ℂ ↦ multiLogC k (1 - Complex.exp (-z)))
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦
        PowerSeries.coeff m ((PowerSeries.multiLog ℂ k).subst (oneSubExpNeg ℂ)))
      0 R := by
  have hsum_c : Summable fun n : ℕ ↦
      |(MultiLogarithm.multiLogCoeff k n : ℝ)| * (Real.exp (R : ℝ) - 1) ^ n := by
    simpa using summable_abs_multiLogCoeff_add_mul_pow k 0 hr0 hr1
  have hfps := hasFPowerSeriesOnBall_subst_oneSubExpNeg_of_summable
    (MultiLogarithm.multiLogCoeff k) hR0 hsum_c
  have hmk : (PowerSeries.mk fun n ↦ (MultiLogarithm.multiLogCoeff k n : ℂ)) =
      PowerSeries.multiLog ℂ k := by
    ext n
    simp [PowerSeries.coeff_multiLog, eq_ratCast]
  rw [hmk] at hfps
  refine hfps.congr fun z hz ↦ ?_
  have hzR : ‖z‖ < (R : ℝ) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] at hz
    exact_mod_cast hz
  have hRlog : (R : ℝ) < Real.log 2 := by
    have hexp2 : Real.exp (R : ℝ) < 2 := by linarith
    calc
      (R : ℝ) = Real.log (Real.exp (R : ℝ)) := (Real.log_exp (R : ℝ)).symm
      _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hexp2
  exact (hasSum_multiLogC k (norm_one_sub_exp_neg_lt_one (hzR.trans hRlog))).tsum_eq

/-- Convergent complex exponential generating series for multi-Lah numbers on
$\lVert t \rVert < \log 2$:
$\sum_{n=0}^{\infty} L^{(k)}(n, |k|) \frac{t^n}{n!} =
  \frac{\mathrm{Li}_k(1 - e^{-t})}{(1 - t)^{|k|}}$. -/
theorem hasSum_multiLah_div_factorial_complex (k : List ℤ) {t : ℂ} (ht : ‖t‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦ (multiLah k n : ℂ) * t ^ n / (n.factorial : ℂ))
      (multiLogC k (1 - Complex.exp (-t)) / (1 - t) ^ k.length) := by
  cases k with
  | nil =>
    simp only [List.length_nil, pow_zero, div_one, multiLogC_nil]
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ ?_
    cases n <;> simp
  | cons a rest =>
    have hlog1 : Real.log 2 < 1 := by
      have h := Real.log_lt_sub_one_of_pos two_pos (by norm_num)
      linarith
    have ht1 : ‖t‖ < 1 := ht.trans hlog1
    have ht_eball : t ∈ Metric.eball (0 : ℂ) 1 := by
      simpa using mem_eball_zero_of_norm_lt (R := 1) ht1
    have hfps_inv := Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero rest.length
    have h_inv_sum :
        HasSum (fun n : ℕ ↦ (Nat.choose (rest.length + n) rest.length : ℂ) * t ^ n)
          (1 / (1 - t) ^ (rest.length + 1)) := by
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, mul_comm] using
        hfps_inv.hasSum ht_eball
    have h_inv_norm :
        Summable fun n : ℕ ↦ ‖(Nat.choose (rest.length + n) rest.length : ℂ) * t ^ n‖ := by
      have hrad : t ∈ Metric.eball (0 : ℂ)
          (FormalMultilinearSeries.ofScalars ℂ (𝕜 := ℂ)
            fun n ↦ (Nat.choose (rest.length + n) rest.length : ℂ)).radius :=
        Metric.eball_subset_eball hfps_inv.r_le ht_eball
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
        FormalMultilinearSeries.summable_norm_apply _ hrad
    obtain ⟨R, hR0, htR, _, hexp0, hexp1⟩ := exists_radius_between_norm_and_log_two ht
    have hfps_log := hasFPowerSeriesOnBall_subst_oneSubExpNeg_multiLog (a :: rest) hR0 hexp0 hexp1
    set c : ℕ → ℂ := fun m ↦
      PowerSeries.coeff m ((PowerSeries.multiLog ℂ (a :: rest)).subst (oneSubExpNeg ℂ))
    have h_log_sum :
        HasSum (fun m : ℕ ↦ c m * t ^ m) (multiLogC (a :: rest) (1 - Complex.exp (-t))) := by
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, mul_comm] using
        hfps_log.hasSum (mem_eball_zero_of_norm_lt htR)
    have h_log_norm : Summable fun m : ℕ ↦ ‖c m * t ^ m‖ := by
      have hrad : t ∈ Metric.eball (0 : ℂ) (FormalMultilinearSeries.ofScalars ℂ c).radius :=
        Metric.eball_subset_eball hfps_log.r_le (mem_eball_zero_of_norm_lt htR)
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
        FormalMultilinearSeries.summable_norm_apply _ hrad
    have hprod := hasSum_sum_range_mul_of_summable_norm h_inv_norm h_log_norm
    rw [h_inv_sum.tsum_eq, h_log_sum.tsum_eq, one_div_mul_eq_div] at hprod
    rw [List.length_cons]
    refine hprod.congr_fun fun n ↦ ?_
    have hterm_eq :
        (∑ i ∈ Finset.range (n + 1),
          ((Nat.choose (rest.length + i) rest.length : ℂ) * t ^ i) *
            (c (n - i) * t ^ (n - i))) =
          (∑ i ∈ Finset.range (n + 1),
            PowerSeries.coeff i (PowerSeries.invOneSubPow ℂ (a :: rest).length).val *
              c (n - i)) * t ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [List.length_cons, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
        PowerSeries.coeff_mk]
      calc ((Nat.choose (rest.length + i) rest.length : ℂ) * t ^ i) * (c (n - i) * t ^ (n - i))
          = ((Nat.choose (rest.length + i) rest.length : ℂ) * c (n - i)) *
              (t ^ i * t ^ (n - i)) := by ring
        _ = ((Nat.choose (rest.length + i) rest.length : ℂ) * c (n - i)) * t ^ n := by
            rw [← pow_add, Nat.add_sub_cancel' hin]
    have hmul_coeff :
        (∑ i ∈ Finset.range (n + 1),
          PowerSeries.coeff i (PowerSeries.invOneSubPow ℂ (a :: rest).length).val * c (n - i)) =
          PowerSeries.coeff n (multiLahSeries ℂ (a :: rest)) := by
      rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦
          PowerSeries.coeff i (PowerSeries.invOneSubPow ℂ (a :: rest).length).val * c j),
        ← PowerSeries.coeff_mul, multiLahSeries_def]
    rw [hterm_eq, hmul_coeff, coeff_multiLahSeries, eq_ratCast]
    push_cast
    ring

/-- Shifted-index complex exponential generating series for multi-Lah numbers on
$\lVert t \rVert < \log 2$:
$\sum_{n=0}^{\infty} L^{(k)}(n + |k|, |k|) \frac{t^{n + |k|}}{(n + |k|)!} =
  \frac{\mathrm{Li}_k(1 - e^{-t})}{(1 - t)^{|k|}}$. -/
theorem hasSum_multiLah_div_factorial_add_complex (k : List ℤ) {t : ℂ} (ht : ‖t‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦
        (multiLah k (n + k.length) : ℂ) * t ^ (n + k.length) / ((n + k.length).factorial : ℂ))
      (multiLogC k (1 - Complex.exp (-t)) / (1 - t) ^ k.length) :=
  hasSum_add_of_zero_lt (hasSum_multiLah_div_factorial_complex k ht) fun i hi ↦ by
    simp [multiLah_eq_zero_of_lt hi]

/-- Convergent real exponential generating series for multi-Lah numbers on
$(-\log 2, \log 2)$:
$\sum_{n=0}^{\infty} L^{(k)}(n, |k|) \frac{t^n}{n!} =
  \frac{\mathrm{Li}_k(1 - e^{-t})}{(1 - t)^{|k|}}$. -/
theorem hasSum_multiLah_div_factorial_real (k : List ℤ) {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (multiLah k n : ℝ) * t ^ n / (n.factorial : ℝ))
      (multiLogR k (1 - Real.exp (-t)) / (1 - t) ^ k.length) :=
  real_hasSum_div_factorial_of_complex
    (hasSum_multiLah_div_factorial_complex k (by simpa using ht : ‖(t : ℂ)‖ < Real.log 2))
    (by
      have hw : 1 - Complex.exp (-(t : ℂ)) = ((1 - Real.exp (-t) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hw, ← ofReal_multiLogR]; push_cast; rfl)

/-- Shifted-index real exponential generating series for multi-Lah numbers on
$(-\log 2, \log 2)$:
$\sum_{n=0}^{\infty} L^{(k)}(n + |k|, |k|) \frac{t^{n + |k|}}{(n + |k|)!} =
  \frac{\mathrm{Li}_k(1 - e^{-t})}{(1 - t)^{|k|}}$. -/
theorem hasSum_multiLah_div_factorial_add_real (k : List ℤ) {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum (fun n : ℕ ↦
        (multiLah k (n + k.length) : ℝ) * t ^ (n + k.length) / ((n + k.length).factorial : ℝ))
      (multiLogR k (1 - Real.exp (-t)) / (1 - t) ^ k.length) :=
  hasSum_add_of_zero_lt (hasSum_multiLah_div_factorial_real k ht) fun i hi ↦ by
    simp [multiLah_eq_zero_of_lt hi]

/-- Concrete witness on $\mathbb{Q}$ verifying nontriviality of `PowerSeries ℚ` and exact
multi-Lah evaluations $L^{(1,1)}(3, 2) = 6$, $L^{(1)}(2, 1) = 2$, and
$L^{\varnothing}(0, 0) = 1$. -/
theorem exists_multiLah_witness :
    Nontrivial (PowerSeries ℚ) ∧
      multiLah [1, 1] 3 = 6 ∧
      multiLah [1] 2 = 2 ∧
      multiLah [] 0 = 1 := by
  refine ⟨inferInstance, ?_, ?_, by simp⟩
  · rw [show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl, multiLah_replicate_one]
    rw [show Nat.lahNumber 3 2 = 6 by decide]; norm_num
  · rw [show ([1] : List ℤ) = List.replicate 1 1 from rfl, multiLah_replicate_one]
    rw [show Nat.lahNumber 2 1 = 2 by decide]; norm_num

end Papers.arxiv_2106_10917
