module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Knutsen, "Daubechies' time-frequency
   localization operator on Cantor type sets II", arXiv:2104.10976v1,
   https://arxiv.org/abs/2104.10976v1, DOI: https://doi.org/10.1016/j.jfa.2022.109412. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2104_10976.GammaDensity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dyadic Product Asymptotics and Gamma Tail Bounds

This module formalizes the real-analytic core behind the canonical first-eigenvalue asymptotics
and the exponential decay of upper Gamma tail integrals for Helge Knutsen, "Daubechies'
time-frequency localization operator on Cantor type sets II" (`arXiv:2104.10976`), entirely
under standard Lean axioms:

1. Linear-spline bounds for $\psi_k(y) = \ln(\sum_{i=0}^{k-1} y^i) - y \ln k$, uniform bounds
   on the geometric-scale series $\sum_{j \ge 1} \psi_k(y^{M^{-j}})$ and on
   $\sum_{j=1}^n e^{-x/M^j} - (n - \frac{\ln(x+1)}{\ln M})$, and the resulting two-sided product
   asymptotics on $[0, M^n]$.
2. Stirling-based exponential upper bounds for the upper Gamma tail integral
   $\int_{(1+\varepsilon)k}^\infty f_k(r)\,dr$ and its convergence to zero as $k \to \infty$.
-/

open MeasureTheory Filter Topology

namespace Papers.arxiv_2104_10976

public section

/-! ### 1. Auxiliary Function and Geometric-Scale Tail Bounds -/

/-- Auxiliary function `ψ_k(y) = log (∑ i < k, y ^ i) - y * log k` comparing the log-geometric sum
with its linear interpolation on `[0, 1]`. -/
noncomputable def psiAux (k : ℕ) (y : ℝ) : ℝ :=
  Real.log (∑ i ∈ Finset.range k, y ^ i) - y * Real.log (k : ℝ)

theorem psiAux_def :
    psiAux = fun (k : ℕ) (y : ℝ) ↦
      Real.log (∑ i ∈ Finset.range k, y ^ i) - y * Real.log (k : ℝ) := by rfl

@[simp]
theorem psiAux_apply (k : ℕ) (y : ℝ) :
    psiAux k y = Real.log (∑ i ∈ Finset.range k, y ^ i) - y * Real.log (k : ℝ) := by rfl

theorem psiAux_zero {k : ℕ} (hk : 0 < k) : psiAux k 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [psiAux_apply, Finset.sum_range_succ']

theorem psiAux_one (k : ℕ) : psiAux k 1 = 0 := by
  simp [psiAux_apply]

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ j ∈ Finset.range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), Finset.sum_range_succ, ih]

private lemma one_le_geomSum {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ ∑ i ∈ Finset.range k, y ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Finset.sum_range_succ', pow_zero]
  linarith [Finset.sum_nonneg (s := Finset.range m) fun i _ ↦ pow_nonneg hy (i + 1)]

private lemma hasDerivAt_psiAux {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (psiAux k)
      ((∑ i ∈ Finset.range k, (i : ℝ) * y ^ (i - 1)) / (∑ i ∈ Finset.range k, y ^ i) -
        Real.log (k : ℝ)) y := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i ∈ Finset.range k, t ^ i)
      (∑ i ∈ Finset.range k, (i : ℝ) * y ^ (i - 1)) y := by
    simpa using HasDerivAt.fun_sum (u := Finset.range k) fun i _ ↦ hasDerivAt_pow i y
  have hpos : (∑ i ∈ Finset.range k, y ^ i) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_geomSum hk hy))
  have hlin : HasDerivAt (fun t : ℝ ↦ t * Real.log (k : ℝ)) (Real.log (k : ℝ)) y := by
    simpa using (hasDerivAt_id y).mul_const (Real.log (k : ℝ))
  rw [psiAux_def]
  exact (hsum.log hpos).sub hlin

private lemma abs_deriv_psiAux_le {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ i ∈ Finset.range k, (i : ℝ) * y ^ (i - 1)) / (∑ i ∈ Finset.range k, y ^ i) -
        Real.log (k : ℝ)| ≤ (k : ℝ) ^ 2 + Real.log (k : ℝ) := by
  have hden : 1 ≤ ∑ i ∈ Finset.range k, y ^ i := one_le_geomSum hk hy.1
  have hnum_nn : 0 ≤ ∑ i ∈ Finset.range k, (i : ℝ) * y ^ (i - 1) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg i) (pow_nonneg hy.1 _)
  have hnum_le : ∑ i ∈ Finset.range k, (i : ℝ) * y ^ (i - 1) ≤ (k : ℝ) ^ 2 := by
    calc ∑ i ∈ Finset.range k, (i : ℝ) * y ^ (i - 1)
        ≤ ∑ _i ∈ Finset.range k, (k : ℝ) := Finset.sum_le_sum fun i hi ↦ by
          have hik : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
          nlinarith [pow_le_one₀ hy.1 hy.2 (n := i - 1), Nat.cast_nonneg (α := ℝ) i]
      _ = (k : ℝ) ^ 2 := by simp [sq]
  have hq_nn : 0 ≤ (∑ i ∈ Finset.range k, (i : ℝ) * y ^ (i - 1)) /
      (∑ i ∈ Finset.range k, y ^ i) := div_nonneg hnum_nn (by linarith)
  have hq_le : (∑ i ∈ Finset.range k, (i : ℝ) * y ^ (i - 1)) /
      (∑ i ∈ Finset.range k, y ^ i) ≤ (k : ℝ) ^ 2 :=
    (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  rw [abs_le]
  constructor <;> linarith

/-- Linear-spline bound `|ψ_k(y)| ≤ (k^2 + log k) * min y (1 - y)` for `y ∈ [0, 1]`. -/
theorem abs_psiAux_le_mul_min {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |psiAux k y| ≤ ((k : ℝ) ^ 2 + Real.log (k : ℝ)) * min y (1 - y) := by
  set C : ℝ := (k : ℝ) ^ 2 + Real.log (k : ℝ)
  have hC : 0 ≤ C := add_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast hk))
  have hlip : ∀ a b, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      |psiAux k b - psiAux k a| ≤ C * |b - a| := fun a b ha hb ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := psiAux k)
      (f' := fun t ↦ (∑ i ∈ Finset.range k, (i : ℝ) * t ^ (i - 1)) /
        (∑ i ∈ Finset.range k, t ^ i) - Real.log (k : ℝ))
      (s := Set.Icc (0 : ℝ) 1) (C := C)
      (fun t ht ↦ (hasDerivAt_psiAux hk ht.1).hasDerivWithinAt)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using abs_deriv_psiAux_le hk ht)
      (convex_Icc 0 1) ha hb
  have h1 : |psiAux k y| ≤ C * y := by
    have := hlip 0 y ⟨le_rfl, zero_le_one⟩ hy
    rwa [psiAux_zero hk, sub_zero, sub_zero, abs_of_nonneg hy.1] at this
  have h2 : |psiAux k y| ≤ C * (1 - y) := by
    have := hlip y 1 hy ⟨zero_le_one, le_rfl⟩
    rwa [psiAux_one k, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hy.2)] at this
  rw [mul_min_of_nonneg _ _ hC]
  exact le_min h1 h2

private lemma sum_range_inv_pow_le {M : ℕ} (hM : 1 < M) (m : ℕ) :
    ∑ r ∈ Finset.range m, ((M : ℝ)⁻¹) ^ r ≤ (M : ℝ) / ((M : ℝ) - 1) := by
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < (M : ℝ) := by linarith
  have hinv_lt : (M : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM1
  rw [geom_sum_eq (ne_of_lt hinv_lt)]
  have heq : ((M : ℝ)⁻¹ ^ m - 1) / ((M : ℝ)⁻¹ - 1) = (1 - (M : ℝ)⁻¹ ^ m) / (1 - (M : ℝ)⁻¹) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [heq]
  have hle : (1 - (M : ℝ)⁻¹ ^ m) / (1 - (M : ℝ)⁻¹) ≤ 1 / (1 - (M : ℝ)⁻¹) :=
    div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg (inv_nonneg.mpr hM0.le) m))
      (sub_pos.mpr hinv_lt).le
  refine hle.trans_eq ?_
  have hMsub : (M : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hM1)
  field_simp [hM0.ne', hMsub]

private lemma exp_neg_le_inv {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ t⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ ht (by linarith [Real.add_one_le_exp t])

private lemma one_sub_exp_neg_le (t : ℝ) : 1 - Real.exp (-t) ≤ t := by
  linarith [Real.add_one_le_exp (-t)]

private lemma exists_pow_le_lt_pow_succ {M : ℕ} (hM : 1 < M) {u : ℝ} (hu : 1 ≤ u) :
    ∃ m : ℕ, (M : ℝ) ^ m ≤ u ∧ u < (M : ℝ) ^ (m + 1) := by
  classical
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hex : ∃ k : ℕ, u < (M : ℝ) ^ (k + 1) := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt hM1
    obtain ⟨K, hK⟩ := (Filter.tendsto_atTop.mp ht (u + 1)).exists
    have hpow : (M : ℝ) ^ K ≤ (M : ℝ) ^ (K + 1) := pow_le_pow_right₀ hM1.le (Nat.le_succ K)
    exact ⟨K, by linarith⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => simpa using hu
  | succ m' => exact le_of_not_gt (Nat.find_min hex (by omega))

private lemma sum_range_exp_neg_div_le {M : ℕ} (hM : 1 < M) {u : ℝ} {m : ℕ}
    (hmu : (M : ℝ) ^ m ≤ u) :
    ∑ j ∈ Finset.range m, Real.exp (-u / (M : ℝ) ^ (j + 1)) ≤ (M : ℝ) / ((M : ℝ) - 1) := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hM)
  have hterm : ∀ j ∈ Finset.range m,
      Real.exp (-u / (M : ℝ) ^ (j + 1)) ≤ ((M : ℝ)⁻¹) ^ (m - 1 - j) := fun j hj ↦ by
    have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
    have hpow : (M : ℝ) ^ (m - 1 - j) * (M : ℝ) ^ (j + 1) = (M : ℝ) ^ m := by
      rw [← pow_add]; congr 1; omega
    have hdiv : (M : ℝ) ^ (m - 1 - j) ≤ u / (M : ℝ) ^ (j + 1) := by
      rw [le_div_iff₀ (pow_pos hM0 _), hpow]; exact hmu
    calc Real.exp (-u / (M : ℝ) ^ (j + 1))
        = Real.exp (-(u / (M : ℝ) ^ (j + 1))) := by ring_nf
      _ ≤ Real.exp (-((M : ℝ) ^ (m - 1 - j))) := Real.exp_le_exp.mpr (neg_le_neg hdiv)
      _ ≤ ((M : ℝ) ^ (m - 1 - j))⁻¹ := exp_neg_le_inv (pow_pos hM0 _)
      _ = ((M : ℝ)⁻¹) ^ (m - 1 - j) := by rw [inv_pow]
  calc ∑ j ∈ Finset.range m, Real.exp (-u / (M : ℝ) ^ (j + 1))
      ≤ ∑ j ∈ Finset.range m, ((M : ℝ)⁻¹) ^ (m - 1 - j) := Finset.sum_le_sum hterm
    _ = ∑ r ∈ Finset.range m, ((M : ℝ)⁻¹) ^ r :=
        Finset.sum_range_reflect (fun r ↦ ((M : ℝ)⁻¹) ^ r) m
    _ ≤ (M : ℝ) / ((M : ℝ) - 1) := sum_range_inv_pow_le hM m

private lemma sum_Ico_one_sub_exp_le {M : ℕ} (hM : 1 < M) {u : ℝ} {m n : ℕ}
    (hum : u ≤ (M : ℝ) ^ (m + 1)) :
    ∑ j ∈ Finset.Ico m n, (1 - Real.exp (-u / (M : ℝ) ^ (j + 1))) ≤ (M : ℝ) / ((M : ℝ) - 1) := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hM)
  rcases le_or_gt m n with hmn | hnm
  · have hterm : ∀ j ∈ Finset.Ico m n,
        1 - Real.exp (-u / (M : ℝ) ^ (j + 1)) ≤ ((M : ℝ)⁻¹) ^ (j - m) := fun j hj ↦ by
      have hmj : m ≤ j := (Finset.mem_Ico.mp hj).1
      have hpow : (M : ℝ) ^ (j + 1) = (M : ℝ) ^ (m + 1) * (M : ℝ) ^ (j - m) := by
        rw [← pow_add]; congr 1; omega
      calc 1 - Real.exp (-u / (M : ℝ) ^ (j + 1))
          = 1 - Real.exp (-(u / (M : ℝ) ^ (j + 1))) := by ring_nf
        _ ≤ u / (M : ℝ) ^ (j + 1) := one_sub_exp_neg_le _
        _ ≤ (M : ℝ) ^ (m + 1) / (M : ℝ) ^ (j + 1) :=
            div_le_div_of_nonneg_right hum (pow_nonneg hM0.le _)
        _ = ((M : ℝ)⁻¹) ^ (j - m) := by
            rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero _ hM0.ne'), one_div, inv_pow]
    calc ∑ j ∈ Finset.Ico m n, (1 - Real.exp (-u / (M : ℝ) ^ (j + 1)))
        ≤ ∑ j ∈ Finset.Ico m n, ((M : ℝ)⁻¹) ^ (j - m) := Finset.sum_le_sum hterm
      _ = ∑ s ∈ Finset.range (n - m), ((M : ℝ)⁻¹) ^ s := by
          rw [Finset.sum_Ico_eq_sum_range]
          exact Finset.sum_congr rfl fun s _ ↦ by simp
      _ ≤ (M : ℝ) / ((M : ℝ) - 1) := sum_range_inv_pow_le hM (n - m)
  · rw [Finset.Ico_eq_empty_of_le hnm.le, Finset.sum_empty]
    have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    exact div_nonneg (by linarith) (by linarith)

private lemma sum_range_min_exp_le {M : ℕ} (hM : 1 < M) (u : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N,
        min (Real.exp (-u / (M : ℝ) ^ (j + 1))) (1 - Real.exp (-u / (M : ℝ) ^ (j + 1))) ≤
      2 * ((M : ℝ) / ((M : ℝ) - 1)) := by
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hC_nn : 0 ≤ (M : ℝ) / ((M : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [← Nat.Ico_zero_eq_range]
    have h1 := Finset.sum_le_sum (s := Finset.Ico 0 N) fun j _ ↦
      min_le_right (Real.exp (-u / (M : ℝ) ^ (j + 1))) (1 - Real.exp (-u / (M : ℝ) ^ (j + 1)))
    have h2 := sum_Ico_one_sub_exp_le hM (m := 0) (n := N) (by simpa using hu1.trans hM1.le)
    linarith
  · obtain ⟨m, hmu, hum⟩ := exists_pow_le_lt_pow_succ hM hu1.le
    rcases le_or_gt N m with hNm | hmN
    · have h1 := (Finset.sum_le_sum (s := Finset.range N) fun j _ ↦
        min_le_left (Real.exp (-u / (M : ℝ) ^ (j + 1))) (1 - Real.exp (-u / (M : ℝ) ^ (j + 1))))
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNm)
        (f := fun j ↦ Real.exp (-u / (M : ℝ) ^ (j + 1))) fun _ _ _ ↦ (Real.exp_pos _).le
      linarith [sum_range_exp_neg_div_le hM hmu]
    · rw [← Finset.sum_range_add_sum_Ico _ hmN.le]
      have h1 := (Finset.sum_le_sum (s := Finset.range m) fun j _ ↦
        min_le_left (Real.exp (-u / (M : ℝ) ^ (j + 1)))
          (1 - Real.exp (-u / (M : ℝ) ^ (j + 1)))).trans (sum_range_exp_neg_div_le hM hmu)
      have h2 := (Finset.sum_le_sum (s := Finset.Ico m N) fun j _ ↦
        min_le_right (Real.exp (-u / (M : ℝ) ^ (j + 1)))
          (1 - Real.exp (-u / (M : ℝ) ^ (j + 1)))).trans (sum_Ico_one_sub_exp_le hM hum.le)
      linarith

private lemma psiAux_const_pos {M k : ℕ} (hM : 1 < M) (hk : 0 < k) :
    0 < ((k : ℝ) ^ 2 + Real.log (k : ℝ)) * (2 * ((M : ℝ) / ((M : ℝ) - 1))) := by
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : 0 < (k : ℝ) ^ 2 + Real.log (k : ℝ) := by
    linarith [sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hk1), Real.log_nonneg hk1]
  exact mul_pos h1 (mul_pos zero_lt_two (div_pos (by linarith) (by linarith)))

private lemma sum_range_abs_psiAux_le {M k : ℕ} (hM : 1 < M) (hk : 0 < k)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, |psiAux k (y ^ ((M : ℝ) ^ (-((j + 1 : ℕ) : ℝ))))| ≤
      ((k : ℝ) ^ 2 + Real.log (k : ℝ)) * (2 * ((M : ℝ) / ((M : ℝ) - 1))) := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hM)
  have hC : 0 ≤ (k : ℝ) ^ 2 + Real.log (k : ℝ) :=
    add_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast hk))
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have hzero : ∀ j : ℕ, |psiAux k ((0 : ℝ) ^ ((M : ℝ) ^ (-((j + 1 : ℕ) : ℝ))))| = 0 := fun j ↦ by
      rw [Real.zero_rpow (Real.rpow_pos_of_pos hM0 _).ne', psiAux_zero hk, abs_zero]
    simp only [hzero, Finset.sum_const_zero]
    exact (psiAux_const_pos hM hk).le
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · simp only [Real.one_rpow, psiAux_one, abs_zero, Finset.sum_const_zero]
      exact (psiAux_const_pos hM hk).le
    · have hexp : ∀ j : ℕ, y ^ ((M : ℝ) ^ (-((j + 1 : ℕ) : ℝ))) =
          Real.exp (-(-Real.log y) / (M : ℝ) ^ (j + 1)) := fun j ↦ by
        rw [Real.rpow_neg hM0.le, Real.rpow_natCast, Real.rpow_def_of_pos hy0]; ring_nf
      have hterm : ∀ j ∈ Finset.range N,
          |psiAux k (y ^ ((M : ℝ) ^ (-((j + 1 : ℕ) : ℝ))))| ≤
            ((k : ℝ) ^ 2 + Real.log (k : ℝ)) *
              min (Real.exp (-(-Real.log y) / (M : ℝ) ^ (j + 1)))
                (1 - Real.exp (-(-Real.log y) / (M : ℝ) ^ (j + 1))) := fun j _ ↦ by
        have hmem : y ^ ((M : ℝ) ^ (-((j + 1 : ℕ) : ℝ))) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨Real.rpow_nonneg hy0.le _,
            Real.rpow_le_one hy0.le hy1.le (Real.rpow_nonneg hM0.le _)⟩
        exact (abs_psiAux_le_mul_min hk hmem).trans_eq (by rw [hexp j])
      exact (Finset.sum_le_sum hterm).trans <| by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_range_min_exp_le hM (-Real.log y) N) hC

/-- Uniform bound on the finite geometric-scale sum of `psiAux` over `[0, 1]`. -/
theorem exists_psiAux_sum_Icc_bounds {M k : ℕ} (hM : 1 < M) (hk : 0 < k) :
    ∃ β : ℝ, 0 < β ∧ ∀ (n : ℕ) {y : ℝ}, y ∈ Set.Icc (0 : ℝ) 1 →
      -β ≤ (∑ j ∈ Finset.Icc 1 n, psiAux k (y ^ ((M : ℝ) ^ (-(j : ℤ))))) ∧
        (∑ j ∈ Finset.Icc 1 n, psiAux k (y ^ ((M : ℝ) ^ (-(j : ℤ))))) ≤ β := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hM).le
  refine ⟨_, psiAux_const_pos hM hk, fun n {y} hy ↦ ?_⟩
  have heq : ∑ j ∈ Finset.Icc 1 n, psiAux k (y ^ ((M : ℝ) ^ (-(j : ℤ)))) =
      ∑ j ∈ Finset.range n, psiAux k (y ^ ((M : ℝ) ^ (-((j + 1 : ℕ) : ℝ)))) := by
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    rw [zpow_neg, zpow_natCast, Real.rpow_neg hM0, Real.rpow_natCast]
  rw [heq, ← abs_le]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_range_abs_psiAux_le hM hk hy n)

/-- Summability and uniform bound on the infinite geometric-scale series of `psiAux` over `[0, 1]`.
-/
theorem exists_psiAux_tsum_bounds {M k : ℕ} (hM : 1 < M) (hk : 0 < k) :
    ∃ β : ℝ, 0 < β ∧ ∀ {y : ℝ}, y ∈ Set.Icc (0 : ℝ) 1 →
      Summable (fun j : ℕ ↦ psiAux k (y ^ ((M : ℝ) ^ (-((j + 1 : ℕ) : ℝ))))) ∧
        -β ≤ (∑' j : ℕ, psiAux k (y ^ ((M : ℝ) ^ (-((j + 1 : ℕ) : ℝ))))) ∧
        (∑' j : ℕ, psiAux k (y ^ ((M : ℝ) ^ (-((j + 1 : ℕ) : ℝ))))) ≤ β := by
  refine ⟨_, psiAux_const_pos hM hk, fun {y} hy ↦ ?_⟩
  have habs_sum : Summable (fun j : ℕ ↦ |psiAux k (y ^ ((M : ℝ) ^ (-((j + 1 : ℕ) : ℝ))))|) :=
    summable_of_sum_range_le (fun _ ↦ abs_nonneg _) (sum_range_abs_psiAux_le hM hk hy)
  have hnorm_sum : Summable (fun j : ℕ ↦ ‖psiAux k (y ^ ((M : ℝ) ^ (-((j + 1 : ℕ) : ℝ))))‖) := by
    simpa only [Real.norm_eq_abs] using habs_sum
  have habs_le : |∑' j : ℕ, psiAux k (y ^ ((M : ℝ) ^ (-((j + 1 : ℕ) : ℝ))))| ≤
      ((k : ℝ) ^ 2 + Real.log (k : ℝ)) * (2 * ((M : ℝ) / ((M : ℝ) - 1))) := by
    have h1 : |∑' j : ℕ, psiAux k (y ^ ((M : ℝ) ^ (-((j + 1 : ℕ) : ℝ))))| ≤
        ∑' j : ℕ, |psiAux k (y ^ ((M : ℝ) ^ (-((j + 1 : ℕ) : ℝ))))| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
    exact h1.trans (Real.tsum_le_of_sum_range_le (fun _ ↦ abs_nonneg _)
      (sum_range_abs_psiAux_le hM hk hy))
  exact ⟨habs_sum.of_abs, (abs_le.mp habs_le).1, (abs_le.mp habs_le).2⟩

/-- Uniform bound on the difference between `∑_{j=1}^n exp (-x / M^j)` and
`n - log (x + 1) / log M` for `x ∈ [0, M^n]`. -/
theorem exists_exp_sum_log_bounds {M : ℕ} (hM : 1 < M) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Icc (0 : ℝ) ((M : ℝ) ^ n) →
      -γ ≤ (∑ j ∈ Finset.Icc 1 n, Real.exp (-x / (M : ℝ) ^ j)) -
            ((n : ℝ) - Real.log (x + 1) / Real.log (M : ℝ)) ∧
        (∑ j ∈ Finset.Icc 1 n, Real.exp (-x / (M : ℝ) ^ j)) -
            ((n : ℝ) - Real.log (x + 1) / Real.log (M : ℝ)) ≤ γ := by
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  set C : ℝ := (M : ℝ) / ((M : ℝ) - 1)
  have hC : 0 < C := div_pos hM0 (by linarith)
  refine ⟨C + 2, by linarith, fun n {x} hx ↦ ?_⟩
  rw [sum_Icc_one_eq_sum_range, ← abs_le]
  have hterm_nn : ∀ j : ℕ, 0 ≤ 1 - Real.exp (-x / (M : ℝ) ^ (j + 1)) := fun j ↦
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.1) (pow_nonneg hM0.le _)))
  rcases le_or_gt x 1 with hx1 | hx1
  · have hSn : (n : ℝ) - ∑ j ∈ Finset.range n, Real.exp (-x / (M : ℝ) ^ (j + 1)) =
        ∑ j ∈ Finset.range n, (1 - Real.exp (-x / (M : ℝ) ^ (j + 1))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hnn : 0 ≤ ∑ j ∈ Finset.range n, (1 - Real.exp (-x / (M : ℝ) ^ (j + 1))) :=
      Finset.sum_nonneg fun j _ ↦ hterm_nn j
    have hle : ∑ j ∈ Finset.range n, (1 - Real.exp (-x / (M : ℝ) ^ (j + 1))) ≤ C := by
      rw [← Nat.Ico_zero_eq_range]
      exact sum_Ico_one_sub_exp_le hM (m := 0) (by simpa using hx1.trans hM1.le)
    have hlog_nn : 0 ≤ Real.log (x + 1) / Real.log (M : ℝ) :=
      div_nonneg (Real.log_nonneg (by linarith [hx.1])) hlogM.le
    have hlog_le : Real.log (x + 1) / Real.log (M : ℝ) ≤ 1 :=
      (div_le_one hlogM).mpr (Real.log_le_log (by linarith [hx.1]) (by linarith))
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨m, hmx, hxm⟩ := exists_pow_le_lt_pow_succ hM hx1.le
    have hmn : m ≤ n := by
      by_contra hlt
      linarith [pow_lt_pow_right₀ hM1 (Nat.lt_of_not_ge hlt), hx.2]
    have hsplit := (Finset.sum_range_add_sum_Ico
      (f := fun j ↦ Real.exp (-x / (M : ℝ) ^ (j + 1))) hmn).symm
    have hS1_nn : 0 ≤ ∑ j ∈ Finset.range m, Real.exp (-x / (M : ℝ) ^ (j + 1)) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hS1_le : ∑ j ∈ Finset.range m, Real.exp (-x / (M : ℝ) ^ (j + 1)) ≤ C :=
      sum_range_exp_neg_div_le hM hmx
    have hS2_eq : ((n : ℝ) - (m : ℝ)) -
        ∑ j ∈ Finset.Ico m n, Real.exp (-x / (M : ℝ) ^ (j + 1)) =
        ∑ j ∈ Finset.Ico m n, (1 - Real.exp (-x / (M : ℝ) ^ (j + 1))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        Nat.cast_sub hmn]
    have hS2_nn : 0 ≤ ∑ j ∈ Finset.Ico m n, (1 - Real.exp (-x / (M : ℝ) ^ (j + 1))) :=
      Finset.sum_nonneg fun j _ ↦ hterm_nn j
    have hS2_le : ∑ j ∈ Finset.Ico m n, (1 - Real.exp (-x / (M : ℝ) ^ (j + 1))) ≤ C :=
      sum_Ico_one_sub_exp_le hM hxm.le
    have hlog_lo : (m : ℝ) ≤ Real.log (x + 1) / Real.log (M : ℝ) := by
      rw [le_div_iff₀ hlogM, ← Real.log_pow]
      exact Real.log_le_log (pow_pos hM0 m) (by linarith)
    have hlog_hi : Real.log (x + 1) / Real.log (M : ℝ) ≤ (m : ℝ) + 2 := by
      rw [div_le_iff₀ hlogM]
      have hx_ub : x + 1 ≤ (M : ℝ) ^ (m + 2) := by
        have h1 : x + 1 ≤ (M : ℝ) * (M : ℝ) ^ (m + 1) := by nlinarith
        exact h1.trans_eq (by ring)
      have hlog_ub := Real.log_le_log (by linarith [hx.1]) hx_ub
      rw [Real.log_pow] at hlog_ub
      push_cast at hlog_ub
      exact hlog_ub
    rw [hsplit, abs_le]; constructor <;> linarith

/-! ### 2. Combined Product Asymptotics on `[0, M^n]` -/

/-- Two-sided uniform asymptotics for the canonical finite geometric-sum product on `[0, M^n]`. -/
theorem canonical_first_eigenvalue_product_bounds {M k : ℕ} (hM : 1 < M) (hk : 0 < k) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Icc (0 : ℝ) ((M : ℝ) ^ n) →
      B⁻¹ ≤ (x + 1) ^ (Real.log (k : ℝ) / Real.log (M : ℝ)) * ((k : ℝ) ^ n)⁻¹ *
          (∏ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range k, Real.exp (-(i : ℝ) * x / (M : ℝ) ^ j)) ∧
        (x + 1) ^ (Real.log (k : ℝ) / Real.log (M : ℝ)) * ((k : ℝ) ^ n)⁻¹ *
          (∏ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range k, Real.exp (-(i : ℝ) * x / (M : ℝ) ^ j)) ≤
          B := by
  obtain ⟨β, hβ, hclaim1⟩ := exists_psiAux_sum_Icc_bounds hM hk
  obtain ⟨γ, hγ, hclaim2⟩ := exists_exp_sum_log_bounds hM
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  set L : ℝ := β + γ * Real.log (k : ℝ)
  refine ⟨Real.exp L, Real.one_le_exp (by nlinarith), fun n {x} hx ↦ ?_⟩
  set y : ℝ := Real.exp (-x)
  have hy : y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)⟩
  have h1 := hclaim1 n hy
  have h2 := hclaim2 n hx
  have hy_pow : ∀ j : ℕ, y ^ ((M : ℝ) ^ (-(j : ℤ))) = Real.exp (-x / (M : ℝ) ^ j) := fun j ↦ by
    rw [zpow_neg, zpow_natCast, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
  have hpsi_sum : ∑ j ∈ Finset.Icc 1 n, psiAux k (y ^ ((M : ℝ) ^ (-(j : ℤ)))) =
      (∑ j ∈ Finset.Icc 1 n,
        Real.log (∑ i ∈ Finset.range k, Real.exp (-(i : ℝ) * x / (M : ℝ) ^ j))) -
      (∑ j ∈ Finset.Icc 1 n, Real.exp (-x / (M : ℝ) ^ j)) * Real.log (k : ℝ) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [psiAux_apply, hy_pow j]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
  set T : ℝ :=
    (∑ j ∈ Finset.Icc 1 n,
      Real.log (∑ i ∈ Finset.range k, Real.exp (-(i : ℝ) * x / (M : ℝ) ^ j))) -
    ((n : ℝ) - Real.log (x + 1) / Real.log (M : ℝ)) * Real.log (k : ℝ)
  have hT_eq : T = (∑ j ∈ Finset.Icc 1 n, psiAux k (y ^ ((M : ℝ) ^ (-(j : ℤ))))) +
      ((∑ j ∈ Finset.Icc 1 n, Real.exp (-x / (M : ℝ) ^ j)) -
        ((n : ℝ) - Real.log (x + 1) / Real.log (M : ℝ))) * Real.log (k : ℝ) := by
    rw [hpsi_sum]; ring
  have hT_lo : -L ≤ T := by
    rw [hT_eq]; linarith [h1.1, mul_le_mul_of_nonneg_right h2.1 hlogk_nn]
  have hT_hi : T ≤ L := by
    rw [hT_eq]; linarith [h1.2, mul_le_mul_of_nonneg_right h2.2 hlogk_nn]
  have hexp_T : Real.exp T =
      (x + 1) ^ (Real.log (k : ℝ) / Real.log (M : ℝ)) * ((k : ℝ) ^ n)⁻¹ *
        ∏ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range k, Real.exp (-(i : ℝ) * x / (M : ℝ) ^ j) := by
    have hprod_eq : Real.exp (∑ j ∈ Finset.Icc 1 n,
        Real.log (∑ i ∈ Finset.range k, Real.exp (-(i : ℝ) * x / (M : ℝ) ^ j))) =
        ∏ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range k, Real.exp (-(i : ℝ) * x / (M : ℝ) ^ j) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun j _ ↦ Real.exp_log
        (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) (Finset.nonempty_range_iff.mpr hk.ne'))
    have hrpow : (x + 1) ^ (Real.log (k : ℝ) / Real.log (M : ℝ)) =
        Real.exp (Real.log (x + 1) / Real.log (M : ℝ) * Real.log (k : ℝ)) := by
      rw [Real.rpow_def_of_pos (by linarith [hx.1])]; congr 1; ring
    have hkn : ((k : ℝ) ^ n)⁻¹ = Real.exp (-((n : ℝ) * Real.log (k : ℝ))) := by
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hk_pos n)]
    have hsplitT : T =
        (Real.log (x + 1) / Real.log (M : ℝ) * Real.log (k : ℝ)) +
        (-((n : ℝ) * Real.log (k : ℝ))) +
        ∑ j ∈ Finset.Icc 1 n,
          Real.log (∑ i ∈ Finset.range k, Real.exp (-(i : ℝ) * x / (M : ℝ) ^ j)) := by
      simp only [T]; ring
    rw [hsplitT, Real.exp_add, Real.exp_add, hrpow, hkn, hprod_eq]
  rw [← hexp_T, ← Real.exp_neg]
  exact ⟨Real.exp_le_exp.mpr hT_lo, Real.exp_le_exp.mpr hT_hi⟩

/-- Two-sided uniform asymptotics for the ratio product form on `(0, M^n]`. -/
theorem canonical_first_eigenvalue_ratio_product_bounds {M k : ℕ} (hM : 1 < M) (hk : 0 < k) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Ioc (0 : ℝ) ((M : ℝ) ^ n) →
      B⁻¹ ≤ (x + 1) ^ (Real.log (k : ℝ) / Real.log (M : ℝ)) * ((k : ℝ) ^ n)⁻¹ *
          (∏ j ∈ Finset.Icc 1 n,
            (1 - Real.exp (-(k : ℝ) * x / (M : ℝ) ^ j)) /
              (1 - Real.exp (-x / (M : ℝ) ^ j))) ∧
        (x + 1) ^ (Real.log (k : ℝ) / Real.log (M : ℝ)) * ((k : ℝ) ^ n)⁻¹ *
          (∏ j ∈ Finset.Icc 1 n,
            (1 - Real.exp (-(k : ℝ) * x / (M : ℝ) ^ j)) /
              (1 - Real.exp (-x / (M : ℝ) ^ j))) ≤ B := by
  obtain ⟨B, hB, hbound⟩ := canonical_first_eigenvalue_product_bounds hM hk
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hM)
  refine ⟨B, hB, fun n {x} hx ↦ ?_⟩
  have hprod : ∏ j ∈ Finset.Icc 1 n,
      ((1 - Real.exp (-(k : ℝ) * x / (M : ℝ) ^ j)) / (1 - Real.exp (-x / (M : ℝ) ^ j))) =
      ∏ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range k, Real.exp (-(i : ℝ) * x / (M : ℝ) ^ j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    set r : ℝ := Real.exp (-x / (M : ℝ) ^ j)
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr hx.1) (pow_pos hM0 j))
    have hsum_r : ∑ i ∈ Finset.range k, Real.exp (-(i : ℝ) * x / (M : ℝ) ^ j) =
        ∑ i ∈ Finset.range k, r ^ i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
    have hrk : r ^ k = Real.exp (-(k : ℝ) * x / (M : ℝ) ^ j) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsum_r, geom_sum_eq (ne_of_lt hr_lt), ← hrk, ← neg_div_neg_eq]
    ring_nf
  rw [hprod]
  exact hbound n ⟨hx.1.le, hx.2⟩

/-! ### 3. Stirling Upper Bound and Decay of Upper Gamma Tail Integrals -/

/-- Exact closed-form evaluation of the upper Gamma tail integral over `[x, ∞)`. -/
theorem setIntegral_gammaDensity_Ici (k : ℕ) (x : ℝ) :
    ∫ r in Set.Ici x, gammaDensity k r =
      Real.exp (-x) * ∑ n ∈ Finset.range (k + 1), x ^ n / (n.factorial : ℝ) := by
  rw [integral_Ici_eq_integral_Ioi, setIntegral_gammaDensity_Ioi]

private lemma div_pow_mono_of_le_div_exp {A : ℝ} (hA : 0 < A) {n k : ℕ}
    (hn : 1 ≤ n) (hnk : n ≤ k) (hkA : (k : ℝ) ≤ A / Real.exp 1) :
    (A / (n : ℝ)) ^ n ≤ (A / (k : ℝ)) ^ k := by
  let φ : ℝ → ℝ := fun t ↦ t * (Real.log A - Real.log t)
  have hderiv : ∀ t ∈ Set.Ioo (1 : ℝ) (A / Real.exp 1),
      HasDerivAt φ (Real.log A - Real.log t - 1) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht.1)
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.log A - Real.log u) (-(t⁻¹)) t := by
      simpa using (hasDerivAt_const t (Real.log A)).fun_sub (Real.hasDerivAt_log ht0)
    refine ((hasDerivAt_id t).fun_mul h1).congr_deriv ?_
    simp only [id_eq, one_mul, mul_neg, mul_inv_cancel₀ ht0, sub_eq_add_neg]
  have hcont : ContinuousOn φ (Set.Icc (1 : ℝ) (A / Real.exp 1)) :=
    continuousOn_id.mul (continuousOn_const.sub
      (continuousOn_id.log fun t ht ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)))
  have hmono : MonotoneOn φ (Set.Icc (1 : ℝ) (A / Real.exp 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 (A / Real.exp 1)) hcont ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; rw [(hderiv t ht).deriv]
      have ht_pos : 0 < t := lt_trans zero_lt_one ht.1
      have hlog : Real.log t + 1 ≤ Real.log A := by
        rw [← Real.log_exp 1, ← Real.log_mul ht_pos.ne' (Real.exp_ne_zero 1)]
        exact Real.log_le_log (mul_pos ht_pos (Real.exp_pos 1))
          ((le_div_iff₀ (Real.exp_pos 1)).mp ht.2.le)
      linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hn.trans hnk
  have hlog_le : Real.log ((A / (n : ℝ)) ^ n) ≤ Real.log ((A / (k : ℝ)) ^ k) := by
    rw [Real.log_pow, Real.log_pow, Real.log_div hA.ne' hn_pos.ne', Real.log_div hA.ne' hk_pos.ne']
    exact hmono ⟨by exact_mod_cast hn, le_trans (by exact_mod_cast hnk) hkA⟩
      ⟨by exact_mod_cast hn.trans hnk, hkA⟩ (by exact_mod_cast hnk)
  exact (Real.log_le_log_iff (pow_pos (div_pos hA hn_pos) n)
    (pow_pos (div_pos hA hk_pos) k)).mp hlog_le

/-- Stirling-based exponential upper bound for the upper Gamma tail integral above `(1 + ε) * k`.
-/
theorem setIntegral_gammaDensity_tail_le_stirling {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    ∫ r in Set.Ioi ((1 + ε) * (k : ℝ)), gammaDensity k r ≤
      Real.exp (-(1 + ε) * (k : ℝ)) +
        (k : ℝ) / Real.sqrt (2 * Real.pi) * Real.exp (-(ε - Real.log (1 + ε)) * (k : ℝ)) := by
  set x : ℝ := (1 + ε) * (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1ε : 0 < 1 + ε := by linarith
  have hx_pos : 0 < x := mul_pos h1ε hk_pos
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
  rw [setIntegral_gammaDensity_Ioi, Finset.sum_range_succ', pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, add_comm,
    ← sum_Icc_one_eq_sum_range (fun n ↦ x ^ n / (n.factorial : ℝ)) k, mul_add, mul_one]
  have hterm : ∀ n ∈ Finset.Icc 1 k,
      x ^ n / (n.factorial : ℝ) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * ((1 + ε) * Real.exp 1) ^ k := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnk : n ≤ k := (Finset.mem_Icc.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hst : Real.sqrt (2 * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
        (pow_nonneg (div_nonneg hn_pos.le (Real.exp_pos 1).le) n)).trans
        (Stirling.le_factorial_stirling n)
    have hdiv : x ^ n / (n.factorial : ℝ) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp 1 / (n : ℝ)) ^ n := by
      refine (div_le_div_of_nonneg_left (pow_nonneg hx_pos.le n)
        (mul_pos hsqrt_pos (pow_pos (div_pos hn_pos (Real.exp_pos 1)) n)) hst).trans_eq ?_
      rw [div_pow, div_pow, mul_pow x (Real.exp 1) n]
      field_simp [hsqrt_pos.ne', (Real.exp_pos 1).ne', hn_pos.ne']
    have hmono : (x * Real.exp 1 / (n : ℝ)) ^ n ≤ ((1 + ε) * Real.exp 1) ^ k := by
      have h1 := div_pow_mono_of_le_div_exp (mul_pos hx_pos (Real.exp_pos 1)) hn1 hnk
        (by rw [mul_div_cancel_right₀ x (Real.exp_pos 1).ne']; simp only [x]; nlinarith)
      exact h1.trans_eq (by congr 1; simp only [x]; field_simp [hk_pos.ne'])
    exact hdiv.trans (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hsqrt_pos.le))
  have hsum_le : ∑ n ∈ Finset.Icc 1 k, x ^ n / (n.factorial : ℝ) ≤
      (k : ℝ) / Real.sqrt (2 * Real.pi) * ((1 + ε) * Real.exp 1) ^ k :=
    (Finset.sum_le_sum hterm).trans_eq <| by
      rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]; ring
  have hexp_comb : Real.exp (-x) * ((1 + ε) * Real.exp 1) ^ k =
      Real.exp (-(ε - Real.log (1 + ε)) * (k : ℝ)) := by
    have h1 : (1 + ε) ^ k = Real.exp ((k : ℝ) * Real.log (1 + ε)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos h1ε k)]
    rw [mul_pow, h1, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; simp only [x]; ring
  have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (-x)).le
  have hneg : -x = -(1 + ε) * (k : ℝ) := by simp only [x]; ring
  rw [← hneg]
  linarith [show Real.exp (-x) * ((k : ℝ) / Real.sqrt (2 * Real.pi) * ((1 + ε) * Real.exp 1) ^ k) =
    (k : ℝ) / Real.sqrt (2 * Real.pi) * Real.exp (-(ε - Real.log (1 + ε)) * (k : ℝ)) by
      rw [← hexp_comb]; ring]

/-- For every `ε > 0` and `δ > 0`, the upper Gamma tail integral over `((1 + ε) * k, ∞)` is
strictly smaller than `δ` for all sufficiently large positive integers `k`. -/
theorem lemma_insignificant_integral {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ k : ℕ, K ≤ k →
      ∫ r in Set.Ioi ((1 + ε) * (k : ℝ)), gammaDensity k r < δ := by
  have h1ε : 0 < 1 + ε := by linarith
  have hc : 0 < ε - Real.log (1 + ε) := by
    linarith [Real.log_lt_sub_one_of_pos h1ε (by linarith)]
  set c : ℝ := ε - Real.log (1 + ε)
  have ht1 : Tendsto (fun k : ℕ ↦ Real.exp (-(1 + ε) * (k : ℝ))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun k : ℕ ↦ -((1 + ε) * (k : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop h1ε)
    exact (Real.tendsto_exp_atBot.comp hneg).congr fun k ↦ by
      simp only [Function.comp_apply, neg_mul]
  have ht2 : Tendsto (fun k : ℕ ↦ (k : ℝ) / Real.sqrt (2 * Real.pi) *
      Real.exp (-c * (k : ℝ))) atTop (𝓝 0) := by
    have hck : Tendsto (fun k : ℕ ↦ c * (k : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
    have hscaled := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hck).const_mul
      ((c * Real.sqrt (2 * Real.pi))⁻¹)
    simp only [mul_zero] at hscaled
    exact hscaled.congr fun k ↦ by
      simp only [Function.comp_apply, pow_one, neg_mul]
      field_simp [hc.ne']
  have hsum : Tendsto (fun k : ℕ ↦ Real.exp (-(1 + ε) * (k : ℝ)) +
      (k : ℝ) / Real.sqrt (2 * Real.pi) * Real.exp (-c * (k : ℝ))) atTop (𝓝 0) := by
    simpa using ht1.add ht2
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hsum.eventually (gt_mem_nhds hδ))
  refine ⟨max K₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1), fun k hk ↦ ?_⟩
  exact lt_of_le_of_lt
    (setIntegral_gammaDensity_tail_le_stirling hε (le_trans (le_max_right K₀ 1) hk))
    (hK₀ k (le_trans (le_max_left K₀ 1) hk))

/-- Closed-interval form of `lemma_insignificant_integral` over `[(1 + ε) * k, ∞)`. -/
theorem lemma_insignificant_integral_Ici {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ k : ℕ, K ≤ k →
      ∫ r in Set.Ici ((1 + ε) * (k : ℝ)), gammaDensity k r < δ := by
  obtain ⟨K, hK, hbound⟩ := lemma_insignificant_integral hε hδ
  exact ⟨K, hK, fun k hk ↦ by rw [integral_Ici_eq_integral_Ioi]; exact hbound k hk⟩

end

end Papers.arxiv_2104_10976
