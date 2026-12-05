module

public import Papers.arxiv_2110_11643.Bernoulli

import PaperLib.Analysis.SpecialFunctions.LogGammaBernoulli
import PaperLib.Analysis.SpecialFunctions.LogGammaFourier
import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Fractional Moments for Monomials

This module formalizes Section 5 of Óscar Ciaurri, *Fractional moments* (`arXiv:2110.11643`),
evaluating the $\log\Gamma(x + 1)$ integrals against $x^n$, proving combinatorial factorial-ratio
summation identities, deriving closed-form evaluations for the monomial fractional moments
$$\mathcal{C}_k^m = \int_0^1 x^k \{1/x\}^m\,dx$$
across all three regimes $k \ge m$, $k = m - 1$, and $0 \le k \le m - 2$ ($m \ge 1$), and
deducing shifted zeta-series identities (including the special cases $k = m - 2$ and $k = m - 3$),
Hermite fractional-part integrals, and Furdui's double integral.

## Main declarations

- `Papers.«arxiv-2110.11643».monomialFractionalMoment`,
  `Papers.«arxiv-2110.11643».monomialFractionalMoment_def`: the monomial fractional moment
  $\mathcal{C}_k^m = \int_0^1 x^k \{1/x\}^m\,dx$.
- `Papers.«arxiv-2110.11643».pow_eq_sum_bernoulliFun`,
  `Papers.«arxiv-2110.11643».integral_pow_mul_log_Gamma_add_one`: expansion of $x^n$ in Bernoulli
  polynomials and evaluation of $\int_0^1 x^n \log\Gamma(x + 1)\,dx$.
- `Papers.«arxiv-2110.11643».sum_factorial_div_factorial_ge`,
  `Papers.«arxiv-2110.11643».sum_factorial_div_factorial_le`: finite factorial-ratio summation
  identities.
- `Papers.«arxiv-2110.11643».monomialFractionalMoment_ge`,
  `Papers.«arxiv-2110.11643».monomialFractionalMoment_pred`,
  `Papers.«arxiv-2110.11643».monomialFractionalMoment_le`,
  `Papers.«arxiv-2110.11643».monomialFractionalMoment_self`: closed-form evaluations of
  $\mathcal{C}_k^m$ for $k \ge m$, $k = m - 1$, $0 \le k \le m - 2$, and the diagonal $k = m$.
- `Papers.«arxiv-2110.11643».tsum_factorial_mul_zeta_sub_one_ge`,
  `Papers.«arxiv-2110.11643».tsum_zeta_sub_one_div_add`,
  `Papers.«arxiv-2110.11643».tsum_factorial_mul_zeta_sub_one_le`,
  `Papers.«arxiv-2110.11643».tsum_zeta_sub_one_div_mul_pred`,
  `Papers.«arxiv-2110.11643».tsum_zeta_sub_one_div_mul_pred_two`: zeta-series identities and the
  special cases $k = m - 2$ and $k = m - 3$.
- `Papers.«arxiv-2110.11643».sum_fract_add_div`,
  `Papers.«arxiv-2110.11643».integral_pow_mul_sum_fract_inv`,
  `Papers.«arxiv-2110.11643».integral_sum_fract_inv`: Hermite's fractional-part identity and
  associated integrals.
- `Papers.«arxiv-2110.11643».integral_fract_div_pow_mul_fract_div_pow`,
  `Papers.«arxiv-2110.11643».intervalIntegral_fract_div_pow_mul_fract_div_pow`: Furdui's double
  integral evaluation.

## Source correspondence

- `main.tex`, Section 5 (lines 326–484):
  - Line 330 ($\mathcal{C}_k^m$): `monomialFractionalMoment`, `monomialFractionalMoment_def`.
  - `\eqref{eq:pot-Ber}` (line 353): `pow_eq_sum_bernoulliFun`.
  - `\label{lem:pot-log}` (lines 334–341): `integral_pow_mul_log_Gamma_add_one`.
  - `\label{lem:pot-id}` (lines 362–373): `sum_factorial_div_factorial_ge`,
    `sum_factorial_div_factorial_le`.
  - `\label{moment-pot}` (lines 399–413): `monomialFractionalMoment_ge`,
    `monomialFractionalMoment_pred`, `monomialFractionalMoment_le`.
  - Line 423 ($k = m$): `monomialFractionalMoment_self`.
  - Corollary (lines 427–442): `tsum_factorial_mul_zeta_sub_one_ge`, `tsum_zeta_sub_one_div_add`,
    `tsum_factorial_mul_zeta_sub_one_le`.
  - Lines 450 and 454 ($k = m - 2, m - 3$): `tsum_zeta_sub_one_div_mul_pred`,
    `tsum_zeta_sub_one_div_mul_pred_two`.
  - Remark 2 (lines 458–475): `sum_fract_add_div`, `integral_pow_mul_sum_fract_inv`,
    `integral_sum_fract_inv`.
  - Remark 3 (lines 477–483): `integral_fract_div_pow_mul_fract_div_pow`,
    `intervalIntegral_fract_div_pow_mul_fract_div_pow`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_2110_11643

/-! ### Definition of $\mathcal{C}_k^m$ and $\log\Gamma(x + 1)$ monomial integrals -/

/-- The monomial fractional moment $\mathcal{C}_k^m = \int_0^1 x^k \{1/x\}^m\,dx$. -/
noncomputable def monomialFractionalMoment (k m : ℕ) : ℝ :=
  fractionalMoment k (fun x : ℝ ↦ x ^ m)

/-- Definitional unfolding of `monomialFractionalMoment`. -/
theorem monomialFractionalMoment_def (k m : ℕ) :
    monomialFractionalMoment k m = fractionalMoment k (fun x : ℝ ↦ x ^ m) := rfl

/-- Expansion of a monomial $x^n$ in terms of Bernoulli polynomials:
$x^n = \frac{1}{n + 1} \sum_{j=0}^n \binom{n + 1}{j} B_j(x)$. -/
theorem pow_eq_sum_bernoulliFun (n : ℕ) (x : ℝ) :
    x ^ n =
      (1 / ((n : ℝ) + 1)) *
        ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * bernoulliFun j x := by
  have h1 := bernoulliFun_add (n + 1) x 1
  rw [Finset.sum_range_succ] at h1
  simp only [one_pow, mul_one, Nat.sub_self, Nat.choose_self, Nat.cast_one] at h1
  have h2 := bernoulliFun_add_one (n + 1) x
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h2
  have hsum : ((n : ℝ) + 1) * x ^ n =
      ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * bernoulliFun j x := by linarith
  rw [← hsum]
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]

private lemma integral_pow_mul_log (n : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ n * Real.log x) = -(1 / (((n : ℝ) + 1) ^ 2)) := by
  let g : ℝ → ℝ := fun x ↦ x ^ (n + 1) / ((n : ℝ) + 1)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (x ^ n) x := fun x ↦ by
    refine ((hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  have hg0 : g 0 = 0 := by dsimp [g]; rw [zero_pow (Nat.succ_ne_zero n), zero_div]
  have hf_ii : IntervalIntegrable (fun x : ℝ ↦ x ^ n * Real.log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (continuous_pow n).continuousOn
  have hlim0 : Tendsto (fun ε : ℝ ↦ ∫ x in ε..1, x ^ n * Real.log x)
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..1, x ^ n * Real.log x)) := by
    have hP0 : ContinuousOn (fun a : ℝ ↦ ∫ x in (0 : ℝ)..a, x ^ n * Real.log x) (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' hf_ii left_mem_uIcc
    have ht0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id,
        eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ ⟨h.1.le, h.2.le⟩⟩
    have hsub := tendsto_const_nhds (x := ∫ x in (0 : ℝ)..1, x ^ n * Real.log x).sub
      ((hP0 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp ht0)
    simp only [intervalIntegral.integral_same, sub_zero, Function.comp_apply] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf_ii.mono_set (by
        rw [uIcc_of_le hε0.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hε1.le))
      (hf_ii.mono_set (by
        rw [uIcc_of_le hε1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε0.le le_rfl))
    linarith
  have hibp : ∀ ε ∈ Ioo (0 : ℝ) 1,
      (∫ x in ε..1, x ^ n * Real.log x) =
        -(g ε * Real.log ε) - ∫ x in ε..1, x ^ n / ((n : ℝ) + 1) := by
    intro ε ⟨hε0, hε1⟩
    have hderiv : ∀ x ∈ uIcc ε 1,
        HasDerivAt (fun t ↦ g t * Real.log t) (x ^ n * Real.log x + x ^ n / ((n : ℝ) + 1)) x := by
      intro x hx
      rw [uIcc_of_le hε1.le] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hε0 hx.1
      refine ((hg_deriv x).mul (Real.hasDerivAt_log hx0.ne')).congr_deriv ?_
      dsimp [g]
      rw [pow_succ]
      field_simp [hx0.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
    have hq_ii : IntervalIntegrable (fun x : ℝ ↦ x ^ n / ((n : ℝ) + 1)) volume ε 1 :=
      ((continuous_pow n).div_const _).intervalIntegrable ε 1
    have hf_sub_ii : IntervalIntegrable (fun x : ℝ ↦ x ^ n * Real.log x) volume ε 1 :=
      hf_ii.mono_set (by
        rw [uIcc_of_le hε1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε0.le le_rfl)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_sub_ii.add hq_ii)
    rw [intervalIntegral.integral_add hf_sub_ii hq_ii, Real.log_one, mul_zero, zero_sub] at hftc
    linarith
  have hg_lim : Tendsto (fun ε : ℝ ↦ -(g ε * Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
    have hq : Tendsto (fun ε : ℝ ↦ g ε / ε) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ n)) := by
      refine (hg_deriv 0).tendsto_slope_zero_right.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp [hg0, div_eq_inv_mul]
    have hulog : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.rpow_one, mul_comm] using _root_.tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hprod := (hq.neg).mul hulog
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    field_simp [hε.ne']
  have hq_int : (∫ x in (0 : ℝ)..1, x ^ n / ((n : ℝ) + 1)) = 1 / (((n : ℝ) + 1) ^ 2) := by
    rw [intervalIntegral.integral_div, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero]
    field_simp [show (1 : ℝ) + (n : ℝ) ≠ 0 by positivity]
  have hq_lim : Tendsto (fun ε : ℝ ↦ -(g ε * Real.log ε) - ∫ x in ε..1, x ^ n / ((n : ℝ) + 1))
      (𝓝[>] 0) (𝓝 (-(1 / (((n : ℝ) + 1) ^ 2)))) := by
    have hcont_q : Continuous fun x : ℝ ↦ x ^ n / ((n : ℝ) + 1) := (continuous_pow n).div_const _
    have hP0 : ContinuousOn (fun a : ℝ ↦ ∫ x in (0 : ℝ)..a, x ^ n / ((n : ℝ) + 1)) (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval'
          (hcont_q.intervalIntegrable 0 1) left_mem_uIcc
    have ht0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id,
        eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ ⟨h.1.le, h.2.le⟩⟩
    have hsub := tendsto_const_nhds (x := ∫ x in (0 : ℝ)..1, x ^ n / ((n : ℝ) + 1)).sub
      ((hP0 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp ht0)
    simp only [intervalIntegral.integral_same, sub_zero, Function.comp_apply, hq_int] at hsub
    have hsub' : Tendsto (fun ε : ℝ ↦ ∫ x in ε..1, x ^ n / ((n : ℝ) + 1))
        (𝓝[>] 0) (𝓝 (1 / (((n : ℝ) + 1) ^ 2))) := by
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_q.intervalIntegrable (μ := volume) 0 1).mono_set (by
          rw [uIcc_of_le hε0.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hε1.le))
        ((hcont_q.intervalIntegrable (μ := volume) 0 1).mono_set (by
          rw [uIcc_of_le hε1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε0.le le_rfl))
      linarith
    simpa using hg_lim.sub hsub'
  exact tendsto_nhds_unique hlim0
    (hq_lim.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ (hibp ε hε).symm))

/-- Evaluation of $\int_0^1 x^n \log\Gamma(x + 1)\,dx$ for every $n \in \mathbb{N}$:
$$\int_0^1 x^n \log\Gamma(x + 1)\,dx = -\frac{1}{(n + 1)^2} + \frac{1}{n + 1}
  \sum_{k=0}^n \binom{n + 1}{k} a_k.$$ -/
theorem integral_pow_mul_log_Gamma_add_one (n : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ n * Real.log (Real.Gamma (x + 1))) =
      -(1 / (((n : ℝ) + 1) ^ 2)) +
        (1 / ((n : ℝ) + 1)) *
          ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℝ) * bernoulliLogGammaSeq k := by
  have hii1 : IntervalIntegrable (fun x : ℝ ↦ x ^ n * Real.log (Real.Gamma x)) volume 0 1 :=
    Real.intervalIntegrable_log_Gamma.continuousOn_mul (continuous_pow n).continuousOn
  have hii2 : IntervalIntegrable (fun x : ℝ ↦ x ^ n * Real.log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (continuous_pow n).continuousOn
  have hsplit : (∫ x in (0 : ℝ)..1, x ^ n * Real.log (Real.Gamma (x + 1))) =
      (∫ x in (0 : ℝ)..1, x ^ n * Real.log x) +
        ∫ x in (0 : ℝ)..1, x ^ n * Real.log (Real.Gamma x) := by
    rw [← intervalIntegral.integral_add hii2 hii1,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x ⟨hx0, _⟩ ↦ ?_
    rw [Real.Gamma_add_one hx0.ne',
      Real.log_mul hx0.ne' (Real.Gamma_pos_of_pos hx0).ne', mul_add]
  have hber : (∫ x in (0 : ℝ)..1, x ^ n * Real.log (Real.Gamma x)) =
      (1 / ((n : ℝ) + 1)) *
        ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℝ) * bernoulliLogGammaSeq k := by
    have hfun : (fun x : ℝ ↦ x ^ n * Real.log (Real.Gamma x)) =
        fun x : ℝ ↦ (1 / ((n : ℝ) + 1)) *
          ∑ k ∈ Finset.range (n + 1),
            ((n + 1).choose k : ℝ) * (bernoulliFun k x * Real.log (Real.Gamma x)) := by
      ext x
      rw [pow_eq_sum_bernoulliFun n x, mul_assoc, Finset.sum_mul]
      exact congr_arg _ (Finset.sum_congr rfl fun k _ ↦ by ring)
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun k _ ↦
        (Real.intervalIntegrable_log_Gamma.continuousOn_mul
          (continuous_bernoulliFun k).continuousOn).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_bernoulliFun_mul_log_Gamma k]
  rw [hsplit, integral_pow_mul_log n, hber]

/-! ### Finite factorial-ratio summation identities -/

private lemma sum_range_choose_add (n m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (n + j).choose j) = (n + m + 1).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show n + (m + 1) = n + m + 1 by omega]
    exact (Nat.choose_succ_succ (n + m + 1) m).symm

/-- Finite factorial-ratio summation identity for $k \ge m$:
$$\sum_{j=0}^m \frac{(k - j)!}{(m - j)!} = \frac{(k + 1)!}{m!(k + 1 - m)}.$$ -/
theorem sum_factorial_div_factorial_ge {k m : ℕ} (hk : m ≤ k) :
    (∑ j ∈ Finset.range (m + 1), ((k - j).factorial : ℝ) / ((m - j).factorial : ℝ)) =
      ((k + 1).factorial : ℝ) / ((m.factorial : ℝ) * ((k : ℝ) + 1 - (m : ℝ))) := by
  have hrev : (∑ j ∈ Finset.range (m + 1), ((k - j).factorial : ℝ) / ((m - j).factorial : ℝ)) =
      ((k - m).factorial : ℝ) *
        ∑ r ∈ Finset.range (m + 1), ((k - m + r).choose r : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
    · intro r hr
      rw [Finset.mem_range] at hr
      exact ⟨m - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      have hc : ((k - j).choose (m - j) : ℝ) * ((m - j).factorial : ℝ) *
          ((k - m).factorial : ℝ) = ((k - j).factorial : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : m - j ≤ k - j)
        rw [show k - j - (m - j) = k - m by omega] at h
        exact_mod_cast h
      have hmf_ne : ((m - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hkmf_ne : ((k - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [show k - m + (m - j) = k - j by omega, ← hc]
      field_simp [hmf_ne, hkmf_ne]
  have hsum_cast : (∑ r ∈ Finset.range (m + 1), ((k - m + r).choose r : ℝ)) =
      ((k + 1).choose m : ℝ) := by
    have h := sum_range_choose_add (k - m) m
    rw [show k - m + m + 1 = k + 1 by omega] at h
    exact_mod_cast h
  have hc1 : ((k + 1).choose m : ℝ) * (m.factorial : ℝ) * ((k + 1 - m).factorial : ℝ) =
      ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ k + 1)
  have hfac1 : ((k + 1 - m).factorial : ℝ) =
      ((k : ℝ) + 1 - (m : ℝ)) * ((k - m).factorial : ℝ) := by
    have hsub : k + 1 - m = (k - m) + 1 := by omega
    have hkn : (((k - m : ℕ) : ℝ)) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hk
    rw [hsub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hkn]
    ring
  have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkmf_ne : ((k - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsub_ne : (k : ℝ) + 1 - (m : ℝ) ≠ 0 := by
    have : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  rw [hrev, hsum_cast, ← hc1, hfac1]
  field_simp [hmf_ne, hkmf_ne, hsub_ne]

private lemma sum_factorial_div_factorial_le_aux :
    ∀ {k m : ℕ}, k + 2 ≤ m →
      (∑ j ∈ Finset.range (k + 1), ((k - j).factorial : ℝ) / ((m - j).factorial : ℝ)) =
        1 / (((m - k - 1).factorial : ℝ) * ((m : ℝ) - (k : ℝ) - 1)) -
          ((k + 1).factorial : ℝ) / ((m.factorial : ℝ) * ((m : ℝ) - (k : ℝ) - 1))
  | 0, m, hm => by
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.factorial_zero,
      Nat.cast_one, zero_add, Nat.factorial_one, Nat.cast_zero, sub_zero]
    have hfac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, Nat.factorial_succ, Nat.cast_mul,
        show (((m - 1 + 1 : ℕ) : ℝ)) = (m : ℝ) by exact_mod_cast hm1.symm]
    have hm_bound : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
    have hm1f_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]
    field_simp [hm_ne, hm1_ne, hm1f_ne]
  | k + 1, m, hm => by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.add_sub_add_right]
    have hsub_eq : ∑ j ∈ Finset.range (k + 1),
        ((k - j).factorial : ℝ) / ((m - (j + 1)).factorial : ℝ) =
        ∑ j ∈ Finset.range (k + 1), ((k - j).factorial : ℝ) / ((m - 1 - j).factorial : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [show m - (j + 1) = m - 1 - j by omega]
    rw [hsub_eq, sum_factorial_div_factorial_le_aux (by omega : k + 2 ≤ m - 1)]
    have hsub1 : m - 1 - k - 1 = m - (k + 1) - 1 := by omega
    have hm1_cast : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub (show 1 ≤ m by omega)
    have hfac_m : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, Nat.factorial_succ, Nat.cast_mul,
        show (((m - 1 + 1 : ℕ) : ℝ)) = (m : ℝ) by exact_mod_cast hm1.symm]
    have hfac_k : ((k + 1 + 1).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hm_bound : ((k + 3 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    push_cast at hm_bound
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have hm1f_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden1 : (m : ℝ) - 1 - (k : ℝ) - 1 ≠ 0 := by linarith
    have hden2 : (m : ℝ) - ((k + 1 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
    rw [hsub1, hm1_cast, hfac_m, hfac_k]
    push_cast at hden2 ⊢
    field_simp [hm_ne, hm1f_ne, hden1, hden2]
    ring

/-- Finite factorial-ratio summation identity for $0 \le k \le m - 2$:
$$\sum_{j=0}^k \frac{(k - j)!}{(m - j)!} = \frac{(k + 1)!}{m!(k + 1 - m)}
  \left(1 - \binom{m}{k + 1}\right).$$ -/
theorem sum_factorial_div_factorial_le {k m : ℕ} (hk : k + 2 ≤ m) :
    (∑ j ∈ Finset.range (k + 1), ((k - j).factorial : ℝ) / ((m - j).factorial : ℝ)) =
      ((k + 1).factorial : ℝ) / ((m.factorial : ℝ) * ((k : ℝ) + 1 - (m : ℝ))) *
        (1 - (m.choose (k + 1) : ℝ)) := by
  rw [sum_factorial_div_factorial_le_aux hk]
  have hc : (m.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * ((m - (k + 1)).factorial : ℝ) =
      (m.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ m)
  have hsub_eq : m - (k + 1) = m - k - 1 := by omega
  have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmk1f_ne : ((m - k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1f_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmc_ne : (m.choose (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k + 1 ≤ m)).ne'
  have hk_bound : ((k + 2 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
  push_cast at hk_bound
  have hden1 : (m : ℝ) - (k : ℝ) - 1 ≠ 0 := by linarith
  have hden2 : (k : ℝ) + 1 - (m : ℝ) ≠ 0 := by linarith
  have h2 : ((k + 1).factorial : ℝ) * (m.choose (k + 1) : ℝ) /
      ((m.factorial : ℝ) * ((k : ℝ) + 1 - (m : ℝ))) =
      1 / (((m - k - 1).factorial : ℝ) * ((k : ℝ) + 1 - (m : ℝ))) := by
    rw [← hc, hsub_eq]
    field_simp [hk1f_ne, hmc_ne, hmk1f_ne, hden2]
  have h1 : ((k + 1).factorial : ℝ) / ((m.factorial : ℝ) * ((k : ℝ) + 1 - (m : ℝ))) *
      (1 - (m.choose (k + 1) : ℝ)) =
      ((k + 1).factorial : ℝ) / ((m.factorial : ℝ) * ((k : ℝ) + 1 - (m : ℝ))) -
        1 / (((m - k - 1).factorial : ℝ) * ((k : ℝ) + 1 - (m : ℝ))) := by
    rw [← h2]; ring
  rw [h1]
  field_simp [hmf_ne, hmk1f_ne, hden1, hden2]
  ring

/-! ### Closed forms for monomial fractional moments $\mathcal{C}_k^m$ -/

private lemma iteratedDeriv_pow {m j : ℕ} (hj : j ≤ m) (x : ℝ) :
    iteratedDeriv j (fun y : ℝ ↦ y ^ m) x =
      (m.factorial : ℝ) / ((m - j).factorial : ℝ) * x ^ (m - j) := by
  induction j generalizing x with
  | zero =>
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [iteratedDeriv_zero, Nat.sub_zero, div_self hfac, one_mul]
  | succ j ih =>
    have hfn : iteratedDeriv j (fun y : ℝ ↦ y ^ m) =
        fun y : ℝ ↦ (m.factorial : ℝ) / ((m - j).factorial : ℝ) * y ^ (m - j) :=
      funext (ih (by omega))
    rw [iteratedDeriv_succ, hfn, ((hasDerivAt_pow (m - j) x).const_mul _).deriv]
    have hsub : m - j = (m - (j + 1)) + 1 := by omega
    have hfac : ((m - (j + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmj_ne : ((m - (j + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [hsub, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp [hfac, hmj_ne]

private lemma iteratedDeriv_pow_eq_zero_of_lt {m j : ℕ} (hj : m < j) (x : ℝ) :
    iteratedDeriv j (fun y : ℝ ↦ y ^ m) x = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hj
  induction r generalizing x with
  | zero =>
    have hfn : iteratedDeriv m (fun y : ℝ ↦ y ^ m) = fun _ : ℝ ↦ (m.factorial : ℝ) :=
      funext fun y ↦ by simpa [Nat.sub_self] using iteratedDeriv_pow le_rfl y
    rw [iteratedDeriv_succ, hfn, deriv_const]
  | succ r ih =>
    have hfn : iteratedDeriv (m + r + 1) (fun y : ℝ ↦ y ^ m) = fun _ : ℝ ↦ 0 :=
      funext fun y ↦ ih y (by omega)
    rw [show m + (r + 1) + 1 = (m + r + 1) + 1 by omega, iteratedDeriv_succ, hfn, deriv_const]

private lemma contDiff_pow_real (k m : ℕ) : ContDiff ℝ (k + 2) (fun x : ℝ ↦ x ^ m) :=
  ((contDiff_id.pow m).of_le le_top : ContDiff ℝ (k + 2) fun x : ℝ ↦ x ^ m)

/-- Closed form for $\mathcal{C}_k^m$ when $m \ge 1$ and $k \ge m$:
$$\mathcal{C}_k^m = \frac{1}{k + 1 - m} - \frac{1}{(k + 1)\binom{k}{m}}
  \sum_{j=k-m+1}^k \binom{j}{k - m} \mathrm{Re}\,\zeta(j + 1).$$ -/
theorem monomialFractionalMoment_ge {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) :
    monomialFractionalMoment k m =
      1 / ((k : ℝ) + 1 - (m : ℝ)) -
        1 / (((k : ℝ) + 1) * (k.choose m : ℝ)) *
          ∑ j ∈ Finset.Icc (k - m + 1) k,
            (j.choose (k - m) : ℝ) * (riemannZeta ((j : ℂ) + 1)).re := by
  have hk_pos : 1 ≤ k := le_trans hm hk
  rw [monomialFractionalMoment_def, fractionalMoment_eq_of_contDiff k (contDiff_pow_real k m)]
  have hint_zero : (∫ x in (0 : ℝ)..1,
      iteratedDeriv (k + 2) (fun y : ℝ ↦ y ^ m) x * Real.log (Real.Gamma (x + 1))) = 0 := by
    have h0 : ∀ x : ℝ,
        iteratedDeriv (k + 2) (fun y : ℝ ↦ y ^ m) x * Real.log (Real.Gamma (x + 1)) = 0 :=
      fun x ↦ by rw [iteratedDeriv_pow_eq_zero_of_lt (by omega : m < k + 2), zero_mul]
    simp_rw [h0]
    exact intervalIntegral.integral_zero
  rw [hint_zero, add_zero]
  have htrunc : (∑ j ∈ Finset.range (k + 1),
      ((k - j).factorial : ℝ) *
        (iteratedDeriv j (fun y : ℝ ↦ y ^ m) 0 * alphaSeq (k - j) -
          iteratedDeriv j (fun y : ℝ ↦ y ^ m) 1 * (alphaSeq (k - j) - 1))) =
      ∑ j ∈ Finset.range (m + 1),
        ((k - j).factorial : ℝ) *
          (iteratedDeriv j (fun y : ℝ ↦ y ^ m) 0 * alphaSeq (k - j) -
            iteratedDeriv j (fun y : ℝ ↦ y ^ m) 1 * (alphaSeq (k - j) - 1)) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ k + 1)) fun j _ hj_not ↦ ?_
    rw [Finset.mem_range] at hj_not
    rw [iteratedDeriv_pow_eq_zero_of_lt (by omega : m < j),
      iteratedDeriv_pow_eq_zero_of_lt (by omega : m < j)]
    ring
  rw [htrunc, Finset.sum_range_succ]
  have htop : ((k - m).factorial : ℝ) *
      (iteratedDeriv m (fun y : ℝ ↦ y ^ m) 0 * alphaSeq (k - m) -
        iteratedDeriv m (fun y : ℝ ↦ y ^ m) 1 * (alphaSeq (k - m) - 1)) =
      (m.factorial : ℝ) * (((k - m).factorial : ℝ) / ((m - m).factorial : ℝ)) := by
    rw [iteratedDeriv_pow le_rfl 0, iteratedDeriv_pow le_rfl 1]
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  have hlow : (∑ j ∈ Finset.range m,
      ((k - j).factorial : ℝ) *
        (iteratedDeriv j (fun y : ℝ ↦ y ^ m) 0 * alphaSeq (k - j) -
          iteratedDeriv j (fun y : ℝ ↦ y ^ m) 1 * (alphaSeq (k - j) - 1))) =
      ((m.factorial : ℝ) *
        ∑ j ∈ Finset.range m, ((k - j).factorial : ℝ) / ((m - j).factorial : ℝ)) -
      ∑ j ∈ Finset.range m,
        ((k - j).factorial : ℝ) *
          ((m.factorial : ℝ) / ((m - j).factorial : ℝ) * alphaSeq (k - j)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [iteratedDeriv_pow (by omega) 0, iteratedDeriv_pow (by omega) 1,
      zero_pow (by omega : m - j ≠ 0), one_pow]
    ring
  rw [htop, hlow]
  have hcomb : ((m.factorial : ℝ) *
      ∑ j ∈ Finset.range m, ((k - j).factorial : ℝ) / ((m - j).factorial : ℝ)) +
      (m.factorial : ℝ) * (((k - m).factorial : ℝ) / ((m - m).factorial : ℝ)) =
      ((k + 1).factorial : ℝ) / ((k : ℝ) + 1 - (m : ℝ)) := by
    rw [← mul_add, ← Finset.sum_range_succ, sum_factorial_div_factorial_ge hk]
    have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsub_ne : (k : ℝ) + 1 - (m : ℝ) ≠ 0 := by
      have : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    field_simp [hmf_ne, hsub_ne]
  have hneg_sum : ((k + 1).factorial : ℝ)⁻¹ *
      ∑ j ∈ Finset.range m,
        ((k - j).factorial : ℝ) *
          ((m.factorial : ℝ) / ((m - j).factorial : ℝ) * alphaSeq (k - j)) =
      1 / (((k : ℝ) + 1) * (k.choose m : ℝ)) *
        ∑ j ∈ Finset.Icc (k - m + 1) k,
          (j.choose (k - m) : ℝ) * (riemannZeta ((j : ℂ) + 1)).re := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun r _ ↦ k - r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_range] at hr₁ hr₂; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [alphaSeq_eq_of_ne_zero (by omega : k - r ≠ 0)]
      have hk1_fac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      have hc1 : (k.choose m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ) =
          (k.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
      have hc2 : ((k - r).choose (k - m) : ℝ) * ((k - m).factorial : ℝ) *
          ((m - r).factorial : ℝ) = ((k - r).factorial : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : k - m ≤ k - r)
        rw [show k - r - (k - m) = m - r by omega] at h
        exact_mod_cast h
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hkmf_ne : ((k - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmrf_ne : ((m - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hkc_ne : (k.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
      rw [hk1_fac, ← hc1, ← hc2]
      field_simp [hk1_ne, hmf_ne, hkmf_ne, hmrf_ne, hkc_ne]
  have h1 : ((m.factorial : ℝ) *
      ∑ j ∈ Finset.range m, ((k - j).factorial : ℝ) / ((m - j).factorial : ℝ)) -
      (∑ j ∈ Finset.range m,
        ((k - j).factorial : ℝ) *
          ((m.factorial : ℝ) / ((m - j).factorial : ℝ) * alphaSeq (k - j))) +
      (m.factorial : ℝ) * (((k - m).factorial : ℝ) / ((m - m).factorial : ℝ)) =
      ((k + 1).factorial : ℝ) / ((k : ℝ) + 1 - (m : ℝ)) -
        ∑ j ∈ Finset.range m,
          ((k - j).factorial : ℝ) *
            ((m.factorial : ℝ) / ((m - j).factorial : ℝ) * alphaSeq (k - j)) := by
    linarith [hk_pos]
  rw [h1, mul_sub, hneg_sum]
  have hk1f_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsub_ne : (k : ℝ) + 1 - (m : ℝ) ≠ 0 := by
    have : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  congr 1
  field_simp [hk1f_ne, hsub_ne]

/-- Closed form for $\mathcal{C}_{m-1}^m$ when $m \ge 1$:
$$\mathcal{C}_{m-1}^m = H_m - \gamma - \sum_{j=1}^{m-1}
  \frac{\mathrm{Re}\,\zeta(j + 1)}{j + 1}.$$ -/
theorem monomialFractionalMoment_pred {m : ℕ} (hm : 1 ≤ m) :
    monomialFractionalMoment (m - 1) m =
      (harmonic m : ℝ) - Real.eulerMascheroniConstant -
        ∑ j ∈ Finset.Icc 1 (m - 1), (riemannZeta ((j : ℂ) + 1)).re / ((j : ℝ) + 1) := by
  have h1 := fractionalMoment_pow_succ_eq (m - 1)
  rw [show m - 1 + 1 = m by omega] at h1
  rw [monomialFractionalMoment_def, h1]
  congr 1
  refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
  · intro r hr; rw [Finset.mem_Icc] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr
    rw [Finset.mem_Icc] at hr
    have hr1 : r = (r - 1) + 1 := by omega
    have hcast : (((r - 1 : ℕ) : ℝ)) + 1 = (r : ℝ) := by exact_mod_cast hr1.symm
    have hccast : (((r - 1 : ℕ) : ℂ)) + 1 = (r : ℂ) := by exact_mod_cast hr1.symm
    rw [hcast, hccast]

/-- Closed form for $\mathcal{C}_k^m$ when $0 \le k \le m - 2$:
$$\mathcal{C}_k^m = \frac{1}{k + 1 - m} - \frac{1}{k + 1}\binom{m}{k}\left(
  \sum_{j=1}^k \frac{\mathrm{Re}\,\zeta(j + 1)}{\binom{m - k + j}{j}} + \gamma\right) +
  \binom{m}{k + 1}\sum_{j=0}^{m-k-2} \binom{m - k - 1}{j} a_j.$$ -/
theorem monomialFractionalMoment_le {m k : ℕ} (hk : k + 2 ≤ m) :
    monomialFractionalMoment k m =
      1 / ((k : ℝ) + 1 - (m : ℝ)) -
        1 / ((k : ℝ) + 1) * (m.choose k : ℝ) *
          ((∑ j ∈ Finset.Icc 1 k,
            (riemannZeta ((j : ℂ) + 1)).re / (((m - k + j).choose j) : ℝ)) +
            Real.eulerMascheroniConstant) +
        (m.choose (k + 1) : ℝ) *
          ∑ j ∈ Finset.range (m - k - 1),
            ((m - k - 1).choose j : ℝ) * bernoulliLogGammaSeq j := by
  rw [monomialFractionalMoment_def, fractionalMoment_eq_of_contDiff k (contDiff_pow_real k m)]
  have hsum_split : (∑ j ∈ Finset.range (k + 1),
      ((k - j).factorial : ℝ) *
        (iteratedDeriv j (fun y : ℝ ↦ y ^ m) 0 * alphaSeq (k - j) -
          iteratedDeriv j (fun y : ℝ ↦ y ^ m) 1 * (alphaSeq (k - j) - 1))) =
      ((m.factorial : ℝ) *
        ∑ j ∈ Finset.range (k + 1), ((k - j).factorial : ℝ) / ((m - j).factorial : ℝ)) -
      ((m.factorial : ℝ) *
        ∑ j ∈ Finset.range (k + 1),
          ((k - j).factorial : ℝ) / ((m - j).factorial : ℝ) * alphaSeq (k - j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [iteratedDeriv_pow (by omega) 0, iteratedDeriv_pow (by omega) 1,
      zero_pow (by omega : m - j ≠ 0), one_pow]
    ring
  have hpos_part : ((k + 1).factorial : ℝ)⁻¹ *
      ((m.factorial : ℝ) *
        ∑ j ∈ Finset.range (k + 1), ((k - j).factorial : ℝ) / ((m - j).factorial : ℝ)) =
      1 / ((k : ℝ) + 1 - (m : ℝ)) - (m.choose (k + 1) : ℝ) / ((k : ℝ) + 1 - (m : ℝ)) := by
    rw [sum_factorial_div_factorial_le hk]
    have hk1f_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden_ne : (k : ℝ) + 1 - (m : ℝ) ≠ 0 := by
      have : ((k + 2 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
      push_cast at this
      linarith
    field_simp [hk1f_ne, hmf_ne, hden_ne]
  have hneg_part : ((k + 1).factorial : ℝ)⁻¹ *
      ((m.factorial : ℝ) *
        ∑ j ∈ Finset.range (k + 1),
          ((k - j).factorial : ℝ) / ((m - j).factorial : ℝ) * alphaSeq (k - j)) =
      1 / ((k : ℝ) + 1) * (m.choose k : ℝ) *
        ((∑ r ∈ Finset.Icc 1 k,
          (riemannZeta ((r : ℂ) + 1)).re / (((m - k + r).choose r) : ℝ)) +
          Real.eulerMascheroniConstant) := by
    rw [Finset.sum_range_succ, Nat.sub_self, alphaSeq_zero, Nat.factorial_zero, Nat.cast_one]
    have hk1_fac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hmc : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmkf_ne : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmc_ne : (m.choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ m)).ne'
    have hterm_k : ((k + 1).factorial : ℝ)⁻¹ *
        ((m.factorial : ℝ) * (1 / ((m - k).factorial : ℝ) * Real.eulerMascheroniConstant)) =
        1 / ((k : ℝ) + 1) * (m.choose k : ℝ) * Real.eulerMascheroniConstant := by
      rw [hk1_fac, ← hmc]
      field_simp [hk1_ne, hkf_ne, hmkf_ne]
    have hsum_bij : ((k + 1).factorial : ℝ)⁻¹ *
        ((m.factorial : ℝ) *
          ∑ j ∈ Finset.range k,
            ((k - j).factorial : ℝ) / ((m - j).factorial : ℝ) * alphaSeq (k - j)) =
        1 / ((k : ℝ) + 1) * (m.choose k : ℝ) *
          ∑ r ∈ Finset.Icc 1 k,
            (riemannZeta ((r : ℂ) + 1)).re / (((m - k + r).choose r) : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [alphaSeq_eq_of_ne_zero (by omega : k - j ≠ 0)]
        have hc2 : (((m - j).choose (k - j) : ℝ)) * (((k - j).factorial : ℝ)) *
            (((m - k).factorial : ℝ)) = ((m - j).factorial : ℝ) := by
          have h := Nat.choose_mul_factorial_mul_factorial (by omega : k - j ≤ m - j)
          rw [show m - j - (k - j) = m - k by omega] at h
          exact_mod_cast h
        have hkjf_ne : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmjc_ne : (((m - j).choose (k - j) : ℝ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k - j ≤ m - j)).ne'
        rw [show m - k + (k - j) = m - j by omega, hk1_fac, ← hmc, ← hc2]
        field_simp [hk1_ne, hkf_ne, hmkf_ne, hkjf_ne, hmc_ne, hmjc_ne]
    rw [mul_add, mul_add, hsum_bij, hterm_k]
    ring
  have hint_part : ((k + 1).factorial : ℝ)⁻¹ *
      (∫ x in (0 : ℝ)..1,
        iteratedDeriv (k + 2) (fun y : ℝ ↦ y ^ m) x * Real.log (Real.Gamma (x + 1))) =
      (m.choose (k + 1) : ℝ) / ((k : ℝ) + 1 - (m : ℝ)) +
        (m.choose (k + 1) : ℝ) *
          ∑ j ∈ Finset.range (m - k - 1),
            ((m - k - 1).choose j : ℝ) * bernoulliLogGammaSeq j := by
    have hderiv_eq : ∀ x : ℝ,
        iteratedDeriv (k + 2) (fun y : ℝ ↦ y ^ m) x =
          (m.factorial : ℝ) / ((m - k - 2).factorial : ℝ) * x ^ (m - k - 2) := fun x ↦ by
      rw [iteratedDeriv_pow (by omega : k + 2 ≤ m) x, show m - (k + 2) = m - k - 2 by omega]
    simp_rw [hderiv_eq, mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_log_Gamma_add_one (m - k - 2)]
    have hidx : m - k - 2 + 1 = m - k - 1 := by omega
    have hcast : (((m - k - 2 : ℕ) : ℝ)) + 1 = (m : ℝ) - (k : ℝ) - 1 := by
      have h1 : (((m - k - 2 + 1 : ℕ) : ℝ)) = (m : ℝ) - (k : ℝ) - 1 := by
        rw [hidx, show m - k - 1 = m - (k + 1) by omega, Nat.cast_sub (show k + 1 ≤ m by omega)]
        push_cast
        ring
      simpa [Nat.cast_add, Nat.cast_one] using h1
    rw [hidx, hcast]
    have hc : (m.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * ((m - (k + 1)).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ m)
    have hfac2 : ((m - (k + 1)).factorial : ℝ) =
        ((m : ℝ) - (k : ℝ) - 1) * ((m - k - 2).factorial : ℝ) := by
      have hsub : m - (k + 1) = (m - k - 2) + 1 := by omega
      have h1 : (((m - k - 2 : ℕ) : ℝ)) = (m : ℝ) - (k : ℝ) - 2 := by
        rw [show m - k - 2 = m - (k + 2) by omega, Nat.cast_sub hk]
        push_cast
        ring
      rw [hsub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, h1]
      ring
    have hk1f_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmk2f_ne : ((m - k - 2).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk_bound : ((k + 2 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
    push_cast at hk_bound
    have hden1 : (m : ℝ) - (k : ℝ) - 1 ≠ 0 := by linarith
    have hpref : ((k + 1).factorial : ℝ)⁻¹ *
        ((m.factorial : ℝ) / ((m - k - 2).factorial : ℝ) * (1 / ((m : ℝ) - (k : ℝ) - 1))) =
        (m.choose (k + 1) : ℝ) := by
      rw [← hc, hfac2]
      field_simp [hk1f_ne, hmk2f_ne, hden1]
    calc
      ((k + 1).factorial : ℝ)⁻¹ *
          ((m.factorial : ℝ) / ((m - k - 2).factorial : ℝ) *
            (-(1 / (((m : ℝ) - (k : ℝ) - 1) ^ 2)) +
              1 / ((m : ℝ) - (k : ℝ) - 1) *
                ∑ j ∈ Finset.range (m - k - 1),
                  ((m - k - 1).choose j : ℝ) * bernoulliLogGammaSeq j))
        = (((k + 1).factorial : ℝ)⁻¹ *
            ((m.factorial : ℝ) / ((m - k - 2).factorial : ℝ) * (1 / ((m : ℝ) - (k : ℝ) - 1)))) *
            (-(1 / ((m : ℝ) - (k : ℝ) - 1)) +
              ∑ j ∈ Finset.range (m - k - 1),
                ((m - k - 1).choose j : ℝ) * bernoulliLogGammaSeq j) := by
          field_simp [hk1f_ne, hmk2f_ne, hden1]
      _ = (m.choose (k + 1) : ℝ) *
            (-(1 / ((m : ℝ) - (k : ℝ) - 1)) +
              ∑ j ∈ Finset.range (m - k - 1),
                ((m - k - 1).choose j : ℝ) * bernoulliLogGammaSeq j) := by rw [hpref]
      _ = (m.choose (k + 1) : ℝ) / ((k : ℝ) + 1 - (m : ℝ)) +
            (m.choose (k + 1) : ℝ) *
              ∑ j ∈ Finset.range (m - k - 1),
                ((m - k - 1).choose j : ℝ) * bernoulliLogGammaSeq j := by
          have hneg_den : -((m : ℝ) - (k : ℝ) - 1) = (k : ℝ) + 1 - (m : ℝ) := by ring
          rw [mul_add, ← hneg_den]
          field_simp [hden1]
  rw [hsum_split, mul_add, mul_sub, hpos_part, hneg_part, hint_part]
  ring

/-- Diagonal special case ($k = m \ge 1$):
$$\mathcal{C}_m^m = 1 - \frac{1}{m + 1} \sum_{j=1}^m \mathrm{Re}\,\zeta(j + 1).$$ -/
theorem monomialFractionalMoment_self {m : ℕ} (hm : 1 ≤ m) :
    monomialFractionalMoment m m =
      1 - 1 / ((m : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 m, (riemannZeta ((j : ℂ) + 1)).re := by
  rw [monomialFractionalMoment_ge hm le_rfl]
  simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, mul_one,
    Nat.choose_zero_right, one_mul]
  rw [show (m : ℝ) + 1 - (m : ℝ) = 1 by ring, div_one]

/-! ### Corollary: shifted zeta-series identities and special cases $k = m - 2, m - 3$ -/

/-- Shifted zeta-series identity for $m \ge 1$ and $k \ge m$:
$$\frac{m!}{(k + 1)!}\sum_{j=0}^\infty \frac{(k + j + 1)!}{(m + j + 1)!}
  \bigl(\mathrm{Re}\,\zeta(k + j + 2) - 1\bigr) =
  \frac{1}{k + 1 - m} - \frac{1}{(k + 1)\binom{k}{m}}
  \sum_{j=k-m+1}^k \binom{j}{k - m} \mathrm{Re}\,\zeta(j + 1).$$ -/
theorem tsum_factorial_mul_zeta_sub_one_ge {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) :
    (m.factorial : ℝ) / ((k + 1).factorial : ℝ) *
        (∑' j : ℕ,
          ((k + j + 1).factorial : ℝ) / ((m + j + 1).factorial : ℝ) *
            ((riemannZeta ((k : ℂ) + (j : ℂ) + 2)).re - 1)) =
      1 / ((k : ℝ) + 1 - (m : ℝ)) -
        1 / (((k : ℝ) + 1) * (k.choose m : ℝ)) *
          ∑ j ∈ Finset.Icc (k - m + 1) k,
            (j.choose (k - m) : ℝ) * (riemannZeta ((j : ℂ) + 1)).re := by
  rw [← fractionalMoment_pow_eq_tsum k m, ← monomialFractionalMoment_def k m,
    monomialFractionalMoment_ge hm hk]

/-- Shifted zeta-series identity for $k = m - 1$ ($m \ge 1$):
$$\sum_{j=0}^\infty \frac{\mathrm{Re}\,\zeta(m + j + 1) - 1}{m + j + 1} =
  H_m - \gamma - \sum_{j=1}^{m-1} \frac{\mathrm{Re}\,\zeta(j + 1)}{j + 1}.$$ -/
theorem tsum_zeta_sub_one_div_add {m : ℕ} (hm : 1 ≤ m) :
    (∑' j : ℕ,
      ((riemannZeta ((m : ℂ) + (j : ℂ) + 1)).re - 1) / ((m : ℝ) + (j : ℝ) + 1)) =
      (harmonic m : ℝ) - Real.eulerMascheroniConstant -
        ∑ j ∈ Finset.Icc 1 (m - 1), (riemannZeta ((j : ℂ) + 1)).re / ((j : ℝ) + 1) := by
  have h := fractionalMoment_pow_eq_tsum (m - 1) m
  rw [← monomialFractionalMoment_def (m - 1) m, monomialFractionalMoment_pred hm] at h
  have hpref : (m.factorial : ℝ) / ((m - 1 + 1).factorial : ℝ) = 1 := by
    rw [show m - 1 + 1 = m by omega, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  rw [hpref, one_mul] at h
  rw [h]
  refine tsum_congr fun j ↦ ?_
  have harg : ((m - 1 : ℕ) : ℂ) + (j : ℂ) + 2 = (m : ℂ) + (j : ℂ) + 1 := by
    have h1 : (((m - 1 + 1 : ℕ) : ℂ)) = (m : ℂ) := by exact_mod_cast (show m - 1 + 1 = m by omega)
    push_cast at h1
    linear_combination h1
  have hnum_idx : m - 1 + j + 1 = m + j := by omega
  have hden_idx : m + j + 1 = (m + j) + 1 := by omega
  have hden_cast : (((m + j + 1 : ℕ) : ℝ)) = (m : ℝ) + (j : ℝ) + 1 := by push_cast; ring
  have hfac_ne : ((m + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [harg, hnum_idx, hden_idx, Nat.factorial_succ, Nat.cast_mul, hden_cast]
  field_simp [hfac_ne, show (m : ℝ) + (j : ℝ) + 1 ≠ 0 by positivity]

/-- Shifted zeta-series identity for $0 \le k \le m - 2$:
$$\frac{m!}{(k + 1)!}\sum_{j=0}^\infty \frac{(k + j + 1)!}{(m + j + 1)!}
  \bigl(\mathrm{Re}\,\zeta(k + j + 2) - 1\bigr) =
  \frac{1}{k + 1 - m} - \frac{1}{k + 1}\binom{m}{k}\left(
  \sum_{j=1}^k \frac{\mathrm{Re}\,\zeta(j + 1)}{\binom{m - k + j}{j}} + \gamma\right) +
  \binom{m}{k + 1}\sum_{j=0}^{m-k-2} \binom{m - k - 1}{j} a_j.$$ -/
theorem tsum_factorial_mul_zeta_sub_one_le {m k : ℕ} (hk : k + 2 ≤ m) :
    (m.factorial : ℝ) / ((k + 1).factorial : ℝ) *
        (∑' j : ℕ,
          ((k + j + 1).factorial : ℝ) / ((m + j + 1).factorial : ℝ) *
            ((riemannZeta ((k : ℂ) + (j : ℂ) + 2)).re - 1)) =
      1 / ((k : ℝ) + 1 - (m : ℝ)) -
        1 / ((k : ℝ) + 1) * (m.choose k : ℝ) *
          ((∑ j ∈ Finset.Icc 1 k,
            (riemannZeta ((j : ℂ) + 1)).re / (((m - k + j).choose j) : ℝ)) +
            Real.eulerMascheroniConstant) +
        (m.choose (k + 1) : ℝ) *
          ∑ j ∈ Finset.range (m - k - 1),
            ((m - k - 1).choose j : ℝ) * bernoulliLogGammaSeq j := by
  rw [← fractionalMoment_pow_eq_tsum k m, ← monomialFractionalMoment_def k m,
    monomialFractionalMoment_le hk]

private lemma bernoulliLogGammaSeq_zero_eq_log_sqrt :
    bernoulliLogGammaSeq 0 = Real.log (Real.sqrt (2 * Real.pi)) := by
  rw [bernoulliLogGammaSeq_zero, deriv_riemannZeta_zero, Real.log_sqrt (by positivity)]
  have hlog : (Complex.log (2 * (Real.pi : ℂ))).re = Real.log (2 * Real.pi) := by
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [← h2pi, ← Complex.ofReal_log (by positivity), Complex.ofReal_re]
  simp only [neg_div, Complex.neg_re, Complex.div_ofNat_re, hlog]
  ring

private lemma bernoulliLogGammaSeq_zero_add_two_mul_one :
    bernoulliLogGammaSeq 0 + 2 * bernoulliLogGammaSeq 1 =
      2 / 3 * Real.log (Real.sqrt (2 * Real.pi)) +
        (deriv riemannZeta 2).re / Real.pi ^ 2 - Real.eulerMascheroniConstant / 6 := by
  rw [bernoulliLogGammaSeq_zero_eq_log_sqrt, bernoulliLogGammaSeq_one, bernoulli_two,
    riemannZeta_two, Real.log_sqrt (by positivity)]
  have hz2 : (((Real.pi : ℂ) ^ 2 / 6)).re = Real.pi ^ 2 / 6 := by
    have hpi : ((Real.pi ^ 2 / 6 : ℝ) : ℂ) = (Real.pi : ℂ) ^ 2 / 6 := by push_cast; rfl
    rw [← hpi, Complex.ofReal_re]
  rw [hz2]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  norm_num
  field_simp [hpi_ne]
  ring

private lemma choose_sub_one_cast {m : ℕ} (hm : 1 ≤ m) : (m.choose (m - 1) : ℝ) = (m : ℝ) := by
  have h : m.choose (m - 1) = m := by
    rw [Nat.choose_symm hm, Nat.choose_one_right]
  exact_mod_cast h

private lemma choose_sub_two_cast {m : ℕ} (hm : 2 ≤ m) :
    (m.choose (m - 2) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have hsym : m.choose (m - 2) = m.choose 2 := by
    rw [← Nat.choose_symm hm]
  rw [hsym, Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self m).two_dvd (by norm_num)]
  have hm1 : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
    simpa using Nat.cast_sub (show 1 ≤ m by omega)
  push_cast
  rw [hm1]

private lemma choose_sub_three_cast {m : ℕ} (hm : 3 ≤ m) :
    (m.choose (m - 3) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := by
  have hc : (m.choose (m - 3) : ℝ) * ((m - 3).factorial : ℝ) * (3 : ℕ).factorial =
      (m.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m - 3 ≤ m)
    rw [show m - (m - 3) = 3 by omega] at h
    exact_mod_cast h
  have hm1 : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
    simpa using Nat.cast_sub (show 1 ≤ m by omega)
  have hm2 : (((m - 2 : ℕ) : ℝ)) = (m : ℝ) - 2 := by
    simpa using Nat.cast_sub (show 2 ≤ m by omega)
  have hfac1 : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    have e1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [e1, Nat.factorial_succ, Nat.cast_mul,
      show (((m - 1 + 1 : ℕ) : ℝ)) = (m : ℝ) by exact_mod_cast e1.symm]
  have hfac2 : ((m - 1).factorial : ℝ) = ((m : ℝ) - 1) * ((m - 2).factorial : ℝ) := by
    have e2 : m - 1 = (m - 2) + 1 := by omega
    conv_lhs => rw [e2, Nat.factorial_succ, Nat.cast_mul,
      show (((m - 2 + 1 : ℕ) : ℝ)) = (m : ℝ) - 1 by rw [← e2, hm1]]
  have hfac3 : ((m - 2).factorial : ℝ) = ((m : ℝ) - 2) * ((m - 3).factorial : ℝ) := by
    have e3 : m - 2 = (m - 3) + 1 := by omega
    conv_lhs => rw [e3, Nat.factorial_succ, Nat.cast_mul,
      show (((m - 3 + 1 : ℕ) : ℝ)) = (m : ℝ) - 2 by rw [← e3, hm2]]
  have hfac : (m.factorial : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m - 3).factorial : ℝ) := by
    rw [hfac1, hfac2, hfac3]
    ring
  have hm3f_ne : ((m - 3).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3f : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  have hmul : (m.choose (m - 3) : ℝ) * (((m - 3).factorial : ℝ) * 6) =
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) * (((m - 3).factorial : ℝ) * 6) := by
    calc
      (m.choose (m - 3) : ℝ) * (((m - 3).factorial : ℝ) * 6)
        = (m.choose (m - 3) : ℝ) * ((m - 3).factorial : ℝ) * (3 : ℕ).factorial := by
          rw [h3f]; ring
      _ = (m.factorial : ℝ) := hc
      _ = ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) * (((m - 3).factorial : ℝ) * 6) := by
          rw [hfac]; ring
  exact mul_right_cancel₀ (mul_ne_zero hm3f_ne (by norm_num)) hmul

private lemma choose_add_two_cast (j : ℕ) :
    (((j + 2).choose j : ℝ)) = ((j : ℝ) + 2) * ((j : ℝ) + 1) / 2 := by
  have hsym : (j + 2).choose j = (j + 2).choose 2 := by
    rw [← Nat.choose_symm (by omega : 2 ≤ j + 2), show j + 2 - 2 = j by omega]
  rw [hsym, Nat.choose_two_right,
    Nat.cast_div (Nat.even_mul_pred_self (j + 2)).two_dvd (by norm_num)]
  push_cast
  ring

private lemma choose_add_three_cast (j : ℕ) :
    (((j + 3).choose j : ℝ)) = ((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1) / 6 := by
  have hsym : (j + 3).choose j = (j + 3).choose 3 := by
    rw [← Nat.choose_symm (by omega : 3 ≤ j + 3), show j + 3 - 3 = j by omega]
  rw [hsym]
  have hc : (((j + 3).choose 3 : ℝ)) * (3 : ℕ).factorial * (j.factorial : ℝ) =
      ((j + 3).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ j + 3)
    rw [show j + 3 - 3 = j by omega] at h
    exact_mod_cast h
  have hfac : ((j + 3).factorial : ℝ) =
      ((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3f : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  have hmul : (((j + 3).choose 3 : ℝ)) * (6 * (j.factorial : ℝ)) =
      (((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1) / 6) * (6 * (j.factorial : ℝ)) := by
    calc
      (((j + 3).choose 3 : ℝ)) * (6 * (j.factorial : ℝ))
        = (((j + 3).choose 3 : ℝ)) * (3 : ℕ).factorial * (j.factorial : ℝ) := by
          rw [h3f]; ring
      _ = ((j + 3).factorial : ℝ) := hc
      _ = (((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1) / 6) * (6 * (j.factorial : ℝ)) := by
          rw [hfac]; ring
  exact mul_right_cancel₀ (mul_ne_zero (by norm_num) hjf_ne) hmul

/-- Special case $k = m - 2$ ($m \ge 2$) of the shifted zeta-series corollary:
$$\sum_{j=0}^\infty \frac{\mathrm{Re}\,\zeta(m + j) - 1}{(m + j + 1)(m + j)} =
  -\frac{1}{m} + \log\sqrt{2\pi} - \frac{\gamma}{2} -
  \sum_{n=2}^{m-1} \frac{\mathrm{Re}\,\zeta(n)}{n(n + 1)}.$$ -/
theorem tsum_zeta_sub_one_div_mul_pred {m : ℕ} (hm : 2 ≤ m) :
    (∑' j : ℕ,
      ((riemannZeta ((m : ℂ) + (j : ℂ))).re - 1) /
        (((m : ℝ) + (j : ℝ) + 1) * ((m : ℝ) + (j : ℝ)))) =
      -(1 / (m : ℝ)) + Real.log (Real.sqrt (2 * Real.pi)) -
        Real.eulerMascheroniConstant / 2 -
        ∑ n ∈ Finset.Icc 2 (m - 1), (riemannZeta (n : ℂ)).re / ((n : ℝ) * ((n : ℝ) + 1)) := by
  have h := tsum_factorial_mul_zeta_sub_one_le (m := m) (k := m - 2) (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm_cast : (((m - 2 : ℕ) : ℝ)) = (m : ℝ) - 2 := by simpa using Nat.cast_sub hm
  have hlhs : (m.factorial : ℝ) / ((m - 2 + 1).factorial : ℝ) *
      (∑' j : ℕ,
        ((m - 2 + j + 1).factorial : ℝ) / ((m + j + 1).factorial : ℝ) *
          ((riemannZeta (((m - 2 : ℕ) : ℂ) + (j : ℂ) + 2)).re - 1)) =
      (m : ℝ) * ∑' j : ℕ,
        ((riemannZeta ((m : ℂ) + (j : ℂ))).re - 1) /
          (((m : ℝ) + (j : ℝ) + 1) * ((m : ℝ) + (j : ℝ))) := by
    have hpref : (m.factorial : ℝ) / ((m - 2 + 1).factorial : ℝ) = (m : ℝ) := by
      have hm1 : m = (m - 1) + 1 := by omega
      have hsub_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnum : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
        conv_lhs => rw [hm1, Nat.factorial_succ, Nat.cast_mul,
          show (((m - 1 + 1 : ℕ) : ℝ)) = (m : ℝ) by exact_mod_cast hm1.symm]
      have hden_eq : ((m - 2 + 1).factorial : ℝ) = ((m - 1).factorial : ℝ) :=
        congr_arg (fun n : ℕ ↦ (n.factorial : ℝ)) (by omega)
      rw [hden_eq, hnum]
      field_simp [hsub_ne]
    rw [hpref]
    congr 1
    refine tsum_congr fun j ↦ ?_
    have harg : (((m - 2 : ℕ) : ℂ)) + (j : ℂ) + 2 = (m : ℂ) + (j : ℂ) := by
      have h1 : (((m - 2 + 2 : ℕ) : ℂ)) = (m : ℂ) := by exact_mod_cast (show m - 2 + 2 = m by omega)
      push_cast at h1
      linear_combination h1
    have hnum_idx : m - 2 + j + 1 = m + j - 1 := by omega
    have hden1 : m + j + 1 = (m + j) + 1 := by omega
    have hden2 : m + j = (m + j - 1) + 1 := by omega
    have hcast1 : (((m + j + 1 : ℕ) : ℝ)) = (m : ℝ) + (j : ℝ) + 1 := by push_cast; ring
    have hcast2 : (((m + j - 1 + 1 : ℕ) : ℝ)) = (m : ℝ) + (j : ℝ) := by
      rw [← hden2]; push_cast; ring
    have hfac_ne : ((m + j - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [harg, hnum_idx, hden1, Nat.factorial_succ (m + j), Nat.cast_mul, hcast1,
      hden2, Nat.factorial_succ (m + j - 1), Nat.cast_mul, hcast2,
      show m + j - 1 + 1 - 1 = m + j - 1 by omega]
    field_simp [hfac_ne, show (m : ℝ) + (j : ℝ) + 1 ≠ 0 by positivity,
      show (m : ℝ) + (j : ℝ) ≠ 0 by positivity]
  have hrhs_c1 : 1 / (((m - 2 : ℕ) : ℝ) + 1) * (m.choose (m - 2) : ℝ) = (m : ℝ) / 2 := by
    rw [hm_cast, choose_sub_two_cast hm, show (m : ℝ) - 2 + 1 = (m : ℝ) - 1 by ring]
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    field_simp [hm1_ne]
  have hrhs_sum : (∑ j ∈ Finset.Icc 1 (m - 2),
      (riemannZeta ((j : ℂ) + 1)).re / (((m - (m - 2) + j).choose j) : ℝ)) =
      2 * ∑ n ∈ Finset.Icc 2 (m - 1), (riemannZeta (n : ℂ)).re / ((n : ℝ) * ((n : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ heq; omega
    · intro n hn; rw [Finset.mem_Icc] at hn
      exact ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [show m - (m - 2) + j = j + 2 by omega, choose_add_two_cast j]
      push_cast
      field_simp [show (j : ℝ) + 1 ≠ 0 by positivity, show (j : ℝ) + 2 ≠ 0 by positivity]
      ring
  have hrhs_tail : (m.choose (m - 2 + 1) : ℝ) *
      (∑ j ∈ Finset.range (m - (m - 2) - 1),
        ((m - (m - 2) - 1).choose j : ℝ) * bernoulliLogGammaSeq j) =
      (m : ℝ) * Real.log (Real.sqrt (2 * Real.pi)) := by
    rw [show m - 2 + 1 = m - 1 by omega, show m - (m - 2) - 1 = 1 by omega,
      Finset.range_one, Finset.sum_singleton]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, bernoulliLogGammaSeq_zero_eq_log_sqrt,
      choose_sub_one_cast (by omega : 1 ≤ m)]
  rw [hlhs, hrhs_c1, hrhs_sum, hrhs_tail, hm_cast] at h
  rw [show (m : ℝ) - 2 + 1 - (m : ℝ) = -1 by ring, div_neg, div_one] at h
  have hmul : (m : ℝ) * ∑' j : ℕ,
      ((riemannZeta ((m : ℂ) + (j : ℂ))).re - 1) /
        (((m : ℝ) + (j : ℝ) + 1) * ((m : ℝ) + (j : ℝ))) =
      (m : ℝ) * (-(1 / (m : ℝ)) + Real.log (Real.sqrt (2 * Real.pi)) -
        Real.eulerMascheroniConstant / 2 -
        ∑ n ∈ Finset.Icc 2 (m - 1), (riemannZeta (n : ℂ)).re / ((n : ℝ) * ((n : ℝ) + 1))) := by
    rw [h]
    field_simp [hm_ne]
    ring
  exact mul_left_cancel₀ hm_ne hmul

/-- Special case $k = m - 3$ ($m \ge 3$) of the shifted zeta-series corollary:
$$\sum_{j=0}^\infty \frac{\mathrm{Re}\,\zeta(m + j - 1) - 1}{(m + j + 1)(m + j)(m + j - 1)} =
  -\frac{1}{2m(m - 1)} + \frac{\mathrm{Re}\,\zeta'(2)}{2\pi^2} +
  \frac{1}{3}\log\sqrt{2\pi} - \frac{\gamma}{4} -
  \sum_{n=2}^{m-2} \frac{\mathrm{Re}\,\zeta(n)}{n(n + 1)(n + 2)}.$$ -/
theorem tsum_zeta_sub_one_div_mul_pred_two {m : ℕ} (hm : 3 ≤ m) :
    (∑' j : ℕ,
      ((riemannZeta ((m : ℂ) + (j : ℂ) - 1)).re - 1) /
        (((m : ℝ) + (j : ℝ) + 1) * ((m : ℝ) + (j : ℝ)) * ((m : ℝ) + (j : ℝ) - 1))) =
      -(1 / (2 * (m : ℝ) * ((m : ℝ) - 1))) + (deriv riemannZeta 2).re / (2 * Real.pi ^ 2) +
        1 / 3 * Real.log (Real.sqrt (2 * Real.pi)) - Real.eulerMascheroniConstant / 4 -
        ∑ n ∈ Finset.Icc 2 (m - 2),
          (riemannZeta (n : ℂ)).re / ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have h := tsum_factorial_mul_zeta_sub_one_le (m := m) (k := m - 3) (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hm_cast : (((m - 3 : ℕ) : ℝ)) = (m : ℝ) - 3 := by simpa using Nat.cast_sub hm
  have hlhs : (m.factorial : ℝ) / ((m - 3 + 1).factorial : ℝ) *
      (∑' j : ℕ,
        ((m - 3 + j + 1).factorial : ℝ) / ((m + j + 1).factorial : ℝ) *
          ((riemannZeta (((m - 3 : ℕ) : ℂ) + (j : ℂ) + 2)).re - 1)) =
      ((m : ℝ) * ((m : ℝ) - 1)) * ∑' j : ℕ,
        ((riemannZeta ((m : ℂ) + (j : ℂ) - 1)).re - 1) /
          (((m : ℝ) + (j : ℝ) + 1) * ((m : ℝ) + (j : ℝ)) * ((m : ℝ) + (j : ℝ) - 1)) := by
    have hpref : (m.factorial : ℝ) / ((m - 3 + 1).factorial : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      have hcast1 : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
        simpa using Nat.cast_sub (show 1 ≤ m by omega)
      have hfac1 : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
        have hm1 : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm1, Nat.factorial_succ, Nat.cast_mul,
          show (((m - 1 + 1 : ℕ) : ℝ)) = (m : ℝ) by exact_mod_cast hm1.symm]
      have hfac2 : ((m - 1).factorial : ℝ) = ((m : ℝ) - 1) * ((m - 2).factorial : ℝ) := by
        have hm2 : m - 1 = (m - 2) + 1 := by omega
        conv_lhs => rw [hm2, Nat.factorial_succ, Nat.cast_mul,
          show (((m - 2 + 1 : ℕ) : ℝ)) = (m : ℝ) - 1 by rw [← hm2, hcast1]]
      have hsub_ne : ((m - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hden_eq : ((m - 3 + 1).factorial : ℝ) = ((m - 2).factorial : ℝ) :=
        congr_arg (fun n : ℕ ↦ (n.factorial : ℝ)) (by omega)
      rw [hden_eq, hfac1, hfac2]
      field_simp [hsub_ne]
    rw [hpref]
    congr 1
    refine tsum_congr fun j ↦ ?_
    have harg : (((m - 3 : ℕ) : ℂ)) + (j : ℂ) + 2 = (m : ℂ) + (j : ℂ) - 1 := by
      have h1 : (((m - 3 + 3 : ℕ) : ℂ)) = (m : ℂ) := by exact_mod_cast (show m - 3 + 3 = m by omega)
      push_cast at h1
      linear_combination h1
    have hnum_idx : m - 3 + j + 1 = m + j - 2 := by omega
    have hden1 : m + j + 1 = (m + j) + 1 := by omega
    have hden2 : m + j = (m + j - 1) + 1 := by omega
    have hden3 : m + j - 1 = (m + j - 2) + 1 := by omega
    have hcast1 : (((m + j + 1 : ℕ) : ℝ)) = (m : ℝ) + (j : ℝ) + 1 := by push_cast; ring
    have hcast2 : (((m + j - 1 + 1 : ℕ) : ℝ)) = (m : ℝ) + (j : ℝ) := by
      rw [← hden2]; push_cast; ring
    have hcast3 : (((m + j - 2 + 1 : ℕ) : ℝ)) = (m : ℝ) + (j : ℝ) - 1 := by
      have h1 : (((m + j - 2 + 1 + 1 : ℕ) : ℝ)) = (m : ℝ) + (j : ℝ) := by
        rw [show m + j - 2 + 1 + 1 = m + j by omega]; push_cast; ring
      push_cast at h1 ⊢
      linarith
    have hfac_ne : ((m + j - 2).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [harg, hnum_idx, hden1, Nat.factorial_succ (m + j), Nat.cast_mul, hcast1,
      hden2, Nat.factorial_succ (m + j - 1), Nat.cast_mul, hcast2,
      hden3, Nat.factorial_succ (m + j - 2), Nat.cast_mul, hcast3,
      show m + j - 2 + 1 + 1 - 2 = m + j - 2 by omega]
    field_simp [hfac_ne, show (m : ℝ) + (j : ℝ) + 1 ≠ 0 by positivity,
      show (m : ℝ) + (j : ℝ) ≠ 0 by positivity,
      show (m : ℝ) + (j : ℝ) - 1 ≠ 0 by
        have : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith]
  have hrhs_c1 : 1 / (((m - 3 : ℕ) : ℝ) + 1) * (m.choose (m - 3) : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) / 6 := by
    rw [hm_cast, choose_sub_three_cast hm, show (m : ℝ) - 3 + 1 = (m : ℝ) - 2 by ring]
    have hm2_ne : (m : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    field_simp [hm2_ne]
  have hrhs_sum : (∑ j ∈ Finset.Icc 1 (m - 3),
      (riemannZeta ((j : ℂ) + 1)).re / (((m - (m - 3) + j).choose j) : ℝ)) =
      6 * ∑ n ∈ Finset.Icc 2 (m - 2),
        (riemannZeta (n : ℂ)).re / ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ heq; omega
    · intro n hn; rw [Finset.mem_Icc] at hn
      exact ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [show m - (m - 3) + j = j + 3 by omega, choose_add_three_cast j]
      push_cast
      field_simp [show (j : ℝ) + 1 ≠ 0 by positivity, show (j : ℝ) + 2 ≠ 0 by positivity,
        show (j : ℝ) + 3 ≠ 0 by positivity]
      ring
  have hrhs_tail : (m.choose (m - 3 + 1) : ℝ) *
      (∑ j ∈ Finset.range (m - (m - 3) - 1),
        ((m - (m - 3) - 1).choose j : ℝ) * bernoulliLogGammaSeq j) =
      ((m : ℝ) * ((m : ℝ) - 1) / 2) *
        (2 / 3 * Real.log (Real.sqrt (2 * Real.pi)) +
          (deriv riemannZeta 2).re / Real.pi ^ 2 - Real.eulerMascheroniConstant / 6) := by
    rw [show m - 3 + 1 = m - 2 by omega, show m - (m - 3) - 1 = 2 by omega,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_one_right,
      Nat.cast_ofNat, bernoulliLogGammaSeq_zero_add_two_mul_one,
      choose_sub_two_cast (by omega : 2 ≤ m)]
  rw [hlhs, hrhs_c1, hrhs_sum, hrhs_tail, hm_cast] at h
  rw [show (m : ℝ) - 3 + 1 - (m : ℝ) = -2 by ring] at h
  have hprod_ne : (m : ℝ) * ((m : ℝ) - 1) ≠ 0 := mul_ne_zero hm_ne hm1_ne
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmul : ((m : ℝ) * ((m : ℝ) - 1)) * ∑' j : ℕ,
      ((riemannZeta ((m : ℂ) + (j : ℂ) - 1)).re - 1) /
        (((m : ℝ) + (j : ℝ) + 1) * ((m : ℝ) + (j : ℝ)) * ((m : ℝ) + (j : ℝ) - 1)) =
      ((m : ℝ) * ((m : ℝ) - 1)) *
        (-(1 / (2 * (m : ℝ) * ((m : ℝ) - 1))) + (deriv riemannZeta 2).re / (2 * Real.pi ^ 2) +
          1 / 3 * Real.log (Real.sqrt (2 * Real.pi)) - Real.eulerMascheroniConstant / 4 -
          ∑ n ∈ Finset.Icc 2 (m - 2),
            (riemannZeta (n : ℂ)).re / ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
    rw [h]
    field_simp [hm_ne, hm1_ne, hpi_ne]
    ring
  exact mul_left_cancel₀ hprod_ne hmul

/-! ### Remark 2: Hermite's fractional-part identity and integrals -/

/-- Hermite's fractional-part identity: for $n \ge 1$ and $x \in \mathbb{R}$,
$$\sum_{j=0}^{n-1} \left\{x + \frac{j}{n}\right\} = \{nx\} + \frac{n - 1}{2}.$$ -/
theorem sum_fract_add_div (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    (∑ j ∈ Finset.range n, Int.fract (x + (j : ℝ) / (n : ℝ))) =
      Int.fract ((n : ℝ) * x) + ((n : ℝ) - 1) / 2 := by
  simp only [Int.fract, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.sum_div, ← Int.cast_sum, Int.sum_floor_add_div]
  have hid : (∑ j ∈ Finset.range n, (j : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hnat : (∑ j ∈ Finset.range n, j) * 2 = n * (n - 1) := Finset.sum_range_id_mul_two n
    have hcast : (((∑ j ∈ Finset.range n, j) * 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hn] at hcast
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [hid]
  field_simp [hn_ne]
  ring

/-- Integral evaluation derived from Hermite's identity for $n, k \ge 1$:
$$\int_0^n x^k \sum_{j=0}^{n-1} \left\{\frac{1}{x} + \frac{j}{n}\right\}\,dx =
  n^{k+1}\left(\frac{1}{k} + \frac{n - 1 - 2\,\mathrm{Re}\,\zeta(k + 1)}{2(k + 1)}\right).$$ -/
theorem integral_pow_mul_sum_fract_inv (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (∫ x in (0 : ℝ)..(n : ℝ), x ^ k * ∑ j ∈ Finset.range n, Int.fract (1 / x + (j : ℝ) / (n : ℝ))) =
      (n : ℝ) ^ (k + 1) *
        (1 / (k : ℝ) +
          ((n : ℝ) - 1 - 2 * (riemannZeta ((k : ℂ) + 1)).re) / (2 * ((k : ℝ) + 1))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  simp_rw [sum_fract_add_div n hn]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun x : ℝ ↦ x ^ k * (Int.fract ((n : ℝ) * (1 / x)) + ((n : ℝ) - 1) / 2))
    hn_ne (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have hcongr : (∫ t in (0 : ℝ)..1,
      ((n : ℝ) * t) ^ k * (Int.fract ((n : ℝ) * (1 / ((n : ℝ) * t))) + ((n : ℝ) - 1) / 2)) =
      (n : ℝ) ^ k * ∫ t in (0 : ℝ)..1,
        (t ^ k * Int.fract (1 / t) + ((n : ℝ) - 1) / 2 * t ^ k) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le zero_le_one] at ht
    have ht_ne : t ≠ 0 := ht.1.ne'
    have harg : (n : ℝ) * (1 / ((n : ℝ) * t)) = 1 / t := by field_simp [hn_ne, ht_ne]
    rw [harg, mul_pow]
    ring
  have hii1 : IntervalIntegrable (fun t : ℝ ↦ t ^ k * Int.fract (1 / t)) volume 0 1 := by
    simpa using intervalIntegrable_fractionalMoment_of_continuousOn k continuousOn_id
  have hii2 : IntervalIntegrable (fun t : ℝ ↦ ((n : ℝ) - 1) / 2 * t ^ k) volume 0 1 :=
    (continuous_const.mul (continuous_pow k)).intervalIntegrable 0 1
  have hmom1 : (∫ t in (0 : ℝ)..1, t ^ k * Int.fract (1 / t)) =
      1 / (k : ℝ) - (riemannZeta ((k : ℂ) + 1)).re / ((k : ℝ) + 1) := by
    have h1 := monomialFractionalMoment_ge (m := 1) (k := k) le_rfl hk
    rw [monomialFractionalMoment_def, fractionalMoment_def] at h1
    simp only [pow_one, Nat.cast_one, add_sub_cancel_right, Nat.choose_one_right] at h1
    rw [show k - 1 + 1 = k by omega, Finset.Icc_self, Finset.sum_singleton,
      choose_sub_one_cast hk] at h1
    rw [h1]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk_ne, hk1_ne]
  have hpoly : (∫ t in (0 : ℝ)..1, ((n : ℝ) - 1) / 2 * t ^ k) =
      ((n : ℝ) - 1) / (2 * ((k : ℝ) + 1)) := by
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero k), sub_zero]
    field_simp [hk1_ne]
  rw [hcongr, intervalIntegral.integral_add hii1 hii2, hmom1, hpoly] at hsub
  have hinv : (n : ℝ) * ((n : ℝ)⁻¹ * ∫ x in (0 : ℝ)..(n : ℝ),
      x ^ k * (Int.fract ((n : ℝ) * (1 / x)) + ((n : ℝ) - 1) / 2)) =
      ∫ x in (0 : ℝ)..(n : ℝ), x ^ k * (Int.fract ((n : ℝ) * (1 / x)) + ((n : ℝ) - 1) / 2) := by
    rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  rw [← hinv, ← hsub, pow_succ']
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk_ne, hk1_ne]
  ring

/-- Integral evaluation derived from Hermite's identity for $n \ge 1$:
$$\int_0^n \sum_{j=0}^{n-1} \left\{\frac{1}{x} + \frac{j}{n}\right\}\,dx =
  n\left(\frac{n + 1}{2} - \gamma\right).$$ -/
theorem integral_sum_fract_inv (n : ℕ) (hn : 1 ≤ n) :
    (∫ x in (0 : ℝ)..(n : ℝ), ∑ j ∈ Finset.range n, Int.fract (1 / x + (j : ℝ) / (n : ℝ))) =
      (n : ℝ) * (((n : ℝ) + 1) / 2 - Real.eulerMascheroniConstant) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  simp_rw [sum_fract_add_div n hn]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun x : ℝ ↦ Int.fract ((n : ℝ) * (1 / x)) + ((n : ℝ) - 1) / 2)
    hn_ne (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have hcongr : (∫ t in (0 : ℝ)..1,
      (Int.fract ((n : ℝ) * (1 / ((n : ℝ) * t))) + ((n : ℝ) - 1) / 2)) =
      ∫ t in (0 : ℝ)..1, (Int.fract (1 / t) + ((n : ℝ) - 1) / 2) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le zero_le_one] at ht
    have ht_ne : t ≠ 0 := ht.1.ne'
    have harg : (n : ℝ) * (1 / ((n : ℝ) * t)) = 1 / t := by field_simp [hn_ne, ht_ne]
    rw [harg]
  have hii1 : IntervalIntegrable (fun t : ℝ ↦ Int.fract (1 / t)) volume 0 1 := by
    simpa using intervalIntegrable_fractionalMoment_of_continuousOn 0 continuousOn_id
  have hii2 : IntervalIntegrable (fun _ : ℝ ↦ ((n : ℝ) - 1) / 2) volume 0 1 :=
    intervalIntegrable_const
  have hmom0 : (∫ t in (0 : ℝ)..1, Int.fract (1 / t)) = 1 - Real.eulerMascheroniConstant := by
    have h1 := monomialFractionalMoment_pred (m := 1) le_rfl
    rw [monomialFractionalMoment_def, fractionalMoment_def] at h1
    simp only [Nat.sub_self, pow_zero, one_mul, pow_one,
      Finset.Icc_eq_empty_of_lt (by omega : 0 < 1)] at h1
    have hh1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic]
    rw [hh1] at h1
    simpa using h1
  rw [hcongr, intervalIntegral.integral_add hii1 hii2, hmom0, intervalIntegral.integral_const,
    sub_zero, one_smul] at hsub
  have hinv : (n : ℝ) * ((n : ℝ)⁻¹ * ∫ x in (0 : ℝ)..(n : ℝ),
      (Int.fract ((n : ℝ) * (1 / x)) + ((n : ℝ) - 1) / 2)) =
      ∫ x in (0 : ℝ)..(n : ℝ), (Int.fract ((n : ℝ) * (1 / x)) + ((n : ℝ) - 1) / 2) := by
    rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  rw [← hinv, ← hsub]
  ring

/-! ### Remark 3: Furdui's double integral -/

private lemma integrableOn_fract_div_pow_mul (m k : ℕ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ Int.fract (p.1 / p.2) ^ m * Int.fract (p.2 / p.1) ^ k)
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
  have hmeas : Measurable
      (fun p : ℝ × ℝ ↦ Int.fract (p.1 / p.2) ^ m * Int.fract (p.2 / p.1) ^ k) :=
    ((measurable_fract.comp (measurable_fst.div measurable_snd)).pow_const m).mul
      ((measurable_fract.comp (measurable_snd.div measurable_fst)).pow_const k)
  refine Measure.integrableOn_of_bounded (M := 1) ?_ hmeas.aestronglyMeasurable ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
      one_mul]
    exact ENNReal.one_ne_top
  · refine ae_of_all _ fun p ↦ ?_
    have h1 : 0 ≤ Int.fract (p.1 / p.2) ^ m := pow_nonneg (Int.fract_nonneg _) m
    have h2 : 0 ≤ Int.fract (p.2 / p.1) ^ k := pow_nonneg (Int.fract_nonneg _) k
    have h1_le : Int.fract (p.1 / p.2) ^ m ≤ 1 :=
      pow_le_one₀ (Int.fract_nonneg _) (Int.fract_lt_one _).le
    have h2_le : Int.fract (p.2 / p.1) ^ k ≤ 1 :=
      pow_le_one₀ (Int.fract_nonneg _) (Int.fract_lt_one _).le
    rw [Real.norm_of_nonneg (mul_nonneg h1 h2)]
    nlinarith

private lemma setIntegral_lower_triangle_fract_div (m k : ℕ) :
    (∫ p : ℝ × ℝ in {p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 | p.1 < p.2},
      Int.fract (p.1 / p.2) ^ m * Int.fract (p.2 / p.1) ^ k) =
      monomialFractionalMoment m k / 2 := by
  let S : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  let T : Set (ℝ × ℝ) := {p ∈ S | p.1 < p.2}
  let F : ℝ × ℝ → ℝ := fun p ↦ Int.fract (p.1 / p.2) ^ m * Int.fract (p.2 / p.1) ^ k
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hT_meas : MeasurableSet T :=
    hS_meas.inter (measurableSet_lt measurable_fst measurable_snd)
  have hST_ind : S.indicator (T.indicator F) = T.indicator F := by
    rw [indicator_indicator, inter_eq_right.mpr fun p (h : p ∈ T) ↦ h.1]
  have hint_ind : IntegrableOn (T.indicator F) S (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrableOn_fract_div_pow_mul m k).indicator hT_meas
  have h_eq : (∫ x : ℝ × ℝ, T.indicator F x) = ∫ z in S, T.indicator F z := by
    rw [← hST_ind, integral_indicator hS_meas, hST_ind]
  have hswap_meas : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have hpre_S : Prod.swap ⁻¹' S = S := by ext ⟨x, y⟩; simp [S]
  have hfub0 := hswap_meas.setIntegral_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding (T.indicator F) (s := S)
  rw [hpre_S, ← Measure.volume_eq_prod] at hfub0
  have hint_ind_swap : IntegrableOn (fun z : ℝ × ℝ ↦ T.indicator F z.swap) S
      (volume.prod volume) := by
    have h := hswap_meas.integrableOn_comp_preimage
      MeasurableEquiv.prodComm.measurableEmbedding (s := S) (f := T.indicator F)
    rw [hpre_S] at h
    exact h.mpr hint_ind
  have hfub := MeasureTheory.setIntegral_prod (μ := volume) (ν := volume)
    (fun z : ℝ × ℝ ↦ T.indicator F z.swap) hint_ind_swap
  rw [← Measure.volume_eq_prod] at hfub
  rw [← integral_indicator hT_meas, h_eq, ← hfub0, hfub]
  simp only [Prod.swap_prod_mk]
  have hinner : ∀ y ∈ Ioc (0 : ℝ) 1,
      (∫ x in Ioc (0 : ℝ) 1, T.indicator F (x, y)) = y * monomialFractionalMoment m k := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hy1 : y ≤ 1 := hy.2
    have hslice : (∫ x in Ioc (0 : ℝ) 1, T.indicator F (x, y)) =
        ∫ x in (0 : ℝ)..y, (x / y) ^ m * Int.fract (y / x) ^ k := by
      have hae_ne : ∀ᵐ x ∂volume, x ≠ y :=
        ae_iff.mpr (by simp [measure_singleton y])
      have hind_eq : ∀ᵐ x ∂volume, x ∈ Ioc (0 : ℝ) 1 →
          T.indicator F (x, y) = (Ioc (0 : ℝ) y).indicator
            (fun x : ℝ ↦ (x / y) ^ m * Int.fract (y / x) ^ k) x := by
        refine hae_ne.mono fun x hne hx ↦ ?_
        by_cases hxy : x < y
        · have hxT : (x, y) ∈ T := ⟨⟨hx, hy⟩, hxy⟩
          have hxy_mem : x ∈ Ioc (0 : ℝ) y := ⟨hx.1, hxy.le⟩
          rw [indicator_of_mem hxT, indicator_of_mem hxy_mem]
          dsimp [F]
          rw [Int.fract_eq_self.mpr ⟨div_nonneg hx.1.le hy0.le, (div_lt_one hy0).mpr hxy⟩]
        · have hxT : (x, y) ∉ T := fun h ↦ hxy h.2
          have hxy_mem : x ∉ Ioc (0 : ℝ) y := fun h ↦ hxy (lt_of_le_of_ne h.2 hne)
          rw [indicator_of_notMem hxT, indicator_of_notMem hxy_mem]
      rw [setIntegral_congr_ae measurableSet_Ioc hind_eq,
        setIntegral_indicator (measurableSet_Ioc (a := (0 : ℝ)) (b := y)),
        inter_eq_right.mpr (Ioc_subset_Ioc_right hy1),
        ← intervalIntegral.integral_of_le hy0.le]
    rw [hslice]
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun x : ℝ ↦ (x / y) ^ m * Int.fract (y / x) ^ k)
      hy0.ne' (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hsub
    have hcongr : (∫ t in (0 : ℝ)..1, ((y * t) / y) ^ m * Int.fract (y / (y * t)) ^ k) =
        monomialFractionalMoment m k := by
      rw [monomialFractionalMoment_def, fractionalMoment_def]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [uIoc_of_le zero_le_one] at ht
      have ht_ne : t ≠ 0 := ht.1.ne'
      have h1 : y * t / y = t := by field_simp [hy0.ne']
      have h2 : y / (y * t) = 1 / t := by field_simp [hy0.ne', ht_ne]
      rw [h1, h2]
    rw [hcongr] at hsub
    have hinv : y * (y⁻¹ * ∫ x in (0 : ℝ)..y, (x / y) ^ m * Int.fract (y / x) ^ k) =
        ∫ x in (0 : ℝ)..y, (x / y) ^ m * Int.fract (y / x) ^ k := by
      rw [← mul_assoc, mul_inv_cancel₀ hy0.ne', one_mul]
    rw [← hinv, hsub]
  rw [setIntegral_congr_fun measurableSet_Ioc (fun y hy ↦ hinner y hy),
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_mul_const, integral_id, one_pow, zero_pow two_ne_zero]
  ring

/-- Furdui's double integral evaluation over the unit square $(0, 1]^2$:
$$\iint_{(0, 1]^2} \left\{\frac{x}{y}\right\}^m \left\{\frac{y}{x}\right\}^k\,dx\,dy =
  \frac{\mathcal{C}_k^m + \mathcal{C}_m^k}{2}.$$ -/
theorem integral_fract_div_pow_mul_fract_div_pow (m k : ℕ) :
    (∫ p : ℝ × ℝ in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      Int.fract (p.1 / p.2) ^ m * Int.fract (p.2 / p.1) ^ k) =
      (monomialFractionalMoment k m + monomialFractionalMoment m k) / 2 := by
  let S : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  let T₁ : Set (ℝ × ℝ) := {p ∈ S | p.1 < p.2}
  let T₂ : Set (ℝ × ℝ) := {p ∈ S | p.2 < p.1}
  let D : Set (ℝ × ℝ) := {p ∈ S | p.1 = p.2}
  let F : ℝ × ℝ → ℝ := fun p ↦ Int.fract (p.1 / p.2) ^ m * Int.fract (p.2 / p.1) ^ k
  have hT₁_meas : MeasurableSet T₁ :=
    (measurableSet_Ioc.prod measurableSet_Ioc).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hT₂_meas : MeasurableSet T₂ :=
    (measurableSet_Ioc.prod measurableSet_Ioc).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hD_meas : MeasurableSet D :=
    (measurableSet_Ioc.prod measurableSet_Ioc).inter
      (measurableSet_eq_fun measurable_fst measurable_snd)
  have hS_eq : S = T₁ ∪ T₂ ∪ D := by
    ext ⟨x, y⟩
    simp only [S, T₁, T₂, D, mem_union, mem_ofPred_eq]
    constructor
    · intro hxy
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hxy, hlt⟩)
      · exact Or.inr ⟨hxy, rfl⟩
      · exact Or.inl (Or.inr ⟨hxy, hgt⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdisj₁₂ : Disjoint T₁ T₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2
  have hdisj₁₂D : Disjoint (T₁ ∪ T₂) D :=
    Set.disjoint_left.mpr fun p h12 hD ↦ by
      rcases h12 with h1 | h2
      · exact h1.2.ne hD.2
      · exact h2.2.ne' hD.2
  have hD_null : (volume : Measure (ℝ × ℝ)) D = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hD_meas]
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' D) = 0 := fun x ↦
      measure_mono_null (fun y hy ↦ hy.2.symm) (measure_singleton x)
    simp only [hslice, lintegral_const, zero_mul]
  have hint_S : IntegrableOn F S := integrableOn_fract_div_pow_mul m k
  have hint_T₁ : IntegrableOn F T₁ := hint_S.mono_set fun _ h ↦ h.1
  have hint_T₂ : IntegrableOn F T₂ := hint_S.mono_set fun _ h ↦ h.1
  have hint_D : IntegrableOn F D := hint_S.mono_set fun _ h ↦ h.1
  have hint_T₁₂ : IntegrableOn F (T₁ ∪ T₂) := hint_T₁.union hint_T₂
  have hsplit : (∫ p in S, F p) = (∫ p in T₁, F p) + ∫ p in T₂, F p := by
    rw [hS_eq, setIntegral_union hdisj₁₂D hD_meas hint_T₁₂ hint_D,
      setIntegral_union hdisj₁₂ hT₂_meas hint_T₁ hint_T₂, setIntegral_measure_zero F hD_null,
      add_zero]
  have hswap : (∫ p in T₂, F p) =
      ∫ p : ℝ × ℝ in {p ∈ S | p.1 < p.2},
        Int.fract (p.1 / p.2) ^ k * Int.fract (p.2 / p.1) ^ m := by
    have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
        (volume.prod volume) (volume.prod volume) :=
      Measure.measurePreserving_swap
    have hpre : Prod.swap ⁻¹' {p ∈ S | p.1 < p.2} = T₂ := by
      ext ⟨x, y⟩
      simp only [S, T₂, mem_preimage, Prod.swap_prod_mk, mem_prod, mem_ofPred_eq]
      tauto
    have hsym := hmp.setIntegral_preimage_emb (MeasurableEquiv.prodComm.measurableEmbedding)
      (fun p : ℝ × ℝ ↦ Int.fract (p.1 / p.2) ^ k * Int.fract (p.2 / p.1) ^ m)
      (s := {p ∈ S | p.1 < p.2})
    rw [hpre, ← Measure.volume_eq_prod] at hsym
    rw [← hsym]
    refine setIntegral_congr_fun hT₂_meas fun ⟨x, y⟩ _ ↦ ?_
    dsimp [F]
    ring
  rw [hsplit, setIntegral_lower_triangle_fract_div m k, hswap,
    setIntegral_lower_triangle_fract_div k m]
  ring

/-- Iterated interval-integral form of Furdui's double integral evaluation:
$$\int_0^1 \int_0^1 \left\{\frac{x}{y}\right\}^m \left\{\frac{y}{x}\right\}^k\,dx\,dy =
  \frac{\mathcal{C}_k^m + \mathcal{C}_m^k}{2}.$$ -/
theorem intervalIntegral_fract_div_pow_mul_fract_div_pow (m k : ℕ) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      Int.fract (x / y) ^ m * Int.fract (y / x) ^ k) =
      (monomialFractionalMoment k m + monomialFractionalMoment m k) / 2 := by
  have hint_prod : IntegrableOn
      (fun p : ℝ × ℝ ↦ Int.fract (p.2 / p.1) ^ m * Int.fract (p.1 / p.2) ^ k)
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa only [mul_comm] using integrableOn_fract_div_pow_mul k m
  have hfub := MeasureTheory.setIntegral_prod (μ := volume) (ν := volume)
    (fun p : ℝ × ℝ ↦ Int.fract (p.2 / p.1) ^ m * Int.fract (p.1 / p.2) ^ k) hint_prod
  rw [← Measure.volume_eq_prod] at hfub
  have hsym : (∫ z in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      Int.fract (z.2 / z.1) ^ m * Int.fract (z.1 / z.2) ^ k) =
      ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
        Int.fract (p.1 / p.2) ^ m * Int.fract (p.2 / p.1) ^ k := by
    have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
        (volume.prod volume) (volume.prod volume) :=
      Measure.measurePreserving_swap
    have hpre : Prod.swap ⁻¹' (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) =
        Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
      ext ⟨x, y⟩; simp
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.prodComm.measurableEmbedding)
      (fun p : ℝ × ℝ ↦ Int.fract (p.1 / p.2) ^ m * Int.fract (p.2 / p.1) ^ k)
      (s := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)
    rw [hpre, ← Measure.volume_eq_prod] at h
    simp only [Prod.fst_swap, Prod.snd_swap] at h
    rw [h]
  rw [← integral_fract_div_pow_mul_fract_div_pow m k, ← hsym, hfub]
  simp only [intervalIntegral.integral_of_le zero_le_one]

end Papers.arxiv_2110_11643
