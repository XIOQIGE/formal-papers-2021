module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bai-Ni Guo, Dongkyu Lim, and Feng Qi, "Maclaurin's series expansions for positive integer powers
of inverse (hyperbolic) sine and related functions, specific values of partial Bell polynomials,
and two applications", arXiv:2101.10686 (v8), https://arxiv.org/abs/2101.10686v8,
DOI: 10.2298/AADM210401017G. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LogSine
public import Papers.arxiv_2101_10686.InverseSineSeries

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Series Representations of Generalized Log-Sine Functions

This module formalizes the series representations of generalized and basic log-sine integrals
from Bai-Ni Guo, Dongkyu Lim, and Feng Qi (`arXiv:2101.10686v8`) directly on the canonical
carriers `Real.logSine` and `Real.logSineBasic` from
`PaperLib.Analysis.SpecialFunctions.LogSine`. All declarations reside in
`namespace Papers.«arxiv-2101.10686»`:

1. **Davydychev–Kalmykov substitution** (`logSine_eq_integral_sin_half`): for
   $0 < \theta \le \pi$ and $j, k \in \mathbb{N}$,
   $$\mathrm{Ls}_j^{(k)}(\theta)
     = -2^{k+1} \int_0^{\sin(\theta / 2)} \frac{(\arcsin x)^k}{\sqrt{1 - x^2}}
         \ln^{j - k - 1}(2 x)\,dx.$$
2. **Exact poly-logarithmic integral** (`integral_pow_mul_log_pow`, Gradshteyn–Ryzhik 2.722):
   for $b > 0$ and $n, m \in \mathbb{N}$,
   $$\int_0^b x^n (\ln x)^m\,dx
     = b^{n + 1} \sum_{p = 0}^{m} (-1)^p \langle m \rangle_p
         \frac{(\ln b)^{m - p}}{(n + 1)^{p + 1}}.$$
3. **Generalized log-sine series** (`hasSum_logSine` on $0 < \theta < \pi$ in the literal
   printed quotient form, and `hasSum_logSine_Ioc` on the full interval $0 < \theta \le \pi$
   in the unfactored $(\ln \sin(\theta / 2))^{\ell - p}$ form): unified series representation of
   $\mathrm{Ls}_j^{(k)}(\theta)$ in terms of $Q(k + 1, 2q; 2)$.
4. **Basic log-sine series ($k = 0$)** (`hasSum_logSineBasic` on $0 < \theta < \pi$ and
   `hasSum_logSineBasic_Ioc` on $0 < \theta \le \pi$): series representation of
   $\mathrm{Ls}_j(\theta) = \mathrm{Ls}_j^{(0)}(\theta)$.
5. **Endpoint counterexample for the quotient form** (`logSine_paper_at_pi_false`): at
   $\theta = \pi$, $\ln \sin(\pi / 2) = 0$, so the literal printed quotient
   $(\ln \sin(\theta / 2))^\ell / (\ln \sin(\theta / 2))^p$ has a $0 / 0$ indeterminate form for
   $1 \le p \le \ell$ ($j \ge k + 2$); under real division (`0 / 0 = 0`) the printed formula at
   $j = 3, k = 1, \theta = \pi$ omits the $p = \ell = 1$ terms and disagrees with
   $\mathrm{Ls}_3^{(1)}(\pi)$.

## Source correspondence

All references are to `main.tex` (`arXiv:2101.10686v8`):
- `\label{generalized-logsine-dfn}` (lines 108–111): `Real.logSine` (`PaperLib`).
- `\label{logsine-Diff-Part-Two}` (lines 430–433): `logSine_eq_integral_sin_half`.
- `\label{logsine-series-expnsion-thm}`, `\label{logsine-series-expnsion-represent}`
  (lines 415–465): `hasSum_logSine`, `hasSum_logSine_Ioc`, `logSine_paper_at_pi_false`.
- Section 7, fourth remark (lines 814–821): `hasSum_logSineBasic`, `hasSum_logSineBasic_Ioc`.

## Formalization notes

At $\theta = \pi$, $\ln \sin(\pi / 2) = 0$, so factoring $(\ln \sin(\theta / 2))^{\ell - p}$ as
$(\ln \sin(\theta / 2))^\ell / (\ln \sin(\theta / 2))^p$ in
`\label{logsine-series-expnsion-represent}` introduces $0 / 0$ terms whenever $j \ge k + 2$.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2101_10686

open Filter Finset MeasureTheory Real Set
open scoped Nat Topology

/-! ### Poly-logarithmic definite integrals and Davydychev–Kalmykov substitution -/

/-- Right-hand limit $\lim_{x \to 0^+} x^{n + 1} (\ln x)^m = 0$ for all $n, m \in \mathbb{N}$. -/
private lemma tendsto_pow_succ_mul_log_pow_nhdsGT_zero (n m : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ (n + 1) * (log x) ^ m) (𝓝[>] 0) (𝓝 0) := by
  cases m with
  | zero =>
    simp only [pow_zero, mul_one]
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (n + 1)) 0 := (continuous_pow (n + 1)).continuousAt
    have h0 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at ht
  | succ m =>
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
    have h1 := tendsto_log_mul_rpow_nhdsGT_zero hpos
    have hpow := h1.pow (m + 1)
    rw [zero_pow (Nat.succ_ne_zero m)] at hpow
    refine hpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [mul_pow, ← rpow_natCast (x ^ _) (m + 1), ← rpow_mul hx.le]
    have hexp : (((n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) := by
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hm1]
    rw [hexp, rpow_natCast]
    ring

/-- Pointwise bound $|\log x|^m \le 2^m m! x^{-1/2}$ on $0 < x \le 1$. -/
private lemma abs_log_pow_le_rpow_neg_half {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (m : ℕ) :
    |log x| ^ m ≤ (2 : ℝ) ^ m * (m ! : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
  rw [abs_of_nonpos (log_nonpos hx0.le hx1)]
  have hu : 0 ≤ (-log x) / 2 := by
    have : log x ≤ 0 := log_nonpos hx0.le hx1
    linarith
  have hexp : ((-log x) / 2) ^ m / (m ! : ℝ) ≤ exp ((-log x) / 2) := by
    have hsum := sum_le_exp_of_nonneg hu (m + 1)
    exact (Finset.single_le_sum (fun j _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans hsum
  have hrpow : exp ((-log x) / 2) = x ^ (-(1 / 2 : ℝ)) := by
    rw [rpow_def_of_pos hx0]; congr 1; ring
  rw [hrpow, div_pow, div_div, div_le_iff₀ (by positivity)] at hexp
  linarith

/-- Interval integrability of $x \mapsto x^n (\ln x)^m$ on $[0, b]$ for $0 \le b$. -/
theorem intervalIntegrable_pow_mul_log_pow (n m : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ n * (log x) ^ m) volume 0 b := by
  by_cases hb0 : b = 0
  · subst hb0; simp
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb]
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ n * (log x) ^ m)
        (volume.restrict (Ioo 0 b)) := by
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ n * (log x) ^ m) (Ioo 0 b) :=
        (continuousOn_pow n).mul
          ((continuousOn_log.mono fun x (hx : x ∈ Ioo 0 b) ↦ hx.1.ne').pow m)
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    let M : ℝ := max b 1
    have hM1 : 1 ≤ M := le_max_right b 1
    have hbM : b ≤ M := le_max_left b 1
    have hrpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Ioo 0 b) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hb]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (log M) ^ m) (Ioo 0 b) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hdom :=
      ((hrpow_int.const_mul ((2 : ℝ) ^ m * (m ! : ℝ))).add hconst_int).const_mul (b ^ n)
    refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos hx.1]
    have hxn : x ^ n ≤ b ^ n := pow_le_pow_left₀ hx.1.le hx.2.le n
    have hlog_bd : |log x| ^ m ≤
        (2 : ℝ) ^ m * (m ! : ℝ) * x ^ (-(1 / 2 : ℝ)) + (log M) ^ m := by
      rcases le_or_gt x 1 with hx1 | hx1
      · have h1 := abs_log_pow_le_rpow_neg_half hx.1 hx1 m
        have h2 : 0 ≤ (log M) ^ m := pow_nonneg (log_nonneg hM1) m
        linarith
      · rw [abs_of_nonneg (log_nonneg hx1.le)]
        have h1 : (log x) ^ m ≤ (log M) ^ m :=
          pow_le_pow_left₀ (log_nonneg hx1.le) (log_le_log hx.1 (hx.2.le.trans hbM)) m
        have h2 : 0 ≤ (2 : ℝ) ^ m * (m ! : ℝ) * x ^ (-(1 / 2 : ℝ)) :=
          mul_nonneg (by positivity) (rpow_nonneg hx.1.le _)
        linarith
    exact mul_le_mul hxn hlog_bd (pow_nonneg (abs_nonneg _) m) (pow_nonneg hb n)

/-- Interval integrability of $x \mapsto x^n (\ln(2 x))^m$ on $[0, b]$ for $0 \le b$. -/
theorem intervalIntegrable_pow_mul_log_two_mul_pow (n m : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ n * (log (2 * x)) ^ m) volume 0 b := by
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hsum : IntervalIntegrable
        (∑ l ∈ Finset.range (m + 1), fun x : ℝ ↦
          (((m.choose l : ℕ) : ℝ) * (log 2) ^ (m - l)) * (x ^ n * (log x) ^ l))
        volume 0 b :=
      IntervalIntegrable.sum (Finset.range (m + 1)) fun l _ ↦
        (intervalIntegrable_pow_mul_log_pow n l hb).const_mul
          (((m.choose l : ℕ) : ℝ) * (log 2) ^ (m - l))
    refine hsum.congr fun x hx ↦ ?_
    rw [uIoc_of_le hb] at hx
    simp only [Finset.sum_apply]
    rw [log_mul two_ne_zero hx.1.ne', add_comm (log 2) (log x), add_pow, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun l _ ↦ by ring).symm

/-- Exact poly-logarithmic definite integral (Gradshteyn–Ryzhik 2.722):
for all $n, m \in \mathbb{N}$ and $b > 0$,
$$\int_0^b x^n (\ln x)^m\,dx
  = b^{n + 1} \sum_{p = 0}^{m} (-1)^p \langle m \rangle_p
      \frac{(\ln b)^{m - p}}{(n + 1)^{p + 1}},$$
where $\langle m \rangle_p = \mathrm{Nat.descFactorial}\; m\; p$. -/
theorem integral_pow_mul_log_pow (n m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x in (0 : ℝ)..b, x ^ n * (log x) ^ m =
      b ^ (n + 1) *
        ∑ p ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ p * ((m.descFactorial p : ℕ) : ℝ) *
            (log b) ^ (m - p) / (((n : ℝ) + 1) ^ (p + 1)) := by
  let F : ℝ → ℝ := fun x ↦
    x ^ (n + 1) *
      ∑ p ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ p * ((m.descFactorial p : ℕ) : ℝ) *
          (log x) ^ (m - p) / (((n : ℝ) + 1) ^ (p + 1))
  have hderiv : ∀ x ∈ Ioo 0 b, HasDerivAt F (x ^ n * (log x) ^ m) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.1.ne'
    have hpow_d := hasDerivAt_pow (n + 1) x
    have hsum_d : HasDerivAt
        (fun y : ℝ ↦ ∑ p ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ p * ((m.descFactorial p : ℕ) : ℝ) *
            (log y) ^ (m - p) / (((n : ℝ) + 1) ^ (p + 1)))
        (∑ p ∈ Finset.range (m + 1),
          if p = m then 0
          else (-1 : ℝ) ^ p * ((m.descFactorial p : ℕ) : ℝ) *
            (((m - p : ℕ) : ℝ) * (log x) ^ (m - p - 1) * x⁻¹) /
              (((n : ℝ) + 1) ^ (p + 1))) x := by
      refine HasDerivAt.fun_sum fun p hp ↦ ?_
      rw [Finset.mem_range] at hp
      by_cases hpm : p = m
      · subst hpm
        simp only [Nat.sub_self, pow_zero, mul_one, ↓reduceIte]
        exact hasDerivAt_const x _
      · rw [ite_eq_right hpm]
        have hsub_pos : 1 ≤ m - p := by omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hsub_pos
        have hd_log : HasDerivAt (fun y : ℝ ↦ (log y) ^ (m - p))
            (((m - p : ℕ) : ℝ) * (log x) ^ (m - p - 1) * x⁻¹) x := by
          rw [hr]
          convert ((hasDerivAt_log hx0).pow (r + 1)) using 1
        exact (hd_log.const_mul ((-1 : ℝ) ^ p * ((m.descFactorial p : ℕ) : ℝ))).div_const _
    refine (hpow_d.mul hsum_d).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hterm1 :
        (((n + 1 : ℕ) : ℝ) * x ^ n) *
          (∑ p ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ p * ((m.descFactorial p : ℕ) : ℝ) *
              (log x) ^ (m - p) / (((n : ℝ) + 1) ^ (p + 1))) =
        x ^ n * (log x) ^ m +
          ∑ p ∈ Finset.range m,
            x ^ n * ((-1 : ℝ) ^ (p + 1) * ((m.descFactorial (p + 1) : ℕ) : ℝ) *
              (log x) ^ (m - (p + 1)) / (((n : ℝ) + 1) ^ (p + 1))) := by
      rw [Finset.sum_range_succ', mul_add]
      have hp0 : (((n + 1 : ℕ) : ℝ) * x ^ n) *
          ((-1 : ℝ) ^ 0 * ((m.descFactorial 0 : ℕ) : ℝ) * (log x) ^ (m - 0) /
            (((n : ℝ) + 1) ^ (0 + 1))) = x ^ n * (log x) ^ m := by
        simp only [pow_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one, Nat.sub_zero,
          zero_add, pow_one]
        push_cast; field_simp [hn1_ne]
      rw [hp0, add_comm _ (x ^ n * (log x) ^ m), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [pow_succ ((n : ℝ) + 1) (p + 1)]
      push_cast; field_simp [hn1_ne]
    have hterm2 :
        x ^ (n + 1) *
          (∑ p ∈ Finset.range (m + 1),
            if p = m then 0
            else (-1 : ℝ) ^ p * ((m.descFactorial p : ℕ) : ℝ) *
              (((m - p : ℕ) : ℝ) * (log x) ^ (m - p - 1) * x⁻¹) /
                (((n : ℝ) + 1) ^ (p + 1))) =
        -∑ p ∈ Finset.range m,
            x ^ n * ((-1 : ℝ) ^ (p + 1) * ((m.descFactorial (p + 1) : ℕ) : ℝ) *
              (log x) ^ (m - (p + 1)) / (((n : ℝ) + 1) ^ (p + 1))) := by
      rw [Finset.sum_range_succ, ite_eq_left rfl, add_zero, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_range] at hp
      rw [ite_eq_right (by omega), Nat.descFactorial_succ, Nat.cast_mul,
        pow_succ x n, pow_succ (-1 : ℝ) p, show m - p - 1 = m - (p + 1) by omega]
      field_simp [hx0, hn1_ne]
    rw [hterm1, hterm2]
    ring
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hrew : F = fun x ↦ ∑ p ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ p * ((m.descFactorial p : ℕ) : ℝ) / (((n : ℝ) + 1) ^ (p + 1))) *
          (x ^ (n + 1) * (log x) ^ (m - p)) := by
      ext x; dsimp only [F]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hrew]
    simpa using tendsto_finsetSum (Finset.range (m + 1)) fun p _ ↦
      (tendsto_pow_succ_mul_log_pow_nhdsGT_zero n (m - p)).const_mul _
  have hlimb : Tendsto F (𝓝[<] b) (𝓝 (F b)) := by
    have hcont_b : ContinuousAt F b := by
      refine (continuous_pow (n + 1)).continuousAt.mul ?_
      refine tendsto_finsetSum (Finset.range (m + 1)) fun p _ ↦ ?_
      exact ((((continuousAt_log hb.ne').pow (m - p)).const_mul _).div_const _).tendsto
    exact hcont_b.tendsto.mono_left inf_le_left
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb hderiv
    (intervalIntegrable_pow_mul_log_pow n m hb.le) hlim0 hlimb
  simpa [F] using hftc

/-- Shifted poly-logarithmic definite integral:
for all $n, m \in \mathbb{N}$ and $b > 0$,
$$\int_0^b x^n (\ln(2 x))^m\,dx
  = \sum_{\ell = 0}^{m} \binom{m}{\ell} (\ln 2)^{m - \ell} b^{n + 1}
      \sum_{p = 0}^{\ell} (-1)^p \langle \ell \rangle_p
        \frac{(\ln b)^{\ell - p}}{(n + 1)^{p + 1}}.$$ -/
theorem integral_pow_mul_log_two_mul_pow (n m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x in (0 : ℝ)..b, x ^ n * (log (2 * x)) ^ m =
      ∑ l ∈ Finset.range (m + 1),
        ((m.choose l : ℕ) : ℝ) * (log 2) ^ (m - l) * b ^ (n + 1) *
          ∑ p ∈ Finset.range (l + 1),
            (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) *
              (log b) ^ (l - p) / (((n : ℝ) + 1) ^ (p + 1)) := by
  have hae : EqOn (fun x : ℝ ↦ x ^ n * (log (2 * x)) ^ m)
      (fun x : ℝ ↦ ∑ l ∈ Finset.range (m + 1),
        ((m.choose l : ℕ) : ℝ) * (log 2) ^ (m - l) * (x ^ n * (log x) ^ l))
      (uIoc 0 b) := fun x hx ↦ by
    rw [uIoc_of_le hb.le] at hx
    dsimp only
    rw [log_mul two_ne_zero hx.1.ne', add_comm (log 2) (log x), add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ hae hx),
    intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_log_pow n l hb]
    ring
  · intro l _
    exact (intervalIntegrable_pow_mul_log_pow n l hb.le).const_mul _

/-- Davydychev–Kalmykov integral representation of `Real.logSine`:
for $0 < \theta \le \pi$ and all $j, k \in \mathbb{N}$,
$$\mathrm{Ls}_j^{(k)}(\theta)
  = -2^{k+1} \int_0^{\sin(\theta / 2)} \frac{(\arcsin x)^k}{\sqrt{1 - x^2}}
      (\ln(2 x))^{j - k - 1}\,dx.$$ -/
theorem logSine_eq_integral_sin_half (j k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ π) :
    logSine j k θ =
      -(2 : ℝ) ^ (k + 1) *
        ∫ x in (0 : ℝ)..sin (θ / 2),
          (arcsin x) ^ k / √(1 - x ^ 2) * (log (2 * x)) ^ (j - 1 - k) := by
  rw [logSine_def]
  let f : ℝ → ℝ := fun u ↦ sin (u / 2)
  let f' : ℝ → ℝ := fun u ↦ cos (u / 2) / 2
  let g : ℝ → ℝ := fun x ↦
    (2 : ℝ) ^ (k + 1) * ((arcsin x) ^ k / √(1 - x ^ 2) * (log (2 * x)) ^ (j - 1 - k))
  have hf_cont : ContinuousOn f (uIcc 0 θ) := by dsimp only [f]; fun_prop
  have hf_deriv : ∀ u ∈ Ioo (min 0 θ) (max 0 θ), HasDerivAt f (f' u) u := fun u _ ↦ by
    dsimp only [f, f']
    simpa [div_eq_mul_inv] using ((hasDerivAt_id u).div_const 2).sin
  have hf'_nonneg : ∀ u ∈ Ioo (min 0 θ) (max 0 θ), 0 ≤ f' u := fun u hu ↦ by
    rw [min_eq_left hθ0.le, max_eq_right hθ0.le] at hu
    dsimp only [f']
    have hcos : 0 ≤ cos (u / 2) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, pi_pos], by linarith [hu.2]⟩
    positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := θ) (g := g) hf_cont hf_deriv hf'_nonneg
  have hf0 : f 0 = 0 := by simp [f]
  have hfb : f θ = sin (θ / 2) := rfl
  rw [hf0, hfb] at hsub
  have hg_pull :
      ∫ x in (0 : ℝ)..sin (θ / 2), g x =
        (2 : ℝ) ^ (k + 1) *
          ∫ x in (0 : ℝ)..sin (θ / 2),
            (arcsin x) ^ k / √(1 - x ^ 2) * (log (2 * x)) ^ (j - 1 - k) := by
    dsimp only [g]
    exact intervalIntegral.integral_const_mul _ _
  rw [neg_mul, ← hg_pull, ← hsub]
  congr 1
  rw [intervalIntegral.integral_of_le hθ0.le, intervalIntegral.integral_of_le hθ0.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  dsimp only [Function.comp_def, g, f, f']
  have hu2_lt : u / 2 < π / 2 := by linarith [hu.2]
  have hu2_pos : 0 < u / 2 := by linarith [hu.1]
  have hsin_pos : 0 < sin (u / 2) := sin_pos_of_pos_of_lt_pi hu2_pos (by linarith [pi_pos])
  have hcos_pos : 0 < cos (u / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hu2_lt⟩
  have harcsin : arcsin (sin (u / 2)) = u / 2 :=
    arcsin_sin (by linarith [pi_pos]) hu2_lt.le
  have hsqrt : √(1 - sin (u / 2) ^ 2) = cos (u / 2) := by
    rw [← cos_sq' (u / 2), sqrt_sq hcos_pos.le]
  rw [abs_of_pos (by positivity : 0 < 2 * sin (u / 2)), harcsin, hsqrt]
  have hc_ne : cos (u / 2) ≠ 0 := hcos_pos.ne'
  rw [pow_succ (2 : ℝ) k, div_pow u 2 k]
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hc_ne, h2k_ne]

/-! ### Endpoint summability helper for $b \le 1$ -/

/-- Endpoint summability of the integrated inverse-sine derivative coefficients at $t = 1$:
$$\sum_{q = 0}^{\infty} \frac{c_k(q)}{k + 2q + 1} < \infty,$$
where $c_k(0) = 1$ and
$c_k(q) = (-1)^q \frac{Q(k + 1, 2q; 2)}{\binom{k + 2q}{k}} \frac{2^{2q}}{(2q)!}$ for $q \ge 1$. -/
private lemma summable_arcsin_deriv_coeff_div_succ (k : ℕ) :
    Summable fun q : ℕ ↦
      (if q = 0 then (1 : ℝ)
       else (-1 : ℝ) ^ q * (stirlingQ (k + 1) (2 * q) 2 / (((k + 2 * q).choose k : ℕ) : ℝ)) *
         (2 : ℝ) ^ (2 * q) / (((2 * q)! : ℕ) : ℝ)) / (((k + 2 * q : ℕ) : ℝ) + 1) := by
  let c : ℕ → ℝ := fun q ↦
    if q = 0 then (1 : ℝ)
    else (-1 : ℝ) ^ q * (stirlingQ (k + 1) (2 * q) 2 / (((k + 2 * q).choose k : ℕ) : ℝ)) *
      (2 : ℝ) ^ (2 * q) / (((2 * q)! : ℕ) : ℝ)
  have hc_nonneg : ∀ q : ℕ, 0 ≤ c q / (((k + 2 * q : ℕ) : ℝ) + 1) := fun q ↦ by
    dsimp only [c]
    by_cases hq : q = 0
    · subst hq; simp only [↓reduceIte]; positivity
    · rw [ite_eq_right hq]
      have hq_pos := neg_one_pow_mul_stirlingQ_nonneg (Nat.succ_pos k) q
      have hrew : (-1 : ℝ) ^ q * (stirlingQ (k + 1) (2 * q) 2 /
          (((k + 2 * q).choose k : ℕ) : ℝ)) =
          ((-1 : ℝ) ^ q * stirlingQ (k + 1) (2 * q) 2) /
            (((k + 2 * q).choose k : ℕ) : ℝ) := by ring
      rw [hrew]
      positivity
  have hrel : ∀ q : ℕ, (t : ℝ) →
      ((k + 1 : ℕ) : ℝ) * (c q / (((k + 2 * q : ℕ) : ℝ) + 1)) * t ^ (k + 1 + 2 * q) =
        t ^ (k + 1) * ((-1 : ℝ) ^ q *
          (stirlingQ (k + 1) (2 * q) 2 / (((k + 1 + 2 * q).choose (k + 1) : ℕ) : ℝ)) *
          (2 * t) ^ (2 * q) / (((2 * q)! : ℕ) : ℝ)) := fun q t ↦ by
    dsimp only [c]
    by_cases hq : q = 0
    · subst hq
      simp only [↓reduceIte, mul_zero, Nat.add_zero, pow_zero, stirlingQ_zero_right,
        Nat.choose_self, Nat.cast_one, div_one, mul_one, Nat.factorial_zero]
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hk1]
    · rw [ite_eq_right hq]
      have hnat := Nat.add_one_mul_choose_eq (k + 2 * q) k
      rw [show k + 2 * q + 1 = k + 1 + 2 * q by omega] at hnat
      have hcast : (((k + 1 + 2 * q : ℕ) : ℝ) * (((k + 2 * q).choose k : ℕ) : ℝ)) =
          (((k + 1 + 2 * q).choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hc1 : (((k + 1 + 2 * q).choose (k + 1) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right (k + 1) (2 * q))).ne'
      have hc2 : (((k + 2 * q).choose k : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right k (2 * q))).ne'
      have hk2q1 : (((k + 2 * q : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hk2q1_eq : (((k + 1 + 2 * q : ℕ) : ℝ)) = (((k + 2 * q : ℕ) : ℝ) + 1) := by
        push_cast; ring
      rw [hk2q1_eq] at hcast
      have h2qf : (((2 * q)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hdiv_eq :
          ((k + 1 : ℕ) : ℝ) / ((((k + 2 * q : ℕ) : ℝ) + 1) * (((k + 2 * q).choose k : ℕ) : ℝ)) =
            1 / (((k + 1 + 2 * q).choose (k + 1) : ℕ) : ℝ) := by
        rw [hcast]
        field_simp [hc1, hk1_ne]
      rw [pow_add t (k + 1) (2 * q), mul_pow 2 t (2 * q)]
      calc
        ((k + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ q *
            (stirlingQ (k + 1) (2 * q) 2 / (((k + 2 * q).choose k : ℕ) : ℝ)) *
            (2 : ℝ) ^ (2 * q) / (((2 * q)! : ℕ) : ℝ) / (((k + 2 * q : ℕ) : ℝ) + 1)) *
            (t ^ (k + 1) * t ^ (2 * q))
            = ((-1 : ℝ) ^ q * stirlingQ (k + 1) (2 * q) 2 * (2 : ℝ) ^ (2 * q) *
                t ^ (k + 1) * t ^ (2 * q) / (((2 * q)! : ℕ) : ℝ)) *
                (((k + 1 : ℕ) : ℝ) / ((((k + 2 * q : ℕ) : ℝ) + 1) *
                  (((k + 2 * q).choose k : ℕ) : ℝ))) := by
              field_simp [hc2, hk2q1, h2qf]
        _ = ((-1 : ℝ) ^ q * stirlingQ (k + 1) (2 * q) 2 * (2 : ℝ) ^ (2 * q) *
                t ^ (k + 1) * t ^ (2 * q) / (((2 * q)! : ℕ) : ℝ)) *
                (1 / (((k + 1 + 2 * q).choose (k + 1) : ℕ) : ℝ)) := by
              rw [hdiv_eq]
        _ = t ^ (k + 1) * ((-1 : ℝ) ^ q *
            (stirlingQ (k + 1) (2 * q) 2 / (((k + 1 + 2 * q).choose (k + 1) : ℕ) : ℝ)) *
            ((2 : ℝ) ^ (2 * q) * t ^ (2 * q)) / (((2 * q)! : ℕ) : ℝ)) := by ring
  refine summable_of_sum_le hc_nonneg (c := (π / 2) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) fun s ↦ ?_
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hk1_pos, mul_comm _ (((k + 1 : ℕ) : ℝ)), Finset.mul_sum]
  have hlim : Tendsto
      (fun n : ℕ ↦ ∑ q ∈ s,
        ((k + 1 : ℕ) : ℝ) * (c q / (((k + 2 * q : ℕ) : ℝ) + 1)) *
          (1 - ((n : ℝ) + 2)⁻¹) ^ (k + 1 + 2 * q))
      atTop
      (𝓝 (∑ q ∈ s, ((k + 1 : ℕ) : ℝ) * (c q / (((k + 2 * q : ℕ) : ℝ) + 1)))) := by
    have ht_lim : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
        have h1 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ n + 2 by omega) tendsto_id)
        exact h1.congr fun n ↦ by simp
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hsum_lim := tendsto_finsetSum s fun q _ ↦
      (ht_lim.pow (k + 1 + 2 * q)).const_mul
        (((k + 1 : ℕ) : ℝ) * (c q / (((k + 2 * q : ℕ) : ℝ) + 1)))
    simpa using hsum_lim
  refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  let tn : ℝ := 1 - ((n : ℝ) + 2)⁻¹
  have htn_pos : 0 < tn := by
    dsimp only [tn]
    have : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have htn_lt1 : tn < 1 := by
    dsimp only [tn]
    have : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
    linarith
  have htn_abs : |tn| < 1 := by rw [abs_of_pos htn_pos]; exact htn_lt1
  have harcsin_pow := hasSum_arcsin_pow (m := k + 1) (Nat.succ_pos k) htn_abs
  have hterm_nonneg : ∀ q : ℕ,
      0 ≤ tn ^ (k + 1) * ((-1 : ℝ) ^ q *
        (stirlingQ (k + 1) (2 * q) 2 / (((k + 1 + 2 * q).choose (k + 1) : ℕ) : ℝ)) *
        (2 * tn) ^ (2 * q) / (((2 * q)! : ℕ) : ℝ)) := fun q ↦ by
    rw [← hrel q tn]
    exact mul_nonneg (mul_nonneg hk1_pos.le (hc_nonneg q)) (pow_nonneg htn_pos.le _)
  have hsum_le_tsum :
      (∑ q ∈ s, ((k + 1 : ℕ) : ℝ) * (c q / (((k + 2 * q : ℕ) : ℝ) + 1)) * tn ^ (k + 1 + 2 * q)) ≤
        (arcsin tn) ^ (k + 1) := by
    simp_rw [hrel _ tn]
    rw [← harcsin_pow.tsum_eq]
    exact harcsin_pow.summable.sum_le_tsum s fun q _ ↦ hterm_nonneg q
  have harcsin_le : (arcsin tn) ^ (k + 1) ≤ (π / 2) ^ (k + 1) :=
    pow_le_pow_left₀ (arcsin_nonneg.mpr htn_pos.le) (arcsin_le_pi_div_two tn) (k + 1)
  exact hsum_le_tsum.trans harcsin_le

/-! ### Series Representation of $\mathrm{Ls}_j^{(k)}(\theta)$ -/

/-- Pointwise upper bound on the $q$-th Maclaurin integrand of the log-sine series on $(0, b)$
($0 < b \le 1$), splitting at $x = 1 / 2$. -/
private lemma logSine_term_norm_le {c x : ℝ} (hc : 0 ≤ c) (hx_pos : 0 < x) (hx_le1 : x ≤ 1)
    (k m q : ℕ) :
    ‖c * (x ^ (k + 2 * q) * (log (2 * x)) ^ m)‖ ≤
      c * (1 / 2 : ℝ) ^ (2 * q) * ((2 : ℝ) ^ m * (m ! : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
          x ^ (-(1 / 2 : ℝ)) +
        c * (log 2) ^ m * x ^ (k + 2 * q) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc, abs_pow, abs_of_pos hx_pos, abs_pow]
  rcases le_or_gt x (1 / 2) with hx12 | hx12
  · have h2x_pos : 0 < 2 * x := by positivity
    have h2x_le1 : 2 * x ≤ 1 := by linarith
    have hlog := abs_log_pow_le_rpow_neg_half h2x_pos h2x_le1 m
    rw [mul_rpow two_pos.le hx_pos.le] at hlog
    have hpow_x : x ^ (k + 2 * q) ≤ (1 / 2 : ℝ) ^ (2 * q) := by
      rw [pow_add]
      have hxk : x ^ k ≤ 1 := pow_le_one₀ hx_pos.le hx_le1
      have hx2q : x ^ (2 * q) ≤ (1 / 2 : ℝ) ^ (2 * q) := pow_le_pow_left₀ hx_pos.le hx12 (2 * q)
      calc
        x ^ k * x ^ (2 * q) ≤ 1 * (1 / 2 : ℝ) ^ (2 * q) :=
          mul_le_mul hxk hx2q (pow_nonneg hx_pos.le (2 * q)) zero_le_one
        _ = (1 / 2 : ℝ) ^ (2 * q) := one_mul _
    have hterm1_le : c * (x ^ (k + 2 * q) * |log (2 * x)| ^ m) ≤
        c * (1 / 2 : ℝ) ^ (2 * q) * ((2 : ℝ) ^ m * (m ! : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
          x ^ (-(1 / 2 : ℝ)) := by
      calc
        c * (x ^ (k + 2 * q) * |log (2 * x)| ^ m)
            ≤ c * ((1 / 2 : ℝ) ^ (2 * q) *
                ((2 : ℝ) ^ m * (m ! : ℝ) *
                  ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_x hlog (pow_nonneg (abs_nonneg _) m) (by positivity)) hc
        _ = c * (1 / 2 : ℝ) ^ (2 * q) * ((2 : ℝ) ^ m * (m ! : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
              x ^ (-(1 / 2 : ℝ)) := by ring
    have hterm2_nonneg : 0 ≤ c * (log 2) ^ m * x ^ (k + 2 * q) := by
      have hlog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
      positivity
    linarith
  · have h2x_gt1 : 1 < 2 * x := by linarith
    have h2x_le2 : 2 * x ≤ 2 := by linarith
    have hlog : |log (2 * x)| ^ m ≤ (log 2) ^ m := by
      rw [abs_of_nonneg (log_nonneg h2x_gt1.le)]
      exact pow_le_pow_left₀ (log_nonneg h2x_gt1.le) (log_le_log (by positivity) h2x_le2) m
    have hterm2_le : c * (x ^ (k + 2 * q) * |log (2 * x)| ^ m) ≤
        c * (log 2) ^ m * x ^ (k + 2 * q) := by
      calc
        c * (x ^ (k + 2 * q) * |log (2 * x)| ^ m)
            ≤ c * (x ^ (k + 2 * q) * (log 2) ^ m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (pow_nonneg hx_pos.le _)) hc
        _ = c * (log 2) ^ m * x ^ (k + 2 * q) := by ring
    have hterm1_nonneg :
        0 ≤ c * (1 / 2 : ℝ) ^ (2 * q) * ((2 : ℝ) ^ m * (m ! : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
          x ^ (-(1 / 2 : ℝ)) := by
      have hrp2 : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := rpow_nonneg two_pos.le _
      have hrpx : 0 ≤ x ^ (-(1 / 2 : ℝ)) := rpow_nonneg hx_pos.le _
      positivity
    linarith

/-- Summability of the $L^1(0, b)$-norms of the Maclaurin terms of
$(\arcsin x)^k / \sqrt{1 - x^2} \cdot (\ln(2 x))^m$ for $0 < b \le 1$. -/
private lemma summable_logSine_term_integral_norm (k m : ℕ) {b : ℝ}
    (hb_pos : 0 < b) (hb_le1 : b ≤ 1) :
    let c : ℕ → ℝ := fun q ↦
      if q = 0 then (1 : ℝ)
      else (-1 : ℝ) ^ q * (stirlingQ (k + 1) (2 * q) 2 / (((k + 2 * q).choose k : ℕ) : ℝ)) *
        (2 : ℝ) ^ (2 * q) / (((2 * q)! : ℕ) : ℝ)
    Summable fun q : ℕ ↦
      ∫ x, ‖c q * (x ^ (k + 2 * q) * (log (2 * x)) ^ m)‖ ∂(volume.restrict (Ioo 0 b)) := by
  intro c
  have hc_nonneg : ∀ q : ℕ, 0 ≤ c q := fun q ↦ by
    dsimp only [c]
    by_cases hq : q = 0
    · subst hq; simp only [↓reduceIte, zero_le_one]
    · rw [ite_eq_right hq]
      have hq_pos := neg_one_pow_mul_stirlingQ_nonneg (Nat.succ_pos k) q
      have hrew : (-1 : ℝ) ^ q * (stirlingQ (k + 1) (2 * q) 2 /
          (((k + 2 * q).choose k : ℕ) : ℝ)) =
          ((-1 : ℝ) ^ q * stirlingQ (k + 1) (2 * q) 2) /
            (((k + 2 * q).choose k : ℕ) : ℝ) := by ring
      rw [hrew]; positivity
  let μb : Measure ℝ := volume.restrict (Ioo 0 b)
  let F : ℕ → ℝ → ℝ := fun q x ↦ c q * (x ^ (k + 2 * q) * (log (2 * x)) ^ m)
  have hF_int : ∀ q : ℕ, Integrable (F q) μb := fun q ↦ by
    have hint :=
      (intervalIntegrable_pow_mul_log_two_mul_pow (k + 2 * q) m hb_pos.le).const_mul (c q)
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hb_pos.le] at hint
  let K₁ : ℝ := (2 : ℝ) ^ m * (m ! : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
    ∫ x in (0 : ℝ)..b, x ^ (-(1 / 2 : ℝ))
  let K₂ : ℝ := (log 2) ^ m
  have hrpow_x_int : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hsum1 : Summable fun q : ℕ ↦ c q * (1 / 2 : ℝ) ^ (2 * q) := by
    have hs := (hasSum_arcsin_pow_div_sqrt k (t := (1 / 2 : ℝ)) (by norm_num)).summable
    have hs' := hs.mul_left (((1 / 2 : ℝ) ^ k)⁻¹)
    refine hs'.congr fun q ↦ ?_
    have h12k : ((1 / 2 : ℝ) ^ k) ≠ 0 := by positivity
    rw [← mul_assoc, inv_mul_cancel₀ h12k, one_mul]
    dsimp only [c]
    by_cases hq : q = 0
    · subst hq; simp
    · rw [ite_eq_right hq, ite_eq_right hq]
      have h1 : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
      have h2 : (2 : ℝ) ^ (2 * q) * (1 / 2 : ℝ) ^ (2 * q) = 1 := by
        rw [← mul_pow, h1, one_pow]
      rw [h1, one_pow]
      calc
        (-1 : ℝ) ^ q * (stirlingQ (k + 1) (2 * q) 2 / (((k + 2 * q).choose k : ℕ) : ℝ)) *
            1 / (((2 * q)! : ℕ) : ℝ)
            = (-1 : ℝ) ^ q * (stirlingQ (k + 1) (2 * q) 2 / (((k + 2 * q).choose k : ℕ) : ℝ)) *
                ((2 : ℝ) ^ (2 * q) * (1 / 2 : ℝ) ^ (2 * q)) / (((2 * q)! : ℕ) : ℝ) := by
              rw [h2]
        _ = (-1 : ℝ) ^ q * (stirlingQ (k + 1) (2 * q) 2 / (((k + 2 * q).choose k : ℕ) : ℝ)) *
              (2 : ℝ) ^ (2 * q) / (((2 * q)! : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * q) := by ring
  have hsum2 : Summable fun q : ℕ ↦ c q / (((k + 2 * q : ℕ) : ℝ) + 1) :=
    summable_arcsin_deriv_coeff_div_succ k
  refine ((hsum1.mul_right K₁).add (hsum2.mul_right K₂)).of_nonneg_of_le
    (fun q ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun q ↦ ?_
  have hint1 : Integrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) μb :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb_pos.le).mp hrpow_x_int
  have hint2 : Integrable (fun x : ℝ ↦ x ^ (k + 2 * q)) μb :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb_pos.le).mp
      ((continuous_pow (k + 2 * q)).intervalIntegrable 0 b)
  let C₁ : ℝ := c q * (1 / 2 : ℝ) ^ (2 * q) *
    ((2 : ℝ) ^ m * (m ! : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)))
  let C₂ : ℝ := c q * K₂
  have hdom_q : Integrable (fun x : ℝ ↦ C₁ * x ^ (-(1 / 2 : ℝ)) + C₂ * x ^ (k + 2 * q)) μb :=
    (hint1.const_mul C₁).add (hint2.const_mul C₂)
  have hmono : ∫ x, ‖F q x‖ ∂μb ≤
      ∫ x, (C₁ * x ^ (-(1 / 2 : ℝ)) + C₂ * x ^ (k + 2 * q)) ∂μb :=
    integral_mono_ae (hF_int q).norm hdom_q
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        logSine_term_norm_le (hc_nonneg q) hx.1 (hx.2.le.trans hb_le1) k m q)
  refine hmono.trans ?_
  rw [integral_add (hint1.const_mul C₁) (hint2.const_mul C₂),
    integral_const_mul, integral_const_mul]
  have hint1_eq : ∫ x, x ^ (-(1 / 2 : ℝ)) ∂μb = ∫ x in (0 : ℝ)..b, x ^ (-(1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le hb_pos.le, integral_Ioc_eq_integral_Ioo]
  have hint2_le : ∫ x, x ^ (k + 2 * q) ∂μb ≤ 1 / (((k + 2 * q : ℕ) : ℝ) + 1) := by
    rw [show ∫ x, x ^ (k + 2 * q) ∂μb = ∫ x in (0 : ℝ)..b, x ^ (k + 2 * q) by
      rw [intervalIntegral.integral_of_le hb_pos.le, integral_Ioc_eq_integral_Ioo],
      integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hbp : b ^ (k + 2 * q + 1) ≤ 1 := pow_le_one₀ hb_pos.le hb_le1
    push_cast
    exact div_le_div_of_nonneg_right hbp (by positivity)
  rw [hint1_eq]
  have hK2_nonneg : 0 ≤ C₂ :=
    mul_nonneg (hc_nonneg q) (pow_nonneg (log_nonneg (by norm_num)) m)
  have hle2 : C₂ * ∫ x, x ^ (k + 2 * q) ∂μb ≤ C₂ * (1 / (((k + 2 * q : ℕ) : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hint2_le hK2_nonneg
  dsimp only [C₁, C₂, K₁]
  linarith [show (c q * K₂) * (1 / (((k + 2 * q : ℕ) : ℝ) + 1)) =
    c q / (((k + 2 * q : ℕ) : ℝ) + 1) * K₂ by ring,
    show c q * (1 / 2 : ℝ) ^ (2 * q) *
      ((2 : ℝ) ^ m * (m ! : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
      (∫ x in (0 : ℝ)..b, x ^ (-(1 / 2 : ℝ))) =
      c q * (1 / 2 : ℝ) ^ (2 * q) *
        ((2 : ℝ) ^ m * (m ! : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∫ x in (0 : ℝ)..b, x ^ (-(1 / 2 : ℝ))) by ring]

/-- Full-domain series representation of `Real.logSine` on $0 < \theta \le \pi$, using the
unfactored $(\ln \sin(\theta / 2))^{\ell - p}$ expression which avoids $0 / 0$ singularities at
$\theta = \pi$: for all $j, k \in \mathbb{N}$ with $k + 1 \le j$ and $0 < \theta \le \pi$,
$$\mathrm{Ls}_j^{(k)}(\theta)
  = (\ln 2)^j \left(\frac{2 \sin(\theta / 2)}{\ln 2}\right)^{k + 1}
      \left[k! \sum_{q = 1}^{\infty} \frac{(-1)^{q + 1}}{(k + 2q)!}
        \left(2 \sin\frac{\theta}{2}\right)^{2q} Q(k + 1, 2q; 2)
        \sum_{\ell = 0}^{j - k - 1} \binom{j - k - 1}{\ell} (\ln 2)^{- \ell}
          \sum_{p = 0}^{\ell} (-1)^p \langle \ell \rangle_p
            \frac{(\ln \sin(\theta / 2))^{\ell - p}}{(k + 2q + 1)^{p + 1}}
      - \sum_{\ell = 0}^{j - k - 1} \binom{j - k - 1}{\ell} (\ln 2)^{- \ell}
          \sum_{p = 0}^{\ell} (-1)^p \langle \ell \rangle_p
            \frac{(\ln \sin(\theta / 2))^{\ell - p}}{(k + 1)^{p + 1}}\right].$$ -/
theorem hasSum_logSine_Ioc {j k : ℕ} (hjk : k + 1 ≤ j) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ π) :
    let b : ℝ := sin (θ / 2)
    let m : ℕ := j - k - 1
    HasSum
      (fun q : ℕ ↦
        if q = 0 then
          -(log 2) ^ j * (2 * b / log 2) ^ (k + 1) *
            ∑ l ∈ Finset.range (m + 1),
              ((m.choose l : ℕ) : ℝ) * ((log 2) ^ l)⁻¹ *
                ∑ p ∈ Finset.range (l + 1),
                  (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) *
                    (log b) ^ (l - p) / (((k : ℝ) + 1) ^ (p + 1))
        else
          (log 2) ^ j * (2 * b / log 2) ^ (k + 1) *
            ((k ! : ℝ) * ((-1 : ℝ) ^ (q + 1) / (((k + 2 * q)! : ℕ) : ℝ)) *
              (2 * b) ^ (2 * q) * stirlingQ (k + 1) (2 * q) 2 *
              ∑ l ∈ Finset.range (m + 1),
                ((m.choose l : ℕ) : ℝ) * ((log 2) ^ l)⁻¹ *
                  ∑ p ∈ Finset.range (l + 1),
                    (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) *
                      (log b) ^ (l - p) / ((((k + 2 * q : ℕ) : ℝ) + 1) ^ (p + 1))))
      (logSine j k θ) := by
  intro b m
  have hb_pos : 0 < b := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hb_le1 : b ≤ 1 := sin_le_one (θ / 2)
  have hm_eq : j - 1 - k = m := by omega
  rw [logSine_eq_integral_sin_half j k hθ0 hθpi, hm_eq]
  let c : ℕ → ℝ := fun q ↦
    if q = 0 then (1 : ℝ)
    else (-1 : ℝ) ^ q * (stirlingQ (k + 1) (2 * q) 2 / (((k + 2 * q).choose k : ℕ) : ℝ)) *
      (2 : ℝ) ^ (2 * q) / (((2 * q)! : ℕ) : ℝ)
  let μb : Measure ℝ := volume.restrict (Ioo 0 b)
  let F : ℕ → ℝ → ℝ := fun q x ↦ c q * (x ^ (k + 2 * q) * (log (2 * x)) ^ m)
  have hF_int : ∀ q : ℕ, Integrable (F q) μb := fun q ↦ by
    have hint :=
      (intervalIntegrable_pow_mul_log_two_mul_pow (k + 2 * q) m hb_pos.le).const_mul (c q)
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hb_pos.le] at hint
  have hF_sum : Summable fun q : ℕ ↦ ∫ x, ‖F q x‖ ∂μb :=
    summable_logSine_term_integral_norm k m hb_pos hb_le1
  have hhasSum_int := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hrhs_int :
      ∫ x, (∑' q, F q x) ∂μb =
        ∫ x in (0 : ℝ)..b, (arcsin x) ^ k / √(1 - x ^ 2) * (log (2 * x)) ^ m := by
    rw [intervalIntegral.integral_of_le hb_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx_abs : |x| < 1 := by
      rw [abs_of_pos hx.1]; exact hx.2.trans_le hb_le1
    have hcor := (hasSum_arcsin_pow_div_sqrt k hx_abs).mul_right ((log (2 * x)) ^ m)
    rw [← hcor.tsum_eq]
    congr 1; ext q
    dsimp only [F, c]
    by_cases hq : q = 0
    · subst hq; simp
    · rw [ite_eq_right hq, ite_eq_right hq, pow_add x k (2 * q), mul_pow 2 x (2 * q)]
      ring
  rw [hrhs_int] at hhasSum_int
  have hscaled := hhasSum_int.mul_left (-(2 : ℝ) ^ (k + 1))
  refine hscaled.congr_fun fun q ↦ ?_
  have hterm_int :
      ∫ x, F q x ∂μb = c q * ∫ x in (0 : ℝ)..b, x ^ (k + 2 * q) * (log (2 * x)) ^ m := by
    dsimp only [F, μb]
    rw [integral_const_mul, intervalIntegral.integral_of_le hb_pos.le,
      integral_Ioc_eq_integral_Ioo]
  rw [hterm_int, integral_pow_mul_log_two_mul_pow (k + 2 * q) m hb_pos]
  have hlog2_ne : log 2 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  by_cases hq : q = 0
  · subst hq
    simp only [c, ↓reduceIte, mul_zero, Nat.add_zero, one_mul]
    rw [div_pow (2 * b) (log 2) (k + 1), mul_pow 2 b (k + 1)]
    have hpow_j : (log 2) ^ j = (log 2) ^ m * (log 2) ^ (k + 1) := by
      rw [← pow_add, show m + (k + 1) = j by omega]
    rw [hpow_j]
    have hlog2_k1 : (log 2) ^ (k + 1) ≠ 0 := pow_ne_zero _ hlog2_ne
    have h1 : -((log 2) ^ m * (log 2) ^ (k + 1)) *
        ((2 : ℝ) ^ (k + 1) * b ^ (k + 1) / (log 2) ^ (k + 1)) =
        -(2 : ℝ) ^ (k + 1) * ((log 2) ^ m * b ^ (k + 1)) := by
      field_simp [hlog2_k1]
    rw [h1, mul_assoc (-(2 : ℝ) ^ (k + 1)), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    have hlog2_ml : (log 2) ^ m * ((log 2) ^ l)⁻¹ = (log 2) ^ (m - l) := by
      have hm_eq_add : m = (m - l) + l := by omega
      conv_lhs => rw [hm_eq_add, pow_add]
      field_simp [pow_ne_zero l hlog2_ne]
    calc
      (log 2) ^ m * b ^ (k + 1) *
          (((m.choose l : ℕ) : ℝ) * ((log 2) ^ l)⁻¹ *
            ∑ p ∈ Finset.range (l + 1),
              (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) *
                (log b) ^ (l - p) / (((k : ℝ) + 1) ^ (p + 1)))
          = ((m.choose l : ℕ) : ℝ) * ((log 2) ^ m * ((log 2) ^ l)⁻¹) * b ^ (k + 1) *
              ∑ p ∈ Finset.range (l + 1),
                (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) *
                  (log b) ^ (l - p) / (((k : ℝ) + 1) ^ (p + 1)) := by ring
      _ = ((m.choose l : ℕ) : ℝ) * (log 2) ^ (m - l) * b ^ (k + 1) *
            ∑ p ∈ Finset.range (l + 1),
              (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) *
                (log b) ^ (l - p) / (((k : ℝ) + 1) ^ (p + 1)) := by rw [hlog2_ml]
  · simp only [c, ite_eq_right hq]
    have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k (2 * q))
    rw [Nat.add_sub_cancel_left] at hchoose
    have hchooseR : (((k + 2 * q).choose k : ℕ) : ℝ) * (k ! : ℝ) * (((2 * q)! : ℕ) : ℝ) =
        (((k + 2 * q)! : ℕ) : ℝ) := by exact_mod_cast hchoose
    have hk_fac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2q_fac : (((2 * q)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch_ne : (((k + 2 * q).choose k : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right k (2 * q))).ne'
    have hpow_j : (log 2) ^ j = (log 2) ^ m * (log 2) ^ (k + 1) := by
      rw [← pow_add, show m + (k + 1) = j by omega]
    have hlog2_k1 : (log 2) ^ (k + 1) ≠ 0 := pow_ne_zero _ hlog2_ne
    have hsum_l_eq :
        (∑ l ∈ Finset.range (m + 1),
          ((m.choose l : ℕ) : ℝ) * (log 2) ^ (m - l) * b ^ (k + 2 * q + 1) *
            ∑ p ∈ Finset.range (l + 1),
              (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) *
                (log b) ^ (l - p) / ((((k + 2 * q : ℕ) : ℝ) + 1) ^ (p + 1))) =
        (log 2) ^ m * b ^ (k + 1) * b ^ (2 * q) *
          ∑ l ∈ Finset.range (m + 1),
            ((m.choose l : ℕ) : ℝ) * ((log 2) ^ l)⁻¹ *
              ∑ p ∈ Finset.range (l + 1),
                (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) *
                  (log b) ^ (l - p) / ((((k + 2 * q : ℕ) : ℝ) + 1) ^ (p + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      have hlog2_ml : (log 2) ^ m * ((log 2) ^ l)⁻¹ = (log 2) ^ (m - l) := by
        have hm_eq_add : m = (m - l) + l := by omega
        conv_lhs => rw [hm_eq_add, pow_add]
        field_simp [pow_ne_zero l hlog2_ne]
      have hb_pow : b ^ (k + 2 * q + 1) = b ^ (k + 1) * b ^ (2 * q) := by
        rw [← pow_add, show k + 1 + 2 * q = k + 2 * q + 1 by omega]
      rw [hb_pow, ← hlog2_ml]
      ring
    rw [hsum_l_eq, hpow_j, div_pow (2 * b) (log 2) (k + 1), mul_pow 2 b (k + 1),
      mul_pow 2 b (2 * q), pow_succ (-1 : ℝ) q, ← hchooseR]
    field_simp [hk_fac, h2q_fac, hch_ne, hlog2_k1]

/-- Series representation of `Real.logSine` on $0 < \theta < \pi$ in the literal quotient form:
when $0 < \theta < \pi$, $\ln \sin(\theta / 2) \ne 0$, so $(\ln \sin(\theta / 2))^{\ell - p} =
(\ln \sin(\theta / 2))^\ell / (\ln \sin(\theta / 2))^p$ and the literal quotient formula holds for
all $j, k \in \mathbb{N}$ with $k + 1 \le j$. -/
theorem hasSum_logSine {j k : ℕ} (hjk : k + 1 ≤ j) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) :
    let b : ℝ := sin (θ / 2)
    let m : ℕ := j - k - 1
    HasSum
      (fun q : ℕ ↦
        if q = 0 then
          -(log 2) ^ j * (2 * b / log 2) ^ (k + 1) *
            ∑ l ∈ Finset.range (m + 1),
              ((m.choose l : ℕ) : ℝ) * (log b / log 2) ^ l *
                ∑ p ∈ Finset.range (l + 1),
                  (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) /
                    ((((k : ℝ) + 1) ^ (p + 1)) * (log b) ^ p)
        else
          (log 2) ^ j * (2 * b / log 2) ^ (k + 1) *
            ((k ! : ℝ) * ((-1 : ℝ) ^ (q + 1) / (((k + 2 * q)! : ℕ) : ℝ)) *
              (2 * b) ^ (2 * q) * stirlingQ (k + 1) (2 * q) 2 *
              ∑ l ∈ Finset.range (m + 1),
                ((m.choose l : ℕ) : ℝ) * (log b / log 2) ^ l *
                  ∑ p ∈ Finset.range (l + 1),
                    (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) /
                      (((((k + 2 * q : ℕ) : ℝ) + 1) ^ (p + 1)) * (log b) ^ p)))
      (logSine j k θ) := by
  intro b m
  have hb_pos : 0 < b := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hb_lt1 : b < 1 := by
    dsimp only [b]
    rw [← sin_pi_div_two]
    exact strictMonoOn_sin
      ⟨by linarith [pi_pos], by linarith⟩
      ⟨by linarith [pi_pos], le_rfl⟩
      (by linarith)
  have hlogb_ne : log b ≠ 0 := (log_neg hb_pos hb_lt1).ne
  have hbase := hasSum_logSine_Ioc hjk hθ0 hθpi.le
  have hinner_eq : ∀ (A : ℝ) (l : ℕ),
      A ≠ 0 →
        ((log b / log 2) ^ l *
          ∑ p ∈ Finset.range (l + 1),
            (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) / (A ^ (p + 1) * (log b) ^ p)) =
        (((log 2) ^ l)⁻¹ *
          ∑ p ∈ Finset.range (l + 1),
            (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) * (log b) ^ (l - p) / (A ^ (p + 1))) := by
    intro A l hA
    rw [div_pow, div_eq_mul_inv, mul_comm ((log b) ^ l) (((log 2) ^ l)⁻¹), mul_assoc,
      Finset.mul_sum]
    refine congrArg (((log 2) ^ l)⁻¹ * ·) (Finset.sum_congr rfl fun p hp ↦ ?_)
    rw [Finset.mem_range] at hp
    have hl_eq : l = (l - p) + p := by omega
    have hpow_b : (log b) ^ l = (log b) ^ (l - p) * (log b) ^ p := by
      conv_lhs => rw [hl_eq, pow_add]
    rw [hpow_b]
    have hbp_ne : (log b) ^ p ≠ 0 := pow_ne_zero p hlogb_ne
    have hAp_ne : A ^ (p + 1) ≠ 0 := pow_ne_zero _ hA
    field_simp [hbp_ne, hAp_ne]
  refine hbase.congr_fun fun q ↦ ?_
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_assoc, hinner_eq ((k : ℝ) + 1) l (by positivity), ← mul_assoc]
  · rw [ite_eq_right hq, ite_eq_right hq]
    congr 2
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_assoc, hinner_eq (((k + 2 * q : ℕ) : ℝ) + 1) l (by positivity), ← mul_assoc]

/-! ### Specialization $k = 0$: Series Representation of Basic Log-Sine $\mathrm{Ls}_j(\theta)$ -/

/-- Full-domain series representation of `Real.logSineBasic` on $0 < \theta \le \pi$:
for all $j \ge 1$ and $0 < \theta \le \pi$,
$$\mathrm{Ls}_j(\theta)
  = 2 (\ln 2)^{j - 1} \sin\frac{\theta}{2}
      \left[\sum_{q = 1}^{\infty} (-1)^{q + 1} \binom{(2q - 1)/2}{2q}
        \left(2 \sin\frac{\theta}{2}\right)^{2q}
        \sum_{\ell = 0}^{j - 1} \binom{j - 1}{\ell} (\ln 2)^{- \ell}
          \sum_{p = 0}^{\ell} (-1)^p \langle \ell \rangle_p
            \frac{(\ln \sin(\theta / 2))^{\ell - p}}{(2q + 1)^{p + 1}}
      - \sum_{\ell = 0}^{j - 1} \binom{j - 1}{\ell} (\ln 2)^{- \ell}
          \sum_{p = 0}^{\ell} (-1)^p \langle \ell \rangle_p
            (\ln \sin(\theta / 2))^{\ell - p}\right].$$ -/
theorem hasSum_logSineBasic_Ioc {j : ℕ} (hj : 1 ≤ j) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ π) :
    let b : ℝ := sin (θ / 2)
    HasSum
      (fun q : ℕ ↦
        if q = 0 then
          -2 * (log 2) ^ (j - 1) * b *
            ∑ l ∈ Finset.range j,
              (((j - 1).choose l : ℕ) : ℝ) * ((log 2) ^ l)⁻¹ *
                ∑ p ∈ Finset.range (l + 1),
                  (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) * (log b) ^ (l - p)
        else
          2 * (log 2) ^ (j - 1) * b *
            ((-1 : ℝ) ^ (q + 1) * Ring.choose (((2 * (q : ℝ) - 1) / 2)) (2 * q) *
              (2 * b) ^ (2 * q) *
              ∑ l ∈ Finset.range j,
                (((j - 1).choose l : ℕ) : ℝ) * ((log 2) ^ l)⁻¹ *
                  ∑ p ∈ Finset.range (l + 1),
                    (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) *
                      (log b) ^ (l - p) / ((2 * (q : ℝ) + 1) ^ (p + 1))))
      (logSineBasic j θ) := by
  intro b
  rw [logSineBasic_def]
  have hbase := hasSum_logSine_Ioc (j := j) (k := 0) (by omega) hθ0 hθpi
  have hlog2_ne : log 2 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hj_pow : (log 2) ^ j = (log 2) ^ (j - 1) * log 2 := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
  have hm_eq : j - 1 + 1 = j := by omega
  refine hbase.congr_fun fun q ↦ ?_
  dsimp only [b]
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte, pow_one, Nat.sub_zero, hm_eq, Nat.cast_zero, zero_add, one_pow,
      div_one]
    rw [hj_pow]
    field_simp [hlog2_ne]
  · rw [ite_eq_right hq, ite_eq_right hq]
    simp only [Nat.zero_add, pow_one, Nat.sub_zero, hm_eq, Nat.factorial_zero, Nat.cast_one,
      one_mul]
    rw [stirlingQ_one_left (2 * q) 2, hj_pow]
    have harg : ((1 + ((2 * q : ℕ) : ℝ) - 2) / 2) = (2 * (q : ℝ) - 1) / 2 := by push_cast; ring
    have h2q1 : (((2 * q : ℕ) : ℝ) + 1) = 2 * (q : ℝ) + 1 := by push_cast; ring
    have h2qf : (((2 * q)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [harg, h2q1]
    field_simp [hlog2_ne, h2qf]

/-- Series representation of `Real.logSineBasic` on $0 < \theta < \pi$ in the literal quotient
form. -/
theorem hasSum_logSineBasic {j : ℕ} (hj : 1 ≤ j) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) :
    let b : ℝ := sin (θ / 2)
    HasSum
      (fun q : ℕ ↦
        if q = 0 then
          -2 * (log 2) ^ (j - 1) * b *
            ∑ l ∈ Finset.range j,
              (((j - 1).choose l : ℕ) : ℝ) * (log b / log 2) ^ l *
                ∑ p ∈ Finset.range (l + 1),
                  (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) / ((log b) ^ p)
        else
          2 * (log 2) ^ (j - 1) * b *
            ((-1 : ℝ) ^ (q + 1) * Ring.choose (((2 * (q : ℝ) - 1) / 2)) (2 * q) *
              (2 * b) ^ (2 * q) *
              ∑ l ∈ Finset.range j,
                (((j - 1).choose l : ℕ) : ℝ) * (log b / log 2) ^ l *
                  ∑ p ∈ Finset.range (l + 1),
                    (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) /
                      (((2 * (q : ℝ) + 1) ^ (p + 1)) * (log b) ^ p)))
      (logSineBasic j θ) := by
  intro b
  rw [logSineBasic_def]
  have hbase := hasSum_logSine (j := j) (k := 0) (by omega) hθ0 hθpi
  have hlog2_ne : log 2 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hj_pow : (log 2) ^ j = (log 2) ^ (j - 1) * log 2 := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
  have hm_eq : j - 1 + 1 = j := by omega
  refine hbase.congr_fun fun q ↦ ?_
  dsimp only [b]
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte, pow_one, Nat.sub_zero, hm_eq, Nat.cast_zero, zero_add, one_pow,
      one_mul]
    rw [hj_pow]
    field_simp [hlog2_ne]
  · rw [ite_eq_right hq, ite_eq_right hq]
    simp only [Nat.zero_add, pow_one, Nat.sub_zero, hm_eq, Nat.factorial_zero, Nat.cast_one,
      one_mul]
    rw [stirlingQ_one_left (2 * q) 2, hj_pow]
    have harg : ((1 + ((2 * q : ℕ) : ℝ) - 2) / 2) = (2 * (q : ℝ) - 1) / 2 := by push_cast; ring
    have h2q1 : (((2 * q : ℕ) : ℝ) + 1) = 2 * (q : ℝ) + 1 := by push_cast; ring
    have h2qf : (((2 * q)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [harg, h2q1]
    field_simp [hlog2_ne, h2qf]

/-! ### Endpoint Counterexample for the Quotient Form at $\theta = \pi$ -/

/-- Endpoint counterexample for the quotient form of the generalized log-sine series at
$\theta = \pi$: at $j = 3, k = 1, \theta = \pi$ (satisfying $0 < \theta \le \pi$ and
$j \ge k + 1 \ge 2$), $\sin(\pi / 2) = 1$ and $\ln \sin(\pi / 2) = 0$, so the $\ell = 1, p = 1$
inner quotient $(\ln \sin(\pi / 2))^1 / (\ln \sin(\pi / 2))^1$ is a $0 / 0$ form (whereas the
unfactored $(\ln \sin(\pi / 2))^{1 - 1} = 0^0 = 1$ term in `hasSum_logSine_Ioc` contributes
$-1 / (2q + 2)^2 \ne 0$). Under real division (`0 / 0 = 0`), the literal quotient series omits
all $\ell = p = 1$ terms and disagrees with $\mathrm{Ls}_3^{(1)}(\pi)$. -/
theorem logSine_paper_at_pi_false :
    ¬ HasSum
      (fun q : ℕ ↦
        if q = 0 then
          -(log 2) ^ 3 * (2 * sin (π / 2) / log 2) ^ (1 + 1) *
            ∑ l ∈ Finset.range (3 - 1 - 1 + 1),
              (((3 - 1 - 1).choose l : ℕ) : ℝ) * (log (sin (π / 2)) / log 2) ^ l *
                ∑ p ∈ Finset.range (l + 1),
                  (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) /
                    (((((1 : ℕ) : ℝ) + 1) ^ (p + 1)) * (log (sin (π / 2))) ^ p)
        else
          (log 2) ^ 3 * (2 * sin (π / 2) / log 2) ^ (1 + 1) *
            (((1 : ℕ)! : ℝ) * ((-1 : ℝ) ^ (q + 1) / (((1 + 2 * q)! : ℕ) : ℝ)) *
              (2 * sin (π / 2)) ^ (2 * q) * stirlingQ (1 + 1) (2 * q) 2 *
              ∑ l ∈ Finset.range (3 - 1 - 1 + 1),
                (((3 - 1 - 1).choose l : ℕ) : ℝ) * (log (sin (π / 2)) / log 2) ^ l *
                  ∑ p ∈ Finset.range (l + 1),
                    (-1 : ℝ) ^ p * ((l.descFactorial p : ℕ) : ℝ) /
                      (((((1 + 2 * q : ℕ) : ℝ) + 1) ^ (p + 1)) * (log (sin (π / 2))) ^ p)))
      (logSine 3 1 π) := by
  intro hpaper
  have htrue := hasSum_logSine_Ioc (j := 3) (k := 1) (by omega) pi_pos le_rfl
  dsimp only at htrue
  have hdiff := htrue.sub hpaper
  rw [sub_self] at hdiff
  have hlog2_ne : log 2 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  revert hdiff
  generalize hdef : (fun q : ℕ ↦ _) = d
  intro hdiff
  have hd0 : d 0 = 1 := by
    rw [← hdef]
    simp only [↓reduceIte, sin_pi_div_two, log_one, Nat.reduceSub, Nat.reduceAdd,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, inv_one, one_mul, Nat.descFactorial_zero, mul_one, Nat.sub_self,
      zero_div, Nat.choose_self, pow_one, Nat.descFactorial_self, Nat.factorial_one, zero_pow_eq]
    norm_num
    field_simp [hlog2_ne]
    ring
  have hd_nonneg : ∀ q : ℕ, 0 ≤ d q := fun q ↦ by
    by_cases hq : q = 0
    · subst hq; linarith [hd0]
    · rw [← hdef]
      dsimp only
      rw [ite_eq_right hq, ite_eq_right hq, sin_pi_div_two, log_one, show 1 + 1 = 2 by rfl,
        stirlingQ_two_two_mul q]
      simp only [Nat.reduceSub, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, one_mul,
        Nat.choose_zero_right, pow_zero, inv_one, Nat.descFactorial_zero, Nat.sub_self, zero_div,
        Nat.choose_self, pow_one, Nat.descFactorial_self, zero_mul, add_zero, zero_add]
      have hneg : (-1 : ℝ) ^ (q + 1) * ((-1 : ℝ) ^ q * ((q ! : ℝ) ^ 2)) = -((q ! : ℝ) ^ 2) := by
        rw [pow_succ (-1 : ℝ) q]
        have hsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by rw [← mul_pow]; norm_num
        calc
          (-1 : ℝ) ^ q * -1 * ((-1 : ℝ) ^ q * ((q ! : ℝ) ^ 2))
              = -(((-1 : ℝ) ^ q * (-1 : ℝ) ^ q) * ((q ! : ℝ) ^ 2)) := by ring
          _ = -((q ! : ℝ) ^ 2) := by rw [hsq, one_mul]
      have hfac_ne : (((1 + 2 * q)! : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hden_ne : (((1 + 2 * q : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hrew_neg :
          (-1 : ℝ) ^ (q + 1) / (((1 + 2 * q)! : ℕ) : ℝ) * (2 : ℝ) ^ (2 * q) *
            ((-1 : ℝ) ^ q * ((q ! : ℝ) ^ 2)) =
          -((2 : ℝ) ^ (2 * q) * ((q ! : ℝ) ^ 2)) / (((1 + 2 * q)! : ℕ) : ℝ) := by
        calc
          (-1 : ℝ) ^ (q + 1) / (((1 + 2 * q)! : ℕ) : ℝ) * (2 : ℝ) ^ (2 * q) *
              ((-1 : ℝ) ^ q * ((q ! : ℝ) ^ 2))
              = ((-1 : ℝ) ^ (q + 1) * ((-1 : ℝ) ^ q * ((q ! : ℝ) ^ 2))) *
                  (2 : ℝ) ^ (2 * q) / (((1 + 2 * q)! : ℕ) : ℝ) := by ring
          _ = -((2 : ℝ) ^ (2 * q) * ((q ! : ℝ) ^ 2)) / (((1 + 2 * q)! : ℕ) : ℝ) := by
              rw [hneg]; ring
      have hval :
          (log 2) ^ 3 * (2 / log 2) ^ 2 *
            ((-1 : ℝ) ^ (q + 1) / (((1 + 2 * q)! : ℕ) : ℝ) * (2 : ℝ) ^ (2 * q) *
              ((-1 : ℝ) ^ q * ((q ! : ℝ) ^ 2)) *
              (1 / (((1 + 2 * q : ℕ) : ℝ) + 1) +
                (log 2)⁻¹ * ((-1 : ℝ) / ((((1 + 2 * q : ℕ) : ℝ) + 1) ^ 2)))) -
          (log 2) ^ 3 * (2 / log 2) ^ 2 *
            ((-1 : ℝ) ^ (q + 1) / (((1 + 2 * q)! : ℕ) : ℝ) * (2 : ℝ) ^ (2 * q) *
              ((-1 : ℝ) ^ q * ((q ! : ℝ) ^ 2)) *
              (1 / (((1 + 2 * q : ℕ) : ℝ) + 1))) =
          4 * ((2 : ℝ) ^ (2 * q) * ((q ! : ℝ) ^ 2)) /
            ((((1 + 2 * q)! : ℕ) : ℝ) * ((((1 + 2 * q : ℕ) : ℝ) + 1) ^ 2)) := by
        rw [hrew_neg]
        field_simp [hlog2_ne, hfac_ne, hden_ne]
        ring
      rw [hval]
      positivity
  have hle_sum := hdiff.summable.sum_le_tsum ({0} : Finset ℕ) fun q _ ↦ hd_nonneg q
  rw [hdiff.tsum_eq, Finset.sum_singleton, hd0] at hle_sum
  linarith

end Papers.arxiv_2101_10686
