module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pui Ho Lam, Hing Cheung So, Cheung Fat
   Chan, "Arbitrary order of convergence for Riesz fractional derivative via central difference
   method", arXiv:2108.03772v1, https://arxiv.org/abs/2108.03772. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.RieszDerivative
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Benchmarks and Discrepancy Counterexamples (`arXiv:2108.03772v1`)

Formalizes Section 4 analytical benchmark formulas and compiling counterexamples for the
discrepancies documented in `README.md#formalization-notes` from Lam, So, and Chan
(`arXiv:2108.03772v1`):

1. **Benchmark 1 (`rieszDeriv_pow_one_sub_pow`, Eq. (57))**: exact two-sided Riesz fractional
   derivative of $u(t) = t^q (1 - t)^q$ on $(0, 1)$ for $q \in \mathbb{N}$ and
   $\alpha \in (0, 2) \setminus \{1\}$, including the alternating binomial sign $(-1)^n$.
2. **Benchmark 2 (`fourierIntegral_indicator_cos` and `norm_fourierIntegral_indicator_cos_le`)**:
   explicit Fourier transform of $\mathbf{1}_{[0, 1]}(x)\cos(2\pi f x)$ as a sum of two shifted
   $\mathrm{sinc}$ lobes at $\omega = \pm 2\pi f$ and the $O(|\omega|^{-1})$ high-frequency bound.
3. **Compiling counterexamples for `README.md#formalization-notes`**:
   - `erratum_eq692_missing_alternating_sign`: omission of $(-1)^n$ in Eq. (57);
   - `erratum_eq734_cosine_series_mismatch`: $\sqrt{\pi}$ denominator mismatch in Eqs. (60)–(61);
   - `erratum_alg1_transposed_recurrence`: transposed recurrence in Algorithm 1 at $N = 1$;
   - `erratum_alg2_exponent_and_scaling`: sign/exponent mismatch in Algorithm 2 at $N_h = 2$;
   - `erratum_thm1_integrability_threshold`: non-integrability of
     $|\omega|^{\alpha + N}(1+|\omega|)^{-(N+2)}$ for $\alpha = 3/2 \in [1, 2)$ and $N = 2$.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2108_03772

/-! ### 1. Analytical Benchmark 1: Beta-Polynomial $u(x) = x^q (1 - x)^q$ -/

private lemma nat_ceil_bounds_of_Ioo {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    0 < (Nat.ceil α : ℝ) - α ∧ (Nat.ceil α : ℝ) - 1 < α ∧ α < (Nat.ceil α : ℝ) := by
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hc : Nat.ceil α = 1 :=
      (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by simpa using hα0, by simpa using hlt.le⟩
    rw [hc]; norm_num; exact ⟨by linarith, hα0, hlt⟩
  · have hc : Nat.ceil α = 2 :=
      (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by simpa using hgt, by simpa using hα2.le⟩
    rw [hc]; norm_num; exact ⟨by linarith, hgt, hα2⟩

/-- **Benchmark 1 (corrected Eq. (57) of `arXiv:2108.03772v1`)**: for $q \in \mathbb{N}$,
$\alpha \in (0, 2) \setminus \{1\}$, and $x \in (0, 1)$, the two-sided Riesz fractional derivative
of $u(t) = t^q (1 - t)^q$ on $(0, 1)$ is
$$(\mathcal{R}_{0, 1}^\alpha u)(x) = C_\alpha \sum_{n=0}^{q} (-1)^n \binom{q}{n}
  \frac{\Gamma(q + n + 1)}{\Gamma(q + n + 1 - \alpha)}
  \bigl(x^{q + n - \alpha} + (1 - x)^{q + n - \alpha}\bigr).$$ -/
theorem rieszDeriv_pow_one_sub_pow (q : ℕ) {α x : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    MeasureTheory.rieszDeriv 0 1 α (fun t : ℝ ↦ t ^ q * (1 - t) ^ q) x =
      MeasureTheory.rieszConstant α *
        ∑ n ∈ Finset.range (q + 1),
          (-1 : ℝ) ^ n * (Nat.choose q n : ℝ) *
            (Real.Gamma ((q + n : ℝ) + 1) / Real.Gamma ((q + n : ℝ) + 1 - α)) *
            (x ^ ((q + n : ℝ) - α) + (1 - x) ^ ((q + n : ℝ) - α)) := by
  obtain ⟨hγ, hα_lo, hα_hi⟩ := nat_ceil_bounds_of_Ioo hα0 hα2 hα1
  have hexp : (fun t : ℝ ↦ t ^ q * (1 - t) ^ q) =
      fun t : ℝ ↦ ∑ n ∈ Finset.range (q + 1),
        ((-1 : ℝ) ^ n * (Nat.choose q n : ℝ)) • (t - 0) ^ (q + n) := by
    ext t
    rw [sub_eq_add_neg 1 t, add_comm 1 (-t), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [neg_pow, one_pow, mul_one, sub_zero, pow_add, smul_eq_mul]
    ring
  have hleft : ∀ y : ℝ, 0 < y →
      riemannLiouvilleDerivOrder (Nat.ceil α) α 0 (fun t : ℝ ↦ t ^ q * (1 - t) ^ q) y =
        ∑ n ∈ Finset.range (q + 1),
          (-1 : ℝ) ^ n * (Nat.choose q n : ℝ) *
            (Real.Gamma ((q + n : ℝ) + 1) / Real.Gamma ((q + n : ℝ) + 1 - α)) *
            y ^ ((q + n : ℝ) - α) := by
    intro y hy
    rw [hexp, riemannLiouvilleDerivOrder_sum (Finset.range (q + 1))
      (fun n _ ↦ Eventually.of_forall fun z ↦ by
        have hsmul : (fun t : ℝ ↦ ((-1 : ℝ) ^ n * (Nat.choose q n : ℝ)) • (t - 0) ^ (q + n)) =
            ((-1 : ℝ) ^ n * (Nat.choose q n : ℝ)) • fun t : ℝ ↦ (t - 0) ^ (q + n) := rfl
        rw [hsmul]
        exact (ContinuousOn.riemannLiouvilleIntegrable hγ (by fun_prop)).smul _)
      (fun n _ ↦ by
        have hsmul :
            riemannLiouvilleIntegral ((Nat.ceil α : ℝ) - α) 0
              (fun t : ℝ ↦ ((-1 : ℝ) ^ n * (Nat.choose q n : ℝ)) • (t - 0) ^ (q + n)) =
            fun z : ℝ ↦ ((-1 : ℝ) ^ n * (Nat.choose q n : ℝ)) *
              riemannLiouvilleIntegral ((Nat.ceil α : ℝ) - α) 0
                (fun t : ℝ ↦ (t - 0) ^ (((q + n : ℕ) : ℝ))) z := by
          ext z
          simp only [riemannLiouvilleIntegral_def, smul_eq_mul, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          rw [Real.rpow_natCast]
          ring
        rw [hsmul]
        exact (contDiffAt_riemannLiouvilleIntegral_sub_rpow (m := Nat.ceil α)
          (β := ((q + n : ℕ) : ℝ)) (x := y) hγ
          (by linarith [Nat.cast_nonneg (α := ℝ) (q + n)]) hy).const_smul
          ((-1 : ℝ) ^ n * (Nat.choose q n : ℝ)))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change riemannLiouvilleDerivOrder (Nat.ceil α) α 0
      (((-1 : ℝ) ^ n * (Nat.choose q n : ℝ)) • fun t : ℝ ↦ (t - 0) ^ (q + n)) y = _
    rw [riemannLiouvilleDerivOrder_smul,
      riemannLiouvilleDerivOrder_sub_pow (q + n) hy hα_lo hα_hi, smul_eq_mul, sub_zero,
      ← Real.Gamma_nat_eq_factorial (q + n)]
    push_cast
    ring
  rw [MeasureTheory.rieszDeriv_eq_of_comp_sub_eq hx (fun s _ ↦ by ring),
    show (0 : ℝ) + 1 - x = 1 - x by ring, smul_eq_mul,
    hleft x hx.1, hleft (1 - x) (sub_pos.mpr hx.2), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-! ### 2. Analytical Benchmark 2: Truncated Cosine Fourier Transform and Sinc Decay -/

private lemma intervalIntegral_cexp_neg_I_mul_zero_one (a : ℝ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ)) =
      Complex.exp (-Complex.I * (a : ℂ) / 2) * (Real.sinc (a / 2) : ℂ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Real.sinc_zero]
  · let c : ℂ := -Complex.I * (a : ℂ)
    have hc : c ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ha)
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ))) x := by
      intro x _
      have hd : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      convert (hd.cexp).div_const c using 1
      dsimp only [c]
      rw [mul_div_cancel_right₀ _ hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      div_sub_div_same]
    have ha2 : a / 2 ≠ 0 := div_ne_zero ha two_ne_zero
    have ha2c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    rw [Real.sinc_of_ne_zero ha2, Complex.ofReal_div, Complex.ofReal_sin, Complex.sin]
    have hexp_split : Complex.exp c =
        Complex.exp (-Complex.I * (a : ℂ) / 2) * Complex.exp (-Complex.I * (a : ℂ) / 2) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp only [c]
      ring
    have hexp_one : (1 : ℂ) =
        Complex.exp (-Complex.I * (a : ℂ) / 2) * Complex.exp (Complex.I * (a : ℂ) / 2) := by
      rw [← Complex.exp_add]
      have h0 : -Complex.I * (a : ℂ) / 2 + Complex.I * (a : ℂ) / 2 = 0 := by ring
      rw [h0, Complex.exp_zero]
    rw [hexp_split, hexp_one]
    have harg1 : ((a / 2 : ℝ) : ℂ) * Complex.I = Complex.I * (a : ℂ) / 2 := by push_cast; ring
    have harg2 : -((a / 2 : ℝ) : ℂ) * Complex.I = -Complex.I * (a : ℂ) / 2 := by push_cast; ring
    rw [harg1, harg2]
    dsimp only [c]
    push_cast
    field_simp [Complex.I_ne_zero, ha2c]
    rw [Complex.I_sq]
    ring

/-- **Benchmark 2a (Section 4, following Eq. (61) of `arXiv:2108.03772v1`)**: the Fourier transform
of the truncated
cosine $u(x) = \cos(2\pi f x)\,\mathbf{1}_{[0, 1]}(x)$ is the sum of two shifted $\mathrm{sinc}$
functions centered at $\omega = \pm 2\pi f$. -/
theorem fourierIntegral_indicator_cos (f ω : ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1,
        Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (Real.cos (2 * Real.pi * f * x) : ℂ) =
      (1 / 2 : ℂ) *
        (Complex.exp (-Complex.I * ((ω - 2 * Real.pi * f : ℝ) : ℂ) / 2) *
            (Real.sinc ((ω - 2 * Real.pi * f) / 2) : ℂ) +
          Complex.exp (-Complex.I * ((ω + 2 * Real.pi * f : ℝ) : ℂ) / 2) *
            (Real.sinc ((ω + 2 * Real.pi * f) / 2) : ℂ)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hsplit : (fun x : ℝ ↦
      Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (Real.cos (2 * Real.pi * f * x) : ℂ)) =
      fun x : ℝ ↦ (1 / 2 : ℂ) *
        (Complex.exp (-Complex.I * ((ω - 2 * Real.pi * f : ℝ) : ℂ) * (x : ℂ)) +
          Complex.exp (-Complex.I * ((ω + 2 * Real.pi * f : ℝ) : ℂ) * (x : ℂ))) := by
    ext x
    rw [Complex.ofReal_cos, Complex.cos]
    have hexp1 : Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
        Complex.exp (((2 * Real.pi * f * x : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-Complex.I * ((ω - 2 * Real.pi * f : ℝ) : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 : Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
        Complex.exp (-((2 * Real.pi * f * x : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-Complex.I * ((ω + 2 * Real.pi * f : ℝ) : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
          ((Complex.exp (((2 * Real.pi * f * x : ℝ) : ℂ) * Complex.I) +
              Complex.exp (-((2 * Real.pi * f * x : ℝ) : ℂ) * Complex.I)) / 2)
        = (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
            Complex.exp (((2 * Real.pi * f * x : ℝ) : ℂ) * Complex.I) +
            Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
            Complex.exp (-((2 * Real.pi * f * x : ℝ) : ℂ) * Complex.I)) := by ring
      _ = (1 / 2 : ℂ) *
            (Complex.exp (-Complex.I * ((ω - 2 * Real.pi * f : ℝ) : ℂ) * (x : ℂ)) +
              Complex.exp (-Complex.I * ((ω + 2 * Real.pi * f : ℝ) : ℂ) * (x : ℂ))) := by
          rw [hexp1, hexp2]
  rw [hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral_cexp_neg_I_mul_zero_one (ω - 2 * Real.pi * f),
    intervalIntegral_cexp_neg_I_mul_zero_one (ω + 2 * Real.pi * f)]

/-- **Benchmark 2b (Section 4, following Eq. (61) of `arXiv:2108.03772v1`)**: for
$|\omega| \ge 4\pi |f|$ ($\omega \ne 0$),
the Fourier transform of $\mathbf{1}_{[0, 1]}(x)\cos(2\pi f x)$ obeys the $O(|\omega|^{-1})$ bound
$$\left\|\int_0^1 e^{-i\omega x}\cos(2\pi f x)\,dx\right\| \le \frac{4}{|\omega|}.$$ -/
theorem norm_fourierIntegral_indicator_cos_le {f ω : ℝ}
    (hω0 : ω ≠ 0) (hω : 4 * Real.pi * |f| ≤ |ω|) :
    ‖∫ x in Set.Icc (0 : ℝ) 1,
        Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (Real.cos (2 * Real.pi * f * x) : ℂ)‖ ≤
      4 / |ω| := by
  have hω_pos : 0 < |ω| := abs_pos.mpr hω0
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hnorm_exp : ∀ a : ℝ, ‖Complex.exp (-Complex.I * (a : ℂ) / 2)‖ = 1 := by
    intro a
    have hre : (-Complex.I * (a : ℂ) / 2).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hsinc_bound : ∀ a : ℝ, |ω| / 2 ≤ |a| → |Real.sinc (a / 2)| ≤ 4 / |ω| := by
    intro a ha
    have ha_pos : 0 < |a| := lt_of_lt_of_le (by positivity) ha
    have ha2_ne : a / 2 ≠ 0 := div_ne_zero (abs_pos.mp ha_pos) two_ne_zero
    rw [Real.sinc_of_ne_zero ha2_ne, abs_div, abs_div, abs_of_pos h2_pos]
    calc
      |Real.sin (a / 2)| / (|a| / 2) ≤ 1 / (|a| / 2) := by
        gcongr
        exact Real.abs_sin_le_one (a / 2)
      _ ≤ 1 / ((|ω| / 2) / 2) := by
        gcongr
      _ = 4 / |ω| := by ring
  have hsub_ge : |ω| / 2 ≤ |ω - 2 * Real.pi * f| := by
    have htri : |ω| - |2 * Real.pi * f| ≤ |ω - 2 * Real.pi * f| := abs_sub_abs_le_abs_sub ω _
    rw [abs_mul, abs_mul, abs_of_pos h2_pos, abs_of_pos Real.pi_pos] at htri
    linarith
  have hadd_ge : |ω| / 2 ≤ |ω + 2 * Real.pi * f| := by
    have htri : |ω| - |-(2 * Real.pi * f)| ≤ |ω - -(2 * Real.pi * f)| :=
      abs_sub_abs_le_abs_sub ω _
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_mul, abs_of_pos h2_pos,
      abs_of_pos Real.pi_pos] at htri
    linarith
  rw [fourierIntegral_indicator_cos, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  calc
    (1 / 2 : ℝ) *
        ‖Complex.exp (-Complex.I * ((ω - 2 * Real.pi * f : ℝ) : ℂ) / 2) *
            (Real.sinc ((ω - 2 * Real.pi * f) / 2) : ℂ) +
          Complex.exp (-Complex.I * ((ω + 2 * Real.pi * f : ℝ) : ℂ) / 2) *
            (Real.sinc ((ω + 2 * Real.pi * f) / 2) : ℂ)‖
      ≤ (1 / 2 : ℝ) *
          (‖Complex.exp (-Complex.I * ((ω - 2 * Real.pi * f : ℝ) : ℂ) / 2) *
              (Real.sinc ((ω - 2 * Real.pi * f) / 2) : ℂ)‖ +
            ‖Complex.exp (-Complex.I * ((ω + 2 * Real.pi * f : ℝ) : ℂ) / 2) *
              (Real.sinc ((ω + 2 * Real.pi * f) / 2) : ℂ)‖) := by
        gcongr
        exact norm_add_le _ _
    _ = (1 / 2 : ℝ) * (|Real.sinc ((ω - 2 * Real.pi * f) / 2)| +
          |Real.sinc ((ω + 2 * Real.pi * f) / 2)|) := by
        rw [norm_mul, norm_mul, hnorm_exp, hnorm_exp, one_mul, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (1 / 2 : ℝ) * (4 / |ω| + 4 / |ω|) := by
        gcongr
        · exact hsinc_bound _ hsub_ge
        · exact hsinc_bound _ hadd_ge
    _ = 4 / |ω| := by ring

/-! ### 3. Compiling Counterexamples for `README.md#formalization-notes` -/

/-- **Discrepancy 1 (Eq. (57) of `arXiv:2108.03772v1`)**: omitting the alternating sign $(-1)^n$ in
Eq. (57) for $u(t) = t^q(1 - t)^q$ at $q = 1$, $\alpha = 1/2$, $x = 1/2$ produces
$-10 / (3\sqrt{\pi})$ instead of the true Riesz fractional derivative $-2 / (3\sqrt{\pi})$. -/
theorem erratum_eq692_missing_alternating_sign :
    let unsignedEq692 : ℝ := MeasureTheory.rieszConstant (1 / 2) *
      ∑ n ∈ Finset.range 2, (Nat.choose 1 n : ℝ) *
        (Real.Gamma ((1 + n : ℝ) + 1) / Real.Gamma ((1 + n : ℝ) + 1 - 1 / 2)) *
        ((1 / 2 : ℝ) ^ ((1 + n : ℝ) - 1 / 2) + (1 - 1 / 2 : ℝ) ^ ((1 + n : ℝ) - 1 / 2))
    unsignedEq692 = -10 / (3 * Real.sqrt Real.pi) ∧
      MeasureTheory.rieszDeriv 0 1 (1 / 2) (fun t : ℝ ↦ t * (1 - t)) (1 / 2) =
        -2 / (3 * Real.sqrt Real.pi) ∧
      unsignedEq692 ≠
        MeasureTheory.rieszDeriv 0 1 (1 / 2) (fun t : ℝ ↦ t * (1 - t)) (1 / 2) := by
  dsimp only
  have hG12 : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hG2 : Real.Gamma ((1 + (0 : ℝ)) + 1) = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  have hG3 : Real.Gamma ((1 + (1 : ℝ)) + 1) = 2 := by
    rw [show (1 + (1 : ℝ)) + 1 = (2 : ℕ) + 1 by norm_num]
    simpa [Nat.factorial] using Real.Gamma_nat_eq_factorial 2
  have hG32 : Real.Gamma ((1 + (0 : ℝ)) + 1 - 1 / 2) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (1 + (0 : ℝ)) + 1 - 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num), hG12]
  have hG52 : Real.Gamma ((1 + (1 : ℝ)) + 1 - 1 / 2) = 3 / 4 * Real.sqrt Real.pi := by
    rw [show (1 + (1 : ℝ)) + 1 - 1 / 2 = (1 / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), hG12]
    ring
  have hr12 : (1 / 2 : ℝ) ^ ((1 + (0 : ℝ)) - 1 / 2) = (Real.sqrt 2)⁻¹ := by
    rw [show (1 + (0 : ℝ)) - 1 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
      Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
  have hr32 : (1 / 2 : ℝ) ^ ((1 + (1 : ℝ)) - 1 / 2) = 1 / 2 * (Real.sqrt 2)⁻¹ := by
    rw [show (1 + (1 : ℝ)) - 1 / 2 = 1 + 1 / 2 by ring, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one,
      one_div (Real.sqrt 2)]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hval :
      MeasureTheory.rieszConstant (1 / 2) *
        ∑ n ∈ Finset.range 2, (Nat.choose 1 n : ℝ) *
          (Real.Gamma ((1 + n : ℝ) + 1) / Real.Gamma ((1 + n : ℝ) + 1 - 1 / 2)) *
          ((1 / 2 : ℝ) ^ ((1 + n : ℝ) - 1 / 2) + (1 - 1 / 2 : ℝ) ^ ((1 + n : ℝ) - 1 / 2)) =
      -10 / (3 * Real.sqrt Real.pi) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, MeasureTheory.rieszConstant_half]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_zero,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    rw [hG2, hG3, hG32, hG52, hr12, hr32]
    field_simp [hsq2_ne, hpi_ne]
    nlinarith [hsq2]
  refine ⟨hval, MeasureTheory.rieszDeriv_quadratic_midpoint, ?_⟩
  rw [hval, MeasureTheory.rieszDeriv_quadratic_midpoint]
  intro heq
  have hmul := congrArg (· * (3 * Real.sqrt Real.pi)) heq
  field_simp [hpi_ne] at hmul
  norm_num at hmul

/-- **Discrepancy 2 (Eqs. (60)–(61) of `arXiv:2108.03772v1`)**: in the hypergeometric formula for
${}_0 D_x^\alpha \cos(2\pi f x)$, placing $\sqrt{\pi}$ in the denominator instead of the numerator
scales the entire series by $\pi^{-1}$: at $\alpha = 1/2$, $f = 1$, $x = 1/4$, the leading
$x^{-1/2}$ term of Eq. (61) evaluates to $2 / (\pi\sqrt{\pi})$ whereas the true leading
Riemann–Liouville term $(1/4)^{-1/2} / \Gamma(1/2)$ equals $2 / \sqrt{\pi}$. -/
theorem erratum_eq734_cosine_series_mismatch :
    let eq734LeadingTerm : ℝ :=
      ((1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) / (2 ^ (2 - (1 / 2 : ℝ)) * Real.sqrt Real.pi)) *
        (((1 / 2 : ℝ) - 2) * ((1 / 2 : ℝ) - 1) /
          (Real.Gamma ((3 - (1 / 2 : ℝ)) / 2) * Real.Gamma ((4 - (1 / 2 : ℝ)) / 2)))
    let trueLeadingTerm : ℝ := (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - (1 / 2 : ℝ))
    eq734LeadingTerm = 2 / (Real.pi * Real.sqrt Real.pi) ∧
      trueLeadingTerm = 2 / Real.sqrt Real.pi ∧
      eq734LeadingTerm ≠ trueLeadingTerm := by
  dsimp only
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hr14 : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2pow : (2 : ℝ) ^ (2 - (1 / 2 : ℝ)) = 2 * Real.sqrt 2 := by
    rw [show (2 : ℝ) - 1 / 2 = 1 + 1 / 2 by ring, Real.rpow_add h2_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hdup := Real.Gamma_mul_Gamma_add_half (3 / 4 : ℝ)
  have hG32 : Real.Gamma (2 * (3 / 4 : ℝ)) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show 2 * (3 / 4 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have h2pow_neg : (2 : ℝ) ^ (1 - 2 * (3 / 4 : ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [show 1 - 2 * (3 / 4 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg zero_le_two,
      ← Real.sqrt_eq_rpow]
  have hG74 : Real.Gamma ((4 - (1 / 2 : ℝ)) / 2) = (3 / 4 : ℝ) * Real.Gamma (3 / 4) := by
    rw [show (4 - (1 / 2 : ℝ)) / 2 = (3 / 4 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num)]
  have hG54 : Real.Gamma ((3 - (1 / 2 : ℝ)) / 2) = Real.Gamma ((3 / 4 : ℝ) + 1 / 2) := by
    congr 1; ring
  have hprod : Real.Gamma ((3 - (1 / 2 : ℝ)) / 2) * Real.Gamma ((4 - (1 / 2 : ℝ)) / 2) =
      3 * Real.pi / (8 * Real.sqrt 2) := by
    rw [hG54, hG74]
    calc
      Real.Gamma ((3 / 4 : ℝ) + 1 / 2) * ((3 / 4 : ℝ) * Real.Gamma (3 / 4))
        = (3 / 4 : ℝ) * (Real.Gamma (3 / 4) * Real.Gamma ((3 / 4 : ℝ) + 1 / 2)) := by ring
      _ = (3 / 4 : ℝ) * (1 / 2 * Real.sqrt Real.pi * (Real.sqrt 2)⁻¹ * Real.sqrt Real.pi) := by
          rw [hdup, hG32, h2pow_neg]
      _ = 3 * (Real.sqrt Real.pi * Real.sqrt Real.pi) / (8 * Real.sqrt 2) := by ring
      _ = 3 * Real.pi / (8 * Real.sqrt 2) := by rw [Real.mul_self_sqrt Real.pi_pos.le]
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have heq1 :
      ((1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) / (2 ^ (2 - (1 / 2 : ℝ)) * Real.sqrt Real.pi)) *
        (((1 / 2 : ℝ) - 2) * ((1 / 2 : ℝ) - 1) /
          (Real.Gamma ((3 - (1 / 2 : ℝ)) / 2) * Real.Gamma ((4 - (1 / 2 : ℝ)) / 2))) =
      2 / (Real.pi * Real.sqrt Real.pi) := by
    rw [hr14, h2pow, hprod]
    field_simp [hsq2_ne, hpi_ne, hsqrt_pi_ne]
    ring
  have heq2 : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - (1 / 2 : ℝ)) =
      2 / Real.sqrt Real.pi := by
    rw [hr14, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, Real.Gamma_one_half_eq]
  refine ⟨heq1, heq2, ?_⟩
  rw [heq1, heq2]
  intro heq
  have hmul := congrArg (· * (Real.pi * Real.sqrt Real.pi)) heq
  field_simp [hpi_ne, hsqrt_pi_ne] at hmul
  linarith [Real.pi_gt_three]

/-- **Discrepancy 3 (Section 2, Algorithm 1 of `arXiv:2108.03772v1`)**: at $N = 1$,
Algorithm 1 outputs
$\mathbf{V}_{\mathrm{alg1}}(1) = \begin{bmatrix} 1 & 0 \\ -2 & 1 \end{bmatrix}$
(the transpose of the intended inverse), whose product with
$\begin{bmatrix} 1 & 2 \\ 0 & -1 \end{bmatrix}$
is $\begin{bmatrix} 1 & 2 \\ -2 & -5 \end{bmatrix} \ne \mathbf{I}_2$. -/
theorem erratum_alg1_transposed_recurrence :
    let vAlg1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-2, 1]]
    let cMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, -1]]
    vAlg1 * cMat = Matrix.of ![![1, 2], ![-2, -5]] ∧ vAlg1 * cMat ≠ 1 := by
  dsimp only
  have hprod : (Matrix.of ![![(1 : ℝ), 0], ![-2, 1]]) * (Matrix.of ![![(1 : ℝ), 2], ![0, -1]]) =
      Matrix.of ![![1, 2], ![-2, -5]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨hprod, ?_⟩
  rw [hprod]
  intro h1
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h1
  simp at h01

/-- **Discrepancy 4 (Section 2, Algorithm 2 of `arXiv:2108.03772v1`)**: at
$N_h = 2$ and $\alpha = 1$, the true series reciprocal coefficient
$b_2 = a_1^2 - a_2 = \alpha(5\alpha + 2)/5760 = 7/5760$ disagrees with
$(-4)^2 a_2 = 16\alpha(5\alpha - 2)/5760 = 48/5760$. -/
theorem erratum_alg2_exponent_and_scaling :
    let a1 : ℝ → ℝ := fun α ↦ -α / 24
    let a2 : ℝ → ℝ := fun α ↦ α * (5 * α - 2) / 5760
    let trueB2 : ℝ → ℝ := fun α ↦ (a1 α) ^ 2 - a2 α
    let alg2B2 : ℝ → ℝ := fun α ↦ (-4 : ℝ) ^ 2 * a2 α
    trueB2 1 = 7 / 5760 ∧ alg2B2 1 = 48 / 5760 ∧ trueB2 1 ≠ alg2B2 1 := by
  dsimp only
  norm_num

/-- **Discrepancy 5 (Section 3, Theorem 1 of `arXiv:2108.03772v1`)**: for
$\alpha = 3/2 \in [1, 2)$ and $N = 2$, $f \in C^N$ only guarantees $|\tilde{f}(\omega)| =
O(|\omega|^{-(N+2)}) = O(|\omega|^{-4})$, so the frequency-domain error majorant
$\omega^{\alpha + N}(1 + \omega)^{-(N+2)} = \omega^{7/2}(1 + \omega)^{-4} \sim \omega^{-1/2}$
fails to be integrable on $(1, \infty)$. -/
theorem erratum_thm1_integrability_threshold :
    ¬ MeasureTheory.IntegrableOn
        (fun ω : ℝ ↦ ω ^ ((3 / 2 : ℝ) + 2) * (1 + ω) ^ (-(4 : ℝ))) (Set.Ioi 1) := by
  intro hint
  have hdom : MeasureTheory.IntegrableOn
      (fun ω : ℝ ↦ (2 : ℝ) ^ (-(4 : ℝ)) * ω ^ (-(1 / 2 : ℝ))) (Set.Ioi 1) := by
    refine hint.mono' ?_ ?_
    · refine (ContinuousOn.mul continuousOn_const
        (continuousOn_id.rpow_const fun ω (hω : 1 < ω) ↦
          Or.inl (zero_lt_one.trans hω).ne')).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω : 1 < ω)
      have hω_pos : 0 < ω := zero_lt_one.trans hω
      have h1ω_pos : 0 < 1 + ω := by linarith
      have hle : (2 * ω) ^ (-(4 : ℝ)) ≤ (1 + ω) ^ (-(4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos h1ω_pos (by linarith) (by norm_num)
      rw [Real.mul_rpow (by norm_num) hω_pos.le] at hle
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        (2 : ℝ) ^ (-(4 : ℝ)) * ω ^ (-(1 / 2 : ℝ))
          = (2 : ℝ) ^ (-(4 : ℝ)) * (ω ^ ((3 / 2 : ℝ) + 2) * ω ^ (-(4 : ℝ))) := by
              rw [← Real.rpow_add hω_pos]
              congr 2
              ring
        _ = ω ^ ((3 / 2 : ℝ) + 2) * ((2 : ℝ) ^ (-(4 : ℝ)) * ω ^ (-(4 : ℝ))) := by ring
        _ ≤ ω ^ ((3 / 2 : ℝ) + 2) * (1 + ω) ^ (-(4 : ℝ)) := by gcongr
  have hscaled : MeasureTheory.IntegrableOn (fun ω : ℝ ↦ ω ^ (-(1 / 2 : ℝ))) (Set.Ioi 1) := by
    refine IntegrableOn.congr_fun (hdom.const_mul ((2 : ℝ) ^ (4 : ℝ))) (fun ω _ ↦ ?_)
      measurableSet_Ioi
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := -(1 / 2 : ℝ)) (by norm_num) hscaled

end Papers.arxiv_2108_03772
