module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Dolera, Stefano Favaro, "A
   compound Poisson perspective of Ewens-Pitman sampling model", arXiv:2111.02731,
   https://arxiv.org/abs/2111.02731. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02731.NormalizerAsymptotics

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier Integral Representation for Generalized Factorial Coefficients (`arXiv:2111.02731v1`)

This module supplies the Fourier integral representation used in the Sibuya local limit theorem
of Dolera and Favaro (`arXiv:2111.02731v1`, Section 2, proof of Theorem 4 (i)):

- **Fourier integral representation (`factorial_div_mul_genFactCoeff_eq_integral`)**:
  for $\alpha \in (0, 1)$ and $n, k \in \mathbb{N}$,
  $$\frac{k!}{n!}\,\mathscr{C}(n, k; \alpha) =
    \frac{1}{2\pi} \mathrm{Re}\!\left(
      \int_{-\pi}^{\pi} e^{-i n \xi} \left(1 - (1 - e^{i\xi})^\alpha\right)^k d\xi
    \right).$$
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Nat Real

namespace Papers.arxiv_2111_02731

public section

private lemma neg_one_pow_mul_ringChoose_eq (a : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose a n = (ascPochhammer ℝ n).eval (-a) / (n ! : ℝ) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, ← Polynomial.aeval_eq_smeval,
    Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    descPochhammer_map, ascPochhammer_eval_neg_eq_descPochhammer]
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn_ne]

private lemma genFactCoeff_eq_sum_ringChoose (n k : ℕ) (α : ℝ) :
    (k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * ((-1 : ℝ) ^ n * Ring.choose ((j : ℝ) * α) n) := by
  rw [genFactCoeff_def]
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc
    (k ! : ℝ) / (n ! : ℝ) * ((k ! : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * (-1 : ℝ) ^ j *
          (ascPochhammer ℝ n).eval (-(j : ℝ) * α))
      = ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
            ((ascPochhammer ℝ n).eval (-((j : ℝ) * α)) / (n ! : ℝ)) := by
          rw [← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hk_ne, one_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [neg_mul]
          ring
    _ = ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * ((-1 : ℝ) ^ n * Ring.choose ((j : ℝ) * α) n) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [neg_one_pow_mul_ringChoose_eq]

private lemma intervalIntegral_exp_int_sub_mul_I (m n : ℕ) :
    (∫ ξ in (-π)..π, Complex.exp (((m : ℤ) - (n : ℤ) : ℤ) * ξ * Complex.I)) =
      if m = n then (2 * π : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp [two_mul]
  · have hc_ne : (((m : ℤ) - (n : ℤ) : ℤ) * Complex.I : ℂ) ≠ 0 := by
      have hmn_z : (m : ℤ) - (n : ℤ) ≠ 0 :=
        sub_ne_zero.mpr fun hmn ↦ h (Int.ofNat.inj hmn)
      have hmn : (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hmn_z
      exact mul_ne_zero hmn Complex.I_ne_zero
    have hcongr :
        (∫ ξ in (-π)..π, Complex.exp (((m : ℤ) - (n : ℤ) : ℤ) * ξ * Complex.I)) =
          ∫ ξ in (-π)..π, Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) * Complex.I) * ξ) := by
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      ring_nf
    rw [hcongr, integral_exp_mul_complex hc_ne]
    have hper :
        Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) * Complex.I) * (π : ℂ)) =
          Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) * Complex.I) * ((-π : ℝ) : ℂ)) := by
      have hdiff :
          (((m : ℤ) - (n : ℤ) : ℤ) * Complex.I) * (π : ℂ) =
            (((m : ℤ) - (n : ℤ) : ℤ) * Complex.I) * ((-π : ℝ) : ℂ) +
              ((m : ℤ) - (n : ℤ) : ℤ) * (2 * π * Complex.I) := by
        push_cast
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

private lemma integral_sub_r_exp_cpow_mul (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a : ℝ) :
    (∫ ξ in (-π)..π, Complex.exp (-((n : ℂ) * ξ * Complex.I)) *
        (1 - (r : ℂ) * Complex.exp (ξ * Complex.I)) ^ (a : ℂ)) =
      (2 * π : ℂ) * ((-1 : ℂ) ^ n * (Ring.choose a n : ℂ) * (r : ℂ) ^ n) := by
  have h1m : 1 ≤ (binomialSeries ℂ (a : ℂ)).radius := binomialSeries_radius_ge_one
  have hr_rad : (-r : ℂ) ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ (a : ℂ)).radius := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    exact lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr hr1) h1m
  have hsum_norm : Summable fun m : ℕ ↦ ‖Ring.choose (a : ℂ) m‖ * r ^ m := by
    have hs := (binomialSeries ℂ (a : ℂ)).summable_norm_apply (x := (-r : ℂ)) hr_rad
    refine hs.congr fun m ↦ ?_
    simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, norm_mul,
      norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0]
  let F : ℕ → ℝ → ℂ := fun m ξ ↦
    ((-1 : ℂ) ^ m * Ring.choose (a : ℂ) m * (r : ℂ) ^ m) *
      Complex.exp (((m : ℤ) - (n : ℤ) : ℤ) * ξ * Complex.I)
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-π) π)
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := by
    intro m
    have hcont : Continuous (F m) := by fun_prop
    exact hcont.integrableOn_Ioc
  have hF_sum_int : Summable fun m : ℕ ↦ ∫ ξ, ‖F m ξ‖ ∂μ := by
    have hnorm : ∀ m ξ, ‖F m ξ‖ = ‖Ring.choose (a : ℂ) m‖ * r ^ m := by
      intro m ξ
      have hexp : ‖Complex.exp (((m : ℤ) - (n : ℤ) : ℤ) * ξ * Complex.I)‖ = 1 := by
        have : (((m : ℤ) - (n : ℤ) : ℤ) * ξ * Complex.I) =
            (((((m : ℤ) - (n : ℤ) : ℤ) * ξ : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      simp only [F, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hr0, hexp, mul_one]
    have h_eq : (fun m : ℕ ↦ ∫ ξ, ‖F m ξ‖ ∂μ) =
        fun m : ℕ ↦ (2 * π) * (‖Ring.choose (a : ℂ) m‖ * r ^ m) := by
      ext m
      simp_rw [hnorm]
      rw [integral_const, smul_eq_mul]
      have hμ : μ.real Set.univ = 2 * π := by
        simp [μ, Measure.real_def, Real.volume_Ioc, two_mul, Real.pi_nonneg]
      rw [hμ]
    rw [h_eq]
    exact hsum_norm.mul_left (2 * π)
  have h_pt : ∀ ξ : ℝ,
      Complex.exp (-((n : ℂ) * ξ * Complex.I)) *
          (1 - (r : ℂ) * Complex.exp (ξ * Complex.I)) ^ (a : ℂ) =
        ∑' m : ℕ, F m ξ := by
    intro ξ
    have hnorm_lt : ‖-((r : ℂ) * Complex.exp (ξ * Complex.I))‖ < 1 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    have hy_mem : -((r : ℂ) * Complex.exp (ξ * Complex.I)) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ENNReal.ofReal_lt_one.mpr hnorm_lt
    have hhas :
        HasSum (fun m : ℕ ↦
            Ring.choose (a : ℂ) m * (-((r : ℂ) * Complex.exp (ξ * Complex.I))) ^ m)
          ((1 + (-((r : ℂ) * Complex.exp (ξ * Complex.I)))) ^ (a : ℂ)) := by
      have hs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (a : ℂ))).hasSum hy_mem
      rw [zero_add] at hs
      refine hs.congr_fun fun m ↦ ?_
      simp [binomialSeries, mul_comm]
    have hpow : (1 + (-((r : ℂ) * Complex.exp (ξ * Complex.I)))) =
        1 - (r : ℂ) * Complex.exp (ξ * Complex.I) := by ring
    rw [hpow] at hhas
    have hhas2 := hhas.mul_left (Complex.exp (-((n : ℂ) * ξ * Complex.I)))
    have hF_eq : ∀ m : ℕ,
        Complex.exp (-((n : ℂ) * ξ * Complex.I)) *
            (Ring.choose (a : ℂ) m * (-((r : ℂ) * Complex.exp (ξ * Complex.I))) ^ m) = F m ξ := by
      intro m
      have hterm : (-((r : ℂ) * Complex.exp (ξ * Complex.I))) ^ m =
          (-1 : ℂ) ^ m * (r : ℂ) ^ m * Complex.exp ((m : ℂ) * ξ * Complex.I) := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc]
        congr 1
        ring_nf
      rw [hterm]
      simp only [F]
      calc
        Complex.exp (-((n : ℂ) * ξ * Complex.I)) *
            (Ring.choose (a : ℂ) m *
              ((-1 : ℂ) ^ m * (r : ℂ) ^ m * Complex.exp ((m : ℂ) * ξ * Complex.I)))
          = ((-1 : ℂ) ^ m * Ring.choose (a : ℂ) m * (r : ℂ) ^ m) *
              (Complex.exp ((m : ℂ) * ξ * Complex.I) *
                Complex.exp (-((n : ℂ) * ξ * Complex.I))) := by
              ring
        _ = ((-1 : ℂ) ^ m * Ring.choose (a : ℂ) m * (r : ℂ) ^ m) *
              Complex.exp (((m : ℤ) - (n : ℤ) : ℤ) * ξ * Complex.I) := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
    simp_rw [hF_eq] at hhas2
    exact hhas2.tsum_eq.symm
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle]
  calc
    ∫ ξ in Set.Ioc (-π) π,
        Complex.exp (-((n : ℂ) * ξ * Complex.I)) *
          (1 - (r : ℂ) * Complex.exp (ξ * Complex.I)) ^ (a : ℂ)
      = ∫ ξ, (∑' m : ℕ, F m ξ) ∂μ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ h_pt ξ
    _ = ∑' m : ℕ, ∫ ξ, F m ξ ∂μ :=
          (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_int).symm
    _ = ∑' m : ℕ,
          ((-1 : ℂ) ^ m * Ring.choose (a : ℂ) m * (r : ℂ) ^ m) *
            (if m = n then (2 * π : ℂ) else 0) := by
          refine tsum_congr fun m ↦ ?_
          dsimp only [F]
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hle,
            intervalIntegral_exp_int_sub_mul_I m n]
    _ = ((-1 : ℂ) ^ n * Ring.choose (a : ℂ) n * (r : ℂ) ^ n) * (2 * π : ℂ) := by
          rw [tsum_eq_single n]
          · simp
          · intro m hm
            simp [hm]
    _ = (2 * π : ℂ) * ((-1 : ℂ) ^ n * (Ring.choose a n : ℂ) * (r : ℂ) ^ n) := by
          ring

private lemma integral_r_pow_k_eq (n k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    (∫ ξ in (-π)..π, Complex.exp (-((n : ℂ) * ξ * Complex.I)) *
        (1 - (1 - (r : ℂ) * Complex.exp (ξ * Complex.I)) ^ (α : ℂ)) ^ k) =
      (2 * π : ℂ) * (r : ℂ) ^ n * (((k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α : ℝ) : ℂ) := by
  have hexp_fn : ∀ ξ : ℝ,
      Complex.exp (-((n : ℂ) * ξ * Complex.I)) *
          (1 - (1 - (r : ℂ) * Complex.exp (ξ * Complex.I)) ^ (α : ℂ)) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ j * (Nat.choose k j : ℂ)) *
            (Complex.exp (-((n : ℂ) * ξ * Complex.I)) *
              (1 - (r : ℂ) * Complex.exp (ξ * Complex.I)) ^ (((j : ℝ) * α : ℝ) : ℂ)) := by
    intro ξ
    have hpow : (1 - (1 - (r : ℂ) * Complex.exp (ξ * Complex.I)) ^ (α : ℂ)) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ j * (Nat.choose k j : ℂ) *
            (1 - (r : ℂ) * Complex.exp (ξ * Complex.I)) ^ (((j : ℝ) * α : ℝ) : ℂ) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← Complex.cpow_nat_mul]
      push_cast
      ring_nf
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_j : ∀ j ∈ Finset.range (k + 1),
      IntervalIntegrable (fun ξ : ℝ ↦
        ((-1 : ℂ) ^ j * (Nat.choose k j : ℂ)) *
          (Complex.exp (-((n : ℂ) * ξ * Complex.I)) *
            (1 - (r : ℂ) * Complex.exp (ξ * Complex.I)) ^ (((j : ℝ) * α : ℝ) : ℂ)))
        volume (-π) π := by
    intro j _
    refine Continuous.intervalIntegrable ?_ _ _
    have hcont_pow : Continuous fun ξ : ℝ ↦
        (1 - (r : ℂ) * Complex.exp (ξ * Complex.I)) ^ (((j : ℝ) * α : ℝ) : ℂ) := by
      refine continuous_iff_continuousAt.mpr fun ξ ↦ ?_
      refine (continuousAt_cpow_const ?_).comp (by fun_prop)
      rw [Complex.mem_slitPlane_iff]
      refine Or.inl ?_
      have hre : (1 - (r : ℂ) * Complex.exp (ξ * Complex.I)).re = 1 - r * Real.cos ξ := by
        simp [Complex.exp_ofReal_mul_I_re]
      rw [hre]
      nlinarith [Real.cos_le_one ξ, hr0, hr1]
    fun_prop
  rw [intervalIntegral.integral_congr (fun ξ _ ↦ hexp_fn ξ),
    intervalIntegral.integral_finsetSum hint_j]
  simp_rw [intervalIntegral.integral_const_mul,
    integral_sub_r_exp_cpow_mul n hr0 hr1]
  rw [genFactCoeff_eq_sum_ringChoose]
  push_cast [Complex.ofReal_choose]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Fourier integral representation of the generalized factorial coefficient (`arXiv:2111.02731v1`,
Section 2): for $\alpha \in (0, 1)$ and $n, k \in \mathbb{N}$,
$$\frac{k!}{n!}\,\mathscr{C}(n, k; \alpha) =
  (2\pi)^{-1} \left(\int_{-\pi}^{\pi} e^{-i n \xi}
    \left(1 - (1 - e^{i\xi})^\alpha\right)^k d\xi\right).\mathrm{re}.$$ -/
theorem factorial_div_mul_genFactCoeff_eq_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (n k : ℕ) :
    (k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α =
      (2 * π)⁻¹ *
        (∫ ξ in (-π)..π,
          Complex.exp (-((n : ℂ) * ξ * Complex.I)) *
            (1 - (1 - Complex.exp (ξ * Complex.I)) ^ (α : ℂ)) ^ k).re := by
  let r : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hr0 : ∀ m : ℕ, 0 ≤ r m := fun m ↦ by
    have : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith [show r m = 1 - 1 / ((m : ℝ) + 2) from rfl]
  have hr1 : ∀ m : ℕ, r m < 1 := fun m ↦ by
    have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    linarith [show r m = 1 - 1 / ((m : ℝ) + 2) from rfl]
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub hdiv
  let F : ℕ → ℝ → ℂ := fun m ξ ↦
    Complex.exp (-((n : ℂ) * ξ * Complex.I)) *
      (1 - (1 - (r m : ℂ) * Complex.exp (ξ * Complex.I)) ^ (α : ℂ)) ^ k
  let f : ℝ → ℂ := fun ξ ↦
    Complex.exp (-((n : ℂ) * ξ * Complex.I)) *
      (1 - (1 - Complex.exp (ξ * Complex.I)) ^ (α : ℂ)) ^ k
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-π) π)
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hF_meas : ∀ᶠ m in atTop, AEStronglyMeasurable (F m) μ := by
    refine Eventually.of_forall fun m ↦ ?_
    have hcont : Continuous (F m) := by
      have hcont_pow : Continuous fun ξ : ℝ ↦
          (1 - (r m : ℂ) * Complex.exp (ξ * Complex.I)) ^ (α : ℂ) := by
        refine continuous_iff_continuousAt.mpr fun ξ ↦ ?_
        refine (continuousAt_cpow_const ?_).comp (by fun_prop)
        rw [Complex.mem_slitPlane_iff]
        refine Or.inl ?_
        have hre : (1 - (r m : ℂ) * Complex.exp (ξ * Complex.I)).re = 1 - r m * Real.cos ξ := by
          simp [Complex.exp_ofReal_mul_I_re]
        rw [hre]
        nlinarith [Real.cos_le_one ξ, hr0 m, hr1 m]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hF_bound : ∃ C : ℝ, ∀ᶠ m in atTop, ∀ᵐ ξ ∂μ, ‖F m ξ‖ ≤ C := by
    refine ⟨(3 : ℝ) ^ k, Eventually.of_forall fun m ↦ ae_of_all _ fun ξ ↦ ?_⟩
    have hexp1 : ‖Complex.exp (-((n : ℂ) * ξ * Complex.I))‖ = 1 := by
      have : -((n : ℂ) * ξ * Complex.I) = (((-(n : ℝ) * ξ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnorm_in : ‖1 - (r m : ℂ) * Complex.exp (ξ * Complex.I)‖ ≤ 2 := by
      calc
        ‖1 - (r m : ℂ) * Complex.exp (ξ * Complex.I)‖
          ≤ ‖(1 : ℂ)‖ + ‖(r m : ℂ) * Complex.exp (ξ * Complex.I)‖ := norm_sub_le _ _
        _ = 1 + r m := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr0 m),
              Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ 2 := by linarith [hr1 m]
    have hnorm_pow :
        ‖(1 - (r m : ℂ) * Complex.exp (ξ * Complex.I)) ^ (α : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_cpow_real]
      exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_in hα0.le).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le |>.trans (by norm_num))
    have hnorm_sub :
        ‖1 - (1 - (r m : ℂ) * Complex.exp (ξ * Complex.I)) ^ (α : ℂ)‖ ≤ 3 :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    rw [show F m ξ = Complex.exp (-((n : ℂ) * ξ * Complex.I)) *
      (1 - (1 - (r m : ℂ) * Complex.exp (ξ * Complex.I)) ^ (α : ℂ)) ^ k from rfl,
      norm_mul, hexp1, one_mul, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_sub k
  have hF_lim : ∀ᵐ ξ ∂μ, Tendsto (fun m ↦ F m ξ) atTop (𝓝 (f ξ)) := by
    have hnull : volume ({-π, (0 : ℝ), π} : Set ℝ) = 0 := Set.Countable.measure_zero
      (by simp) volume
    have hae : ∀ᵐ ξ ∂μ, ξ ∉ ({-π, (0 : ℝ), π} : Set ℝ) :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with ξ hξ_ne hξ_mem
    have hcos_lt : Real.cos ξ < 1 := by
      rw [lt_iff_le_and_ne]
      refine ⟨Real.cos_le_one ξ, fun hcos ↦ ?_⟩
      have hξ_Icc : ξ ∈ Set.Icc (-π) π := ⟨hξ_mem.1.le, hξ_mem.2⟩
      have h0 : ξ = 0 := by
        by_contra hne
        have hpos : 0 < |ξ| := abs_pos.mpr hne
        have hle : |ξ| < π := by
          have : ξ ≠ -π := fun h ↦ hξ_ne (by simp [h])
          have : ξ ≠ π := fun h ↦ hξ_ne (by simp [h])
          exact abs_lt.mpr ⟨lt_of_le_of_ne hξ_Icc.1 (by tauto),
            lt_of_le_of_ne hξ_Icc.2 (by tauto)⟩
        have hlt1 : Real.cos |ξ| < Real.cos 0 := Real.strictAntiOn_cos
          ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle.le⟩ hpos
        rw [Real.cos_abs, Real.cos_zero] at hlt1
        linarith
      exact hξ_ne (by simp [h0])
    have hslit : 1 - Complex.exp (ξ * Complex.I) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      refine Or.inl ?_
      simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
      linarith
    have hbase : Tendsto (fun m : ℕ ↦ 1 - (r m : ℂ) * Complex.exp (ξ * Complex.I))
        atTop (𝓝 (1 - Complex.exp (ξ * Complex.I))) := by
      have := (tendsto_const_nhds (x := (1 : ℂ))).sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          hr_lim).mul_const (Complex.exp (ξ * Complex.I)))
      simpa using this
    have hcpow : Tendsto
        (fun m : ℕ ↦ (1 - (r m : ℂ) * Complex.exp (ξ * Complex.I)) ^ (α : ℂ))
        atTop (𝓝 ((1 - Complex.exp (ξ * Complex.I)) ^ (α : ℂ))) :=
      (continuousAt_cpow_const hslit).tendsto.comp hbase
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.sub hcpow).pow k)
  have hint_lim := MeasureTheory.tendsto_integral_filter_of_norm_le_const
    hF_meas hF_bound hF_lim
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  have hint_eq : ∀ m : ℕ,
      (∫ ξ, F m ξ ∂μ) =
        (2 * π : ℂ) * (r m : ℂ) ^ n * (((k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α : ℝ) : ℂ) :=
    fun m ↦ by
      have := integral_r_pow_k_eq n k (hr0 m) (hr1 m) α
      rwa [intervalIntegral.integral_of_le hle] at this
  have hrhs_lim :
      Tendsto (fun m : ℕ ↦ (2 * π : ℂ) * (r m : ℂ) ^ n *
          (((k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α : ℝ) : ℂ))
        atTop (𝓝 ((2 * π : ℂ) * (((k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α : ℝ) : ℂ))) := by
    have hpow : Tendsto (fun m : ℕ ↦ (r m : ℂ) ^ n) atTop (𝓝 ((1 : ℂ) ^ n)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_lim).pow n
    simpa using (tendsto_const_nhds.mul hpow).mul_const _
  have heq :
      (∫ ξ in (-π)..π, f ξ) =
        (2 * π : ℂ) * (((k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hle]
    exact tendsto_nhds_unique (hint_lim.congr (fun m ↦ hint_eq m)) hrhs_lim
  have hre : (∫ ξ in (-π)..π, f ξ).re = 2 * π * ((k ! : ℝ) / (n ! : ℝ) * genFactCoeff n k α) := by
    rw [heq]
    norm_cast
  rw [hre, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_mul]

end

end Papers.arxiv_2111_02731
