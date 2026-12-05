module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lampel, Alex Alvarado, Frans M. J.
   Willems, "Orthogonal Time Frequency Space Modulation: A Discrete Zak Transform Approach",
   arXiv:2106.12828 (v1), https://arxiv.org/abs/2106.12828, DOI:
   https://doi.org/10.3390/e24121704. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12828.OfdmOverlay
public import Papers.arxiv_2106_12828.DelayDopplerSpread

/-!
# Errata Counterexamples and Joint System Non-Vacuity

Compiling genuine-carrier counterexamples disproving every literal source discrepancy documented in
`README.md#formalization-notes` for `arXiv:2106.12828v1`, together with a joint non-vacuity
witness instantiating the main DZT, OFDM overlay, OTFS channel, noise invariance, and DD spreading
theorems simultaneously on concrete non-degenerate parameters.

## Main declarations

* `erratum_idzt_freq_no_I_ne`, `erratum_idzt_freq_no_two_pi_ne`: `DZT.tex:109` (`eq:IDZTfreq`)
  and `Appendices/appendix_inv_DZT.tex:3,7,11`.
* `erratum_appendix_dft_zak_denom_ne`, `erratum_appendix_prod_range_ne`:
  `Appendices/appendix_DFT_Zak.tex:4` and `Appendices/appendix_prod.tex:3,7`.
* `erratum_ex_idzt_swap_counterexample`, `erratum_zakBasis_sign_and_period_counterexample`:
  `DZT.tex:154,157,165,172` (`ex:IDZT`).
* `erratum_shiftL_counterexample`: `DZT.tex:211` (`eq:shiftL`).
* `erratum_ofdm_rect_extra_sum_counterexample`, `erratum_ofdm_dzt_no_I_counterexample`,
  `erratum_zs_outside_rect_counterexample`: `overlay.tex:53,74,79,83,93`.
* `erratum_mf_upper_limit_counterexample`, `erratum_cp_fractional_doppler_counterexample`:
  `OTFS.tex:65,114`.
* `erratum_dd_doppler_no_I_counterexample`, `erratum_int_delay_norm_counterexample`,
  `erratum_integer_shift_phase_counterexample`: `DD.tex:14,30,52`.
* `joint_otfs_system_nonvacuous`: simultaneous non-vacuity check across all subsystems.
-/

public section

open scoped BigOperators ComplexConjugate Real Matrix

namespace Papers.arxiv_2106_12828

section Section2Errata

/-- Erratum 1a (`DZT.tex:109`, `eq:IDZTfreq`): omitting `j` in `exp(-2π k n / (KL))` fails for
`L = 2, K = 1, x[0] = 0, x[1] = 1` at `k = 1`. -/
theorem erratum_idzt_freq_no_I_ne :
    let x : ℤ → ℂ := fun n ↦ if n % 2 = 1 then 1 else 0
    dft 2 x 1 ≠
      (Real.sqrt 2 : ℂ)⁻¹ * ∑ n ∈ Finset.range 2,
        dzt 2 1 x n 1 * Complex.exp (-(2 * Real.pi * (1 : ℂ) * (n : ℂ) / 2)) := by
  intro x
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hdft : dft 2 x 1 = -(Real.sqrt 2 : ℂ)⁻¹ := by
    rw [dft_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    have hx0 : x 0 = 0 := by simp [x]
    have hx1 : x 1 = 1 := by simp [x]
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I * 1 * 1 / 2)) = -1 := by
      rw [show -(2 * Real.pi * Complex.I * (1 : ℂ) * 1 / 2) = -(Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_one, hx0, hx1, zero_mul,
      one_mul]
    rw [zero_add, hexp]
    ring
  have hrhs :
      (Real.sqrt 2 : ℂ)⁻¹ * ∑ n ∈ Finset.range 2,
        dzt 2 1 x n 1 * Complex.exp (-(2 * Real.pi * (1 : ℂ) * (n : ℂ) / 2)) =
      (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-Real.pi) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      dzt_one_right, x]
    norm_num
  rw [hdft, hrhs]
  intro hcontra
  have heq : (-1 : ℂ) = ((Real.exp (-Real.pi) : ℝ) : ℂ) := by
    have hmul := congrArg ((Real.sqrt 2 : ℂ) * ·) hcontra
    rw [mul_neg, mul_inv_cancel₀ hs2, ← mul_assoc, mul_inv_cancel₀ hs2, one_mul,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp] at hmul
    exact hmul
  have hre := congrArg Complex.re heq
  simp only [Complex.neg_re, Complex.one_re, Complex.ofReal_re] at hre
  linarith [Real.exp_pos (-Real.pi)]

/-- Erratum 1b (`Appendices/appendix_inv_DZT.tex:3,7,11`): omitting `2π` in `exp(-j k n / (KL))`
fails for `L = 2, K = 1, x[0] = 0, x[1] = 1` at `k = 1`. -/
theorem erratum_idzt_freq_no_two_pi_ne :
    let x : ℤ → ℂ := fun n ↦ if n % 2 = 1 then 1 else 0
    dft 2 x 1 ≠
      (Real.sqrt 2 : ℂ)⁻¹ * ∑ n ∈ Finset.range 2,
        dzt 2 1 x n 1 * Complex.exp (-(Complex.I * (1 : ℂ) * (n : ℂ) / 2)) := by
  intro x
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hdft : dft 2 x 1 = -(Real.sqrt 2 : ℂ)⁻¹ := by
    rw [dft_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    have hx0 : x 0 = 0 := by simp [x]
    have hx1 : x 1 = 1 := by simp [x]
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I * 1 * 1 / 2)) = -1 := by
      rw [show -(2 * Real.pi * Complex.I * (1 : ℂ) * 1 / 2) = -(Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_one, hx0, hx1, zero_mul,
      one_mul]
    rw [zero_add, hexp]
    ring
  have hrhs :
      (Real.sqrt 2 : ℂ)⁻¹ * ∑ n ∈ Finset.range 2,
        dzt 2 1 x n 1 * Complex.exp (-(Complex.I * (1 : ℂ) * (n : ℂ) / 2)) =
      (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-(Complex.I / 2)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      dzt_one_right, x]
    norm_num
  rw [hdft, hrhs]
  intro hcontra
  have heq : (-1 : ℂ) = Complex.exp (-(Complex.I / 2)) := by
    have hmul := congrArg ((Real.sqrt 2 : ℂ) * ·) hcontra
    rw [mul_neg, mul_inv_cancel₀ hs2, ← mul_assoc, mul_inv_cancel₀ hs2, one_mul] at hmul
    exact hmul
  have him := congrArg Complex.im heq
  rw [show -(Complex.I / 2) = ((-2⁻¹ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im] at him
  simp only [Complex.neg_im, Complex.one_im, neg_zero] at him
  have hneg : Real.sin (2⁻¹ : ℝ) = 0 := by linarith [Real.sin_neg (2⁻¹ : ℝ)]
  have hpos : 0 < Real.sin (2⁻¹ : ℝ) := Real.sin_pos_of_pos_of_lt_pi (by norm_num)
    (by linarith [Real.two_le_pi])
  linarith

/-- Erratum 1c (`Appendices/appendix_DFT_Zak.tex:4`): writing `k / (KL)` instead of `k / K` in
the IDFT-substituted DZT fails for `L = 2, K = 2, n = 0, k = 1, x = periodicDelta 4 (· - 2)`. -/
theorem erratum_appendix_dft_zak_denom_ne :
    let x : ℤ → ℂ := fun r ↦ periodicDelta 4 (r - 2)
    dzt 2 2 x 0 1 ≠
      (2 * Real.sqrt 2 : ℂ)⁻¹ * ∑ l ∈ Finset.range 2, ∑ k' ∈ Finset.range 4,
        dft 4 x (k' : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((k' : ℂ) * (0 + (l : ℂ) * 2) / 4 - (1 : ℂ) * (l : ℂ) / 4)) := by
  intro x
  have hdzt : dzt 2 2 x 0 1 = -(Real.sqrt 2 : ℂ)⁻¹ := by
    rw [dzt_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    have hx0 : x (0 + ((0 : ℕ) : ℤ) * ((2 : ℕ) : ℤ)) = 0 := by
      simp [x, periodicDelta_apply]
    have hx1 : x (0 + ((1 : ℕ) : ℤ) * ((2 : ℕ) : ℤ)) = 1 := by
      simp [x, periodicDelta_apply]
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I * 1 * 1 / 2)) = -1 := by
      rw [show -(2 * Real.pi * Complex.I * (1 : ℂ) * 1 / 2) = -(Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hx0, hx1]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_one, zero_mul, one_mul]
    rw [zero_add, hexp]
    ring
  have hdft_val : ∀ k' : ℕ, dft 4 x (k' : ℤ) = (2 : ℂ)⁻¹ * ((-1 : ℂ) ^ k') := by
    intro k'
    have h4 : (Real.sqrt ((4 : ℕ) : ℝ) : ℂ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [dft_apply, h4]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [x, periodicDelta_apply]
    norm_num
    rw [show -(2 * Real.pi * Complex.I * (k' : ℂ) * 2 / 4) =
        ((k' : ℕ) : ℂ) * (-(Real.pi * Complex.I)) by ring,
      Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hsum_eq :
      (2 * Real.sqrt 2 : ℂ)⁻¹ * ∑ l ∈ Finset.range 2, ∑ k' ∈ Finset.range 4,
        dft 4 x (k' : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((k' : ℂ) * (0 + (l : ℂ) * 2) / 4 - (1 : ℂ) * (l : ℂ) / 4)) =
      (2 * Real.sqrt 2 : ℂ)⁻¹ * (-2 * Complex.I) := by
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    have h0 : ∑ k' ∈ Finset.range 4, dft 4 x (k' : ℤ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((k' : ℂ) * (0 + ((0 : ℕ) : ℂ) * 2) / 4 - 1 * ((0 : ℕ) : ℂ) / 4)) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      simp_rw [hdft_val]
      norm_num
    have h1 : ∑ k' ∈ Finset.range 4, dft 4 x (k' : ℤ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((k' : ℂ) * (0 + ((1 : ℕ) : ℂ) * 2) / 4 - 1 * ((1 : ℕ) : ℂ) / 4)) =
        -2 * Complex.I := by
      have he : ∀ k' : ℕ,
          Complex.exp (2 * Real.pi * Complex.I *
            ((k' : ℂ) * (0 + ((1 : ℕ) : ℂ) * 2) / 4 - 1 * ((1 : ℕ) : ℂ) / 4)) =
            (-Complex.I) * (-1 : ℂ) ^ k' := fun k' ↦ by
        rw [show 2 * Real.pi * Complex.I *
              ((k' : ℂ) * (0 + ((1 : ℕ) : ℂ) * 2) / 4 - 1 * ((1 : ℕ) : ℂ) / 4) =
            -(Real.pi / 2 * Complex.I) + (k' : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
          show -(Real.pi / 2 * Complex.I) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_ofReal_mul_I]
        simp [Real.cos_neg, Real.sin_neg]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      simp_rw [hdft_val, he]
      norm_num; ring
    rw [h0, h1, zero_add]
  rw [hdzt, hsum_eq]
  intro hcontra
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have heq : (-1 : ℂ) = -Complex.I := by
    have hcalc := congrArg ((Real.sqrt 2 : ℂ) * ·) hcontra
    rw [mul_neg, mul_inv_cancel₀ hs2,
      show (Real.sqrt 2 : ℂ) * ((2 * Real.sqrt 2 : ℂ)⁻¹ * (-2 * Complex.I)) =
        ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) * (-Complex.I) by ring,
      mul_inv_cancel₀ hs2, one_mul] at hcalc
    exact hcalc
  have him := congrArg Complex.im heq
  norm_num at him

/-- Erratum 1d (`Appendices/appendix_prod.tex:3,7`): summing `l', l''` up to `L - 1` instead of
`K - 1` fails when `L ≠ K`, e.g. for `L = 1, K = 2, x = y ≡ 1, m = 0, l = 0`. -/
theorem erratum_appendix_prod_range_ne :
    let x : ℤ → ℂ := fun _ ↦ 1
    seqInner (2 * 1) x (tfShift 1 x 0 0) ≠
      ∑ n ∈ Finset.range 1, ∑ l' ∈ Finset.range 1,
        x ((n : ℤ) + (l' : ℤ) * 1) * star (x ((n : ℤ) + ((l' : ℤ) - 0) * 1)) *
          Complex.exp (-(2 * Real.pi * Complex.I * 0 * (n : ℂ) / 1)) := by
  intro x
  rw [seqInner_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  simp only [x, tfShift_apply, zero_mul, sub_zero, mul_zero, zero_div, Complex.exp_zero,
    star_one, mul_one, Finset.sum_range_one, neg_zero]
  norm_num

/-- Erratum 2a (`DZT.tex:154,157,165`, `ex:IDZT`): swapping `L = 4` and `K = 6` in
`x_printed[n] = (1/√6) ∑_{l=0}^5 δ[n - 6l]` does not give `Z_{x_printed}^{(4,6)}[n,k] = δ[n]δ[k]`
on the fundamental rectangle `[0, 4) × [0, 6)`. -/
theorem erratum_ex_idzt_swap_counterexample :
    let x_printed : ℤ → ℂ := fun n ↦
      (Real.sqrt 6 : ℂ)⁻¹ * ∑ l ∈ Finset.range 6, kroneckerDelta (n - 6 * (l : ℤ))
    dzt 4 6 x_printed 2 0 ≠ kroneckerDelta 2 * kroneckerDelta 0 := by
  intro x_printed
  have hdzt : dzt 4 6 x_printed 2 0 = (Real.sqrt 6 : ℂ)⁻¹ * (2 * (Real.sqrt 6 : ℂ)⁻¹) := by
    rw [dzt_apply]
    simp only [Int.cast_zero, Nat.cast_ofNat]
    have hexp0 : ∀ l : ℕ,
        Complex.exp (-(2 * Real.pi * Complex.I * 0 * (l : ℂ) / 6)) = 1 := fun _ ↦ by
      simp
    have hsum :
        ∑ l ∈ Finset.range 6, x_printed (2 + (l : ℤ) * 4) = 2 * (Real.sqrt 6 : ℂ)⁻¹ := by
      simp only [x_printed]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add, kroneckerDelta_apply]
      norm_num
      ring
    simp_rw [hexp0, mul_one]
    rw [hsum]
  rw [hdzt, kroneckerDelta_apply, ite_eq_right_iff.mpr (by omega), zero_mul]
  refine mul_ne_zero (inv_ne_zero ?_) (mul_ne_zero (by norm_num) (inv_ne_zero ?_)) <;>
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'

/-- Erratum 2b (`DZT.tex:172`, `ex:IDZT`): the printed `v_{n,k}[n']` omits `KL`-periodization and
uses `+ lL` instead of `- lL`; for `L = 1, K = 3, n = 0, k = 1`, the unperiodized literal fails
`3`-periodicity, and even the periodized `+ lL` version gives `dzt 1 3 v_plus 0 1 = 0 ≠ 1`. -/
theorem erratum_zakBasis_sign_and_period_counterexample :
    let v_lit : ℤ → ℂ := fun n' ↦ (Real.sqrt 3 : ℂ)⁻¹ *
      ∑ l ∈ Finset.range 3, kroneckerDelta (n' - 0 + (l : ℤ) * 1) *
        Complex.exp (2 * Real.pi * Complex.I * 1 * (l : ℂ) / 3)
    let v_plus : ℤ → ℂ := fun n' ↦ (Real.sqrt 3 : ℂ)⁻¹ *
      ∑ l ∈ Finset.range 3, periodicDelta 3 (n' - 0 + (l : ℤ) * 1) *
        Complex.exp (2 * Real.pi * Complex.I * 1 * (l : ℂ) / 3)
    ¬ Function.Periodic v_lit 3 ∧ dzt 1 3 v_plus 0 1 = 0 := by
  intro v_lit v_plus
  refine ⟨?_, ?_⟩
  · intro hper
    have h0 : v_lit 0 = (Real.sqrt 3 : ℂ)⁻¹ := by
      simp only [v_lit, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        kroneckerDelta_apply]
      norm_num
    have h3 : v_lit 3 = 0 := by
      simp only [v_lit, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        kroneckerDelta_apply]
      norm_num
    have heq := hper 0
    rw [zero_add, h0, h3] at heq
    have hs3 : (Real.sqrt 3 : ℂ)⁻¹ ≠ 0 := by
      refine inv_ne_zero ?_
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    exact hs3 heq.symm
  · rw [dzt_apply]
    have hsum :
        ∑ l ∈ Finset.range 3, v_plus (0 + (l : ℤ) * ((1 : ℕ) : ℤ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (l : ℂ) / ((3 : ℕ) : ℂ))) =
        0 := by
      have hexpand : ∀ l : ℕ, l < 3 →
          v_plus (0 + (l : ℤ) * ((1 : ℕ) : ℤ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (l : ℂ) /
              ((3 : ℕ) : ℂ))) =
          (Real.sqrt 3 : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) * (l : ℂ) / 3) := by
        intro l hl
        simp only [v_plus, zero_add, Nat.cast_one, mul_one, sub_zero, Int.cast_one,
          Nat.cast_ofNat]
        have hsing :
            ∑ m ∈ Finset.range 3, periodicDelta 3 ((l : ℤ) + (m : ℤ)) *
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / 3) =
            Complex.exp (2 * Real.pi * Complex.I * (((3 - l) % 3 : ℕ) : ℂ) / 3) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.range_zero, Finset.sum_empty, zero_add]
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
          · simp [periodicDelta_apply]
        rw [hsing, mul_assoc, ← Complex.exp_add]
        congr 1
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
        · norm_num
        · rw [show 2 * Real.pi * Complex.I * (((3 - 1) % 3 : ℕ) : ℂ) / 3 +
              -(2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / 3) =
            2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) * ((1 : ℕ) : ℂ) / 3 +
              2 * Real.pi * Complex.I by norm_num; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        · rw [show 2 * Real.pi * Complex.I * (((3 - 2) % 3 : ℕ) : ℂ) / 3 +
              -(2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / 3) =
            2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) * ((2 : ℕ) : ℂ) / 3 +
              2 * Real.pi * Complex.I by norm_num; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hconv :
          ∑ l ∈ Finset.range 3, v_plus (0 + (l : ℤ) * ((1 : ℕ) : ℤ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (l : ℂ) /
              ((3 : ℕ) : ℂ))) =
          (Real.sqrt 3 : ℂ)⁻¹ * ∑ l ∈ Finset.range 3,
            Complex.exp (2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) * (l : ℂ) / ((3 : ℕ) : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [hexpand l (Finset.mem_range.mp hl), Nat.cast_ofNat]
      rw [hconv, sum_exp_pos_two_pi_I_mul_div 3 (-2), periodicDelta_apply]
      norm_num
    rw [hsum, mul_zero]

/-- Erratum 3 (`DZT.tex:211`, `eq:shiftL`): using `m = lL` instead of `l` in the exponential
fails for `L = 2, K = 3, l = 1, m = 2, n = 0, k = 1` on `x = periodicDelta 6`. -/
theorem erratum_shiftL_counterexample :
    let x : ℤ → ℂ := periodicDelta 6
    dzt 2 3 (fun n' ↦ x (n' - 2)) 0 1 ≠
      Complex.exp (-(2 * Real.pi * Complex.I * (1 : ℂ) * (2 : ℂ) / 3)) * dzt 2 3 x 0 1 := by
  intro x
  have hx : Function.Periodic x (3 * 2 : ℤ) := fun n ↦ by
    simp only [x, periodicDelta_apply]
    have hd : ((6 : ℕ) : ℤ) ∣ n + 3 * 2 ↔ ((6 : ℕ) : ℤ) ∣ n := by
      rw [show n + 3 * 2 = n + ((6 : ℕ) : ℤ) by norm_num]
      exact dvd_add_left (dvd_refl ((6 : ℕ) : ℤ))
    rw [if_congr hd rfl rfl]
  have htrue := dzt_shift_mul_left (L := 2) (K := 3) hx 1 0 1
  rw [show (1 : ℤ) * ((2 : ℕ) : ℤ) = 2 by norm_num] at htrue
  have hdz : dzt 2 3 x 0 1 = (Real.sqrt 3 : ℂ)⁻¹ := by
    rw [dzt_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    simp [x, periodicDelta_apply]
  intro hcontra
  rw [htrue, hdz] at hcontra
  have hs3 : (Real.sqrt 3 : ℂ)⁻¹ ≠ 0 := by
    refine inv_ne_zero ?_
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hexp_eq :
      Complex.exp (-(2 * Real.pi * Complex.I * (1 : ℂ) * (1 : ℂ) / 3)) =
        Complex.exp (-(2 * Real.pi * Complex.I * (1 : ℂ) * (2 : ℂ) / 3)) :=
    mul_right_cancel₀ hs3 (by simpa [Int.cast_one] using hcontra)
  have hratio : Complex.exp (2 * Real.pi * Complex.I / 3) = 1 := by
    have hdiv := congrArg (· * Complex.exp (2 * Real.pi * Complex.I * 2 / 3)) hexp_eq
    rw [← Complex.exp_add, ← Complex.exp_add] at hdiv
    simp only [show -(2 * Real.pi * Complex.I * 1 * 1 / 3) + 2 * Real.pi * Complex.I * 2 / 3 =
        2 * Real.pi * Complex.I / 3 by ring,
      show -(2 * Real.pi * Complex.I * 1 * 2 / 3) + 2 * Real.pi * Complex.I * 2 / 3 = 0 by ring,
      Complex.exp_zero] at hdiv
    exact hdiv
  have hre := congrArg Complex.re hratio
  rw [show 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I_re,
    show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three] at hre
  norm_num at hre

end Section2Errata

section Section3And4Errata

/-- Erratum 4a (`overlay.tex:53`, `eq:OFDM_rect`): the printed extra outer `∑_{m=0}^{K-1}` and
exponent `k/L` disagree with `ofdmMod 2 2 (rectPulse 2 2) a (1 + 0 * 2)` when `a[0, 1] = 1`. -/
theorem erratum_ofdm_rect_extra_sum_counterexample :
    let a : ℤ → ℤ → ℂ := fun m l ↦ if m = 0 ∧ l = 1 then 1 else 0
    ofdmMod 2 2 (rectPulse 2 2) a (1 + 0 * 2) ≠
      (Real.sqrt 2 : ℂ)⁻¹ * ∑ _m ∈ Finset.range 2, ∑ l ∈ Finset.range 2,
        a (0 : ℤ) (l : ℤ) * Complex.exp (2 * Real.pi * Complex.I * (0 : ℂ) / 2) := by
  intro a
  rw [show (1 + 0 * 2 : ℤ) = (1 : ℤ) + (0 : ℤ) * ((2 : ℕ) : ℤ) by ring,
    ofdmMod_rectPulse_eq_idft (L := 2) (K := 2) a (by omega) (by omega) (by omega) (by omega)]
  have hL :
      (Real.sqrt 2 : ℂ)⁻¹ * ∑ l ∈ Finset.range 2,
        a 0 l * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (1 : ℂ) / 2) =
      -(Real.sqrt 2 : ℂ)⁻¹ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add]
    have ha0 : a 0 0 = 0 := by simp [a]
    have ha1 : a 0 1 = 1 := by simp [a]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * 1 * 1 / 2) = -1 := by
      rw [show (2 : ℂ) * Real.pi * Complex.I * 1 * 1 / 2 = Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I]
    simp only [Nat.cast_zero, Nat.cast_one, ha0, ha1, zero_mul, one_mul]
    rw [zero_add, show Complex.exp (2 * Real.pi * Complex.I * 1 * 1 / 2) = -1 from hexp]
    ring
  have hR :
      (Real.sqrt 2 : ℂ)⁻¹ * ∑ _m ∈ Finset.range 2, ∑ l ∈ Finset.range 2,
        a (0 : ℤ) (l : ℤ) * Complex.exp (2 * Real.pi * Complex.I * (0 : ℂ) / 2) =
      2 * (Real.sqrt 2 : ℂ)⁻¹ := by
    simp [a]; ring
  simp only [Nat.cast_ofNat, Int.cast_one]
  rw [hL, hR]
  intro hcontra
  have hs2 : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 := by
    refine inv_ne_zero ?_
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have h3 : (3 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = 0 := by linear_combination -hcontra
  rcases mul_eq_zero.mp h3 with h0 | h0
  · norm_num at h0
  · exact hs2 h0

/-- Erratum 4b (`overlay.tex:74`, `eq:OFDM_DZT`): omitting `j` in both exponents of `eq:OFDM_DZT`
fails for `L = 2, K = 1, g = rectPulse 2 1, Z[0,0] = 1, Z[1,0] = 0` at `n = 1`. -/
theorem erratum_ofdm_dzt_no_I_counterexample :
    let Z : ℤ → ℤ → ℂ := fun n k ↦ if n = 0 ∧ k = 0 then 1 else 0
    ofdmMod 2 1 (rectPulse 2 1) (isfft 2 1 Z) 1 ≠
      (Real.sqrt 2 : ℂ)⁻¹ * ∑ k ∈ Finset.range 1, ∑ n' ∈ Finset.range 2,
        ∑ l ∈ Finset.range 2, Z (n' : ℤ) (k : ℤ) *
          Complex.exp (-(2 * Real.pi * (((n' : ℤ) - 1 : ℤ) : ℂ) * (l : ℂ) / 2)) *
          ((Real.sqrt 1 : ℂ)⁻¹ * ∑ m ∈ Finset.range 1,
            rectPulse 2 1 (1 - (m : ℤ) * 2) *
              Complex.exp (2 * Real.pi * (k : ℂ) * (m : ℂ) / 1)) := by
  intro Z
  have hL : ofdmMod 2 1 (rectPulse 2 1) (isfft 2 1 Z) 1 = 0 := by
    have hmod := ofdmMod_isfft_eq (rectPulse_periodic 2 1) Z 1
    have hZ : Z ((1 : ℤ) % ((2 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = 0 := by simp [Z]
    rw [hmod, Finset.sum_range_one, hZ]
    simp
  have hR :
      (Real.sqrt 2 : ℂ)⁻¹ * ∑ k ∈ Finset.range 1, ∑ n' ∈ Finset.range 2,
        ∑ l ∈ Finset.range 2, Z (n' : ℤ) (k : ℤ) *
          Complex.exp (-(2 * Real.pi * (((n' : ℤ) - 1 : ℤ) : ℂ) * (l : ℂ) / 2)) *
          ((Real.sqrt 1 : ℂ)⁻¹ * ∑ m ∈ Finset.range 1,
            rectPulse 2 1 (1 - (m : ℤ) * 2) *
              Complex.exp (2 * Real.pi * (k : ℂ) * (m : ℂ) / 1)) =
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.exp Real.pi) := by
    rw [Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    simp only [Nat.cast_zero, Nat.cast_one, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    have hr : rectPulse 2 1 1 = (Real.sqrt 2 : ℂ)⁻¹ :=
      rectPulse_of_lt (L := 2) (K := 1) (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < 2)
    simp only [Z, one_ne_zero, false_and, ↓reduceIte, zero_mul, add_zero, sub_zero,
      zero_div, neg_zero, Complex.exp_zero, mul_one, mul_zero, hr]
    norm_num
    rw [show -(-(2 * (Real.pi : ℂ)) / 2) = Real.pi by ring]
    ring
  rw [hL, hR]
  intro hcontra
  have hs2 : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 := by
    refine inv_ne_zero ?_
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsum0 : (1 : ℂ) + Complex.exp Real.pi = 0 :=
    (mul_eq_zero.mp hcontra.symm).resolve_left (mul_ne_zero hs2 hs2)
  have hre := congrArg Complex.re hsum0
  rw [← Complex.ofReal_exp] at hre
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith [Real.exp_pos Real.pi]

/-- Erratum 4c (`overlay.tex:79,83,93`, `eq:Zs`, `eq:overlay_chain`): omitting modular reduction
`(n)_L, (k)_K` fails outside `[0, L) × [0, K)`, both for zero-extended symbols and for the
quasi-periodic DZT `Z_x = dzt 2 2 x` of the input signal `x` at `(n, k) = (2, 1)`. -/
theorem erratum_zs_outside_rect_counterexample :
    let g := rectPulse 2 2
    let x : ℤ → ℂ := zakBasis 2 2 0 1
    let Z_zero : ℤ → ℤ → ℂ := fun n k ↦ if n = 0 ∧ k = 1 then 1 else 0
    let Z_dzt : ℤ → ℤ → ℂ := dzt 2 2 x
    dzt 2 2 (ofdmMod 2 2 g (isfft 2 2 Z_zero)) 2 1 ≠
        (Real.sqrt 4 : ℂ) * Z_zero 2 1 * dzt 2 2 g 2 1 ∧
      dzt 2 2 (ofdmMod 2 2 g (isfft 2 2 Z_dzt)) 2 1 ≠
        (Real.sqrt 4 : ℂ) * Z_dzt 2 1 * dzt 2 2 g 2 1 := by
  intro g x Z_zero Z_dzt
  have hg : Function.Periodic g (2 * 2 : ℤ) := rectPulse_periodic 2 2
  have hx : Function.Periodic x (2 * 2 : ℤ) := by
    simpa using zakBasis_periodic 2 2 0 1
  have hdz_rect : dzt 2 2 g 2 1 = -(Real.sqrt 4 : ℂ)⁻¹ := by
    rw [dzt_rectPulse 2 2]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) *
        (((2 / ((2 : ℕ) : ℤ) : ℤ) : ℂ)) / 2) = -1 := by
      rw [show (2 : ℤ) / ((2 : ℕ) : ℤ) = 1 by omega]
      rw [show (2 : ℂ) * Real.pi * Complex.I * 1 * ((1 : ℤ) : ℂ) / 2 =
          Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    norm_num at hexp ⊢
    rw [hexp]
    norm_num
  have hz_dzt01 : Z_dzt 0 1 = 1 := by
    dsimp only [Z_dzt, x]
    rw [dzt_zakBasis (L := 2) (K := 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
    simp
  have hz_dzt21 : Z_dzt 2 1 = -1 := by
    have hqp := dzt_quasiPeriodic_left (L := 2) (K := 2) hx 0 1 1
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (1 : ℂ) / 2) = -1 := by
      rw [show (2 : ℂ) * Real.pi * Complex.I * 1 * 1 / 2 = Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I]
    rw [show (0 : ℤ) + 1 * ((2 : ℕ) : ℤ) = 2 by norm_num, Int.cast_one, Nat.cast_ofNat] at hqp
    change Z_dzt 2 1 = _ at hqp
    rw [hqp, hexp]; change -1 * Z_dzt 0 1 = -1; rw [hz_dzt01]; ring
  have hsqrt4 : (Real.sqrt 4 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 4)).ne'
  refine ⟨?_, ?_⟩
  · rw [dzt_ofdmMod_isfft hg Z_zero 2 1, show (2 : ℤ) % ((2 : ℕ) : ℤ) = 0 by omega,
      show (1 : ℤ) % ((2 : ℕ) : ℤ) = 1 by omega]
    have hz1 : Z_zero 0 1 = 1 := by simp [Z_zero]
    have hz2 : Z_zero 2 1 = 0 := by simp [Z_zero]
    rw [hz1, hz2, show (2 * 2 : ℕ) = 4 by norm_num, Nat.cast_ofNat, hdz_rect, mul_one, mul_zero,
      zero_mul, mul_neg, mul_inv_cancel₀ hsqrt4]
    norm_num
  · rw [dzt_ofdmMod_isfft hg Z_dzt 2 1, show (2 : ℤ) % ((2 : ℕ) : ℤ) = 0 by omega,
      show (1 : ℤ) % ((2 : ℕ) : ℤ) = 1 by omega, show (2 * 2 : ℕ) = 4 by norm_num,
      Nat.cast_ofNat]
    rw [hz_dzt01, hz_dzt21, hdz_rect]
    have hl : (Real.sqrt 4 : ℂ) * 1 * -(Real.sqrt 4 : ℂ)⁻¹ = -1 := by
      rw [mul_one, mul_neg, mul_inv_cancel₀ hsqrt4]
    have hr : (Real.sqrt 4 : ℂ) * -1 * -(Real.sqrt 4 : ℂ)⁻¹ = 1 := by
      rw [mul_neg_one, neg_mul, mul_neg, neg_neg, mul_inv_cancel₀ hsqrt4]
    rw [hl, hr]
    norm_num

/-- Erratum 5a (`OTFS.tex:65`): summing `n` from `0` to `N + L_CP` instead of `N + L_CP - 1`
adds a spurious extra term at `n = N + L_CP`. -/
theorem erratum_mf_upper_limit_counterexample :
    let x : ℤ → ℂ := fun _ ↦ 1
    let h : ℝ → ℂ := fun _ ↦ 1
    ∑ n ∈ Finset.range (1 + 0), x (n : ℤ) * h (-(n : ℝ)) ≠
      ∑ n ∈ Finset.range (1 + 0 + 1), x (n : ℤ) * h (-(n : ℝ)) := by
  norm_num [Finset.sum_range_succ]

/-- Erratum 5b (`OTFS.tex:114`): for integer delay `τ_p = n_p T` with `n_p ≤ Lcp`, fractional
Doppler `k_p = 1/2` prevents `eq:y_p` from equaling `eq:linConv` in the wrap-around region. -/
theorem erratum_cp_fractional_doppler_counterexample :
    pathLinearConv 2 2 1 (1 / 2) (fun r ↦ kroneckerDelta (r - 1)) (fun _ ↦ 1) 0 ≠
      pathCircularConv 2 2 (1 / 2) (fun r ↦ periodicDelta 4 (r - 1)) (fun _ ↦ 1) 0 :=
  pathLinearConv_ne_pathCircularConv_of_half_doppler

end Section3And4Errata

section Section5ErrataAndJointCheck

/-- Erratum 6a (`DD.tex:14`): omitting `j` in both exponents of the intermediate sum fails for
`L = 1, K = 2, k_p = 1, n = 0, k = 0`. -/
theorem erratum_dd_doppler_no_I_counterexample :
    dzt 1 2 (ddModSeq 2 1 1) 0 0 ≠
      (Real.sqrt 2 : ℂ)⁻¹ * ∑ l ∈ Finset.range 2,
        Complex.exp (2 * Real.pi * 1 * (0 + (l : ℂ) * 1) / 2) *
          Complex.exp (-(2 * Real.pi * 0 * (l : ℂ) / 2)) := by
  have hL : dzt 1 2 (ddModSeq 2 1 1) 0 0 = 0 := by
    have h := dzt_ddModSeq_int (L := 1) (K := 2) (1 : ℤ) 0 0
    have hzero : periodicDelta 2 (0 - (1 : ℤ)) = 0 := by
      simp [periodicDelta_apply]
    rw [show ((1 : ℤ) : ℝ) = (1 : ℝ) by norm_num, hzero, mul_zero] at h
    exact h
  have hR :
      (Real.sqrt 2 : ℂ)⁻¹ * ∑ l ∈ Finset.range 2,
        Complex.exp (2 * Real.pi * 1 * (0 + (l : ℂ) * 1) / 2) *
          Complex.exp (-(2 * Real.pi * 0 * (l : ℂ) / 2)) =
      (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.exp Real.pi) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add]
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, mul_one, mul_zero, zero_div, neg_zero,
      Complex.exp_zero]
    congr 1; congr 2; ring
  rw [hL, hR]
  intro heq
  have hs2 : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 := by
    refine inv_ne_zero ?_
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsum0 : (1 : ℂ) + Complex.exp Real.pi = 0 :=
    (mul_eq_zero.mp heq.symm).resolve_left hs2
  have hre := congrArg Complex.re hsum0
  rw [← Complex.ofReal_exp] at hre
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith [Real.exp_pos Real.pi]

/-- Erratum 6b (`DD.tex:30`): omitting the normalization `1 / √K` in `|Z_{h_p}[n,k]|` fails for
`L = 1, K = 2, n_p = 0, n = 0, k = 0`. -/
theorem erratum_int_delay_norm_counterexample :
    ‖dzt 1 2 (fun r ↦ periodicDelta (2 * 1) (r - 0)) 0 0‖ ≠ ‖kroneckerDelta (0 - 0)‖ := by
  have h := (dzt_intDelay_eq (L := 1) (K := 2) (n_p := 0) (n := 0) (by omega) (by omega)
    (by omega) (by omega) 0).2
  rw [h]
  simp only [↓reduceIte, mul_one, sub_self, kroneckerDelta_zero, norm_one]
  intro heq
  have hsq : Real.sqrt 2 = 1 := by
    have : (Real.sqrt 2)⁻¹ = 1 := heq
    simpa using congrArg (· ⁻¹) this
  have := congrArg (· ^ 2) hsq
  rw [Real.sq_sqrt (by norm_num)] at this
  norm_num at this

/-- Erratum 6c (`DD.tex:52`, `ex:integer_shift`): printed phase `exp(j 2π k_p n_p / N)` instead
of `exp(j 2π k_p (n - n_p) / N)` fails even on `[0, L) × [0, K)`. -/
theorem erratum_integer_shift_phase_counterexample :
    let α : Fin 1 → ℂ := ![1]
    let n_p : Fin 1 → ℤ := ![1]
    let k_p : Fin 1 → ℤ := ![1]
    let h_p : Fin 1 → ℤ → ℂ := fun _ r ↦ periodicDelta 4 (r - 1)
    let x : ℤ → ℂ := fun _ ↦ 1
    ∑ p : Fin 1, α p * dzt 2 2 (pathCircularConv 2 2 (k_p p : ℝ) (h_p p) x) 0 1 ≠
      ∑ p : Fin 1, α p *
        Complex.exp (2 * Real.pi * Complex.I * (k_p p : ℂ) * (n_p p : ℂ) / ((2 * 2 : ℕ) : ℂ)) *
        dzt 2 2 x (0 - n_p p) (1 - k_p p) :=
  ex_integer_shift_paper_phase_ne

/-- Joint non-vacuity check instantiating concrete nonrectangular biorthogonal pulses, the
nonrectangular OFDM overlay chain, raised-cosine Nyquist zero-ISI, integer-DD CP equivalence,
exact integer-shift DD propagation, and i.i.d. `CN(0, 1)` Gaussian noise invariance simultaneously.
-/
theorem joint_otfs_system_nonvacuous :
    let Z : ℤ → ℤ → ℂ := fun n k ↦ if n = 1 ∧ k = 0 then 2 else 0
    (exNonrectPulse ≠ rectPulse 2 2) ∧
      IsBiorthogonalPulses 2 2 exNonrectPulse exNonrectDual ∧
      (sfft 2 2 (ofdmDemod 2 2 exNonrectDual
        (ofdmMod 2 2 exNonrectPulse (isfft 2 2 Z))) 1 0 = 2) ∧
      (raisedCosine 1 (1 / 2) 0 = 1) ∧
      (∀ n : ℤ, n ≠ 0 → raisedCosine 1 (1 / 2) (n : ℝ) = 0) ∧
      (∀ m : ℤ, 0 ≤ m → m < 4 →
        pathLinearConv 2 2 1 1 (fun r ↦ kroneckerDelta (r - 1)) (fun _ ↦ 1) m =
          pathCircularConv 2 2 1 (fun r ↦ periodicDelta 4 (r - 1)) (fun _ ↦ 1) m) ∧
      (dzt 2 2 (pathCircularConv 2 2 1 (fun r ↦ periodicDelta 4 (r - 1)) (fun _ ↦ 1)) 0 1 =
        -Complex.I * Real.sqrt 2) ∧
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 × Fin 2 → ℂ)
          ((1 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))).map
          (fun z ↦ dztMatrix 2 2 *ᵥ z) =
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 × Fin 2 → ℂ)
          ((1 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))) := by
  intro Z
  refine ⟨exNonrectPulse_ne_rectPulse, isBiorthogonal_exNonrect, ?_,
    raisedCosine_zero 1 (1 / 2), ?_, ?_, ?_, noise_dzt_properComplexGaussian 2 2 zero_le_one⟩
  · rw [sfft_ofdmDemod_ofdmMod_isfft_exNonrect Z (by omega) (by omega) (by omega) (by omega)]
    simp [Z]
  · intro n hn
    have h := raisedCosine_int_mul one_pos (1 / 2) n
    simp only [mul_one, hn, ↓reduceIte] at h
    exact h
  · intro m hm0 hm4
    have h := pathLinearConv_kroneckerDelta_eq_pathCircularConv (K := 2) (L := 2) (Lcp := 1)
      (n_p := 1) (x := fun _ ↦ (1 : ℂ)) (le_refl 1) (by omega) (fun _ ↦ rfl) 1 hm0 hm4
    rw [show ((1 : ℤ) : ℝ) = 1 from Int.cast_one, show ((1 : ℕ) : ℤ) = 1 from Nat.cast_one,
      show (2 * 2 : ℕ) = 4 by norm_num] at h
    exact h
  · have hex := ex_integer_shift (L := 2) (K := 2) (x := fun _ ↦ (1 : ℂ)) 1
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ rfl) (fun _ ↦ rfl) 0 1
    simp only [Fin.sum_univ_one, one_mul, Int.cast_one] at hex
    rw [show (2 * 2 : ℕ) = 4 by norm_num] at hex
    rw [hex]
    have hdzt : dzt 2 2 (fun _ ↦ (1 : ℂ)) (0 - 1) (1 - 1) = (Real.sqrt 2 : ℂ) := by
      rw [dzt_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add]
      have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one,
        Nat.cast_one, Nat.cast_ofNat, sub_self, Int.cast_zero]
      rw [one_add_one_eq_two, ← h2]; field_simp [hs2]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * 1 * ((0 - 1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ)) =
        -Complex.I := by
      rw [show 2 * Real.pi * Complex.I * 1 * ((0 - 1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
      simp [Real.cos_neg, Real.sin_neg]
    rw [hdzt, hexp]

end Section5ErrataAndJointCheck

end Papers.arxiv_2106_12828
