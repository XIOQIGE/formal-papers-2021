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

public import Papers.arxiv_2106_12828.OtfsChannel

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Delay-Doppler Spreading Functions, Examples, and TDL-E Resolution Analysis

Formalization of Section 5 (`DD.tex`) of `arXiv:2106.12828v1` under standard Lean axioms:
Doppler spreading via the Dirichlet / periodic sinc kernel (`eq:doppler_spread`, `eq:dirichlet`,
`fig:DopplerSpreading`), delay spreading (`delayResolution`, support-window magnitude invariance,
Example 5 `ex:Delay_spread`, `fig:DelaySpreading`), integer-shift DD input-output relations
(Example 6 `ex:integer_shift` repaired, and Remark 3 on quasi-periodicity), fractional-shift
two-stage spreading (Example 7 `ex:frac_delay_Doppler`, `fig:dd_spread`), and the TDL-E channel
Doppler-resolution comparison (Example 8 `ex:TDL_E`, `fig:tdlE`).

## Main declarations

* `dirichletKernel`, `dirichletKernel_eq_inv_sqrt_mul_sum`, `dzt_ddModSeq_eq_dirichletKernel`,
  `dirichletKernel_int`, `norm_dirichletKernel_symm`, `norm_dirichletKernel_le`: Dirichlet
  kernel, Doppler-spread DZT formula, integer-Doppler specialization, and peak/symmetry bounds.
* `delayResolution`, `dzt_of_support_Ico`, `dzt_norm_indep_of_support_Ico`,
  `dzt_windowedPulseSample_norm_indep`, `exDelaySpread_phase`,
  `exDelaySpread_phase_windowedPulse`, `dzt_intDelay_eq`: delay resolution, window-support
  magnitude invariance, Example 5 phase structure, and integer-delay DZT formula.
* `dzt_ddModSeq_int`, `dzt_intDelayPulse`, `ex_integer_shift`, `ex_integer_shift_piecewise`,
  `ex_integer_shift_paper_phase_ne`: integer-shift DD relation (repaired) and Remark 3.
* `ddIntermediate`, `dzt_pathCircularConv_eq_twoStage`, `dzt_pathCircularConv_zakBasis`,
  `exFracDelayDoppler_point_source`: two-stage fractional-shift DD spreading and Example 7.
* `tdlE_nuMax_lt_dopplerResolution`, `tdlE_delayResolution_lt_rmsDelay`: TDL-E Doppler and delay
  resolution comparisons (Example 8).

## Source correspondence

* `DD.tex`: `eq:doppler_spread`, `eq:dirichlet`, `fig:DopplerSpreading`, `delres = T`,
  `ex:Delay_spread`, `fig:DelaySpreading`, `ex:integer_shift`, Remark (`DD.tex:57-60`),
  `ex:frac_delay_Doppler`, `fig:dd_spread`, `ex:TDL_E`, `fig:tdlE`.

## Formalization Notes

* `DD.tex:14` omits `j` in both exponents of the intermediate sum.
* `DD.tex:30` omits the normalization factor `1 / √K` in `|Z_{h_p}[n, k]| = (1 / √K) δ[n - n_p]`
  (compare `DD.tex:50`, which includes `(1 / √K)`).
* `DD.tex:52` (`ex:integer_shift`) writes `exp(j 2π k_p n_p / N)` instead of the exact phase
  `exp(j 2π k_p (n - n_p) / N)` (an explicit counterexample is recorded in
  `ex_integer_shift_paper_phase_ne`).
-/

public section

open scoped BigOperators ComplexConjugate Real

namespace Papers.arxiv_2106_12828

section DirichletAndDopplerSpread

/-- Normalized Dirichlet (periodic sinc) kernel `V[u]` (`DD.tex:19`, `eq:dirichlet`), extended
continuously at the removable singularities `sin(π u / K) = 0` (`u ∈ Kℤ`) with value `√K`. -/
noncomputable def dirichletKernel (K : ℕ) (u : ℝ) : ℂ :=
  if (K : ℝ) = 0 then 0
  else if Real.sin (Real.pi * u / (K : ℝ)) = 0 then (Real.sqrt K : ℂ)
  else
    (Real.sqrt K : ℂ)⁻¹ *
      Complex.exp (-(Real.pi * Complex.I * (((K : ℝ) - 1) / (K : ℝ)) * (u : ℂ))) *
      ((Real.sin (Real.pi * u) / Real.sin (Real.pi * u / (K : ℝ)) : ℝ) : ℂ)

theorem dirichletKernel_def (K : ℕ) (u : ℝ) :
    dirichletKernel K u =
      if (K : ℝ) = 0 then 0
      else if Real.sin (Real.pi * u / (K : ℝ)) = 0 then (Real.sqrt K : ℂ)
      else
        (Real.sqrt K : ℂ)⁻¹ *
          Complex.exp (-(Real.pi * Complex.I * (((K : ℝ) - 1) / (K : ℝ)) * (u : ℂ))) *
          ((Real.sin (Real.pi * u) / Real.sin (Real.pi * u / (K : ℝ)) : ℝ) : ℂ) := by
  rfl

@[simp]
theorem dirichletKernel_apply (K : ℕ) (u : ℝ) :
    dirichletKernel K u =
      if (K : ℝ) = 0 then 0
      else if Real.sin (Real.pi * u / (K : ℝ)) = 0 then (Real.sqrt K : ℂ)
      else
        (Real.sqrt K : ℂ)⁻¹ *
          Complex.exp (-(Real.pi * Complex.I * (((K : ℝ) - 1) / (K : ℝ)) * (u : ℂ))) *
          ((Real.sin (Real.pi * u) / Real.sin (Real.pi * u / (K : ℝ)) : ℝ) : ℂ) := by
  rfl

private lemma complex_exp_neg_sub_exp_pos (α : ℝ) :
    Complex.exp (-((α : ℂ) * Complex.I)) - Complex.exp ((α : ℂ) * Complex.I) =
      -2 * Complex.I * (Real.sin α : ℂ) := by
  rw [show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma complex_exp_neg_two_sub_one (α : ℝ) :
    Complex.exp (-2 * (α : ℂ) * Complex.I) - 1 =
      Complex.exp (-((α : ℂ) * Complex.I)) * (-2 * Complex.I * (Real.sin α : ℂ)) := by
  rw [← complex_exp_neg_sub_exp_pos α, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
  simp only [neg_add_cancel, Complex.exp_zero]
  congr 1; congr 1; ring

/-- Geometric-sum evaluation of `dirichletKernel K u` (`DD.tex:14-19`). -/
theorem dirichletKernel_eq_inv_sqrt_mul_sum (K : ℕ) [NeZero K] (u : ℝ) :
    dirichletKernel K u =
      (Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K,
        Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (l : ℂ) / (K : ℂ))) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hKC_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hsqK : (Real.sqrt K : ℂ)⁻¹ * (K : ℂ) = (Real.sqrt K : ℂ) := by
    have hsqrt0 : (Real.sqrt K : ℂ) ≠ 0 :=
      by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K))).ne'
    have hsq : (Real.sqrt K : ℂ) * (Real.sqrt K : ℂ) = (K : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg K), Complex.ofReal_natCast]
    rw [← hsq]; field_simp [hsqrt0]
  rw [dirichletKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hK_ne)]
  by_cases hsin : Real.sin (Real.pi * u / (K : ℝ)) = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsin h)]
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
    have hu : u = (m : ℝ) * (K : ℝ) := by
      have hmul : Real.pi * u = Real.pi * ((m : ℝ) * (K : ℝ)) := by
        calc Real.pi * u = (Real.pi * u / (K : ℝ)) * (K : ℝ) := by field_simp [hK_ne]
          _ = ((m : ℝ) * Real.pi) * (K : ℝ) := by rw [hm]
          _ = Real.pi * ((m : ℝ) * (K : ℝ)) := by ring
      exact mul_left_cancel₀ Real.pi_ne_zero hmul
    have hterm : ∀ l ∈ Finset.range K,
        Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (l : ℂ) / (K : ℂ))) = 1 := by
      intro l _
      have hexp : -(2 * Real.pi * Complex.I * (u : ℂ) * (l : ℂ) / (K : ℂ)) =
          ((-(m * (l : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hu]; push_cast; field_simp [hKC_ne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      hsqK]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsin)]
    set θ : ℝ := Real.pi * u / (K : ℝ)
    set r : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) / (K : ℂ)))
    have hr_pow : ∀ l : ℕ,
        Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (l : ℂ) / (K : ℂ))) = r ^ l := by
      intro l
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    have hr_def : r = Complex.exp (-2 * (θ : ℂ) * Complex.I) := by
      dsimp only [r, θ]; congr 1; push_cast; ring
    have hr_sub : r - 1 = Complex.exp (-((θ : ℂ) * Complex.I)) *
        (-2 * Complex.I * (Real.sin θ : ℂ)) := by
      rw [hr_def]; exact complex_exp_neg_two_sub_one θ
    have hr_sub_ne : r - 1 ≠ 0 := by
      rw [hr_sub]
      refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (by norm_num) ?_)
      exact Complex.ofReal_ne_zero.mpr hsin
    have hrK_sub : r ^ K - 1 = Complex.exp (-((Real.pi * u : ℝ) : ℂ) * Complex.I) *
        (-2 * Complex.I * (Real.sin (Real.pi * u) : ℂ)) := by
      have hrK : r ^ K = Complex.exp (-2 * ((Real.pi * u : ℝ) : ℂ) * Complex.I) := by
        dsimp only [r]
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; field_simp [hKC_ne]
      rw [hrK, show -((Real.pi * u : ℝ) : ℂ) * Complex.I =
          -(((Real.pi * u : ℝ) : ℂ) * Complex.I) by ring]
      exact complex_exp_neg_two_sub_one (Real.pi * u)
    have hgeom : ∑ l ∈ Finset.range K, r ^ l = (r ^ K - 1) / (r - 1) :=
      eq_div_of_mul_eq hr_sub_ne (geom_sum_mul r K)
    have hsum_eq : ∑ l ∈ Finset.range K,
        Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (l : ℂ) / (K : ℂ))) =
        (r ^ K - 1) / (r - 1) := by
      rw [Finset.sum_congr rfl (fun l _ ↦ hr_pow l), hgeom]
    rw [hsum_eq, hrK_sub, hr_sub]
    have h2I : (-2 * Complex.I : ℂ) ≠ 0 := by norm_num
    have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
    have hexp_th : Complex.exp (-((θ : ℂ) * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
    have hexp_ratio :
        (Complex.exp (-((Real.pi * u : ℝ) : ℂ) * Complex.I) *
            (-2 * Complex.I * (Real.sin (Real.pi * u) : ℂ))) /
          (Complex.exp (-((θ : ℂ) * Complex.I)) * (-2 * Complex.I * (Real.sin θ : ℂ))) =
        Complex.exp (-(Real.pi * Complex.I * (((K : ℝ) - 1) / (K : ℝ)) * (u : ℂ))) *
          ((Real.sin (Real.pi * u) / Real.sin θ : ℝ) : ℂ) := by
      have hexp_phase :
          Complex.exp (-((Real.pi * u : ℝ) : ℂ) * Complex.I) *
              (Complex.exp (-((θ : ℂ) * Complex.I)))⁻¹ =
            Complex.exp (-(Real.pi * Complex.I * (((K : ℝ) - 1) / (K : ℝ)) * (u : ℂ))) := by
        rw [← Complex.exp_neg, ← Complex.exp_add]
        congr 1; dsimp only [θ]; push_cast; field_simp [hKC_ne]; ring
      rw [← hexp_phase]; push_cast; field_simp [h2I, hsinC, hexp_th]
    rw [hexp_ratio, mul_assoc]

/-- Exact Doppler spreading DZT formula (`DD.tex:15`, `eq:doppler_spread`, repaired with `j` in
exponents): `Z_{u_p}[n, k] = exp(2π i k_p n / (KL)) * V[k - k_p]`. -/
theorem dzt_ddModSeq_eq_dirichletKernel {L K : ℕ} [NeZero L] [NeZero K] (k_p : ℝ)
    (n k : ℤ) :
    dzt L K (ddModSeq K L k_p) n k =
      Complex.exp (2 * Real.pi * Complex.I * (k_p : ℂ) * (n : ℂ) / ((K * L : ℕ) : ℂ)) *
        dirichletKernel K ((k : ℝ) - k_p) := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [dirichletKernel_eq_inv_sqrt_mul_sum K ((k : ℝ) - k_p), mul_left_comm, dzt_apply]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ddModSeq_apply, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; field_simp [hK, hL]; ring

/-- On integer arguments `m : ℤ`, `dirichletKernel K m = √K * periodicDelta K m` (`DD.tex:23`). -/
theorem dirichletKernel_intCast {K : ℕ} [NeZero K] (m : ℤ) :
    dirichletKernel K (m : ℝ) = (Real.sqrt K : ℂ) * periodicDelta K m := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [dirichletKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hK_ne), periodicDelta_apply]
  by_cases hdvd : (K : ℤ) ∣ m
  · obtain ⟨q, rfl⟩ := hdvd
    have hsin0 : Real.sin (Real.pi * ((K : ℝ) * (q : ℝ)) / (K : ℝ)) = 0 := by
      rw [show Real.pi * ((K : ℝ) * (q : ℝ)) / (K : ℝ) = (q : ℝ) * Real.pi by
        field_simp [hK_ne]]
      exact Real.sin_int_mul_pi q
    simp [hsin0]
  · have hsin_ne : Real.sin (Real.pi * (m : ℝ) / (K : ℝ)) ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.mp h0
      have hm_eq : (m : ℝ) = ((K * q : ℤ) : ℝ) := by
        have hmul : Real.pi * (m : ℝ) = Real.pi * ((K * q : ℤ) : ℝ) := by
          calc Real.pi * (m : ℝ)
              = (Real.pi * (m : ℝ) / (K : ℝ)) * (K : ℝ) := by field_simp [hK_ne]
            _ = ((q : ℝ) * Real.pi) * (K : ℝ) := by rw [hq]
            _ = Real.pi * ((K * q : ℤ) : ℝ) := by push_cast; ring
        exact mul_left_cancel₀ Real.pi_ne_zero hmul
      have hmZ : m = (K : ℤ) * q := Int.cast_injective hm_eq
      exact hdvd ⟨q, hmZ⟩
    have hsinm : Real.sin (Real.pi * (m : ℝ)) = 0 := by
      rw [mul_comm]; exact Real.sin_int_mul_pi m
    simp [hsin_ne, hsinm, hdvd]

/-- Integer-Doppler specialization (`DD.tex:23`):
`V[k - k_p] = √K * periodicDelta K (k - k_p)`. -/
theorem dirichletKernel_int {K : ℕ} [NeZero K] (k k_p : ℤ) :
    dirichletKernel K ((k : ℝ) - (k_p : ℝ)) = (Real.sqrt K : ℂ) * periodicDelta K (k - k_p) := by
  rw [← Int.cast_sub]; exact dirichletKernel_intCast (k - k_p)

/-- Fundamental-rectangle integer-Doppler specialization (`DD.tex:23`): when `|k - k_p| < K`,
`V[k - k_p] = √K * δ[k - k_p]`. -/
theorem dirichletKernel_int_of_abs_lt {K : ℕ} [NeZero K] {k k_p : ℤ}
    (hlt : |k - k_p| < (K : ℤ)) :
    dirichletKernel K ((k : ℝ) - (k_p : ℝ)) = (Real.sqrt K : ℂ) * kroneckerDelta (k - k_p) := by
  rw [dirichletKernel_int, periodicDelta_apply, kroneckerDelta_apply]
  have hdvd : (K : ℤ) ∣ (k - k_p) ↔ k - k_p = 0 := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h0 ↦ by rw [h0]; exact dvd_zero _⟩
    by_contra hne
    have hq0 : q ≠ 0 := fun h0 ↦ by subst h0; simp only [mul_zero] at hq; exact hne hq
    have hK_le : (K : ℤ) ≤ |k - k_p| := by
      rw [hq, abs_mul, abs_of_pos (Int.natCast_pos.mpr (NeZero.pos K))]
      have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
      nlinarith
    omega
  rw [if_congr hdvd rfl rfl]

/-- Magnitude symmetry of the Dirichlet kernel (`DD.tex:6`, `fig:DopplerSpreading`):
`‖V[-u]‖ = ‖V[u]‖`. -/
theorem norm_dirichletKernel_symm (K : ℕ) (u : ℝ) :
    ‖dirichletKernel K (-u)‖ = ‖dirichletKernel K u‖ := by
  rw [dirichletKernel_apply, dirichletKernel_apply]
  by_cases hK : (K : ℝ) = 0
  · simp [hK]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hK), ite_eq_right_iff.mpr (fun h ↦ absurd h hK)]
    have hsin_eq : Real.sin (Real.pi * (-u) / (K : ℝ)) = -Real.sin (Real.pi * u / (K : ℝ)) := by
      rw [show Real.pi * (-u) / (K : ℝ) = -(Real.pi * u / (K : ℝ)) by ring, Real.sin_neg]
    by_cases hsin : Real.sin (Real.pi * u / (K : ℝ)) = 0
    · have hsin_neg : Real.sin (Real.pi * (-u) / (K : ℝ)) = 0 := by rw [hsin_eq, hsin, neg_zero]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsin_neg h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hsin h)]
    · have hsin_neg : Real.sin (Real.pi * (-u) / (K : ℝ)) ≠ 0 := by
        rw [hsin_eq, neg_ne_zero]; exact hsin
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsin_neg),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hsin)]
      simp only [norm_mul]
      have hexp1 : ∀ v : ℝ,
          ‖Complex.exp (-(Real.pi * Complex.I * (((K : ℝ) - 1) / (K : ℝ)) * (v : ℂ)))‖ = 1 :=
        fun v ↦ by
          rw [show -(Real.pi * Complex.I * (((K : ℝ) - 1) / (K : ℝ)) * (v : ℂ)) =
              (((-(Real.pi * (((K : ℝ) - 1) / (K : ℝ)) * v) : ℝ)) : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp1 (-u), hexp1 u, mul_one,
        show Real.sin (Real.pi * (-u)) / Real.sin (Real.pi * (-u) / (K : ℝ)) =
            Real.sin (Real.pi * u) / Real.sin (Real.pi * u / (K : ℝ)) by
          rw [mul_neg, neg_div, Real.sin_neg, Real.sin_neg, neg_div_neg_eq]]

/-- Magnitude of the Doppler-spread DZT equals `‖dirichletKernel K (k - k_p)‖`
(`DD.tex:6,15`). -/
theorem norm_dzt_ddModSeq {L K : ℕ} [NeZero L] [NeZero K] (k_p : ℝ) (n k : ℤ) :
    ‖dzt L K (ddModSeq K L k_p) n k‖ = ‖dirichletKernel K ((k : ℝ) - k_p)‖ := by
  rw [dzt_ddModSeq_eq_dirichletKernel, norm_mul,
    show 2 * Real.pi * Complex.I * (k_p : ℂ) * (n : ℂ) / ((K * L : ℕ) : ℂ) =
      (((2 * Real.pi * k_p * (n : ℝ) / ((K * L : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Peak value of `dirichletKernel K` at `u = 0` (`DD.tex:6`, `fig:DopplerSpreading`):
`V[0] = √K`. -/
theorem dirichletKernel_zero (K : ℕ) [NeZero K] :
    dirichletKernel K 0 = (Real.sqrt K : ℂ) := by
  simpa using dirichletKernel_intCast (K := K) 0

/-- Peak magnitude bound `‖V[u]‖ ≤ √K` for all `u : ℝ` (`DD.tex:6`). -/
theorem norm_dirichletKernel_le (K : ℕ) [NeZero K] (u : ℝ) :
    ‖dirichletKernel K u‖ ≤ Real.sqrt K := by
  have hsqrt0 : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K))).ne'
  rw [dirichletKernel_eq_inv_sqrt_mul_sum, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg K)]
  have hsum : ‖∑ l ∈ Finset.range K,
      Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (l : ℂ) / (K : ℂ)))‖ ≤ (K : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ l ∈ Finset.range K,
        ‖Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (l : ℂ) / (K : ℂ)))‖ = (1 : ℝ) :=
      fun l _ ↦ by
        rw [show -(2 * Real.pi * Complex.I * (u : ℂ) * (l : ℂ) / (K : ℂ)) =
            (((-(2 * Real.pi * u * (l : ℝ) / (K : ℝ)) : ℝ)) : ℂ) * Complex.I by
              push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  calc (Real.sqrt K)⁻¹ * ‖∑ l ∈ Finset.range K,
          Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (l : ℂ) / (K : ℂ)))‖
      ≤ (Real.sqrt K)⁻¹ * (K : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Real.sqrt K := by
        rw [inv_mul_eq_iff_eq_mul₀ hsqrt0, Real.mul_self_sqrt (Nat.cast_nonneg K)]

end DirichletAndDopplerSpread

section DelaySpread

/-- Delay resolution `Δτ = T` (`DD.tex:32`). -/
def delayResolution (T : ℝ) : ℝ := T

theorem delayResolution_def (T : ℝ) : delayResolution T = T := by rfl

@[simp]
theorem delayResolution_apply (T : ℝ) : delayResolution T = T := by rfl

/-- Explicit DZT formula for any `KL`-periodic sequence supported mod `KL` on a shifted interval
`[a, a + L)` (`DD.tex:28,36`). -/
theorem dzt_of_support_Ico {L K : ℕ} [NeZero L] [NeZero K] {h_p : ℤ → ℂ}
    (hh : Function.Periodic h_p (K * L : ℤ)) (a : ℤ)
    (hsupp : ∀ r : ℤ, a + (L : ℤ) ≤ r → r < a + (K * L : ℤ) → h_p r = 0)
    (n k : ℤ) :
    dzt L K h_p n k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
        ((((n - a) / (L : ℤ) : ℤ) : ℂ)) / (K : ℂ)) *
        ((Real.sqrt K : ℂ)⁻¹ * h_p (a + (n - a) % (L : ℤ))) := by
  let g : ℤ → ℂ := fun r ↦ h_p (r + a)
  have hg_per : Function.Periodic g (K * L : ℤ) := fun r ↦ by
    dsimp only [g]
    rw [show r + (K * L : ℤ) + a = (r + a) + (K * L : ℤ) by ring]
    exact hh (r + a)
  have hg_supp : ∀ r : ℤ, (L : ℤ) ≤ r → r < (K * L : ℤ) → g r = 0 := fun r hrL hrKL ↦
    hsupp (r + a) (by omega) (by omega)
  have hdzt_shift : dzt L K h_p n k = dzt L K g (n - a) k := by
    simp only [dzt_apply, g]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show n - a + (l : ℤ) * (L : ℤ) + a = n + (l : ℤ) * (L : ℤ) by ring]
  rw [hdzt_shift, dzt_of_support_lt hg_per (fun _ _ _ ↦ rfl) hg_supp (n - a) k]
  simp only [g, add_comm a]

/-- General `k`-independence of DZT magnitude for any `KL`-periodic sequence supported mod `KL` on
`L` consecutive samples `[a, a + L)` (`DD.tex:28`). -/
theorem dzt_norm_indep_of_support_Ico {L K : ℕ} [NeZero L] [NeZero K] {h_p : ℤ → ℂ}
    (hh : Function.Periodic h_p (K * L : ℤ)) (a : ℤ)
    (hsupp : ∀ r : ℤ, a + (L : ℤ) ≤ r → r < a + (K * L : ℤ) → h_p r = 0)
    (n k : ℤ) :
    ‖dzt L K h_p n k‖ = (Real.sqrt K)⁻¹ * ‖h_p (a + (n - a) % (L : ℤ))‖ := by
  rw [dzt_of_support_Ico hh a hsupp n k, norm_mul, norm_mul,
    show 2 * Real.pi * Complex.I * (k : ℂ) * ((((n - a) / (L : ℤ) : ℤ) : ℂ)) / (K : ℂ) =
      (((2 * Real.pi * (k : ℝ) * ((((n - a) / (L : ℤ) : ℤ) : ℝ)) / (K : ℝ) : ℝ) : ℂ) *
        Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg K)]

/-- Every nonzero sample of `windowedPulseSample L T τ_p h` lies in `[a, a + L)` for
`a = ⌈τ_p / T - L / 2⌉` when `0 < T`. -/
theorem windowedPulseSample_eq_zero_of_not_mem_Ico {L : ℕ} {T : ℝ} (hT : 0 < T) (τ_p : ℝ)
    (h : ℝ → ℂ) {r : ℤ}
    (hr : ¬ (Int.ceil (τ_p / T - (L : ℝ) / 2) ≤ r ∧
      r < Int.ceil (τ_p / T - (L : ℝ) / 2) + (L : ℤ))) :
    windowedPulseSample L T τ_p h r = 0 := by
  rw [windowedPulseSample_apply, ite_eq_right_iff]
  rintro ⟨hlo, hhi⟩
  exfalso
  apply hr
  have h1 : τ_p / T - (L : ℝ) / 2 ≤ (r : ℝ) := by
    have hdiv : -(L : ℝ) / 2 ≤ (r : ℝ) - τ_p / T := by
      have hmul : (-(L : ℝ) / 2) * T ≤ ((r : ℝ) - τ_p / T) * T := by
        calc (-(L : ℝ) / 2) * T = -(L : ℝ) * T / 2 := by ring
          _ ≤ (r : ℝ) * T - τ_p := hlo
          _ = ((r : ℝ) - τ_p / T) * T := by field_simp [hT.ne']
      exact le_of_mul_le_mul_right hmul hT
    linarith
  have h2 : (r : ℝ) < τ_p / T + (L : ℝ) / 2 := by
    have hmul : ((r : ℝ) - τ_p / T) * T < ((L : ℝ) / 2) * T := by
      calc ((r : ℝ) - τ_p / T) * T = (r : ℝ) * T - τ_p := by field_simp [hT.ne']
        _ < (L : ℝ) * T / 2 := hhi
        _ = ((L : ℝ) / 2) * T := by ring
    linarith [lt_of_mul_lt_mul_right hmul hT.le]
  have ha : τ_p / T - (L : ℝ) / 2 ≤ (Int.ceil (τ_p / T - (L : ℝ) / 2) : ℝ) := Int.le_ceil _
  refine ⟨Int.ceil_le.mpr h1, ?_⟩
  exact_mod_cast (by linarith : (r : ℝ) < (Int.ceil (τ_p / T - (L : ℝ) / 2) : ℝ) + (L : ℝ))

/-- Magnitude invariance in `k` for the `KL`-periodization of `windowedPulseSample` (`DD.tex:28`):
if `0 < T` and `h_p` is `KL`-periodic and agrees with `windowedPulseSample L T τ_p h` on
`[a, a + KL)` with `a = ⌈τ_p / T - L / 2⌉`, then `‖Z_{h_p}[n, k]‖` is independent of `k`. -/
theorem dzt_windowedPulseSample_norm_indep {L K : ℕ} [NeZero L] [NeZero K] {T : ℝ} (hT : 0 < T)
    (τ_p : ℝ) (h : ℝ → ℂ) {h_p : ℤ → ℂ} (hh : Function.Periodic h_p (K * L : ℤ))
    (hagree : ∀ r : ℤ, Int.ceil (τ_p / T - (L : ℝ) / 2) ≤ r →
      r < Int.ceil (τ_p / T - (L : ℝ) / 2) + (K * L : ℕ) →
      h_p r = windowedPulseSample L T τ_p h r)
    (n k₁ k₂ : ℤ) :
    ‖dzt L K h_p n k₁‖ = ‖dzt L K h_p n k₂‖ := by
  set a : ℤ := Int.ceil (τ_p / T - (L : ℝ) / 2)
  have hsupp : ∀ r : ℤ, a + (L : ℤ) ≤ r → r < a + (K * L : ℤ) → h_p r = 0 := by
    intro r hr_lo hr_hi
    rw [hagree r (by omega) (by simpa [Nat.cast_mul] using hr_hi)]
    exact windowedPulseSample_eq_zero_of_not_mem_Ico hT τ_p h (by omega)
  rw [dzt_norm_indep_of_support_Ico hh a hsupp n k₁,
    dzt_norm_indep_of_support_Ico hh a hsupp n k₂]

/-- Example 5 (`DD.tex:36`, `ex:Delay_spread`, `fig:DelaySpreading`): for `L = 30` and `30 * K`-
periodic `h_p` supported mod `30 * K` on `[-14, 15]`, the DZT magnitude is independent of `k`,
the phase has zero `k`-dependence on `0 ≤ n ≤ 15`, and for `16 ≤ n < 30` acquires the linear
phase factor `exp(2π i k / K)` on `h_p (n - 30)`. -/
theorem exDelaySpread_phase {K : ℕ} [NeZero K] {h_p : ℤ → ℂ}
    (hh : Function.Periodic h_p (30 * K : ℤ))
    (hsupp : ∀ r : ℤ, 16 ≤ r → r < (30 * K : ℕ) - 14 → h_p r = 0)
    (k : ℤ) :
    (∀ n : ℤ, 0 ≤ n → n ≤ 15 →
      dzt 30 K h_p n k = (Real.sqrt K : ℂ)⁻¹ * h_p n) ∧
    (∀ n : ℤ, 16 ≤ n → n < 30 →
      dzt 30 K h_p n k =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (K : ℂ)) *
          (Real.sqrt K : ℂ)⁻¹ * h_p (n - 30)) ∧
    (∀ n k' : ℤ, ‖dzt 30 K h_p n k‖ = ‖dzt 30 K h_p n k'‖) := by
  have hh' : Function.Periodic h_p (K * 30 : ℤ) := by simpa [mul_comm] using hh
  have hsupp' : ∀ r : ℤ, (-14 : ℤ) + (30 : ℕ) ≤ r → r < (-14 : ℤ) + (K * 30 : ℕ) →
      h_p r = 0 := by
    intro r hr_lo hr_hi
    exact hsupp r (by omega) (by push_cast at hr_hi ⊢; linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn0 hn15
    rw [dzt_of_support_Ico hh' (-14) hsupp' n k]
    have hdiv : (n - (-14 : ℤ)) / ((30 : ℕ) : ℤ) = 0 := by omega
    have hmod : (n - (-14 : ℤ)) % ((30 : ℕ) : ℤ) = n + 14 := by omega
    rw [hdiv, hmod]
    simp [show (-14 : ℤ) + (n + 14) = n by ring]
  · intro n hn16 hn30
    rw [dzt_of_support_Ico hh' (-14) hsupp' n k]
    have hdiv : (n - (-14 : ℤ)) / ((30 : ℕ) : ℤ) = 1 := by omega
    have hmod : (n - (-14 : ℤ)) % ((30 : ℕ) : ℤ) = n - 16 := by omega
    rw [hdiv, hmod, show (-14 : ℤ) + (n - 16) = n - 30 by ring]
    simp [mul_assoc]
  · intro n k'
    rw [dzt_norm_indep_of_support_Ico hh' (-14) hsupp' n k,
      dzt_norm_indep_of_support_Ico hh' (-14) hsupp' n k']

/-- Example 5 (`DD.tex:36`, `ex:Delay_spread`, `fig:DelaySpreading`) specialized to the
`30 * K`-periodization of `windowedPulseSample 30 1 (1 / 2) h` matching `hp.tex`. -/
theorem exDelaySpread_phase_windowedPulse {K : ℕ} [NeZero K] (h : ℝ → ℂ) {h_p : ℤ → ℂ}
    (hh : Function.Periodic h_p (30 * K : ℤ))
    (hagree : ∀ r : ℤ, -14 ≤ r → r < (30 * K : ℕ) - 14 →
      h_p r = windowedPulseSample 30 1 (1 / 2) h r)
    (k : ℤ) :
    (∀ n : ℤ, 0 ≤ n → n ≤ 15 →
      dzt 30 K h_p n k = (Real.sqrt K : ℂ)⁻¹ * h_p n) ∧
    (∀ n : ℤ, 16 ≤ n → n < 30 →
      dzt 30 K h_p n k =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (K : ℂ)) *
          (Real.sqrt K : ℂ)⁻¹ * h_p (n - 30)) ∧
    (∀ n k' : ℤ, ‖dzt 30 K h_p n k‖ = ‖dzt 30 K h_p n k'‖) := by
  have hceil : Int.ceil ((1 / 2 : ℝ) / 1 - (30 : ℕ) / 2) = -14 := by norm_num
  refine exDelaySpread_phase hh (fun r hr16 hrhi ↦ ?_) k
  rw [hagree r (by omega) hrhi]
  refine windowedPulseSample_eq_zero_of_not_mem_Ico one_pos (1 / 2) h ?_
  rw [hceil]; omega

/-- Integer-delay sampling of any Nyquist pulse `h` (`h(mT) = δ[m]`) at `τ_p = n_p T` yields
`kroneckerDelta (r - n_p)` for `windowedPulseSample` (`DD.tex:30`, `OTFS.tex:114`). -/
theorem windowedPulseSample_intDelay {L : ℕ} [NeZero L] {T : ℝ} (hT : 0 < T) (n_p : ℤ)
    {h : ℝ → ℂ} (hnyq : ∀ m : ℤ, h ((m : ℝ) * T) = if m = 0 then 1 else 0) (r : ℤ) :
    windowedPulseSample L T ((n_p : ℝ) * T) h r = kroneckerDelta (r - n_p) := by
  rw [windowedPulseSample_apply, kroneckerDelta_apply]
  have harg : (r : ℝ) * T - (n_p : ℝ) * T = ((r - n_p : ℤ) : ℝ) * T := by push_cast; ring
  rw [harg, hnyq (r - n_p)]
  by_cases hr : r - n_p = 0
  · have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
    have hcond : -(L : ℝ) * T / 2 ≤ ((0 : ℤ) : ℝ) * T ∧
        ((0 : ℤ) : ℝ) * T < (L : ℝ) * T / 2 := by
      simp only [Int.cast_zero, zero_mul]
      exact ⟨by nlinarith, by nlinarith⟩
    rw [hr, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · simp [hr]

private lemma dvd_sub_eq_of_Ico {M a b : ℤ} (hM : 0 < M) (ha0 : 0 ≤ a) (haM : a < M)
    (hb0 : 0 ≤ b) (hbM : b < M) (hd : M ∣ a - b) : a = b := by
  obtain ⟨q, hq⟩ := hd
  by_contra hne
  have hq0 : q ≠ 0 := fun h0 ↦ by
    subst h0; simp only [mul_zero] at hq; exact hne (sub_eq_zero.mp hq)
  rcases Int.lt_or_lt_of_ne hq0 with hneg | hpos
  · have : q ≤ -1 := by omega
    nlinarith
  · have : 1 ≤ q := by omega
    nlinarith

/-- Integer-delay DZT formula on `ℤ` (`DD.tex:30,50`, repaired factor `1 / √K` matching
`DD.tex:50`): for `0 ≤ n_p < L`, `Z_{h_p}[n, k] = exp(2π i k ⌊n/L⌋ / K) (√K)⁻¹ δ_L[n - n_p]`. -/
theorem dzt_intDelayPulse {L K : ℕ} [NeZero L] [NeZero K] {n_p : ℤ} (hn_p0 : 0 ≤ n_p)
    (hn_pL : n_p < L) (n k : ℤ) :
    dzt L K (fun r ↦ periodicDelta (K * L) (r - n_p)) n k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
        ((n / (L : ℤ) : ℤ) : ℂ) / (K : ℂ)) *
        ((Real.sqrt K : ℂ)⁻¹ * periodicDelta L (n - n_p)) := by
  have hLpos : (0 : ℤ) < L := Int.natCast_pos.mpr (NeZero.pos L)
  have hKLpos : (0 : ℤ) < (K * L : ℕ) :=
    Int.natCast_pos.mpr (Nat.mul_pos (NeZero.pos K) (NeZero.pos L))
  have hL_le_KL : (L : ℤ) ≤ ((K * L : ℕ) : ℤ) := by
    have : 1 ≤ K := NeZero.pos K
    push_cast; nlinarith
  have hper : Function.Periodic (fun r ↦ periodicDelta (K * L) (r - n_p)) (K * L : ℤ) := by
    intro r
    simp only [periodicDelta_apply]
    have hd : ((K * L : ℕ) : ℤ) ∣ (r + (K * L : ℤ) - n_p) ↔
        ((K * L : ℕ) : ℤ) ∣ (r - n_p) := by
      rw [show r + (K * L : ℤ) - n_p = (r - n_p) + ((K * L : ℕ) : ℤ) by push_cast; ring]
      exact dvd_add_left (dvd_refl _)
    rw [if_congr hd rfl rfl]
  have hsupp : ∀ r : ℤ, (L : ℤ) ≤ r → r < (K * L : ℤ) →
      periodicDelta (K * L) (r - n_p) = 0 := fun r hrL hrKL ↦ by
    rw [periodicDelta_apply, ite_eq_right_iff]
    intro hd
    have heq := dvd_sub_eq_of_Ico hKLpos (by omega) (by push_cast at hrKL ⊢; linarith)
      hn_p0 (by omega) hd
    omega
  have hf : ∀ r : ℤ, 0 ≤ r → r < L →
      periodicDelta (K * L) (r - n_p) = periodicDelta L (r - n_p) := fun r hr0 hrL ↦ by
    simp only [periodicDelta_apply]
    have hiff : ((K * L : ℕ) : ℤ) ∣ (r - n_p) ↔ (L : ℤ) ∣ (r - n_p) := by
      refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
      · rw [dvd_sub_eq_of_Ico hKLpos hr0 (by omega) hn_p0 (by omega) hd, sub_self]
        exact dvd_zero _
      · rw [dvd_sub_eq_of_Ico hLpos hr0 hrL hn_p0 hn_pL hd, sub_self]
        exact dvd_zero _
    rw [if_congr hiff rfl rfl]
  rw [dzt_of_support_lt hper hf hsupp n k]
  have hper_mod : periodicDelta L (n % (L : ℤ) - n_p) = periodicDelta L (n - n_p) := by
    simp only [periodicDelta_apply]
    have hdiff : n - n_p = (n % (L : ℤ) - n_p) + (n / (L : ℤ)) * (L : ℤ) := by
      linarith [Int.emod_add_mul_ediv n L]
    have hiff : (L : ℤ) ∣ (n % (L : ℤ) - n_p) ↔ (L : ℤ) ∣ (n - n_p) := by
      rw [hdiff]; exact (dvd_add_left (dvd_mul_left (L : ℤ) (n / (L : ℤ)))).symm
    rw [if_congr hiff rfl rfl]
  rw [hper_mod]

/-- Integer-delay DZT on the fundamental rectangle `0 ≤ n < L` (`DD.tex:30,50`, repaired with
`(√K)⁻¹`): `Z_{h_p}[n, k] = (√K)⁻¹ δ[n - n_p]` and `‖Z_{h_p}[n, k]‖ = (√K)⁻¹ δ[n - n_p]`. -/
theorem dzt_intDelay_eq {L K : ℕ} [NeZero L] [NeZero K] {n_p n : ℤ}
    (hn_p0 : 0 ≤ n_p) (hn_pL : n_p < L) (hn0 : 0 ≤ n) (hnL : n < L) (k : ℤ) :
    dzt L K (fun r ↦ periodicDelta (K * L) (r - n_p)) n k =
      (Real.sqrt K : ℂ)⁻¹ * kroneckerDelta (n - n_p) ∧
    ‖dzt L K (fun r ↦ periodicDelta (K * L) (r - n_p)) n k‖ =
      (Real.sqrt K)⁻¹ * (if n = n_p then 1 else 0) := by
  have hLpos : (0 : ℤ) < L := Int.natCast_pos.mpr (NeZero.pos L)
  have hdiv : n / (L : ℤ) = 0 := Int.ediv_eq_zero_of_lt hn0 hnL
  have hper_eq : periodicDelta L (n - n_p) = kroneckerDelta (n - n_p) := by
    simp only [periodicDelta_apply, kroneckerDelta_apply]
    have hiff : (L : ℤ) ∣ (n - n_p) ↔ n - n_p = 0 :=
      ⟨fun hd ↦ sub_eq_zero.mpr (dvd_sub_eq_of_Ico hLpos hn0 hnL hn_p0 hn_pL hd),
       fun h0 ↦ by rw [h0]; exact dvd_zero _⟩
    rw [if_congr hiff rfl rfl]
  have hz : dzt L K (fun r ↦ periodicDelta (K * L) (r - n_p)) n k =
      (Real.sqrt K : ℂ)⁻¹ * kroneckerDelta (n - n_p) := by
    rw [dzt_intDelayPulse hn_p0 hn_pL n k, hdiv, hper_eq]; simp
  refine ⟨hz, ?_⟩
  rw [hz, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg K),
    kroneckerDelta_apply]
  by_cases h : n = n_p <;> simp [h, sub_eq_zero]

end DelaySpread

section IntegerShifts

/-- Integer-Doppler specialization of `Z_{u_p}[n, k]` (`DD.tex:50`):
`Z_{u_p}[n, k] = √K * exp(2π i k_p n / (KL)) * periodicDelta K (k - k_p)`. -/
theorem dzt_ddModSeq_int {L K : ℕ} [NeZero L] [NeZero K] (k_p : ℤ) (n k : ℤ) :
    dzt L K (ddModSeq K L (k_p : ℝ)) n k =
      (Real.sqrt K : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k_p : ℂ) * (n : ℂ) / ((K * L : ℕ) : ℂ)) *
        periodicDelta K (k - k_p) := by
  rw [dzt_ddModSeq_eq_dirichletKernel, dirichletKernel_int]
  push_cast; ring

/-- Single-path circular convolution with integer delay `n_p` and integer Doppler `k_p` reduces in
time to a shifted modulated copy of `x`. -/
private lemma pathCircularConv_intDelay_intDoppler {K L : ℕ} [NeZero K] [NeZero L]
    (k_p n_p : ℤ) {x : ℤ → ℂ} (hx : Function.Periodic x (K * L : ℤ)) (m : ℤ) :
    pathCircularConv K L (k_p : ℝ) (fun r ↦ periodicDelta (K * L) (r - n_p)) x m =
      x (m - n_p) * ddModSeq K L (k_p : ℝ) (m - n_p) := by
  have hKLpos : (0 : ℤ) < (K * L : ℕ) :=
    Int.natCast_pos.mpr (Nat.mul_pos (NeZero.pos K) (NeZero.pos L))
  have hx_KL : Function.Periodic x ((K * L : ℕ) : ℤ) := by simpa [Nat.cast_mul] using hx
  have hm_KL : Function.Periodic (ddModSeq K L (k_p : ℝ)) ((K * L : ℕ) : ℤ) := by
    simpa [Nat.cast_mul] using ddModSeq_periodic_of_int (K := K) (L := L) k_p
  set r0 : ℤ := (m - n_p) % ((K * L : ℕ) : ℤ)
  have hr0_nonneg : 0 ≤ r0 := Int.emod_nonneg _ hKLpos.ne'
  have hr0_lt : r0 < ((K * L : ℕ) : ℤ) := Int.emod_lt_of_pos _ hKLpos
  set q₀ : ℕ := r0.toNat
  have hq₀_Z : (q₀ : ℤ) = r0 := Int.toNat_of_nonneg hr0_nonneg
  have hdiv_eq : m - n_p = (q₀ : ℤ) + ((m - n_p) / ((K * L : ℕ) : ℤ)) * ((K * L : ℕ) : ℤ) := by
    rw [hq₀_Z]; linarith [Int.emod_add_mul_ediv (m - n_p) ((K * L : ℕ) : ℤ)]
  rw [pathCircularConv_apply, circConv_apply, Finset.sum_eq_single q₀]
  · have hd : ((K * L : ℕ) : ℤ) ∣ (m - (q₀ : ℤ) - n_p) :=
      ⟨(m - n_p) / ((K * L : ℕ) : ℤ), by linarith⟩
    rw [periodicDelta_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hd h), mul_one]
    have hx_eq : x (m - n_p) = x (q₀ : ℤ) := by
      rw [hdiv_eq]
      simpa only [Int.cast_id] using hx_KL.int_mul ((m - n_p) / ((K * L : ℕ) : ℤ)) (q₀ : ℤ)
    have hm_eq : ddModSeq K L (k_p : ℝ) (m - n_p) = ddModSeq K L (k_p : ℝ) (q₀ : ℤ) := by
      rw [hdiv_eq]
      simpa only [Int.cast_id] using hm_KL.int_mul ((m - n_p) / ((K * L : ℕ) : ℤ)) (q₀ : ℤ)
    rw [hx_eq, hm_eq]
  · intro q hq hne
    have hq_lt : (q : ℤ) < ((K * L : ℕ) : ℤ) := Int.ofNat_lt.mpr (Finset.mem_range.mp hq)
    have hnd : ¬ ((K * L : ℕ) : ℤ) ∣ (m - (q : ℤ) - n_p) := by
      rintro ⟨c, hc⟩
      have hd2 : ((K * L : ℕ) : ℤ) ∣ ((q₀ : ℤ) - (q : ℤ)) := by
        rw [show (q₀ : ℤ) - (q : ℤ) =
            (m - (q : ℤ) - n_p) - ((m - n_p) / ((K * L : ℕ) : ℤ)) * ((K * L : ℕ) : ℤ) by
          linarith]
        exact dvd_sub ⟨c, hc⟩ (dvd_mul_left _ _)
      exact hne (Int.ofNat.inj (dvd_sub_eq_of_Ico hKLpos (Int.natCast_nonneg q₀) (by omega)
        (Int.natCast_nonneg q) hq_lt hd2).symm)
    rw [periodicDelta_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnd), mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))

/-- Repaired Example 6 (`DD.tex:52`, `ex:integer_shift`): for `P` scatterers with integer delays
`n_p p : ℤ` and integer Dopplers `k_p p : ℤ`, the exact DZT output for all `n, k : ℤ` is
`∑ p, α_p exp(2π i k_p (n - n_p) / (KL)) Z_x[n - n_p, k - k_p]`. -/
theorem ex_integer_shift {L K : ℕ} [NeZero L] [NeZero K] (P : ℕ) (α : Fin P → ℂ)
    (n_p : Fin P → ℤ) (k_p : Fin P → ℤ)
    {h_p : Fin P → ℤ → ℂ}
    (hh_p : ∀ p : Fin P, ∀ r : ℤ, h_p p r = periodicDelta (K * L) (r - n_p p))
    {x : ℤ → ℂ} (hx : Function.Periodic x (K * L : ℤ)) (n k : ℤ) :
    ∑ p : Fin P, α p * dzt L K (pathCircularConv K L (k_p p : ℝ) (h_p p) x) n k =
      ∑ p : Fin P, α p *
        Complex.exp (2 * Real.pi * Complex.I * (k_p p : ℂ) * ((n - n_p p : ℤ) : ℂ) /
          ((K * L : ℕ) : ℂ)) *
        dzt L K x (n - n_p p) (k - k_p p) := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hh_eq : h_p p = fun r ↦ periodicDelta (K * L) (r - n_p p) := funext (hh_p p)
  have hconv : pathCircularConv K L (k_p p : ℝ) (h_p p) x =
      fun m ↦ x (m - n_p p) * ddModSeq K L (k_p p : ℝ) (m - n_p p) :=
    funext fun m ↦ by rw [hh_eq]; exact pathCircularConv_intDelay_intDoppler (k_p p) (n_p p) hx m
  rw [hconv, dzt_apply, dzt_apply, mul_assoc (α p)]
  congr 1
  conv_rhs => rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ddModSeq_apply]
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * ((k_p p : ℝ) : ℂ) *
          ((n + (l : ℤ) * (L : ℤ) - n_p p : ℤ) : ℂ) / ((K * L : ℕ) : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (k_p p : ℂ) * ((n - n_p p : ℤ) : ℂ) /
          ((K * L : ℕ) : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((k - k_p p : ℤ) : ℂ) * (l : ℂ) / (K : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hK, hL]; ring
  rw [mul_assoc, hexp,
    show n + (l : ℤ) * (L : ℤ) - n_p p = (n - n_p p) + (l : ℤ) * (L : ℤ) by ring]
  ring

/-- Fundamental-rectangle piecewise form of `ex_integer_shift` (`DD.tex:57-60`, Remark 3): for
`0 ≤ n < L` and `0 ≤ n_p p < L`, indices `n < n_p p` acquire the quasi-periodicity phase
`exp(-2π i (k - k_p) / K)` upon wrapping `n - n_p p` back into `[0, L)` via `L + n - n_p p`. -/
theorem ex_integer_shift_piecewise {L K : ℕ} [NeZero L] [NeZero K] (P : ℕ) (α : Fin P → ℂ)
    (n_p : Fin P → ℤ) (hn_p : ∀ p : Fin P, 0 ≤ n_p p ∧ n_p p < (L : ℤ)) (k_p : Fin P → ℤ)
    {h_p : Fin P → ℤ → ℂ}
    (hh_p : ∀ p : Fin P, ∀ r : ℤ, h_p p r = periodicDelta (K * L) (r - n_p p))
    {x : ℤ → ℂ} (hx : Function.Periodic x (K * L : ℤ)) {n : ℤ} (hn0 : 0 ≤ n) (hnL : n < L)
    (k : ℤ) :
    (∑ p : Fin P, α p * dzt L K (pathCircularConv K L (k_p p : ℝ) (h_p p) x) n k =
      ∑ p : Fin P, α p *
        Complex.exp (2 * Real.pi * Complex.I * (k_p p : ℂ) * ((n - n_p p : ℤ) : ℂ) /
          ((K * L : ℕ) : ℂ)) *
        (if n < n_p p then
          Complex.exp (-(2 * Real.pi * Complex.I * ((k - k_p p : ℤ) : ℂ) / (K : ℂ))) *
            dzt L K x ((L : ℤ) + n - n_p p) (k - k_p p)
        else dzt L K x (n - n_p p) (k - k_p p))) ∧
      (∀ p : Fin P, 0 ≤ (if n < n_p p then (L : ℤ) + n - n_p p else n - n_p p) ∧
        (if n < n_p p then (L : ℤ) + n - n_p p else n - n_p p) < L) := by
  refine ⟨?_, fun p ↦ ?_⟩
  · rw [ex_integer_shift P α n_p k_p hh_p hx n k]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    split_ifs with hlt
    · have hqp := dzt_quasiPeriodic_left (L := L) (K := K) hx ((L : ℤ) + n - n_p p) (k - k_p p)
        (-1)
      rw [show (L : ℤ) + n - n_p p + (-1 : ℤ) * (L : ℤ) = n - n_p p by ring] at hqp
      rw [hqp]
      congr 1; congr 1; push_cast; ring
    · rfl
  · have hp_bd := hn_p p
    split_ifs <;> omega

/-- Explicit counterexample to `DD.tex:52` (`exp(j 2π k_p n_p / N)` instead of `n - n_p`): with
`L = 2, K = 2, P = 1, n_p = 1, k_p = 1, x ≡ 1, n = 0, k = 1`, the exact DZT equals `-i √2`
whereas the `n_p` phase formula gives `+i √2`. -/
theorem ex_integer_shift_paper_phase_ne :
    let α : Fin 1 → ℂ := ![1]
    let n_p : Fin 1 → ℤ := ![1]
    let k_p : Fin 1 → ℤ := ![1]
    let h_p : Fin 1 → ℤ → ℂ := fun _ r ↦ periodicDelta 4 (r - 1)
    let x : ℤ → ℂ := fun _ ↦ 1
    ∑ p : Fin 1, α p * dzt 2 2 (pathCircularConv 2 2 (k_p p : ℝ) (h_p p) x) 0 1 ≠
      ∑ p : Fin 1, α p *
        Complex.exp (2 * Real.pi * Complex.I * (k_p p : ℂ) * (n_p p : ℂ) / ((2 * 2 : ℕ) : ℂ)) *
        dzt 2 2 x (0 - n_p p) (1 - k_p p) := by
  intro α n_p k_p h_p x
  have hh_p : ∀ p : Fin 1, ∀ r : ℤ, h_p p r = periodicDelta (2 * 2) (r - n_p p) := fun p r ↦ by
    fin_cases p; rfl
  have hex := ex_integer_shift (L := 2) (K := 2) (x := x) 1 α n_p k_p hh_p (fun _ ↦ rfl) 0 1
  rw [hex]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul, α, n_p, k_p, x]
  have hdzt : dzt 2 2 (fun _ ↦ (1 : ℂ)) (0 - 1) (1 - 1) = (Real.sqrt 2 : ℂ)⁻¹ * 2 := by
    rw [dzt_apply, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [hdzt]
  have hexp_neg : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((0 - 1 : ℤ) : ℂ) /
      ((2 * 2 : ℕ) : ℂ)) = -Complex.I := by
    rw [show 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((0 - 1 : ℤ) : ℂ) / ((2 * 2 : ℕ) : ℂ) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    simp [Real.cos_neg, Real.sin_neg]
  have hexp_pos : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) /
      ((2 * 2 : ℕ) : ℂ)) = Complex.I := by
    rw [show 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) / ((2 * 2 : ℕ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    simp
  rw [hexp_neg, hexp_pos]
  intro hcontra
  have hsqrt0 : (Real.sqrt 2 : ℂ)⁻¹ * 2 ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero ?_) (by norm_num)
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hi : (-Complex.I : ℂ) = Complex.I :=
    mul_right_cancel₀ hsqrt0 (by linear_combination hcontra)
  have h2i : (2 : ℂ) * Complex.I = 0 := by linear_combination -hi
  have := mul_eq_zero.mp h2i
  rcases this with h0 | h0
  · norm_num at h0
  · exact Complex.I_ne_zero h0

end IntegerShifts

section FractionalShiftsAndTdlE

/-- Intermediate DD-domain sequence `Z_{\check{y}}[n, k]` after the inner Doppler convolution
(`DD.tex:74`). -/
def ddIntermediate (_L K : ℕ) (Z_x Z_u : ℤ → ℤ → ℂ) (n k : ℤ) : ℂ :=
  ∑ l ∈ Finset.range K, Z_x n l * Z_u n (k - l)

theorem ddIntermediate_def (L K : ℕ) (Z_x Z_u : ℤ → ℤ → ℂ) :
    ddIntermediate L K Z_x Z_u = fun n k ↦ ∑ l ∈ Finset.range K, Z_x n l * Z_u n (k - l) := by
  rfl

@[simp]
theorem ddIntermediate_apply (L K : ℕ) (Z_x Z_u : ℤ → ℤ → ℂ) (n k : ℤ) :
    ddIntermediate L K Z_x Z_u n k = ∑ l ∈ Finset.range K, Z_x n l * Z_u n (k - l) := by
  rfl

/-- Two-stage delay-Doppler spreading decomposition (`DD.tex:74,78`): inner Doppler convolution
`ddIntermediate` followed by outer delay convolution against `Z_{h_p}`. -/
theorem dzt_pathCircularConv_eq_twoStage {L K : ℕ} [NeZero L] [NeZero K] (k_p : ℝ)
    {h_p : ℤ → ℂ} (hh_p : Function.Periodic h_p (K * L : ℤ)) (x : ℤ → ℂ) (n k : ℤ) :
    dzt L K (pathCircularConv K L k_p h_p x) n k =
      ∑ m ∈ Finset.range L,
        ddIntermediate L K (dzt L K x) (dzt L K (ddModSeq K L k_p)) m k *
          dzt L K h_p (n - m) k := by
  rw [dzt_pathCircularConv k_p hh_p x n k]
  simp only [ddIntermediate_apply]

/-- Single-symbol two-stage spreading for a Zak basis element `x = zakBasis L K n₀ k₀`
(`DD.tex:70-80`, `ex:frac_delay_Doppler`). -/
theorem dzt_pathCircularConv_zakBasis {L K : ℕ} [NeZero L] [NeZero K]
    {n₀ : ℤ} (hn₀ : 0 ≤ n₀) (hn₀L : n₀ < L) {k₀ : ℤ} (hk₀ : 0 ≤ k₀) (hk₀K : k₀ < K)
    (k_p : ℝ) {h_p : ℤ → ℂ} (hh_p : Function.Periodic h_p (K * L : ℤ)) :
    (∀ n : ℤ, 0 ≤ n → n < L → ∀ k : ℤ,
      ddIntermediate L K (dzt L K (zakBasis L K n₀ k₀)) (dzt L K (ddModSeq K L k_p)) n k =
        kroneckerDelta (n - n₀) *
          Complex.exp (2 * Real.pi * Complex.I * (k_p : ℂ) * (n₀ : ℂ) / ((K * L : ℕ) : ℂ)) *
          dirichletKernel K ((k : ℝ) - (k₀ : ℝ) - k_p)) ∧
    (∀ n k : ℤ,
      dzt L K (pathCircularConv K L k_p h_p (zakBasis L K n₀ k₀)) n k =
        Complex.exp (2 * Real.pi * Complex.I * (k_p : ℂ) * (n₀ : ℂ) / ((K * L : ℕ) : ℂ)) *
          dirichletKernel K ((k : ℝ) - (k₀ : ℝ) - k_p) * dzt L K h_p (n - n₀) k) := by
  have h1 : ∀ n : ℤ, 0 ≤ n → n < L → ∀ k : ℤ,
      ddIntermediate L K (dzt L K (zakBasis L K n₀ k₀)) (dzt L K (ddModSeq K L k_p)) n k =
        kroneckerDelta (n - n₀) *
          Complex.exp (2 * Real.pi * Complex.I * (k_p : ℂ) * (n₀ : ℂ) / ((K * L : ℕ) : ℂ)) *
          dirichletKernel K ((k : ℝ) - (k₀ : ℝ) - k_p) := by
    intro n hn0 hnL k
    rw [ddIntermediate_apply, Finset.sum_eq_single k₀.toNat]
    · have hk₀Z : (k₀.toNat : ℤ) = k₀ := Int.toNat_of_nonneg hk₀
      rw [dzt_zakBasis hn₀ hn₀L hn0 hnL hk₀ hk₀K (by omega) (by omega), hk₀Z,
        kroneckerDelta_apply]
      by_cases hneq : n = n₀
      · subst hneq
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (sub_self n) h), one_mul, one_mul,
          dzt_ddModSeq_eq_dirichletKernel, Int.cast_sub, sub_sub]
      · have hne0 : n - n₀ ≠ 0 := sub_ne_zero.mpr hneq
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hneq),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), zero_mul, zero_mul, zero_mul]
    · intro l hl hne
      have hl_lt : (l : ℤ) < K := Int.ofNat_lt.mpr (Finset.mem_range.mp hl)
      rw [dzt_zakBasis hn₀ hn₀L hn0 hnL hk₀ hk₀K (Int.natCast_nonneg l) hl_lt,
        ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : l = k₀.toNat) hne), zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  refine ⟨h1, ?_⟩
  intro n k
  rw [dzt_pathCircularConv_eq_twoStage k_p hh_p (zakBasis L K n₀ k₀) n k,
    Finset.sum_eq_single n₀.toNat]
  · have hn₀Z : (n₀.toNat : ℤ) = n₀ := Int.toNat_of_nonneg hn₀
    rw [hn₀Z, h1 n₀ hn₀ hn₀L k, kroneckerDelta_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd (sub_self n₀) h), one_mul]
  · intro m hm hne
    have hm_lt : (m : ℤ) < L := Int.ofNat_lt.mpr (Finset.mem_range.mp hm)
    rw [h1 m (Int.natCast_nonneg m) hm_lt k, kroneckerDelta_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : m = n₀.toNat) hne), zero_mul, zero_mul,
      zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))

/-- Example 7 (`DD.tex:62-81`, `ex:frac_delay_Doppler`, `fig:dd_spread`): for `K = L = 30`, point
source `x = zakBasis 30 30 15 0`, and fractional Doppler `k_p = 1 / 2`, the inner stage produces
pure Doppler Dirichlet spreading along `n = 15`, and the outer stage convolves in delay with
`Z_{h_p}[n - 15, k]`. -/
theorem exFracDelayDoppler_point_source {h_p : ℤ → ℂ}
    (hh_p : Function.Periodic h_p (30 * 30 : ℤ)) (k : ℤ) :
    (∀ n : ℤ, 0 ≤ n → n < 30 →
      ddIntermediate 30 30 (dzt 30 30 (zakBasis 30 30 15 0))
          (dzt 30 30 (ddModSeq 30 30 (1 / 2))) n k =
        kroneckerDelta (n - 15) *
          Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℂ) * 15 / 900) *
          dirichletKernel 30 ((k : ℝ) - 1 / 2)) ∧
    (∀ n : ℤ,
      dzt 30 30 (pathCircularConv 30 30 (1 / 2) h_p (zakBasis 30 30 15 0)) n k =
        Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℂ) * 15 / 900) *
          dirichletKernel 30 ((k : ℝ) - 1 / 2) * dzt 30 30 h_p (n - 15) k) := by
  have hgen := dzt_pathCircularConv_zakBasis (L := 30) (K := 30) (n₀ := 15) (k₀ := 0)
    (by omega) (by omega) (by omega) (by omega) (1 / 2 : ℝ) hh_p
  refine ⟨fun n hn0 hn30 ↦ ?_, fun n ↦ ?_⟩
  · simpa [show ((30 * 30 : ℕ) : ℂ) = 900 by norm_num] using hgen.1 n hn0 hn30 k
  · simpa [show ((30 * 30 : ℕ) : ℂ) = 900 by norm_num] using hgen.2 n k

/-- Example 8 (`DD.tex:94-96`, `ex:TDL_E`, `fig:tdlE`): in the 50 MHz, `L = 128`, `K = 32` TDL-E
channel at `150` km/h and `28` GHz, the maximum Doppler shift `ν_max ≈ 3888` Hz is strictly below
the Doppler resolution `Δν ≈ 12207.03` Hz, explaining why delay ISI dominates Doppler spread. -/
theorem tdlE_nuMax_lt_dopplerResolution :
    (3888 : ℝ) < dopplerResolution 32 128 (50e6 : ℝ)⁻¹ ∧
      150 / 3.6 * 28e9 / 3e8 < dopplerResolution 32 128 (50e6 : ℝ)⁻¹ := by
  norm_num [dopplerResolution_apply]

/-- In Example 8 (`DD.tex:94-96`), the 20 ns sampling delay resolution `Δτ = T` is strictly
smaller than the 300 ns RMS delay spread, confirming significant inter-tap delay ISI. -/
theorem tdlE_delayResolution_lt_rmsDelay :
    delayResolution (50e6 : ℝ)⁻¹ < 300e-9 := by
  norm_num [delayResolution_apply]

end FractionalShiftsAndTdlE

end Papers.arxiv_2106_12828
