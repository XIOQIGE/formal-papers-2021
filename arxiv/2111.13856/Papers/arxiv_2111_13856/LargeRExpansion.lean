module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Davis, "Benchmarks for quantum
   computers from Shor's algorithm", arXiv:2111.13856, https://arxiv.org/abs/2111.13856.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13856.TotalProbability

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Large-`r` Expansion of `P_tot^(𝔮)` and Endpoint-Correction Analysis (`arXiv:2111.13856`, App. B)

This module formalizes Appendix B (``), the large-`r` reduction of `P_tot^(𝔮)`
to `P^(𝔮)(r_o)` (`eq:domC`), and the endpoint-correction scaling analysis (`main.tex:410-413`)
of E. D. Davis, *Benchmarks for quantum computers from Shor's algorithm* (`arXiv:2111.13856`).

## Main definitions

- `Papers.arxiv_2111_13856.relativeOffset`: the small parameter `μ` in
  `m_k^(𝔮) = (2 ^ 𝔪_𝔮 / r) (1 + μ)` (`eq:qc22`).
- `Papers.arxiv_2111_13856.endpointTerm`: the endpoint contribution
  `(r / 2 ^ 𝔪_𝔮) (r_o⁻¹ - r⁻¹) ε_k(𝔮)` in `eq:genresult`.

## Main results

- `Papers.arxiv_2111_13856.real_sinc_eq_integral_cos`: integral representation
  `Real.sinc t = ∫ s in 0..1, cos(t s) ds`, yielding uniform Lipschitz and quadratic bounds on
  `normSinc`.
- `Papers.arxiv_2111_13856.superpositionSize_sub_div_eq`,
  `Papers.arxiv_2111_13856.superpositionSize_sub_div_bounds`: exact identity `eq:qc3a` and
  sharp bounds `-(1 - 1 / r) ≤ m_k^(𝔮) - 2 ^ 𝔪_𝔮 / r ≤ 1 - 1 / r` with attainment witnesses.
- `Papers.arxiv_2111_13856.abs_relativeOffset_lt`,
  `Papers.arxiv_2111_13856.inv_superpositionSize_lt`: bounds `eq:smallmu` and `main.tex:901`.
- `Papers.arxiv_2111_13856.normSinc_sq_near_zero_bound`,
  `Papers.arxiv_2111_13856.hasDerivAt_normSinc_sq_scale`: the two Appendix B `sinc²`
  expansions (`main.tex:908-913`).
- `Papers.arxiv_2111_13856.abs_endpointTerm_le`: sharp upper bound `O(1 / (r_o r²))`.
- `Papers.arxiv_2111_13856.not_endpointTerm_uniform_inv_cube`: counterexample along
  `r_n = 3 * 2 ^ n`, `k = 0`, `q = 1` disproving a uniform `O(1 / r³)` bound (`main.tex:411-413`).
- `Papers.arxiv_2111_13856.exists_bound_totalSuccessProb_sub_sincSqSum`: uniform `O(1 / r)`
  approximation `|P_tot^(𝔮) - P^(𝔮)(r_o)| ≤ C / r` (`eq:domC`, `main.tex:915-917`).
-/

public section

namespace Papers.arxiv_2111_13856

open Real Finset MeasureTheory intervalIntegral

/-- Integral representation `Real.sinc t = ∫ s in 0..1, cos (t * s) ds`. -/
theorem real_sinc_eq_integral_cos (t : ℝ) :
    Real.sinc t = ∫ s in (0 : ℝ)..1, Real.cos (t * s) := by
  by_cases ht : t = 0
  · subst ht
    simp
  · rw [Real.sinc_of_ne_zero ht]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u ↦ Real.sin (t * u) / t) (Real.cos (t * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun u ↦ t * u) t s := by
        simpa using (hasDerivAt_id s).const_mul t
      have h2 := (Real.hasDerivAt_sin (t * s)).comp s h1
      have h3 := h2.div_const t
      simpa [mul_div_cancel_right₀ _ ht] using h3
    have hint : IntervalIntegrable (fun s ↦ Real.cos (t * s)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp

/-- Elementary inequality `1 - u ^ 2 / 2 ≤ cos u` for all `u : ℝ`. -/
private theorem one_sub_sq_div_two_le_cos (u : ℝ) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  wlog hu : 0 ≤ u generalizing u
  · have h := this (-u) (by linarith)
    simpa [Real.cos_neg] using h
  have h1 : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun x ↦ Real.cos x + x ^ 2 / 2) (-Real.sin t + t) t := by
    intro t _
    have hs := Real.hasDerivAt_cos t
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    exact hs.add hp
  have hint : IntervalIntegrable (fun x ↦ -Real.sin x + x) volume 0 u :=
    (Real.continuous_sin.neg.add continuous_id).intervalIntegrable 0 u
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hint
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..u, (-Real.sin x + x) := by
    apply intervalIntegral.integral_nonneg hu
    intro x hx
    have : Real.sin x ≤ x := Real.sin_le hx.1
    linarith
  simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero] at hftc
  linarith

/-- Elementary inequality `cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24` for all `u : ℝ`. -/
private theorem cos_le_one_sub_sq_div_two_add_pow_four (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  wlog hu : 0 ≤ u generalizing u
  · have h := this (-u) (by linarith)
    have h4 : (-u) ^ 4 = u ^ 4 := by ring
    have h2 : (-u) ^ 2 = u ^ 2 := by ring
    rw [Real.cos_neg, h4, h2] at h
    exact h
  -- First show `x - x ^ 3 / 6 ≤ sin x` for `x ≥ 0`.
  have hsin : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x := by
    intro x hx
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun y ↦ Real.sin y - y + y ^ 3 / 6) (Real.cos t - 1 + t ^ 2 / 2) t := by
      intro t _
      have h1 := (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (t ^ 2 / 2) t := by
        have := (hasDerivAt_pow 3 t).div_const 6
        convert this using 1; ring
      exact h1.add h2
    have hi : IntervalIntegrable (fun y ↦ Real.cos y - 1 + y ^ 2 / 2) volume 0 x :=
      ((Real.continuous_cos.sub continuous_const).add
        ((continuous_pow 2).div_const 2)).intervalIntegrable 0 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    have hnn : 0 ≤ ∫ y in (0 : ℝ)..x, (Real.cos y - 1 + y ^ 2 / 2) := by
      apply intervalIntegral.integral_nonneg hx
      intro y _
      linarith [one_sub_sq_div_two_le_cos y]
    simp only [Real.sin_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero] at hftc
    linarith
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun y ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y)
        (Real.sin t - t + t ^ 3 / 6) t := by
    intro t _
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2 / 2) (-t) t := by
      have := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
      convert this using 1; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 24) (t ^ 3 / 6) t := by
      have := (hasDerivAt_pow 4 t).div_const 24
      convert this using 1; ring
    have h3 := (h1.add h2).sub (Real.hasDerivAt_cos t)
    convert h3 using 1; ring
  have hi : IntervalIntegrable (fun y ↦ Real.sin y - y + y ^ 3 / 6) volume 0 u :=
    ((Real.continuous_sin.sub continuous_id).add
      ((continuous_pow 3).div_const 6)).intervalIntegrable 0 u
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hnn : 0 ≤ ∫ y in (0 : ℝ)..u, (Real.sin y - y + y ^ 3 / 6) := by
    apply intervalIntegral.integral_nonneg hu
    intro y hy
    linarith [hsin y hy.1]
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at hftc
  linarith

/-- Uniform quadratic lower bound `1 - t ^ 2 / 6 ≤ Real.sinc t`. -/
theorem one_sub_sq_div_six_le_sinc (t : ℝ) : 1 - t ^ 2 / 6 ≤ Real.sinc t := by
  rw [real_sinc_eq_integral_cos]
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ 1 - (t * s) ^ 2 / 2) volume 0 1 :=
    (continuous_const.sub
      (((continuous_const.mul continuous_id).pow 2).div_const 2)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ Real.cos (t * s)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hle : ∫ s in (0 : ℝ)..1, (1 - (t * s) ^ 2 / 2) ≤ ∫ s in (0 : ℝ)..1, Real.cos (t * s) :=
    intervalIntegral.integral_mono_on (by norm_num) hint1 hint2
      fun s _ ↦ one_sub_sq_div_two_le_cos (t * s)
  have heval : ∫ s in (0 : ℝ)..1, (1 - (t * s) ^ 2 / 2) = 1 - t ^ 2 / 6 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x - t ^ 2 * x ^ 3 / 6) (1 - (t * s) ^ 2 / 2) s := by
      intro s _
      have h1 := hasDerivAt_id s
      have h2 : HasDerivAt (fun x : ℝ ↦ t ^ 2 * x ^ 3 / 6) ((t * s) ^ 2 / 2) s := by
        have := ((hasDerivAt_pow 3 s).const_mul (t ^ 2)).div_const 6
        convert this using 1; ring
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1]
    ring
  linarith

/-- Uniform fourth-order upper bound `Real.sinc t ≤ 1 - t ^ 2 / 6 + t ^ 4 / 120`. -/
theorem sinc_le_one_sub_sq_div_six_add_pow_four (t : ℝ) :
    Real.sinc t ≤ 1 - t ^ 2 / 6 + t ^ 4 / 120 := by
  rw [real_sinc_eq_integral_cos]
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ Real.cos (t * s)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ 1 - (t * s) ^ 2 / 2 + (t * s) ^ 4 / 24)
      volume 0 1 :=
    ((continuous_const.sub (((continuous_const.mul continuous_id).pow 2).div_const 2)).add
      (((continuous_const.mul continuous_id).pow 4).div_const 24)).intervalIntegrable 0 1
  have hle : ∫ s in (0 : ℝ)..1, Real.cos (t * s) ≤
      ∫ s in (0 : ℝ)..1, (1 - (t * s) ^ 2 / 2 + (t * s) ^ 4 / 24) :=
    intervalIntegral.integral_mono_on (by norm_num) hint1 hint2
      fun s _ ↦ cos_le_one_sub_sq_div_two_add_pow_four (t * s)
  have heval : ∫ s in (0 : ℝ)..1, (1 - (t * s) ^ 2 / 2 + (t * s) ^ 4 / 24) =
      1 - t ^ 2 / 6 + t ^ 4 / 120 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x - t ^ 2 * x ^ 3 / 6 + t ^ 4 * x ^ 5 / 120)
          (1 - (t * s) ^ 2 / 2 + (t * s) ^ 4 / 24) s := by
      intro s _
      have h1 := hasDerivAt_id s
      have h2 : HasDerivAt (fun x : ℝ ↦ t ^ 2 * x ^ 3 / 6) ((t * s) ^ 2 / 2) s := by
        have := ((hasDerivAt_pow 3 s).const_mul (t ^ 2)).div_const 6
        convert this using 1; ring
      have h3 : HasDerivAt (fun x : ℝ ↦ t ^ 4 * x ^ 5 / 120) ((t * s) ^ 4 / 24) s := by
        have := ((hasDerivAt_pow 5 s).const_mul (t ^ 4)).div_const 120
        convert this using 1; ring
      exact (h1.sub h2).add h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]
    ring
  linarith

/-- Global Lipschitz bound `|Real.sinc u - Real.sinc v| ≤ (1 / 2) * |u - v|`. -/
theorem abs_sinc_sub_sinc_le (u v : ℝ) : |Real.sinc u - Real.sinc v| ≤ (1 / 2) * |u - v| := by
  rw [real_sinc_eq_integral_cos u, real_sinc_eq_integral_cos v]
  have hu : IntervalIntegrable (fun s : ℝ ↦ Real.cos (u * s)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hv : IntervalIntegrable (fun s : ℝ ↦ Real.cos (v * s)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hu hv]
  have h1 : |∫ s in (0 : ℝ)..1, (Real.cos (u * s) - Real.cos (v * s))| ≤
      ∫ s in (0 : ℝ)..1, |Real.cos (u * s) - Real.cos (v * s)| :=
    intervalIntegral.abs_integral_le_integral_abs (by norm_num)
  have h2 : ∫ s in (0 : ℝ)..1, |Real.cos (u * s) - Real.cos (v * s)| ≤
      ∫ s in (0 : ℝ)..1, s * |u - v| := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hu.sub hv).abs
      ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
    intro s hs
    calc
      |Real.cos (u * s) - Real.cos (v * s)| ≤ |u * s - v * s| := Real.abs_cos_sub_cos_le _ _
      _ = |u - v| * |s| := by rw [← sub_mul, abs_mul]
      _ = s * |u - v| := by rw [abs_of_nonneg hs.1, mul_comm]
  have h3 : ∫ s in (0 : ℝ)..1, s * |u - v| = (1 / 2) * |u - v| := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  linarith

/-- Global Lipschitz bound for `normSinc ^ 2`:
`|normSinc u ^ 2 - normSinc v ^ 2| ≤ π * |u - v|`. -/
theorem abs_normSinc_sq_sub_le (u v : ℝ) :
    |normSinc u ^ 2 - normSinc v ^ 2| ≤ Real.pi * |u - v| := by
  have hdiff : normSinc u ^ 2 - normSinc v ^ 2 =
      (normSinc u + normSinc v) * (normSinc u - normSinc v) := by ring
  rw [hdiff, abs_mul]
  have hsum : |normSinc u + normSinc v| ≤ 2 := by
    calc
      |normSinc u + normSinc v| ≤ |normSinc u| + |normSinc v| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (abs_normSinc_le_one u) (abs_normSinc_le_one v)
      _ = 2 := by norm_num
  have hlip : |normSinc u - normSinc v| ≤ (Real.pi / 2) * |u - v| := by
    have h := abs_sinc_sub_sinc_le (Real.pi * u) (Real.pi * v)
    have hmul : |Real.pi * u - Real.pi * v| = Real.pi * |u - v| := by
      rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
    rw [normSinc_eq, normSinc_eq]
    linarith
  calc
    |normSinc u + normSinc v| * |normSinc u - normSinc v|
      ≤ 2 * ((Real.pi / 2) * |u - v|) :=
        mul_le_mul hsum hlip (abs_nonneg _) (by norm_num)
    _ = Real.pi * |u - v| := by ring

/-- Appendix B expansion near zero (`main.tex:908-910`):
`|normSinc y ^ 2 - (1 - π² / 3 * y²)| ≤ (π⁴ / 20) * y⁴` whenever `|y| ≤ 1`. -/
theorem normSinc_sq_near_zero_bound {y : ℝ} (hy : |y| ≤ 1) :
    |normSinc y ^ 2 - (1 - Real.pi ^ 2 / 3 * y ^ 2)| ≤ (Real.pi ^ 4 / 20) * y ^ 4 := by
  set t := Real.pi * y with ht_def
  have hlo : 1 - t ^ 2 / 6 ≤ normSinc y := by
    rw [normSinc_eq]; exact one_sub_sq_div_six_le_sinc t
  have hhi : normSinc y ≤ 1 - t ^ 2 / 6 + t ^ 4 / 120 := by
    rw [normSinc_eq]; exact sinc_le_one_sub_sq_div_six_add_pow_four t
  have hle_t2 : t ^ 2 ≤ Real.pi ^ 2 := by
    have : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
    nlinarith [sq_nonneg Real.pi]
  have hpi4 : Real.pi ^ 4 / 20 * y ^ 4 = t ^ 4 / 20 := by rw [ht_def]; ring
  have hpi2 : Real.pi ^ 2 / 3 * y ^ 2 = t ^ 2 / 3 := by rw [ht_def]; ring
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have ht2_le10 : t ^ 2 ≤ 10 := by nlinarith [Real.pi_pos]
  rw [abs_le, hpi2, hpi4]
  constructor
  · -- Lower bound: `-(t^4 / 20) ≤ normSinc y ^ 2 - (1 - t^2 / 3)`
    by_cases hnn : 0 ≤ 1 - t ^ 2 / 6
    · have : (1 - t ^ 2 / 6) ^ 2 ≤ normSinc y ^ 2 := by nlinarith
      nlinarith [sq_nonneg (t ^ 2)]
    · -- `t^2 > 6` and `normSinc y ^ 2 ≥ 0`: check `1 - t^2/3 - t^4/20 ≤ 0` for `t^2 > 6`.
      have : 0 ≤ normSinc y ^ 2 := sq_nonneg _
      nlinarith
  · -- Upper bound: `normSinc y ^ 2 - (1 - t^2 / 3) ≤ t^4 / 20`
    by_cases hnn : 0 ≤ normSinc y
    · have hsq1 : normSinc y ^ 2 ≤ (1 - t ^ 2 / 6 + t ^ 4 / 120) ^ 2 := by
        have hpos_rhs : 0 ≤ 1 - t ^ 2 / 6 + t ^ 4 / 120 := by linarith
        nlinarith
      -- Expand `(1 - u/6 + u^2/120)^2 - (1 - u/3) = u^2 * (1/36 + 1/60 - u/360 + u^2/14400)`.
      -- Since `1/36 + 1/60 = 2/45 < 1/20` and for `0 ≤ u ≤ 10`: `-u/360 + u^2/14400 ≤ 0`!
      have hpoly : (1 - t ^ 2 / 6 + t ^ 4 / 120) ^ 2 - (1 - t ^ 2 / 3) ≤ t ^ 4 / 20 := by
        have hu : 0 ≤ t ^ 2 := sq_nonneg t
        have haux : (1 - t ^ 2 / 6 + t ^ 4 / 120) ^ 2 - (1 - t ^ 2 / 3) - t ^ 4 / 20 =
            t ^ 4 * (t ^ 4 - 40 * t ^ 2 - 80) / 14400 := by ring
        have hneg : t ^ 4 - 40 * t ^ 2 - 80 ≤ 0 := by nlinarith
        have hdiv : t ^ 4 * (t ^ 4 - 40 * t ^ 2 - 80) / 14400 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg)
            (by norm_num)
        linarith
      linarith
    · -- `normSinc y < 0`, which requires `|t| > π` (contradicting `t^2 ≤ π^2`!).
      exfalso
      have hneg : normSinc y < 0 := not_le.mp hnn
      have hpos : 0 ≤ normSinc y := by
        by_cases hlt : |y| < 1
        · exact (normSinc_pos hlt).le
        · have hy1 : |y| = 1 := le_antisymm hy (not_lt.mp hlt)
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hy1 with rfl | rfl
          · rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, normSinc_int_of_ne_zero (by norm_num)]
          · rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, normSinc_int_of_ne_zero (by norm_num)]
      linarith

/-- Derivative of `Real.sinc` at `0` is `0`. -/
theorem hasDerivAt_sinc_zero : HasDerivAt Real.sinc 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℝ) (show 0 < 6 * ε by linarith))] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  rw [dist_zero_right, Real.norm_eq_abs]
  by_cases ht0 : t = 0
  · subst ht0; simpa using hε
  · rw [smul_eq_mul, zero_add, Real.sinc_zero]
    have hlo := one_sub_sq_div_six_le_sinc t
    have hhi : Real.sinc t ≤ 1 := Real.sinc_le_one t
    have habs : |Real.sinc t - 1| ≤ t ^ 2 / 6 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_inv]
    calc
      |t|⁻¹ * |Real.sinc t - 1| ≤ |t|⁻¹ * (t ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
      _ = |t| / 6 := by
        have ht_pos : 0 < |t| := abs_pos.mpr ht0
        rw [← sq_abs t]
        field_simp [ht_pos.ne']
      _ < ε := by linarith

/-- Derivative of `normSinc` at every `x : ℝ`. -/
theorem hasDerivAt_normSinc (x : ℝ) :
    HasDerivAt normSinc
      (if x = 0 then 0 else (Real.cos (Real.pi * x) - normSinc x) / x) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte]
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.pi * u) Real.pi 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul Real.pi
    have h0 : HasDerivAt Real.sinc 0 (Real.pi * 0) := by
      simpa using hasDerivAt_sinc_zero
    have h2 := h0.comp (0 : ℝ) h1
    rw [zero_mul] at h2
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ normSinc_eq u)
  · simp only [hx, ↓reduceIte]
    have hpi_x : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
    have hloc : normSinc =ᶠ[nhds x] fun u ↦ Real.sin (Real.pi * u) / (Real.pi * u) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with u hu
      exact normSinc_of_ne_zero hu
    have hnum : HasDerivAt (fun u : ℝ ↦ Real.sin (Real.pi * u))
        (Real.cos (Real.pi * x) * Real.pi) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.pi * u) Real.pi x := by
        simpa using (hasDerivAt_id x).const_mul Real.pi
      exact (Real.hasDerivAt_sin (Real.pi * x)).comp x h1
    have hden : HasDerivAt (fun u : ℝ ↦ Real.pi * u) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hdiv := (hnum.div hden hpi_x).congr_of_eventuallyEq hloc
    convert hdiv using 1
    rw [normSinc_of_ne_zero hx]
    field_simp [Real.pi_ne_zero, hx]

/-- Appendix B second expansion (`main.tex:911-912`): for every `x : ℝ`, the derivative at `μ = 0`
of `μ ↦ normSinc ((1 + μ) * x) ^ 2` equals `2 * (normSinc (2 * x) - normSinc x ^ 2)`. -/
theorem hasDerivAt_normSinc_sq_scale (x : ℝ) :
    HasDerivAt (fun μ : ℝ ↦ normSinc ((1 + μ) * x) ^ 2)
      (2 * (normSinc (2 * x) - normSinc x ^ 2)) 0 := by
  have hlin : HasDerivAt (fun μ : ℝ ↦ (1 + μ) * x) x 0 := by
    have h1 : HasDerivAt (fun μ : ℝ ↦ 1 + μ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa using h1.mul_const x
  have hs : HasDerivAt normSinc
      (if x = 0 then 0 else (Real.cos (Real.pi * x) - normSinc x) / x) ((1 + 0) * x) := by
    simpa using hasDerivAt_normSinc x
  have hcomp : HasDerivAt (fun μ : ℝ ↦ normSinc ((1 + μ) * x) ^ 2)
      (2 * normSinc x * ((if x = 0 then 0 else (Real.cos (Real.pi * x) - normSinc x) / x) * x))
      0 := by
    have h0 := (hs.comp (0 : ℝ) hlin).pow 2
    have hval : ((2 : ℕ) : ℝ) * (normSinc ∘ fun μ ↦ (1 + μ) * x) 0 ^ (2 - 1) *
        ((if x = 0 then 0 else (Real.cos (Real.pi * x) - normSinc x) / x) * x) =
        2 * normSinc x *
          ((if x = 0 then 0 else (Real.cos (Real.pi * x) - normSinc x) / x) * x) := by
      simp [Function.comp_apply]
    rw [hval] at h0
    exact h0
  have hderiv_eq :
      2 * normSinc x * ((if x = 0 then 0 else (Real.cos (Real.pi * x) - normSinc x) / x) * x) =
        2 * (normSinc (2 * x) - normSinc x ^ 2) := by
    by_cases hx : x = 0
    · subst hx; simp
    · simp only [hx, ↓reduceIte]
      have h2x : 2 * x ≠ 0 := mul_ne_zero (by norm_num) hx
      rw [normSinc_of_ne_zero h2x, normSinc_of_ne_zero hx]
      have hsin2 : Real.sin (Real.pi * (2 * x)) =
          2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
        rw [show Real.pi * (2 * x) = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
      rw [hsin2]
      field_simp [Real.pi_ne_zero, hx]
  rwa [hderiv_eq] at hcomp

/-- Appendix B exact identity `eq:qc3a` (`main.tex:881-884`):
`m_k - 2 ^ m / r = ⌊(r - 1 - k + 2^m % r) / r⌋ - (2^m % r) / r`. -/
theorem superpositionSize_sub_div_eq {m r k : ℕ} (hr : 0 < r) (hk : k < r) (hm : r ≤ 2 ^ m) :
    (superpositionSize m r k : ℝ) - (2 : ℝ) ^ m / (r : ℝ) =
      (⌊((r - 1 - k + 2 ^ m % r : ℕ) : ℝ) / (r : ℝ)⌋ : ℝ) -
        ((2 ^ m % r : ℕ) : ℝ) / (r : ℝ) := by
  rw [superpositionSize_eq]
  set Q := 2 ^ m / r
  set rem := 2 ^ m % r
  have hQ_pos : 1 ≤ Q := (Nat.le_div_iff_mul_le hr).mpr (by linarith)
  have hdiv : r * Q + rem = 2 ^ m := Nat.div_add_mod (2 ^ m) r
  have hsub : 2 ^ m - 1 - k = r * (Q - 1) + (r - 1 - k + rem) := by
    have : r * (Q - 1) + r = r * Q := by
      rw [← mul_add_one, Nat.sub_add_cancel hQ_pos]
    omega
  have hquot : (2 ^ m - 1 - k) / r = Q - 1 + (r - 1 - k + rem) / r := by
    rw [hsub, Nat.mul_add_div hr]
  have hmk : 1 + (2 ^ m - 1 - k) / r = Q + (r - 1 - k + rem) / r := by omega
  have hr_pos : (0 : ℝ) < r := by positivity
  have hpowR : (2 : ℝ) ^ m / (r : ℝ) = (Q : ℝ) + (rem : ℝ) / (r : ℝ) := by
    have hR : ((2 : ℝ) ^ m) = (r : ℝ) * (Q : ℝ) + (rem : ℝ) := by exact_mod_cast hdiv.symm
    rw [hR]
    field_simp [hr_pos.ne']
  have hfl : ⌊((r - 1 - k + rem : ℕ) : ℝ) / (r : ℝ)⌋ = (((r - 1 - k + rem) / r : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hd := Nat.div_add_mod (r - 1 - k + rem) r
    have hm' := Nat.mod_lt (r - 1 - k + rem) hr
    constructor
    · rw [le_div_iff₀ hr_pos]
      exact_mod_cast Nat.div_mul_le_self (r - 1 - k + rem) r
    · rw [div_lt_iff₀ hr_pos]
      have : r - 1 - k + rem < ((r - 1 - k + rem) / r + 1) * r := by nlinarith
      exact_mod_cast this
  rw [hmk, hpowR, hfl, Int.cast_natCast, Nat.cast_add]
  ring

/-- Sharp bounds `-(1 - 1 / r) ≤ m_k - 2 ^ m / r ≤ 1 - 1 / r` (`main.tex:887`). -/
theorem superpositionSize_sub_div_bounds {m r k : ℕ} (hr : 0 < r) (hk : k < r) (hm : r ≤ 2 ^ m) :
    -(1 - (r : ℝ)⁻¹) ≤ (superpositionSize m r k : ℝ) - (2 : ℝ) ^ m / (r : ℝ) ∧
      (superpositionSize m r k : ℝ) - (2 : ℝ) ^ m / (r : ℝ) ≤ 1 - (r : ℝ)⁻¹ := by
  rw [superpositionSize_sub_div_eq hr hk hm]
  set rem := 2 ^ m % r
  have hrem_lt : rem < r := Nat.mod_lt (2 ^ m) hr
  have hr_pos : (0 : ℝ) < r := by positivity
  by_cases hle : rem ≤ k
  · have hfl : ⌊((r - 1 - k + rem : ℕ) : ℝ) / (r : ℝ)⌋ = 0 := by
      rw [Int.floor_eq_zero_iff, Set.mem_Ico]
      refine ⟨by positivity, (div_lt_one hr_pos).mpr ?_⟩
      exact_mod_cast (by omega : r - 1 - k + rem < r)
    rw [hfl, Int.cast_zero, zero_sub]
    have hrem_le : (rem : ℝ) ≤ (r : ℝ) - 1 := by
      have : rem + 1 ≤ r := hrem_lt
      have : (rem : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
      linarith
    have hdiv_le : (rem : ℝ) / (r : ℝ) ≤ 1 - (r : ℝ)⁻¹ := by
      rw [div_le_iff₀ hr_pos]
      field_simp [hr_pos.ne']
      linarith
    have hdiv_nn : 0 ≤ (rem : ℝ) / (r : ℝ) := by positivity
    have hinv_le : (r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hr)
    constructor <;> linarith
  · have hfl : ⌊((r - 1 - k + rem : ℕ) : ℝ) / (r : ℝ)⌋ = 1 := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [Int.cast_one, one_le_div hr_pos]
        exact_mod_cast (by omega : r ≤ r - 1 - k + rem)
      · rw [Int.cast_one, div_lt_iff₀ hr_pos]
        exact_mod_cast (by omega : r - 1 - k + rem < 2 * r)
    rw [hfl, Int.cast_one]
    have hrem_ge1 : (1 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast (by omega : 1 ≤ rem)
    have hrem_le : (rem : ℝ) ≤ (r : ℝ) - 1 := by
      have : rem + 1 ≤ r := hrem_lt
      have : (rem : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
      linarith
    have hinv_le : (r : ℝ)⁻¹ ≤ (rem : ℝ) / (r : ℝ) := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hrem_ge1 hr_pos.le
    have hdiv_le : (rem : ℝ) / (r : ℝ) ≤ 1 - (r : ℝ)⁻¹ := by
      rw [div_le_iff₀ hr_pos]
      field_simp [hr_pos.ne']
      linarith
    have h1_le : (r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hr)
    constructor <;> linarith

/-- Attainment of the upper bound `1 - 1 / r` when `k = 0` and `2 ^ m % r = 1` (`main.tex:888`). -/
theorem superpositionSize_sub_div_upper_attained {m r : ℕ} (hr : 2 ≤ r) (hm : r ≤ 2 ^ m)
    (hrem : 2 ^ m % r = 1) :
    (superpositionSize m r 0 : ℝ) - (2 : ℝ) ^ m / (r : ℝ) = 1 - (r : ℝ)⁻¹ := by
  rw [superpositionSize_sub_div_eq (by omega) (by omega) hm, hrem]
  have hnum : r - 1 - 0 + 1 = r := by omega
  have hr_pos : (0 : ℝ) < r := by positivity
  rw [hnum, div_self hr_pos.ne', Int.floor_one, Int.cast_one, Nat.cast_one, one_div]

/-- Attainment of the lower bound `-(1 - 1 / r)` when `k = r - 1 = 2 ^ m % r` (`main.tex:888`). -/
theorem superpositionSize_sub_div_lower_attained {m r : ℕ} (hr : 2 ≤ r) (hm : r ≤ 2 ^ m)
    (hrem : 2 ^ m % r = r - 1) :
    (superpositionSize m r (r - 1) : ℝ) - (2 : ℝ) ^ m / (r : ℝ) = -(1 - (r : ℝ)⁻¹) := by
  rw [superpositionSize_sub_div_eq (by omega) (by omega) hm, hrem]
  have hnum : r - 1 - (r - 1) + (r - 1) = r - 1 := by omega
  have hr_pos : (0 : ℝ) < r := by positivity
  have hfl : ⌊((r - 1 : ℕ) : ℝ) / (r : ℝ)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff, Set.mem_Ico]
    refine ⟨by positivity, (div_lt_one hr_pos).mpr ?_⟩
    exact_mod_cast (by omega : r - 1 < r)
  rw [hnum, hfl, Int.cast_zero, zero_sub, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  field_simp [hr_pos.ne']

/-- The small parameter `μ` defined by `m_k^(𝔮) = (2 ^ 𝔪_𝔮 / r) (1 + μ)` (`eq:qc22`). -/
noncomputable def relativeOffset (r k : ℕ) (q : ℤ) : ℝ :=
  (r : ℝ) * (superpositionSize (minRegisterSize r q) r k : ℝ) /
    (2 : ℝ) ^ (minRegisterSize r q) - 1

/-- Parametrization `m_k^(𝔮) = (2 ^ 𝔪_𝔮 / r) (1 + μ)` (`eq:qc22`, `main.tex:891`). -/
theorem superpositionSize_eq_mul_one_add_relativeOffset {r k : ℕ} (hr : 0 < r) (q : ℤ) :
    (superpositionSize (minRegisterSize r q) r k : ℝ) =
      ((2 : ℝ) ^ (minRegisterSize r q) / (r : ℝ)) * (1 + relativeOffset r k q) := by
  unfold relativeOffset
  have hrR : (r : ℝ) ≠ 0 := by positivity
  have h2m : (2 : ℝ) ^ (minRegisterSize r q) ≠ 0 := by positivity
  field_simp [hrR, h2m]
  ring

/-- Appendix B smallness bounds `|μ| < r / 2 ^ 𝔪_𝔮 < 1 / (2 ^ 𝔮 r)` (`eq:smallmu`). -/
theorem abs_relativeOffset_lt {r k : ℕ} (hr : 2 ≤ r) (hk : k < r) {q : ℤ}
    (hq : minIncrement r ≤ q) :
    |relativeOffset r k q| < (r : ℝ) / (2 : ℝ) ^ (minRegisterSize r q) ∧
      (r : ℝ) / (2 : ℝ) ^ (minRegisterSize r q) < ((2 : ℝ) ^ q * (r : ℝ))⁻¹ := by
  set m := minRegisterSize r q with hm_def
  have h2r : 2 * r ≤ 2 ^ m := (two_mul_le_pow_minRegisterSize_iff hr q).mpr hq
  have hr_pos : (0 : ℝ) < r := by positivity
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hb := superpositionSize_sub_div_bounds (m := m) (by omega) hk (by omega)
  have hmu : relativeOffset r k q =
      ((r : ℝ) / (2 : ℝ) ^ m) * ((superpositionSize m r k : ℝ) - (2 : ℝ) ^ m / (r : ℝ)) := by
    unfold relativeOffset
    rw [← hm_def]
    field_simp [hr_pos.ne', h2m_pos.ne']
  have habs_diff : |(superpositionSize m r k : ℝ) - (2 : ℝ) ^ m / (r : ℝ)| ≤ 1 - (r : ℝ)⁻¹ := by
    rw [abs_le]; exact hb
  have hlt1 : 1 - (r : ℝ)⁻¹ < 1 := by
    have : 0 < (r : ℝ)⁻¹ := by positivity
    linarith
  constructor
  · rw [hmu, abs_mul, abs_of_pos (div_pos hr_pos h2m_pos)]
    calc
      (r : ℝ) / (2 : ℝ) ^ m * |(superpositionSize m r k : ℝ) - (2 : ℝ) ^ m / (r : ℝ)|
        ≤ (r : ℝ) / (2 : ℝ) ^ m * (1 - (r : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left habs_diff (by positivity)
      _ < (r : ℝ) / (2 : ℝ) ^ m * 1 := mul_lt_mul_of_pos_left hlt1 (by positivity)
      _ = (r : ℝ) / (2 : ℝ) ^ m := mul_one _
  · have hmq : (2 : ℝ) ^ q * (r : ℝ) ^ 2 < (2 : ℝ) ^ m := zpow_mul_sq_lt_pow_minRegisterSize r q
    rw [div_lt_iff₀ h2m_pos, inv_mul_eq_div,
      lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ q * r)]
    nlinarith

/-- Reciprocal bound `1 / m_k^(𝔮) < 1 / (2 ^ 𝔮 r - 1)` (`main.tex:901`), valid whenever
`1 < 2 ^ 𝔮 r`. -/
theorem inv_superpositionSize_lt {r k : ℕ} (hr : 2 ≤ r) (hk : k < r) {q : ℤ}
    (hq : minIncrement r ≤ q) (hqr : 1 < (2 : ℝ) ^ q * (r : ℝ)) :
    (superpositionSize (minRegisterSize r q) r k : ℝ)⁻¹ < ((2 : ℝ) ^ q * (r : ℝ) - 1)⁻¹ := by
  have hmu := abs_relativeOffset_lt hr hk hq
  have hmu_lt : |relativeOffset r k q| < ((2 : ℝ) ^ q * (r : ℝ))⁻¹ := hmu.1.trans hmu.2
  have h1pmu_pos : 0 < 1 + relativeOffset r k q := by
    have hgt : -((2 : ℝ) ^ q * (r : ℝ))⁻¹ < relativeOffset r k q := (abs_lt.mp hmu_lt).1
    have hinv_lt : ((2 : ℝ) ^ q * (r : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqr
    linarith
  have hmk := superpositionSize_eq_mul_one_add_relativeOffset (by omega : 0 < r) (k := k) q
  have h2m_gt : (2 : ℝ) ^ q * (r : ℝ) < (2 : ℝ) ^ (minRegisterSize r q) / (r : ℝ) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < r)]
    have hmq := zpow_mul_sq_lt_pow_minRegisterSize r q
    nlinarith
  have hmk_gt : (2 : ℝ) ^ q * (r : ℝ) - 1 < (superpositionSize (minRegisterSize r q) r k : ℝ) := by
    rw [hmk]
    have hgt : 1 - ((2 : ℝ) ^ q * (r : ℝ))⁻¹ < 1 + relativeOffset r k q := by
      linarith [(abs_lt.mp hmu_lt).1]
    have hqr_pos : (0 : ℝ) < (2 : ℝ) ^ q * (r : ℝ) := by positivity
    calc
      (2 : ℝ) ^ q * (r : ℝ) - 1 = ((2 : ℝ) ^ q * (r : ℝ)) * (1 - ((2 : ℝ) ^ q * (r : ℝ))⁻¹) := by
        field_simp [hqr_pos.ne']
      _ < ((2 : ℝ) ^ q * (r : ℝ)) * (1 + relativeOffset r k q) :=
        mul_lt_mul_of_pos_left hgt hqr_pos
      _ < ((2 : ℝ) ^ (minRegisterSize r q) / (r : ℝ)) * (1 + relativeOffset r k q) :=
        mul_lt_mul_of_pos_right h2m_gt h1pmu_pos
  exact inv_strictAnti₀ (by linarith) hmk_gt

/-- The endpoint contribution `(r / 2 ^ 𝔪_𝔮) (r_o⁻¹ - r⁻¹) ε_k(𝔮)` in `eq:genresult`. -/
noncomputable def endpointTerm (r k : ℕ) (q : ℤ) : ℝ :=
  ((r : ℝ) / (2 : ℝ) ^ (minRegisterSize r q)) *
    ((oddPart r : ℝ)⁻¹ - (r : ℝ)⁻¹) *
    endpointCorrection (minRegisterSize r q) r k q

/-- Helper: `|sin (x + n * π)| = |sin x|` for every natural number `n`. -/
private theorem abs_sin_add_nat_mul_pi (x : ℝ) (n : ℕ) :
    |Real.sin (x + (n : ℝ) * Real.pi)| = |Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, abs_neg, ih]

/-- Sharp upper bound on the endpoint correction term for `q ≥ 1`:
`|endpointTerm r k q| ≤ 8 / (r_o * r²)` (`O(1 / (r_o r²))`, uniformly in `q ≥ 1` and `k < r`). -/
theorem abs_endpointTerm_le {r k : ℕ} (hr : 2 ≤ r) (hk : k < r) {q : ℤ} (hq : 1 ≤ q) :
    |endpointTerm r k q| ≤ 8 / ((oddPart r : ℝ) * (r : ℝ) ^ 2) := by
  set m := minRegisterSize r q with hm_def
  have hq_min : minIncrement r ≤ q := by
    have h1 : (0 : ℤ) ≤ q := by omega
    have hmin_le0 : minIncrement r ≤ 0 := by
      rw [minIncrement_eq]
      have hlog : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
        calc
          (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
          _ ≤ Real.logb 2 (r : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hr)
      have hc : ⌈Real.logb 2 (r : ℝ)⌉ ≤ ⌊2 * Real.logb 2 (r : ℝ)⌋ := by
        have hlt : (⌈Real.logb 2 (r : ℝ)⌉ : ℝ) < Real.logb 2 (r : ℝ) + 1 := Int.ceil_lt_add_one _
        have hle : (⌈Real.logb 2 (r : ℝ)⌉ : ℝ) ≤ 2 * Real.logb 2 (r : ℝ) := by linarith
        exact Int.le_floor.mpr hle
      omega
    omega
  set a : ℕ := 2 ^ (q - 1).toNat with ha_def
  have ha_real : (a : ℝ) = (2 : ℝ) ^ (q - 1) := by
    have h2 : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (q - 1).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [ha_def, h2]
    norm_cast
  have hmu := abs_relativeOffset_lt hr hk hq_min
  have h2q_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
    have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hq
    simpa using this
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hmu_le : |relativeOffset r k q| ≤ (2 * (r : ℝ))⁻¹ := by
    have h1 : |relativeOffset r k q| < ((2 : ℝ) ^ q * (r : ℝ))⁻¹ := hmu.1.trans hmu.2
    have h2 : ((2 : ℝ) ^ q * (r : ℝ))⁻¹ ≤ (2 * (r : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    linarith
  have hmu_le_quarter : |relativeOffset r k q| ≤ 1 / 4 := by
    have : (2 * (r : ℝ))⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    linarith
  have h1pmu_lo : (3 : ℝ) / 4 ≤ 1 + relativeOffset r k q := by
    linarith [(abs_le.mp hmu_le_quarter).1]
  have h1pmu_hi : 1 + relativeOffset r k q ≤ (5 : ℝ) / 4 := by
    linarith [(abs_le.mp hmu_le_quarter).2]
  -- Evaluate `S_k(a)` using `eq:explicitS`.
  have hmq : (2 : ℝ) ^ q * (r : ℝ) ^ 2 < (2 : ℝ) ^ m := zpow_mul_sq_lt_pow_minRegisterSize r q
  have hθ_lt : (r : ℝ) * (a : ℝ) / (2 : ℝ) ^ m < 1 / 4 := by
    have ha2 : (a : ℝ) = (2 : ℝ) ^ q / 2 := by
      rw [ha_real, zpow_sub_one₀ (by norm_num)]; ring
    rw [ha2, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have hstep : (r : ℝ) * ((2 : ℝ) ^ q / 2) ≤ (2 : ℝ) ^ q * (r : ℝ) ^ 2 / 4 := by
      have h1 : (r : ℝ) / 2 ≤ (r : ℝ) ^ 2 / 4 := by nlinarith
      calc
        (r : ℝ) * ((2 : ℝ) ^ q / 2) = (2 : ℝ) ^ q * ((r : ℝ) / 2) := by ring
        _ ≤ (2 : ℝ) ^ q * ((r : ℝ) ^ 2 / 4) := mul_le_mul_of_nonneg_left h1 h2q_pos.le
        _ = (2 : ℝ) ^ q * (r : ℝ) ^ 2 / 4 := by ring
    linarith
  have hθ_nn : 0 ≤ (r : ℝ) * (a : ℝ) / (2 : ℝ) ^ m := by positivity
  have hnot : ∀ n : ℤ, n ≠ 0 → (r : ℝ) * (a : ℝ) / (2 : ℝ) ^ m ≠ (n : ℝ) := by
    intro n hn heq
    have habs : |(n : ℤ)| < 1 := by
      have : |(n : ℝ)| < 1 := by
        rw [← heq, abs_of_nonneg hθ_nn]; linarith
      exact_mod_cast this
    rw [abs_lt] at habs; omega
  have hSa := structureFactor_eq_normSinc_sq (m := m) (r := r) (k := k) hnot
  have hmk_arg :
      (superpositionSize m r k : ℝ) * (r : ℝ) * (a : ℝ) / (2 : ℝ) ^ m =
        (1 + relativeOffset r k q) * (a : ℝ) := by
    rw [superpositionSize_eq_mul_one_add_relativeOffset (by omega : 0 < r) (k := k) q, ← hm_def]
    have hrR : (r : ℝ) ≠ 0 := by positivity
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hrR, h2m]
  -- Numerator bound: `|normSinc ((1 + μ) * a)| ≤ |μ| / (1 + μ)`.
  have hnum_le : |normSinc ((1 + relativeOffset r k q) * (a : ℝ))| ≤
      |relativeOffset r k q| / (1 + relativeOffset r k q) := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have harg_ne : (1 + relativeOffset r k q) * (a : ℝ) ≠ 0 := by positivity
    rw [normSinc_of_ne_zero harg_ne, abs_div]
    have hsin_eq : |Real.sin (Real.pi * ((1 + relativeOffset r k q) * (a : ℝ)))| =
        |Real.sin (Real.pi * (relativeOffset r k q * (a : ℝ)))| := by
      have hsplit : Real.pi * ((1 + relativeOffset r k q) * (a : ℝ)) =
          Real.pi * (relativeOffset r k q * (a : ℝ)) + (a : ℝ) * Real.pi := by ring
      rw [hsplit, abs_sin_add_nat_mul_pi]
    rw [hsin_eq]
    have hsin_le : |Real.sin (Real.pi * (relativeOffset r k q * (a : ℝ)))| ≤
        Real.pi * |relativeOffset r k q| * (a : ℝ) := by
      calc
        |Real.sin (Real.pi * (relativeOffset r k q * (a : ℝ)))|
          ≤ |Real.pi * (relativeOffset r k q * (a : ℝ))| := Real.abs_sin_le_abs
        _ = Real.pi * |relativeOffset r k q| * (a : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos ha_pos, mul_assoc]
    have hden_eq : |Real.pi * ((1 + relativeOffset r k q) * (a : ℝ))| =
        Real.pi * (1 + relativeOffset r k q) * (a : ℝ) := by
      rw [abs_of_pos (by positivity), mul_assoc]
    rw [hden_eq]
    calc
      |Real.sin (Real.pi * (relativeOffset r k q * (a : ℝ)))| /
          (Real.pi * (1 + relativeOffset r k q) * (a : ℝ))
        ≤ (Real.pi * |relativeOffset r k q| * (a : ℝ)) /
            (Real.pi * (1 + relativeOffset r k q) * (a : ℝ)) :=
          div_le_div_of_nonneg_right hsin_le (by positivity)
      _ = |relativeOffset r k q| / (1 + relativeOffset r k q) := by
          field_simp [Real.pi_ne_zero, ha_pos.ne']
  -- Denominator lower bound: `normSinc (r * a / 2^m) ≥ 1 / 2`.
  have hden_ge : (1 : ℝ) / 2 ≤ normSinc ((r : ℝ) * (a : ℝ) / (2 : ℝ) ^ m) := by
    have h1 := one_sub_sq_div_six_le_sinc (Real.pi * ((r : ℝ) * (a : ℝ) / (2 : ℝ) ^ m))
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hsq : (Real.pi * ((r : ℝ) * (a : ℝ) / (2 : ℝ) ^ m)) ^ 2 ≤ 1 := by
      have : Real.pi * ((r : ℝ) * (a : ℝ) / (2 : ℝ) ^ m) ≤ 1 := by nlinarith
      nlinarith [mul_nonneg Real.pi_pos.le hθ_nn]
    rw [normSinc_eq]
    linarith
  -- Combine into `((r / 2^m) * S_k(a)) ≤ 4 / r^2`.
  have hterm_S : ((r : ℝ) / (2 : ℝ) ^ m) * structureFactor m r k (a : ℝ) ≤ 4 / (r : ℝ) ^ 2 := by
    rw [hSa, hmk_arg, structureFactor_zero,
      superpositionSize_eq_mul_one_add_relativeOffset (by omega : 0 < r) (k := k) q]
    have hcancel : ((r : ℝ) / (2 : ℝ) ^ m) * (((2 : ℝ) ^ m / (r : ℝ)) *
        (1 + relativeOffset r k q)) = 1 + relativeOffset r k q := by
      have hrR : (r : ℝ) ≠ 0 := by positivity
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hrR, h2m]
    rw [← mul_assoc, hcancel, div_pow]
    have hnum_sq : normSinc ((1 + relativeOffset r k q) * (a : ℝ)) ^ 2 ≤
        (|relativeOffset r k q| / (1 + relativeOffset r k q)) ^ 2 := by
      rw [← sq_abs (normSinc _)]
      exact pow_le_pow_left₀ (abs_nonneg _) hnum_le 2
    have hden_sq : (1 / 4 : ℝ) ≤ normSinc ((r : ℝ) * (a : ℝ) / (2 : ℝ) ^ m) ^ 2 := by nlinarith
    have hratio : normSinc ((1 + relativeOffset r k q) * (a : ℝ)) ^ 2 /
        normSinc ((r : ℝ) * (a : ℝ) / (2 : ℝ) ^ m) ^ 2 ≤
        4 * (|relativeOffset r k q| / (1 + relativeOffset r k q)) ^ 2 := by
      calc
        normSinc ((1 + relativeOffset r k q) * (a : ℝ)) ^ 2 /
            normSinc ((r : ℝ) * (a : ℝ) / (2 : ℝ) ^ m) ^ 2
          ≤ (|relativeOffset r k q| / (1 + relativeOffset r k q)) ^ 2 / (1 / 4) :=
            div_le_div₀ (by positivity) hnum_sq (by norm_num) hden_sq
        _ = 4 * (|relativeOffset r k q| / (1 + relativeOffset r k q)) ^ 2 := by ring
    have hmu_sq : |relativeOffset r k q| ^ 2 ≤ 1 / (4 * (r : ℝ) ^ 2) := by
      calc
        |relativeOffset r k q| ^ 2 ≤ ((2 * (r : ℝ))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hmu_le 2
        _ = 1 / (4 * (r : ℝ) ^ 2) := by rw [inv_pow, mul_pow]; ring
    calc
      (1 + relativeOffset r k q) *
          (normSinc ((1 + relativeOffset r k q) * (a : ℝ)) ^ 2 /
            normSinc ((r : ℝ) * (a : ℝ) / (2 : ℝ) ^ m) ^ 2)
        ≤ (1 + relativeOffset r k q) *
            (4 * (|relativeOffset r k q| / (1 + relativeOffset r k q)) ^ 2) :=
          mul_le_mul_of_nonneg_left hratio (by linarith)
      _ = 4 * |relativeOffset r k q| ^ 2 / (1 + relativeOffset r k q) := by
          field_simp [(by linarith : 1 + relativeOffset r k q ≠ 0)]
      _ ≤ 4 * (1 / (4 * (r : ℝ) ^ 2)) / (3 / 4) := by
          exact div_le_div₀ (by positivity) (by linarith) (by norm_num) h1pmu_lo
      _ = (4 / 3) / (r : ℝ) ^ 2 := by ring
      _ ≤ 4 / (r : ℝ) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  -- Assemble `endpointTerm`: `ε_k(q) = 2 * S_k(a)` and `0 ≤ r_o⁻¹ - r⁻¹ ≤ r_o⁻¹`.
  unfold endpointTerm
  rw [endpointCorrection_eq]
  have hq0 : 0 < q := by omega
  simp only [hq0, ↓reduceIte, structureFactor_neg, ← ha_real]
  have hdiff_nn : 0 ≤ (oddPart r : ℝ)⁻¹ - (r : ℝ)⁻¹ := by
    have hle : oddPart r ≤ r := Nat.le_of_dvd (by omega) (oddPart_dvd r)
    have hinv : (r : ℝ)⁻¹ ≤ (oddPart r : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast oddPart_pos (by omega : 0 < r)) (by exact_mod_cast hle)
    linarith
  have hdiff_le : (oddPart r : ℝ)⁻¹ - (r : ℝ)⁻¹ ≤ (oddPart r : ℝ)⁻¹ := by
    have : (0 : ℝ) ≤ (r : ℝ)⁻¹ := by positivity
    linarith
  have hterm_nn : 0 ≤ (r : ℝ) / (2 : ℝ) ^ m * ((oddPart r : ℝ)⁻¹ - (r : ℝ)⁻¹) *
      (structureFactor m r k (a : ℝ) + structureFactor m r k (a : ℝ)) :=
    mul_nonneg (mul_nonneg (by positivity) hdiff_nn)
      (add_nonneg (structureFactor_nonneg _ _ _ _) (structureFactor_nonneg _ _ _ _))
  rw [abs_of_nonneg hterm_nn]
  calc
    (r : ℝ) / (2 : ℝ) ^ m * ((oddPart r : ℝ)⁻¹ - (r : ℝ)⁻¹) *
        (structureFactor m r k (a : ℝ) + structureFactor m r k (a : ℝ))
      = 2 * ((oddPart r : ℝ)⁻¹ - (r : ℝ)⁻¹) *
          (((r : ℝ) / (2 : ℝ) ^ m) * structureFactor m r k (a : ℝ)) := by ring
    _ ≤ 2 * (oddPart r : ℝ)⁻¹ * (4 / (r : ℝ) ^ 2) := by
        have hSnn : 0 ≤ ((r : ℝ) / (2 : ℝ) ^ m) * structureFactor m r k (a : ℝ) :=
          mul_nonneg (by positivity) (structureFactor_nonneg _ _ _ _)
        exact mul_le_mul (by linarith) hterm_S hSnn (by positivity)
    _ = 8 / ((oddPart r : ℝ) * (r : ℝ) ^ 2) := by ring

/-- Concrete counterexample sequence (`r_n = 3 * 2 ^ n`, `k = 0`, `q = 1`) showing that
`endpointTerm` decays as `Θ(1 / r²)` rather than `O(1 / r³)` when `r_o = 3` is fixed
(`main.tex:411-413`). -/
theorem endpointTerm_three_mul_two_pow_ge {n : ℕ} (hn : 1 ≤ n) :
    1 / (4000 * ((3 * 2 ^ n : ℕ) : ℝ) ^ 2) ≤ endpointTerm (3 * 2 ^ n) 0 1 := by
  set r := 3 * 2 ^ n with hr_def
  have hr2 : 2 ≤ r := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hr_pos : 0 < r := by omega
  have h2pow_sq : (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ n) ^ 2 := by
    rw [mul_comm 2 n, pow_mul]
  -- Step 1: `minRegisterSize (3 * 2^n) 1 = 2 * n + 5`.
  have hmq : minRegisterSize r 1 = 2 * n + 5 := by
    rw [minRegisterSize_eq_iff r 1 (by omega)]
    constructor
    · have h1 : (2 : ℝ) ^ (1 : ℤ) * (r : ℝ) ^ 2 = 18 * ((2 : ℝ) ^ n) ^ 2 := by
        simp only [hr_def, zpow_one]; push_cast; ring
      have h2 : (2 : ℝ) ^ (2 * n + 5) = 32 * ((2 : ℝ) ^ n) ^ 2 := by
        rw [pow_add, h2pow_sq]; norm_num; ring
      rw [h1, h2]
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 := by positivity
      linarith
    · right
      have hsub : 2 * n + 5 - 1 = 2 * n + 4 := by omega
      rw [hsub]
      have h1 : (2 : ℝ) ^ (1 : ℤ) * (r : ℝ) ^ 2 = 18 * ((2 : ℝ) ^ n) ^ 2 := by
        simp only [hr_def, zpow_one]; push_cast; ring
      have h2 : (2 : ℝ) ^ (2 * n + 4) = 16 * ((2 : ℝ) ^ n) ^ 2 := by
        rw [pow_add, h2pow_sq]; norm_num; ring
      rw [h1, h2]
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 := by positivity
      linarith
  -- Step 2: `oddPart (3 * 2^n) = 3`.
  have hro : oddPart r = 3 := by
    rw [hr_def, mul_comm, oddPart_two_pow_mul, oddPart_eq]
    have hfac : (3 : ℕ).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    simp [hfac]
  -- Step 3: `m_0 - 2^m / r ≥ 1 / 3`, hence `μ ≥ 3 / (32 * r)`.
  have hrem_pos : 0 < 2 ^ (2 * n + 5) % r := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    have hdvd3 : 3 ∣ 2 ^ (2 * n + 5) := by
      have hdvd_r : r ∣ 2 ^ (2 * n + 5) := Nat.dvd_of_mod_eq_zero h
      exact dvd_trans ⟨2 ^ n, hr_def⟩ hdvd_r
    have hcop : Nat.Coprime 3 (2 ^ (2 * n + 5)) := (by decide : Nat.Coprime 3 2).pow_right _
    have : 3 ∣ 1 := by
      have := Nat.dvd_gcd dvd_rfl hdvd3
      rwa [hcop.gcd_eq_one] at this
    omega
  have hrem_le : 2 ^ (2 * n + 5) % r ≤ 2 * 2 ^ n := by
    have hmod_mul : 2 ^ (2 * n + 5) % (3 * 2 ^ n) = (2 ^ (n + 5) % 3) * 2 ^ n := by
      have hpow : 2 ^ (2 * n + 5) = 2 ^ (n + 5) * 2 ^ n := by rw [← pow_add]; congr 1; omega
      rw [hpow, Nat.mul_mod_mul_right]
    have hlt3 : 2 ^ (n + 5) % 3 ≤ 2 := by omega
    rw [hr_def, hmod_mul]
    exact Nat.mul_le_mul_right (2 ^ n) hlt3
  have hdiff_ge : (1 : ℝ) / 3 ≤ (superpositionSize (2 * n + 5) r 0 : ℝ) -
      (2 : ℝ) ^ (2 * n + 5) / (r : ℝ) := by
    have hm_ge : r ≤ 2 ^ (2 * n + 5) := by
      have h1 : (2 : ℝ) ^ (1 : ℤ) * (r : ℝ) ^ 2 < (2 : ℝ) ^ (2 * n + 5) := by
        rw [← hmq]; exact zpow_mul_sq_lt_pow_minRegisterSize r 1
      rw [zpow_one] at h1
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      have : (r : ℝ) ≤ (2 : ℝ) ^ (2 * n + 5) := by nlinarith
      exact_mod_cast this
    rw [superpositionSize_sub_div_eq hr_pos hr_pos hm_ge]
    have hfl : ⌊((r - 1 - 0 + 2 ^ (2 * n + 5) % r : ℕ) : ℝ) / (r : ℝ)⌋ = 1 := by
      rw [Int.floor_eq_iff]
      have hr_R : (0 : ℝ) < r := by positivity
      have hrem_lt : 2 ^ (2 * n + 5) % r < r := Nat.mod_lt _ hr_pos
      constructor
      · rw [Int.cast_one, one_le_div hr_R]
        exact_mod_cast (by omega : r ≤ r - 1 - 0 + 2 ^ (2 * n + 5) % r)
      · rw [Int.cast_one, div_lt_iff₀ hr_R]
        exact_mod_cast (by omega : r - 1 - 0 + 2 ^ (2 * n + 5) % r < 2 * r)
    rw [hfl, Int.cast_one]
    have hleR : ((2 ^ (2 * n + 5) % r : ℕ) : ℝ) / (r : ℝ) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < r) (by norm_num)]
      have hle' : ((2 ^ (2 * n + 5) % r : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ n := by exact_mod_cast hrem_le
      have hrR : (r : ℝ) = 3 * (2 : ℝ) ^ n := by simp [hr_def]
      linarith
    linarith
  have hmu_ge : 3 / (32 * (r : ℝ)) ≤ relativeOffset r 0 1 := by
    unfold relativeOffset
    rw [hmq]
    have hr_R : (0 : ℝ) < r := by positivity
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n + 5) := by positivity
    have heq : (r : ℝ) * (superpositionSize (2 * n + 5) r 0 : ℝ) / (2 : ℝ) ^ (2 * n + 5) - 1 =
        ((r : ℝ) / (2 : ℝ) ^ (2 * n + 5)) *
          ((superpositionSize (2 * n + 5) r 0 : ℝ) - (2 : ℝ) ^ (2 * n + 5) / (r : ℝ)) := by
      field_simp [hr_R.ne', h2m_pos.ne']
    rw [heq]
    have hratio : (r : ℝ) / (2 : ℝ) ^ (2 * n + 5) = 9 / (32 * (r : ℝ)) := by
      have h1 : (2 : ℝ) ^ (2 * n + 5) = 32 * ((2 : ℝ) ^ n) ^ 2 := by
        rw [pow_add, h2pow_sq]; norm_num; ring
      have h2 : (r : ℝ) = 3 * (2 : ℝ) ^ n := by simp [hr_def]
      rw [h1, h2]
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2n]
      ring
    rw [hratio]
    calc
      3 / (32 * (r : ℝ)) = 9 / (32 * (r : ℝ)) * (1 / 3) := by ring
      _ ≤ 9 / (32 * (r : ℝ)) *
            ((superpositionSize (2 * n + 5) r 0 : ℝ) - (2 : ℝ) ^ (2 * n + 5) / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
  have hmu_le_quarter : relativeOffset r 0 1 ≤ 1 / 4 := by
    have hq_min : minIncrement r ≤ 1 := by
      rw [minIncrement_eq]
      have hlog : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
        calc
          (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
          _ ≤ Real.logb 2 (r : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hr2)
      have hc : ⌈Real.logb 2 (r : ℝ)⌉ ≤ ⌊2 * Real.logb 2 (r : ℝ)⌋ :=
        Int.le_floor.mpr (by linarith [Int.ceil_lt_add_one (Real.logb 2 (r : ℝ))])
      omega
    have hmu := abs_relativeOffset_lt hr2 hr_pos hq_min
    have hlt := hmu.1.trans hmu.2
    have hle : ((2 : ℝ) ^ (1 : ℤ) * (r : ℝ))⁻¹ ≤ 1 / 4 := by
      rw [zpow_one, inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith
    linarith [(abs_lt.mp hlt).2]
  have hmu_pos : 0 < relativeOffset r 0 1 := lt_of_lt_of_le (by positivity) hmu_ge
  -- Step 4: Lower bound `S_0(1)` via `eq:explicitS` and `|sin(π μ)| ≥ 2 μ` for `0 < μ ≤ 1/4`.
  have hnot : ∀ z : ℤ, z ≠ 0 → (r : ℝ) * (1 : ℝ) / (2 : ℝ) ^ (2 * n + 5) ≠ (z : ℝ) := by
    intro z hz heq
    have hlt : (r : ℝ) * 1 / (2 : ℝ) ^ (2 * n + 5) < 1 := by
      rw [mul_one, div_lt_one (by positivity)]
      have : (2 : ℝ) ^ (1 : ℤ) * (r : ℝ) ^ 2 < (2 : ℝ) ^ (2 * n + 5) := by
        rw [← hmq]; exact zpow_mul_sq_lt_pow_minRegisterSize r 1
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      nlinarith
    have hnn : 0 ≤ (r : ℝ) * 1 / (2 : ℝ) ^ (2 * n + 5) := by positivity
    have hZ : |(z : ℤ)| < 1 := by
      have : |(z : ℝ)| < 1 := by rw [← heq, abs_of_nonneg hnn]; exact hlt
      exact_mod_cast this
    rw [abs_lt] at hZ; omega
  have hS1 := structureFactor_eq_normSinc_sq (m := 2 * n + 5) (r := r) (k := 0) (x := 1) hnot
  have hmk_arg : (superpositionSize (2 * n + 5) r 0 : ℝ) * (r : ℝ) * 1 / (2 : ℝ) ^ (2 * n + 5) =
      1 + relativeOffset r 0 1 := by
    have := superpositionSize_eq_mul_one_add_relativeOffset hr_pos (k := 0) 1
    rw [hmq] at this
    rw [this]
    have hrR : (r : ℝ) ≠ 0 := by positivity
    have h2m : (2 : ℝ) ^ (2 * n + 5) ≠ 0 := by positivity
    field_simp [hrR, h2m]
  have hnormSinc_ge : (2 / (Real.pi * (5 / 4))) * relativeOffset r 0 1 ≤
      |normSinc (1 + relativeOffset r 0 1)| := by
    have harg_ne : 1 + relativeOffset r 0 1 ≠ 0 := by linarith
    rw [normSinc_of_ne_zero harg_ne, abs_div]
    have hsin_eq : |Real.sin (Real.pi * (1 + relativeOffset r 0 1))| =
        |Real.sin (Real.pi * relativeOffset r 0 1)| := by
      rw [show Real.pi * (1 + relativeOffset r 0 1) =
          Real.pi * relativeOffset r 0 1 + Real.pi by ring, Real.sin_add_pi, abs_neg]
    rw [hsin_eq]
    have hsin_ge : 2 * relativeOffset r 0 1 ≤ Real.sin (Real.pi * relativeOffset r 0 1) := by
      have hle_half : Real.pi * relativeOffset r 0 1 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have h1 := Real.mul_le_sin (by positivity) hle_half
      have heq : 2 / Real.pi * (Real.pi * relativeOffset r 0 1) = 2 * relativeOffset r 0 1 := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hsin_abs : 2 * relativeOffset r 0 1 ≤ |Real.sin (Real.pi * relativeOffset r 0 1)| :=
      hsin_ge.trans (le_abs_self _)
    have hden_le : |Real.pi * (1 + relativeOffset r 0 1)| ≤ Real.pi * (5 / 4) := by
      rw [abs_of_pos (by positivity)]
      nlinarith [Real.pi_pos]
    calc
      (2 / (Real.pi * (5 / 4))) * relativeOffset r 0 1
        = (2 * relativeOffset r 0 1) / (Real.pi * (5 / 4)) := by ring
      _ ≤ |Real.sin (Real.pi * relativeOffset r 0 1)| / |Real.pi * (1 + relativeOffset r 0 1)| :=
        div_le_div₀ (by positivity) hsin_abs (abs_pos.mpr (by positivity)) hden_le
  -- Also `|normSinc (r * 1 / 2^m)| ≤ 1`, so dividing by its square only increases the ratio.
  have hS1_ge : ((r : ℝ) / (2 : ℝ) ^ (2 * n + 5)) * structureFactor (2 * n + 5) r 0 1 ≥
      (1 / 10) * relativeOffset r 0 1 ^ 2 := by
    rw [hS1, hmk_arg, structureFactor_zero]
    have hmk_eq := superpositionSize_eq_mul_one_add_relativeOffset hr_pos (k := 0) 1
    rw [hmq] at hmk_eq
    rw [hmk_eq]
    have hcancel : ((r : ℝ) / (2 : ℝ) ^ (2 * n + 5)) * (((2 : ℝ) ^ (2 * n + 5) / (r : ℝ)) *
        (1 + relativeOffset r 0 1)) = 1 + relativeOffset r 0 1 := by
      have hrR : (r : ℝ) ≠ 0 := by positivity
      have h2m : (2 : ℝ) ^ (2 * n + 5) ≠ 0 := by positivity
      field_simp [hrR, h2m]
    rw [← mul_assoc, hcancel, div_pow]
    have hden_le1 : normSinc ((r : ℝ) * 1 / (2 : ℝ) ^ (2 * n + 5)) ^ 2 ≤ 1 := normSinc_sq_le_one _
    have hden_pos : 0 < normSinc ((r : ℝ) * 1 / (2 : ℝ) ^ (2 * n + 5)) ^ 2 := by
      have hlt1 : |(r : ℝ) * 1 / (2 : ℝ) ^ (2 * n + 5)| < 1 := by
        rw [abs_of_nonneg (by positivity), mul_one, div_lt_one (by positivity)]
        have : (2 : ℝ) ^ (1 : ℤ) * (r : ℝ) ^ 2 < (2 : ℝ) ^ (2 * n + 5) := by
          rw [← hmq]; exact zpow_mul_sq_lt_pow_minRegisterSize r 1
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        nlinarith
      exact sq_pos_of_pos (normSinc_pos hlt1)
    have hnum_ge : (1 / 10) * relativeOffset r 0 1 ^ 2 ≤
        normSinc (1 + relativeOffset r 0 1) ^ 2 := by
      rw [← sq_abs (normSinc _)]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hc : (1 / 3 : ℝ) ≤ 2 / (Real.pi * (5 / 4)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have h1 : (1 / 3) * relativeOffset r 0 1 ≤ |normSinc (1 + relativeOffset r 0 1)| := by
        nlinarith
      have h2 : ((1 / 3) * relativeOffset r 0 1) ^ 2 ≤ |normSinc (1 + relativeOffset r 0 1)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      nlinarith
    have hquot : normSinc (1 + relativeOffset r 0 1) ^ 2 ≤
        normSinc (1 + relativeOffset r 0 1) ^ 2 /
          normSinc ((r : ℝ) * 1 / (2 : ℝ) ^ (2 * n + 5)) ^ 2 := by
      rw [le_div_iff₀ hden_pos]
      nlinarith [sq_nonneg (normSinc (1 + relativeOffset r 0 1))]
    nlinarith
  -- Step 5: Assemble `endpointTerm (3 * 2^n) 0 1`.
  unfold endpointTerm
  rw [endpointCorrection_eq, hmq, hro]
  have h1gt0 : (0 : ℤ) < 1 := by norm_num
  simp only [h1gt0, ↓reduceIte, sub_self, zpow_zero, structureFactor_neg]
  have hr6 : (6 : ℝ) ≤ (r : ℝ) := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have : 6 ≤ r := by omega
    exact_mod_cast this
  have hdiff_ge' : (1 / 6 : ℝ) ≤ ((3 : ℕ) : ℝ)⁻¹ - (r : ℝ)⁻¹ := by
    have : (r : ℝ)⁻¹ ≤ (6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hr6
    norm_num at this ⊢
    linarith
  have hmu_sq_ge : (9 / 1024) / (r : ℝ) ^ 2 ≤ relativeOffset r 0 1 ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hmu_ge 2
    calc
      (9 / 1024) / (r : ℝ) ^ 2 = (3 / (32 * (r : ℝ))) ^ 2 := by ring
      _ ≤ relativeOffset r 0 1 ^ 2 := h
  calc
    1 / (4000 * (r : ℝ) ^ 2)
      ≤ 2 * (1 / 6) * ((1 / 10) * ((9 / 1024) / (r : ℝ) ^ 2)) := by
        have hpos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
        have : (1 / 4000 : ℝ) ≤ 2 * (1 / 6) * ((1 / 10) * (9 / 1024)) := by norm_num
        have := div_le_div_of_nonneg_right this hpos.le
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    _ ≤ 2 * (((3 : ℕ) : ℝ)⁻¹ - (r : ℝ)⁻¹) *
          (((r : ℝ) / (2 : ℝ) ^ (2 * n + 5)) * structureFactor (2 * n + 5) r 0 1) := by
        have hSnn : (1 / 10) * ((9 / 1024) / (r : ℝ) ^ 2) ≤
            ((r : ℝ) / (2 : ℝ) ^ (2 * n + 5)) * structureFactor (2 * n + 5) r 0 1 := by
          linarith
        exact mul_le_mul (by linarith) hSnn (by positivity) (by linarith)
    _ = (r : ℝ) / (2 : ℝ) ^ (2 * n + 5) * (((3 : ℕ) : ℝ)⁻¹ - (r : ℝ)⁻¹) *
          (structureFactor (2 * n + 5) r 0 1 + structureFactor (2 * n + 5) r 0 1) := by ring

/-- Disproof of a uniform `O(1 / r³)` bound on the endpoint correction term over all `r ≥ 2`
(`main.tex:411-413`). -/
theorem not_endpointTerm_uniform_inv_cube :
    ¬ ∃ C : ℝ, ∀ r ≥ 2, ∀ k < r, |endpointTerm r k 1| ≤ C / (r : ℝ) ^ 3 := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (4000 * max C 1)
  set m := max n 1
  have hm1 : 1 ≤ m := le_max_right n 1
  have hr_ge : 2 ≤ 3 * 2 ^ m := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    omega
  have hr_gt : 4000 * max C 1 < ((3 * 2 ^ m : ℕ) : ℝ) := by
    have hlt : n < 3 * 2 ^ m := by
      have : n ≤ m := le_max_left n 1
      have : m < 2 ^ m := Nat.lt_two_pow_self
      omega
    exact hn.trans (by exact_mod_cast hlt)
  have hlo := endpointTerm_three_mul_two_pow_ge hm1
  have hhi := hC (3 * 2 ^ m) hr_ge 0 (by omega)
  have habs : endpointTerm (3 * 2 ^ m) 0 1 ≤ |endpointTerm (3 * 2 ^ m) 0 1| := le_abs_self _
  have hr_pos : (0 : ℝ) < ((3 * 2 ^ m : ℕ) : ℝ) := by positivity
  have hcomb : 1 / (4000 * ((3 * 2 ^ m : ℕ) : ℝ) ^ 2) ≤ C / ((3 * 2 ^ m : ℕ) : ℝ) ^ 3 :=
    hlo.trans (habs.trans hhi)
  have hmul : ((3 * 2 ^ m : ℕ) : ℝ) ≤ 4000 * C := by
    have h1 : ((3 * 2 ^ m : ℕ) : ℝ) ^ 3 / (4000 * ((3 * 2 ^ m : ℕ) : ℝ) ^ 2) ≤
        ((3 * 2 ^ m : ℕ) : ℝ) ^ 3 * (C / ((3 * 2 ^ m : ℕ) : ℝ) ^ 3) := by
      have := mul_le_mul_of_nonneg_left hcomb
        (by positivity : (0 : ℝ) ≤ ((3 * 2 ^ m : ℕ) : ℝ) ^ 3)
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    have hL : ((3 * 2 ^ m : ℕ) : ℝ) ^ 3 / (4000 * ((3 * 2 ^ m : ℕ) : ℝ) ^ 2) =
        ((3 * 2 ^ m : ℕ) : ℝ) / 4000 := by field_simp [hr_pos.ne']
    have hR : ((3 * 2 ^ m : ℕ) : ℝ) ^ 3 * (C / ((3 * 2 ^ m : ℕ) : ℝ) ^ 3) = C := by
      field_simp [hr_pos.ne']
    rw [hL, hR] at h1
    linarith
  have hC_le : C ≤ max C 1 := le_max_left C 1
  linarith

/-- Pointwise large-`r` approximation of `(r / 2^m) * S_k(x)` by `normSinc x ^ 2`. -/
private theorem abs_scaled_structureFactor_sub_normSinc_sq_le {r k : ℕ} {q : ℤ} {x : ℝ}
    (hr4 : 4 ≤ r) (hk : k < r) (hq_min : minIncrement r ≤ q)
    (hKr : 4 ≤ (2 : ℝ) ^ q * (r : ℝ)) (hx_le : |x| ≤ (2 : ℝ) ^ q / 2) :
    |((r : ℝ) / (2 : ℝ) ^ (minRegisterSize r q)) *
        structureFactor (minRegisterSize r q) r k x - normSinc x ^ 2| ≤
      (8 + ((2 : ℝ) ^ q)⁻¹ + Real.pi / 2) / (r : ℝ) := by
  set m := minRegisterSize r q with hm_def
  set K : ℝ := (2 : ℝ) ^ q
  have hK_pos : 0 < K := by positivity
  have hr2 : 2 ≤ r := by omega
  have hr_pos : 0 < r := by omega
  have hr_R : (0 : ℝ) < r := by positivity
  have hr4R : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hmq : K * (r : ℝ) ^ 2 < (2 : ℝ) ^ m := zpow_mul_sq_lt_pow_minRegisterSize r q
  have hmu := abs_relativeOffset_lt hr2 hk hq_min
  have hmu_lt : |relativeOffset r k q| < (K * (r : ℝ))⁻¹ := hmu.1.trans hmu.2
  have hmu_le_quarter : |relativeOffset r k q| ≤ 1 / 4 := by
    have : (K * (r : ℝ))⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]; linarith
    linarith
  have h1pmu_nn : 0 ≤ 1 + relativeOffset r k q := by linarith [(abs_le.mp hmu_le_quarter).1]
  have h1pmu_hi : 1 + relativeOffset r k q ≤ 5 / 4 := by linarith [(abs_le.mp hmu_le_quarter).2]
  have hθ_le : |(r : ℝ) * x / (2 : ℝ) ^ m| ≤ (2 * (r : ℝ))⁻¹ := by
    rw [abs_div, abs_mul, abs_of_pos hr_R, abs_of_pos h2m_pos, div_le_iff₀ h2m_pos]
    have h1 : (r : ℝ) * |x| ≤ (r : ℝ) * (K / 2) := mul_le_mul_of_nonneg_left hx_le hr_R.le
    have h2 : (r : ℝ) * (K / 2) < (2 * (r : ℝ))⁻¹ * (2 : ℝ) ^ m := by
      rw [inv_mul_eq_div, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
      nlinarith
    linarith
  have hinv_le : (2 * (r : ℝ))⁻¹ ≤ 1 / 8 := by
    rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]; linarith
  have hθ_lt1 : |(r : ℝ) * x / (2 : ℝ) ^ m| < 1 := by linarith
  have hnot : ∀ n : ℤ, n ≠ 0 → (r : ℝ) * x / (2 : ℝ) ^ m ≠ (n : ℝ) := by
    intro n hn heq
    have hZ : |(n : ℤ)| < 1 := by exact_mod_cast (heq ▸ hθ_lt1)
    rw [abs_lt] at hZ; omega
  have hS := structureFactor_eq_normSinc_sq (m := m) (r := r) (k := k) (x := x) hnot
  have hmk_arg : (superpositionSize m r k : ℝ) * (r : ℝ) * x / (2 : ℝ) ^ m =
      (1 + relativeOffset r k q) * x := by
    rw [superpositionSize_eq_mul_one_add_relativeOffset hr_pos (k := k) q, ← hm_def]
    field_simp [hr_R.ne', h2m_pos.ne']
  rw [hS, hmk_arg, structureFactor_zero,
    superpositionSize_eq_mul_one_add_relativeOffset hr_pos (k := k) q, ← hm_def]
  have hcancel : ((r : ℝ) / (2 : ℝ) ^ m) * (((2 : ℝ) ^ m / (r : ℝ)) *
      (1 + relativeOffset r k q)) = 1 + relativeOffset r k q := by
    field_simp [hr_R.ne', h2m_pos.ne']
  rw [← mul_assoc, hcancel, div_pow]
  set A := normSinc ((1 + relativeOffset r k q) * x) ^ 2
  set B := normSinc ((r : ℝ) * x / (2 : ℝ) ^ m) ^ 2
  set C0 := normSinc x ^ 2
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hinv_sq : ((2 * (r : ℝ))⁻¹) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hinv_le 2
  have hB_lo : 1 - Real.pi ^ 2 / 3 * ((2 * (r : ℝ))⁻¹) ^ 2 ≤ B := by
    have h1 := one_sub_sq_div_six_le_sinc (Real.pi * ((r : ℝ) * x / (2 : ℝ) ^ m))
    have hsq : ((r : ℝ) * x / (2 : ℝ) ^ m) ^ 2 ≤ ((2 * (r : ℝ))⁻¹) ^ 2 := by
      rw [← sq_abs ((r : ℝ) * x / (2 : ℝ) ^ m)]
      exact pow_le_pow_left₀ (abs_nonneg _) hθ_le 2
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
    have hlo_nn : 0 ≤ 1 - Real.pi ^ 2 / 6 * ((2 * (r : ℝ))⁻¹) ^ 2 := by nlinarith
    have h1' : 1 - Real.pi ^ 2 / 6 * ((2 * (r : ℝ))⁻¹) ^ 2 ≤
        normSinc ((r : ℝ) * x / (2 : ℝ) ^ m) := by
      rw [normSinc_eq]
      have hsq' : (Real.pi * ((r : ℝ) * x / (2 : ℝ) ^ m)) ^ 2 ≤
          Real.pi ^ 2 * ((2 * (r : ℝ))⁻¹) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
    have h2 := pow_le_pow_left₀ hlo_nn h1' 2
    nlinarith [sq_nonneg (Real.pi ^ 2 / 6 * ((2 * (r : ℝ))⁻¹) ^ 2)]
  have hB_ge_half : (1 / 2 : ℝ) ≤ B := by
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
    nlinarith
  have hB_le1 : B ≤ 1 := normSinc_sq_le_one _
  have hA_le1 : A ≤ 1 := normSinc_sq_le_one _
  have hA_nn : 0 ≤ A := sq_nonneg _
  have hsplit : (1 + relativeOffset r k q) * (A / B) - C0 =
      (1 + relativeOffset r k q) * A * (B⁻¹ - 1) + relativeOffset r k q * A + (A - C0) := by
    ring
  rw [hsplit]
  have hpart1 : |(1 + relativeOffset r k q) * A * (B⁻¹ - 1)| ≤ 8 / (r : ℝ) := by
    have hBinv : 0 ≤ B⁻¹ - 1 := by
      have : 1 ≤ B⁻¹ := (one_le_inv₀ (by linarith)).mpr hB_le1
      linarith
    have hBinv_le : B⁻¹ - 1 ≤ (1 - B) / B := by
      have hBne : B ≠ 0 := by linarith
      rw [show B⁻¹ - 1 = (1 - B) / B by field_simp [hBne]]
    have h1mB : 1 - B ≤ 2 / (r : ℝ) := by
      have h1 : Real.pi ^ 2 / 3 * ((2 * (r : ℝ))⁻¹) ^ 2 = Real.pi ^ 2 / (12 * (r : ℝ) ^ 2) := by
        rw [inv_pow, mul_pow]; ring
      have h2 : Real.pi ^ 2 / (12 * (r : ℝ) ^ 2) ≤ 2 / (r : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hr_R]
        have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith only [hpi, Real.pi_pos]
        nlinarith only [hpi2, hr4R]
      linarith
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg h1pmu_nn hA_nn) hBinv)]
    calc
      (1 + relativeOffset r k q) * A * (B⁻¹ - 1)
        ≤ (5 / 4) * 1 * ((2 / (r : ℝ)) / (1 / 2)) := by
          have hdiv : B⁻¹ - 1 ≤ (2 / (r : ℝ)) / (1 / 2) :=
            hBinv_le.trans (div_le_div₀ (by positivity) h1mB (by norm_num) hB_ge_half)
          have h12 : (1 + relativeOffset r k q) * A ≤ (5 / 4) * 1 :=
            mul_le_mul h1pmu_hi hA_le1 hA_nn (by norm_num)
          exact mul_le_mul h12 hdiv hBinv (by norm_num)
      _ = 5 / (r : ℝ) := by ring
      _ ≤ 8 / (r : ℝ) := div_le_div_of_nonneg_right (by norm_num) hr_R.le
  have hKr_inv_nn : 0 ≤ (K * (r : ℝ))⁻¹ := le_of_lt (inv_pos.mpr (mul_pos hK_pos hr_R))
  have hpart2 : |relativeOffset r k q * A| ≤ K⁻¹ / (r : ℝ) := by
    rw [abs_mul, abs_of_nonneg hA_nn]
    calc
      |relativeOffset r k q| * A ≤ (K * (r : ℝ))⁻¹ * 1 :=
        mul_le_mul hmu_lt.le hA_le1 hA_nn hKr_inv_nn
      _ = K⁻¹ / (r : ℝ) := by rw [mul_one, mul_inv, div_eq_mul_inv]
  have hpart3 : |A - C0| ≤ (Real.pi / 2) / (r : ℝ) := by
    have hlip := abs_normSinc_sq_sub_le ((1 + relativeOffset r k q) * x) x
    have hdiff_x : |(1 + relativeOffset r k q) * x - x| = |relativeOffset r k q| * |x| := by
      rw [show (1 + relativeOffset r k q) * x - x = relativeOffset r k q * x by ring, abs_mul]
    rw [hdiff_x] at hlip
    calc
      |A - C0| ≤ Real.pi * (|relativeOffset r k q| * |x|) := hlip
      _ ≤ Real.pi * ((K * (r : ℝ))⁻¹ * (K / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hmu_lt.le hx_le (abs_nonneg _) hKr_inv_nn) Real.pi_pos.le
      _ = (Real.pi / 2) / (r : ℝ) := by field_simp [hK_pos.ne', hr_R.ne']
  calc
    |(1 + relativeOffset r k q) * A * (B⁻¹ - 1) + relativeOffset r k q * A + (A - C0)|
      ≤ |(1 + relativeOffset r k q) * A * (B⁻¹ - 1) + relativeOffset r k q * A| + |A - C0| :=
        abs_add_le _ _
    _ ≤ |(1 + relativeOffset r k q) * A * (B⁻¹ - 1)| + |relativeOffset r k q * A| + |A - C0| := by
        linarith [abs_add_le ((1 + relativeOffset r k q) * A * (B⁻¹ - 1))
          (relativeOffset r k q * A)]
    _ ≤ 8 / (r : ℝ) + K⁻¹ / (r : ℝ) + (Real.pi / 2) / (r : ℝ) := by linarith
    _ = (8 + K⁻¹ + Real.pi / 2) / (r : ℝ) := by ring

/-- Main large-`r` approximation theorem (`eq:domC`, Appendix B, `main.tex:425-433, 914-917`):
for every fixed `q : ℤ`, there exist `C > 0` and `R₀ : ℕ` such that for all `r ≥ R₀` and all
`k < r`, `q ≥ minIncrement r` and
`|P_tot^(𝔮) - P^(𝔮)(r_o)| ≤ C / r` uniformly in `k` and `r_o`. -/
theorem exists_bound_totalSuccessProb_sub_sincSqSum (q : ℤ) :
    ∃ C : ℝ, ∃ R₀ : ℕ, 0 < C ∧ ∀ r ≥ R₀, ∀ k < r,
      minIncrement r ≤ q ∧
        |totalSuccessProb (minRegisterSize r q) r k q - sincSqSum (oddPart r) q| ≤ C / (r : ℝ) := by
  set K : ℝ := (2 : ℝ) ^ q
  have hK_pos : 0 < K := by positivity
  set R₀ : ℕ := max 4 (2 ^ ((-q).toNat + 3))
  refine ⟨(K + 1) * (8 + K⁻¹ + Real.pi / 2) + 2 * (K + 1) + 8, R₀, by positivity, ?_⟩
  intro r hr k hk
  have hr4 : 4 ≤ r := le_trans (le_max_left _ _) hr
  have hr2 : 2 ≤ r := by omega
  have hr_pos : 0 < r := by omega
  have hr_R : (0 : ℝ) < r := by positivity
  have hKr : 4 ≤ K * (r : ℝ) := by
    by_cases hq0 : 0 ≤ q
    · have hK1 : 1 ≤ K := by
        have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hq0
        simpa [K] using this
      have hr4R : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
      nlinarith
    · have h2 : 2 ^ ((-q).toNat + 3) ≤ r := le_trans (le_max_right _ _) hr
      have hK_eq : K = ((2 : ℝ) ^ (-q).toNat)⁻¹ := by
        simp only [K]
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
      rw [hK_eq, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have h2R : (2 : ℝ) ^ ((-q).toNat + 3) ≤ (r : ℝ) := by exact_mod_cast h2
      rw [pow_add] at h2R
      norm_num at h2R
      linarith
  have hq_min : minIncrement r ≤ q := by
    rw [← two_mul_le_pow_minRegisterSize_iff hr2]
    have hmq := zpow_mul_sq_lt_pow_minRegisterSize r q
    have h2r_lt : (2 : ℝ) * (r : ℝ) < (2 : ℝ) ^ (minRegisterSize r q) := by nlinarith
    have : 2 * r < 2 ^ minRegisterSize r q := by exact_mod_cast h2r_lt
    omega
  refine ⟨hq_min, ?_⟩
  set m := minRegisterSize r q with hm_def
  set rOdd := oddPart r
  have hrOdd_pos : 0 < rOdd := oddPart_pos hr_pos
  have hrOdd_R : (0 : ℝ) < rOdd := by exact_mod_cast hrOdd_pos
  have hmu := abs_relativeOffset_lt hr2 hk hq_min
  have hmu_lt : |relativeOffset r k q| < (K * (r : ℝ))⁻¹ := hmu.1.trans hmu.2
  have hmu_le_quarter : |relativeOffset r k q| ≤ 1 / 4 := by
    have : (K * (r : ℝ))⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]; linarith
    linarith
  have h1pmu_le : |1 + relativeOffset r k q| ≤ 5 / 4 := by
    rw [abs_le]
    constructor <;>
      linarith [(abs_le.mp hmu_le_quarter).1, (abs_le.mp hmu_le_quarter).2]
  rw [totalSuccessProb_eq_genresult hr2 hq_min, sincSqSum_eq]
  set T₁ : ℝ := (rOdd : ℝ)⁻¹ * ∑ j ∈ absLeastResidues (K * (rOdd : ℝ)),
      (((r : ℝ) / (2 : ℝ) ^ m) * structureFactor m r k ((j : ℝ) / (rOdd : ℝ)) -
        normSinc ((j : ℝ) / (rOdd : ℝ)) ^ 2)
  set T₂ : ℝ := ((r : ℝ) / (2 : ℝ) ^ m) *
      ((r : ℝ)⁻¹ * ∑ j ∈ absLeastResidues K, structureFactor m r k (j : ℝ))
  set T₃ : ℝ := endpointTerm r k q
  have hdecomp :
      (r : ℝ) / (2 : ℝ) ^ m *
          ((rOdd : ℝ)⁻¹ * ∑ j ∈ absLeastResidues (K * (rOdd : ℝ)),
              structureFactor m r k ((j : ℝ) / (rOdd : ℝ)) -
            (r : ℝ)⁻¹ * ∑ j ∈ absLeastResidues K, structureFactor m r k (j : ℝ) -
            ((rOdd : ℝ)⁻¹ - (r : ℝ)⁻¹) * endpointCorrection m r k q) -
        (rOdd : ℝ)⁻¹ * ∑ j ∈ absLeastResidues (K * (rOdd : ℝ)),
          normSinc ((j : ℝ) / (rOdd : ℝ)) ^ 2 =
        T₁ - T₂ - T₃ := by
    simp only [T₁, T₂, T₃, endpointTerm, Finset.sum_sub_distrib, ← Finset.mul_sum, rOdd, m, K]
    ring
  rw [hdecomp]
  have hterm₁ : ∀ j ∈ absLeastResidues (K * (rOdd : ℝ)),
      |((r : ℝ) / (2 : ℝ) ^ m) * structureFactor m r k ((j : ℝ) / (rOdd : ℝ)) -
        normSinc ((j : ℝ) / (rOdd : ℝ)) ^ 2| ≤
        (8 + K⁻¹ + Real.pi / 2) / (r : ℝ) := by
    intro j hj
    have hx_le : |(j : ℝ) / (rOdd : ℝ)| ≤ K / 2 := by
      rw [mem_absLeastResidues] at hj
      have hfl : (⌊K * (rOdd : ℝ) / 2⌋₊ : ℝ) ≤ K * (rOdd : ℝ) / 2 := Nat.floor_le (by positivity)
      have habs_j : |(j : ℝ)| ≤ (⌊K * (rOdd : ℝ) / 2⌋₊ : ℝ) := by
        rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
      rw [abs_div, abs_of_pos hrOdd_R, div_le_iff₀ hrOdd_R]
      linarith
    exact abs_scaled_structureFactor_sub_normSinc_sq_le hr4 hk hq_min hKr hx_le
  have hT₁ : |T₁| ≤ (K + 1) * (8 + K⁻¹ + Real.pi / 2) / (r : ℝ) := by
    simp only [T₁, abs_mul, abs_inv, abs_of_pos hrOdd_R]
    have hcard : ((absLeastResidues (K * (rOdd : ℝ))).card : ℝ) ≤ (K + 1) * (rOdd : ℝ) := by
      rw [card_absLeastResidues]
      have hfl : (⌊K * (rOdd : ℝ) / 2⌋₊ : ℝ) ≤ K * (rOdd : ℝ) / 2 := Nat.floor_le (by positivity)
      have hrOdd_ge1 : (1 : ℝ) ≤ (rOdd : ℝ) := by exact_mod_cast hrOdd_pos
      push_cast
      linarith
    calc
      (rOdd : ℝ)⁻¹ * |∑ j ∈ absLeastResidues (K * (rOdd : ℝ)),
          ((r : ℝ) / (2 : ℝ) ^ m * structureFactor m r k ((j : ℝ) / (rOdd : ℝ)) -
            normSinc ((j : ℝ) / (rOdd : ℝ)) ^ 2)|
        ≤ (rOdd : ℝ)⁻¹ * ∑ j ∈ absLeastResidues (K * (rOdd : ℝ)),
            |(r : ℝ) / (2 : ℝ) ^ m * structureFactor m r k ((j : ℝ) / (rOdd : ℝ)) -
              normSinc ((j : ℝ) / (rOdd : ℝ)) ^ 2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (rOdd : ℝ)⁻¹ * ∑ _j ∈ absLeastResidues (K * (rOdd : ℝ)),
            ((8 + K⁻¹ + Real.pi / 2) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm₁) (by positivity)
      _ = (rOdd : ℝ)⁻¹ * ((absLeastResidues (K * (rOdd : ℝ))).card : ℝ) *
            ((8 + K⁻¹ + Real.pi / 2) / (r : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      _ ≤ (rOdd : ℝ)⁻¹ * ((K + 1) * (rOdd : ℝ)) * ((8 + K⁻¹ + Real.pi / 2) / (r : ℝ)) := by
          have : (rOdd : ℝ)⁻¹ * ((absLeastResidues (K * (rOdd : ℝ))).card : ℝ) ≤
              (rOdd : ℝ)⁻¹ * ((K + 1) * (rOdd : ℝ)) :=
            mul_le_mul_of_nonneg_left hcard (by positivity)
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (K + 1) * (8 + K⁻¹ + Real.pi / 2) / (r : ℝ) := by
          field_simp [hrOdd_R.ne']
  -- Bound 2: `|T₂| ≤ 2 * (K + 1) / r`.
  have hT₂ : |T₂| ≤ 2 * (K + 1) / (r : ℝ) := by
    have hT2_nn : 0 ≤ T₂ := by
      simp only [T₂]
      exact mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ structureFactor_nonneg _ _ _ _))
    rw [abs_of_nonneg hT2_nn]
    simp only [T₂]
    have hsum_le : ∑ j ∈ absLeastResidues K, structureFactor m r k (j : ℝ) ≤
        ((absLeastResidues K).card : ℝ) * (superpositionSize m r k : ℝ) := by
      calc
        ∑ j ∈ absLeastResidues K, structureFactor m r k (j : ℝ)
          ≤ ∑ _j ∈ absLeastResidues K, structureFactor m r k 0 :=
            Finset.sum_le_sum fun j _ ↦ structureFactor_le_zero m r k (j : ℝ)
        _ = ((absLeastResidues K).card : ℝ) * (superpositionSize m r k : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, structureFactor_zero]
    have hcardK : ((absLeastResidues K).card : ℝ) ≤ K + 1 := by
      rw [card_absLeastResidues]
      have hfl : (⌊K / 2⌋₊ : ℝ) ≤ K / 2 := Nat.floor_le (by positivity)
      push_cast; linarith
    have hmk_le : ((r : ℝ) / (2 : ℝ) ^ m) * (superpositionSize m r k : ℝ) ≤ 2 := by
      rw [superpositionSize_eq_mul_one_add_relativeOffset hr_pos (k := k) q]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hcancel : (r : ℝ) / (2 : ℝ) ^ m * ((2 : ℝ) ^ m / (r : ℝ) *
          (1 + relativeOffset r k q)) = 1 + relativeOffset r k q := by field_simp [hr_R.ne', h2m]
      rw [hcancel]
      linarith [(abs_le.mp h1pmu_le).2]
    calc
      (r : ℝ) / (2 : ℝ) ^ m * ((r : ℝ)⁻¹ * ∑ j ∈ absLeastResidues K, structureFactor m r k (j : ℝ))
        ≤ (r : ℝ) / (2 : ℝ) ^ m *
            ((r : ℝ)⁻¹ * (((absLeastResidues K).card : ℝ) * (superpositionSize m r k : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
            (by positivity)
      _ = ((r : ℝ) / (2 : ℝ) ^ m * (superpositionSize m r k : ℝ)) *
            (((absLeastResidues K).card : ℝ) / (r : ℝ)) := by ring
      _ ≤ 2 * ((K + 1) / (r : ℝ)) := by
          exact mul_le_mul hmk_le (div_le_div_of_nonneg_right hcardK hr_R.le) (by positivity)
            (by norm_num)
      _ = 2 * (K + 1) / (r : ℝ) := by ring
  -- Bound 3: `|T₃| ≤ 8 / r`.
  have hT₃ : |T₃| ≤ 8 / (r : ℝ) := by
    by_cases hq1 : 1 ≤ q
    · have h := abs_endpointTerm_le hr2 hk hq1
      have hle : 8 / ((rOdd : ℝ) * (r : ℝ) ^ 2) ≤ 8 / (r : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hr_R]
        have hrOdd1 : (1 : ℝ) ≤ (rOdd : ℝ) := by exact_mod_cast hrOdd_pos
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
        nlinarith
      exact h.trans hle
    · have h0 : T₃ = 0 := by
        simp only [T₃, endpointTerm, endpointCorrection_eq]
        have hnot : ¬ (0 < q) := by omega
        simp only [hnot, ↓reduceIte, mul_zero]
      rw [h0, abs_zero]
      positivity
  -- Combine all three bounds.
  calc
    |T₁ - T₂ - T₃| ≤ |T₁ - T₂| + |T₃| := abs_sub _ _
    _ ≤ |T₁| + |T₂| + |T₃| := by linarith [abs_sub T₁ T₂]
    _ ≤ (K + 1) * (8 + K⁻¹ + Real.pi / 2) / (r : ℝ) + 2 * (K + 1) / (r : ℝ) + 8 / (r : ℝ) := by
        linarith
    _ = ((K + 1) * (8 + K⁻¹ + Real.pi / 2) + 2 * (K + 1) + 8) / (r : ℝ) := by ring

end Papers.arxiv_2111_13856
