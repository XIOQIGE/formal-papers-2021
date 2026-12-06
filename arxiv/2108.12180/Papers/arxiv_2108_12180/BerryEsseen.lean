module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Imomov, A. Meyliyev, "On application of
   slowly varying functions with remainder in the theory of Markov branching processes with mean
   one and infinite variance", arXiv:2108.12180 (v1), https://arxiv.org/abs/2108.12180, DOI:
   https://doi.org/10.37863/umzh.v73i8.684. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12180.Defs

import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Papers.arxiv_2108_12180.ComplexBackwardODE
import Papers.arxiv_2108_12180.LimitDistribution
import Papers.arxiv_2108_12180.RemainderAndLemmas
import Papers.arxiv_2108_12180.SurvivalAndQProcess

/-!
# Berry–Esseen Convergence Rate for Normalized Critical Markov $Q$-Processes

This module formalizes the uniform Kolmogorov distance rate (`\label{MyCor}`, `(1.24)`) and weak
CDF convergence $D(t; x) \to D(x)$ for the normalized critical Markov $Q$-process $q(t) W(t)$
under the Basic assumptions $[f_\nu]$, $[\Lambda_\delta]$ and condition `(1.12)`
($\delta = \Lambda$), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2108_12180.HasRemainderRepresentation`:
  - `exists_abs_scaledMQPCdf_sub_limitCdf_le_of_delta_eq`: global uniform Berry–Esseen bound
    $|D(t; x) - D(x)| \le C (\ln t) / t$ for all $x \in \mathbb{R}$.
  - `sSup_scaledMQPCdf_sub_limitCdf_isBigO_of_delta_eq`: Corollary (`\label{MyCor}`, `(1.24)`),
    $\sup_{x \in (0, \infty)} |D(t; x) - D(x)| = \mathcal{O}((\ln t) / t)$ as $t \to \infty$.
  - `tendsto_scaledMQPCdf_of_delta_eq`: pointwise convergence $D(t; x) \to D(x)$ as $t \to \infty$
    for every $x \in \mathbb{R}$.

## Source correspondence

- `main.tex`: Section 1.3, display
  `D(t; x) \to D(x)`, and Corollary (`\label{MyCor}`, `(1.24)`).
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_12180

/-! ### 1. Complex exponential, power-branch, and mean-value helpers -/

private lemma norm_cexp_ofReal_mul_I_sub_one_le {α : ℝ} (hα : 0 ≤ α) :
    ‖Complex.exp ((α : ℂ) * Complex.I) - 1‖ ≤ α := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) α,
      HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I))
        (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
    exact h1.cexp
  have hcont : ContinuousOn (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I) * Complex.I)
      (uIcc 0 α) :=
    ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun s _ ↦ ?_).trans_eq ?_
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  · rw [sub_zero, abs_of_nonneg hα, one_mul]

private lemma norm_cexp_ofReal_mul_I_sub_one_sub_le {α : ℝ} (hα : 0 ≤ α) :
    ‖Complex.exp ((α : ℂ) * Complex.I) - 1 - (α : ℂ) * Complex.I‖ ≤ α ^ 2 / 2 := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I
  let g' : ℝ → ℂ := fun x ↦ (Complex.exp ((x : ℂ) * Complex.I) - 1) * Complex.I
  have hd : ∀ s ∈ uIcc (0 : ℝ) α, HasDerivAt g (g' s) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
    refine ((h1.cexp.sub_const (1 : ℂ)).sub h1).congr_deriv ?_
    dsimp only [g']
    ring
  have hcont : ContinuousOn g' (uIcc 0 α) :=
    (((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).mul
      continuous_const).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  change ‖g α‖ ≤ α ^ 2 / 2
  rw [← hftc]
  have hint_id : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 α :=
    continuous_id.intervalIntegrable 0 α
  have hmono : ∫ x in (0 : ℝ)..α, ‖g' x‖ ≤ ∫ x in (0 : ℝ)..α, x := by
    refine intervalIntegral.integral_mono_on hα hcont.norm.intervalIntegrable hint_id
      fun x hx ↦ ?_
    dsimp only [g']
    rw [norm_mul, Complex.norm_I, mul_one]
    exact norm_cexp_ofReal_mul_I_sub_one_le hx.1
  refine (intervalIntegral.norm_integral_le_integral_norm hα).trans (hmono.trans_eq ?_)
  simp [integral_id]

private lemma cpow_mul_of_arg_mem {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (harg : z₁.arg + z₂.arg ∈ Ioc (-Real.pi) Real.pi) (c : ℂ) :
    (z₁ * z₂) ^ c = z₁ ^ c * z₂ ^ c := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz₁ hz₂), Complex.cpow_def_of_ne_zero hz₁,
    Complex.cpow_def_of_ne_zero hz₂, Complex.log_mul hz₁ hz₂ harg, add_mul, Complex.exp_add]

private lemma cpow_mul_of_re_pos {z₁ z₂ : ℂ} (h₁ : 0 < z₁.re) (h₂ : 0 < z₂.re) (c : ℂ) :
    (z₁ * z₂) ^ c = z₁ ^ c * z₂ ^ c := by
  have hz₁ : z₁ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at h₁; exact lt_irrefl 0 h₁
  have hz₂ : z₂ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at h₂; exact lt_irrefl 0 h₂
  have ha₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₁))
  have ha₂ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₂))
  exact cpow_mul_of_arg_mem hz₁ hz₂ ⟨by linarith, by linarith⟩ c

private lemma norm_one_add_cpow_sub_one_le (c : ℂ) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 2) :
    ‖(1 + ζ) ^ c - 1‖ ≤
      (‖c‖ * Real.exp (Real.log 2 * |c.re - 1| + Real.pi / 2 * |c.im|)) * ‖ζ‖ := by
  let M : ℝ := ‖c‖ * Real.exp (Real.log 2 * |c.re - 1| + Real.pi / 2 * |c.im|)
  let γ : ℝ → ℂ := fun s ↦ (1 + (s : ℂ) * ζ) ^ c
  have hre : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ (1 + (s : ℂ) * ζ).re := fun s hs ↦ by
    have hn : ‖(s : ℂ) * ζ‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hζ
    have habs : |((s : ℂ) * ζ).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans hn
    rw [Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp habs).1]
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γ (c * (1 + (s : ℂ) * ζ) ^ (c - 1) * ζ) s := by
    intro s hs
    have hslit : 1 + (s : ℂ) * ζ ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hre s hs]))
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + (x : ℂ) * ζ) ζ s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const ζ).const_add (1 : ℂ)
    simpa only [γ, Function.comp_def, id_eq, mul_one] using
      (HasDerivAt.cpow_const (hasDerivAt_id (1 + (s : ℂ) * ζ)) (c := c) hslit).comp s hlin
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, ‖c * (1 + (s : ℂ) * ζ) ^ (c - 1) * ζ‖ ≤ M * ‖ζ‖ := by
    intro s hs
    let w : ℂ := 1 + (s : ℂ) * ζ
    have hw_re : 1 / 2 ≤ w.re := hre s hs
    have hw_pos : 0 < w.re := by linarith
    have hw_ne : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw_pos; exact lt_irrefl 0 hw_pos
    have hw_lb : 1 / 2 ≤ ‖w‖ := hw_re.trans (Complex.re_le_norm w)
    have hw_ub : ‖w‖ ≤ 2 := by
      have hn : ‖(s : ℂ) * ζ‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hζ
      calc ‖1 + (s : ℂ) * ζ‖ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * ζ‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 2 := by rw [norm_one]; linarith
        _ ≤ 2 := by norm_num
    have hlog_abs : |Real.log ‖w‖| ≤ Real.log 2 := by
      rw [abs_le]
      refine ⟨?_, Real.log_le_log (by positivity) hw_ub⟩
      have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by simp
      rw [← hinv]
      exact Real.log_le_log (by norm_num) hw_lb
    have harg_abs : |w.arg| ≤ Real.pi / 2 :=
      (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_pos)).le
    have hcpow_norm : ‖w ^ (c - 1)‖ ≤
        Real.exp (Real.log 2 * |c.re - 1| + Real.pi / 2 * |c.im|) := by
      rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre_mul : (Complex.log w * (c - 1)).re =
          Real.log ‖w‖ * (c.re - 1) - w.arg * c.im := by
        simp [Complex.mul_re, Complex.log_re, Complex.log_im]
      rw [hre_mul]
      have h1 : Real.log ‖w‖ * (c.re - 1) ≤ Real.log 2 * |c.re - 1| :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul hlog_abs le_rfl (abs_nonneg _) (Real.log_nonneg one_le_two))
      have h2 : -(w.arg * c.im) ≤ Real.pi / 2 * |c.im| :=
        (neg_le_abs _).trans (by
          rw [abs_mul]
          exact mul_le_mul harg_abs le_rfl (abs_nonneg _) (by positivity))
      linarith
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖w ^ (c - 1)‖ * ‖ζ‖
        ≤ ‖c‖ * Real.exp (Real.log 2 * |c.re - 1| + Real.pi / 2 * |c.im|) * ‖ζ‖ := by gcongr
      _ = M * ‖ζ‖ := rfl
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (fun s hs ↦ (hd s hs).hasDerivWithinAt) (fun s hs ↦ hbound s hs) (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hγ1 : γ 1 = (1 + ζ) ^ c := by simp [γ]
  have hγ0 : γ 0 = 1 := by simp [γ]
  rw [hγ1, hγ0, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

private lemma rpow_neg_one_sub_inv_div_cpow_eq {r y : ℂ} {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hr : 0 < r.re) (hy : 0 < y.re) :
    (r ^ (-(ν : ℂ)) / y ^ (-(ν : ℂ))) ^ (-(1 + 1 / ν : ℂ)) =
      r ^ ((1 + ν : ℝ) : ℂ) / y ^ ((1 + ν : ℝ) : ℂ) := by
  have hr_ne : r ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hr; exact lt_irrefl 0 hr
  have hy_ne : y ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hy; exact lt_irrefl 0 hy
  let ξ : ℂ := (ν : ℂ) * (Complex.log y - Complex.log r)
  have hW_exp : r ^ (-(ν : ℂ)) / y ^ (-(ν : ℂ)) = Complex.exp ξ := by
    rw [Complex.cpow_def_of_ne_zero hr_ne, Complex.cpow_def_of_ne_zero hy_ne, ← Complex.exp_sub]
    congr 1
    dsimp only [ξ]
    ring
  have him : -Real.pi < ξ.im ∧ ξ.im ≤ Real.pi := by
    have him_eq : ξ.im = ν * (y.arg - r.arg) := by
      simp [ξ, Complex.mul_im, Complex.log_im]
    have hay := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy))
    have har := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hr))
    rw [him_eq]
    refine ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have hlogW : Complex.log (r ^ (-(ν : ℂ)) / y ^ (-(ν : ℂ))) = ξ := by
    rw [hW_exp]
    exact Complex.log_exp him.1 him.2
  have hW_ne : r ^ (-(ν : ℂ)) / y ^ (-(ν : ℂ)) ≠ 0 := by
    rw [hW_exp]
    exact Complex.exp_ne_zero ξ
  rw [Complex.cpow_def_of_ne_zero hW_ne, hlogW]
  have hexp_eq : ξ * (-(1 + 1 / ν : ℂ)) =
      ((1 + ν : ℝ) : ℂ) * Complex.log r - ((1 + ν : ℝ) : ℂ) * Complex.log y := by
    dsimp only [ξ]
    push_cast
    field_simp [hν0.ne']
    ring
  rw [hexp_eq, Complex.exp_sub, Complex.cpow_def_of_ne_zero hr_ne,
    Complex.cpow_def_of_ne_zero hy_ne]
  congr 2 <;> ring

/-! ### 2. Survival probability asymptotics under `(1.12)` -/

private lemma survivalProb_rpow_eq_of_delta_eq {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ}
    {L δ : ℝ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) {t : ℝ} (ht : 0 ≤ t) :
    0 < ν * t + (1 / a 0 + 1 / ν) + secondOrderSurvivalDrift P δ t ∧
      (mbpSurvivalProb P t) ^ ν =
        (1 / a 0 + 1 / ν) / (ν * t + (1 / a 0 + 1 / ν) + secondOrderSurvivalDrift P δ t) ∧
      (ν * t / (1 / a 0 + 1 / ν)) * (mbpSurvivalProb P t) ^ ν - 1 =
        -((1 / a 0 + 1 / ν) + secondOrderSurvivalDrift P δ t) /
          (ν * t + (1 / a 0 + 1 / ν) + secondOrderSurvivalDrift P δ t) := by
  have hν0 : 0 < ν := h.nu_pos
  have ha0 : 0 < a 0 := h.a_zero_pos
  let q : ℝ := mbpSurvivalProb P t
  let c₀ : ℝ := 1 / a 0 + 1 / ν
  let mho : ℝ := secondOrderSurvivalDrift P δ t
  have hqt_pos : 0 < q := hP.mbpSurvivalProb_pos ht
  have hqt_le1 : q ≤ 1 := hP.mbpSurvivalProb_le_one t
  have hqpow_pos : 0 < q ^ ν := Real.rpow_pos_of_pos hqt_pos ν
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hlam := h.lambdaFn_eq_of_delta_eq hδ hqt_pos hqt_le1
  have hinv := h.one_div_lambdaFn_mbpSurvivalProb hP hcrit ht
  have hden_pos : 0 < ν + a 0 * (1 - q ^ ν) := by
    have : q ^ ν ≤ 1 := Real.rpow_le_one hqt_pos.le hqt_le1 hν0.le
    nlinarith
  have hc₀_inv : c₀ * (q ^ ν)⁻¹ - 1 / ν = 1 / lambdaFn ν L q := by
    rw [hlam]
    dsimp only [c₀]
    field_simp [hν0.ne', ha0.ne', hqpow_pos.ne', hden_pos.ne']
    ring
  have hmul_eq : c₀ = (ν * t + c₀ + mho) * q ^ ν := by
    have h1 : c₀ * (q ^ ν)⁻¹ = ν * t + c₀ + mho := by
      dsimp only [c₀] at hc₀_inv ⊢
      linarith
    have h2 := congrArg (fun x : ℝ ↦ x * q ^ ν) h1
    rwa [mul_assoc, inv_mul_cancel₀ hqpow_pos.ne', mul_one] at h2
  have hden_t_pos : 0 < ν * t + c₀ + mho := by
    by_contra hle
    push Not at hle
    have hnonpos : (ν * t + c₀ + mho) * q ^ ν ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hqpow_pos.le
    linarith
  have hqpow_eq : q ^ ν = c₀ / (ν * t + c₀ + mho) :=
    (eq_div_iff hden_t_pos.ne').mpr (by rw [mul_comm]; exact hmul_eq.symm)
  refine ⟨hden_t_pos, hqpow_eq, ?_⟩
  rw [hqpow_eq]
  change (ν * t / c₀) * (c₀ / (ν * t + c₀ + mho)) - 1 = -(c₀ + mho) / (ν * t + c₀ + mho)
  field_simp [hc₀_pos.ne', hden_t_pos.ne']
  ring

private lemma secondOrderSurvivalDrift_isBigO_log {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ}
    {L δ : ℝ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) :
    secondOrderSurvivalDrift P δ =O[atTop] Real.log := by
  have hν0 : 0 < ν := h.nu_pos
  have ha0 : 0 < a 0 := h.a_zero_pos
  have h26 := h.secondOrderDrift_asymptotic_of_delta_eq hP hcrit hδ ⟨le_rfl, zero_lt_one⟩
  rw [sub_zero, h.lambdaFn_one] at h26
  simp_rw [← secondOrderSurvivalDrift_def] at h26
  have hlog_lin : (fun t : ℝ ↦ Real.log (a 0 * ν * t + 1)) =O[atTop] Real.log := by
    rw [isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (1 / (a 0 * ν)),
      eventually_ge_atTop (2 * a 0 * ν)] with t htexp htinv ht2
    have hlog1 : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) htexp
    have ht1 : 1 ≤ t := (Real.one_le_exp zero_le_one).trans htexp
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have h1_le : 1 ≤ a 0 * ν * t := by
      have := (div_le_iff₀ (mul_pos ha0 hν0)).mp htinv
      linarith
    have hlin_pos : 0 < a 0 * ν * t + 1 := by positivity
    have hlog_nn : 0 ≤ Real.log (a 0 * ν * t + 1) := Real.log_nonneg (by linarith)
    have hlog_2c : Real.log (2 * a 0 * ν) ≤ Real.log t := Real.log_le_log (by positivity) ht2
    have hle : Real.log (a 0 * ν * t + 1) ≤ 2 * Real.log t := by
      calc Real.log (a 0 * ν * t + 1)
          ≤ Real.log ((2 * a 0 * ν) * t) := Real.log_le_log hlin_pos (by linarith)
        _ = Real.log (2 * a 0 * ν) + Real.log t := Real.log_mul (by positivity) ht0.ne'
        _ ≤ 2 * Real.log t := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg (by linarith)]
    exact hle
  have hdiff_bigO : (fun t : ℝ ↦
      secondOrderSurvivalDrift P δ t - (1 / ν) * Real.log (a 0 * ν * t + 1)) =O[atTop] Real.log :=
    h26.isBigO.trans hlog_lin
  refine (hdiff_bigO.add (hlog_lin.const_mul_left (1 / ν))).congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  ring

private lemma survivalProb_bounds_of_delta_eq {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ}
    {L δ : ℝ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) :
    ∃ C_q C_q2 C_q4 : ℝ, 0 < C_q ∧ 0 < C_q2 ∧ 0 < C_q4 ∧
      (∀ᶠ t in atTop,
        |(ν * t / (1 / a 0 + 1 / ν)) * (mbpSurvivalProb P t) ^ ν - 1| ≤
          C_q * (Real.log t / t)) ∧
      (∀ᶠ t in atTop, (mbpSurvivalProb P t) ^ ν ≤ C_q2 / t) ∧
      (∀ᶠ t in atTop, mbpSurvivalProb P t ≤ C_q4 * (Real.log t / t)) ∧
      Tendsto (fun t : ℝ ↦ (t / Real.log t) * mbpSurvivalProb P t) atTop (𝓝 0) := by
  have hν0 : 0 < ν := h.nu_pos
  have hν1 : ν < 1 := h.nu_lt_one
  have ha0 : 0 < a 0 := h.a_zero_pos
  let c₀ : ℝ := 1 / a 0 + 1 / ν
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  obtain ⟨C_m, hC_m⟩ := (secondOrderSurvivalDrift_isBigO_log hP hcrit h hδ).bound
  let C_m' : ℝ := max C_m 1
  have hC_m'_pos : 0 < C_m' := lt_of_lt_of_le zero_lt_one (le_max_right C_m 1)
  let C_q : ℝ := 2 * (c₀ + C_m') / ν
  let C_q2 : ℝ := 2 * c₀ / ν
  let C_q4 : ℝ := C_q2 ^ (1 / ν)
  have hC_q : 0 < C_q := by positivity
  have hC_q2 : 0 < C_q2 := by positivity
  have hC_q4 : 0 < C_q4 := Real.rpow_pos_of_pos hC_q2 (1 / ν)
  refine ⟨C_q, C_q2, C_q4, hC_q, hC_q2, hC_q4, ?_, ?_, ?_, ?_⟩
  · have hlog_div : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hsmall : ∀ᶠ t in atTop, (c₀ + C_m') * (Real.log t / t) ≤ ν / 2 := by
      have hlim : Tendsto (fun t : ℝ ↦ (c₀ + C_m') * (Real.log t / t)) atTop (𝓝 0) := by
        simpa using hlog_div.const_mul (c₀ + C_m')
      exact hlim.eventually_le_const (half_pos hν0)
    filter_upwards [eventually_ge_atTop (Real.exp 1), hC_m, hsmall] with t htexp hmt hsm
    have hlog1 : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) htexp
    have ht1 : 1 ≤ t := (Real.one_le_exp zero_le_one).trans htexp
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hlog1)] at hmt
    have hm_abs : |secondOrderSurvivalDrift P δ t| ≤ C_m' * Real.log t :=
      hmt.trans (mul_le_mul_of_nonneg_right (le_max_left C_m 1) (by linarith))
    have hnum_le : |c₀ + secondOrderSurvivalDrift P δ t| ≤ (c₀ + C_m') * Real.log t := by
      calc |c₀ + secondOrderSurvivalDrift P δ t|
          ≤ |c₀| + |secondOrderSurvivalDrift P δ t| := abs_add_le _ _
        _ = c₀ + |secondOrderSurvivalDrift P δ t| := by rw [abs_of_pos hc₀]
        _ ≤ c₀ * Real.log t + C_m' * Real.log t := by nlinarith
        _ = (c₀ + C_m') * Real.log t := by ring
    have hnum_νt : (c₀ + C_m') * Real.log t ≤ (ν / 2) * t := by
      have := (div_le_iff₀ ht0).mp (by simpa [← mul_div_assoc] using hsm)
      linarith
    have hden_ge : (ν / 2) * t ≤ ν * t + c₀ + secondOrderSurvivalDrift P δ t := by
      have hge := (abs_le.mp hnum_le).1
      linarith
    obtain ⟨hden_pos, _, heq⟩ := survivalProb_rpow_eq_of_delta_eq hP hcrit h hδ ht0.le
    change |(ν * t / c₀) * (mbpSurvivalProb P t) ^ ν - 1| ≤ C_q * (Real.log t / t)
    rw [heq, abs_div, abs_neg, abs_of_pos hden_pos]
    calc |c₀ + secondOrderSurvivalDrift P δ t| / (ν * t + c₀ + secondOrderSurvivalDrift P δ t)
        ≤ ((c₀ + C_m') * Real.log t) / ((ν / 2) * t) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = C_q * (Real.log t / t) := by dsimp only [C_q]; ring
  · have hlog_div : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hsmall : ∀ᶠ t in atTop, (c₀ + C_m') * (Real.log t / t) ≤ ν / 2 := by
      have hlim : Tendsto (fun t : ℝ ↦ (c₀ + C_m') * (Real.log t / t)) atTop (𝓝 0) := by
        simpa using hlog_div.const_mul (c₀ + C_m')
      exact hlim.eventually_le_const (half_pos hν0)
    filter_upwards [eventually_ge_atTop (Real.exp 1), hC_m, hsmall] with t htexp hmt hsm
    have hlog1 : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) htexp
    have ht0 : 0 < t := zero_lt_one.trans_le ((Real.one_le_exp zero_le_one).trans htexp)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hlog1)] at hmt
    have hm_abs : |secondOrderSurvivalDrift P δ t| ≤ C_m' * Real.log t :=
      hmt.trans (mul_le_mul_of_nonneg_right (le_max_left C_m 1) (by linarith))
    have hnum_le : |c₀ + secondOrderSurvivalDrift P δ t| ≤ (c₀ + C_m') * Real.log t := by
      calc |c₀ + secondOrderSurvivalDrift P δ t|
          ≤ |c₀| + |secondOrderSurvivalDrift P δ t| := abs_add_le _ _
        _ = c₀ + |secondOrderSurvivalDrift P δ t| := by rw [abs_of_pos hc₀]
        _ ≤ c₀ * Real.log t + C_m' * Real.log t := by nlinarith
        _ = (c₀ + C_m') * Real.log t := by ring
    have hnum_νt : (c₀ + C_m') * Real.log t ≤ (ν / 2) * t := by
      have := (div_le_iff₀ ht0).mp (by simpa [← mul_div_assoc] using hsm)
      linarith
    have hden_ge : (ν / 2) * t ≤ ν * t + c₀ + secondOrderSurvivalDrift P δ t := by
      have hge := (abs_le.mp hnum_le).1
      linarith
    obtain ⟨_, hqpow_eq, _⟩ := survivalProb_rpow_eq_of_delta_eq hP hcrit h hδ ht0.le
    change (mbpSurvivalProb P t) ^ ν ≤ C_q2 / t
    rw [hqpow_eq]
    calc c₀ / (ν * t + c₀ + secondOrderSurvivalDrift P δ t)
        ≤ c₀ / ((ν / 2) * t) := div_le_div_of_nonneg_left hc₀.le (by positivity) hden_ge
      _ = C_q2 / t := by dsimp only [C_q2]; ring
  · have hlog_div : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hsmall : ∀ᶠ t in atTop, (c₀ + C_m') * (Real.log t / t) ≤ ν / 2 := by
      have hlim : Tendsto (fun t : ℝ ↦ (c₀ + C_m') * (Real.log t / t)) atTop (𝓝 0) := by
        simpa using hlog_div.const_mul (c₀ + C_m')
      exact hlim.eventually_le_const (half_pos hν0)
    filter_upwards [eventually_ge_atTop (Real.exp 1), hC_m, hsmall] with t htexp hmt hsm
    have hlog1 : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) htexp
    have ht1 : 1 ≤ t := (Real.one_le_exp zero_le_one).trans htexp
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hlog1)] at hmt
    have hm_abs : |secondOrderSurvivalDrift P δ t| ≤ C_m' * Real.log t :=
      hmt.trans (mul_le_mul_of_nonneg_right (le_max_left C_m 1) (by linarith))
    have hnum_le : |c₀ + secondOrderSurvivalDrift P δ t| ≤ (c₀ + C_m') * Real.log t := by
      calc |c₀ + secondOrderSurvivalDrift P δ t|
          ≤ |c₀| + |secondOrderSurvivalDrift P δ t| := abs_add_le _ _
        _ = c₀ + |secondOrderSurvivalDrift P δ t| := by rw [abs_of_pos hc₀]
        _ ≤ c₀ * Real.log t + C_m' * Real.log t := by nlinarith
        _ = (c₀ + C_m') * Real.log t := by ring
    have hnum_νt : (c₀ + C_m') * Real.log t ≤ (ν / 2) * t := by
      have := (div_le_iff₀ ht0).mp (by simpa [← mul_div_assoc] using hsm)
      linarith
    have hden_ge : (ν / 2) * t ≤ ν * t + c₀ + secondOrderSurvivalDrift P δ t := by
      have hge := (abs_le.mp hnum_le).1
      linarith
    obtain ⟨_, hqpow_eq, _⟩ := survivalProb_rpow_eq_of_delta_eq hP hcrit h hδ ht0.le
    have hqpow_le : (mbpSurvivalProb P t) ^ ν ≤ C_q2 / t := by
      rw [hqpow_eq]
      calc c₀ / (ν * t + c₀ + secondOrderSurvivalDrift P δ t)
          ≤ c₀ / ((ν / 2) * t) := div_le_div_of_nonneg_left hc₀.le (by positivity) hden_ge
        _ = C_q2 / t := by dsimp only [C_q2]; ring
    have hqt_pos : 0 < mbpSurvivalProb P t := hP.mbpSurvivalProb_pos ht0.le
    have hq_eq : mbpSurvivalProb P t = ((mbpSurvivalProb P t) ^ ν) ^ (1 / ν) := by
      rw [← Real.rpow_mul hqt_pos.le, mul_one_div_cancel hν0.ne', Real.rpow_one]
    have hpow_le : (C_q2 / t) ^ (1 / ν) ≤ C_q4 * (1 / t) := by
      rw [div_eq_mul_inv, Real.mul_rpow hC_q2.le (inv_nonneg.mpr ht0.le), Real.inv_rpow ht0.le,
        ← Real.rpow_neg ht0.le]
      have hexp : -(1 / ν) ≤ -1 := by
        have : 1 ≤ 1 / ν := (one_le_div hν0).mpr hν1.le
        linarith
      have hrpow_le : t ^ (-(1 / ν)) ≤ 1 / t := by
        calc t ^ (-(1 / ν)) ≤ t ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hexp
          _ = 1 / t := by rw [Real.rpow_neg_one, one_div]
      exact mul_le_mul_of_nonneg_left hrpow_le hC_q4.le
    calc mbpSurvivalProb P t
        = ((mbpSurvivalProb P t) ^ ν) ^ (1 / ν) := hq_eq
      _ ≤ (C_q2 / t) ^ (1 / ν) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hqt_pos.le ν) hqpow_le (by positivity)
      _ ≤ C_q4 * (1 / t) := hpow_le
      _ ≤ C_q4 * (Real.log t / t) := by
          gcongr
  · have hlog_div : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hsmall : ∀ᶠ t in atTop, (c₀ + C_m') * (Real.log t / t) ≤ ν / 2 := by
      have hlim : Tendsto (fun t : ℝ ↦ (c₀ + C_m') * (Real.log t / t)) atTop (𝓝 0) := by
        simpa using hlog_div.const_mul (c₀ + C_m')
      exact hlim.eventually_le_const (half_pos hν0)
    have hlim_rpow : Tendsto (fun t : ℝ ↦ C_q4 * t ^ (1 - 1 / ν)) atTop (𝓝 0) := by
      have hexp_neg : 0 < -(1 - 1 / ν) := by
        have : 1 < 1 / ν := (one_lt_div hν0).mpr hν1
        linarith
      simpa using (tendsto_rpow_neg_atTop hexp_neg).const_mul C_q4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rpow ?_ ?_
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with t htexp
      have hlog1 : 1 ≤ Real.log t := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) htexp
      have ht0 : 0 < t := zero_lt_one.trans_le ((Real.one_le_exp zero_le_one).trans htexp)
      exact mul_nonneg (div_nonneg ht0.le (by linarith)) (hP.mbpSurvivalProb_pos ht0.le).le
    · filter_upwards [eventually_ge_atTop (Real.exp 1), hC_m, hsmall] with t htexp hmt hsm
      have hlog1 : 1 ≤ Real.log t := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) htexp
      have ht1 : 1 ≤ t := (Real.one_le_exp zero_le_one).trans htexp
      have ht0 : 0 < t := zero_lt_one.trans_le ht1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hlog1)] at hmt
      have hm_abs : |secondOrderSurvivalDrift P δ t| ≤ C_m' * Real.log t :=
        hmt.trans (mul_le_mul_of_nonneg_right (le_max_left C_m 1) (by linarith))
      have hnum_le : |c₀ + secondOrderSurvivalDrift P δ t| ≤ (c₀ + C_m') * Real.log t := by
        calc |c₀ + secondOrderSurvivalDrift P δ t|
            ≤ |c₀| + |secondOrderSurvivalDrift P δ t| := abs_add_le _ _
          _ = c₀ + |secondOrderSurvivalDrift P δ t| := by rw [abs_of_pos hc₀]
          _ ≤ c₀ * Real.log t + C_m' * Real.log t := by nlinarith
          _ = (c₀ + C_m') * Real.log t := by ring
      have hnum_νt : (c₀ + C_m') * Real.log t ≤ (ν / 2) * t := by
        have := (div_le_iff₀ ht0).mp (by simpa [← mul_div_assoc] using hsm)
        linarith
      have hden_ge : (ν / 2) * t ≤ ν * t + c₀ + secondOrderSurvivalDrift P δ t := by
        have hge := (abs_le.mp hnum_le).1
        linarith
      obtain ⟨_, hqpow_eq, _⟩ := survivalProb_rpow_eq_of_delta_eq hP hcrit h hδ ht0.le
      have hqpow_le : (mbpSurvivalProb P t) ^ ν ≤ C_q2 / t := by
        rw [hqpow_eq]
        calc c₀ / (ν * t + c₀ + secondOrderSurvivalDrift P δ t)
            ≤ c₀ / ((ν / 2) * t) := div_le_div_of_nonneg_left hc₀.le (by positivity) hden_ge
          _ = C_q2 / t := by dsimp only [C_q2]; ring
      have hqt_pos : 0 < mbpSurvivalProb P t := hP.mbpSurvivalProb_pos ht0.le
      have hq_le : mbpSurvivalProb P t ≤ C_q4 * t ^ (-(1 / ν)) := by
        rw [show mbpSurvivalProb P t = ((mbpSurvivalProb P t) ^ ν) ^ (1 / ν) by
          rw [← Real.rpow_mul hqt_pos.le, mul_one_div_cancel hν0.ne', Real.rpow_one]]
        calc ((mbpSurvivalProb P t) ^ ν) ^ (1 / ν)
            ≤ (C_q2 / t) ^ (1 / ν) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hqt_pos.le ν) hqpow_le (by positivity)
          _ = C_q4 * t ^ (-(1 / ν)) := by
              rw [div_eq_mul_inv, Real.mul_rpow hC_q2.le (inv_nonneg.mpr ht0.le),
                Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
      have htlog_le : t / Real.log t ≤ t := div_le_self ht0.le hlog1
      calc (t / Real.log t) * mbpSurvivalProb P t
          ≤ t * (C_q4 * t ^ (-(1 / ν))) :=
            mul_le_mul htlog_le hq_le hqt_pos.le ht0.le
        _ = C_q4 * (t ^ (1 : ℝ) * t ^ (-(1 / ν))) := by rw [Real.rpow_one]; ring
        _ = C_q4 * t ^ (1 - 1 / ν) := by rw [← Real.rpow_add ht0, sub_eq_add_neg]

/-! ### 3. Characteristic function factorization and pointwise estimate on `(0, T(t)]` -/

private lemma charFun_scaledMQPMeasure_factor {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ}
    {L δ : ℝ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (hα : u * mbpSurvivalProb P t ≤ 1 / 2) :
    let α := u * mbpSurvivalProb P t
    let z := Complex.exp ((α : ℂ) * Complex.I)
    let w := mbpCPGF P t z
    let y := 1 - z
    let r := 1 - w
    0 < y.re ∧ ‖y‖ ≤ α ∧ 0 < r.re ∧ ‖r‖ ≤ ‖y‖ ∧
      charFun (scaledMQPMeasure P t) u =
        z * (complexDenom (a 0) ν z / complexDenom (a 0) ν w) *
          (r ^ (-(ν : ℂ)) / y ^ (-(ν : ℂ))) ^ (-(1 + 1 / ν : ℂ)) ∧
      r ^ (-(ν : ℂ)) / y ^ (-(ν : ℂ)) =
        1 + ((ν * t : ℂ) / (1 / a 0 + 1 / ν : ℂ)) * y ^ (ν : ℂ) +
          (complexSecondOrderDrift P (a 0) ν t z / (1 / a 0 + 1 / ν : ℂ)) * y ^ (ν : ℂ) := by
  have hν0 : 0 < ν := h.nu_pos
  have hν1 : ν < 1 := h.nu_lt_one
  have ha0 : 0 < a 0 := h.a_zero_pos
  let α : ℝ := u * mbpSurvivalProb P t
  let z : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  let w : ℂ := mbpCPGF P t z
  let y : ℂ := 1 - z
  let r : ℂ := 1 - w
  have hα_pos : 0 < α := mul_pos hu (hP.mbpSurvivalProb_pos ht)
  have hz_norm : ‖z‖ ≤ 1 := by dsimp only [z]; rw [Complex.norm_exp_ofReal_mul_I]
  have hy_re : 0 < y.re := by
    have hcos_lt : Real.cos α < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hα_pos.le, hα.trans (by linarith [Real.two_le_pi])⟩ hα_pos
    simpa [y, z, Complex.exp_ofReal_mul_I_re] using sub_pos.mpr hcos_lt
  have hy_norm : ‖y‖ ≤ α := by
    simpa [y, z, norm_sub_rev] using norm_cexp_ofReal_mul_I_sub_one_le hα_pos.le
  have hy_le1 : ‖y‖ ≤ 1 := hy_norm.trans (hα.trans (by norm_num))
  have hz1 : z ≠ 1 := fun h1 ↦ by
    have : y.re = 0 := by simp [y, h1]
    linarith
  have hw_norm : ‖w‖ ≤ 1 := hP.norm_mbpCPGF_le_one ht hz_norm
  have hr_norm : ‖r‖ ≤ ‖y‖ :=
    IsMarkovBranchingSemigroup.norm_one_sub_mbpCPGF_le hP hcrit ht hz_norm
  have hr_le1 : ‖r‖ ≤ 1 := hr_norm.trans hy_le1
  have hr_re : 0 < r.re :=
    IsMarkovBranchingSemigroup.one_sub_mbpCPGF_re_pos hP hcrit ht hz_norm hz1
  have hy_ne : y ≠ 0 := fun h1 ↦ by rw [h1, Complex.zero_re] at hy_re; exact lt_irrefl 0 hy_re
  have hr_ne : r ≠ 0 := fun h1 ↦ by rw [h1, Complex.zero_re] at hr_re; exact lt_irrefl 0 hr_re
  refine ⟨hy_re, hy_norm, hr_re, hr_norm, ?_, ?_⟩
  · rw [charFun_scaledMQPMeasure_eq hP hcrit ht u]
    change mbpQProcessCPGF P t z =
      z * (complexDenom (a 0) ν z / complexDenom (a 0) ν w) *
        (r ^ (-(ν : ℂ)) / y ^ (-(ν : ℂ))) ^ (-(1 + 1 / ν : ℂ))
    rw [rpow_neg_one_sub_inv_div_cpow_eq hν0 hν1 hr_re hy_re]
    have hfwd := mbpQProcessCPGF_mul_infinitesimalCPGF_eq hP hcrit ht hz_norm
    have hcz := h.complexDenom_mul_infinitesimalCPGF_eq hP hδ hz_norm
    have hcw := h.complexDenom_mul_infinitesimalCPGF_eq hP hδ hw_norm
    have hdz_ne : complexDenom (a 0) ν z ≠ 0 := complexDenom_ne_zero hν0 ha0.le hy_le1
    have hdw_ne : complexDenom (a 0) ν w ≠ 0 := complexDenom_ne_zero hν0 ha0.le hr_le1
    have h1ν_ne : ((1 + ν : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hypow_ne : y ^ ((1 + ν : ℝ) : ℂ) ≠ 0 :=
      (Complex.cpow_ne_zero_iff_of_exponent_ne_zero h1ν_ne).mpr hy_ne
    have hνα_ne : ((ν * a 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hfz_ne : infinitesimalCPGF a z ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hcz
      exact mul_ne_zero hνα_ne hypow_ne hcz.symm
    change mbpQProcessCPGF P t z * infinitesimalCPGF a z = z * infinitesimalCPGF a w at hfwd
    change complexDenom (a 0) ν z * infinitesimalCPGF a z =
      ((ν * a 0 : ℝ) : ℂ) * y ^ ((1 + ν : ℝ) : ℂ) at hcz
    change complexDenom (a 0) ν w * infinitesimalCPGF a w =
      ((ν * a 0 : ℝ) : ℂ) * r ^ ((1 + ν : ℝ) : ℂ) at hcw
    have hQ_eq : mbpQProcessCPGF P t z = z * infinitesimalCPGF a w / infinitesimalCPGF a z :=
      eq_div_of_mul_eq hfz_ne hfwd
    have hfz_eq : infinitesimalCPGF a z =
        ((ν * a 0 : ℝ) : ℂ) * y ^ ((1 + ν : ℝ) : ℂ) / complexDenom (a 0) ν z :=
      (eq_div_iff_mul_eq hdz_ne).mpr (by rw [mul_comm]; exact hcz)
    have hfw_eq : infinitesimalCPGF a w =
        ((ν * a 0 : ℝ) : ℂ) * r ^ ((1 + ν : ℝ) : ℂ) / complexDenom (a 0) ν w :=
      (eq_div_iff_mul_eq hdw_ne).mpr (by rw [mul_comm]; exact hcw)
    rw [hQ_eq, hfz_eq, hfw_eq]
    field_simp [hdz_ne, hdw_ne, hypow_ne, hνα_ne]
  · have hode := h.complexBackwardODE_eq_of_delta_eq hP hcrit hδ ht hz_norm hz1 hy_le1
    change (1 / a 0 + 1 / ν : ℂ) * (r ^ (-(ν : ℂ)) - y ^ (-(ν : ℂ))) =
      (ν * t : ℂ) + complexSecondOrderDrift P (a 0) ν t z at hode
    have hc₀_ne : (1 / a 0 + 1 / ν : ℂ) ≠ 0 := by
      have hc₀_pos : 0 < 1 / a 0 + 1 / ν := by positivity
      exact_mod_cast hc₀_pos.ne'
    have hypow_ne : y ^ (-(ν : ℂ)) ≠ 0 :=
      (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
        (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν0.ne'))).mpr hy_ne
    have hinv_eq : (y ^ (-(ν : ℂ)))⁻¹ = y ^ (ν : ℂ) := by
      rw [Complex.cpow_neg, inv_inv]
    have hdiv_ode : r ^ (-(ν : ℂ)) / y ^ (-(ν : ℂ)) - 1 =
        ((ν * t : ℂ) + complexSecondOrderDrift P (a 0) ν t z) /
          (1 / a 0 + 1 / ν : ℂ) * y ^ (ν : ℂ) := by
      rw [← hinv_eq]
      field_simp [hc₀_ne, hypow_ne]
      rw [← hode]
      ring
    rw [eq_add_of_sub_eq' hdiv_ode]
    ring

private lemma norm_W_sub_A_le {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (h : HasRemainderRepresentation a ν L δ)
    {C_q C_q2 C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {t u : ℝ} (ht1 : 1 ≤ t) (hlog1 : 1 ≤ Real.log t) (hut : u ≤ t) (hu : 0 < u)
    (hqt_pos : 0 < mbpSurvivalProb P t) (hα : u * mbpSurvivalProb P t ≤ 1 / 2)
    (hp_err : |(ν * t / (1 / a 0 + 1 / ν)) * (mbpSurvivalProb P t) ^ ν - 1| ≤
      C_q * (Real.log t / t))
    (hp_ub : |(ν * t / (1 / a 0 + 1 / ν)) * (mbpSurvivalProb P t) ^ ν| ≤ 2)
    (hqpow_le : (mbpSurvivalProb P t) ^ ν ≤ C_q2 / t)
    (ht_log_sq : 1 + C₂ * C_q2 ≤ t)
    (hmho_le : ‖complexSecondOrderDrift P (a 0) ν t
        (Complex.exp (((u * mbpSurvivalProb P t : ℝ) : ℂ) * Complex.I))‖ ≤
      C₁ * Real.log (1 + C₂ * ‖1 - Complex.exp (((u * mbpSurvivalProb P t : ℝ) : ℂ) *
        Complex.I)‖ ^ ν * t)) :
    let α := u * mbpSurvivalProb P t
    let z := Complex.exp ((α : ℂ) * Complex.I)
    let y := 1 - z
    let c₀ : ℝ := 1 / a 0 + 1 / ν
    let W : ℂ := 1 + ((ν * t : ℂ) / (c₀ : ℂ)) * y ^ (ν : ℂ) +
      (complexSecondOrderDrift P (a 0) ν t z / (c₀ : ℂ)) * y ^ (ν : ℂ)
    let A : ℂ := 1 + (-(u : ℂ) * Complex.I) ^ (ν : ℂ)
    let M₁ : ℝ := ‖(ν : ℂ)‖ * Real.exp (Real.log 2 * |(ν : ℂ).re - 1| +
      Real.pi / 2 * |(ν : ℂ).im|)
    ‖W - A‖ ≤ max M₁ (C_q + 2 * C₁ * C_q2 / c₀) * u ^ ν *
      (u * mbpSurvivalProb P t + Real.log t / t) := by
  have hν0 : 0 < ν := h.nu_pos
  have hν1 : ν < 1 := h.nu_lt_one
  have ha0 : 0 < a 0 := h.a_zero_pos
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  let c₀ : ℝ := 1 / a 0 + 1 / ν
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  let α : ℝ := u * mbpSurvivalProb P t
  have hα_pos : 0 < α := mul_pos hu hqt_pos
  let z : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  let y : ℂ := 1 - z
  have hy_norm : ‖y‖ ≤ α := by
    simpa [y, z, norm_sub_rev] using norm_cexp_ofReal_mul_I_sub_one_le hα_pos.le
  let iα : ℂ := -(α : ℂ) * Complex.I
  have hiα_ne : iα ≠ 0 := by
    dsimp only [iα]
    exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hα_pos.ne')) Complex.I_ne_zero
  let η : ℂ := (y - iα) / iα
  have hy_prod : y = iα * (1 + η) := by
    dsimp only [η]
    field_simp [hiα_ne]
    ring
  have hη_norm : ‖η‖ ≤ α / 2 := by
    have hdiff : y - iα = -(Complex.exp ((α : ℂ) * Complex.I) - 1 - (α : ℂ) * Complex.I) := by
      dsimp only [y, z, iα]
      ring
    have hiα_norm : ‖iα‖ = α := by
      dsimp only [iα]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα_pos.le,
        Complex.norm_I, mul_one]
    rw [norm_div, hiα_norm, hdiff, norm_neg]
    calc ‖Complex.exp ((α : ℂ) * Complex.I) - 1 - (α : ℂ) * Complex.I‖ / α
        ≤ (α ^ 2 / 2) / α :=
          div_le_div_of_nonneg_right (norm_cexp_ofReal_mul_I_sub_one_sub_le hα_pos.le) hα_pos.le
      _ = α / 2 := by field_simp [hα_pos.ne']
  have hη_half : ‖η‖ ≤ 1 / 2 := hη_norm.trans (by linarith)
  have h1η_re : 0 < (1 + η).re := by
    have habs := abs_le.mp ((Complex.abs_re_le_norm η).trans hη_half)
    rw [Complex.add_re, Complex.one_re]
    linarith
  have h1η_ne : (1 + η) ≠ 0 := fun h1 ↦ by
    rw [h1, Complex.zero_re] at h1η_re
    exact lt_irrefl 0 h1η_re
  have harg_sum : iα.arg + (1 + η).arg ∈ Ioc (-Real.pi) Real.pi := by
    have hiα_arg : iα.arg = -(Real.pi / 2) := by
      dsimp only [iα]
      rw [Complex.arg_eq_neg_pi_div_two_iff]
      simp [hα_pos]
    have h1η_arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1η_re))
    rw [hiα_arg]
    exact ⟨by linarith, by linarith⟩
  have hypow_eq : y ^ (ν : ℂ) =
      ((mbpSurvivalProb P t ^ ν : ℝ) : ℂ) * (-(u : ℂ) * Complex.I) ^ (ν : ℂ) *
        (1 + η) ^ (ν : ℂ) := by
    rw [hy_prod, cpow_mul_of_arg_mem hiα_ne h1η_ne harg_sum (ν : ℂ)]
    have hiα_pow : iα ^ (ν : ℂ) =
        ((mbpSurvivalProb P t ^ ν : ℝ) : ℂ) * (-(u : ℂ) * Complex.I) ^ (ν : ℂ) := by
      dsimp only [iα, α]
      rw [neg_mul_I_cpow_eq_of_pos hα_pos, neg_mul_I_cpow_eq_of_pos hu,
        Real.mul_rpow hu.le hqt_pos.le, Complex.ofReal_mul]
      ring
    rw [hiα_pow]
  let p_t : ℝ := (ν * t / c₀) * (mbpSurvivalProb P t) ^ ν
  let M₁ : ℝ := ‖(ν : ℂ)‖ * Real.exp (Real.log 2 * |(ν : ℂ).re - 1| +
    Real.pi / 2 * |(ν : ℂ).im|)
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hη_cpow : ‖(1 + η) ^ (ν : ℂ) - 1‖ ≤ M₁ * (α / 2) :=
    (norm_one_add_cpow_sub_one_le (ν : ℂ) hη_half).trans
      (mul_le_mul_of_nonneg_left hη_norm hM₁_nn)
  have hiu_norm : ‖(-(u : ℂ) * Complex.I) ^ (ν : ℂ)‖ = u ^ ν := by
    rw [Complex.norm_cpow_real, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hu.le, Complex.norm_I, mul_one]
  have hterm1 : ‖((ν * t : ℂ) / (c₀ : ℂ)) * y ^ (ν : ℂ) - (-(u : ℂ) * Complex.I) ^ (ν : ℂ)‖ ≤
      u ^ ν * (M₁ * α + C_q * (Real.log t / t)) := by
    have hsplit : ((ν * t : ℂ) / (c₀ : ℂ)) * y ^ (ν : ℂ) - (-(u : ℂ) * Complex.I) ^ (ν : ℂ) =
        (-(u : ℂ) * Complex.I) ^ (ν : ℂ) *
          ((p_t : ℂ) * ((1 + η) ^ (ν : ℂ) - 1) + ((p_t - 1 : ℝ) : ℂ)) := by
      rw [hypow_eq]
      dsimp only [p_t]
      push_cast
      ring
    rw [hsplit, norm_mul, hiu_norm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu.le ν)
    calc ‖(p_t : ℂ) * ((1 + η) ^ (ν : ℂ) - 1) + ((p_t - 1 : ℝ) : ℂ)‖
        ≤ ‖(p_t : ℂ) * ((1 + η) ^ (ν : ℂ) - 1)‖ + ‖((p_t - 1 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |p_t| * ‖(1 + η) ^ (ν : ℂ) - 1‖ + |p_t - 1| := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 * (M₁ * (α / 2)) + C_q * (Real.log t / t) := by
          gcongr
      _ = M₁ * α + C_q * (Real.log t / t) := by ring
  have hmho_log : ‖complexSecondOrderDrift P (a 0) ν t z‖ ≤ 2 * C₁ * Real.log t := by
    have hCq2_nn : 0 ≤ C_q2 := by
      have h1 : 0 ≤ C_q2 / t := (Real.rpow_nonneg hqt_pos.le ν).trans hqpow_le
      exact nonneg_of_mul_nonneg_left (by rwa [div_eq_mul_inv] at h1) (inv_pos.mpr ht0)
    have hyn_le : ‖y‖ ^ ν ≤ C_q2 * u ^ ν / t := by
      calc ‖y‖ ^ ν ≤ α ^ ν := Real.rpow_le_rpow (norm_nonneg y) hy_norm hν0.le
        _ = u ^ ν * (mbpSurvivalProb P t) ^ ν := Real.mul_rpow hu.le hqt_pos.le
        _ ≤ u ^ ν * (C_q2 / t) := mul_le_mul_of_nonneg_left hqpow_le (Real.rpow_nonneg hu.le ν)
        _ = C_q2 * u ^ ν / t := by ring
    have hu_pow_le : u ^ ν ≤ t := by
      calc u ^ ν ≤ t ^ ν := Real.rpow_le_rpow hu.le hut hν0.le
        _ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hν1.le
        _ = t := Real.rpow_one t
    have harg_le : 1 + C₂ * ‖y‖ ^ ν * t ≤ t ^ 2 := by
      calc 1 + C₂ * ‖y‖ ^ ν * t
          ≤ 1 + C₂ * (C_q2 * u ^ ν / t) * t := by gcongr
        _ = 1 + C₂ * C_q2 * u ^ ν := by field_simp [ht0.ne']
        _ ≤ 1 + C₂ * C_q2 * t := by gcongr
        _ ≤ t + C₂ * C_q2 * t := by linarith
        _ = (1 + C₂ * C_q2) * t := by ring
        _ ≤ t * t := mul_le_mul_of_nonneg_right ht_log_sq ht0.le
        _ = t ^ 2 := by ring
    have hlog_pos : 0 < 1 + C₂ * ‖y‖ ^ ν * t := by positivity
    calc ‖complexSecondOrderDrift P (a 0) ν t z‖
        ≤ C₁ * Real.log (1 + C₂ * ‖y‖ ^ ν * t) := hmho_le
      _ ≤ C₁ * Real.log (t ^ 2) := mul_le_mul_of_nonneg_left
          (Real.log_le_log hlog_pos harg_le) hC₁.le
      _ = 2 * C₁ * Real.log t := by rw [Real.log_pow]; norm_num; ring
  have hypow_norm : ‖y ^ (ν : ℂ)‖ ≤ u ^ ν * (C_q2 / t) := by
    rw [Complex.norm_cpow_real]
    calc ‖y‖ ^ ν ≤ α ^ ν := Real.rpow_le_rpow (norm_nonneg y) hy_norm hν0.le
      _ = u ^ ν * (mbpSurvivalProb P t) ^ ν := Real.mul_rpow hu.le hqt_pos.le
      _ ≤ u ^ ν * (C_q2 / t) := mul_le_mul_of_nonneg_left hqpow_le (Real.rpow_nonneg hu.le ν)
  have hterm2 : ‖(complexSecondOrderDrift P (a 0) ν t z / (c₀ : ℂ)) * y ^ (ν : ℂ)‖ ≤
      u ^ ν * ((2 * C₁ * C_q2 / c₀) * (Real.log t / t)) := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hc₀.le]
    calc (‖complexSecondOrderDrift P (a 0) ν t z‖ / c₀) * ‖y ^ (ν : ℂ)‖
        ≤ ((2 * C₁ * Real.log t) / c₀) * (u ^ ν * (C_q2 / t)) := by gcongr
      _ = u ^ ν * ((2 * C₁ * C_q2 / c₀) * (Real.log t / t)) := by ring
  let C_W : ℝ := max M₁ (C_q + 2 * C₁ * C_q2 / c₀)
  have hsub_eq : (1 + ((ν * t : ℂ) / (c₀ : ℂ)) * y ^ (ν : ℂ) +
      (complexSecondOrderDrift P (a 0) ν t z / (c₀ : ℂ)) * y ^ (ν : ℂ)) -
      (1 + (-(u : ℂ) * Complex.I) ^ (ν : ℂ)) =
      (((ν * t : ℂ) / (c₀ : ℂ)) * y ^ (ν : ℂ) - (-(u : ℂ) * Complex.I) ^ (ν : ℂ)) +
        (complexSecondOrderDrift P (a 0) ν t z / (c₀ : ℂ)) * y ^ (ν : ℂ) := by ring
  dsimp only
  rw [hsub_eq]
  calc ‖(((ν * t : ℂ) / (c₀ : ℂ)) * y ^ (ν : ℂ) - (-(u : ℂ) * Complex.I) ^ (ν : ℂ)) +
        (complexSecondOrderDrift P (a 0) ν t z / (c₀ : ℂ)) * y ^ (ν : ℂ)‖
      ≤ ‖((ν * t : ℂ) / (c₀ : ℂ)) * y ^ (ν : ℂ) - (-(u : ℂ) * Complex.I) ^ (ν : ℂ)‖ +
        ‖(complexSecondOrderDrift P (a 0) ν t z / (c₀ : ℂ)) * y ^ (ν : ℂ)‖ := norm_add_le _ _
    _ ≤ u ^ ν * (M₁ * α + C_q * (Real.log t / t)) +
        u ^ ν * ((2 * C₁ * C_q2 / c₀) * (Real.log t / t)) := add_le_add hterm1 hterm2
    _ = u ^ ν * (M₁ * α + (C_q + 2 * C₁ * C_q2 / c₀) * (Real.log t / t)) := by ring
    _ ≤ u ^ ν * (C_W * α + C_W * (Real.log t / t)) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = C_W * u ^ ν * (α + Real.log t / t) := by ring

private lemma norm_complexDenom_div_sub_one_le {a₀ ν α : ℝ} (hν0 : 0 < ν) (ha0 : 0 < a₀)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2) {z w : ℂ} (hy_norm : ‖1 - z‖ ≤ α)
    (hr_norm : ‖1 - w‖ ≤ ‖1 - z‖) :
    ‖complexDenom a₀ ν z / complexDenom a₀ ν w - 1‖ ≤ (2 * a₀ / ν) * α ^ ν ∧
      ‖complexDenom a₀ ν z / complexDenom a₀ ν w‖ ≤ 1 + 2 * a₀ / ν := by
  have hy_le1 : ‖1 - z‖ ≤ 1 := hy_norm.trans (hα_le.trans (by norm_num))
  have hdw_ne : complexDenom a₀ ν w ≠ 0 :=
    complexDenom_ne_zero hν0 ha0.le (hr_norm.trans hy_le1)
  have hdw_norm : ν ≤ ‖complexDenom a₀ ν w‖ :=
    norm_complexDenom_ge hν0 ha0.le (hr_norm.trans hy_le1)
  have hdiff : complexDenom a₀ ν z - complexDenom a₀ ν w =
      (a₀ : ℂ) * ((1 - w) ^ (ν : ℂ) - (1 - z) ^ (ν : ℂ)) := by
    rw [complexDenom_def, complexDenom_def]; ring
  have hnum_le : ‖complexDenom a₀ ν z - complexDenom a₀ ν w‖ ≤ 2 * a₀ * α ^ ν := by
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    have hrp : ‖(1 - w) ^ (ν : ℂ)‖ ≤ α ^ ν := by
      rw [Complex.norm_cpow_real]
      exact Real.rpow_le_rpow (norm_nonneg _) (hr_norm.trans hy_norm) hν0.le
    have hyp : ‖(1 - z) ^ (ν : ℂ)‖ ≤ α ^ ν := by
      rw [Complex.norm_cpow_real]
      exact Real.rpow_le_rpow (norm_nonneg _) hy_norm hν0.le
    calc a₀ * ‖(1 - w) ^ (ν : ℂ) - (1 - z) ^ (ν : ℂ)‖
        ≤ a₀ * (‖(1 - w) ^ (ν : ℂ)‖ + ‖(1 - z) ^ (ν : ℂ)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) ha0.le
      _ ≤ a₀ * (α ^ ν + α ^ ν) := by gcongr
      _ = 2 * a₀ * α ^ ν := by ring
  have hsub : ‖complexDenom a₀ ν z / complexDenom a₀ ν w - 1‖ ≤ (2 * a₀ / ν) * α ^ ν := by
    rw [div_sub_one hdw_ne, norm_div]
    calc ‖complexDenom a₀ ν z - complexDenom a₀ ν w‖ / ‖complexDenom a₀ ν w‖
        ≤ (2 * a₀ * α ^ ν) / ν := div_le_div₀ (by positivity) hnum_le hν0 hdw_norm
      _ = (2 * a₀ / ν) * α ^ ν := by ring
  refine ⟨hsub, ?_⟩
  have htri : ‖complexDenom a₀ ν z / complexDenom a₀ ν w‖ - 1 ≤
      ‖complexDenom a₀ ν z / complexDenom a₀ ν w - 1‖ := by
    simpa using norm_sub_norm_le (complexDenom a₀ ν z / complexDenom a₀ ν w) 1
  have hα_pow1 : α ^ ν ≤ 1 := Real.rpow_le_one hα_pos.le (hα_le.trans (by norm_num)) hν0.le
  have h2 : (2 * a₀ / ν) * α ^ ν ≤ 2 * a₀ / ν := mul_le_of_le_one_right (by positivity) hα_pow1
  linarith [htri, hsub, h2]

private lemma charFun_sub_limitMeasure_pointwise {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ}
    {L δ : ℝ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y)
    {C_q C_q2 C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hmho_all : ∀ t ≥ (0 : ℝ), ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → ‖1 - z‖ ≤ 1 →
      ‖complexSecondOrderDrift P (a 0) ν t z‖ ≤ C₁ * Real.log (1 + C₂ * ‖1 - z‖ ^ ν * t))
    {t u : ℝ} (ht1 : 1 ≤ t) (hlog1 : 1 < Real.log t) (ht_log_sq : 1 + C₂ * C_q2 ≤ t)
    (hp_err : |(ν * t / (1 / a 0 + 1 / ν)) * (mbpSurvivalProb P t) ^ ν - 1| ≤
      C_q * (Real.log t / t))
    (hqp_le : (mbpSurvivalProb P t) ^ ν ≤ C_q2 / t) (hCq_le1 : C_q * (Real.log t / t) ≤ 1)
    (hTq_le : (t / Real.log t) * mbpSurvivalProb P t ≤ 1 / 2)
    (hζ_le :
      (max (‖(ν : ℂ)‖ * Real.exp (Real.log 2 * |(ν : ℂ).re - 1| + Real.pi / 2 * |(ν : ℂ).im|))
        (C_q + 2 * C₁ * C_q2 / (1 / a 0 + 1 / ν)) / Real.cos (Real.pi * ν / 2)) *
        ((t / Real.log t) * mbpSurvivalProb P t + Real.log t / t) ≤ 1 / 2)
    (hu_pos : 0 < u) (hu_le : u ≤ t / Real.log t) :
    let κ : ℝ := Real.cos (Real.pi * ν / 2)
    let M₁ : ℝ := ‖(ν : ℂ)‖ * Real.exp (Real.log 2 * |(ν : ℂ).re - 1| +
      Real.pi / 2 * |(ν : ℂ).im|)
    let M₂ : ℝ := ‖(-(1 + 1 / ν : ℂ))‖ * Real.exp (Real.log 2 * |(-(1 + 1 / ν : ℂ)).re - 1| +
      Real.pi / 2 * |(-(1 + 1 / ν : ℂ)).im|)
    let C_W : ℝ := max M₁ (C_q + 2 * C₁ * C_q2 / (1 / a 0 + 1 / ν))
    let C_A : ℝ := κ ^ (-(1 + 1 / ν))
    let K₁ : ℝ := C_A * (1 + M₂ / 2) * (1 + 2 * a 0 / ν) + C_A * (M₂ * C_W / κ)
    let K₂ : ℝ := C_A * (1 + M₂ / 2) * (2 * a 0 / ν)
    let K₃ : ℝ := C_A * (M₂ * C_W / κ)
    ‖charFun (scaledMQPMeasure P t) u - charFun (limitMeasure ν) u‖ ≤
      max K₁ (max K₂ K₃) * (1 + u ^ ν) ^ (-(1 + 1 / ν)) *
        (u * mbpSurvivalProb P t + (u * mbpSurvivalProb P t) ^ ν +
          (u ^ ν / (1 + u ^ ν)) * (Real.log t / t)) := by
  intro κ M₁ M₂ C_W C_A K₁ K₂ K₃
  have hν0 : 0 < ν := h.nu_pos; have hν1 : ν < 1 := h.nu_lt_one; have ha0 : 0 < a 0 := h.a_zero_pos
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  let c₀ : ℝ := 1 / a 0 + 1 / ν; have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hκ : 0 < κ :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  have hC_A : 0 < C_A := Real.rpow_pos_of_pos hκ _
  have hqt_pos : 0 < mbpSurvivalProb P t := hP.mbpSurvivalProb_pos ht0.le
  have hα_le : u * mbpSurvivalProb P t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hu_le hqt_pos.le).trans hTq_le
  have hut : u ≤ t := hu_le.trans (div_le_self ht0.le hlog1.le)
  let α : ℝ := u * mbpSurvivalProb P t
  have hα_pos : 0 < α := mul_pos hu_pos hqt_pos
  let z : ℂ := Complex.exp ((α : ℂ) * Complex.I); let w : ℂ := mbpCPGF P t z
  let y : ℂ := 1 - z; let r : ℂ := 1 - w
  obtain ⟨hy_re, hy_norm, hr_re, hr_norm, hcf_eq, hW_eq⟩ :=
    charFun_scaledMQPMeasure_factor hP hcrit h hδ ht0.le hu_pos hα_le
  change 0 < y.re at hy_re; change ‖y‖ ≤ α at hy_norm
  change 0 < r.re at hr_re; change ‖r‖ ≤ ‖y‖ at hr_norm
  let W : ℂ := r ^ (-(ν : ℂ)) / y ^ (-(ν : ℂ))
  let A : ℂ := 1 + (-(u : ℂ) * Complex.I) ^ (ν : ℂ)
  change charFun (scaledMQPMeasure P t) u =
    z * (complexDenom (a 0) ν z / complexDenom (a 0) ν w) * W ^ (-(1 + 1 / ν : ℂ)) at hcf_eq
  have hW_eq' : W = 1 + ((ν * t : ℂ) / (c₀ : ℂ)) * y ^ (ν : ℂ) +
      (complexSecondOrderDrift P (a 0) ν t z / (c₀ : ℂ)) * y ^ (ν : ℂ) := by
    simpa only [W, y, r, w, z, α, c₀, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one]
      using hW_eq
  have hz_norm : ‖z‖ = 1 := by dsimp only [z]; rw [Complex.norm_exp_ofReal_mul_I]
  have hz1 : z ≠ 1 := fun h1 ↦ by
    have : y.re = 0 := by simp [y, h1]
    linarith
  have hy_le1 : ‖y‖ ≤ 1 := hy_norm.trans (hα_le.trans (by norm_num))
  have hp_ub : |(ν * t / c₀) * (mbpSurvivalProb P t) ^ ν| ≤ 2 := by
    have htri : |(ν * t / c₀) * (mbpSurvivalProb P t) ^ ν| - 1 ≤
        |(ν * t / c₀) * (mbpSurvivalProb P t) ^ ν - 1| := by
      simpa only [abs_one] using
        abs_sub_abs_le_abs_sub ((ν * t / c₀) * (mbpSurvivalProb P t) ^ ν) 1
    linarith [htri, hp_err, hCq_le1]
  have hW_sub_A : ‖W - A‖ ≤ C_W * u ^ ν * (α + Real.log t / t) := by
    rw [hW_eq']
    exact norm_W_sub_A_le h hC₁ hC₂ ht1 hlog1.le hut hu_pos hqt_pos hα_le hp_err hp_ub
      hqp_le ht_log_sq (hmho_all t ht0.le z hz_norm.le hz1 hy_le1)
  have hC_W_nn : 0 ≤ C_W := by
    have : 0 ≤ M₁ := by dsimp only [M₁]; positivity
    exact this.trans (le_max_left _ _)
  have hA_re : κ * (1 + u ^ ν) ≤ A.re := by
    have hκ_le1 : κ ≤ 1 := Real.cos_le_one _
    have hre : A.re = 1 + κ * u ^ ν := by
      dsimp only [A]
      rw [neg_mul_I_cpow_eq_of_pos hu_pos, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        show (-(Real.pi * ν / 2 : ℝ) : ℂ) * Complex.I =
          ((-(Real.pi * ν / 2) : ℝ) : ℂ) * Complex.I by push_cast; rfl,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      dsimp only [κ]; ring
    rw [hre]; nlinarith
  have hA_pos_re : 0 < A.re := lt_of_lt_of_le (by positivity) hA_re
  have hA_norm_lb : κ * (1 + u ^ ν) ≤ ‖A‖ := hA_re.trans (Complex.re_le_norm A)
  have hA_ne : A ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hA_norm_lb)
  let ζ : ℂ := (W - A) / A
  have hW_prod : W = A * (1 + ζ) := by dsimp only [ζ]; field_simp [hA_ne]; ring
  have hζ_norm : ‖ζ‖ ≤ (C_W / κ) * (u ^ ν / (1 + u ^ ν)) * (α + Real.log t / t) := by
    rw [norm_div]
    have h1u_pos : 0 < 1 + u ^ ν := by positivity
    calc ‖W - A‖ / ‖A‖
        ≤ (C_W * u ^ ν * (α + Real.log t / t)) / (κ * (1 + u ^ ν)) :=
          div_le_div₀ (by positivity) hW_sub_A (by positivity) hA_norm_lb
      _ = (C_W / κ) * (u ^ ν / (1 + u ^ ν)) * (α + Real.log t / t) := by
          field_simp [hκ.ne', h1u_pos.ne']
  have hfrac_le1 : u ^ ν / (1 + u ^ ν) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hζ_half : ‖ζ‖ ≤ 1 / 2 := by
    have hα_t : α ≤ (t / Real.log t) * mbpSurvivalProb P t :=
      mul_le_mul_of_nonneg_right hu_le hqt_pos.le
    calc ‖ζ‖ ≤ (C_W / κ) * (u ^ ν / (1 + u ^ ν)) * (α + Real.log t / t) := hζ_norm
      _ ≤ (C_W / κ) * 1 * (α + Real.log t / t) := by gcongr
      _ ≤ (C_W / κ) * ((t / Real.log t) * mbpSurvivalProb P t + Real.log t / t) := by
          rw [mul_one]; gcongr
      _ ≤ 1 / 2 := hζ_le
  have h1ζ_re : 0 < (1 + ζ).re := by
    have habs := abs_le.mp ((Complex.abs_re_le_norm ζ).trans hζ_half)
    rw [Complex.add_re, Complex.one_re]; linarith
  have hW_cpow : W ^ (-(1 + 1 / ν : ℂ)) =
      A ^ (-(1 + 1 / ν : ℂ)) * (1 + ζ) ^ (-(1 + 1 / ν : ℂ)) := by
    rw [hW_prod, cpow_mul_of_re_pos hA_pos_re h1ζ_re]
  have hA_cpow_norm : ‖A ^ (-(1 + 1 / ν : ℂ))‖ ≤ C_A * (1 + u ^ ν) ^ (-(1 + 1 / ν)) := by
    rw [show (-(1 + 1 / ν : ℂ)) = ((-(1 + 1 / ν) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_real, show -(1 + 1 / ν) = -(1 + 1 / ν : ℝ) by rfl]
    calc ‖A‖ ^ (-(1 + 1 / ν))
        ≤ (κ * (1 + u ^ ν)) ^ (-(1 + 1 / ν)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hA_norm_lb (neg_nonpos.mpr (by positivity))
      _ = C_A * (1 + u ^ ν) ^ (-(1 + 1 / ν)) := Real.mul_rpow hκ.le (by positivity)
  have hζ_sub_norm : ‖(1 + ζ) ^ (-(1 + 1 / ν : ℂ)) - 1‖ ≤ M₂ * ‖ζ‖ :=
    norm_one_add_cpow_sub_one_le (-(1 + 1 / ν : ℂ)) hζ_half
  have hζ_cpow_norm : ‖(1 + ζ) ^ (-(1 + 1 / ν : ℂ))‖ ≤ 1 + M₂ / 2 := by
    have htri : ‖(1 + ζ) ^ (-(1 + 1 / ν : ℂ))‖ - 1 ≤ ‖(1 + ζ) ^ (-(1 + 1 / ν : ℂ)) - 1‖ := by
      simpa using norm_sub_norm_le ((1 + ζ) ^ (-(1 + 1 / ν : ℂ))) 1
    have hM2_le : M₂ * ‖ζ‖ ≤ M₂ / 2 := by nlinarith
    linarith
  have hW_cpow_norm : ‖W ^ (-(1 + 1 / ν : ℂ))‖ ≤
      C_A * (1 + M₂ / 2) * (1 + u ^ ν) ^ (-(1 + 1 / ν)) := by
    rw [hW_cpow, norm_mul]
    calc ‖A ^ (-(1 + 1 / ν : ℂ))‖ * ‖(1 + ζ) ^ (-(1 + 1 / ν : ℂ))‖
        ≤ (C_A * (1 + u ^ ν) ^ (-(1 + 1 / ν))) * (1 + M₂ / 2) :=
          mul_le_mul hA_cpow_norm hζ_cpow_norm (norm_nonneg _) (by positivity)
      _ = C_A * (1 + M₂ / 2) * (1 + u ^ ν) ^ (-(1 + 1 / ν)) := by ring
  have hW_sub_A_cpow : ‖W ^ (-(1 + 1 / ν : ℂ)) - A ^ (-(1 + 1 / ν : ℂ))‖ ≤
      K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * (u ^ ν / (1 + u ^ ν)) * (α + Real.log t / t) := by
    rw [hW_cpow, show A ^ (-(1 + 1 / ν : ℂ)) * (1 + ζ) ^ (-(1 + 1 / ν : ℂ)) -
        A ^ (-(1 + 1 / ν : ℂ)) =
        A ^ (-(1 + 1 / ν : ℂ)) * ((1 + ζ) ^ (-(1 + 1 / ν : ℂ)) - 1) by ring, norm_mul]
    calc ‖A ^ (-(1 + 1 / ν : ℂ))‖ * ‖(1 + ζ) ^ (-(1 + 1 / ν : ℂ)) - 1‖
        ≤ (C_A * (1 + u ^ ν) ^ (-(1 + 1 / ν))) *
            (M₂ * ((C_W / κ) * (u ^ ν / (1 + u ^ ν)) * (α + Real.log t / t))) :=
          mul_le_mul hA_cpow_norm (hζ_sub_norm.trans (mul_le_mul_of_nonneg_left hζ_norm hM₂_nn))
            (norm_nonneg _) (by positivity)
      _ = K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * (u ^ ν / (1 + u ^ ν)) * (α + Real.log t / t) := by
          dsimp only [K₃]; ring
  have hz_sub_norm : ‖z - 1‖ ≤ α := norm_cexp_ofReal_mul_I_sub_one_le hα_pos.le
  obtain ⟨hden_sub_norm, hden_norm⟩ :=
    norm_complexDenom_div_sub_one_le hν0 ha0 hα_pos hα_le hy_norm hr_norm
  rw [hcf_eq, charFun_limitMeasure_eq hν0 hν1 u]
  set D : ℂ := complexDenom (a 0) ν z / complexDenom (a 0) ν w
  set Wp : ℂ := W ^ (-(1 + 1 / ν : ℂ))
  set Ap : ℂ := A ^ (-(1 + 1 / ν : ℂ))
  have hdecomp : z * D * Wp - Ap = (z - 1) * D * Wp + (D - 1) * Wp + (Wp - Ap) := by ring
  have hp1 : ‖(z - 1) * D * Wp‖ ≤
      (C_A * (1 + M₂ / 2) * (1 + 2 * a 0 / ν)) * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * α := by
    rw [norm_mul, norm_mul]
    calc ‖z - 1‖ * ‖D‖ * ‖Wp‖
        ≤ α * (1 + 2 * a 0 / ν) * (C_A * (1 + M₂ / 2) * (1 + u ^ ν) ^ (-(1 + 1 / ν))) :=
          mul_le_mul (mul_le_mul hz_sub_norm hden_norm (norm_nonneg _) hα_pos.le) hW_cpow_norm
            (norm_nonneg _) (by positivity)
      _ = (C_A * (1 + M₂ / 2) * (1 + 2 * a 0 / ν)) * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * α := by ring
  have hp2 : ‖(D - 1) * Wp‖ ≤ K₂ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * α ^ ν := by
    rw [norm_mul]
    calc ‖D - 1‖ * ‖Wp‖
        ≤ ((2 * a 0 / ν) * α ^ ν) * (C_A * (1 + M₂ / 2) * (1 + u ^ ν) ^ (-(1 + 1 / ν))) :=
          mul_le_mul hden_sub_norm hW_cpow_norm (norm_nonneg _) (by positivity)
      _ = K₂ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * α ^ ν := by dsimp only [K₂]; ring
  have hp3 : ‖Wp - Ap‖ ≤
      K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * α +
        K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * ((u ^ ν / (1 + u ^ ν)) * (Real.log t / t)) := by
    have hK3_nn : 0 ≤ K₃ := by dsimp only [K₃]; positivity
    have hp3_1 : K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * (u ^ ν / (1 + u ^ ν)) * α ≤
        K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * α := by
      calc K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * (u ^ ν / (1 + u ^ ν)) * α
          ≤ K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * 1 * α := by gcongr
        _ = K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * α := by ring
    calc ‖Wp - Ap‖
        ≤ K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * (u ^ ν / (1 + u ^ ν)) * (α + Real.log t / t) :=
          hW_sub_A_cpow
      _ = K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * (u ^ ν / (1 + u ^ ν)) * α +
          K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * ((u ^ ν / (1 + u ^ ν)) * (Real.log t / t)) := by
          ring
      _ ≤ K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * α +
          K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * ((u ^ ν / (1 + u ^ ν)) * (Real.log t / t)) :=
          add_le_add hp3_1 le_rfl
  change ‖z * D * Wp - Ap‖ ≤ _
  rw [hdecomp]
  have h1p_nn : 0 ≤ (1 + u ^ ν) ^ (-(1 + 1 / ν)) := by positivity
  have hαp_nn : 0 ≤ α ^ ν := Real.rpow_nonneg hα_pos.le ν
  have hlt_nn : 0 ≤ (u ^ ν / (1 + u ^ ν)) * (Real.log t / t) := by positivity
  let C_tot : ℝ := max K₁ (max K₂ K₃)
  have hsum_le :
      (‖(z - 1) * D * Wp‖ + ‖(D - 1) * Wp‖) + ‖Wp - Ap‖ ≤
        K₁ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * α +
        K₂ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * α ^ ν +
        K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * ((u ^ ν / (1 + u ^ ν)) * (Real.log t / t)) :=
    (add_le_add (add_le_add hp1 hp2) hp3).trans_eq (by dsimp only [K₁, K₃]; ring)
  calc ‖(z - 1) * D * Wp + (D - 1) * Wp + (Wp - Ap)‖
      ≤ ‖(z - 1) * D * Wp + (D - 1) * Wp‖ + ‖Wp - Ap‖ := norm_add_le _ _
    _ ≤ (‖(z - 1) * D * Wp‖ + ‖(D - 1) * Wp‖) + ‖Wp - Ap‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ K₁ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * α +
        K₂ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * α ^ ν +
        K₃ * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * ((u ^ ν / (1 + u ^ ν)) * (Real.log t / t)) := hsum_le
    _ ≤ C_tot * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * α +
        C_tot * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * α ^ ν +
        C_tot * (1 + u ^ ν) ^ (-(1 + 1 / ν)) * ((u ^ ν / (1 + u ^ ν)) * (Real.log t / t)) :=
        add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left K₁ (max K₂ K₃)) h1p_nn) hα_pos.le)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                ((le_max_left K₂ K₃).trans (le_max_right K₁ (max K₂ K₃))) h1p_nn) hαp_nn))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              ((le_max_right K₂ K₃).trans (le_max_right K₁ (max K₂ K₃))) h1p_nn) hlt_nn)
    _ = C_tot * (1 + u ^ ν) ^ (-(1 + 1 / ν)) *
        (α + α ^ ν + (u ^ ν / (1 + u ^ ν)) * (Real.log t / t)) := by
        rw [← mul_add, ← mul_add]

private lemma charFun_sub_limitMeasure_bound {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ}
    {L δ : ℝ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) :
    ∃ C_tot : ℝ, 0 < C_tot ∧ ∀ᶠ t in atTop,
      Real.exp 1 < t ∧ (t / Real.log t) * mbpSurvivalProb P t ≤ 1 / 2 ∧
      ∀ u ∈ Ioc (0 : ℝ) (t / Real.log t),
        ‖charFun (scaledMQPMeasure P t) u - charFun (limitMeasure ν) u‖ ≤
          C_tot * (1 + u ^ ν) ^ (-(1 + 1 / ν)) *
            (u * mbpSurvivalProb P t + (u * mbpSurvivalProb P t) ^ ν +
              (u ^ ν / (1 + u ^ ν)) * (Real.log t / t)) := by
  have hν0 : 0 < ν := h.nu_pos; have hν1 : ν < 1 := h.nu_lt_one; have ha0 : 0 < a 0 := h.a_zero_pos
  let c₀ : ℝ := 1 / a 0 + 1 / ν
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  let κ : ℝ := Real.cos (Real.pi * ν / 2)
  have hκ : 0 < κ :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  obtain ⟨C_q, C_q2, _, hC_q, hC_q2, _, hqp_err, hqp_ub, _, hTq_lim⟩ :=
    survivalProb_bounds_of_delta_eq hP hcrit h hδ
  obtain ⟨C₁, C₂, hC₁, hC₂, hmho_all⟩ :=
    h.norm_complexSecondOrderDrift_le_of_delta_eq hP hcrit hδ
  let M₁ : ℝ := ‖(ν : ℂ)‖ * Real.exp (Real.log 2 * |(ν : ℂ).re - 1| +
    Real.pi / 2 * |(ν : ℂ).im|)
  let M₂ : ℝ := ‖(-(1 + 1 / ν : ℂ))‖ * Real.exp (Real.log 2 * |(-(1 + 1 / ν : ℂ)).re - 1| +
    Real.pi / 2 * |(-(1 + 1 / ν : ℂ)).im|)
  have hM₂_nn : 0 ≤ M₂ := by positivity
  let C_W : ℝ := max M₁ (C_q + 2 * C₁ * C_q2 / c₀)
  have hC_W : 0 < C_W := lt_of_lt_of_le (by positivity) (le_max_right M₁ _)
  let C_A : ℝ := κ ^ (-(1 + 1 / ν))
  have hC_A : 0 < C_A := Real.rpow_pos_of_pos hκ _
  let K₁ : ℝ := C_A * (1 + M₂ / 2) * (1 + 2 * a 0 / ν) + C_A * (M₂ * C_W / κ)
  let K₂ : ℝ := C_A * (1 + M₂ / 2) * (2 * a 0 / ν)
  let K₃ : ℝ := C_A * (M₂ * C_W / κ)
  let C_tot : ℝ := max K₁ (max K₂ K₃)
  have hC_tot : 0 < C_tot := lt_of_lt_of_le (by positivity) (le_max_left K₁ _)
  have hlog_div : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hCq_small : ∀ᶠ t in atTop, C_q * (Real.log t / t) ≤ 1 :=
    (hlog_div.const_mul C_q).eventually_le_const (by norm_num)
  have hTq_half : ∀ᶠ t in atTop, (t / Real.log t) * mbpSurvivalProb P t ≤ 1 / 2 :=
    hTq_lim.eventually_le_const (by norm_num)
  have hζ_half : ∀ᶠ t in atTop,
      (C_W / κ) * ((t / Real.log t) * mbpSurvivalProb P t + Real.log t / t) ≤ 1 / 2 := by
    have hlim : Tendsto (fun t : ℝ ↦
        (C_W / κ) * ((t / Real.log t) * mbpSurvivalProb P t + Real.log t / t)) atTop (𝓝 0) := by
      simpa using (hTq_lim.add hlog_div).const_mul (C_W / κ)
    exact hlim.eventually_le_const (by norm_num)
  refine ⟨C_tot, hC_tot, ?_⟩
  filter_upwards [eventually_gt_atTop (Real.exp 1), eventually_ge_atTop (1 + C₂ * C_q2),
    hqp_err, hqp_ub, hCq_small, hTq_half, hζ_half] with
    t htexp ht_log_sq hp_err hqp_le hCq_le1 hTq_le hζ_le
  have hlog1 : 1 < Real.log t := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) htexp
  have ht1 : 1 ≤ t := (Real.one_le_exp zero_le_one).trans htexp.le
  exact ⟨htexp, hTq_le, fun u hu ↦
    charFun_sub_limitMeasure_pointwise hP hcrit h hδ hC₁ hC₂ hmho_all ht1 hlog1 ht_log_sq
      hp_err hqp_le hCq_le1 hTq_le hζ_le hu.1 hu.2⟩

/-! ### 4. Integrability and integral bound on `(0, T(t)]` -/

private lemma integrableOn_rpow_one_add_inv {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    IntegrableOn (fun u : ℝ ↦ (1 + u ^ ν) ^ (-(1 + 1 / ν))) (Ioi 0) volume ∧
      IntegrableOn (fun u : ℝ ↦ (1 + u ^ ν) ^ (-(1 + 1 / ν)) * u ^ (ν - 1)) (Ioi 0) volume := by
  let g₁ : ℝ → ℝ := fun u ↦ (1 + u ^ ν) ^ (-(1 + 1 / ν))
  let g₂ : ℝ → ℝ := fun u ↦ (1 + u ^ ν) ^ (-(1 + 1 / ν)) * u ^ (ν - 1)
  have hg₁_meas : AEStronglyMeasurable g₁ volume :=
    ((measurable_const.add (measurable_id.pow_const ν)).pow_const (-(1 +
      1 / ν))).aestronglyMeasurable
  have hg₂_meas : AEStronglyMeasurable g₂ volume :=
    hg₁_meas.mul (measurable_id.pow_const (ν - 1)).aestronglyMeasurable
  have hg₁_Ioc : IntegrableOn g₁ (Ioc 0 1) volume := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      hg₁_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h1le : 1 ≤ 1 + u ^ ν := by linarith [Real.rpow_nonneg hu.1.le ν]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc (1 + u ^ ν) ^ (-(1 + 1 / ν))
        ≤ (1 : ℝ) ^ (-(1 + 1 / ν)) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one h1le (neg_nonpos.mpr (by positivity))
      _ = 1 := Real.one_rpow _
  have hg₁_Ioi : IntegrableOn g₁ (Ioi 1) volume := by
    have hpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (-(ν + 1))) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hpow_int.mono' hg₁_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hup_pos : 0 < u ^ ν := Real.rpow_pos_of_pos hu0 ν
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc (1 + u ^ ν) ^ (-(1 + 1 / ν))
        ≤ (u ^ ν) ^ (-(1 + 1 / ν)) :=
          Real.rpow_le_rpow_of_nonpos hup_pos (by linarith) (neg_nonpos.mpr (by positivity))
      _ = u ^ (ν * (-(1 + 1 / ν))) := (Real.rpow_mul hu0.le _ _).symm
      _ = u ^ (-(ν + 1)) := by congr 1; field_simp [hν0.ne']
  have hg₂_Ioc : IntegrableOn g₂ (Ioc 0 1) volume := by
    have hpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (ν - 1)) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hpow_int.mono' hg₂_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h1le : 1 ≤ 1 + u ^ ν := by linarith [Real.rpow_nonneg hu.1.le ν]
    have hg₁_le1 : (1 + u ^ ν) ^ (-(1 + 1 / ν)) ≤ 1 := by
      calc (1 + u ^ ν) ^ (-(1 + 1 / ν))
          ≤ (1 : ℝ) ^ (-(1 + 1 / ν)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one h1le (neg_nonpos.mpr (by positivity))
        _ = 1 := Real.one_rpow _
    have hnn1 : 0 ≤ (1 + u ^ ν) ^ (-(1 + 1 / ν)) := Real.rpow_nonneg (by positivity) _
    have hnn2 : 0 ≤ u ^ (ν - 1) := Real.rpow_nonneg hu.1.le _
    rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
    exact mul_le_of_le_one_left hnn2 hg₁_le1
  have hg₂_Ioi : IntegrableOn g₂ (Ioi 1) volume := by
    have hpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hpow_int.mono' hg₂_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hup_pos : 0 < u ^ ν := Real.rpow_pos_of_pos hu0 ν
    have hnn1 : 0 ≤ (1 + u ^ ν) ^ (-(1 + 1 / ν)) := Real.rpow_nonneg (by positivity) _
    have hnn2 : 0 ≤ u ^ (ν - 1) := Real.rpow_nonneg hu0.le _
    rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
    calc (1 + u ^ ν) ^ (-(1 + 1 / ν)) * u ^ (ν - 1)
        ≤ (u ^ ν) ^ (-(1 + 1 / ν)) * u ^ (ν - 1) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hup_pos (by linarith) (neg_nonpos.mpr (by positivity)))
            hnn2
      _ = u ^ (-(ν + 1)) * u ^ (ν - 1) := by
          rw [← Real.rpow_mul hu0.le]
          congr 2
          field_simp [hν0.ne']
      _ = u ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hu0]
          congr 1
          ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact ⟨hg₁_Ioc.union hg₁_Ioi, hg₂_Ioc.union hg₂_Ioi⟩

private lemma integral_charFun_sub_div_le {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ}
    {L δ : ℝ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) :
    ∃ C_int : ℝ, 0 ≤ C_int ∧ ∀ᶠ t in atTop,
      0 < t / Real.log t ∧
      IntegrableOn
        (fun u : ℝ ↦ ‖charFun (scaledMQPMeasure P t) u - charFun (limitMeasure ν) u‖ / u)
        (Ioc 0 (t / Real.log t)) ∧
      ∫ u in Ioc 0 (t / Real.log t),
        ‖charFun (scaledMQPMeasure P t) u - charFun (limitMeasure ν) u‖ / u ≤
        C_int * (Real.log t / t) := by
  have hν0 : 0 < ν := h.nu_pos
  have hν1 : ν < 1 := h.nu_lt_one
  let g₁ : ℝ → ℝ := fun u ↦ (1 + u ^ ν) ^ (-(1 + 1 / ν))
  let g₂ : ℝ → ℝ := fun u ↦ (1 + u ^ ν) ^ (-(1 + 1 / ν)) * u ^ (ν - 1)
  obtain ⟨hg₁_int, hg₂_int⟩ := integrableOn_rpow_one_add_inv hν0 hν1
  let I₁ : ℝ := ∫ u in Ioi (0 : ℝ), g₁ u
  let I₂ : ℝ := ∫ u in Ioi (0 : ℝ), g₂ u
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    Real.rpow_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hu.le _)) _
  have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hu.le _)) _)
      (Real.rpow_nonneg hu.le _)
  obtain ⟨_, C_q2, C_q4, _, hC_q2, hC_q4, _, hqp_ub, hq_ub, _⟩ :=
    survivalProb_bounds_of_delta_eq hP hcrit h hδ
  obtain ⟨C_tot, hC_tot, hcf_bnd⟩ := charFun_sub_limitMeasure_bound hP hcrit h hδ
  let C_int : ℝ := C_tot * (C_q4 * I₁ + (C_q2 + 1) * I₂)
  have hC_int_nn : 0 ≤ C_int := by positivity
  refine ⟨C_int, hC_int_nn, ?_⟩
  filter_upwards [hcf_bnd, hqp_ub, hq_ub] with t ⟨htexp, _, hpt⟩ hqp_le hq_le
  have hlog1 : 1 < Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) htexp
  have ht0 : 0 < t := zero_lt_one.trans ((Real.one_le_exp zero_le_one).trans_lt htexp)
  let T : ℝ := t / Real.log t
  have hT_pos : 0 < T := div_pos ht0 (by linarith)
  let q : ℝ := mbpSurvivalProb P t
  have hq_pos : 0 < q := hP.mbpSurvivalProb_pos ht0.le
  let h_dom : ℝ → ℝ := fun u ↦ C_tot * (q * g₁ u + (q ^ ν + Real.log t / t) * g₂ u)
  have hh_int_Ioi : IntegrableOn h_dom (Ioi 0) volume :=
    ((hg₁_int.const_mul q).add (hg₂_int.const_mul (q ^ ν + Real.log t / t))).const_mul C_tot
  have hh_int_Ioc : IntegrableOn h_dom (Ioc 0 T) volume := hh_int_Ioi.mono_set Ioc_subset_Ioi_self
  have hpt_dom : ∀ u ∈ Ioc (0 : ℝ) T,
      ‖charFun (scaledMQPMeasure P t) u - charFun (limitMeasure ν) u‖ / u ≤ h_dom u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have h1 := hpt u hu
    have hdiv1 : (1 + u ^ ν) ^ (-(1 + 1 / ν)) * (u * q) / u = q * g₁ u := by
      dsimp only [g₁]
      field_simp [hu0.ne']
    have hdiv2 : (1 + u ^ ν) ^ (-(1 + 1 / ν)) * (u * q) ^ ν / u = q ^ ν * g₂ u := by
      dsimp only [g₂]
      rw [Real.mul_rpow hu0.le hq_pos.le, Real.rpow_sub hu0, Real.rpow_one]
      ring
    have hdiv3 : (1 + u ^ ν) ^ (-(1 + 1 / ν)) *
        ((u ^ ν / (1 + u ^ ν)) * (Real.log t / t)) / u ≤ (Real.log t / t) * g₂ u := by
      dsimp only [g₂]
      have h1u : 1 ≤ 1 + u ^ ν := by linarith [Real.rpow_nonneg hu0.le ν]
      have hfrac : u ^ ν / (1 + u ^ ν) ≤ u ^ ν := div_le_self (Real.rpow_nonneg hu0.le ν) h1u
      calc (1 + u ^ ν) ^ (-(1 + 1 / ν)) * ((u ^ ν / (1 + u ^ ν)) * (Real.log t / t)) / u
          ≤ (1 + u ^ ν) ^ (-(1 + 1 / ν)) * (u ^ ν * (Real.log t / t)) / u := by
            gcongr
        _ = (Real.log t / t) * ((1 + u ^ ν) ^ (-(1 + 1 / ν)) * (u ^ ν / u)) := by ring
        _ = (Real.log t / t) * ((1 + u ^ ν) ^ (-(1 + 1 / ν)) * u ^ (ν - 1)) := by
            rw [Real.rpow_sub hu0, Real.rpow_one]
    calc ‖charFun (scaledMQPMeasure P t) u - charFun (limitMeasure ν) u‖ / u
        ≤ C_tot * ((1 + u ^ ν) ^ (-(1 + 1 / ν)) * (u * q) / u +
            (1 + u ^ ν) ^ (-(1 + 1 / ν)) * (u * q) ^ ν / u +
            (1 + u ^ ν) ^ (-(1 + 1 / ν)) *
              ((u ^ ν / (1 + u ^ ν)) * (Real.log t / t)) / u) := by
          have hlin : C_tot * (1 + u ^ ν) ^ (-(1 + 1 / ν)) *
              (u * q + (u * q) ^ ν + (u ^ ν / (1 + u ^ ν)) * (Real.log t / t)) / u =
              C_tot * ((1 + u ^ ν) ^ (-(1 + 1 / ν)) * (u * q) / u +
                (1 + u ^ ν) ^ (-(1 + 1 / ν)) * (u * q) ^ ν / u +
                (1 + u ^ ν) ^ (-(1 + 1 / ν)) *
                  ((u ^ ν / (1 + u ^ ν)) * (Real.log t / t)) / u) := by ring
          rw [← hlin]
          exact div_le_div_of_nonneg_right h1 hu0.le
      _ ≤ C_tot * (q * g₁ u + q ^ ν * g₂ u + (Real.log t / t) * g₂ u) := by
          rw [hdiv1, hdiv2]
          gcongr
      _ = h_dom u := by dsimp only [h_dom]; ring
  have hf_meas : AEStronglyMeasurable
      (fun u : ℝ ↦ ‖charFun (scaledMQPMeasure P t) u - charFun (limitMeasure ν) u‖ / u)
      (volume.restrict (Ioc 0 T)) := by
    have _ := isProbabilityMeasure_scaledMQPMeasure hP hcrit ht0.le
    have _ := isProbabilityMeasure_limitMeasure hν0 hν1
    have hcont : ContinuousOn
        (fun u : ℝ ↦ ‖charFun (scaledMQPMeasure P t) u - charFun (limitMeasure ν) u‖ / u)
        (Ioc 0 T) :=
      ((continuous_charFun.sub continuous_charFun).norm.continuousOn).div continuousOn_id
        fun u hu ↦ hu.1.ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hf_int : IntegrableOn
      (fun u : ℝ ↦ ‖charFun (scaledMQPMeasure P t) u - charFun (limitMeasure ν) u‖ / u)
      (Ioc 0 T) volume := by
    refine hh_int_Ioc.mono' hf_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hu.1.le)]
    exact hpt_dom u hu
  refine ⟨hT_pos, hf_int, ?_⟩
  have hmono1 : ∫ u in Ioc 0 T,
      ‖charFun (scaledMQPMeasure P t) u - charFun (limitMeasure ν) u‖ / u ≤
      ∫ u in Ioc 0 T, h_dom u :=
    setIntegral_mono_on hf_int hh_int_Ioc measurableSet_Ioc hpt_dom
  have hmono2 : ∫ u in Ioc 0 T, h_dom u ≤ ∫ u in Ioi 0, h_dom u := by
    refine setIntegral_mono_set hh_int_Ioi ?_ (ae_of_all _ Ioc_subset_Ioi_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    dsimp only [h_dom, g₁, g₂]
    have h1 : 0 ≤ (1 + u ^ ν) ^ (-(1 + 1 / ν)) :=
      Real.rpow_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hu.le _)) _
    have h2 : 0 ≤ u ^ (ν - 1) := Real.rpow_nonneg hu.le _
    have hlog_nn : 0 ≤ Real.log t := by linarith
    positivity
  have h_eval : ∫ u in Ioi 0, h_dom u = C_tot * (q * I₁ + (q ^ ν + Real.log t / t) * I₂) := by
    dsimp only [h_dom]
    rw [integral_const_mul, integral_add (hg₁_int.const_mul q)
      (hg₂_int.const_mul (q ^ ν + Real.log t / t)), integral_const_mul, integral_const_mul]
  have hqp_log : q ^ ν ≤ C_q2 * (Real.log t / t) := by
    have h1t : 1 / t ≤ Real.log t / t := div_le_div_of_nonneg_right hlog1.le ht0.le
    calc q ^ ν ≤ C_q2 / t := hqp_le
      _ = C_q2 * (1 / t) := by ring
      _ ≤ C_q2 * (Real.log t / t) := mul_le_mul_of_nonneg_left h1t hC_q2.le
  calc ∫ u in Ioc 0 T, ‖charFun (scaledMQPMeasure P t) u - charFun (limitMeasure ν) u‖ / u
      ≤ ∫ u in Ioi 0, h_dom u := hmono1.trans hmono2
    _ = C_tot * (q * I₁ + (q ^ ν + Real.log t / t) * I₂) := h_eval
    _ ≤ C_tot * ((C_q4 * (Real.log t / t)) * I₁ +
          (C_q2 * (Real.log t / t) + Real.log t / t) * I₂) := by
        gcongr
    _ = C_int * (Real.log t / t) := by dsimp only [C_int]; ring

/-! ### 5. Main Berry–Esseen theorems and Corollary (`\label{MyCor}`, `(1.24)`) -/

/-- Global uniform Berry–Esseen convergence rate under Basic assumptions and `(1.12)`
($\delta = \Lambda$): there exists $C > 0$ such that eventually as $t \to \infty$,
$|D(t; x) - D(x)| \le C \frac{\ln t}{t}$ for all $x \in \mathbb{R}$. -/
theorem HasRemainderRepresentation.exists_abs_scaledMQPCdf_sub_limitCdf_le_of_delta_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ x : ℝ,
      |scaledMQPCdf P t x - limitCdf ν x| ≤ C * (Real.log t / t) := by
  have hν0 : 0 < ν := h.nu_pos
  have hν1 : ν < 1 := h.nu_lt_one
  have _ := isProbabilityMeasure_limitMeasure hν0 hν1
  obtain ⟨M, hM, h_lip⟩ := lipschitzWith_limitCdf hν0 hν1
  have h_cdf_lip : ∀ u v : ℝ, |cdf (limitMeasure ν) u - cdf (limitMeasure ν) v| ≤ M * |u - v| := by
    simpa only [← limitCdf_def] using h_lip
  obtain ⟨C_int, hC_int, hint_bnd⟩ := integral_charFun_sub_div_le hP hcrit h hδ
  let C : ℝ := 2 / Real.pi * C_int + 24 * M / Real.pi + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_gt_atTop (Real.exp 1), hint_bnd] with t htexp ⟨hT_pos, hint, hbnd⟩
  have ht0 : 0 < t := zero_lt_one.trans ((Real.one_le_exp zero_le_one).trans_lt htexp)
  have hlog1 : 1 < Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) htexp
  have hlog_pos : 0 < Real.log t := by linarith
  have _ := isProbabilityMeasure_scaledMQPMeasure hP hcrit ht0.le
  intro x
  have hesseen :
      |cdf (scaledMQPMeasure P t) x - cdf (limitMeasure ν) x| ≤
        2 / Real.pi *
            (∫ u in Set.Ioc 0 (t / Real.log t),
              ‖charFun (scaledMQPMeasure P t) u - charFun (limitMeasure ν) u‖ / u) +
          24 * M / (Real.pi * (t / Real.log t)) :=
    ProbabilityTheory.abs_cdf_sub_cdf_le_of_integrableOn_Ioc
      (scaledMQPMeasure P t) (limitMeasure ν) hM h_cdf_lip hT_pos hint x
  rw [cdf_scaledMQPMeasure_eq, ← limitCdf_def] at hesseen
  have hT_inv : 24 * M / (Real.pi * (t / Real.log t)) = (24 * M / Real.pi) * (Real.log t / t) := by
    field_simp [Real.pi_ne_zero, ht0.ne', hlog_pos.ne']
  rw [hT_inv] at hesseen
  have hlogt_nn : 0 ≤ Real.log t / t := div_nonneg hlog_pos.le ht0.le
  calc |scaledMQPCdf P t x - limitCdf ν x|
      ≤ 2 / Real.pi * (C_int * (Real.log t / t)) + (24 * M / Real.pi) * (Real.log t / t) :=
        hesseen.trans (add_le_add (mul_le_mul_of_nonneg_left hbnd (by positivity)) le_rfl)
    _ = (2 / Real.pi * C_int + 24 * M / Real.pi) * (Real.log t / t) := by ring
    _ ≤ C * (Real.log t / t) := by
        gcongr
        linarith

/-- Corollary (`\label{MyCor}`, `(1.24)`): under the Basic assumptions and `(1.12)`
($\delta = \Lambda$),
$$\sup_{x \in (0, \infty)} |D(t; x) - D(x)| = \mathcal{O}\!\left(\frac{\ln t}{t}\right)$$
as $t \to \infty$. -/
theorem HasRemainderRepresentation.sSup_scaledMQPCdf_sub_limitCdf_isBigO_of_delta_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) :
    (fun t : ℝ ↦ sSup ((fun x : ℝ ↦ |scaledMQPCdf P t x - limitCdf ν x|) '' Ioi (0 : ℝ)))
      =O[atTop] fun t : ℝ ↦ Real.log t / t := by
  obtain ⟨C, hC_pos, h_unif⟩ :=
    h.exists_abs_scaledMQPCdf_sub_limitCdf_le_of_delta_eq hP hcrit hδ
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), h_unif] with t ht1 ht_unif
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog_nn : 0 ≤ Real.log t / t := div_nonneg (Real.log_nonneg ht1.le) ht0.le
  have hC_nn : 0 ≤ C * (Real.log t / t) := mul_nonneg hC_pos.le hlog_nn
  let S : Set ℝ := (fun x : ℝ ↦ |scaledMQPCdf P t x - limitCdf ν x|) '' Ioi (0 : ℝ)
  have hS_ne : S.Nonempty := ⟨|scaledMQPCdf P t 1 - limitCdf ν 1|, 1, zero_lt_one, rfl⟩
  have hS_nn : 0 ≤ sSup S := Real.sSup_nonneg fun y ⟨x, _, hxy⟩ ↦ hxy ▸ abs_nonneg _
  have hS_le : sSup S ≤ C * (Real.log t / t) :=
    csSup_le hS_ne fun y ⟨x, _, hxy⟩ ↦ hxy ▸ ht_unif x
  change ‖sSup S‖ ≤ C * ‖Real.log t / t‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hS_nn, abs_of_nonneg hlog_nn]
  exact hS_le

/-- Pointwise convergence of the normalized Markov $Q$-process CDF $D(t; x) \to D(x)$ as
$t \to \infty$ for every $x \in \mathbb{R}$ under Basic assumptions and `(1.12)`. -/
theorem HasRemainderRepresentation.tendsto_scaledMQPCdf_of_delta_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ scaledMQPCdf P t x) atTop (𝓝 (limitCdf ν x)) := by
  obtain ⟨C, _, h_unif⟩ := h.exists_abs_scaledMQPCdf_sub_limitCdf_le_of_delta_eq hP hcrit hδ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlog_div : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlim : Tendsto (fun t : ℝ ↦ C * (Real.log t / t)) atTop (𝓝 0) := by
    simpa using hlog_div.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [h_unif] with t ht
  simpa only [Real.norm_eq_abs] using ht x

end Papers.arxiv_2108_12180

end

end
