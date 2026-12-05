/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongho Chae, In-Jee Jeong, "Preservation of log-Hölder coefficients of the vorticity in the
transport equation", arXiv:2104.11484, https://arxiv.org/abs/2104.11484, DOI:
https://doi.org/10.1016/j.jde.2022.11.017. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2104_11484.Euler3D
public import Papers.arxiv_2104_11484.Transport

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Integral Dichotomy and Limit–Integral Interchange Counterexamples (`arXiv:2104.11484`)

Radial integral convergence/divergence thresholds and counterexamples accompanying the
formalization of Dongho Chae and In-Jee Jeong, *Preservation of log-Hölder coefficients of the
vorticity in the transport equation* (`arXiv:2104.11484`, J. Differential Equations, 2023):

1. **Radial log-Hölder integral dichotomy (`tendsto_integral_inv_mul_log_rpow_atTop`,
   `tendsto_integral_inv_mul_log_rpow_nhdsGT`, `integrableOn_inv_mul_log_rpow`)**:
   Explicit proof that $\int_\varepsilon^{e^{-1}} r^{-1} (\log(1/r))^{-\gamma}\,dr \to +\infty$
   as $\varepsilon \to 0^+$ for all $\gamma \le 1$, whereas for $\gamma > 1$ it converges to
   $(\gamma - 1)^{-1}$ and the integrand is Lebesgue integrable on $(0, e^{-1}]$.
2. **Counterexamples for the unguarded $\lim_{r \to 0} \sup$–integral interchange
   (`exists_sup_integral_interchange_counterexample` and
   `exists_curl_flow_vorr_counterexample`)**:
   First, an explicit nonnegative continuous family $K(\tau, x)$ showing that
   $\int_0^1 \lim_{r \to 0} \sup_{B_r(0)} K(\tau, x)\,d\tau = 0 \neq 1 =
   \lim_{r \to 0} \sup_{B_r(0)} \int_0^1 K(\tau, x)\,d\tau$. Second, a genuine divergence-free
   $L^1(0, 1; \mathrm{Lip}(\mathbb{R}^3))$ velocity field $u$ with vorticity
   $\omega = \nabla \times u$ and Carathéodory flow $\varphi$ for which every pointwise
   log-Hölder stretching factor vanishes identically on $[0, 1]$, yet the integral-inside
   stretching quotient diverges to $+\infty$ for all $\gamma > 3/2$.

## Main declarations

* `Papers.arxiv_2104_11484.tendsto_integral_inv_mul_log_rpow_atTop`
* `Papers.arxiv_2104_11484.tendsto_integral_inv_mul_log_rpow_nhdsGT`
* `Papers.arxiv_2104_11484.integrableOn_inv_mul_log_rpow`
* `Papers.arxiv_2104_11484.exists_sup_integral_interchange_counterexample`
* `Papers.arxiv_2104_11484.exists_curl_flow_vorr_counterexample`

## Source correspondence

* `main.tex`:
  * Remark 1.3 (lines 333–337): `tendsto_integral_inv_mul_log_rpow_atTop`,
    `tendsto_integral_inv_mul_log_rpow_nhdsGT`, `integrableOn_inv_mul_log_rpow`.
  * Section 2, Proof of Theorem 1.3 (``, lines 477–484):
    `exists_sup_integral_interchange_counterexample`, `exists_curl_flow_vorr_counterexample`.

## Formalization Notes

Documents and provides compiling counterexamples for the unguarded limit–integral interchange in
`\eqref{vorr}` of Theorem 1.3 (`README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_11484

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Radial integral dichotomy (`γ ≤ 1` vs. `γ > 1`) -/

section RadialDichotomy

private lemma log_one_div_pos_of_le_exp {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ Real.exp (-1)) :
    0 < Real.log (1 / r) := by
  rw [one_div, Real.log_inv]
  have hle := (Real.log_le_log hr_pos hr_le).trans_eq (Real.log_exp (-1))
  linarith

private lemma continuousOn_inv_mul_log_rpow {γ ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (Real.exp (-1))) :
    ContinuousOn (fun r : ℝ ↦ (r * (Real.log (1 / r)) ^ γ)⁻¹) (Icc ε (Real.exp (-1))) := by
  intro r hr
  have hr_pos : 0 < r := hε.1.trans_le hr.1
  have hlog_pos : 0 < Real.log (1 / r) := log_one_div_pos_of_le_exp hr_pos hr.2
  refine ContinuousAt.continuousWithinAt ?_
  have hlog_cont : ContinuousAt (fun s ↦ Real.log (1 / s)) r :=
    (Real.continuousAt_log (one_div_pos.mpr hr_pos).ne').comp
      (continuousAt_const.div continuousAt_id hr_pos.ne')
  have hmul_ne : r * (Real.log (1 / r)) ^ γ ≠ 0 :=
    mul_ne_zero hr_pos.ne' (Real.rpow_pos_of_pos hlog_pos γ).ne'
  exact (continuousAt_id.mul
    (hlog_cont.rpow continuousAt_const (Or.inl hlog_pos.ne'))).inv₀ hmul_ne

private lemma integral_inv_mul_log_rpow_eq_of_ne_one {γ ε : ℝ} (hγ_ne : γ ≠ 1)
    (hε : ε ∈ Ioo (0 : ℝ) (Real.exp (-1))) :
    (∫ r in ε..(Real.exp (-1)), (r * (Real.log (1 / r)) ^ γ)⁻¹) =
      ((Real.log (1 / ε)) ^ (1 - γ) - 1) / (1 - γ) := by
  have h1mγ_ne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ_ne.symm
  let F : ℝ → ℝ := fun r ↦ -((Real.log (1 / r)) ^ (1 - γ) / (1 - γ))
  have hderiv : ∀ r ∈ uIcc ε (Real.exp (-1)),
      HasDerivAt F (r * (Real.log (1 / r)) ^ γ)⁻¹ r := by
    intro r hr
    rw [uIcc_of_le hε.2.le] at hr
    have hr_pos : 0 < r := hε.1.trans_le hr.1
    have hlog_pos : 0 < Real.log (1 / r) := log_one_div_pos_of_le_exp hr_pos hr.2
    have h1_deriv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(1 / r ^ 2)) r := by
      simpa [one_div] using hasDerivAt_inv hr_pos.ne'
    have h2_deriv : HasDerivAt (fun s : ℝ ↦ Real.log (1 / s)) (-(1 / r)) r := by
      have h := h1_deriv.log (one_div_pos.mpr hr_pos).ne'
      convert h using 1
      field_simp [hr_pos.ne']
    have h3_deriv : HasDerivAt (fun s : ℝ ↦ (Real.log (1 / s)) ^ (1 - γ))
        ((1 - γ) * (Real.log (1 / r)) ^ (-γ) * (-(1 / r))) r := by
      have h := h2_deriv.rpow_const (p := 1 - γ) (Or.inl hlog_pos.ne')
      convert h using 1
      ring_nf
    have h4_deriv := (h3_deriv.div_const (1 - γ)).neg
    convert h4_deriv using 1
    rw [Real.rpow_neg hlog_pos.le]
    field_simp [hr_pos.ne', h1mγ_ne, (Real.rpow_pos_of_pos hlog_pos γ).ne']
  have hcont : ContinuousOn (fun r ↦ (r * (Real.log (1 / r)) ^ γ)⁻¹) (uIcc ε (Real.exp (-1))) := by
    rw [uIcc_of_le hε.2.le]
    exact continuousOn_inv_mul_log_rpow hε
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [F, one_div, ← Real.exp_neg, neg_neg, Real.log_exp, Real.one_rpow]
  ring

/-- **Radial log-Hölder integral divergence:** for $\gamma \le 1$,
$$\int_\varepsilon^{e^{-1}} \frac{1}{r (\log(1/r))^\gamma}\,dr \longrightarrow +\infty
  \qquad \text{as } \varepsilon \to 0^+.$$ -/
theorem tendsto_integral_inv_mul_log_rpow_atTop {γ : ℝ} (hγ1 : γ ≤ 1) :
    Tendsto (fun ε : ℝ ↦ ∫ r in ε..(Real.exp (-1)), (r * (Real.log (1 / r)) ^ γ)⁻¹)
      (𝓝[>] 0) atTop := by
  have he_pos : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
  have hformula : ∀ ε ∈ Ioo (0 : ℝ) (Real.exp (-1)),
      (∫ r in ε..(Real.exp (-1)), (r * (Real.log (1 / r)) ^ γ)⁻¹) =
        if γ = 1 then Real.log (Real.log (1 / ε))
        else ((Real.log (1 / ε)) ^ (1 - γ) - 1) / (1 - γ) := by
    intro ε hε
    split_ifs with h1
    · subst h1
      let F : ℝ → ℝ := fun r ↦ -Real.log (Real.log (1 / r))
      have hderiv : ∀ r ∈ uIcc ε (Real.exp (-1)),
          HasDerivAt F (r * (Real.log (1 / r)) ^ (1 : ℝ))⁻¹ r := by
        intro r hr
        rw [uIcc_of_le hε.2.le] at hr
        have hr_pos : 0 < r := hε.1.trans_le hr.1
        have hlog_pos : 0 < Real.log (1 / r) := log_one_div_pos_of_le_exp hr_pos hr.2
        have h1_deriv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(1 / r ^ 2)) r := by
          simpa [one_div] using hasDerivAt_inv hr_pos.ne'
        have h2_deriv : HasDerivAt (fun s : ℝ ↦ Real.log (1 / s)) (-(1 / r)) r := by
          have h := h1_deriv.log (one_div_pos.mpr hr_pos).ne'
          convert h using 1
          field_simp [hr_pos.ne']
        have h3_deriv : HasDerivAt F ((r * Real.log (1 / r))⁻¹) r := by
          have h := (h2_deriv.log hlog_pos.ne').neg
          convert h using 1
          field_simp [hr_pos.ne', hlog_pos.ne']
        simpa [Real.rpow_one] using h3_deriv
      have hcont : ContinuousOn (fun r ↦ (r * (Real.log (1 / r)) ^ (1 : ℝ))⁻¹)
          (uIcc ε (Real.exp (-1))) := by
        rw [uIcc_of_le hε.2.le]
        exact continuousOn_inv_mul_log_rpow hε
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      simp only [F, one_div, ← Real.exp_neg, neg_neg, Real.log_exp, Real.log_one, neg_zero,
        zero_sub, neg_neg]
    · exact integral_inv_mul_log_rpow_eq_of_ne_one h1 hε
  have hinv : Tendsto (fun ε : ℝ ↦ 1 / ε) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have htend_rhs : Tendsto
      (fun ε : ℝ ↦ if γ = 1 then Real.log (Real.log (1 / ε))
        else ((Real.log (1 / ε)) ^ (1 - γ) - 1) / (1 - γ))
      (𝓝[>] 0) atTop := by
    split_ifs with h1
    · exact Real.tendsto_log_atTop.comp hlog
    · have h1mγ_pos : 0 < 1 - γ := sub_pos.mpr (lt_of_le_of_ne hγ1 h1)
      have hpow : Tendsto (fun ε : ℝ ↦ (Real.log (1 / ε)) ^ (1 - γ)) (𝓝[>] 0) atTop :=
        (tendsto_rpow_atTop h1mγ_pos).comp hlog
      have hsub : Tendsto (fun ε : ℝ ↦ (Real.log (1 / ε)) ^ (1 - γ) - 1) (𝓝[>] 0) atTop :=
        hpow.atTop_add tendsto_const_nhds
      exact hsub.atTop_div_const h1mγ_pos
  refine htend_rhs.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT he_pos] with ε hε
  exact (hformula ε hε).symm

/-- **Radial log-Hölder integral convergence:** for $\gamma > 1$,
$$\int_\varepsilon^{e^{-1}} \frac{1}{r (\log(1/r))^\gamma}\,dr \longrightarrow (\gamma - 1)^{-1}
  \qquad \text{as } \varepsilon \to 0^+.$$ -/
theorem tendsto_integral_inv_mul_log_rpow_nhdsGT {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun ε : ℝ ↦ ∫ r in ε..(Real.exp (-1)), (r * (Real.log (1 / r)) ^ γ)⁻¹)
      (𝓝[>] 0) (𝓝 ((γ - 1)⁻¹)) := by
  have he_pos : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
  have hinv : Tendsto (fun ε : ℝ ↦ 1 / ε) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hpow : Tendsto (fun ε : ℝ ↦ (Real.log (1 / ε)) ^ (1 - γ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp hlog
    simpa only [Function.comp_def, neg_sub] using h1
  have htend_rhs : Tendsto
      (fun ε : ℝ ↦ ((Real.log (1 / ε)) ^ (1 - γ) - 1) / (1 - γ))
      (𝓝[>] 0) (𝓝 ((γ - 1)⁻¹)) := by
    have hlim := (hpow.sub_const 1).div_const (1 - γ)
    have heq : ((0 : ℝ) - 1) / (1 - γ) = (γ - 1)⁻¹ := by
      have hne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
      rw [zero_sub, show 1 - γ = -(γ - 1) by ring, neg_div_neg_eq, one_div]
    rwa [heq] at hlim
  refine htend_rhs.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT he_pos] with ε hε
  exact (integral_inv_mul_log_rpow_eq_of_ne_one hγ.ne' hε).symm

/-- **Lebesgue integrability of $r^{-1} (\log(1/r))^{-\gamma}$ for $\gamma > 1$:**
for every $\gamma > 1$, $r \mapsto (r (\log(1/r))^\gamma)^{-1}$ is integrable on $(0, e^{-1}]$. -/
theorem integrableOn_inv_mul_log_rpow {γ : ℝ} (hγ : 1 < γ) :
    IntegrableOn (fun r : ℝ ↦ (r * (Real.log (1 / r)) ^ γ)⁻¹) (Ioc 0 (Real.exp (-1))) := by
  let f : ℝ → ℝ := fun r ↦ (r * (Real.log (1 / r)) ^ γ)⁻¹
  let b : ℝ := Real.exp (-1)
  let a : ℕ → ℝ := fun n ↦ b / ((n : ℝ) + 2)
  have hb_pos : 0 < b := Real.exp_pos (-1)
  have ha_mem : ∀ n : ℕ, a n ∈ Ioo 0 b := fun n ↦ by
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨div_pos hb_pos (zero_lt_one.trans hn2), (div_lt_iff₀ (zero_lt_one.trans hn2)).mpr ?_⟩
    nlinarith
  have hfi : ∀ n : ℕ, IntegrableOn f (Ioc (a n) b) := fun n ↦
    (continuousOn_inv_mul_log_rpow (ha_mem n)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h0 := (tendsto_inv_atTop_zero.comp hden).const_mul b
    simpa only [Function.comp_def, mul_zero, a, div_eq_mul_inv] using h0
  have hbdd : ∀ᶠ n : ℕ in atTop, (∫ r in Ioc (a n) b, ‖f r‖) ≤ (γ - 1)⁻¹ := by
    refine Eventually.of_forall fun n ↦ ?_
    have hcongr : EqOn (fun r ↦ ‖f r‖) f (Ioc (a n) b) := fun r hr ↦ by
      have hr_pos : 0 < r := (ha_mem n).1.trans hr.1
      have hlog_pos : 0 < Real.log (1 / r) := log_one_div_pos_of_le_exp hr_pos hr.2
      have hnn : 0 ≤ f r :=
        inv_nonneg.mpr (mul_nonneg hr_pos.le (Real.rpow_pos_of_pos hlog_pos γ).le)
      exact Real.norm_of_nonneg hnn
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le (ha_mem n).2.le,
      integral_inv_mul_log_rpow_eq_of_ne_one hγ.ne' (ha_mem n)]
    have hlog_pos : 0 < Real.log (1 / a n) :=
      log_one_div_pos_of_le_exp (ha_mem n).1 (ha_mem n).2.le
    have hrpow_nn : 0 ≤ (Real.log (1 / a n)) ^ (1 - γ) :=
      (Real.rpow_pos_of_pos hlog_pos (1 - γ)).le
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    calc ((Real.log (1 / a n)) ^ (1 - γ) - 1) / (1 - γ)
      _ = (1 - (Real.log (1 / a n)) ^ (1 - γ)) / (γ - 1) := by
          rw [show 1 - γ = -(γ - 1) by ring, div_neg, neg_div', neg_sub]
      _ ≤ 1 / (γ - 1) := by gcongr; linarith
      _ = (γ - 1)⁻¹ := one_div _
  exact MeasureTheory.integrableOn_Ioc_of_intervalIntegral_norm_bounded_left hfi ha_tend hbdd

end RadialDichotomy

/-! ### 2. Counterexamples to unguarded `lim sup`–integral interchange -/

section InterchangeCounterexamples

/-- **Counterexample to unguarded interchange of $\lim_{r \to 0} \sup_{x \in B_r(0)}$ and
$\int_0^1 \cdots d\tau$:**
For the continuous nonnegative bump family
$$K(\tau, x) = \frac{1}{\|x\|} \max\!\left(0,\, 1 - \left|\frac{\tau}{\|x\|} - 2\right|\right)$$
(set to $0$ when $x = 0$), every fixed $\tau \in (0, 1]$ vanishes identically on the small ball
$B_{\tau / 3}(0)$, so
$$\int_0^1 \left(\lim_{r \to 0^+} \sup_{x \in B_r(0) \setminus \{0\}} K(\tau, x)\right) d\tau = 0,$$
whereas for every $x \in \mathbb{R}^3$ with $0 < \|x\| < 1/3$, $\int_0^1 K(\tau, x)\,d\tau = 1$,
so
$$\lim_{r \to 0^+} \sup_{x \in B_r(0) \setminus \{0\}} \int_0^1 K(\tau, x)\,d\tau = 1 \neq 0.$$ -/
theorem exists_sup_integral_interchange_counterexample :
    ∃ K : ℝ → E₃ → ℝ,
      (∀ τ x, 0 ≤ K τ x) ∧
      (∀ x : E₃, Continuous (fun τ ↦ K τ x)) ∧
      (∀ τ ∈ Ioc (0 : ℝ) 1,
        (⨅ (r : ℝ) (_ : 0 < r), ⨆ (x : E₃) (_ : x ∈ ball 0 r) (_ : x ≠ 0),
          ENNReal.ofReal (K τ x)) = 0) ∧
      (⨅ (r : ℝ) (_ : 0 < r), ⨆ (x : E₃) (_ : x ∈ ball 0 r) (_ : x ≠ 0),
        ENNReal.ofReal (∫ τ in (0 : ℝ)..1, K τ x)) = 1 := by
  let K : ℝ → E₃ → ℝ := fun τ x ↦
    if x = 0 then 0 else (‖x‖)⁻¹ * max 0 (1 - |τ / ‖x‖ - 2|)
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro τ x
    by_cases hx : x = 0
    · simp [K, hx]
    · simp only [K, hx, ↓reduceIte]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg x)) (le_max_left _ _)
  · intro x
    by_cases hx : x = 0
    · simp only [K, hx, ↓reduceIte]; exact continuous_const
    · simp only [K, hx, ↓reduceIte]
      have hlin : Continuous (fun τ : ℝ ↦ τ / ‖x‖ - 2) :=
        (continuous_id.div_const ‖x‖).sub continuous_const
      exact continuous_const.mul (continuous_const.max (continuous_const.sub hlin.abs))
  · intro τ hτ
    refine le_antisymm ?_ bot_le
    refine iInf₂_le_of_le (τ / 3) (div_pos hτ.1 (by norm_num)) ?_
    refine iSup₂_le fun x hx ↦ iSup_le fun hne ↦ ?_
    rw [mem_ball, dist_zero_right] at hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hne
    have hdiv : 3 < τ / ‖x‖ := (lt_div_iff₀ hnx).mpr (by linarith)
    have hmax : max 0 (1 - |τ / ‖x‖ - 2|) = 0 := by
      rw [max_eq_left_iff, abs_of_pos (by linarith)]; linarith
    simp [K, hne, hmax]
  · have hint_one : ∀ x : E₃, 0 < ‖x‖ → ‖x‖ < 1 / 3 → (∫ τ in (0 : ℝ)..1, K τ x) = 1 := by
      intro x hnx hlt
      have hne : x ≠ 0 := norm_pos_iff.mp hnx
      have h3x : 3 * ‖x‖ < 1 := by linarith
      have hK_eq : ∀ τ : ℝ, K τ x = (‖x‖)⁻¹ * max 0 (1 - |τ / ‖x‖ - 2|) := fun τ ↦ by
        simp [K, hne]
      simp_rw [hK_eq]
      rw [intervalIntegral.integral_const_mul]
      have hsub := intervalIntegral.integral_comp_div
        (f := fun u : ℝ ↦ max 0 (1 - |u - 2|)) (a := (0 : ℝ)) (b := 1) hnx.ne'
      simp only [zero_div, smul_eq_mul] at hsub
      rw [hsub, ← mul_assoc, inv_mul_cancel₀ hnx.ne', one_mul]
      let f : ℝ → ℝ := fun u ↦ max 0 (1 - |u - 2|)
      have hf_cont : Continuous f :=
        continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
      have h1 : (∫ u in (0 : ℝ)..(1 / ‖x‖), f u) =
          (∫ u in (0 : ℝ)..1, f u) + (∫ u in (1 : ℝ)..2, f u) +
            (∫ u in (2 : ℝ)..3, f u) + (∫ u in (3 : ℝ)..(1 / ‖x‖), f u) := by
        have h01 := (intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable (μ := volume) 0 1)
          (hf_cont.intervalIntegrable (μ := volume) 1 (1 / ‖x‖))).symm
        have h12 := (intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable (μ := volume) 1 2)
          (hf_cont.intervalIntegrable (μ := volume) 2 (1 / ‖x‖))).symm
        have h23 := (intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable (μ := volume) 2 3)
          (hf_cont.intervalIntegrable (μ := volume) 3 (1 / ‖x‖))).symm
        linarith
      have h_01 : (∫ u in (0 : ℝ)..1, f u) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_]
        · simp
        · rw [uIcc_of_le (by norm_num)] at hu
          simp only [f, max_eq_left_iff, abs_of_nonpos (show u - 2 ≤ 0 by linarith [hu.2])]
          linarith [hu.2]
      have h_3top : (∫ u in (3 : ℝ)..(1 / ‖x‖), f u) = 0 := by
        have h3le : (3 : ℝ) ≤ 1 / ‖x‖ := (le_div_iff₀ hnx).mpr h3x.le
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_]
        · simp
        · rw [uIcc_of_le h3le] at hu
          simp only [f, max_eq_left_iff, abs_of_nonneg (show 0 ≤ u - 2 by linarith [hu.1])]
          linarith [hu.1]
      have h_12 : (∫ u in (1 : ℝ)..2, f u) = 1 / 2 := by
        rw [intervalIntegral.integral_congr (g := fun u : ℝ ↦ u - 1) fun u hu ↦ ?_]
        · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u : ℝ ↦ (u - 1) ^ 2 / 2) (f' := fun u : ℝ ↦ u - 1)
            (fun u _ ↦ ((((hasDerivAt_id u).sub_const 1).pow 2).div_const 2).congr_deriv
              (by simp))
            ((continuous_id.sub continuous_const).intervalIntegrable 1 2)
          rw [hftc]; norm_num
        · rw [uIcc_of_le (by norm_num)] at hu
          simp only [f, abs_of_nonpos (show u - 2 ≤ 0 by linarith [hu.2])]
          rw [max_eq_right (by linarith [hu.1])]; ring
      have h_23 : (∫ u in (2 : ℝ)..3, f u) = 1 / 2 := by
        rw [intervalIntegral.integral_congr (g := fun u : ℝ ↦ 3 - u) fun u hu ↦ ?_]
        · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u : ℝ ↦ -((3 - u) ^ 2 / 2)) (f' := fun u : ℝ ↦ 3 - u)
            (fun u _ ↦ (((((hasDerivAt_const u 3).sub (hasDerivAt_id u)).pow 2).div_const
              2).neg).congr_deriv (by simp; ring))
            ((continuous_const.sub continuous_id).intervalIntegrable 2 3)
          rw [hftc]; norm_num
        · rw [uIcc_of_le (by norm_num)] at hu
          simp only [f, abs_of_nonneg (show 0 ≤ u - 2 by linarith [hu.1])]
          rw [max_eq_right (by linarith [hu.2])]; ring
      linarith
    apply le_antisymm
    · refine iInf₂_le_of_le (1 / 3) (by norm_num) ?_
      refine iSup₂_le fun x hx ↦ iSup_le fun hne ↦ ?_
      rw [mem_ball, dist_zero_right] at hx
      rw [hint_one x (norm_pos_iff.mpr hne) hx, ENNReal.ofReal_one]
    · refine le_iInf₂ fun r hr ↦ ?_
      set s : ℝ := min (r / 2) (1 / 4)
      have hs_pos : 0 < s := lt_min (half_pos hr) (by norm_num)
      let x : E₃ := EuclideanSpace.single 0 s
      have hnx : ‖x‖ = s := by simp [x, abs_of_pos hs_pos]
      have hx_ball : x ∈ ball (0 : E₃) r := by
        rw [mem_ball, dist_zero_right, hnx]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)
      have hx_ne : x ≠ 0 := by
        intro h; have := congrArg (fun z : E₃ ↦ z 0) h; simp [x] at this; linarith
      have hx_lt : ‖x‖ < 1 / 3 := by
        rw [hnx]; exact (min_le_right _ _).trans_lt (by norm_num)
      refine le_iSup₂_of_le x hx_ball (le_iSup_of_le hx_ne ?_)
      rw [hint_one x (hnx ▸ hs_pos) hx_lt, ENNReal.ofReal_one]

private def vorrBump (w : ℝ) : ℝ := max 0 (1 - |w - 2|)

private lemma continuous_vorrBump : Continuous vorrBump :=
  continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)

private lemma vorrBump_nonneg (w : ℝ) : 0 ≤ vorrBump w := le_max_left _ _

private lemma vorrBump_le_one (w : ℝ) : vorrBump w ≤ 1 := by
  exact max_le zero_le_one (sub_le_self _ (abs_nonneg _))

private lemma vorrBump_eq_zero_of_le_one {w : ℝ} (hw : w ≤ 1) : vorrBump w = 0 := by
  rw [vorrBump, max_eq_left_iff, abs_of_nonpos (by linarith)]
  linarith

private def vorrPhi (z : ℝ) : ℝ := ∫ w in (0 : ℝ)..z, vorrBump w

private lemma hasDerivAt_vorrPhi (z : ℝ) : HasDerivAt vorrPhi (vorrBump z) z :=
  intervalIntegral.integral_hasDerivAt_right (continuous_vorrBump.intervalIntegrable 0 z)
    continuous_vorrBump.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_vorrBump.continuousAt

private lemma contDiff_vorrPhi : ContDiff ℝ 1 vorrPhi := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_vorrPhi z).differentiableAt, ?_⟩
  have hdrv : deriv vorrPhi = vorrBump := funext fun z ↦ (hasDerivAt_vorrPhi z).deriv
  rw [hdrv]
  exact continuous_vorrBump

private lemma vorrPhi_eq_zero_of_le_one {z : ℝ} (hz : z ≤ 1) : vorrPhi z = 0 := by
  rw [vorrPhi, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_,
    intervalIntegral.integral_zero]
  intro w hw
  rcases le_total 0 z with hz0 | hz0
  · rw [uIcc_of_le hz0] at hw
    exact vorrBump_eq_zero_of_le_one (hw.2.trans hz)
  · rw [uIcc_of_ge hz0] at hw
    exact vorrBump_eq_zero_of_le_one (hw.2.trans zero_le_one)

private lemma abs_vorrPhi_sub_le (z₁ z₂ : ℝ) : |vorrPhi z₁ - vorrPhi z₂| ≤ |z₁ - z₂| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := vorrPhi)
    (fun x _ ↦ (hasDerivAt_vorrPhi x).differentiableAt)
    (fun x _ ↦ by
      rw [(hasDerivAt_vorrPhi x).deriv, Real.norm_of_nonneg (vorrBump_nonneg x)]
      exact vorrBump_le_one x)
    (mem_univ z₂) (mem_univ z₁)
  simpa only [Real.norm_eq_abs, one_mul] using h

private def vorrWeightB (τ : ℝ) : ℝ :=
  if τ ∈ Ioc 0 (Real.exp (-2)) then (Real.log (1 / τ)) ^ (-(3 / 2 : ℝ)) else 0

private def vorrWeightA (τ : ℝ) : ℝ :=
  if τ ∈ Ioc 0 (Real.exp (-2)) then (τ * (Real.log (1 / τ)) ^ (3 / 2 : ℝ))⁻¹ else 0

private lemma vorrWeightB_nonneg (τ : ℝ) : 0 ≤ vorrWeightB τ := by
  by_cases hτ : τ ∈ Ioc 0 (Real.exp (-2))
  · simp only [vorrWeightB, hτ, ↓reduceIte]
    have hlog := log_one_div_pos_of_le_exp hτ.1 (hτ.2.trans (Real.exp_le_exp.mpr (by norm_num)))
    exact (Real.rpow_pos_of_pos hlog _).le
  · simp [vorrWeightB, hτ]

private lemma vorrWeightA_nonneg (τ : ℝ) : 0 ≤ vorrWeightA τ := by
  by_cases hτ : τ ∈ Ioc 0 (Real.exp (-2))
  · simp only [vorrWeightA, hτ, ↓reduceIte]
    have hlog := log_one_div_pos_of_le_exp hτ.1 (hτ.2.trans (Real.exp_le_exp.mpr (by norm_num)))
    exact inv_nonneg.mpr (mul_nonneg hτ.1.le (Real.rpow_pos_of_pos hlog _).le)
  · simp [vorrWeightA, hτ]

private lemma vorrWeightA_eq_inv_mul_B {τ : ℝ} (hτ : τ ∈ Ioc 0 (Real.exp (-2))) :
    vorrWeightA τ = τ⁻¹ * vorrWeightB τ := by
  have hlog := log_one_div_pos_of_le_exp hτ.1 (hτ.2.trans (Real.exp_le_exp.mpr (by norm_num)))
  simp only [vorrWeightA, vorrWeightB, hτ, ↓reduceIte, mul_inv, Real.rpow_neg hlog.le]

private lemma measurable_vorrWeightB : Measurable vorrWeightB := by
  have hmeas : Measurable (fun τ : ℝ ↦ (Real.log (1 / τ)) ^ (-(3 / 2 : ℝ))) :=
    ((Real.measurable_log.comp (measurable_const.div measurable_id)).pow_const _)
  have hind : vorrWeightB =
      (Ioc (0 : ℝ) (Real.exp (-2))).indicator (fun τ ↦ (Real.log (1 / τ)) ^ (-(3 / 2 : ℝ))) := by
    ext τ; simp [vorrWeightB, Set.indicator]
  rw [hind]
  exact hmeas.indicator measurableSet_Ioc

private lemma integrableOn_vorrWeightA : IntegrableOn vorrWeightA (Icc 0 1) := by
  have hsub : Ioc (0 : ℝ) (Real.exp (-2)) ⊆ Ioc 0 (Real.exp (-1)) :=
    Ioc_subset_Ioc_right (Real.exp_le_exp.mpr (by norm_num))
  have hint_sub : IntegrableOn (fun τ : ℝ ↦ (τ * (Real.log (1 / τ)) ^ (3 / 2 : ℝ))⁻¹)
      (Ioc 0 (Real.exp (-2))) :=
    (integrableOn_inv_mul_log_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mono_set hsub
  have hint_ind : Integrable
      ((Ioc (0 : ℝ) (Real.exp (-2))).indicator
        (fun τ : ℝ ↦ (τ * (Real.log (1 / τ)) ^ (3 / 2 : ℝ))⁻¹)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hint_sub
  have hind_eq : vorrWeightA =
      (Ioc (0 : ℝ) (Real.exp (-2))).indicator
        (fun τ : ℝ ↦ (τ * (Real.log (1 / τ)) ^ (3 / 2 : ℝ))⁻¹) := by
    ext τ; simp [vorrWeightA, Set.indicator]
  rw [hind_eq]
  exact hint_ind.integrableOn

private def vorrH (τ y : ℝ) : ℝ := vorrWeightB τ * vorrPhi (y / τ)

private def vorrSmallH (τ y : ℝ) : ℝ := vorrWeightA τ * vorrBump (y / τ)

private lemma hasDerivAt_vorrH (τ y : ℝ) : HasDerivAt (vorrH τ) (vorrSmallH τ y) y := by
  by_cases hτ : τ ∈ Ioc 0 (Real.exp (-2))
  · have hdiv : HasDerivAt (fun s : ℝ ↦ s / τ) τ⁻¹ y := by
      rw [← one_div]
      exact (hasDerivAt_id y).div_const τ
    have hcomp := (hasDerivAt_vorrPhi (y / τ)).comp y hdiv
    have hmul := (hasDerivAt_const y (vorrWeightB τ)).mul hcomp
    simp only [zero_mul, zero_add] at hmul
    convert hmul using 1
    · ext s; rfl
    · rw [vorrSmallH, vorrWeightA_eq_inv_mul_B hτ]; ring
  · have hH0 : vorrH τ = fun _ ↦ 0 := by ext s; simp [vorrH, vorrWeightB, hτ]
    have h0 : vorrSmallH τ y = 0 := by simp [vorrSmallH, vorrWeightA, hτ]
    rw [hH0, h0]
    exact hasDerivAt_const y 0

private lemma contDiff_vorrH (τ : ℝ) : ContDiff ℝ 1 (vorrH τ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_vorrH τ y).differentiableAt, ?_⟩
  have hdrv : deriv (vorrH τ) = vorrSmallH τ := funext fun y ↦ (hasDerivAt_vorrH τ y).deriv
  rw [hdrv]
  exact continuous_const.mul (continuous_vorrBump.comp (continuous_id.div_const τ))

private lemma abs_vorrH_sub_le (τ y₁ y₂ : ℝ) :
    |vorrH τ y₁ - vorrH τ y₂| ≤ vorrWeightA τ * |y₁ - y₂| := by
  by_cases hτ : τ ∈ Ioc 0 (Real.exp (-2))
  · rw [vorrH, vorrH, ← mul_sub, abs_mul, abs_of_nonneg (vorrWeightB_nonneg τ),
      vorrWeightA_eq_inv_mul_B hτ]
    calc vorrWeightB τ * |vorrPhi (y₁ / τ) - vorrPhi (y₂ / τ)|
      _ ≤ vorrWeightB τ * |y₁ / τ - y₂ / τ| :=
          mul_le_mul_of_nonneg_left (abs_vorrPhi_sub_le _ _) (vorrWeightB_nonneg τ)
      _ = (τ⁻¹ * vorrWeightB τ) * |y₁ - y₂| := by
          rw [← sub_div, abs_div, abs_of_pos hτ.1, div_eq_mul_inv]; ring
  · simp [vorrH, vorrWeightB, vorrWeightA, hτ]

private lemma measurable_vorrH (y : ℝ) : Measurable (fun τ : ℝ ↦ vorrH τ y) :=
  measurable_vorrWeightB.mul
    (contDiff_vorrPhi.continuous.measurable.comp (measurable_const.div measurable_id))

private lemma integrableOn_vorrH (y : ℝ) : IntegrableOn (fun τ : ℝ ↦ vorrH τ y) (Icc 0 1) := by
  refine (integrableOn_vorrWeightA.mul_const |y|).mono' (measurable_vorrH y).aestronglyMeasurable ?_
  filter_upwards with τ
  rw [Real.norm_eq_abs]
  have h0 : vorrH τ 0 = 0 := by simp [vorrH, vorrPhi_eq_zero_of_le_one zero_le_one]
  simpa only [h0, sub_zero] using abs_vorrH_sub_le τ y 0

private def vorrU (τ : ℝ) (x : E₃) : E₃ :=
  WithLp.toLp 2 ![x 2, vorrH τ (x 0), 0]

private noncomputable def vorrA0 : E₃ →L[ℝ] E₃ :=
  (EuclideanSpace.proj (2 : Fin 3) : E₃ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ))

private noncomputable def vorrA1 : E₃ →L[ℝ] E₃ :=
  (EuclideanSpace.proj (0 : Fin 3) : E₃ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 (1 : ℝ))

private lemma vorrU_eq_add_smul (τ : ℝ) (x : E₃) :
    vorrU τ x = vorrA0 x + vorrH τ (x 0) • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [vorrU, vorrA0]

private lemma hasFDerivAt_vorrU (τ : ℝ) (x : E₃) :
    HasFDerivAt (vorrU τ) (vorrA0 + vorrSmallH τ (x 0) • vorrA1) x := by
  have h_eq : vorrU τ = fun y : E₃ ↦ vorrA0 y + vorrH τ (y 0) • EuclideanSpace.single 1 (1 : ℝ) :=
    funext (vorrU_eq_add_smul τ)
  rw [h_eq]
  have hproj : HasFDerivAt (fun y : E₃ ↦ y 0)
      (EuclideanSpace.proj (0 : Fin 3) : E₃ →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 3) : E₃ →L[ℝ] ℝ).hasFDerivAt
  have hcomp := (hasDerivAt_vorrH τ (x 0)).comp_hasFDerivAt x hproj
  have hsmul := (hcomp.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).congr_fderiv
    (by ext v i; simp [vorrA1] :
      (vorrSmallH τ (x 0) • (EuclideanSpace.proj (0 : Fin 3) : E₃ →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = vorrSmallH τ (x 0) • vorrA1)
  exact vorrA0.hasFDerivAt.add hsmul

private lemma contDiff_vorrU (τ : ℝ) : ContDiff ℝ 1 (vorrU τ) := by
  have h_eq : vorrU τ = fun y : E₃ ↦ vorrA0 y + vorrH τ (y 0) • EuclideanSpace.single 1 (1 : ℝ) :=
    funext (vorrU_eq_add_smul τ)
  rw [h_eq]
  exact vorrA0.contDiff.add
    (((contDiff_vorrH τ).comp (EuclideanSpace.proj (0 : Fin 3) : E₃ →L[ℝ] ℝ).contDiff).smul
      contDiff_const)

private lemma spatialCurl_vorrU (τ : ℝ) (x : E₃) :
    TauCeti.PDE.spatialCurl (vorrU τ) x = WithLp.toLp 2 ![0, 1, vorrSmallH τ (x 0)] := by
  have hEntry : ∀ k j : Fin 3,
      PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ vorrU τ y k) x =
        if k = 0 ∧ j = 2 then 1 else if k = 1 ∧ j = 0 then vorrSmallH τ (x 0) else 0 := by
    intro k j
    rw [PaperLib.Analysis.PDE.partialDeriv_apply]
    have hcomp : (fun y : E₃ ↦ vorrU τ y k) =
        (EuclideanSpace.proj k : E₃ →L[ℝ] ℝ) ∘ (vorrU τ) := rfl
    rw [hcomp, fderiv_comp x (EuclideanSpace.proj k : E₃ →L[ℝ] ℝ).differentiableAt
      (hasFDerivAt_vorrU τ x).differentiableAt, ContinuousLinearMap.fderiv,
      (hasFDerivAt_vorrU τ x).fderiv]
    change (vorrA0 (EuclideanSpace.single j (1 : ℝ)) +
      (vorrSmallH τ (x 0) • vorrA1) (EuclideanSpace.single j (1 : ℝ))) k = _
    fin_cases k <;> fin_cases j <;> simp [vorrA0, vorrA1]
  ext i
  fin_cases i
  · simp [TauCeti.PDE.spatialCurl_apply_zero, hEntry]
  · simp [TauCeti.PDE.spatialCurl_apply_one, hEntry]
  · simp [TauCeti.PDE.spatialCurl_apply_two, hEntry]

private lemma directionalConvection_vorrU (τ : ℝ) (y : E₃) :
    TauCeti.PDE.directionalConvection (TauCeti.PDE.spatialCurl (vorrU τ)) (vorrU τ) y =
      EuclideanSpace.single 0 (vorrSmallH τ (y 0)) := by
  rw [TauCeti.PDE.directionalConvection_apply, (hasFDerivAt_vorrU τ y).fderiv,
    spatialCurl_vorrU τ y]
  ext i
  fin_cases i <;> simp [vorrA0, vorrA1]

/-- **Genuine divergence-free curl-flow counterexample to unguarded `lim sup`–integral
interchange:**
For any $\gamma > 3/2$, there exist a divergence-free
$L^1(0, 1; \mathrm{Lip}(\mathbb{R}^3))$ velocity field $u \in L^1(0, 1; C^1(\mathbb{R}^3))$ with
vorticity $\omega = \nabla \times u$ and Carathéodory flow $\varphi$ such that at every
$\tau \in [0, 1]$ along the origin trajectory
$\varphi(0, \tau) = 0$, $[u(\tau)]_{1; \varphi(0, \tau)} = 1$ and
$[D_x u(\tau)]_{(\log(1/s))^{-\gamma_1}; \varphi(0, \tau)} = 0$ for every $\gamma_1 \in \mathbb{R}$,
whereas the integrated vortex-stretching log-Hölder quotient diverges to $+\infty$:
$$\lim_{r \to 0^+} \sup_{\beta \in B_r(0) \setminus \{0\}}
  \int_0^1 \frac{\|(\omega \cdot \nabla) u(\varphi(\beta, \tau), \tau)
    - (\omega \cdot \nabla) u(\varphi(0, \tau), \tau)\|}{(\log(1 / \|\beta\|))^{-\gamma}}\,d\tau
  = +\infty.$$ -/
theorem exists_curl_flow_vorr_counterexample {γ : ℝ} (hγ : 3 / 2 < γ) :
    ∃ (u : ℝ → E₃ → E₃) (L : ℝ → ℝ) (hu : ODE.IsCaratheodoryLipschitzOn u 0 1 L)
      (ω : ℝ → E₃ → E₃),
      (∀ τ ∈ Icc (0 : ℝ) 1,
        ContDiff ℝ 1 (u τ) ∧
        TauCeti.PDE.IsClassicalDivergenceFreeOn univ (u τ) ∧
        ∀ x : E₃, TauCeti.PDE.spatialCurl (u τ) x = ω τ x) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        holderCoeff 1 (u τ) (particleFlow hu 0 τ) = 1 ∧
        ∀ γ₁ : ℝ, logHolderCoeff γ₁ (fderiv ℝ (u τ)) (particleFlow hu 0 τ) = 0) ∧
      (⨅ (r : ℝ) (_ : 0 < r), ⨆ (β : E₃) (_ : β ∈ ball (0 : E₃) r) (_ : β ≠ 0),
        ENNReal.ofReal
          (∫ τ in (0 : ℝ)..1,
            ‖TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu β τ) -
              TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu 0 τ)‖ /
            logHolderModulus γ (dist β 0))) = ⊤ := by
  let u := vorrU
  let L : ℝ → ℝ := fun τ ↦ 1 + vorrWeightA τ
  let ω : ℝ → E₃ → E₃ := fun τ x ↦ TauCeti.PDE.spatialCurl (u τ) x
  have hu : ODE.IsCaratheodoryLipschitzOn u 0 1 L := by
    rw [ODE.isCaratheodoryLipschitzOn_iff]
    refine ⟨zero_le_one, continuousOn_const.integrableOn_Icc.add integrableOn_vorrWeightA,
      Eventually.of_forall fun τ ↦ add_nonneg zero_le_one (vorrWeightA_nonneg τ),
      fun x ↦ ?_, ?_, Eventually.of_forall fun τ x y ↦ ?_⟩
    · have hmeas : Measurable (fun τ ↦ u τ x) := by
        simp_rw [u, vorrU_eq_add_smul]
        exact measurable_const.add ((measurable_vorrH (x 0)).smul measurable_const)
      exact hmeas.aestronglyMeasurable
    · have hu0 : (fun τ : ℝ ↦ u τ 0) = 0 := by
        ext τ i
        have h0 : vorrH τ 0 = 0 := by simp [vorrH, vorrPhi_eq_zero_of_le_one zero_le_one]
        fin_cases i <;> simp [u, vorrU, h0]
      rw [hu0]
      exact integrableOn_zero
    · have hdiff : u τ x - u τ y =
          (x 2 - y 2) • EuclideanSpace.single 0 (1 : ℝ) +
          (vorrH τ (x 0) - vorrH τ (y 0)) • EuclideanSpace.single 1 (1 : ℝ) := by
        ext i; fin_cases i <;> simp [u, vorrU]
      rw [hdiff]
      have h0 : ‖(x 2 - y 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ≤ ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
        rw [h1, mul_one]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (2 : Fin 3)
      have h1 : ‖(vorrH τ (x 0) - vorrH τ (y 0)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ ≤
          vorrWeightA τ * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have he1 : ‖EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ = 1 := by simp
        rw [he1, mul_one]
        have hc : |x 0 - y 0| ≤ ‖x - y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 3)
        exact (abs_vorrH_sub_le τ (x 0) (y 0)).trans
          (mul_le_mul_of_nonneg_left hc (vorrWeightA_nonneg τ))
      calc ‖(x 2 - y 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
              (vorrH τ (x 0) - vorrH τ (y 0)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖
        _ ≤ ‖(x 2 - y 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ +
              ‖(vorrH τ (x 0) - vorrH τ (y 0)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ :=
            norm_add_le _ _
        _ ≤ ‖x - y‖ + vorrWeightA τ * ‖x - y‖ := add_le_add h0 h1
        _ = L τ * ‖x - y‖ := by simp [L, add_mul]
  have hflow_zero : ∀ τ ∈ Icc (0 : ℝ) 1, particleFlow hu 0 τ = 0 := by
    intro τ hτ
    have hsol : ∀ r ∈ Icc (0 : ℝ) 1, (0 : E₃) = 0 + ∫ s in (0 : ℝ)..r, u s 0 := by
      intro r _
      have hu0 : ∀ s : ℝ, u s 0 = 0 := fun s ↦ by
        have h0 : vorrH s 0 = 0 := by simp [vorrH, vorrPhi_eq_zero_of_le_one zero_le_one]
        ext i; fin_cases i <;> simp [u, vorrU, h0]
      simp [hu0]
    exact (hu.eqOn_forwardSol_of_eq_add_intervalIntegral continuousOn_const hsol hτ).symm
  have hflow_single : ∀ s : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1,
      (particleFlow hu (EuclideanSpace.single 0 s) τ) 0 = s := by
    intro s τ hτ
    let ψ : ℝ → E₃ := fun r ↦
      s • EuclideanSpace.single 0 (1 : ℝ) +
      (∫ q in (0 : ℝ)..r, vorrH q s) • EuclideanSpace.single 1 (1 : ℝ)
    have hint_H : IntegrableOn (fun q : ℝ ↦ vorrH q s) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact integrableOn_vorrH s
    have hψ_cont : ContinuousOn ψ (Icc 0 1) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval hint_H
      rw [uIcc_of_le zero_le_one] at hprim
      exact continuousOn_const.add (hprim.smul continuousOn_const)
    have hψ_sol : ∀ r ∈ Icc (0 : ℝ) 1,
        ψ r = EuclideanSpace.single 0 s + ∫ q in (0 : ℝ)..r, u q (ψ q) := by
      intro r _
      have h_single : EuclideanSpace.single (0 : Fin 3) s =
          s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
        ext i; fin_cases i <;> simp
      have hu_ψ : ∀ q : ℝ, u q (ψ q) = vorrH q s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
        intro q
        have hq0 : (ψ q) 0 = s := by simp [ψ]
        have hq2 : (ψ q) 2 = 0 := by simp [ψ]
        ext i; fin_cases i <;> simp [u, vorrU, hq0, hq2]
      rw [intervalIntegral.integral_congr (g := fun q ↦
            vorrH q s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (fun q _ ↦ hu_ψ q),
        intervalIntegral.integral_smul_const, h_single]
    rw [particleFlow_def,
      (hu.eqOn_forwardSol_of_eq_add_intervalIntegral hψ_cont hψ_sol hτ).symm]
    simp [ψ]
  refine ⟨u, L, hu, ω, ?_, ?_, ?_⟩
  · intro τ _
    refine ⟨contDiff_vorrU τ, ⟨(contDiff_vorrU τ).differentiable one_ne_zero |>.differentiableOn,
      fun x _ ↦ ?_⟩, fun _ ↦ rfl⟩
    rw [TauCeti.PDE.pointwiseDiv_apply, (hasFDerivAt_vorrU τ x).fderiv]
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    rw [Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    simp [vorrA0, vorrA1]
  · intro τ hτ
    rw [hflow_zero τ hτ]
    let rτ : ℝ := if τ ∈ Ioc 0 (Real.exp (-2)) then τ else 1
    have hrτ_pos : 0 < rτ := by
      by_cases hmem : τ ∈ Ioc 0 (Real.exp (-2))
      · simp [rτ, hmem, hmem.1]
      · simp [rτ, hmem]
    have hu_loc : u τ =ᶠ[𝓝 (0 : E₃)] fun y ↦ vorrA0 y := by
      refine Metric.eventually_nhds_iff.mpr ⟨rτ, hrτ_pos, fun y hy ↦ ?_⟩
      rw [dist_zero_right] at hy
      have hH_zero : vorrH τ (y 0) = 0 := by
        by_cases hmem : τ ∈ Ioc 0 (Real.exp (-2))
        · have hy0 : y 0 ≤ ‖y‖ := by
            have := PiLp.norm_apply_le y (0 : Fin 3)
            rw [Real.norm_eq_abs] at this
            exact (le_abs_self _).trans this
          have hr_eq : rτ = τ := by simp [rτ, hmem]
          have hdiv : y 0 / τ ≤ 1 := (div_le_one hmem.1).mpr (hy0.trans (hr_eq ▸ hy.le))
          simp [vorrH, vorrPhi_eq_zero_of_le_one hdiv]
        · simp [vorrH, vorrWeightB, hmem]
      dsimp only [u]
      rw [vorrU_eq_add_smul, hH_zero, zero_smul, add_zero]
    have hdu_loc : fderiv ℝ (u τ) =ᶠ[𝓝 (0 : E₃)] fun _ ↦ vorrA0 := by
      refine Metric.eventually_nhds_iff.mpr ⟨rτ, hrτ_pos, fun y hy ↦ ?_⟩
      rw [dist_zero_right] at hy
      have hh_zero : vorrSmallH τ (y 0) = 0 := by
        by_cases hmem : τ ∈ Ioc 0 (Real.exp (-2))
        · have hy0 : y 0 ≤ ‖y‖ := by
            have := PiLp.norm_apply_le y (0 : Fin 3)
            rw [Real.norm_eq_abs] at this
            exact (le_abs_self _).trans this
          have hr_eq : rτ = τ := by simp [rτ, hmem]
          have hdiv : y 0 / τ ≤ 1 := (div_le_one hmem.1).mpr (hy0.trans (hr_eq ▸ hy.le))
          simp [vorrSmallH, vorrBump_eq_zero_of_le_one hdiv]
        · simp [vorrSmallH, vorrWeightA, hmem]
      dsimp only
      rw [(hasFDerivAt_vorrU τ y).fderiv, hh_zero, zero_smul, add_zero]
    have hA0_holder : holderCoeff 1 (fun y : E₃ ↦ vorrA0 y) 0 = 1 := by
      rw [holderCoeff_def, modulusCoeff_def]
      apply le_antisymm
      · refine iInf₂_le_of_le 1 zero_lt_one ?_
        refine iSup₂_le fun y _ ↦ iSup_le fun hne ↦ ?_
        dsimp only
        rw [map_zero, sub_zero, Real.rpow_one, dist_zero_right]
        have hle : ‖vorrA0 y‖ ≤ ‖y‖ := by
          have h1 : vorrA0 y = (y 2) • EuclideanSpace.single 0 (1 : ℝ) := by
            ext i; fin_cases i <;> simp [vorrA0]
          rw [h1, norm_smul, Real.norm_eq_abs]
          have h_e0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
          rw [h_e0, mul_one]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (2 : Fin 3)
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((div_le_one (norm_pos_iff.mpr hne)).mpr hle)
      · refine le_iInf₂ fun r hr ↦ ?_
        let z : E₃ := EuclideanSpace.single 2 (r / 2)
        have hnz : ‖z‖ = r / 2 := by simp [z, hr.le]
        have hz_ball : z ∈ ball (0 : E₃) r := by
          rw [mem_ball, dist_zero_right, hnz]; exact half_lt_self hr
        have hz_ne : z ≠ 0 := by
          intro h; have := congrArg (fun p : E₃ ↦ p 2) h; simp [z] at this; linarith
        have hAz : vorrA0 z = EuclideanSpace.single 0 (r / 2) := by
          ext i; fin_cases i <;> simp [vorrA0, z]
        have hnAz : ‖vorrA0 z‖ = r / 2 := by rw [hAz]; simp [hr.le]
        refine le_iSup₂_of_le z hz_ball (le_iSup_of_le hz_ne ?_)
        dsimp only
        rw [map_zero, sub_zero, Real.rpow_one, dist_zero_right, hnAz, hnz,
          div_self (half_pos hr).ne', ENNReal.ofReal_one]
    constructor
    · rw [holderCoeff_def, modulusCoeff_congr_nhds hu_loc]
      exact hA0_holder
    · intro γ₁
      rw [logHolderCoeff_def, modulusCoeff_congr_nhds hdu_loc]
      exact logHolderCoeff_const γ₁ vorrA0 0
  · have h_exp2_lt : Real.exp (-2) < 1 / 2 := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      rw [Real.exp_neg, one_div]
      exact inv_lt_inv₀ (by linarith) (by norm_num) |>.mpr (by linarith)
    have h_exp2_lt_one : Real.exp (-2) < 1 := h_exp2_lt.trans (by norm_num)
    let c₀ : ℝ := (12 * (2 : ℝ) ^ (3 / 2 : ℝ))⁻¹
    have hc₀_pos : 0 < c₀ := by positivity
    have h_lower_s : ∀ s ∈ Ioo 0 (Real.exp (-2)),
        c₀ * (Real.log (1 / s)) ^ (γ - 3 / 2) ≤
          ∫ τ in (0 : ℝ)..1,
            ‖TauCeti.PDE.directionalConvection (ω τ) (u τ)
                (particleFlow hu (EuclideanSpace.single (0 : Fin 3) s) τ) -
              TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu 0 τ)‖ /
            logHolderModulus γ (dist (EuclideanSpace.single (0 : Fin 3) s) 0) := by
      intro s hs
      have hs_lt_half : s < 1 / 2 := hs.2.trans h_exp2_lt
      have hlog_s_gt2 : 2 < Real.log (1 / s) := by
        rw [one_div, Real.log_inv]
        have hlt := Real.log_lt_log hs.1 hs.2
        rw [Real.log_exp] at hlt
        linarith
      have hlog_s_pos : 0 < Real.log (1 / s) := by linarith
      have hdist_s : dist (EuclideanSpace.single (0 : Fin 3) s) 0 = s := by
        rw [dist_zero_right]; simp [abs_of_pos hs.1]
      have hcongr_int : EqOn
          (fun τ : ℝ ↦
            ‖TauCeti.PDE.directionalConvection (ω τ) (u τ)
                (particleFlow hu (EuclideanSpace.single (0 : Fin 3) s) τ) -
              TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu 0 τ)‖ /
            logHolderModulus γ (dist (EuclideanSpace.single (0 : Fin 3) s) 0))
          (fun τ : ℝ ↦ vorrSmallH τ s / logHolderModulus γ s) (Icc 0 1) := by
        intro τ hτ
        dsimp only
        rw [hdist_s, hflow_zero τ hτ]
        have h1 : TauCeti.PDE.directionalConvection (ω τ) (u τ)
            (particleFlow hu (EuclideanSpace.single (0 : Fin 3) s) τ) =
            EuclideanSpace.single (0 : Fin 3) (vorrSmallH τ s) := by
          dsimp only [ω, u]
          rw [directionalConvection_vorrU, hflow_single s τ hτ]
        have h0 : TauCeti.PDE.directionalConvection (ω τ) (u τ) 0 = 0 := by
          dsimp only [ω, u]
          rw [directionalConvection_vorrU]
          have hh0 : vorrSmallH τ 0 = 0 := by
            simp [vorrSmallH, vorrBump_eq_zero_of_le_one zero_le_one]
          simp [hh0]
        rw [h1, h0, sub_zero]
        have hnn : 0 ≤ vorrSmallH τ s := mul_nonneg (vorrWeightA_nonneg τ) (vorrBump_nonneg _)
        simp [Real.norm_of_nonneg hnn]
      rw [intervalIntegral.integral_congr
          (fun τ hτ ↦ hcongr_int (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hτ)),
        intervalIntegral.integral_div]
      have hint_smallH : IntegrableOn (fun τ : ℝ ↦ vorrSmallH τ s) (Ioc 0 1) := by
        have hmeas : Measurable (fun τ : ℝ ↦ vorrSmallH τ s) := by
          have ha_meas : Measurable vorrWeightA := by
            have hind : vorrWeightA =
                (Ioc (0 : ℝ) (Real.exp (-2))).indicator
                  (fun τ ↦ (τ * (Real.log (1 / τ)) ^ (3 / 2 : ℝ))⁻¹) := by
              ext τ; simp [vorrWeightA, Set.indicator]
            have hlog_inv : Measurable (fun τ : ℝ ↦ Real.log (1 / τ)) :=
              Real.measurable_log.comp (measurable_const.div measurable_id)
            rw [hind]
            exact ((measurable_id.mul (hlog_inv.pow_const _)).inv).indicator measurableSet_Ioc
          have hbump_meas : Measurable (fun τ : ℝ ↦ vorrBump (s / τ)) :=
            continuous_vorrBump.measurable.comp (measurable_const.div measurable_id)
          exact ha_meas.mul hbump_meas
        refine (integrableOn_vorrWeightA.mono_set Ioc_subset_Icc_self).mono'
          hmeas.aestronglyMeasurable ?_
        filter_upwards with τ
        have hnn : 0 ≤ vorrSmallH τ s := mul_nonneg (vorrWeightA_nonneg τ) (vorrBump_nonneg _)
        rw [Real.norm_of_nonneg hnn, vorrSmallH]
        exact mul_le_of_le_one_right (vorrWeightA_nonneg τ) (vorrBump_le_one _)
      have hsub_int : Ioc (s / 2) (2 * s / 3) ⊆ Ioc 0 1 := by
        intro τ hτ
        exact ⟨by linarith [hs.1, hτ.1], hτ.2.trans (by linarith [h_exp2_lt_one])⟩
      have h_int_ge : (∫ τ in (0 : ℝ)..1, vorrSmallH τ s) ≥
          ∫ τ in (s / 2)..(2 * s / 3), vorrSmallH τ s := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le (by linarith [hs.1] : s / 2 ≤ 2 * s / 3)]
        exact setIntegral_mono_set hint_smallH
          (Eventually.of_forall fun τ ↦ mul_nonneg (vorrWeightA_nonneg τ) (vorrBump_nonneg _))
          hsub_int.eventuallySubset
      have h_pt_ge : ∀ τ ∈ Icc (s / 2) (2 * s / 3),
          (2 * s * (2 : ℝ) ^ (3 / 2 : ℝ) * (Real.log (1 / s)) ^ (3 / 2 : ℝ))⁻¹ ≤
            vorrSmallH τ s := by
        intro τ hτ
        have hτ_pos : 0 < τ := by linarith [hs.1, hτ.1]
        have hτ_le_s : τ ≤ s := by linarith [hτ.2, hs.1]
        have hτ_mem : τ ∈ Ioc 0 (Real.exp (-2)) := ⟨hτ_pos, hτ_le_s.trans hs.2.le⟩
        have hsτ_ge : (3 / 2 : ℝ) ≤ s / τ := (le_div_iff₀ hτ_pos).mpr (by linarith [hτ.2])
        have hsτ_le : s / τ ≤ 2 := (div_le_iff₀ hτ_pos).mpr (by linarith [hτ.1])
        have hbump_ge : (1 / 2 : ℝ) ≤ vorrBump (s / τ) := by
          rw [vorrBump, abs_of_nonpos (by linarith), le_max_iff]
          right; linarith
        have hlog_τ_pos : 0 < Real.log (1 / τ) :=
          log_one_div_pos_of_le_exp hτ_pos (hτ_mem.2.trans (Real.exp_le_exp.mpr (by norm_num)))
        have hlog2_lt : Real.log 2 < 2 := by
          have h3 : (2 : ℝ) < Real.exp 2 := by
            have := Real.add_one_le_exp (2 : ℝ); linarith
          calc Real.log 2 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h3
            _ = 2 := Real.log_exp 2
        have hlog_τ_le : Real.log (1 / τ) ≤ 2 * Real.log (1 / s) := by
          have hinv_le : 1 / τ ≤ 2 * (1 / s) := by
            rw [mul_one_div, div_le_div_iff₀ hτ_pos hs.1]
            linarith [hτ.1]
          calc Real.log (1 / τ) ≤ Real.log (2 * (1 / s)) :=
                Real.log_le_log (one_div_pos.mpr hτ_pos) hinv_le
            _ = Real.log 2 + Real.log (1 / s) :=
                Real.log_mul (by norm_num) (one_div_pos.mpr hs.1).ne'
            _ ≤ 2 * Real.log (1 / s) := by linarith
        have hrpow_le : (Real.log (1 / τ)) ^ (3 / 2 : ℝ) ≤
            (2 : ℝ) ^ (3 / 2 : ℝ) * (Real.log (1 / s)) ^ (3 / 2 : ℝ) := by
          calc (Real.log (1 / τ)) ^ (3 / 2 : ℝ)
            _ ≤ (2 * Real.log (1 / s)) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow hlog_τ_pos.le hlog_τ_le (by norm_num)
            _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (Real.log (1 / s)) ^ (3 / 2 : ℝ) :=
                Real.mul_rpow (by norm_num) hlog_s_pos.le
        have hden_le : τ * (Real.log (1 / τ)) ^ (3 / 2 : ℝ) ≤
            s * (2 : ℝ) ^ (3 / 2 : ℝ) * (Real.log (1 / s)) ^ (3 / 2 : ℝ) := by
          rw [mul_assoc]
          exact mul_le_mul hτ_le_s hrpow_le (Real.rpow_pos_of_pos hlog_τ_pos _).le hs.1.le
        have hA_ge : (s * (2 : ℝ) ^ (3 / 2 : ℝ) * (Real.log (1 / s)) ^ (3 / 2 : ℝ))⁻¹ ≤
            vorrWeightA τ := by
          have hA : vorrWeightA τ = (τ * (Real.log (1 / τ)) ^ (3 / 2 : ℝ))⁻¹ := by
            simp [vorrWeightA, hτ_mem]
          rw [hA]
          exact inv_anti₀ (mul_pos hτ_pos (Real.rpow_pos_of_pos hlog_τ_pos _)) hden_le
        calc (2 * s * (2 : ℝ) ^ (3 / 2 : ℝ) * (Real.log (1 / s)) ^ (3 / 2 : ℝ))⁻¹
          _ = (s * (2 : ℝ) ^ (3 / 2 : ℝ) * (Real.log (1 / s)) ^ (3 / 2 : ℝ))⁻¹ * (1 / 2) := by
              rw [mul_inv, one_div]; ring
          _ ≤ vorrWeightA τ * vorrBump (s / τ) :=
              mul_le_mul hA_ge hbump_ge (by norm_num) (vorrWeightA_nonneg τ)
      have h_const_int :
          c₀ * (Real.log (1 / s)) ^ (-(3 / 2 : ℝ)) ≤ ∫ τ in (0 : ℝ)..1, vorrSmallH τ s := by
        have hle_const :
            (∫ τ in (s / 2)..(2 * s / 3),
              (2 * s * (2 : ℝ) ^ (3 / 2 : ℝ) * (Real.log (1 / s)) ^ (3 / 2 : ℝ))⁻¹) ≤
              ∫ τ in (s / 2)..(2 * s / 3), vorrSmallH τ s := by
          refine intervalIntegral.integral_mono_ae_restrict (by linarith [hs.1])
            intervalIntegrable_const ?_ ?_
          · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hs.1])]
            exact hint_smallH.mono_set hsub_int
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
            exact h_pt_ge τ hτ
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle_const
        have h_eq : (2 * s / 3 - s / 2) *
            (2 * s * (2 : ℝ) ^ (3 / 2 : ℝ) * (Real.log (1 / s)) ^ (3 / 2 : ℝ))⁻¹ =
            c₀ * (Real.log (1 / s)) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg hlog_s_pos.le]
          dsimp only [c₀]
          field_simp [hs.1.ne', (Real.rpow_pos_of_pos hlog_s_pos (3 / 2)).ne',
            (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (3 / 2)).ne']
          ring
        linarith [h_int_ge, hle_const, h_eq]
      have hmod_pos : 0 < logHolderModulus γ s := Real.rpow_pos_of_pos hlog_s_pos _
      calc c₀ * (Real.log (1 / s)) ^ (γ - 3 / 2)
        _ = (c₀ * (Real.log (1 / s)) ^ (-(3 / 2 : ℝ))) / logHolderModulus γ s := by
            rw [logHolderModulus_def, mul_div_assoc, ← Real.rpow_sub hlog_s_pos]
            congr 2; ring
        _ ≤ (∫ τ in (0 : ℝ)..1, vorrSmallH τ s) / logHolderModulus γ s :=
            div_le_div_of_nonneg_right h_const_int hmod_pos.le
    rw [eq_top_iff]
    refine le_iInf₂ fun r hr ↦ ?_
    by_contra hlt
    push Not at hlt
    set S : ℝ≥0∞ := ⨆ (β : E₃) (_ : β ∈ ball (0 : E₃) r) (_ : β ≠ 0), ENNReal.ofReal
      (∫ τ in (0 : ℝ)..1,
        ‖TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu β τ) -
          TauCeti.PDE.directionalConvection (ω τ) (u τ) (particleFlow hu 0 τ)‖ /
        logHolderModulus γ (dist β 0))
    have hS_ne : S ≠ ⊤ := hlt.ne
    let M : ℝ := max S.toReal 0 + 1
    have hM_nn : 0 ≤ M := by positivity
    have htend_atTop :
        Tendsto (fun s : ℝ ↦ c₀ * (Real.log (1 / s)) ^ (γ - 3 / 2)) (𝓝[>] 0) atTop := by
      have hinv : Tendsto (fun s : ℝ ↦ 1 / s) (𝓝[>] 0) atTop := by
        simpa only [one_div] using tendsto_inv_nhdsGT_zero
      have hlog : Tendsto (fun s : ℝ ↦ Real.log (1 / s)) (𝓝[>] 0) atTop :=
        Real.tendsto_log_atTop.comp hinv
      have hpow : Tendsto (fun s : ℝ ↦ (Real.log (1 / s)) ^ (γ - 3 / 2)) (𝓝[>] 0) atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hγ)).comp hlog
      exact hpow.const_mul_atTop hc₀_pos
    have hev_M : ∀ᶠ s : ℝ in 𝓝[>] 0, M ≤ c₀ * (Real.log (1 / s)) ^ (γ - 3 / 2) :=
      htend_atTop (Ici_mem_atTop M)
    have hev_ball : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 (min r (Real.exp (-2))) :=
      Ioo_mem_nhdsGT (lt_min hr (Real.exp_pos (-2)))
    obtain ⟨s, hs_M, hs_mem⟩ := (hev_M.and hev_ball).exists
    have hs_mem' : s ∈ Ioo 0 (Real.exp (-2)) := ⟨hs_mem.1, hs_mem.2.trans_le (min_le_right _ _)⟩
    let β : E₃ := EuclideanSpace.single 0 s
    have hβ_ball : β ∈ ball (0 : E₃) r := by
      rw [mem_ball, dist_zero_right]
      have hn : ‖β‖ = s := by simp [β, abs_of_pos hs_mem.1]
      rw [hn]
      exact hs_mem.2.trans_le (min_le_left _ _)
    have hβ_ne : β ≠ 0 := by
      intro h; have := congrArg (fun z : E₃ ↦ z 0) h; simp [β] at this; linarith [hs_mem.1]
    have hle_S : ENNReal.ofReal M ≤ S := by
      refine le_trans (ENNReal.ofReal_le_ofReal (hs_M.trans (h_lower_s s hs_mem'))) ?_
      exact le_iSup₂_of_le β hβ_ball (le_iSup_of_le hβ_ne le_rfl)
    have hM_le : M ≤ S.toReal := by
      simpa only [ENNReal.toReal_ofReal hM_nn] using ENNReal.toReal_mono hS_ne hle_S
    linarith [le_max_left S.toReal 0]

end InterchangeCounterexamples

end Papers.arxiv_2104_11484
