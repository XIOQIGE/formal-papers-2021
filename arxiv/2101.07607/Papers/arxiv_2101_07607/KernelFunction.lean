module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierpaolo De Blasi, Ramsés H. Mena, Igor Prünster, "Asymptotic behavior of the number of distinct
values in a sample from the geometric stick-breaking process", arXiv:2101.07607 (2021-01-19),
https://arxiv.org/abs/2101.07607. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Geometric Stick-Breaking Kernel Function and Fractional Integrals

This module defines the geometric stick-breaking kernel function
$f(t) = \frac{e^{-t}}{-\log(1 - e^{-t})}$ on $(0, \infty)$ (extended continuously by $0$ on
$(-\infty, 0]$), its primitive $F(x) = \int_0^x f(t)\,\mathrm{d}t$, and the fractional integrals
${}_\alpha F(x) = \frac{1}{\Gamma(\alpha + 1)} \int_0^x (x - t)^\alpha f(t)\,\mathrm{d}t$, and
proves their monotonicity, regularity, Euler–Mascheroni moment identity, integration-by-parts
expansions, and asymptotic formulas as $x \to \infty$.

## Main declarations

- `Papers.«arxiv-2101.07607».gsbKernel`: the kernel $f(t)$, extended by $0$ on
  $(-\infty, 0]$.
- `Papers.«arxiv-2101.07607».lemma_fprime`: complete analytic properties of $f(t)$
  (monotonicity, boundary limits, exponential tail equivalence, and Euler–Mascheroni integral).
- `Papers.«arxiv-2101.07607».gsbPrimitive`: the primitive
  $F(x) = \int_0^x f(t)\,\mathrm{d}t$, with Euler–Mascheroni asymptotic expansion
  $F(x) = x - \gamma + O(e^{-x})$.
- `Papers.«arxiv-2101.07607».gsbFracIntegral`: fractional integral ${}_\alpha F(x)$
  of order $\alpha$, iterated-primitive recurrence, integration-by-parts polynomial moment formula,
  integer-order two-term asymptotic expansion, and general $\rho > -1$ power-weighted limit.

## Source correspondence

* `knasymptotics-210119.tex`:
  - Notation (lines 210–214): `gsbFracIntegral`, `gsbFracIntegral_def`,
    `gsbFracIntegral_eq_riemannLiouvilleIntegral`.
  - Equation `\label{eq:m(x)}` and Lemma 1 (`\label{lemma:fprime}`, lines 341–354, Appendix lines
    982–1014): `gsbKernel`, `gsbKernel_def`, `gsbKernel_pos`, `gsbKernel_lt_one`,
    `gsbKernel_nonneg`, `gsbKernel_le_one`, `strictMonoOn_gsbKernel`, `monotoneOn_gsbKernel`,
    `tendsto_gsbKernel_zero`, `continuous_gsbKernel`, `tendsto_gsbKernel_atTop`,
    `one_sub_gsbKernel_le_exp_neg`, `isEquivalent_one_sub_gsbKernel`,
    `tendsto_one_sub_gsbKernel_div_exp_neg`, `integrableOn_one_sub_gsbKernel_Ioi`,
    `integral_one_sub_gsbKernel_Ioi`, `lemma_fprime`.
  - Equation `\label{eq:F(x)}` (lines 379–397): `gsbPrimitive`, `gsbPrimitive_def`,
    `gsbPrimitive_zero`, `gsbPrimitive_of_nonpos`, `continuous_gsbPrimitive`,
    `hasDerivAt_gsbPrimitive`, `gsbPrimitive_eq_sub_euler_add_tail`, `isBigO_gsbPrimitive_sub`,
    `gsbFracIntegral_zero_right`, `gsbFracIntegral_one_eq_integral`,
    `isBigO_gsbFracIntegral_one_sub`, `isBigO_gsbFracIntegral_one_sub_sq`.
  - Theorem 2 proof (lines 520–586): `gsbFracIntegral_zero`, `gsbFracIntegral_nat_succ`,
    `isBigO_gsbFracIntegral_nat_sub`, `isBigO_gsbFracIntegral_nat_sub_pow`,
    `integral_pow_div_factorial_mul_gsbKernel`,
    `integrableOn_pow_div_factorial_mul_one_sub_gsbKernel_Ioi`,
    `isBigO_integral_pow_div_factorial_mul_gsbKernel`,
    `double_integral_pow_div_factorial_mul_gsbKernel_eq`,
    `isBigO_double_integral_pow_div_factorial_mul_gsbKernel`.
  - Remark 2 (lines 630–636): `tendsto_integral_rpow_mul_gsbKernel_div`.

## Formalization notes

None.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2101_07607

/-! ### 1. The Kernel Function `gsbKernel` and Lemma 1 (`lemma_fprime`) -/

/-- The geometric stick-breaking kernel function
$f(t) = \frac{e^{-t}}{-\log(1 - e^{-t})}$ for $t > 0$, extended by $0$ for $t \le 0$. -/
noncomputable def gsbKernel (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else exp (-t) / (-log (1 - exp (-t)))

/-- Definitional unfolding of `gsbKernel`. -/
lemma gsbKernel_def (t : ℝ) :
    gsbKernel t = if t ≤ 0 then 0 else exp (-t) / (-log (1 - exp (-t))) := rfl

/-- On $(-\infty, 0]$, `gsbKernel` vanishes. -/
lemma gsbKernel_of_nonpos {t : ℝ} (ht : t ≤ 0) : gsbKernel t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `gsbKernel` at $0$. -/
@[simp, grind =] lemma gsbKernel_zero : gsbKernel 0 = 0 :=
  gsbKernel_of_nonpos le_rfl

/-- On $(0, \infty)$, `gsbKernel t` equals $e^{-t} / (-\log(1 - e^{-t}))$. -/
lemma gsbKernel_of_pos {t : ℝ} (ht : 0 < t) :
    gsbKernel t = exp (-t) / (-log (1 - exp (-t))) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge

private lemma exp_neg_mem_Ioo {t : ℝ} (ht : 0 < t) : exp (-t) ∈ Ioo (0 : ℝ) 1 :=
  ⟨exp_pos _, exp_lt_one_iff.mpr (by linarith)⟩

private lemma neg_log_one_sub_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < -log (1 - u) :=
  neg_pos.mpr (log_neg (by linarith [hu.2]) (by linarith [hu.1]))

private lemma gt_neg_log_one_sub {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : u < -log (1 - u) := by
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have hne : 1 - u ≠ 1 := by linarith [hu.1]
  have hlt := log_lt_sub_one_of_pos h1 hne
  linarith

private lemma neg_log_one_sub_lt_div {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    -log (1 - u) < u / (1 - u) := by
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have hinv : 0 < (1 - u)⁻¹ := inv_pos.mpr h1
  have hne : (1 - u)⁻¹ ≠ 1 := by
    intro heq
    have := inv_eq_one.mp heq
    linarith [hu.1]
  have hlt := log_lt_sub_one_of_pos hinv hne
  rw [log_inv] at hlt
  have hsub : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1.ne']; ring
  linarith

private lemma hasDerivAt_neg_log_one_sub {u : ℝ} (h1u : 1 - u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ -log (1 - x)) ((1 - u)⁻¹) u := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)
  have hd2 := (hd1.log h1u).neg
  have heq : -((0 - 1) / (1 - u)) = (1 - u)⁻¹ := by ring
  rwa [heq] at hd2

/-- Strict positivity $0 < f(t)$ for $t > 0$. -/
theorem gsbKernel_pos {t : ℝ} (ht : 0 < t) : 0 < gsbKernel t := by
  rw [gsbKernel_of_pos ht]
  exact div_pos (exp_pos _) (neg_log_one_sub_pos (exp_neg_mem_Ioo ht))

/-- Strict upper bound $f(t) < 1$ for $t > 0$. -/
theorem gsbKernel_lt_one {t : ℝ} (ht : 0 < t) : gsbKernel t < 1 := by
  rw [gsbKernel_of_pos ht, div_lt_one (neg_log_one_sub_pos (exp_neg_mem_Ioo ht))]
  exact gt_neg_log_one_sub (exp_neg_mem_Ioo ht)

/-- Global nonnegativity $0 \le f(t)$ for all $t \in \mathbb{R}$. -/
theorem gsbKernel_nonneg (t : ℝ) : 0 ≤ gsbKernel t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [gsbKernel_of_nonpos ht]
  · exact (gsbKernel_pos ht).le

/-- Global upper bound $f(t) \le 1$ for all $t \in \mathbb{R}$. -/
theorem gsbKernel_le_one (t : ℝ) : gsbKernel t ≤ 1 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [gsbKernel_of_nonpos ht]; norm_num
  · exact (gsbKernel_lt_one ht).le

/-- Global upper bound $1 - f(t) \le e^{-t}$ for all $t \ge 0$. -/
theorem one_sub_gsbKernel_le_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    1 - gsbKernel t ≤ exp (-t) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · rw [gsbKernel_of_pos hpos]
    have hu := exp_neg_mem_Ioo hpos
    have hlog := neg_log_one_sub_pos hu
    have h1u : 0 < 1 - exp (-t) := by linarith [hu.2]
    have hlt := (lt_div_iff₀ h1u).mp (neg_log_one_sub_lt_div hu)
    have hmul : (1 - exp (-t)) * (-log (1 - exp (-t))) ≤ exp (-t) := by linarith
    have hdiv : 1 - exp (-t) ≤ exp (-t) / (-log (1 - exp (-t))) :=
      (le_div_iff₀ hlog).mpr hmul
    linarith

private lemma strictAntiOn_aux :
    StrictAntiOn (fun u : ℝ ↦ u / (-log (1 - u))) (Ioo 0 1) := by
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x / (-log (1 - x)))
        ((-log (1 - u) - u / (1 - u)) / (-log (1 - u)) ^ 2) u := by
    intro u hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have hlog_ne : -log (1 - u) ≠ 0 := (neg_log_one_sub_pos hu).ne'
    have hd := (hasDerivAt_id' u).div (hasDerivAt_neg_log_one_sub h1u) hlog_ne
    have heq : (1 * -log (1 - u) - u * (1 - u)⁻¹) / (-log (1 - u)) ^ 2 =
        (-log (1 - u) - u / (1 - u)) / (-log (1 - u)) ^ 2 := by ring
    rwa [heq] at hd
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · intro u hu
    exact (hderiv u hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    rw [(hderiv u hu).deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (neg_log_one_sub_pos hu))
    linarith [neg_log_one_sub_lt_div hu]

/-- Strict monotonicity of `gsbKernel` on $[0, \infty)$. -/
theorem strictMonoOn_gsbKernel : StrictMonoOn gsbKernel (Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (mem_Ici.mp ha) with rfl | hapos
  · rw [gsbKernel_zero]
    exact gsbKernel_pos hab
  · have hbpos : 0 < b := hapos.trans hab
    rw [gsbKernel_of_pos hapos, gsbKernel_of_pos hbpos]
    exact strictAntiOn_aux (exp_neg_mem_Ioo hbpos) (exp_neg_mem_Ioo hapos)
      (exp_lt_exp.mpr (by linarith))

/-- Monotonicity of `gsbKernel` on $[0, \infty)$. -/
theorem monotoneOn_gsbKernel : MonotoneOn gsbKernel (Ici 0) :=
  strictMonoOn_gsbKernel.monotoneOn

/-- Right limit $\lim_{t \to 0^+} f(t) = 0$. -/
theorem tendsto_gsbKernel_zero : Tendsto gsbKernel (𝓝[>] 0) (𝓝 0) := by
  have heq : gsbKernel =ᶠ[𝓝[>] (0 : ℝ)] fun t ↦ exp (-t) / (-log (1 - exp (-t))) := by
    filter_upwards [self_mem_nhdsWithin] with t ht using gsbKernel_of_pos ht
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun t : ℝ ↦ 1 - exp (-t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun t : ℝ ↦ 1 - exp (-t) := by fun_prop
      simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mem_Ioi.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
  have hlog : Tendsto (fun t : ℝ ↦ -log (1 - exp (-t))) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h1)
  have hexp : Tendsto (fun t : ℝ ↦ exp (-t)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous fun t : ℝ ↦ exp (-t) := by fun_prop
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  exact hexp.div_atTop hlog

/-- Continuity of `gsbKernel` on all of $\mathbb{R}$. -/
theorem continuous_gsbKernel : Continuous gsbKernel := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : gsbKernel =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with t ht using gsbKernel_of_nonpos (le_of_lt ht)
    exact continuousAt_const.congr heq.symm
  · rw [ContinuousAt, gsbKernel_zero]
    nth_rw 1 [← nhdsLE_sup_nhdsGT]
    rw [tendsto_sup]
    refine ⟨?_, tendsto_gsbKernel_zero⟩
    have heq : gsbKernel =ᶠ[𝓝[≤] (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht using gsbKernel_of_nonpos ht
    exact tendsto_const_nhds.congr' heq.symm
  · have heq : gsbKernel =ᶠ[𝓝 x] fun t ↦ exp (-t) / (-log (1 - exp (-t))) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using gsbKernel_of_pos ht
    have h1 : 1 - exp (-x) ≠ 0 := by linarith [(exp_neg_mem_Ioo hx).2]
    have hlog : -log (1 - exp (-x)) ≠ 0 := (neg_log_one_sub_pos (exp_neg_mem_Ioo hx)).ne'
    have hcont : ContinuousAt (fun t : ℝ ↦ exp (-t) / (-log (1 - exp (-t)))) x := by
      fun_prop (disch := assumption)
    exact hcont.congr heq.symm

/-- Limit $\lim_{t \to \infty} f(t) = 1$. -/
theorem tendsto_gsbKernel_atTop : Tendsto gsbKernel atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun t ↦ 1 - exp (-t))
    (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have hsub : Tendsto (fun t : ℝ ↦ 1 - exp (-t)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_exp_neg_atTop_nhds_zero
    simpa using hsub
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith [one_sub_gsbKernel_le_exp_neg ht]
  · filter_upwards with t using gsbKernel_le_one t

private lemma tendsto_neg_log_one_sub_div_sq :
    Tendsto (fun u : ℝ ↦ (-log (1 - u) - u) / u ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun u ↦ u / (1 - u)) (g' := fun u ↦ 2 * u)
    ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have hd := (hasDerivAt_neg_log_one_sub h1u).sub (hasDerivAt_id' u)
    have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u]; ring
    rwa [heq] at hd
  · filter_upwards [self_mem_nhdsWithin] with u _
    simpa using hasDerivAt_pow 2 u
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using by positivity
  · have hcont : ContinuousAt (fun u : ℝ ↦ -log (1 - u) - u) 0 := by
      have : 1 - (0 : ℝ) ≠ 0 := by norm_num
      fun_prop (disch := assumption)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hcont : Continuous fun u : ℝ ↦ u ^ 2 := by fun_prop
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  · have heq : (fun u : ℝ ↦ (u / (1 - u)) / (2 * u)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun u ↦ 1 / (2 * (1 - u)) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      have hu0 : u ≠ 0 := hu.1.ne'
      have h1u : 1 - u ≠ 0 := by linarith [hu.2]
      field_simp [hu0, h1u]
    rw [tendsto_congr' heq]
    have hcont : ContinuousAt (fun u : ℝ ↦ 1 / (2 * (1 - u))) 0 := by
      have : 2 * (1 - (0 : ℝ)) ≠ 0 := by norm_num
      fun_prop (disch := assumption)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Tail limit $\lim_{t \to \infty} \frac{1 - f(t)}{e^{-t} / 2} = 1$. -/
theorem tendsto_one_sub_gsbKernel_div_exp_neg :
    Tendsto (fun t : ℝ ↦ (1 - gsbKernel t) / (exp (-t) / 2)) atTop (𝓝 1) := by
  have hu_tendsto : Tendsto (fun t : ℝ ↦ exp (-t)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero,
      Eventually.of_forall fun t ↦ exp_pos (-t)⟩
  have hnum := tendsto_neg_log_one_sub_div_sq.comp hu_tendsto
  have hden : Tendsto (fun u : ℝ ↦ -log (1 - u) / u) (𝓝[>] 0) (𝓝 1) := by
    refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun u ↦ (1 - u)⁻¹) (g' := fun _ ↦ 1)
      ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      exact hasDerivAt_neg_log_one_sub (by linarith [hu.2])
    · filter_upwards [self_mem_nhdsWithin] with u _ using hasDerivAt_id' u
    · filter_upwards [self_mem_nhdsWithin] with _ _ using one_ne_zero
    · have hcont : ContinuousAt (fun u : ℝ ↦ -log (1 - u)) 0 := by
        have : 1 - (0 : ℝ) ≠ 0 := by norm_num
        fun_prop (disch := assumption)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · exact tendsto_id.mono_left nhdsWithin_le_nhds
    · have hcont : ContinuousAt (fun u : ℝ ↦ (1 - u)⁻¹ / (1 : ℝ)) 0 := by
        have : 1 - (0 : ℝ) ≠ 0 := by norm_num
        fun_prop (disch := assumption)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hcomb : Tendsto
      (fun t : ℝ ↦ 2 * ((-log (1 - exp (-t)) - exp (-t)) / exp (-t) ^ 2) /
        (-log (1 - exp (-t)) / exp (-t))) atTop (𝓝 (2 * (1 / 2) / 1)) :=
    (hnum.const_mul 2).div (hden.comp hu_tendsto) one_ne_zero
  rw [show (2 : ℝ) * (1 / 2) / 1 = 1 by norm_num] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [gsbKernel_of_pos ht]
  have hu := exp_neg_mem_Ioo ht
  have he0 : exp (-t) ≠ 0 := hu.1.ne'
  have hlog : log (1 - exp (-t)) ≠ 0 := by
    have := (neg_log_one_sub_pos hu).ne'
    exact fun h ↦ this (by simp [h])
  field_simp [he0, hlog]
  ring

/-- Asymptotic equivalence $1 - f(t) \sim e^{-t} / 2$ as $t \to \infty$. -/
theorem isEquivalent_one_sub_gsbKernel :
    (fun t : ℝ ↦ 1 - gsbKernel t) ~[atTop] (fun t : ℝ ↦ exp (-t) / 2) := by
  rw [isEquivalent_iff_tendsto_one]
  · exact tendsto_one_sub_gsbKernel_div_exp_neg
  · filter_upwards with t
    positivity

/-- Integrability of $1 - f(t)$ on $(0, \infty)$. -/
theorem integrableOn_one_sub_gsbKernel_Ioi :
    IntegrableOn (fun t : ℝ ↦ 1 - gsbKernel t) (Ioi 0) volume := by
  have hexp : IntegrableOn (fun t : ℝ ↦ exp (-t)) (Ioi 0) volume := by
    simpa using integrableOn_exp_neg_Ioi (0 : ℝ)
  refine hexp.mono' ?_ ?_
  · exact (continuous_const.sub continuous_gsbKernel).measurable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hnonneg : 0 ≤ 1 - gsbKernel t := sub_nonneg.mpr (gsbKernel_le_one t)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact one_sub_gsbKernel_le_exp_neg ht.le

/-- Euler–Mascheroni integral identity $\int_0^\infty (1 - f(t))\,\mathrm{d}t = \gamma$. -/
theorem integral_one_sub_gsbKernel_Ioi :
    ∫ t in Ioi (0 : ℝ), (1 - gsbKernel t) = eulerMascheroniConstant := by
  let φ : ℝ → ℝ := fun x ↦ -log (1 - exp (-x))
  let φ' : ℝ → ℝ := fun x ↦ -(exp (-x) / (1 - exp (-x)))
  have hφ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' x) (Ioi 0) x := by
    intro x (hx : 0 < x)
    have h1x : 1 - exp (-x) ≠ 0 := by linarith [(exp_neg_mem_Ioo hx).2]
    have hd_neg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id' x).neg
    have hd_exp : HasDerivAt (fun t : ℝ ↦ exp (-t)) (exp (-x) * (-1)) x := hd_neg.exp
    have hd_log := (hasDerivAt_neg_log_one_sub h1x).comp x hd_exp
    have heq : (1 - exp (-x))⁻¹ * (exp (-x) * (-1)) = φ' x := by dsimp [φ']; ring
    rw [heq] at hd_log
    exact hd_log.hasDerivWithinAt
  have hφ_inv : ∀ x ∈ Ioi (0 : ℝ), φ (φ x) = x := by
    intro x (hx : 0 < x)
    have h1x : 0 < 1 - exp (-x) := by linarith [(exp_neg_mem_Ioo hx).2]
    dsimp [φ]
    rw [neg_neg, exp_log h1x, sub_sub_cancel, log_exp, neg_neg]
  have hφ_pos : ∀ x ∈ Ioi (0 : ℝ), φ x ∈ Ioi (0 : ℝ) :=
    fun x hx ↦ neg_log_one_sub_pos (exp_neg_mem_Ioo hx)
  have hφ_inj : InjOn φ (Ioi 0) := by
    intro x hx y hy hxy
    rw [← hφ_inv x hx, hxy, hφ_inv y hy]
  have hφ_img : φ '' Ioi 0 = Ioi 0 := by
    ext y
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hφ_pos x hx
    · intro hy
      exact ⟨φ y, hφ_pos y hy, hφ_inv y hy⟩
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
    (fun t ↦ 1 - gsbKernel t)
  rw [hφ_img] at hjac
  rw [hjac, eulerMascheroniConstant_eq_integral]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  have hφx : 0 < φ x := hφ_pos x hx
  have h1x : 0 < 1 - exp (-x) := by linarith [(exp_neg_mem_Ioo hx).2]
  have hderiv_pos : 0 < exp (-x) / (1 - exp (-x)) := div_pos (exp_pos _) h1x
  change |-(exp (-x) / (1 - exp (-x)))| * (1 - gsbKernel (φ x)) =
    (1 / (1 - exp (-x)) - 1 / x) * exp (-x)
  rw [abs_neg, abs_of_pos hderiv_pos, gsbKernel_of_pos hφx]
  have hlog_φ : -log (1 - exp (-φ x)) = x := hφ_inv x hx
  have hexp_φ : exp (-φ x) = 1 - exp (-x) := by
    dsimp [φ]
    rw [neg_neg, exp_log h1x]
  rw [hlog_φ, hexp_φ]
  field_simp [h1x.ne', hx.ne']

/-- Complete analytic properties of `gsbKernel`: `gsbKernel` is nondecreasing on $[0, \infty)$
with $\lim_{t \to 0^+} f(t) = 0$, $\lim_{t \to \infty} f(t) = 1$, $1 - f(t) \sim e^{-t} / 2$ as
$t \to \infty$, and $\int_0^\infty (1 - f(t))\,\mathrm{d}t = \gamma$. -/
theorem lemma_fprime :
    MonotoneOn gsbKernel (Ici 0) ∧
      Tendsto gsbKernel (𝓝[>] 0) (𝓝 0) ∧
      Tendsto gsbKernel atTop (𝓝 1) ∧
      ((fun t : ℝ ↦ 1 - gsbKernel t) ~[atTop] (fun t : ℝ ↦ exp (-t) / 2)) ∧
      ∫ t in Ioi (0 : ℝ), (1 - gsbKernel t) = eulerMascheroniConstant :=
  ⟨monotoneOn_gsbKernel, tendsto_gsbKernel_zero, tendsto_gsbKernel_atTop,
    isEquivalent_one_sub_gsbKernel, integral_one_sub_gsbKernel_Ioi⟩

/-! ### 2. Primitive `gsbPrimitive` and Fractional Integrals `gsbFracIntegral` -/

/-- Primitive $F(x) = \int_0^x f(t)\,\mathrm{d}t$ of the geometric stick-breaking kernel. -/
noncomputable def gsbPrimitive (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, gsbKernel t

/-- Definitional unfolding of `gsbPrimitive`. -/
lemma gsbPrimitive_def (x : ℝ) :
    gsbPrimitive x = ∫ t in (0 : ℝ)..x, gsbKernel t := rfl

/-- Evaluation of `gsbPrimitive` at $0$. -/
@[simp, grind =] lemma gsbPrimitive_zero : gsbPrimitive 0 = 0 :=
  intervalIntegral.integral_same

/-- On $(-\infty, 0]$, `gsbPrimitive` vanishes because `gsbKernel` vanishes on $(-\infty, 0]$. -/
lemma gsbPrimitive_of_nonpos {x : ℝ} (hx : x ≤ 0) : gsbPrimitive x = 0 := by
  rw [gsbPrimitive_def, intervalIntegral.integral_symm]
  have hcongr : ∫ t in x..(0 : ℝ), gsbKernel t = ∫ _ in x..(0 : ℝ), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    exact gsbKernel_of_nonpos ht.2
  simp [hcongr]

/-- Derivative $F'(x) = f(x)$ for all $x \in \mathbb{R}$. -/
theorem hasDerivAt_gsbPrimitive (x : ℝ) : HasDerivAt gsbPrimitive (gsbKernel x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_gsbKernel.intervalIntegrable 0 x)
    continuous_gsbKernel.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_gsbKernel.continuousAt

/-- Continuity of `gsbPrimitive` on $\mathbb{R}$. -/
theorem continuous_gsbPrimitive : Continuous gsbPrimitive :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_gsbPrimitive x).continuousAt

/-- Exact identity $F(x) = x - \gamma + \int_x^\infty (1 - f(t))\,\mathrm{d}t$ for $x \ge 0$. -/
theorem gsbPrimitive_eq_sub_euler_add_tail {x : ℝ} (hx : 0 ≤ x) :
    gsbPrimitive x = x - eulerMascheroniConstant + ∫ t in Ioi x, (1 - gsbKernel t) := by
  have hint_x : IntegrableOn (fun t : ℝ ↦ 1 - gsbKernel t) (Ioi x) volume :=
    integrableOn_one_sub_gsbKernel_Ioi.mono_set (Ioi_subset_Ioi hx)
  have hsplit :=
    intervalIntegral.integral_interval_add_Ioi integrableOn_one_sub_gsbKernel_Ioi hint_x
  rw [integral_one_sub_gsbKernel_Ioi] at hsplit
  have h0x : (∫ t in (0 : ℝ)..x, (1 - gsbKernel t)) = x - gsbPrimitive x := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_gsbKernel.intervalIntegrable 0 x)]
    simp [gsbPrimitive_def]
  linarith

private lemma tail_integral_one_sub_gsbKernel_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ∫ t in Ioi x, (1 - gsbKernel t) ∧ ∫ t in Ioi x, (1 - gsbKernel t) ≤ exp (-x) := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun t _ ↦ sub_nonneg.mpr (gsbKernel_le_one t), ?_⟩
  rw [← integral_exp_neg_Ioi x]
  refine setIntegral_mono_on
    (integrableOn_one_sub_gsbKernel_Ioi.mono_set (Ioi_subset_Ioi hx))
    (integrableOn_exp_neg_Ioi x) measurableSet_Ioi fun t (ht : x < t) ↦ ?_
  exact one_sub_gsbKernel_le_exp_neg (hx.trans ht.le)

/-- Asymptotic expansion $F(x) - (x - \gamma) = O(e^{-x})$ as $x \to \infty$. -/
theorem isBigO_gsbPrimitive_sub :
    (fun x : ℝ ↦ gsbPrimitive x - (x - eulerMascheroniConstant)) =O[atTop]
      (fun x : ℝ ↦ exp (-x)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [gsbPrimitive_eq_sub_euler_add_tail hx, add_sub_cancel_left]
  obtain ⟨h0, hle⟩ := tail_integral_one_sub_gsbKernel_bounds hx
  rw [Real.norm_eq_abs, abs_of_nonneg h0, Real.norm_eq_abs, abs_of_pos (exp_pos _), one_mul]
  exact hle

/-- Fractional integral of order $\alpha$ of $F$:
${}_\alpha F(x) = \frac{1}{\Gamma(\alpha + 1)} \int_0^x (x - t)^\alpha f(t)\,\mathrm{d}t$. -/
noncomputable def gsbFracIntegral (α x : ℝ) : ℝ :=
  (Gamma (α + 1))⁻¹ * ∫ t in (0 : ℝ)..x, (x - t) ^ α * gsbKernel t

/-- Definitional unfolding of `gsbFracIntegral`. -/
lemma gsbFracIntegral_def (α x : ℝ) :
    gsbFracIntegral α x = (Gamma (α + 1))⁻¹ * ∫ t in (0 : ℝ)..x, (x - t) ^ α * gsbKernel t := rfl

/-- At order $\alpha = 0$, ${}_0 F(x) = F(x)$. -/
@[simp, grind =] theorem gsbFracIntegral_zero (x : ℝ) :
    gsbFracIntegral 0 x = gsbPrimitive x := by
  simp [gsbFracIntegral_def, gsbPrimitive_def]

/-- Evaluation of `gsbFracIntegral α` at $x = 0$. -/
@[simp, grind =] theorem gsbFracIntegral_zero_right (α : ℝ) :
    gsbFracIntegral α 0 = 0 := by
  simp [gsbFracIntegral_def]

/-- For $x \ge 0$, `gsbFracIntegral α x` coincides with the left-sided Riemann–Liouville
fractional integral `(I_{0^+}^{\alpha + 1} gsbKernel)(x)`. -/
theorem gsbFracIntegral_eq_riemannLiouvilleIntegral (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    gsbFracIntegral α x = riemannLiouvilleIntegral (α + 1) 0 gsbKernel x := by
  rw [gsbFracIntegral_def, riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo, add_sub_cancel_right, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [smul_eq_mul, div_eq_mul_inv]
  ring

private lemma gsbFracIntegral_nat_eq (k : ℕ) (x : ℝ) :
    gsbFracIntegral (k : ℝ) x =
      ((k.factorial : ℝ))⁻¹ * ∫ t in (0 : ℝ)..x, (x - t) ^ k * gsbKernel t := by
  rw [gsbFracIntegral_def, Gamma_nat_eq_factorial]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [rpow_natCast]

/-- Iterated primitive recurrence ${}_{k+1} F(x) = \int_0^x {}_k F(t)\,\mathrm{d}t$ for
$k \in \mathbb{N}$ and $x \ge 0$. -/
theorem gsbFracIntegral_nat_succ (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    gsbFracIntegral ((k + 1 : ℕ) : ℝ) x = ∫ t in (0 : ℝ)..x, gsbFracIntegral (k : ℝ) t := by
  simp_rw [gsbFracIntegral_nat_eq]
  rw [intervalIntegral.integral_const_mul]
  let G : ℝ → ℝ → ℝ := fun t s ↦ if s ≤ t then (t - s) ^ k * gsbKernel s else 0
  have hinner : ∀ t ∈ uIcc (0 : ℝ) x,
      (∫ s in (0 : ℝ)..t, (t - s) ^ k * gsbKernel s) = ∫ s in (0 : ℝ)..x, G t s := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have hIt1 : IntervalIntegrable (G t) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      have hcont : Continuous fun s : ℝ ↦ (t - s) ^ k * gsbKernel s :=
        ((continuous_const.sub continuous_id).pow k).mul continuous_gsbKernel
      exact hcont.integrableOn_Ioc.congr_fun
        (fun s hs ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h).symm) measurableSet_Ioc
    have hIt2 : IntervalIntegrable (G t) volume t x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2]
      exact (integrableOn_zero (s := Ioc t x)).congr_fun
        (fun s hs ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h hs.1.not_ge).symm) measurableSet_Ioc
    rw [← intervalIntegral.integral_add_adjacent_intervals hIt1 hIt2]
    have h1 : (∫ s in (0 : ℝ)..t, G t s) = ∫ s in (0 : ℝ)..t, (t - s) ^ k * gsbKernel s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      exact ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
    have h2 : (∫ s in t..x, G t s) = 0 := by
      rw [intervalIntegral.integral_of_le ht.2]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hs.1.not_ge
    rw [h1, h2, add_zero]
  rw [intervalIntegral.integral_congr hinner]
  have hG_int : IntegrableOn (Function.uncurry G) (uIoc 0 x ×ˢ uIoc 0 x) volume := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ k * gsbKernel p.2 :=
      ((continuous_fst.sub continuous_snd).pow k).mul (continuous_gsbKernel.comp continuous_snd)
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      isClosed_le continuous_snd continuous_fst |>.measurableSet
    have heq : Function.uncurry G =
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ k * gsbKernel p.2) := by
      ext ⟨t, s⟩
      simp [Function.uncurry, G, Set.indicator]
    rw [heq]
    exact ((hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)).indicator hmeas
  rw [intervalIntegral_intervalIntegral_swap hG_int]
  have houter : ∀ s ∈ uIcc (0 : ℝ) x,
      (∫ t in (0 : ℝ)..x, G t s) = (x - s) ^ (k + 1) / (k + 1 : ℝ) * gsbKernel s := by
    intro s hs
    rw [uIcc_of_le hx] at hs
    have hIs1 : IntervalIntegrable (fun t ↦ G t s) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1]
      exact (integrableOn_zero (s := Ioo 0 s)).congr_fun
        (fun t ht ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h ht.2.not_ge).symm) measurableSet_Ioo
    have hIs2 : IntervalIntegrable (fun t ↦ G t s) volume s x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2]
      have hcont : Continuous fun t : ℝ ↦ (t - s) ^ k * gsbKernel s :=
        ((continuous_id.sub continuous_const).pow k).mul continuous_const
      exact hcont.integrableOn_Ioc.congr_fun
        (fun t ht ↦ (ite_eq_left_iff.mpr fun h ↦ absurd ht.1.le h).symm) measurableSet_Ioc
    rw [← intervalIntegral.integral_add_adjacent_intervals hIs1 hIs2]
    have h1 : (∫ t in (0 : ℝ)..s, G t s) = 0 := by
      rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd h ht.2.not_ge
    have h2 : (∫ t in s..x, G t s) = ∫ t in s..x, (t - s) ^ k * gsbKernel s := by
      rw [intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_of_le hs.2]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      exact ite_eq_left_iff.mpr fun h ↦ absurd ht.1.le h
    rw [h1, zero_add, h2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ k) s, sub_self, integral_pow]
    simp
  rw [intervalIntegral.integral_congr houter]
  have hpull : (∫ s in (0 : ℝ)..x, (x - s) ^ (k + 1) / (k + 1 : ℝ) * gsbKernel s) =
      (k + 1 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..x, (x - s) ^ (k + 1) * gsbKernel s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hpull, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hk1, hkfac]

/-- Order-$1$ fractional integral identity ${}_1 F(x) = \int_0^x F(t)\,\mathrm{d}t$ for
$x \ge 0$. -/
theorem gsbFracIntegral_one_eq_integral {x : ℝ} (hx : 0 ≤ x) :
    gsbFracIntegral 1 x = ∫ t in (0 : ℝ)..x, gsbPrimitive t := by
  have h := gsbFracIntegral_nat_succ 0 hx
  simpa using h

private lemma continuous_gsbFracIntegral_nat (k : ℕ) : Continuous (gsbFracIntegral (k : ℝ)) := by
  have hcont : Continuous fun x : ℝ ↦
      ((k.factorial : ℝ))⁻¹ *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * x ^ j * ∫ t in (0 : ℝ)..x, (-t) ^ (k - j) * gsbKernel t := by
    refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_)
    refine (continuous_const.mul (continuous_pow j)).mul ?_
    exact intervalIntegral.continuous_primitive
      (fun a b ↦ ((continuous_neg.pow _).mul continuous_gsbKernel).intervalIntegrable a b) 0
  refine hcont.congr fun x ↦ ?_
  rw [gsbFracIntegral_nat_eq]
  congr 1
  have hbin : ∀ t : ℝ, (x - t) ^ k * gsbKernel t =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * x ^ j * ((-t) ^ (k - j) * gsbKernel t) := by
    intro t
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ j ∈ Finset.range (k + 1), IntervalIntegrable
      (fun t : ℝ ↦ (k.choose j : ℝ) * x ^ j * ((-t) ^ (k - j) * gsbKernel t)) volume 0 x := by
    intro j _
    exact (continuous_const.mul ((continuous_neg.pow _).mul continuous_gsbKernel))
      |>.intervalIntegrable 0 x
  rw [← Finset.sum_congr rfl fun j _ ↦
    intervalIntegral.integral_const_mul ((k.choose j : ℝ) * x ^ j)
      (fun t ↦ (-t) ^ (k - j) * gsbKernel t),
    ← intervalIntegral.integral_finsetSum hint]
  exact intervalIntegral.integral_congr fun t _ ↦ (hbin t).symm

private lemma hasDerivAt_gsbFracIntegral_nat_succ (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gsbFracIntegral ((k + 1 : ℕ) : ℝ)) (gsbFracIntegral (k : ℝ) x) x := by
  have hk_cont := continuous_gsbFracIntegral_nat k
  have hprim : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, gsbFracIntegral (k : ℝ) t)
      (gsbFracIntegral (k : ℝ) x) x :=
    intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 x)
      hk_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hk_cont.continuousAt
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
  exact gsbFracIntegral_nat_succ k hy.le

/-- Exact remainder for ${}_1 F(x)$: ${}_1 F(x) = \frac{(x - \gamma)^2}{2} + O(1)$ as
$x \to \infty$. -/
theorem isBigO_gsbFracIntegral_one_sub_sq :
    (fun x : ℝ ↦ gsbFracIntegral 1 x - (x - eulerMascheroniConstant) ^ 2 / 2) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  let R : ℝ → ℝ := fun t ↦ ∫ s in Ioi t, (1 - gsbKernel s)
  have hR_cont : ContinuousOn R (Ici 0) := by
    have heq : EqOn R (fun t ↦ gsbPrimitive t - (t - eulerMascheroniConstant)) (Ici 0) := by
      intro t (ht : 0 ≤ t)
      dsimp [R]
      linarith [gsbPrimitive_eq_sub_euler_add_tail ht]
    exact (continuous_gsbPrimitive.sub (continuous_id.sub continuous_const)).continuousOn.congr heq
  have hR_bound : ∀ x : ℝ, 0 ≤ x → |∫ t in (0 : ℝ)..x, R t| ≤ 1 := by
    intro x hx
    have h0 : 0 ≤ ∫ t in (0 : ℝ)..x, R t := by
      refine intervalIntegral.integral_nonneg hx fun t ht ↦ ?_
      exact (tail_integral_one_sub_gsbKernel_bounds ht.1).1
    have hle : (∫ t in (0 : ℝ)..x, R t) ≤ ∫ t in (0 : ℝ)..x, exp (-t) := by
      refine intervalIntegral.integral_mono_on hx
        (hR_cont.mono Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hx)
        ((continuous_exp.comp continuous_neg).intervalIntegrable 0 x) fun t ht ↦ ?_
      exact (tail_integral_one_sub_gsbKernel_bounds ht.1).2
    have hexp_int : (∫ t in (0 : ℝ)..x, exp (-t)) = 1 - exp (-x) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun s ↦ -exp (-s)) (exp (-t)) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id' t).neg
        have h2 := h1.exp.neg
        have heq : -(exp (-t) * -1) = exp (-t) := by ring
        rwa [heq] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_exp.comp continuous_neg).intervalIntegrable 0 x), neg_zero, exp_zero]
      ring
    rw [abs_of_nonneg h0]
    linarith [exp_pos (-x)]
  refine IsBigO.of_bound (1 + eulerMascheroniConstant ^ 2 / 2) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [gsbFracIntegral_one_eq_integral hx]
  have hcongr : (∫ t in (0 : ℝ)..x, gsbPrimitive t) =
      ∫ t in (0 : ℝ)..x, ((t - eulerMascheroniConstant) + R t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    exact gsbPrimitive_eq_sub_euler_add_tail ht.1
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t - eulerMascheroniConstant) volume 0 x :=
    (continuous_id.sub continuous_const).intervalIntegrable 0 x
  have hint2 : IntervalIntegrable R volume 0 x :=
    hR_cont.mono Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hx
  have hlin : (∫ t in (0 : ℝ)..x, (t - eulerMascheroniConstant)) =
      (x - eulerMascheroniConstant) ^ 2 / 2 - eulerMascheroniConstant ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 x)
      intervalIntegrable_const,
      show (∫ t in (0 : ℝ)..x, t) = ∫ t in (0 : ℝ)..x, t ^ 1 by simp, integral_pow,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
    ring
  rw [hcongr, intervalIntegral.integral_add hint1 hint2, hlin]
  have hdiff : (x - eulerMascheroniConstant) ^ 2 / 2 - eulerMascheroniConstant ^ 2 / 2 +
      (∫ t in (0 : ℝ)..x, R t) - (x - eulerMascheroniConstant) ^ 2 / 2 =
      (∫ t in (0 : ℝ)..x, R t) - eulerMascheroniConstant ^ 2 / 2 := by ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  have hsq_nn : 0 ≤ eulerMascheroniConstant ^ 2 / 2 := by positivity
  have htri : |(∫ t in (0 : ℝ)..x, R t) - eulerMascheroniConstant ^ 2 / 2| ≤
      |∫ t in (0 : ℝ)..x, R t| + eulerMascheroniConstant ^ 2 / 2 := by
    calc
      |(∫ t in (0 : ℝ)..x, R t) - eulerMascheroniConstant ^ 2 / 2|
        ≤ |∫ t in (0 : ℝ)..x, R t| + |eulerMascheroniConstant ^ 2 / 2| := abs_sub _ _
      _ = |∫ t in (0 : ℝ)..x, R t| + eulerMascheroniConstant ^ 2 / 2 := by
        rw [abs_of_nonneg hsq_nn]
  linarith [hR_bound x hx]

/-- Two-term expansion ${}_1 F(x) = \frac{x^2 - 2\gamma x}{2} + O(1)$ as $x \to \infty$. -/
theorem isBigO_gsbFracIntegral_one_sub :
    (fun x : ℝ ↦ gsbFracIntegral 1 x - (x ^ 2 - 2 * eulerMascheroniConstant * x) / 2) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hconst : (fun _ : ℝ ↦ eulerMascheroniConstant ^ 2 / 2) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_const_const _ one_ne_zero _
  have hadd := isBigO_gsbFracIntegral_one_sub_sq.add hconst
  refine hadd.congr' ?_ EventuallyEq.rfl
  filter_upwards with x
  ring

/-- Shifted-power expansion ${}_k F(x) = \frac{(x - \gamma)^{k+1}}{(k + 1)!} + O(x^{k - 1})$ as
$x \to \infty$ for every integer $k \ge 1$. -/
theorem isBigO_gsbFracIntegral_nat_sub_pow :
    ∀ {k : ℕ}, 1 ≤ k →
      (fun x : ℝ ↦ gsbFracIntegral (k : ℝ) x -
        (x - eulerMascheroniConstant) ^ (k + 1) / ((k + 1).factorial : ℝ)) =O[atTop]
        (fun x : ℝ ↦ x ^ (k - 1))
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    simpa [Nat.factorial] using isBigO_gsbFracIntegral_one_sub_sq
  | k + 2, _ => by
    have ih := isBigO_gsbFracIntegral_nat_sub_pow (k := k + 1) (by omega)
    rw [isBigO_iff] at ih ⊢
    obtain ⟨C, hC⟩ := ih
    rw [eventually_atTop] at hC
    obtain ⟨M₀, hM₀⟩ := hC
    let M : ℝ := max 1 M₀
    have hM1 : 1 ≤ M := le_max_left 1 M₀
    have hM0 : 0 ≤ M := zero_le_one.trans hM1
    let E : ℝ → ℝ := fun t ↦
      gsbFracIntegral ((k + 1 : ℕ) : ℝ) t -
        (t - eulerMascheroniConstant) ^ (k + 2) / ((k + 2).factorial : ℝ)
    have hE_cont : Continuous E :=
      (continuous_gsbFracIntegral_nat (k + 1)).sub
        (((continuous_id.sub continuous_const).pow (k + 2)).div_const _)
    let A : ℝ := |∫ t in (0 : ℝ)..M, E t| +
      |(-eulerMascheroniConstant) ^ (k + 3) / ((k + 3).factorial : ℝ)|
    refine ⟨A + |C|, ?_⟩
    rw [eventually_atTop]
    refine ⟨M, fun x hx ↦ ?_⟩
    have hx0 : 0 ≤ x := hM0.trans hx
    have hx1 : 1 ≤ x := hM1.trans hx
    rw [gsbFracIntegral_nat_succ (k + 1) hx0]
    have hcongr : (∫ t in (0 : ℝ)..x, gsbFracIntegral ((k + 1 : ℕ) : ℝ) t) =
        ∫ t in (0 : ℝ)..x,
          ((t - eulerMascheroniConstant) ^ (k + 2) / ((k + 2).factorial : ℝ) + E t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [E]; ring
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ (t - eulerMascheroniConstant) ^ (k + 2) / ((k + 2).factorial : ℝ))
        volume 0 x :=
      (((continuous_id.sub continuous_const).pow (k + 2)).div_const _).intervalIntegrable 0 x
    have hint2 : IntervalIntegrable E volume 0 x := hE_cont.intervalIntegrable 0 x
    have hpoly : (∫ t in (0 : ℝ)..x,
          (t - eulerMascheroniConstant) ^ (k + 2) / ((k + 2).factorial : ℝ)) =
        ((x - eulerMascheroniConstant) ^ (k + 3) - (-eulerMascheroniConstant) ^ (k + 3)) /
          ((k + 3).factorial : ℝ) := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (k + 2)) eulerMascheroniConstant,
        zero_sub, integral_pow]
      have hfac : ((k + 3).factorial : ℝ) = ((k + 2 : ℕ) + 1 : ℝ) * ((k + 2).factorial : ℝ) := by
        rw [show k + 3 = (k + 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one]
      have hne1 : ((k + 2 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      have hne2 : ((k + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]
      field_simp [hne1, hne2]
    have hsplit_E : (∫ t in (0 : ℝ)..x, E t) =
        (∫ t in (0 : ℝ)..M, E t) + ∫ t in M..x, E t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hE_cont.intervalIntegrable 0 M) (hE_cont.intervalIntegrable M x)).symm
    have htail_E : |∫ t in M..x, E t| ≤ |C| * x ^ (k + 1) := by
      have hnorm_le : ‖∫ t in M..x, E t‖ ≤ ∫ t in M..x, |C| * t ^ k := by
        calc
          ‖∫ t in M..x, E t‖ ≤ ∫ t in M..x, ‖E t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx
          _ ≤ ∫ t in M..x, |C| * t ^ k := by
            refine intervalIntegral.integral_mono_on hx
              (hE_cont.norm.intervalIntegrable M x)
              ((continuous_const.mul (continuous_pow k)).intervalIntegrable M x) fun t ht ↦ ?_
            have htM₀ : M₀ ≤ t := (le_max_right 1 M₀).trans ht.1
            have ht0 : 0 ≤ t := hM0.trans ht.1
            have hCt := hM₀ t htM₀
            rw [show k + 1 - 1 = k by omega, Real.norm_eq_abs,
              Real.norm_of_nonneg (pow_nonneg ht0 k)] at hCt
            have hEt : ‖E t‖ ≤ C * t ^ k := by
              simpa [E, Real.norm_eq_abs] using hCt
            exact hEt.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg ht0 k))
      rw [intervalIntegral.integral_const_mul, integral_pow] at hnorm_le
      rw [Real.norm_eq_abs] at hnorm_le
      have hpow_le : (x ^ (k + 1) - M ^ (k + 1)) / (k + 1 : ℝ) ≤ x ^ (k + 1) := by
        have hM_nn : 0 ≤ M ^ (k + 1) := pow_nonneg hM0 (k + 1)
        have hx_nn : 0 ≤ x ^ (k + 1) := pow_nonneg hx0 (k + 1)
        have hk1_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        calc
          (x ^ (k + 1) - M ^ (k + 1)) / (k + 1 : ℝ)
            ≤ x ^ (k + 1) / (k + 1 : ℝ) := by gcongr; linarith
          _ ≤ x ^ (k + 1) / 1 := div_le_div_of_nonneg_left hx_nn zero_lt_one hk1_ge
          _ = x ^ (k + 1) := div_one _
      exact hnorm_le.trans (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg C))
    have hpow_ge_one : (1 : ℝ) ≤ x ^ (k + 1) := one_le_pow₀ hx1
    rw [hcongr, intervalIntegral.integral_add hint1 hint2, hpoly, hsplit_E]
    have halg : ((x - eulerMascheroniConstant) ^ (k + 3) - (-eulerMascheroniConstant) ^ (k + 3)) /
          ((k + 3).factorial : ℝ) + ((∫ t in (0 : ℝ)..M, E t) + ∫ t in M..x, E t) -
        (x - eulerMascheroniConstant) ^ (k + 3) / ((k + 3).factorial : ℝ) =
        (∫ t in (0 : ℝ)..M, E t) - (-eulerMascheroniConstant) ^ (k + 3) / ((k + 3).factorial : ℝ) +
          ∫ t in M..x, E t := by ring
    rw [halg, show k + 2 - 1 = k + 1 by omega, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hx0 (k + 1))]
    have htri1 : |(∫ t in (0 : ℝ)..M, E t) -
        (-eulerMascheroniConstant) ^ (k + 3) / ((k + 3).factorial : ℝ) + ∫ t in M..x, E t| ≤
        A + |∫ t in M..x, E t| := by
      have h1 := abs_add_le
        ((∫ t in (0 : ℝ)..M, E t) - (-eulerMascheroniConstant) ^ (k + 3) / ((k + 3).factorial : ℝ))
        (∫ t in M..x, E t)
      have h2 := abs_sub (∫ t in (0 : ℝ)..M, E t)
        ((-eulerMascheroniConstant) ^ (k + 3) / ((k + 3).factorial : ℝ))
      dsimp [A]
      linarith
    have hA_nn : 0 ≤ A := by dsimp [A]; positivity
    calc
      |(∫ t in (0 : ℝ)..M, E t) -
          (-eulerMascheroniConstant) ^ (k + 3) / ((k + 3).factorial : ℝ) + ∫ t in M..x, E t|
        ≤ A + |∫ t in M..x, E t| := htri1
      _ ≤ A * x ^ (k + 1) + |C| * x ^ (k + 1) := by
        gcongr
        exact le_mul_of_one_le_right hA_nn hpow_ge_one
      _ = (A + |C|) * x ^ (k + 1) := by ring

private lemma isBigO_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ i ∈ s, f i =O[atTop] g) :
    (fun x : ℝ ↦ ∑ i ∈ s, f i x) =O[atTop] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBigO_zero g atTop
  | insert a s ha ih =>
    have h1 : f a =O[atTop] g := h a (Finset.mem_insert_self a s)
    have h2 : (fun x : ℝ ↦ ∑ i ∈ s, f i x) =O[atTop] g :=
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    refine (h1.add h2).congr' ?_ EventuallyEq.rfl
    filter_upwards with x
    exact (Finset.sum_insert (f := fun i ↦ f i x) ha).symm

/-- Two-term polynomial asymptotic expansion
${}_k F(x) = \frac{x^{k+1} - (k + 1)\gamma x^k}{(k + 1)!} + O(x^{k - 1})$ as $x \to \infty$
for every integer $k \ge 1$. -/
theorem isBigO_gsbFracIntegral_nat_sub {k : ℕ} (hk : 1 ≤ k) :
    (fun x : ℝ ↦ gsbFracIntegral (k : ℝ) x -
      (x ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * eulerMascheroniConstant * x ^ k) /
        ((k + 1).factorial : ℝ)) =O[atTop] (fun x : ℝ ↦ x ^ (k - 1)) := by
  have h1 := isBigO_gsbFracIntegral_nat_sub_pow hk
  have hbin : (fun x : ℝ ↦
      ((x - eulerMascheroniConstant) ^ (k + 1) -
        (x ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * eulerMascheroniConstant * x ^ k)) /
        ((k + 1).factorial : ℝ)) =O[atTop] (fun x : ℝ ↦ x ^ (k - 1)) := by
    have hsum_eq : ∀ x : ℝ,
        (x - eulerMascheroniConstant) ^ (k + 1) -
          (x ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * eulerMascheroniConstant * x ^ k) =
        ∑ j ∈ Finset.range (k - 1 + 1),
          ((k + 1).choose j : ℝ) * (-eulerMascheroniConstant) ^ (k + 1 - j) * x ^ j := by
      intro x
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      simp only [show 1 + d - 1 = d by omega, show 1 + d + 1 = d + 2 by omega]
      rw [sub_eq_add_neg x eulerMascheroniConstant, add_pow, Finset.sum_range_succ,
        Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
        show d + 2 - (d + 1) = 1 by omega, pow_one, Nat.choose_succ_self_right, Nat.cast_add]
      have hsum_congr : (∑ i ∈ Finset.range (d + 1),
          x ^ i * (-eulerMascheroniConstant) ^ (d + 2 - i) * (((d + 2).choose i : ℕ) : ℝ)) =
          ∑ j ∈ Finset.range (d + 1),
            (((d + 2).choose j : ℕ) : ℝ) * (-eulerMascheroniConstant) ^ (d + 2 - j) * x ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_congr]
      ring
    have hsum_O : (fun x : ℝ ↦ ∑ j ∈ Finset.range (k - 1 + 1),
        ((k + 1).choose j : ℝ) * (-eulerMascheroniConstant) ^ (k + 1 - j) * x ^ j) =O[atTop]
        (fun x : ℝ ↦ x ^ (k - 1)) := by
      refine isBigO_finset_sum (Finset.range (k - 1 + 1)) fun j hj ↦ ?_
      have hj_le : j ≤ k - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : (fun x : ℝ ↦ x ^ j) =O[atTop] (fun x : ℝ ↦ x ^ (k - 1)) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : 0 ≤ x := zero_le_one.trans hx
        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 j),
          abs_of_nonneg (pow_nonneg hx0 (k - 1))]
        exact pow_le_pow_right₀ hx hj_le
      exact hpow.const_mul_left _
    have hdiv := hsum_O.const_mul_left (((k + 1).factorial : ℝ))⁻¹
    refine hdiv.congr' ?_ EventuallyEq.rfl
    filter_upwards with x
    rw [← hsum_eq x, div_eq_inv_mul]
  have hadd := h1.add hbin
  refine hadd.congr' ?_ EventuallyEq.rfl
  filter_upwards with x
  ring

/-! ### 3. Polynomial-Weighted Integrals and Remark 2 Power-Weighted Limit -/

private lemma integral_pow_div_factorial_mul_gsbFracIntegral_nat :
    ∀ (d k : ℕ) {x : ℝ}, 0 ≤ x →
      (∫ t in (0 : ℝ)..x, (t ^ d / (d.factorial : ℝ)) * gsbFracIntegral (k : ℝ) t) =
        ∑ j ∈ Finset.range (d + 1),
          ((-1 : ℝ) ^ j / ((d - j).factorial : ℝ)) * x ^ (d - j) *
            gsbFracIntegral ((k + 1 + j : ℕ) : ℝ) x
  | 0, k, x, hx => by
    have hsucc := (gsbFracIntegral_nat_succ k hx).symm
    simpa using hsucc
  | d + 1, k, x, hx => by
    have hu_cont : ContinuousOn (fun t : ℝ ↦ t ^ (d + 1) / ((d + 1).factorial : ℝ)) (uIcc 0 x) :=
      ((continuous_pow (d + 1)).div_const _).continuousOn
    have hv_cont : ContinuousOn (gsbFracIntegral ((k + 1 : ℕ) : ℝ)) (uIcc 0 x) :=
      (continuous_gsbFracIntegral_nat (k + 1)).continuousOn
    have hu_deriv : ∀ t ∈ Ioo (min 0 x) (max 0 x),
        HasDerivAt (fun s : ℝ ↦ s ^ (d + 1) / ((d + 1).factorial : ℝ))
          (t ^ d / (d.factorial : ℝ)) t := by
      intro t _
      have hd := (hasDerivAt_pow (d + 1) t).div_const ((d + 1).factorial : ℝ)
      have heq : ((d + 1 : ℕ) : ℝ) * t ^ (d + 1 - 1) / ((d + 1).factorial : ℝ) =
          t ^ d / (d.factorial : ℝ) := by
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
        have hdf : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        field_simp [hd1, hdf]
      rwa [heq] at hd
    have hv_deriv : ∀ t ∈ Ioo (min 0 x) (max 0 x),
        HasDerivAt (gsbFracIntegral ((k + 1 : ℕ) : ℝ)) (gsbFracIntegral (k : ℝ) t) t := by
      intro t ht
      rw [min_eq_left hx] at ht
      exact hasDerivAt_gsbFracIntegral_nat_succ k ht.1
    have hu_int : IntervalIntegrable (fun t : ℝ ↦ t ^ d / (d.factorial : ℝ)) volume 0 x :=
      ((continuous_pow d).div_const _).intervalIntegrable 0 x
    have hv_int : IntervalIntegrable (gsbFracIntegral (k : ℝ)) volume 0 x :=
      (continuous_gsbFracIntegral_nat k).intervalIntegrable 0 x
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu_int hv_int
    rw [hibp, gsbFracIntegral_zero_right, mul_zero, sub_zero,
      integral_pow_div_factorial_mul_gsbFracIntegral_nat d (k + 1) hx]
    nth_rw 2 [Finset.sum_range_succ']
    have hsum_eq : (∑ j ∈ Finset.range (d + 1),
        ((-1 : ℝ) ^ (j + 1) / ((d + 1 - (j + 1)).factorial : ℝ)) * x ^ (d + 1 - (j + 1)) *
          gsbFracIntegral ((k + 1 + (j + 1) : ℕ) : ℝ) x) =
        -∑ j ∈ Finset.range (d + 1),
          ((-1 : ℝ) ^ j / ((d - j).factorial : ℝ)) * x ^ (d - j) *
            gsbFracIntegral ((k + 1 + 1 + j : ℕ) : ℝ) x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_sub_add_right, show (k + 1 + (j + 1) : ℕ) = k + 1 + 1 + j by omega, pow_succ]
      ring
    rw [hsum_eq]
    simp only [pow_zero, Nat.sub_zero, one_div, Nat.add_zero]
    ring

/-- Repeated integration-by-parts identity: for $m \in \mathbb{N}$ and $x \ge 0$,
$\int_0^x \frac{t^m}{m!} f(t)\,\mathrm{d}t =
\sum_{k = 0}^m \frac{(-1)^k}{(m - k)!} x^{m - k}\,{}_k F(x)$. -/
theorem integral_pow_div_factorial_mul_gsbKernel :
    ∀ (m : ℕ) {x : ℝ}, 0 ≤ x →
      (∫ t in (0 : ℝ)..x, (t ^ m / (m.factorial : ℝ)) * gsbKernel t) =
        ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ k / ((m - k).factorial : ℝ)) * x ^ (m - k) * gsbFracIntegral (k : ℝ) x
  | 0, x, _ => by
    simp [gsbPrimitive_def]
  | d + 1, x, hx => by
    have hu_cont : ContinuousOn (fun t : ℝ ↦ t ^ (d + 1) / ((d + 1).factorial : ℝ)) (uIcc 0 x) :=
      ((continuous_pow (d + 1)).div_const _).continuousOn
    have hv_cont : ContinuousOn gsbPrimitive (uIcc 0 x) := continuous_gsbPrimitive.continuousOn
    have hu_deriv : ∀ t ∈ Ioo (min 0 x) (max 0 x),
        HasDerivAt (fun s : ℝ ↦ s ^ (d + 1) / ((d + 1).factorial : ℝ))
          (t ^ d / (d.factorial : ℝ)) t := by
      intro t _
      have hd := (hasDerivAt_pow (d + 1) t).div_const ((d + 1).factorial : ℝ)
      have heq : ((d + 1 : ℕ) : ℝ) * t ^ (d + 1 - 1) / ((d + 1).factorial : ℝ) =
          t ^ d / (d.factorial : ℝ) := by
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
        have hdf : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        field_simp [hd1, hdf]
      rwa [heq] at hd
    have hv_deriv : ∀ t ∈ Ioo (min 0 x) (max 0 x),
        HasDerivAt gsbPrimitive (gsbKernel t) t :=
      fun t _ ↦ hasDerivAt_gsbPrimitive t
    have hu_int : IntervalIntegrable (fun t : ℝ ↦ t ^ d / (d.factorial : ℝ)) volume 0 x :=
      ((continuous_pow d).div_const _).intervalIntegrable 0 x
    have hv_int : IntervalIntegrable gsbKernel volume 0 x :=
      continuous_gsbKernel.intervalIntegrable 0 x
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu_int hv_int
    have hcongr_prim : (∫ t in (0 : ℝ)..x, (t ^ d / (d.factorial : ℝ)) * gsbPrimitive t) =
        ∫ t in (0 : ℝ)..x, (t ^ d / (d.factorial : ℝ)) * gsbFracIntegral ((0 : ℕ) : ℝ) t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp
    rw [hibp, gsbPrimitive_zero, mul_zero, sub_zero, hcongr_prim,
      integral_pow_div_factorial_mul_gsbFracIntegral_nat d 0 hx]
    nth_rw 2 [Finset.sum_range_succ']
    have hsum_eq : (∑ j ∈ Finset.range (d + 1),
        ((-1 : ℝ) ^ (j + 1) / ((d + 1 - (j + 1)).factorial : ℝ)) * x ^ (d + 1 - (j + 1)) *
          gsbFracIntegral ((j + 1 : ℕ) : ℝ) x) =
        -∑ j ∈ Finset.range (d + 1),
          ((-1 : ℝ) ^ j / ((d - j).factorial : ℝ)) * x ^ (d - j) *
            gsbFracIntegral ((0 + 1 + j : ℕ) : ℝ) x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ, Nat.add_sub_add_right, show (j + 1 : ℕ) = 0 + 1 + j by omega]
      ring
    rw [hsum_eq]
    simp only [pow_zero, Nat.sub_zero, one_div, Nat.cast_zero, gsbFracIntegral_zero]
    ring

private lemma sum_alternating_div_factorial_succ (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k / (((m - k).factorial : ℝ) * ((k + 1).factorial : ℝ))) =
      1 / ((m + 1).factorial : ℝ) := by
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k / (((m - k).factorial : ℝ) * ((k + 1).factorial : ℝ)) =
        -(1 / ((m + 1).factorial : ℝ)) *
          ((-1 : ℝ) ^ (k + 1) * (((m + 1).choose (k + 1) : ℕ) : ℝ)) := by
    intro k hk
    have hk_le : k + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hchoose := Nat.choose_mul_factorial_mul_factorial hk_le
    rw [Nat.succ_sub_succ_eq_sub] at hchoose
    have hcast : (((m + 1).choose (k + 1) : ℕ) : ℝ) * ((k + 1).factorial : ℝ) *
        ((m - k).factorial : ℝ) = ((m + 1).factorial : ℝ) := by exact_mod_cast hchoose
    have hc_ne : (((m + 1).choose (k + 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
    have hk1_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmk_ne : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [pow_succ, ← hcast]
    field_simp [hc_ne, hk1_ne, hmk_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbinom : (0 : ℝ) = ∑ j ∈ Finset.range (m + 2),
      (-1 : ℝ) ^ j * (((m + 1).choose j : ℕ) : ℝ) := by
    have h := add_pow (-1 : ℝ) 1 (m + 1)
    norm_num at h
    simpa using h
  rw [Finset.sum_range_succ'] at hbinom
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at hbinom
  have hsum_val : (∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (k + 1) * (((m + 1).choose (k + 1) : ℕ) : ℝ)) = -1 := by linarith
  rw [hsum_val]
  ring

private lemma sum_alternating_div_factorial_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (k + 1) / (((m - k).factorial : ℝ) * (k.factorial : ℝ))) = 0 := by
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (k + 1) / (((m - k).factorial : ℝ) * (k.factorial : ℝ)) =
        -(1 / (m.factorial : ℝ)) * ((-1 : ℝ) ^ k * ((m.choose k : ℕ) : ℝ)) := by
    intro k hk
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose := Nat.choose_mul_factorial_mul_factorial hk_le
    have hcast : ((m.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast hchoose
    have hc_ne : ((m.choose k : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmk_ne : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [pow_succ, ← hcast]
    field_simp [hc_ne, hk_ne, hmk_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbinom := add_pow (-1 : ℝ) 1 m
  have hzero : (-1 + 1 : ℝ) ^ m = 0 := by
    rw [neg_add_cancel, zero_pow (Nat.ne_of_gt hm)]
  rw [hzero] at hbinom
  have hsum_zero : (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * ((m.choose k : ℕ) : ℝ)) = 0 := by
    simpa using hbinom.symm
  rw [hsum_zero, mul_zero]

/-- Integrability of the $m$-th compensated moment $\frac{t^m}{m!}(1 - f(t))$ on $(0, \infty)$. -/
theorem integrableOn_pow_div_factorial_mul_one_sub_gsbKernel_Ioi (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t ^ m / (m.factorial : ℝ)) * (1 - gsbKernel t)) (Ioi 0) volume := by
  have hgamma : IntegrableOn (fun t : ℝ ↦ t ^ m * exp (-t)) (Ioi 0) volume := by
    have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (a := (m : ℝ) + 1) (r := 1) (by positivity) zero_lt_one
    refine h.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [add_sub_cancel_right, one_mul, rpow_natCast]
  have hbound : IntegrableOn (fun t : ℝ ↦ (t ^ m / (m.factorial : ℝ)) * exp (-t)) (Ioi 0) volume :=
    IntegrableOn.congr_fun (hgamma.const_mul ((m.factorial : ℝ))⁻¹)
      (fun t _ ↦ by ring) measurableSet_Ioi
  refine hbound.mono' ?_ ?_
  · exact (((continuous_pow m).div_const _).mul
      (continuous_const.sub continuous_gsbKernel)).measurable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have h1 : 0 ≤ t ^ m / (m.factorial : ℝ) := by positivity
    have h2 : 0 ≤ 1 - gsbKernel t := sub_nonneg.mpr (gsbKernel_le_one t)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2)]
    exact mul_le_mul_of_nonneg_left (one_sub_gsbKernel_le_exp_neg ht.le) h1

/-- Asymptotic expansion $\int_0^x \frac{t^m}{m!} f(t)\,\mathrm{d}t = \frac{x^{m + 1}}{(m + 1)!}
+ O(x^{m - 1})$ as $x \to \infty$ for $m \ge 1$. -/
theorem isBigO_integral_pow_div_factorial_mul_gsbKernel {m : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦ (∫ t in (0 : ℝ)..x, (t ^ m / (m.factorial : ℝ)) * gsbKernel t) -
      x ^ (m + 1) / ((m + 1).factorial : ℝ)) =O[atTop] (fun x : ℝ ↦ x ^ (m - 1)) := by
  let P : ℕ → ℝ → ℝ := fun k x ↦
    (x ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * eulerMascheroniConstant * x ^ k) /
      ((k + 1).factorial : ℝ)
  have hsum_P : ∀ x : ℝ,
      (∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ k / ((m - k).factorial : ℝ)) * x ^ (m - k) * P k x) =
        x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    intro x
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ k / ((m - k).factorial : ℝ)) * x ^ (m - k) * P k x =
          x ^ (m + 1) * ((-1 : ℝ) ^ k / (((m - k).factorial : ℝ) * ((k + 1).factorial : ℝ))) +
          eulerMascheroniConstant * x ^ m *
            ((-1 : ℝ) ^ (k + 1) / (((m - k).factorial : ℝ) * (k.factorial : ℝ))) := by
      intro k hk
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow1 : x ^ (m - k) * x ^ (k + 1) = x ^ (m + 1) := by
        rw [← pow_add, show m - k + (k + 1) = m + 1 by omega]
      have hpow2 : x ^ (m - k) * x ^ k = x ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      have hk1_fac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hmk_ne : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      dsimp [P]
      rw [pow_succ (-1 : ℝ) k]
      calc
        ((-1 : ℝ) ^ k / ((m - k).factorial : ℝ)) * x ^ (m - k) *
            ((x ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * eulerMascheroniConstant * x ^ k) /
              ((k + 1).factorial : ℝ))
          = (x ^ (m - k) * x ^ (k + 1)) *
              ((-1 : ℝ) ^ k / (((m - k).factorial : ℝ) * ((k + 1).factorial : ℝ))) -
            eulerMascheroniConstant * (x ^ (m - k) * x ^ k) *
              ((-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) /
                (((m - k).factorial : ℝ) * ((k + 1).factorial : ℝ))) := by ring
        _ = x ^ (m + 1) * ((-1 : ℝ) ^ k / (((m - k).factorial : ℝ) * ((k + 1).factorial : ℝ))) +
            eulerMascheroniConstant * x ^ m *
              ((-1 : ℝ) ^ k * -1 / (((m - k).factorial : ℝ) * (k.factorial : ℝ))) := by
          rw [hpow1, hpow2, hk1_fac]
          field_simp [hk1_ne, hkf_ne, hmk_ne]
          ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_alternating_div_factorial_succ m, sum_alternating_div_factorial_eq_zero hm]
    ring
  have hrem_O : (fun x : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ k / ((m - k).factorial : ℝ)) * x ^ (m - k) *
        (gsbFracIntegral (k : ℝ) x - P k x)) =O[atTop] (fun x : ℝ ↦ x ^ (m - 1)) := by
    refine isBigO_finset_sum (Finset.range (m + 1)) fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · -- k = 0 term: x^m * (F(x) - (x - γ)) = O(x^m * e^{-x}) = O(1) = O(x^{m - 1})
      have h0_eq : ∀ x : ℝ, gsbFracIntegral ((0 : ℕ) : ℝ) x - P 0 x =
          gsbPrimitive x - (x - eulerMascheroniConstant) := by
        intro x
        dsimp [P]
        simp
      have hexp_O : (fun x : ℝ ↦ x ^ m * exp (-x)) =O[atTop] (fun x : ℝ ↦ x ^ (m - 1)) := by
        have hlim : Tendsto (fun x : ℝ ↦ x ^ m * exp (-x)) atTop (𝓝 0) := by
          simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero m
        have h1 : (fun x : ℝ ↦ x ^ m * exp (-x)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
          (isLittleO_one_iff ℝ).mpr hlim |>.isBigO
        refine h1.trans (IsBigO.of_bound 1 ?_)
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [one_mul, Real.norm_eq_abs, abs_one, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg (zero_le_one.trans hx) (m - 1))]
        exact one_le_pow₀ hx
      have hmul := ((isBigO_refl (fun x : ℝ ↦ x ^ m) atTop).mul isBigO_gsbPrimitive_sub).trans
        hexp_O
      have hc := hmul.const_mul_left ((-1 : ℝ) ^ 0 / ((m - 0).factorial : ℝ))
      refine hc.congr' ?_ EventuallyEq.rfl
      filter_upwards with x
      rw [h0_eq x]
      simp [mul_assoc]
    · -- k ≥ 1 term: x^{m - k} * O(x^{k - 1}) = O(x^{m - 1})
      have hk1 : 1 ≤ k := hk_pos
      have hmul := (isBigO_refl (fun x : ℝ ↦ x ^ (m - k)) atTop).mul
        (isBigO_gsbFracIntegral_nat_sub hk1)
      have hc := hmul.const_mul_left ((-1 : ℝ) ^ k / ((m - k).factorial : ℝ))
      refine hc.congr' (Eventually.of_forall fun x ↦ by ring) ?_
      filter_upwards with x
      rw [← pow_add, show m - k + (k - 1) = m - 1 by omega]
  refine hrem_O.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [integral_pow_div_factorial_mul_gsbKernel m hx, ← hsum_P x, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Integration-by-parts identity for the weighted double integral: for $m \in \mathbb{N}$ and
$x \in \mathbb{R}$,
$\int_0^x (x - t) \frac{t^m}{m!} f(t)\,\mathrm{d}t =
\int_0^x \left(\int_0^t \frac{s^m}{m!} f(s)\,\mathrm{d}s\right)\mathrm{d}t$. -/
theorem double_integral_pow_div_factorial_mul_gsbKernel_eq (m : ℕ) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, (x - t) * (t ^ m / (m.factorial : ℝ)) * gsbKernel t) =
      ∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, (s ^ m / (m.factorial : ℝ)) * gsbKernel s := by
  let g : ℝ → ℝ := fun s ↦ (s ^ m / (m.factorial : ℝ)) * gsbKernel s
  have hg_cont : Continuous g := ((continuous_pow m).div_const _).mul continuous_gsbKernel
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv t).continuousAt
  have hu_cont : ContinuousOn (fun t : ℝ ↦ x - t) (uIcc 0 x) :=
    (continuous_const.sub continuous_id).continuousOn
  have hu_deriv : ∀ t ∈ Ioo (min 0 x) (max 0 x), HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
    intro t _
    have hd : HasDerivAt (fun s : ℝ ↦ x - s) (0 - 1) t :=
      (hasDerivAt_const t x).sub (hasDerivAt_id' t)
    rwa [zero_sub] at hd
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hG_cont.continuousOn hu_deriv (fun t _ ↦ hG_deriv t)
    intervalIntegrable_const (hg_cont.intervalIntegrable 0 x)
  have hcongr_lhs : (∫ t in (0 : ℝ)..x, (x - t) * (t ^ m / (m.factorial : ℝ)) * gsbKernel t) =
      ∫ t in (0 : ℝ)..x, (x - t) * g t :=
    intervalIntegral.integral_congr fun t _ ↦ by dsimp [g]; ring
  have hGx : (x - x) * G x = 0 := by simp
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  rw [hcongr_lhs, hibp, hGx, hG0, mul_zero, sub_zero, zero_sub]
  have hneg : -(∫ t in (0 : ℝ)..x, (-1 : ℝ) * G t) = ∫ t in (0 : ℝ)..x, G t := by
    rw [intervalIntegral.integral_const_mul]
    ring
  exact hneg

/-- Asymptotic expansion: for $m \ge 1$,
$\int_0^x (x - t)\frac{t^m}{m!} f(t)\,\mathrm{d}t = \frac{x^{m + 2}}{(m + 2)!} + O(x^m)$ as
$x \to \infty$. -/
theorem isBigO_double_integral_pow_div_factorial_mul_gsbKernel {m : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦ (∫ t in (0 : ℝ)..x, (x - t) * (t ^ m / (m.factorial : ℝ)) * gsbKernel t) -
      x ^ (m + 2) / ((m + 2).factorial : ℝ)) =O[atTop] (fun x : ℝ ↦ x ^ m) := by
  have hinner := isBigO_integral_pow_div_factorial_mul_gsbKernel hm
  rw [isBigO_iff] at hinner ⊢
  obtain ⟨C, hC⟩ := hinner
  rw [eventually_atTop] at hC
  obtain ⟨M₀, hM₀⟩ := hC
  let M : ℝ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  let E : ℝ → ℝ := fun t ↦
    (∫ s in (0 : ℝ)..t, (s ^ m / (m.factorial : ℝ)) * gsbKernel s) -
      t ^ (m + 1) / ((m + 1).factorial : ℝ)
  have hg_cont : Continuous fun s : ℝ ↦ (s ^ m / (m.factorial : ℝ)) * gsbKernel s :=
    ((continuous_pow m).div_const _).mul continuous_gsbKernel
  have hE_cont : Continuous E :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0).sub
      ((continuous_pow (m + 1)).div_const _)
  let A : ℝ := |∫ t in (0 : ℝ)..M, E t|
  refine ⟨A + |C|, ?_⟩
  rw [eventually_atTop]
  refine ⟨M, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := hM0.trans hx
  have hx1 : 1 ≤ x := hM1.trans hx
  rw [double_integral_pow_div_factorial_mul_gsbKernel_eq m x]
  have hcongr : (∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, (s ^ m / (m.factorial : ℝ)) * gsbKernel s) =
      ∫ t in (0 : ℝ)..x, (t ^ (m + 1) / ((m + 1).factorial : ℝ) + E t) :=
    intervalIntegral.integral_congr fun t _ ↦ by dsimp [E]; ring
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (m + 1) / ((m + 1).factorial : ℝ)) volume 0 x :=
    ((continuous_pow (m + 1)).div_const _).intervalIntegrable 0 x
  have hint2 : IntervalIntegrable E volume 0 x := hE_cont.intervalIntegrable 0 x
  have hpoly : (∫ t in (0 : ℝ)..x, t ^ (m + 1) / ((m + 1).factorial : ℝ)) =
      x ^ (m + 2) / ((m + 2).factorial : ℝ) := by
    rw [intervalIntegral.integral_div, integral_pow]
    have h0 : (0 : ℝ) ^ (m + 2) = 0 := zero_pow (by omega)
    have hfac : ((m + 2).factorial : ℝ) = ((m + 1 : ℕ) + 1 : ℝ) * ((m + 1).factorial : ℝ) := by
      rw [show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
    have hne1 : ((m + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    have hne2 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [h0, sub_zero, hfac]
    field_simp [hne1, hne2]
  have hsplit_E : (∫ t in (0 : ℝ)..x, E t) = (∫ t in (0 : ℝ)..M, E t) + ∫ t in M..x, E t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hE_cont.intervalIntegrable 0 M) (hE_cont.intervalIntegrable M x)).symm
  have htail_E : |∫ t in M..x, E t| ≤ |C| * x ^ m := by
    have hnorm_le : ‖∫ t in M..x, E t‖ ≤ ∫ t in M..x, |C| * t ^ (m - 1) := by
      calc
        ‖∫ t in M..x, E t‖ ≤ ∫ t in M..x, ‖E t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx
        _ ≤ ∫ t in M..x, |C| * t ^ (m - 1) := by
          refine intervalIntegral.integral_mono_on hx
            (hE_cont.norm.intervalIntegrable M x)
            ((continuous_const.mul (continuous_pow (m - 1))).intervalIntegrable M x) fun t ht ↦ ?_
          have htM₀ : M₀ ≤ t := (le_max_right 1 M₀).trans ht.1
          have ht0 : 0 ≤ t := hM0.trans ht.1
          have hCt := hM₀ t htM₀
          rw [Real.norm_of_nonneg (pow_nonneg ht0 (m - 1))] at hCt
          exact hCt.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg ht0 (m - 1)))
    rw [intervalIntegral.integral_const_mul, integral_pow, show m - 1 + 1 = m by omega,
      Real.norm_eq_abs] at hnorm_le
    have hpow_le : (x ^ m - M ^ m) / ((m - 1 : ℕ) + 1 : ℝ) ≤ x ^ m := by
      have hM_nn : 0 ≤ M ^ m := pow_nonneg hM0 m
      have hx_nn : 0 ≤ x ^ m := pow_nonneg hx0 m
      have hm_ge : (1 : ℝ) ≤ ((m - 1 : ℕ) + 1 : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (m - 1)]
      calc
        (x ^ m - M ^ m) / ((m - 1 : ℕ) + 1 : ℝ)
          ≤ x ^ m / ((m - 1 : ℕ) + 1 : ℝ) := by gcongr; linarith
        _ ≤ x ^ m / 1 := div_le_div_of_nonneg_left hx_nn zero_lt_one hm_ge
        _ = x ^ m := div_one _
    exact hnorm_le.trans (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg C))
  rw [hcongr, intervalIntegral.integral_add hint1 hint2, hpoly, hsplit_E, add_sub_cancel_left,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 m)]
  have hpow_ge_one : (1 : ℝ) ≤ x ^ m := one_le_pow₀ hx1
  have hA_nn : 0 ≤ A := abs_nonneg _
  calc
    |(∫ t in (0 : ℝ)..M, E t) + ∫ t in M..x, E t|
      ≤ A + |∫ t in M..x, E t| := abs_add_le _ _
    _ ≤ A * x ^ m + |C| * x ^ m := by
      gcongr
      exact le_mul_of_one_le_right hA_nn hpow_ge_one
    _ = (A + |C|) * x ^ m := by ring

/-- Power-weighted asymptotic limit for general gamma-transformed priors with $\rho > -1$:
$\lim_{x \to \infty} \frac{\int_0^x (x - t)\frac{t^\rho}{\Gamma(\rho + 1)} f(t)\,\mathrm{d}t}
{x^{\rho + 2} f(x)} = \frac{1}{\Gamma(\rho + 3)}$. -/
theorem tendsto_integral_rpow_mul_gsbKernel_div {ρ : ℝ} (hρ : -1 < ρ) :
    Tendsto
      (fun x : ℝ ↦
        (∫ t in (0 : ℝ)..x, (x - t) * (t ^ ρ / Gamma (ρ + 1)) * gsbKernel t) /
          (x ^ (ρ + 2) * gsbKernel x))
      atTop (𝓝 (1 / Gamma (ρ + 3))) := by
  have hρ1 : 0 < ρ + 1 := by linarith
  have hG1 : 0 < Gamma (ρ + 1) := Gamma_pos_of_pos hρ1
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hbeta_int : Integrable (fun u : ℝ ↦ u ^ ρ * (1 - u)) μ := by
    have h := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := ρ + 1) (b := 2)).mpr
      ⟨hρ1, two_pos⟩
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [add_sub_cancel_right, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]
  have hdct : Tendsto (fun x : ℝ ↦ ∫ u, (1 - u) * u ^ ρ * gsbKernel (x * u) ∂μ)
      atTop (𝓝 (∫ u, (1 - u) * u ^ ρ ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (bound := fun u ↦ u ^ ρ * (1 - u)) ?_ ?_ hbeta_int ?_
    · refine Eventually.of_forall fun x ↦ ?_
      have hm1 : Measurable fun u : ℝ ↦ (1 - u) * u ^ ρ :=
        (measurable_const.sub measurable_id).mul (measurable_id.pow_const ρ)
      have hm2 : Measurable fun u : ℝ ↦ gsbKernel (x * u) :=
        continuous_gsbKernel.measurable.comp (measurable_const.mul measurable_id)
      exact (hm1.mul hm2).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 ≤ u ^ ρ := rpow_nonneg hu.1.le ρ
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
      have hf0 : 0 ≤ gsbKernel (x * u) := gsbKernel_nonneg (x * u)
      have hf1 : gsbKernel (x * u) ≤ 1 := gsbKernel_le_one (x * u)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h1u hu0) hf0), mul_comm (1 - u)]
      exact mul_le_of_le_one_right (mul_nonneg hu0 h1u) hf1
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hxu : Tendsto (fun x : ℝ ↦ x * u) atTop atTop :=
        tendsto_id.atTop_mul_const hu.1
      have hlim := (tendsto_const_nhds (x := (1 - u) * u ^ ρ)).mul
        (tendsto_gsbKernel_atTop.comp hxu)
      simpa using hlim
  have hbeta_val : (∫ u, (1 - u) * u ^ ρ ∂μ) = Gamma (ρ + 1) / Gamma (ρ + 3) := by
    have h1 := TauCeti.integral_rpow_mul_one_sub_rpow (a := ρ + 1) (b := 2) hρ1 two_pos
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h1
    have hcongr : (∫ u, (1 - u) * u ^ ρ ∂μ) =
        ∫ t in Ioo (0 : ℝ) 1, t ^ (ρ + 1 - 1) * (1 - t) ^ ((2 : ℝ) - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [add_sub_cancel_right, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, mul_comm]
    rw [hcongr, h1, ProbabilityTheory.beta, Gamma_two, mul_one,
      show ρ + 1 + 2 = ρ + 3 by ring]
  rw [hbeta_val] at hdct
  have hnum_lim : Tendsto
      (fun x : ℝ ↦ (Gamma (ρ + 1))⁻¹ * ∫ u, (1 - u) * u ^ ρ * gsbKernel (x * u) ∂μ)
      atTop (𝓝 (1 / Gamma (ρ + 3))) := by
    have hmul := hdct.const_mul (Gamma (ρ + 1))⁻¹
    have heq : (Gamma (ρ + 1))⁻¹ * (Gamma (ρ + 1) / Gamma (ρ + 3)) = 1 / Gamma (ρ + 3) := by
      field_simp [hG1.ne']
    rwa [heq] at hmul
  have hquot := hnum_lim.div tendsto_gsbKernel_atTop one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx_ne : x ≠ 0 := hx.ne'
  have hx_rpow_ne : x ^ (ρ + 2) ≠ 0 := (rpow_pos_of_pos hx (ρ + 2)).ne'
  have hjac : (∫ t in (0 : ℝ)..x, (x - t) * (t ^ ρ / Gamma (ρ + 1)) * gsbKernel t) =
      x ^ (ρ + 2) * ((Gamma (ρ + 1))⁻¹ * ∫ u, (1 - u) * u ^ ρ * gsbKernel (x * u) ∂μ) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t ↦ (x - t) * (t ^ ρ / Gamma (ρ + 1)) * gsbKernel t) hx_ne (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hto_Ioo : (∫ u in (0 : ℝ)..1,
        (x - x * u) * ((x * u) ^ ρ / Gamma (ρ + 1)) * gsbKernel (x * u)) =
        ∫ u, x ^ (ρ + 1) * ((Gamma (ρ + 1))⁻¹ * ((1 - u) * u ^ ρ * gsbKernel (x * u))) ∂μ := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hsub : x - x * u = x * (1 - u) := by ring
      have hrp : (x * u) ^ ρ = x ^ ρ * u ^ ρ := mul_rpow hx.le hu.1.le
      have hx_pow : x * x ^ ρ = x ^ (ρ + 1) := by
        rw [rpow_add hx, rpow_one, mul_comm]
      rw [hsub, hrp]
      calc
        x * (1 - u) * (x ^ ρ * u ^ ρ / Gamma (ρ + 1)) * gsbKernel (x * u)
          = (x * x ^ ρ) * ((Gamma (ρ + 1))⁻¹ * ((1 - u) * u ^ ρ * gsbKernel (x * u))) := by ring
        _ = x ^ (ρ + 1) * ((Gamma (ρ + 1))⁻¹ * ((1 - u) * u ^ ρ * gsbKernel (x * u))) := by
          rw [hx_pow]
    have hlhs_eq : (∫ t in (0 : ℝ)..x, (x - t) * (t ^ ρ / Gamma (ρ + 1)) * gsbKernel t) =
        x * (x⁻¹ * ∫ t in (0 : ℝ)..x, (x - t) * (t ^ ρ / Gamma (ρ + 1)) * gsbKernel t) := by
      field_simp [hx_ne]
    rw [hlhs_eq, ← hcomp, hto_Ioo, integral_const_mul, integral_const_mul, ← mul_assoc]
    congr 1
    rw [show ρ + 2 = 1 + (ρ + 1) by ring, rpow_add hx 1 (ρ + 1), rpow_add hx ρ 1, rpow_one]
  change ((Gamma (ρ + 1))⁻¹ * ∫ u, (1 - u) * u ^ ρ * gsbKernel (x * u) ∂μ) / gsbKernel x =
    (∫ t in (0 : ℝ)..x, (x - t) * (t ^ ρ / Gamma (ρ + 1)) * gsbKernel t) /
      (x ^ (ρ + 2) * gsbKernel x)
  rw [hjac, mul_div_mul_left _ _ hx_rpow_ne]

end Papers.arxiv_2101_07607
