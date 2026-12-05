module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "Factorials and powers, a
   minimality result, revisited", arXiv:2106.02109, https://arxiv.org/abs/2106.02109. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Foundational Sequences, Robbins Bounds, and Asymptotic Differences

This module formalizes the foundational real functions, factorial-root sequences, Robbins-type
enveloping inequalities, stepwise monotonicity properties, and asymptotic difference estimates from
the opening half of Section 1 of David E. Radford's *Factorials and powers, a minimality result,
revisited* (`arXiv:2106.02109`), proved unconditionally under standard Lean axioms.

## Main declarations

* `radfordL`, `radfordR`, `radfordP`, `radfordTPow`, `aOf`: the auxiliary real functions $L(x)$,
  $R(x)$, $P(x)$, $T(x) = x P(x)$, and the scaled deviation operator $a_F(x) = (F(x) - 1)x$.
* `contDiffOn_radfordL`, `contDiffOn_radfordR`, `contDiffOn_radfordP`, `contDiffOn_radfordTPow`:
  smoothness on $(0, \infty)$.
* `strictAntiOn_aOf_radfordL`, `strictAntiOn_aOf_radfordR`, `tendsto_aOf_radfordL_atTop`,
  `tendsto_aOf_radfordR_atTop`, `strictAntiOn_radfordP`: strict monotonicity and limits at $\infty$
  for $a_L$, $a_R$, and $P$.
* `radfordT`, `radfordS`, `radfordSeqA`, `calL`, `calR`, `radfordP2`, `radfordDelta`: the sequence
  $T_n = e \sqrt[n]{n!}$, its forward difference $S_n = T_{n+1} - T_n$, the scaled difference
  $a(n) = (S_n - 1)n$, and the envelope products $\mathcal{L}(x) = L(x) P(2x)$ and
  $\mathcal{R}(x) = R(x) P(2x)$.
* `one_lt_radfordS`, `radfordS_lt_one_add_half_div`, `tendsto_radfordSeqA_atTop`: unconditional
  proofs that $1 < S_n < 1 + \frac{1}{2n}$ for all $n \ge 1$ and $\lim_{n \to \infty} a(n) = 1/2$.
* `sigma`, `isGreatest_sigma`, `sigma_eq_floor`, `sigma_one`, `sigma_mono`, `sigma_succ_eq_or`,
  `aOf_calL_lt_sigma`, `sigma_lt_aOf_calR_add_one`: the sequence $\sigma_n$, its floor formula,
  unit-step monotonicity, and Robbins sandwich bounds.
* `aOf_radfordP2_lt_aOf_calL`, `aOf_calL_lt_aOf_calR`, `aOf_radfordP2_pos_iff`,
  `lemma_sigma_x_estimates_a`, `strictAntiOn_aOf_calL_sub_aOf_radfordP2`,
  `strictAntiOn_aOf_calR_sub_aOf_radfordP2`, `tendsto_aOf_calL_sub_aOf_radfordP2_atTop`,
  `tendsto_aOf_calR_sub_aOf_radfordP2_atTop`, `tendsto_aOf_calR_sub_aOf_calL_atTop`: ordering,
  strict monotonicity on $[e/2, \infty)$, and limits for $a_{\mathcal{L}}$, $a_{\mathcal{R}}$, and
  $a_p$.

## Source correspondence

* `main.tex`, Section 0 (line 49): definition of $\sigma_n$.
* `main.tex`, Section 1 (``, lines 57–70,
  ``): basic functions $L$, $R$, $P$, $T$, $a_F$ and Robbins's factorial-root bounds.
* `main.tex`, Section 1 (lines 72–93, 314, ``,
  ``, ``, ``): properties of $T_n$, $S_n$, $a(n)$, and $\sigma_n$.
* `main.tex`, Section 1 (lines 94–122, ``,
  ``, ``, Lemma 1 ``): product identities and
  monotonicity/asymptotics of $a_{\mathcal{L}}$, $a_{\mathcal{R}}$, and $a_p$.

## Formalization Notes

* In `arXiv:2106.02109`, Section 1, line 90 writes ${\mathcal R}(x) = L(x)P(2x)$, a typographical
  slip for ${\mathcal R}(x) = R(x)P(2x)$ as used in `(5)` (``), `(7)` (``),
  and `(8)` (``). We define `calR x = radfordR x * radfordP (2 * x)` and record
  `radfordL_mul_radfordP_ne_radfordR` showing the two expressions differ at $x = 1$.
* In `arXiv:2106.02109`, Lemma 1(a) (``, lines 110–112) states under
  $x > 0$ that $a_{\mathcal{R}}(x) > a_{\mathcal{L}}(x) > a_p(x) > 0$, asserting $p(x) = P(2x) > 1$
  on line 120. While $a_{\mathcal{R}}(x) > a_{\mathcal{L}}(x) > a_p(x)$ holds for every $x > 0$
  (`aOf_radfordP2_lt_aOf_calL`, `aOf_calL_lt_aOf_calR`), $p(x) = (2x)^{1/(2x)} > 1$ and hence
  $a_p(x) > 0$ hold on $(0, \infty)$ if and only if $x > 1/2$ (`aOf_radfordP2_pos_iff`). At
  $x = 1/4 > 0$, $a_p(1/4) = -3/16 < 0$ (`aOf_radfordP2_one_fourth`,
  `not_pos_aOf_radfordP2_one_fourth`). The full chain holds for all $x > 1/2$
  (`lemma_sigma_x_estimates_a`).
-/

public section

open Filter Set Topology
open scoped Nat

namespace Papers.arxiv_2106_02109

/-! ### Basic real functions $L$, $R$, $P$, $T$, and the operator $a_F$ -/

/-- Radford's lower Robbins factor $L(x) = \pi^{1/(2x)} \exp(1 / ((12x + 1)x))$. -/
noncomputable def radfordL (x : ℝ) : ℝ :=
  Real.pi ^ (1 / (2 * x)) * Real.exp (1 / ((12 * x + 1) * x))

/-- Definitional unfolding of `radfordL`. -/
theorem radfordL_def (x : ℝ) :
    radfordL x = Real.pi ^ (1 / (2 * x)) * Real.exp (1 / ((12 * x + 1) * x)) := by rfl

/-- Radford's upper Robbins factor $R(x) = \pi^{1/(2x)} \exp(1 / (12x^2))$. -/
noncomputable def radfordR (x : ℝ) : ℝ := Real.pi ^ (1 / (2 * x)) * Real.exp (1 / (12 * x ^ 2))

/-- Definitional unfolding of `radfordR`. -/
theorem radfordR_def (x : ℝ) :
    radfordR x = Real.pi ^ (1 / (2 * x)) * Real.exp (1 / (12 * x ^ 2)) := by rfl

/-- The self-root function $P(x) = x^{1/x}$. -/
noncomputable def radfordP (x : ℝ) : ℝ := x ^ (1 / x)

/-- Definitional unfolding of `radfordP`. -/
theorem radfordP_def (x : ℝ) : radfordP x = x ^ (1 / x) := by rfl

/-- The auxiliary power function $T(x) = x P(x) = x \cdot x^{1/x}$. -/
noncomputable def radfordTPow (x : ℝ) : ℝ := x * radfordP x

/-- Definitional unfolding of `radfordTPow`. -/
theorem radfordTPow_def (x : ℝ) : radfordTPow x = x * radfordP x := by rfl

/-- Radford's scaled deviation operator $a_F(x) = (F(x) - 1)x$, satisfying
$F(x) = 1 + a_F(x) / x$ for $x \ne 0$. -/
def aOf (F : ℝ → ℝ) (x : ℝ) : ℝ := (F x - 1) * x

/-- Definitional unfolding of `aOf`. -/
theorem aOf_def (F : ℝ → ℝ) (x : ℝ) : aOf F x = (F x - 1) * x := by rfl

/-- Exponential form $L(x) = \exp(\frac{\log \pi}{2x} + \frac{1}{(12x + 1)x})$. -/
theorem radfordL_eq_exp (x : ℝ) :
    radfordL x = Real.exp (Real.log Real.pi / (2 * x) + 1 / ((12 * x + 1) * x)) := by
  rw [radfordL_def, Real.rpow_def_of_pos Real.pi_pos, ← Real.exp_add]; ring_nf

/-- Exponential form $R(x) = \exp(\frac{\log \pi}{2x} + \frac{1}{12x^2})$. -/
theorem radfordR_eq_exp (x : ℝ) :
    radfordR x = Real.exp (Real.log Real.pi / (2 * x) + 1 / (12 * x ^ 2)) := by
  rw [radfordR_def, Real.rpow_def_of_pos Real.pi_pos, ← Real.exp_add]; ring_nf

/-- Exponential form $P(x) = \exp(\frac{\log x}{x})$ for $x > 0$. -/
theorem radfordP_eq_exp {x : ℝ} (hx : 0 < x) : radfordP x = Real.exp (Real.log x / x) := by
  rw [radfordP_def, Real.rpow_def_of_pos hx, mul_one_div]

/-- Positivity of $L(x)$ for every $x \in \mathbb{R}$. -/
theorem radfordL_pos (x : ℝ) : 0 < radfordL x :=
  mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.exp_pos _)

/-- Positivity of $R(x)$ for every $x \in \mathbb{R}$. -/
theorem radfordR_pos (x : ℝ) : 0 < radfordR x :=
  mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.exp_pos _)

/-- Positivity of $P(x)$ on $(0, \infty)$. -/
theorem radfordP_pos {x : ℝ} (hx : 0 < x) : 0 < radfordP x := Real.rpow_pos_of_pos hx _

/-- Positivity of $T(x) = x P(x)$ on $(0, \infty)$. -/
theorem radfordTPow_pos {x : ℝ} (hx : 0 < x) : 0 < radfordTPow x := mul_pos hx (radfordP_pos hx)

/-- For every $x > 0$, $1 < L(x)$. -/
theorem one_lt_radfordL {x : ℝ} (hx : 0 < x) : 1 < radfordL x := by
  rw [radfordL_eq_exp, Real.one_lt_exp_iff]
  have hlog : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  positivity

/-- For every $x > 0$, $L(x) < R(x)$. -/
theorem radfordL_lt_radfordR {x : ℝ} (hx : 0 < x) : radfordL x < radfordR x := by
  rw [radfordL_eq_exp, radfordR_eq_exp, Real.exp_lt_exp]
  linarith [one_div_lt_one_div_of_lt (by positivity : 0 < 12 * x ^ 2)
    (by nlinarith : 12 * x ^ 2 < (12 * x + 1) * x)]

/-- For every $x > 0$, $1 < R(x)$. -/
theorem one_lt_radfordR {x : ℝ} (hx : 0 < x) : 1 < radfordR x :=
  (one_lt_radfordL hx).trans (radfordL_lt_radfordR hx)

/-- Value of $P$ at $1$. -/
@[simp, grind =]
theorem radfordP_one : radfordP 1 = 1 := by simp [radfordP_def]

/-- For $x > 0$, $1 < P(x)$ holds if and only if $1 < x$. -/
theorem one_lt_radfordP_iff {x : ℝ} (hx : 0 < x) : 1 < radfordP x ↔ 1 < x := by
  rw [radfordP_eq_exp hx, Real.one_lt_exp_iff, div_pos_iff_of_pos_right hx, Real.log_pos_iff hx.le]

/-- For $x > 1$, $1 < P(x)$. -/
theorem one_lt_radfordP {x : ℝ} (hx : 1 < x) : 1 < radfordP x :=
  (one_lt_radfordP_iff (zero_lt_one.trans hx)).mpr hx

/-- Positivity of $a_L(x)$ on $(0, \infty)$. -/
theorem aOf_radfordL_pos {x : ℝ} (hx : 0 < x) : 0 < aOf radfordL x :=
  mul_pos (sub_pos.mpr (one_lt_radfordL hx)) hx

/-- Strict ordering $a_L(x) < a_R(x)$ on $(0, \infty)$. -/
theorem aOf_radfordL_lt_aOf_radfordR {x : ℝ} (hx : 0 < x) : aOf radfordL x < aOf radfordR x :=
  mul_lt_mul_of_pos_right (sub_lt_sub_right (radfordL_lt_radfordR hx) 1) hx

/-- Positivity of $a_R(x)$ on $(0, \infty)$. -/
theorem aOf_radfordR_pos {x : ℝ} (hx : 0 < x) : 0 < aOf radfordR x :=
  (aOf_radfordL_pos hx).trans (aOf_radfordL_lt_aOf_radfordR hx)

/-! ### Smoothness, algebraic identities, and limits at infinity -/

/-- Smoothness of $L$ on $(0, \infty)$. -/
theorem contDiffOn_radfordL : ContDiffOn ℝ ⊤ radfordL (Ioi 0) := by
  refine ContDiffOn.congr (ContDiffOn.exp (ContDiffOn.add ?_ ?_)) fun x _ ↦ radfordL_eq_exp x
  · exact contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id) fun x hx ↦
      mul_ne_zero two_ne_zero (mem_Ioi.mp hx).ne'
  · refine contDiffOn_const.div
      (((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).mul contDiffOn_id) fun x hx ↦ ?_
    have hx' : 0 < x := mem_Ioi.mp hx; positivity

/-- Smoothness of $R$ on $(0, \infty)$. -/
theorem contDiffOn_radfordR : ContDiffOn ℝ ⊤ radfordR (Ioi 0) := by
  refine ContDiffOn.congr (ContDiffOn.exp (ContDiffOn.add ?_ ?_)) fun x _ ↦ radfordR_eq_exp x
  · exact contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id) fun x hx ↦
      mul_ne_zero two_ne_zero (mem_Ioi.mp hx).ne'
  · refine contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_id.pow 2)) fun x hx ↦ ?_
    have hx' : 0 < x := mem_Ioi.mp hx; positivity

/-- Smoothness of $P$ on $(0, \infty)$. -/
theorem contDiffOn_radfordP : ContDiffOn ℝ ⊤ radfordP (Ioi 0) := by
  refine ContDiffOn.congr ?_ fun x hx ↦ radfordP_eq_exp hx
  exact ContDiffOn.exp ((Real.contDiffOn_log.mono fun x hx ↦ (mem_Ioi.mp hx).ne').div contDiffOn_id
    fun x hx ↦ (mem_Ioi.mp hx).ne')

/-- Smoothness of $T(x) = x P(x)$ on $(0, \infty)$. -/
theorem contDiffOn_radfordTPow : ContDiffOn ℝ ⊤ radfordTPow (Ioi 0) :=
  contDiffOn_id.mul contDiffOn_radfordP

/-- Reconstruction identity $F(x) = 1 + a_F(x) / x$ for $x \ne 0$. -/
theorem eq_one_add_aOf_div (F : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) : F x = 1 + aOf F x / x := by
  rw [aOf_def]; field_simp [hx]; ring

/-- Product rule $a_{f g}(x) = a_f(x) g(x) + a_g(x)$. -/
theorem aOf_mul (f g : ℝ → ℝ) (x : ℝ) : aOf (fun y ↦ f y * g y) x = aOf f x * g x + aOf g x := by
  simp only [aOf_def]; ring

/-- Symmetric product rule $a_{f g}(x) = a_f(x) a_g(x) / x + a_f(x) + a_g(x)$ for $x \ne 0$. -/
theorem aOf_mul_div (f g : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    aOf (fun y ↦ f y * g y) x = aOf f x * aOf g x / x + aOf f x + aOf g x := by
  simp only [aOf_def]; field_simp [hx]; ring

/-- Limit $\lim_{x \to \infty} L(x) = 1$. -/
theorem tendsto_radfordL_atTop : Tendsto radfordL atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log Real.pi / (2 * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  have h2 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / ((12 * x + 1) * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 12)).atTop_add
        tendsto_const_nhds).atTop_mul_atTop₀ tendsto_id)
  have hexp : Tendsto (fun x : ℝ ↦
      Real.exp (Real.log Real.pi / (2 * x) + 1 / ((12 * x + 1) * x))) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp (by simpa using h1.add h2)
  rw [Real.exp_zero] at hexp
  exact hexp.congr fun x ↦ (radfordL_eq_exp x).symm

/-- Limit $\lim_{x \to \infty} R(x) = 1$. -/
theorem tendsto_radfordR_atTop : Tendsto radfordR atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log Real.pi / (2 * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  have h2 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / (12 * x ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 12))
  have hexp : Tendsto (fun x : ℝ ↦
      Real.exp (Real.log Real.pi / (2 * x) + 1 / (12 * x ^ 2))) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp (by simpa using h1.add h2)
  rw [Real.exp_zero] at hexp
  exact hexp.congr fun x ↦ (radfordR_eq_exp x).symm

/-- Limit $\lim_{x \to \infty} P(x) = 1$. -/
theorem tendsto_radfordP_atTop : Tendsto radfordP atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (Real.log x / x)) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (radfordP_eq_exp hx).symm

/-! ### Convexity-driven monotonicity and limits of $a_L$, $a_R$, and $P$ -/

private theorem strictConvex_exp_secant_aux (w w' : ℝ → ℝ) (c : ℝ)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : w 0 = 0) (hw_deriv0 : HasDerivAt w c 0)
    (hw_deriv : ∀ t > 0, HasDerivAt w (w' t) t) (hw'_pos : ∀ t > 0, 0 < w' t)
    (hw'_mono : StrictMonoOn w' (Ioi 0)) :
    StrictMonoOn (fun t ↦ (Real.exp (w t) - 1) / t) (Ioi 0) ∧
      Tendsto (fun t ↦ (Real.exp (w t) - 1) / t) (𝓝[>] 0) (𝓝 c) ∧
      ∀ t > 0, c < (Real.exp (w t) - 1) / t := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (w t)
  have hg_cont : ContinuousOn g (Ici 0) := Real.continuous_exp.comp_continuousOn hw_cont
  have hg0 : g 0 = 1 := by simp [g, hw0]
  have hg_deriv0 : HasDerivAt g c 0 := by simpa [g, hw0] using hw_deriv0.exp
  have hw_mono : StrictMonoOn w (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (hw_cont.mono Ioi_subset_Ici_self) ?_
    intro t ht; rw [interior_Ioi] at ht; rw [(hw_deriv t ht).deriv]; exact hw'_pos t ht
  have hg'_mono : StrictMonoOn (deriv g) (interior (Ici 0)) := by
    rw [interior_Ici]
    intro t₁ ht₁ t₂ ht₂ hlt
    have hd₁ : deriv g t₁ = Real.exp (w t₁) * w' t₁ := by
      simpa [g, mul_comm] using (hw_deriv t₁ ht₁).exp.deriv
    have hd₂ : deriv g t₂ = Real.exp (w t₂) * w' t₂ := by
      simpa [g, mul_comm] using (hw_deriv t₂ ht₂).exp.deriv
    rw [hd₁, hd₂]
    exact mul_lt_mul'' (Real.exp_lt_exp.mpr (hw_mono ht₁ ht₂ hlt)) (hw'_mono ht₁ ht₂ hlt)
      (Real.exp_pos _).le (hw'_pos t₁ ht₁).le
  have hconv : StrictConvexOn ℝ (Ici 0) g :=
    hg'_mono.strictConvexOn_of_deriv (convex_Ici 0) hg_cont
  have hsec : StrictMonoOn (fun t ↦ (g t - 1) / t) (Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have hs := hconv.secant_strict_mono (mem_Ici.mpr le_rfl) (Ioi_subset_Ici_self ht₁)
      (Ioi_subset_Ici_self ht₂) (mem_Ioi.mp ht₁).ne' (mem_Ioi.mp ht₂).ne' hlt
    simpa [hg0] using hs
  have htend : Tendsto (fun t ↦ (g t - 1) / t) (𝓝[>] 0) (𝓝 c) :=
    hg_deriv0.tendsto_slope_zero_right.congr fun t ↦ by simp [hg0, smul_eq_mul, div_eq_inv_mul]
  refine ⟨hsec, htend, fun t ht ↦ ?_⟩
  have ht2 : (0 : ℝ) < t / 2 := half_pos ht
  have hle : c ≤ (g (t / 2) - 1) / (t / 2) := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT ht2] with s hs
    exact (hsec hs.1 ht2 hs.2).le
  exact hle.trans_lt (hsec ht2 ht (half_lt_self ht))

private theorem inv_comp_strictAnti_tendsto {f : ℝ → ℝ} {c : ℝ}
    (hmono : StrictMonoOn (fun t ↦ (f t - 1) / t) (Ioi 0))
    (htend : Tendsto (fun t ↦ (f t - 1) / t) (𝓝[>] 0) (𝓝 c)) :
    StrictAntiOn (fun x ↦ (f x⁻¹ - 1) * x) (Ioi 0) ∧
      Tendsto (fun x ↦ (f x⁻¹ - 1) * x) atTop (𝓝 c) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
  · have hs := hmono (inv_pos.mpr hy) (inv_pos.mpr hx) (inv_strictAnti₀ hx hxy)
    simpa [div_inv_eq_mul] using hs
  · exact (htend.comp tendsto_inv_atTop_nhdsGT_zero).congr fun x ↦ by simp [div_inv_eq_mul]

private noncomputable def wL (t : ℝ) : ℝ :=
  Real.log Real.pi / 2 * t + t ^ 2 / (12 + t)

private noncomputable def wL' (t : ℝ) : ℝ :=
  Real.log Real.pi / 2 + 1 - 144 / (12 + t) ^ 2

private theorem hasDerivAt_wL {t : ℝ} (ht : -12 < t) : HasDerivAt wL (wL' t) t := by
  have h12 : 12 + t ≠ 0 := by linarith
  have heq : ∀ᶠ s in 𝓝 t, wL s = (Real.log Real.pi / 2 + 1) * s - 12 + 144 * (12 + s)⁻¹ := by
    filter_upwards [lt_mem_nhds ht] with s hs
    have hs12 : 12 + s ≠ 0 := by linarith
    dsimp [wL]; field_simp [hs12]; ring
  have hlin : HasDerivAt (fun s ↦ (Real.log Real.pi / 2 + 1) * s - 12)
      (Real.log Real.pi / 2 + 1) t := by
    simpa using ((hasDerivAt_id t).const_mul (Real.log Real.pi / 2 + 1)).sub_const 12
  have hinv : HasDerivAt (fun s ↦ 144 * (12 + s)⁻¹) (144 * (-1 / (12 + t) ^ 2)) t := by
    have ha : HasDerivAt (fun s ↦ 12 + s) 1 t := (hasDerivAt_id t).const_add 12
    exact (ha.inv h12).const_mul 144
  have hd : HasDerivAt (fun s ↦ (Real.log Real.pi / 2 + 1) * s - 12 + 144 * (12 + s)⁻¹)
      (wL' t) t := (hlin.add hinv).congr_deriv (by unfold wL'; field_simp [h12]; ring)
  exact hd.congr_of_eventuallyEq heq

private theorem wL_secant_props :
    StrictMonoOn (fun t ↦ (Real.exp (wL t) - 1) / t) (Ioi 0) ∧
      Tendsto (fun t ↦ (Real.exp (wL t) - 1) / t) (𝓝[>] 0) (𝓝 (Real.log Real.pi / 2)) ∧
      ∀ t > 0, Real.log Real.pi / 2 < (Real.exp (wL t) - 1) / t := by
  have hlog : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  refine strictConvex_exp_secant_aux wL wL' (Real.log Real.pi / 2) ?_ (by simp [wL]) ?_
    (fun t ht ↦ hasDerivAt_wL (by linarith)) ?_ ?_
  · exact fun t ht ↦ (hasDerivAt_wL (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt
  · have h0 := hasDerivAt_wL (t := 0) (by norm_num)
    rwa [show wL' 0 = Real.log Real.pi / 2 by unfold wL'; norm_num] at h0
  · intro t ht; unfold wL'
    have hdiv : 144 / (12 + t) ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    linarith
  · intro t₁ ht₁ t₂ _ hlt
    have ht₁' : 0 < t₁ := ht₁; unfold wL'
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 144)
      (by positivity : 0 < (12 + t₁) ^ 2) (by nlinarith : (12 + t₁) ^ 2 < (12 + t₂) ^ 2)]

private theorem radfordL_eq_exp_wL_inv {x : ℝ} (hx : 0 < x) :
    radfordL x = Real.exp (wL x⁻¹) := by
  rw [radfordL_eq_exp]; congr 1; unfold wL
  field_simp [hx.ne', (by positivity : 12 + x⁻¹ ≠ 0), (by positivity : 12 * x + 1 ≠ 0)]

/-- The function $a_L(x) = (L(x) - 1)x$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_aOf_radfordL : StrictAntiOn (aOf radfordL) (Ioi 0) :=
  (inv_comp_strictAnti_tendsto wL_secant_props.1 wL_secant_props.2.1).1.congr fun x hx ↦ by
    rw [aOf_def, radfordL_eq_exp_wL_inv hx]

/-- The function $a_L(x) = (L(x) - 1)x$ is strictly decreasing on $((\log \pi) / 2, \infty)$. -/
theorem strictAntiOn_aOf_radfordL_Ioi_half_log_pi :
    StrictAntiOn (aOf radfordL) (Ioi (Real.log Real.pi / 2)) := by
  refine strictAntiOn_aOf_radfordL.mono fun x hx ↦ ?_
  have hlog : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hx])

/-- Limit $\lim_{x \to \infty} a_L(x) = \frac{\log \pi}{2}$. -/
theorem tendsto_aOf_radfordL_atTop :
    Tendsto (aOf radfordL) atTop (𝓝 (Real.log Real.pi / 2)) := by
  refine (inv_comp_strictAnti_tendsto wL_secant_props.1 wL_secant_props.2.1).2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [aOf_def, radfordL_eq_exp_wL_inv hx]

/-- Strict lower bound $\frac{\log \pi}{2} < a_L(x)$ for every $x > 0$. -/
theorem half_log_pi_lt_aOf_radfordL {x : ℝ} (hx : 0 < x) :
    Real.log Real.pi / 2 < aOf radfordL x := by
  have h := wL_secant_props.2.2 x⁻¹ (inv_pos.mpr hx)
  rwa [div_inv_eq_mul, ← radfordL_eq_exp_wL_inv hx, ← aOf_def] at h

private noncomputable def wR (t : ℝ) : ℝ := Real.log Real.pi / 2 * t + t ^ 2 / 12

private theorem wR_secant_props :
    StrictMonoOn (fun t ↦ (Real.exp (wR t) - 1) / t) (Ioi 0) ∧
      Tendsto (fun t ↦ (Real.exp (wR t) - 1) / t) (𝓝[>] 0) (𝓝 (Real.log Real.pi / 2)) ∧
      ∀ t > 0, Real.log Real.pi / 2 < (Real.exp (wR t) - 1) / t := by
  have hlog : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have hderiv : ∀ t : ℝ, HasDerivAt wR (Real.log Real.pi / 2 + t / 6) t := fun t ↦ by
    unfold wR
    have h1 : HasDerivAt (fun s ↦ Real.log Real.pi / 2 * s) (Real.log Real.pi / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.log Real.pi / 2)
    exact h1.add (((hasDerivAt_pow 2 t).div_const 12).congr_deriv (by ring))
  refine strictConvex_exp_secant_aux wR (fun t ↦ Real.log Real.pi / 2 + t / 6)
    (Real.log Real.pi / 2) (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (by simp [wR]) (by simpa using hderiv 0) (fun t _ ↦ hderiv t)
    (fun t ht ↦ by positivity) (fun _ _ _ _ hlt ↦ by linarith)

private theorem radfordR_eq_exp_wR_inv (x : ℝ) : radfordR x = Real.exp (wR x⁻¹) := by
  rw [radfordR_eq_exp]; congr 1; unfold wR; ring

/-- The function $a_R(x) = (R(x) - 1)x$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_aOf_radfordR : StrictAntiOn (aOf radfordR) (Ioi 0) :=
  (inv_comp_strictAnti_tendsto wR_secant_props.1 wR_secant_props.2.1).1.congr fun x _ ↦ by
    rw [aOf_def, radfordR_eq_exp_wR_inv x]

/-- The function $a_R(x) = (R(x) - 1)x$ is strictly decreasing on $((\log \pi) / 2, \infty)$. -/
theorem strictAntiOn_aOf_radfordR_Ioi_half_log_pi :
    StrictAntiOn (aOf radfordR) (Ioi (Real.log Real.pi / 2)) := by
  refine strictAntiOn_aOf_radfordR.mono fun x hx ↦ ?_
  have hlog : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hx])

/-- Limit $\lim_{x \to \infty} a_R(x) = \frac{\log \pi}{2}$. -/
theorem tendsto_aOf_radfordR_atTop :
    Tendsto (aOf radfordR) atTop (𝓝 (Real.log Real.pi / 2)) :=
  (inv_comp_strictAnti_tendsto wR_secant_props.1 wR_secant_props.2.1).2.congr fun x ↦ by
    rw [aOf_def, radfordR_eq_exp_wR_inv x]

/-- Strict lower bound $\frac{\log \pi}{2} < a_R(x)$ for every $x > 0$. -/
theorem half_log_pi_lt_aOf_radfordR {x : ℝ} (hx : 0 < x) :
    Real.log Real.pi / 2 < aOf radfordR x :=
  (half_log_pi_lt_aOf_radfordL hx).trans (aOf_radfordL_lt_aOf_radfordR hx)

/-- The function $P(x) = x^{1/x}$ is strictly decreasing on $[e, \infty)$. -/
theorem strictAntiOn_radfordP : StrictAntiOn radfordP (Ici (Real.exp 1)) := by
  have hanti_log : StrictAntiOn (fun x ↦ Real.log x / x) (Ici (Real.exp 1)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
    · refine (Real.continuousOn_log.mono ?_).div continuousOn_id ?_
      · exact fun x hx ↦ (lt_of_lt_of_le (Real.exp_pos 1) hx).ne'
      · exact fun x hx ↦ (lt_of_lt_of_le (Real.exp_pos 1) hx).ne'
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
      have hd : HasDerivAt (fun y ↦ Real.log y / y) ((x⁻¹ * x - Real.log x * 1) / x ^ 2) x :=
        (Real.hasDerivAt_log hx_pos.ne').div (hasDerivAt_id x) hx_pos.ne'
      rw [hd.deriv, inv_mul_cancel₀ hx_pos.ne', mul_one]
      have hlog : 1 < Real.log x := by simpa using Real.log_lt_log (Real.exp_pos 1) hx
      exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hx_pos)
  intro x hx y hy hxy
  rw [radfordP_eq_exp (lt_of_lt_of_le (Real.exp_pos 1) hx),
    radfordP_eq_exp (lt_of_lt_of_le (Real.exp_pos 1) hy)]
  exact Real.exp_lt_exp.mpr (hanti_log hx hy hxy)

/-! ### Sequence $T_n$, Robbins bounds, and envelope functions $\mathcal{L}$, $\mathcal{R}$ -/

/-- The factorial-root sequence $T_n = e \cdot (n!)^{1/n}$. -/
noncomputable def radfordT (n : ℕ) : ℝ := Real.exp 1 * ((n.factorial : ℝ) ^ (1 / (n : ℝ)))

/-- Definitional unfolding of `radfordT`. -/
theorem radfordT_def (n : ℕ) :
    radfordT n = Real.exp 1 * ((n.factorial : ℝ) ^ (1 / (n : ℝ))) := by rfl

/-- Positivity of $T_n$ for every $n \in \mathbb{N}$. -/
theorem radfordT_pos (n : ℕ) : 0 < radfordT n :=
  mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) _)

/-- Value $T_1 = e$. -/
@[simp, grind =]
theorem radfordT_one : radfordT 1 = Real.exp 1 := by simp [radfordT_def]

/-- Lower Robbins envelope $\mathcal{L}(x) = L(x) P(2x)$. -/
noncomputable def calL (x : ℝ) : ℝ := radfordL x * radfordP (2 * x)

/-- Definitional unfolding of `calL`. -/
theorem calL_def (x : ℝ) : calL x = radfordL x * radfordP (2 * x) := by rfl

/-- Upper Robbins envelope $\mathcal{R}(x) = R(x) P(2x)$. -/
noncomputable def calR (x : ℝ) : ℝ := radfordR x * radfordP (2 * x)

/-- Definitional unfolding of `calR`. -/
theorem calR_def (x : ℝ) : calR x = radfordR x * radfordP (2 * x) := by rfl

/-- Scaled self-root function $p(x) = P(2x) = (2x)^{1/(2x)}$. -/
noncomputable def radfordP2 (x : ℝ) : ℝ := radfordP (2 * x)

/-- Definitional unfolding of `radfordP2`. -/
theorem radfordP2_def (x : ℝ) : radfordP2 x = radfordP (2 * x) := by rfl

/-- Envelope gap $\delta(x) = a_{\mathcal{R}}(x) - a_{\mathcal{L}}(x)$. -/
noncomputable def radfordDelta (x : ℝ) : ℝ := aOf calR x - aOf calL x

/-- Definitional unfolding of `radfordDelta`. -/
theorem radfordDelta_def (x : ℝ) : radfordDelta x = aOf calR x - aOf calL x := by rfl

/-- Positivity of $\mathcal{L}(x)$ on $(0, \infty)$. -/
theorem calL_pos {x : ℝ} (hx : 0 < x) : 0 < calL x :=
  mul_pos (radfordL_pos x) (radfordP_pos (by positivity))

/-- Positivity of $\mathcal{R}(x)$ on $(0, \infty)$. -/
theorem calR_pos {x : ℝ} (hx : 0 < x) : 0 < calR x :=
  mul_pos (radfordR_pos x) (radfordP_pos (by positivity))

/-- Positivity of $p(x) = P(2x)$ on $(0, \infty)$. -/
theorem radfordP2_pos {x : ℝ} (hx : 0 < x) : 0 < radfordP2 x := radfordP_pos (by positivity)

/-- Witness at $x = 1$ confirming $L(1) P(2) \ne R(1) P(2)$. -/
theorem radfordL_mul_radfordP_ne_radfordR : radfordL 1 * radfordP 2 ≠ radfordR 1 * radfordP 2 :=
  (mul_lt_mul_of_pos_right (radfordL_lt_radfordR zero_lt_one) (radfordP_pos two_pos)).ne

/-- Exponential representation
$\mathcal{L}(x) = \exp\bigl((\frac{1}{2} \log(2\pi x) + \frac{1}{12x + 1}) / x\bigr)$ on
$(0, \infty)$. -/
theorem calL_eq_exp {x : ℝ} (hx : 0 < x) :
    calL x = Real.exp ((Real.log (2 * Real.pi * x) / 2 + 1 / (12 * x + 1)) / x) := by
  have h2x : 0 < 2 * x := by positivity
  rw [calL_def, radfordL_eq_exp, radfordP_eq_exp h2x, ← Real.exp_add]
  congr 1
  rw [show 2 * Real.pi * x = Real.pi * (2 * x) by ring, Real.log_mul Real.pi_pos.ne' h2x.ne']
  field_simp [hx.ne', (by positivity : 12 * x + 1 ≠ 0)]; ring

/-- Exponential representation
$\mathcal{R}(x) = \exp\bigl((\frac{1}{2} \log(2\pi x) + \frac{1}{12x}) / x\bigr)$ on
$(0, \infty)$. -/
theorem calR_eq_exp {x : ℝ} (hx : 0 < x) :
    calR x = Real.exp ((Real.log (2 * Real.pi * x) / 2 + 1 / (12 * x)) / x) := by
  have h2x : 0 < 2 * x := by positivity
  rw [calR_def, radfordR_eq_exp, radfordP_eq_exp h2x, ← Real.exp_add]
  congr 1
  rw [show 2 * Real.pi * x = Real.pi * (2 * x) by ring, Real.log_mul Real.pi_pos.ne' h2x.ne']
  field_simp [hx.ne']; ring

private theorem exp_robbinsRem_eq_root_factorial_div {n : ℕ} (hn : 1 ≤ n) :
    Real.exp ((Real.log (2 * Real.pi * n) / 2 + Real.robbinsRem n) / n) =
      Real.exp 1 * (((n.factorial : ℝ) ^ (1 / (n : ℝ))) / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have harg : (Real.log (2 * Real.pi * n) / 2 + Real.robbinsRem n) / n =
      1 + Real.log (n.factorial : ℝ) * (1 / (n : ℝ)) - Real.log n := by
    rw [Real.robbinsRem_def]; field_simp [hn_pos.ne']; ring
  rw [harg, Real.exp_sub, Real.exp_add, Real.exp_log hn_pos, ← Real.rpow_def_of_pos hfac_pos]
  ring

/-- Robbins's lower bound in root-factorial form ($n \ge 1$):
$L(n) P(2n) < e \cdot \frac{(n!)^{1/n}}{n}$. -/
theorem radfordL_mul_radfordP_lt_exp_mul_root_factorial_div {n : ℕ} (hn : 1 ≤ n) :
    radfordL n * radfordP (2 * n) <
      Real.exp 1 * (((n.factorial : ℝ) ^ (1 / (n : ℝ))) / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrob := Real.one_div_twelve_mul_add_one_lt_robbinsRem hn
  have hlt : (Real.log (2 * Real.pi * n) / 2 + 1 / (12 * (n : ℝ) + 1)) / n <
      (Real.log (2 * Real.pi * n) / 2 + Real.robbinsRem n) / n :=
    div_lt_div_of_pos_right (by linarith) hn_pos
  have hexp := Real.exp_lt_exp.mpr hlt
  rwa [← calL_eq_exp hn_pos, calL_def, exp_robbinsRem_eq_root_factorial_div hn] at hexp

/-- Robbins's upper bound in root-factorial form ($n \ge 1$):
$e \cdot \frac{(n!)^{1/n}}{n} < R(n) P(2n)$. -/
theorem exp_mul_root_factorial_div_lt_radfordR_mul_radfordP {n : ℕ} (hn : 1 ≤ n) :
    Real.exp 1 * (((n.factorial : ℝ) ^ (1 / (n : ℝ))) / n) <
      radfordR n * radfordP (2 * n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrob := Real.robbinsRem_lt_one_div_twelve_mul hn
  have hlt : (Real.log (2 * Real.pi * n) / 2 + Real.robbinsRem n) / n <
      (Real.log (2 * Real.pi * n) / 2 + 1 / (12 * (n : ℝ))) / n :=
    div_lt_div_of_pos_right (by linarith) hn_pos
  have hexp := Real.exp_lt_exp.mpr hlt
  rwa [← calR_eq_exp hn_pos, calR_def, exp_robbinsRem_eq_root_factorial_div hn] at hexp

/-- Robbins's lower bound for $T_n = e (n!)^{1/n}$ ($n \ge 1$):
$\frac{1}{2} L(n) T(2n) < T_n$. -/
theorem half_mul_radfordL_mul_radfordTPow_lt_radfordT {n : ℕ} (hn : 1 ≤ n) :
    1 / 2 * radfordL n * radfordTPow (2 * n) < radfordT n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h := mul_lt_mul_of_pos_right (radfordL_mul_radfordP_lt_exp_mul_root_factorial_div hn) hn_pos
  rw [radfordTPow_def, radfordT_def]
  have heq1 : 1 / 2 * radfordL n * (2 * (n : ℝ) * radfordP (2 * n)) =
      (radfordL n * radfordP (2 * n)) * n := by ring
  have heq2 : Real.exp 1 * ((n.factorial : ℝ) ^ (1 / (n : ℝ)) / n) * n =
      Real.exp 1 * (n.factorial : ℝ) ^ (1 / (n : ℝ)) := by field_simp [hn_pos.ne']
  rw [heq2] at h; rwa [heq1]

/-- Robbins's upper bound for $T_n = e (n!)^{1/n}$ ($n \ge 1$):
$T_n < \frac{1}{2} R(n) T(2n)$. -/
theorem radfordT_lt_half_mul_radfordR_mul_radfordTPow {n : ℕ} (hn : 1 ≤ n) :
    radfordT n < 1 / 2 * radfordR n * radfordTPow (2 * n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h := mul_lt_mul_of_pos_right (exp_mul_root_factorial_div_lt_radfordR_mul_radfordP hn) hn_pos
  rw [radfordTPow_def, radfordT_def]
  have heq1 : 1 / 2 * radfordR n * (2 * (n : ℝ) * radfordP (2 * n)) =
      (radfordR n * radfordP (2 * n)) * n := by ring
  have heq2 : Real.exp 1 * ((n.factorial : ℝ) ^ (1 / (n : ℝ)) / n) * n =
      Real.exp 1 * (n.factorial : ℝ) ^ (1 / (n : ℝ)) := by field_simp [hn_pos.ne']
  rw [heq2] at h; rwa [heq1]

/-- Additive lower Robbins bound $n + a_{\mathcal{L}}(n) < T_n$ for $n \ge 1$. -/
theorem add_aOf_calL_lt_radfordT {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) + aOf calL n < radfordT n := by
  have h := half_mul_radfordL_mul_radfordTPow_lt_radfordT hn
  rw [radfordTPow_def] at h
  have heq : (n : ℝ) + aOf calL n = 1 / 2 * radfordL n * (2 * (n : ℝ) * radfordP (2 * n)) := by
    rw [aOf_def, calL_def]; ring
  rwa [heq]

/-- Additive upper Robbins bound $T_n < n + a_{\mathcal{R}}(n)$ for $n \ge 1$. -/
theorem radfordT_lt_add_aOf_calR {n : ℕ} (hn : 1 ≤ n) :
    radfordT n < (n : ℝ) + aOf calR n := by
  have h := radfordT_lt_half_mul_radfordR_mul_radfordTPow hn
  rw [radfordTPow_def] at h
  have heq : (n : ℝ) + aOf calR n = 1 / 2 * radfordR n * (2 * (n : ℝ) * radfordP (2 * n)) := by
    rw [aOf_def, calR_def]; ring
  rwa [heq]

/-! ### Stepwise differences $S_n = T_{n+1} - T_n$ and $a(n) = (S_n - 1)n$ -/

/-- The forward difference sequence $S_n = T_{n+1} - T_n$. -/
noncomputable def radfordS (n : ℕ) : ℝ :=
  radfordT (n + 1) - radfordT n

/-- Definitional unfolding of `radfordS`. -/
theorem radfordS_def (n : ℕ) : radfordS n = radfordT (n + 1) - radfordT n := by rfl

/-- The scaled difference sequence $a(n) = (S_n - 1) n$, satisfying $S_n = 1 + a(n) / n$ for
$n \ge 1$. -/
noncomputable def radfordSeqA (n : ℕ) : ℝ := (radfordS n - 1) * (n : ℝ)

/-- Definitional unfolding of `radfordSeqA`. -/
theorem radfordSeqA_def (n : ℕ) : radfordSeqA n = (radfordS n - 1) * (n : ℝ) := by rfl

/-- Decomposition $S_n = 1 + a(n) / n$ for $n \ge 1$. -/
theorem radfordS_eq_one_add_radfordSeqA_div {n : ℕ} (hn : 1 ≤ n) :
    radfordS n = 1 + radfordSeqA n / n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [radfordSeqA_def]; field_simp [hn0]; ring

private theorem rpow_inv_nat_bounds {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 ≤ m) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hlo : a ^ n < m) (hhi : m < b ^ n) :
    a < m ^ (1 / (n : ℝ)) ∧ m ^ (1 / (n : ℝ)) < b := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have h1 := Real.rpow_lt_rpow (pow_nonneg ha n) hlo hn_pos
    rwa [← Real.rpow_natCast a n, ← Real.rpow_mul ha,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hn0), Real.rpow_one] at h1
  · have h2 := Real.rpow_lt_rpow hm hhi hn_pos
    rwa [← Real.rpow_natCast b n, ← Real.rpow_mul hb,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hn0), Real.rpow_one] at h2

private theorem radfordS_small_bounds {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    1 < radfordS n ∧ radfordS n < 1 + (1 / 2 : ℝ) / n := by
  have he_lo : (2.7182818 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182819 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 := rpow_inv_nat_bounds (n := 2) (by decide) (m := 2) (by norm_num)
    (a := 1.41421) (b := 1.41422) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_inv_nat_bounds (n := 3) (by decide) (m := 6) (by norm_num)
    (a := 1.81712) (b := 1.81713) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_inv_nat_bounds (n := 4) (by decide) (m := 24) (by norm_num)
    (a := 2.21336) (b := 2.21337) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_inv_nat_bounds (n := 5) (by decide) (m := 120) (by norm_num)
    (a := 2.60517) (b := 2.60518) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_inv_nat_bounds (n := 6) (by decide) (m := 720) (by norm_num)
    (a := 2.99379) (b := 2.99380) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  interval_cases n
  · simp only [radfordS_def, radfordT_def, Nat.reduceAdd, show (1 : ℕ).factorial = 1 by rfl,
      show (2 : ℕ).factorial = 2 by rfl, Nat.cast_one, Nat.cast_ofNat, Real.one_rpow, mul_one]
    constructor <;> nlinarith [h2.1, h2.2]
  · simp only [radfordS_def, radfordT_def, Nat.reduceAdd, show (2 : ℕ).factorial = 2 by rfl,
      show (3 : ℕ).factorial = 6 by rfl, Nat.cast_ofNat]; constructor <;> nlinarith [h2, h3]
  · simp only [radfordS_def, radfordT_def, Nat.reduceAdd, show (3 : ℕ).factorial = 6 by rfl,
      show (4 : ℕ).factorial = 24 by rfl, Nat.cast_ofNat]; constructor <;> nlinarith [h3, h4]
  · simp only [radfordS_def, radfordT_def, Nat.reduceAdd, show (4 : ℕ).factorial = 24 by rfl,
      show (5 : ℕ).factorial = 120 by rfl, Nat.cast_ofNat]; constructor <;> nlinarith [h4, h5]
  · simp only [radfordS_def, radfordT_def, Nat.reduceAdd, show (5 : ℕ).factorial = 120 by rfl,
      show (6 : ℕ).factorial = 720 by rfl, Nat.cast_ofNat]; constructor <;> nlinarith [h5, h6]

private theorem exp_neg_sub_bound {v : ℝ} (hv : 0 < v) :
    -v ^ 2 / 2 < 1 - Real.exp (-v) - v := by
  let g : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t) - t + t ^ 2 / 2
  have hderiv : ∀ t : ℝ, HasDerivAt g (Real.exp (-t) - 1 + t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp).const_sub 1
    have h2 : HasDerivAt (fun s ↦ s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    exact ((h1.sub (hasDerivAt_id t)).add h2).congr_deriv (by ring)
  have hmono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hderiv t).deriv]
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr (mem_Ioi.mp ht).ne')]
  have h0 : g 0 < g v := hmono (mem_Ici.mpr le_rfl) hv.le hv
  simp only [g, neg_zero, Real.exp_zero] at h0; linarith

private theorem exp_sub_mul_exp_bound {v : ℝ} (hv : 0 < v) :
    Real.exp v - 1 - v * Real.exp v < -v ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t - 1 - t * Real.exp t + t ^ 2 / 2
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * (1 - Real.exp t)) t := fun t ↦ by
    have hmul := (hasDerivAt_id t).mul (Real.hasDerivAt_exp t)
    have hsq : HasDerivAt (fun s ↦ s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    exact ((((Real.hasDerivAt_exp t).sub_const 1).sub hmul).add hsq).congr_deriv (by simp; ring)
  have hanti : StrictAntiOn g (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hderiv t).deriv]
    exact mul_neg_of_pos_of_neg ht (sub_neg.mpr (Real.one_lt_exp_iff.mpr ht))
  have h0 : g v < g 0 := hanti (mem_Ici.mpr le_rfl) hv.le hv
  simp only [g, Real.exp_zero] at h0; linarith

private theorem exp_le_one_add_sq_of_le_half {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    Real.exp v ≤ 1 + v + v ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 - Real.exp t
  have hderiv1 : ∀ t : ℝ, HasDerivAt g (1 + 2 * t - Real.exp t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ 1 + s + s ^ 2) (1 + 2 * t) t :=
      (((hasDerivAt_id t).const_add 1).add (hasDerivAt_pow 2 t)).congr_deriv (by simp)
    exact hlin.sub (Real.hasDerivAt_exp t)
  have hderiv2 : ∀ t : ℝ, HasDerivAt (fun s ↦ 1 + 2 * s - Real.exp s) (2 - Real.exp t) t :=
    fun t ↦ (((hasDerivAt_id t).const_mul 2).const_add 1).sub (Real.hasDerivAt_exp t) |>.congr_deriv
      (by ring)
  have hexp_half : Real.exp (1 / 2) < 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hmono1 : MonotoneOn (fun s ↦ 1 + 2 * s - Real.exp s) (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t _ ↦ (hderiv2 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv2 t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv2 t).deriv]
    linarith [Real.exp_lt_exp.mpr ht.2]
  have hmono0 : MonotoneOn g (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t _ ↦ (hderiv1 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv1 t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv1 t).deriv]
    have hge := hmono1 ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
    simpa using hge
  have hge := hmono0 ⟨le_rfl, by norm_num⟩ ⟨hv0, hv⟩ hv0
  simp only [g, add_zero, sq, mul_zero, Real.exp_zero, sub_self] at hge; linarith

private noncomputable def uL (x : ℝ) : ℝ :=
  Real.log (2 * Real.pi * x) / 2 + 1 / (12 * x + 1)

private noncomputable def uR (x : ℝ) : ℝ :=
  Real.log (2 * Real.pi * x) / 2 + 1 / (12 * x)

private theorem hasDerivAt_aOf_exp_div {u : ℝ → ℝ} {u' x : ℝ} (hx : 0 < x)
    (hu : HasDerivAt u u' x) :
    HasDerivAt (fun y ↦ (Real.exp (u y / y) - 1) * y)
      (Real.exp (u x / x) - 1 + Real.exp (u x / x) * (u' - u x / x)) x := by
  have hv := hu.div (hasDerivAt_id x) hx.ne'
  have hexp := hv.exp.sub_const 1
  exact (hexp.mul (hasDerivAt_id x)).congr_deriv (by simp; field_simp [hx.ne']; ring)

private theorem hasDerivAt_uL {x : ℝ} (hx : 0 < x) :
    HasDerivAt uL (1 / (2 * x) - 12 / (12 * x + 1) ^ 2) x := by
  unfold uL
  have hlog : HasDerivAt (fun y ↦ Real.log (2 * Real.pi * y) / 2) (1 / (2 * x)) x := by
    have hm : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    exact ((hm.log (by positivity)).div_const 2).congr_deriv
      (by field_simp [Real.pi_pos.ne', hx.ne'])
  have hinv : HasDerivAt (fun y ↦ 1 / (12 * y + 1)) (-12 / (12 * x + 1) ^ 2) x := by
    have hl : HasDerivAt (fun y ↦ 12 * y + 1) 12 x := by
      simpa using ((hasDerivAt_id x).const_mul 12).add_const 1
    exact (hl.inv (by positivity : 12 * x + 1 ≠ 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ one_div (12 * y + 1))
  exact (hlog.add hinv).congr_deriv (by ring)

private theorem hasDerivAt_uR {x : ℝ} (hx : 0 < x) :
    HasDerivAt uR (1 / (2 * x) - 1 / (12 * x ^ 2)) x := by
  unfold uR
  have hlog : HasDerivAt (fun y ↦ Real.log (2 * Real.pi * y) / 2) (1 / (2 * x)) x := by
    have hm : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    exact ((hm.log (by positivity)).div_const 2).congr_deriv
      (by field_simp [Real.pi_pos.ne', hx.ne'])
  have hinv : HasDerivAt (fun y ↦ 1 / (12 * y)) (-1 / (12 * x ^ 2)) x := by
    have hl : HasDerivAt (fun y ↦ 12 * y) 12 x := by simpa using (hasDerivAt_id x).const_mul 12
    have hi := (hl.inv (by positivity : 12 * x ≠ 0)).congr_deriv
      (show -12 / (12 * x) ^ 2 = -1 / (12 * x ^ 2) by field_simp [hx.ne'])
    exact hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ one_div (12 * y))
  exact (hlog.add hinv).congr_deriv (by ring)

private theorem uL_uR_bounds_ge_six {x : ℝ} (hx : 6 ≤ x) :
    3 / 2 < uL x ∧ uL x < uR x ∧ uR x / x < 2 / 5 ∧ uL x ^ 2 / x < 7 / 8 := by
  have hx_pos : 0 < x := by linarith
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have he3_lo : (19.9 : ℝ) < Real.exp 3 := by
    have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (2.718 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
    have hp : Real.exp 3 = Real.exp 1 ^ 3 := by simp [← Real.exp_nat_mul]
    rw [hp]; nlinarith
  have he3_hi : Real.exp 3 < 20.2 := by
    have he1 : Real.exp 1 < 2.719 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 1 ^ 2 < (2.719 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
    have hp : Real.exp 3 = Real.exp 1 ^ 3 := by simp [← Real.exp_nat_mul]
    rw [hp]; nlinarith [Real.exp_pos 1]
  have hlog_lo : 3 < Real.log (2 * Real.pi * x) := by
    rw [← Real.log_exp 3]; exact Real.log_lt_log (Real.exp_pos 3) (by nlinarith)
  have huL_lo : 3 / 2 < uL x := by
    unfold uL; linarith [show (0 : ℝ) < 1 / (12 * x + 1) by positivity]
  have huL_lt_uR : uL x < uR x := by
    unfold uL uR
    linarith [one_div_lt_one_div_of_lt (by positivity : 0 < 12 * x)
      (by linarith : 12 * x < 12 * x + 1)]
  let z : ℝ := 2 * Real.pi * x / Real.exp 3
  have hz_pos : 0 < z := by positivity
  let w : ℝ := Real.sqrt (Real.sqrt z)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hz_pos)
  have hw4 : w ^ 4 = z := by
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = Real.sqrt z ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg z)]
      _ = z := Real.sq_sqrt hz_pos.le
  have hlog_hi : Real.log (2 * Real.pi * x) ≤ 4 * w - 1 := by
    have hsplit : 2 * Real.pi * x = Real.exp 3 * w ^ 4 := by
      rw [hw4]; dsimp [z]; field_simp [(Real.exp_pos 3).ne']
    rw [hsplit, Real.log_mul (Real.exp_pos 3).ne' (pow_ne_zero 4 hw_pos.ne'), Real.log_exp,
      Real.log_pow]
    have hlw := Real.log_le_sub_one_of_pos hw_pos
    push_cast; linarith
  have huR_lt_2w : uR x < 2 * w := by
    unfold uR
    have hinv : 1 / (12 * x) ≤ 1 / 72 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hvR : uR x / x < 2 / 5 := by
    have h2w : 2 * w / x < 2 / 5 := by
      have hp4 : (2 * w / x) ^ 4 < (2 / 5 : ℝ) ^ 4 := by
        calc (2 * w / x) ^ 4 = 16 * w ^ 4 / x ^ 4 := by ring
          _ = 32 * Real.pi / (Real.exp 3 * x ^ 3) := by
              rw [hw4]; dsimp [z]; field_simp [(Real.exp_pos 3).ne', hx_pos.ne']; ring
          _ < (2 / 5 : ℝ) ^ 4 := by
              rw [div_lt_iff₀ (by positivity)]
              have hx2 : (36 : ℝ) ≤ x ^ 2 := by nlinarith
              have hx3 : (216 : ℝ) ≤ x ^ 3 := by nlinarith
              nlinarith
      by_contra hge; push Not at hge
      linarith [pow_le_pow_left₀ (by norm_num) hge 4]
    exact (div_lt_div_of_pos_right huR_lt_2w hx_pos).trans h2w
  have huL_sq : uL x ^ 2 / x < 7 / 8 := by
    have hlo0 : 0 < uL x := by linarith
    have hhi_uL : uL x < 2 * w - 1 / 4 := by
      unfold uL
      linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 4) (by linarith : 4 < 12 * x + 1)]
    have hw_gt1 : 1 < w := by
      by_contra hle; push Not at hle
      have hp : w ^ 4 ≤ 1 := pow_le_one₀ hw_pos.le hle
      rw [hw4] at hp
      linarith [(one_lt_div (Real.exp_pos 3)).mpr (by nlinarith : Real.exp 3 < 2 * Real.pi * x)]
    have hsq_lt : uL x ^ 2 < 4 * w ^ 2 - 15 / 16 := by
      have hp := mul_lt_mul'' hhi_uL hhi_uL hlo0.le hlo0.le
      nlinarith
    have h4w : (4 * w ^ 2 - 15 / 16) / x < 7 / 8 := by
      rw [div_lt_iff₀ hx_pos, Real.sq_sqrt (Real.sqrt_nonneg z)]
      have hsq_r : (4 * Real.sqrt z) ^ 2 < (7 / 8 * x + 15 / 16) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hz_pos.le]; dsimp [z]
        have hlt_mul : 32 * Real.pi * x < (7 / 8 * x + 15 / 16) ^ 2 * Real.exp 3 := by nlinarith
        calc 4 ^ 2 * (2 * Real.pi * x / Real.exp 3)
          _ = 32 * Real.pi * x / Real.exp 3 := by ring
          _ < (7 / 8 * x + 15 / 16) ^ 2 := (div_lt_iff₀ (Real.exp_pos 3)).mpr hlt_mul
      nlinarith [Real.sqrt_nonneg z]
    exact (div_lt_div_of_pos_right hsq_lt hx_pos).trans h4w
  exact ⟨huL_lo, huL_lt_uR, hvR, huL_sq⟩

private theorem radfordDelta_lt_inv_36_sq {x : ℝ} (hx : 6 ≤ x) :
    radfordDelta x < 1 / (36 * x ^ 2) := by
  have hx_pos : 0 < x := by linarith
  obtain ⟨huL_lo, huL_lt_uR, hvR, _⟩ := uL_uR_bounds_ge_six hx
  have hvR_pos : 0 < uR x / x := div_pos (by linarith) hx_pos
  have hcalR_lt : calR x < 2 := by
    rw [calR_eq_exp hx_pos]
    have hle := exp_le_one_add_sq_of_le_half (v := uR x / x) hvR_pos.le (by linarith)
    change Real.exp (uR x / x) < 2; nlinarith
  have hcalL_lt : calL x < 2 := by
    have hlt : calL x < calR x := by
      rw [calL_eq_exp hx_pos, calR_eq_exp hx_pos]
      exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right huL_lt_uR hx_pos)
    exact hlt.trans hcalR_lt
  let d : ℝ := 1 / (12 * x ^ 2 * (12 * x + 1))
  have hd_pos : 0 < d := by positivity
  have hd_lt : d < 1 / (144 * x ^ 3) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hd_half : d ≤ 1 / 2 := by
    have hx2 : (36 : ℝ) ≤ x ^ 2 := by nlinarith
    have hx3 : (216 : ℝ) ≤ x ^ 3 := by nlinarith
    have : 1 / (144 * x ^ 3) < (1 / 2 : ℝ) := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hexp_d : Real.exp d - 1 < 2 * d := by
    have hle := exp_le_one_add_sq_of_le_half hd_pos.le hd_half
    nlinarith
  have hdelta_eq : radfordDelta x = x * calL x * (Real.exp d - 1) := by
    rw [radfordDelta_def, aOf_def, aOf_def, calR_eq_exp hx_pos, calL_eq_exp hx_pos]
    have hdiff : (Real.log (2 * Real.pi * x) / 2 + 1 / (12 * x)) / x =
        (Real.log (2 * Real.pi * x) / 2 + 1 / (12 * x + 1)) / x + d := by
      dsimp [d]; field_simp [hx_pos.ne', (by positivity : 12 * x + 1 ≠ 0)]; ring
    rw [hdiff, Real.exp_add]; ring
  rw [hdelta_eq]
  have hexp_d_pos : 0 < Real.exp d - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hd_pos)
  have hprod1 : calL x * (Real.exp d - 1) < 2 * (2 * d) :=
    mul_lt_mul'' hcalL_lt hexp_d (calL_pos hx_pos).le hexp_d_pos.le
  calc x * calL x * (Real.exp d - 1)
    _ = x * (calL x * (Real.exp d - 1)) := by ring
    _ < x * (2 * (2 * d)) := mul_lt_mul_of_pos_left hprod1 hx_pos
    _ < x * (2 * (2 * (1 / (144 * x ^ 3)))) := by nlinarith
    _ = 1 / (36 * x ^ 2) := by field_simp [hx_pos.ne']; ring

private theorem deriv_aOf_calL_lower {ξ : ℝ} (hξ : 6 ≤ ξ) :
    1 / (2 * ξ) - 12 / (12 * ξ + 1) ^ 2 - (uL ξ / ξ) ^ 2 / 2 < deriv (aOf calL) ξ ∧
      1 / (36 * ξ) < deriv (aOf calL) ξ := by
  have hξ_pos : 0 < ξ := by linarith
  obtain ⟨huL_lo, _, _, huL_sq⟩ := uL_uR_bounds_ge_six hξ
  have hv_pos : 0 < uL ξ / ξ := div_pos (by linarith) hξ_pos
  have hd : HasDerivAt (aOf calL)
      (Real.exp (uL ξ / ξ) - 1 +
        Real.exp (uL ξ / ξ) * (1 / (2 * ξ) - 12 / (12 * ξ + 1) ^ 2 - uL ξ / ξ)) ξ := by
    have heq : ∀ᶠ y in 𝓝 ξ, aOf calL y = (Real.exp (uL y / y) - 1) * y := by
      filter_upwards [lt_mem_nhds hξ_pos] with y hy
      rw [aOf_def, calL_eq_exp hy]; rfl
    exact (hasDerivAt_aOf_exp_div hξ_pos (hasDerivAt_uL hξ_pos)).congr_of_eventuallyEq heq
  rw [hd.deriv]
  have hfac : Real.exp (uL ξ / ξ) - 1 +
      Real.exp (uL ξ / ξ) * (1 / (2 * ξ) - 12 / (12 * ξ + 1) ^ 2 - uL ξ / ξ) =
      Real.exp (uL ξ / ξ) *
        (1 - Real.exp (-(uL ξ / ξ)) - uL ξ / ξ + (1 / (2 * ξ) - 12 / (12 * ξ + 1) ^ 2)) := by
    have hmul : Real.exp (uL ξ / ξ) * Real.exp (-(uL ξ / ξ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination hmul
  rw [hfac]
  have h12 : 12 / (12 * ξ + 1) ^ 2 < 1 / (72 * ξ) := by
    have h1 : 12 / (12 * ξ + 1) ^ 2 < 1 / (12 * ξ ^ 2) :=
      (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
    exact h1.trans_le (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hv2 : (uL ξ / ξ) ^ 2 / 2 < (7 / 8) / (2 * ξ) := by
    rw [show (uL ξ / ξ) ^ 2 / 2 = (uL ξ ^ 2 / ξ) / (2 * ξ) by field_simp [hξ_pos.ne']]
    exact div_lt_div_of_pos_right huL_sq (by positivity)
  have hrem : 1 / (2 * ξ) - 1 / (72 * ξ) - (7 / 8) / (2 * ξ) = 7 / (144 * ξ) := by
    field_simp [hξ_pos.ne']; ring
  have h11 : 1 / (36 * ξ) < 7 / (144 * ξ) :=
    (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have hbase : 1 / (36 * ξ) < 1 / (2 * ξ) - 12 / (12 * ξ + 1) ^ 2 - (uL ξ / ξ) ^ 2 / 2 := by
    linarith
  have hexp_gt1 : 1 < Real.exp (uL ξ / ξ) := Real.one_lt_exp_iff.mpr hv_pos
  have hexp_neg := exp_neg_sub_bound hv_pos
  have hlo : 1 / (2 * ξ) - 12 / (12 * ξ + 1) ^ 2 - (uL ξ / ξ) ^ 2 / 2 <
      Real.exp (uL ξ / ξ) *
        (1 - Real.exp (-(uL ξ / ξ)) - uL ξ / ξ + (1 / (2 * ξ) - 12 / (12 * ξ + 1) ^ 2)) := by
    have hpos : 0 < 1 / (36 * ξ) := by positivity
    nlinarith
  exact ⟨hlo, hbase.trans hlo⟩

private theorem mvt_aOf_calL {n : ℕ} (hn6 : (6 : ℝ) ≤ n) :
    ∃ ξ ∈ Ioo (n : ℝ) (n + 1), aOf calL ((n + 1 : ℕ) : ℝ) - aOf calL n = deriv (aOf calL) ξ := by
  have hcd : ∀ y > (0 : ℝ), HasDerivAt (aOf calL)
      (Real.exp (uL y / y) - 1 +
        Real.exp (uL y / y) * (1 / (2 * y) - 12 / (12 * y + 1) ^ 2 - uL y / y)) y := fun y hy ↦ by
    have heq : ∀ᶠ z in 𝓝 y, aOf calL z = (Real.exp (uL z / z) - 1) * z := by
      filter_upwards [lt_mem_nhds hy] with z hz; rw [aOf_def, calL_eq_exp hz]; rfl
    exact (hasDerivAt_aOf_exp_div hy (hasDerivAt_uL hy)).congr_of_eventuallyEq heq
  obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (aOf calL) (by linarith : (n : ℝ) < n + 1)
    (fun y hy ↦ (hcd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hcd y (by linarith [hy.1])).differentiableAt.differentiableWithinAt)
  refine ⟨ξ, hξ, ?_⟩
  push_cast
  rw [show ((n : ℝ) + 1) - (n : ℝ) = 1 by ring, div_one] at hmvt
  exact hmvt.symm

/-- For every integer $n \ge 1$, the forward difference $S_n = T_{n+1} - T_n$ satisfies
$1 < S_n$. -/
theorem one_lt_radfordS {n : ℕ} (hn : 1 ≤ n) : 1 < radfordS n := by
  by_cases hn5 : n ≤ 5
  · exact (radfordS_small_bounds hn hn5).1
  · push Not at hn5
    have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn5
    obtain ⟨ξ, hξ, hslope⟩ := mvt_aOf_calL hn6
    have hξ6 : 6 ≤ ξ := by linarith [hξ.1]
    have hderiv_gt := (deriv_aOf_calL_lower hξ6).2
    have hdelta_lt : radfordDelta n < 1 / (36 * ξ) := by
      refine (radfordDelta_lt_inv_36_sq hn6).trans ?_
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hξ.2]
    have hgap : aOf calR n < aOf calL ((n + 1 : ℕ) : ℝ) := by
      have : radfordDelta n < aOf calL ((n + 1 : ℕ) : ℝ) - aOf calL n := by
        rw [hslope]; exact hdelta_lt.trans hderiv_gt
      rw [radfordDelta_def] at this; linarith
    have hloT := add_aOf_calL_lt_radfordT (n := n + 1) (by omega)
    have hhiT := radfordT_lt_add_aOf_calR hn
    rw [radfordS_def]; push_cast at hloT hgap ⊢; linarith

/-- For every integer $n \ge 1$, the forward difference $S_n = T_{n+1} - T_n$ satisfies
$S_n < 1 + \frac{1/2}{n}$. -/
theorem radfordS_lt_one_add_half_div {n : ℕ} (hn : 1 ≤ n) :
    radfordS n < 1 + (1 / 2 : ℝ) / n := by
  by_cases hn5 : n ≤ 5
  · exact (radfordS_small_bounds hn hn5).2
  · push Not at hn5
    have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn5
    have hcd : ∀ y > (0 : ℝ), HasDerivAt (aOf calR)
        (Real.exp (uR y / y) - 1 +
          Real.exp (uR y / y) * (1 / (2 * y) - 1 / (12 * y ^ 2) - uR y / y)) y := fun y hy ↦ by
      have heq : ∀ᶠ z in 𝓝 y, aOf calR z = (Real.exp (uR z / z) - 1) * z := by
        filter_upwards [lt_mem_nhds hy] with z hz; rw [aOf_def, calR_eq_exp hz]; rfl
      exact (hasDerivAt_aOf_exp_div hy (hasDerivAt_uR hy)).congr_of_eventuallyEq heq
    obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (aOf calR) (by linarith : (n : ℝ) < n + 1)
      (fun y hy ↦ (hcd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hcd y (by linarith [hy.1])).differentiableAt.differentiableWithinAt)
    have hξ6 : 6 ≤ ξ := by linarith [hξ.1]
    have hξ_pos : 0 < ξ := by linarith
    obtain ⟨huL_lo, huL_lt_uR, hvR, _⟩ := uL_uR_bounds_ge_six hξ6
    have huR_lo : 3 / 2 < uR ξ := huL_lo.trans huL_lt_uR
    have hv_pos : 0 < uR ξ / ξ := div_pos (by linarith) hξ_pos
    have hexp1 := exp_sub_mul_exp_bound hv_pos
    have hexp2 := exp_le_one_add_sq_of_le_half hv_pos.le (by linarith : uR ξ / ξ ≤ 1 / 2)
    have hu'_pos : 0 < 1 / (2 * ξ) - 1 / (12 * ξ ^ 2) :=
      sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by nlinarith))
    have hu'_lt : 1 / (2 * ξ) - 1 / (12 * ξ ^ 2) < 1 / (2 * ξ) := by
      linarith [show (0 : ℝ) < 1 / (12 * ξ ^ 2) by positivity]
    have hprod_lt : Real.exp (uR ξ / ξ) * (1 / (2 * ξ) - 1 / (12 * ξ ^ 2)) <
        (1 + uR ξ / ξ + (uR ξ / ξ) ^ 2) * (1 / (2 * ξ)) := by
      nlinarith [Real.exp_pos (uR ξ / ξ)]
    have halg : -(uR ξ / ξ) ^ 2 / 2 + (1 + uR ξ / ξ + (uR ξ / ξ) ^ 2) * (1 / (2 * ξ)) =
        1 / (2 * ξ) - (uR ξ / ξ) * (uR ξ - 1 - uR ξ / ξ) / (2 * ξ) := by
      field_simp [hξ_pos.ne']; ring
    have hneg_term : 1 / (20 * (n : ℝ) ^ 2) <
        (uR ξ / ξ) * (uR ξ - 1 - uR ξ / ξ) / (2 * ξ) := by
      have hv_lo : 3 / (2 * ξ) < uR ξ / ξ := by
        rw [show 3 / (2 * ξ) = (3 / 2) / ξ by ring]; exact div_lt_div_of_pos_right huR_lo hξ_pos
      have hnum : 3 / (20 * ξ) < (uR ξ / ξ) * (uR ξ - 1 - uR ξ / ξ) := by
        rw [show 3 / (20 * ξ) = (3 / (2 * ξ)) * (1 / 10) by ring]
        exact mul_lt_mul'' hv_lo (by linarith) (by positivity) (by norm_num)
      have hdiv1 : 3 / (40 * ξ ^ 2) < (uR ξ / ξ) * (uR ξ - 1 - uR ξ / ξ) / (2 * ξ) := by
        rw [show 3 / (40 * ξ ^ 2) = (3 / (20 * ξ)) / (2 * ξ) by field_simp [hξ_pos.ne']; ring]
        exact div_lt_div_of_pos_right hnum (by positivity)
      exact ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [hξ.2])).trans
        hdiv1
    have h12n : 1 / (2 * ξ) < (1 / 2 : ℝ) / n := by
      rw [show (1 / 2 : ℝ) / n = 1 / (2 * (n : ℝ)) by ring]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith [hξ.1])
    have hdelta_cmp : radfordDelta n < 1 / (20 * (n : ℝ) ^ 2) :=
      (radfordDelta_lt_inv_36_sq hn6).trans
        (one_div_lt_one_div_of_lt (by positivity) (by nlinarith))
    have hderiv_lt : deriv (aOf calR) ξ + radfordDelta n < (1 / 2 : ℝ) / n := by
      rw [(hcd ξ hξ_pos).deriv, show Real.exp (uR ξ / ξ) - 1 +
          Real.exp (uR ξ / ξ) * (1 / (2 * ξ) - 1 / (12 * ξ ^ 2) - uR ξ / ξ) =
          (Real.exp (uR ξ / ξ) - 1 - (uR ξ / ξ) * Real.exp (uR ξ / ξ)) +
            Real.exp (uR ξ / ξ) * (1 / (2 * ξ) - 1 / (12 * ξ ^ 2)) by ring]; linarith
    have hslope : aOf calR ((n + 1 : ℕ) : ℝ) - aOf calR n = deriv (aOf calR) ξ := by
      push_cast; rw [show ((n : ℝ) + 1) - (n : ℝ) = 1 by ring, div_one] at hmvt; exact hmvt.symm
    have hhiT := radfordT_lt_add_aOf_calR (n := n + 1) (by omega)
    have hloT := add_aOf_calL_lt_radfordT hn
    rw [radfordS_def]; rw [← hslope, radfordDelta_def] at hderiv_lt
    push_cast at hhiT hderiv_lt ⊢; linarith

/-- For every integer $n \ge 1$, $S_n < 2$. -/
theorem radfordS_lt_two {n : ℕ} (hn : 1 ≤ n) : radfordS n < 2 := by
  have h := radfordS_lt_one_add_half_div hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 * n)]

/-- Strict positivity $0 < a(n)$ for $n \ge 1$. -/
theorem radfordSeqA_pos {n : ℕ} (hn : 1 ≤ n) : 0 < radfordSeqA n :=
  mul_pos (sub_pos.mpr (one_lt_radfordS hn)) (by exact_mod_cast hn)

/-- Strict upper bound $a(n) < 1 / 2$ for $n \ge 1$. -/
theorem radfordSeqA_lt_half {n : ℕ} (hn : 1 ≤ n) : radfordSeqA n < 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [radfordSeqA_def]
  exact (lt_div_iff₀ hn_pos).mp (by linarith [radfordS_lt_one_add_half_div hn])

/-- Limit $\lim_{n \to \infty} a(n) = \frac{1}{2}$. -/
theorem tendsto_radfordSeqA_atTop : Tendsto radfordSeqA atTop (𝓝 (1 / 2)) := by
  let lb : ℕ → ℝ := fun n ↦
    (n : ℝ) / (2 * ((n : ℝ) + 1)) - 1 / (12 * (n : ℝ)) -
      2 * Real.sqrt (2 * Real.pi * ((n : ℝ) + 1)) / (n : ℝ) - 1 / (36 * (n : ℝ))
  have hlb_lim : Tendsto lb atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun x : ℝ ↦ x / (2 * (x + 1))) atTop (𝓝 (1 / 2)) := by
      have hinv : Tendsto (fun x : ℝ ↦ (1 : ℝ) / (2 * (x + 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop two_pos)
      refine (show Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) - 1 / (2 * (x + 1))) atTop (𝓝 (1 / 2)) by
        simpa using tendsto_const_nhds.sub hinv).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [(by positivity : x + 1 ≠ 0)]; ring
    have h2 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / (12 * x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 12))
    have h3 : Tendsto (fun x : ℝ ↦ 2 * Real.sqrt (2 * Real.pi * (x + 1)) / x) atTop (𝓝 0) := by
      have harg : Tendsto (fun x : ℝ ↦ 2 * Real.pi * (1 + 1 / x)) atTop
          (𝓝 (2 * Real.pi * (1 + 0))) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).const_mul (2 * Real.pi)
      have hsr : Tendsto (fun x : ℝ ↦ Real.sqrt (2 * Real.pi * (1 + 1 / x))) atTop
          (𝓝 (Real.sqrt (2 * Real.pi * (1 + 0)))) :=
        (Real.continuous_sqrt.tendsto _).comp harg
      have hdiv : Tendsto (fun x : ℝ ↦ (2 : ℝ) / Real.sqrt x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
      have hsq := hdiv.mul hsr
      rw [zero_mul] at hsq
      refine hsq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hs : Real.sqrt (2 * Real.pi * (x + 1)) =
          Real.sqrt x * Real.sqrt (2 * Real.pi * (1 + 1 / x)) := by
        rw [← Real.sqrt_mul hx.le,
          show x * (2 * Real.pi * (1 + 1 / x)) = 2 * Real.pi * (x + 1) by field_simp [hx.ne']]
      change 2 / Real.sqrt x * Real.sqrt (2 * Real.pi * (1 + 1 / x)) =
        2 * Real.sqrt (2 * Real.pi * (x + 1)) / x
      rw [hs]
      field_simp [hx.ne', (Real.sqrt_pos.mpr hx).ne']
      rw [Real.sq_sqrt hx.le]
    have h4 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / (36 * x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 36))
    have hreal : Tendsto (fun x : ℝ ↦ x / (2 * (x + 1)) - 1 / (12 * x) -
        2 * Real.sqrt (2 * Real.pi * (x + 1)) / x - 1 / (36 * x)) atTop (𝓝 (1 / 2)) := by
      simpa using (((h1.sub h2).sub h3).sub h4)
    exact hreal.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 6] with n hn6_nat
    have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn6_nat
    have hn_pos : (0 : ℝ) < n := by linarith
    obtain ⟨ξ, hξ, hslope⟩ := mvt_aOf_calL hn6
    have hξ6 : 6 ≤ ξ := by linarith [hξ.1]
    have hd_lo := (deriv_aOf_calL_lower hξ6).1
    have hb1 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / (2 * ξ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [hξ.2])
    have hb2 : 12 / (12 * ξ + 1) ^ 2 ≤ 1 / (12 * (n : ℝ) ^ 2) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [hξ.1])
    have hb3 : (uL ξ / ξ) ^ 2 / 2 ≤
        2 * Real.sqrt (2 * Real.pi * ((n : ℝ) + 1)) / (n : ℝ) ^ 2 := by
      let s := Real.sqrt (Real.sqrt (2 * Real.pi * ξ))
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      have hs2 : s ^ 2 = Real.sqrt (2 * Real.pi * ξ) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have hs4 : s ^ 4 = 2 * Real.pi * ξ := by
        calc s ^ 4 = (s ^ 2) ^ 2 := by ring
          _ = Real.sqrt (2 * Real.pi * ξ) ^ 2 := by rw [hs2]
          _ = 2 * Real.pi * ξ := Real.sq_sqrt (by positivity)
      have huL_le_2s : uL ξ ≤ 2 * s := by
        unfold uL
        have hlog : Real.log (2 * Real.pi * ξ) ≤ 4 * s - 4 := by
          rw [← hs4, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hs_pos]
        linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ 12 * ξ + 1) (by positivity)]
      have huL_pos : 0 ≤ uL ξ := by linarith [(uL_uR_bounds_ge_six hξ6).1]
      have hnum : uL ξ ^ 2 ≤ 4 * Real.sqrt (2 * Real.pi * ((n : ℝ) + 1)) := by
        calc uL ξ ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ huL_pos huL_le_2s 2
          _ = 4 * Real.sqrt (2 * Real.pi * ξ) := by rw [mul_pow, hs2]; ring
          _ ≤ 4 * Real.sqrt (2 * Real.pi * ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, hξ.2]))
                (by norm_num)
      rw [div_pow, div_div,
        show 2 * Real.sqrt (2 * Real.pi * ((n : ℝ) + 1)) / (n : ℝ) ^ 2 =
          4 * Real.sqrt (2 * Real.pi * ((n : ℝ) + 1)) / (2 * (n : ℝ) ^ 2) by ring]
      exact div_le_div₀ (by positivity) hnum (by positivity) (by nlinarith [hξ.1])
    have hd_ge : 1 / (2 * ((n : ℝ) + 1)) - 1 / (12 * (n : ℝ) ^ 2) -
        2 * Real.sqrt (2 * Real.pi * ((n : ℝ) + 1)) / (n : ℝ) ^ 2 < deriv (aOf calL) ξ := by
      linarith
    have hloT := add_aOf_calL_lt_radfordT (n := n + 1) (by omega)
    have hhiT := radfordT_lt_add_aOf_calR (n := n) (by omega)
    have hS_lo : aOf calL ((n + 1 : ℕ) : ℝ) - aOf calL n - radfordDelta n < radfordS n - 1 := by
      rw [radfordDelta_def, radfordS_def]; push_cast at hloT ⊢; linarith
    have hm := mul_lt_mul_of_pos_right
      (lt_trans (sub_lt_sub hd_ge (radfordDelta_lt_inv_36_sq hn6)) (hslope ▸ hS_lo)) hn_pos
    rw [radfordSeqA_def]
    refine le_of_lt (lt_of_eq_of_lt ?_ hm)
    dsimp [lb]; field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (radfordSeqA_lt_half hn).le

/-! ### The sequence $\sigma_n$, unit-step monotonicity, and Robbins sandwich -/

/-- For $n \in \mathbb{N}$, $\sigma_n$ is the largest integer $\ell$ satisfying
$n + (\ell - 1) \le e \sqrt[n]{n!}$. -/
noncomputable def sigma (n : ℕ) : ℤ := sSup {ℓ : ℤ | (n : ℝ) + ((ℓ : ℝ) - 1) ≤ radfordT n}

/-- Definitional unfolding of `sigma`. -/
theorem sigma_def (n : ℕ) : sigma n = sSup {ℓ : ℤ | (n : ℝ) + ((ℓ : ℝ) - 1) ≤ radfordT n} := by rfl

private theorem sigma_set_eq_Iic (n : ℕ) :
    {ℓ : ℤ | (n : ℝ) + ((ℓ : ℝ) - 1) ≤ radfordT n} = Iic (⌊radfordT n⌋ - (n : ℤ) + 1) := by
  ext ℓ; simp only [mem_ofPred_eq, mem_Iic]
  rw [show (n : ℝ) + ((ℓ : ℝ) - 1) = (((n : ℤ) + ℓ - 1 : ℤ) : ℝ) by push_cast; ring, ← Int.le_floor]
  omega

/-- Exact floor formula $\sigma_n = \lfloor T_n \rfloor - n + 1$. -/
theorem sigma_eq_floor (n : ℕ) : sigma n = ⌊radfordT n⌋ - (n : ℤ) + 1 := by
  rw [sigma_def, sigma_set_eq_Iic, csSup_Iic]

/-- $\sigma_n$ is the greatest integer $\ell$ satisfying $n + (\ell - 1) \le T_n$. -/
theorem isGreatest_sigma (n : ℕ) :
    IsGreatest {ℓ : ℤ | (n : ℝ) + ((ℓ : ℝ) - 1) ≤ radfordT n} (sigma n) := by
  rw [sigma_set_eq_Iic, sigma_eq_floor]; exact isGreatest_Iic

/-- Defining sandwich $n + \sigma_n - 1 \le T_n < n + \sigma_n$. -/
theorem radfordT_bounds_sigma (n : ℕ) :
    (n : ℝ) + (sigma n : ℝ) - 1 ≤ radfordT n ∧ radfordT n < (n : ℝ) + (sigma n : ℝ) := by
  rw [sigma_eq_floor]; push_cast
  constructor <;> linarith [Int.floor_le (radfordT n), Int.lt_floor_add_one (radfordT n)]

/-- Characterization $\ell \le \sigma_n \iff n + (\ell - 1) \le T_n$. -/
theorem le_sigma_iff (n : ℕ) (ℓ : ℤ) : ℓ ≤ sigma n ↔ (n : ℝ) + ((ℓ : ℝ) - 1) ≤ radfordT n := by
  rw [sigma_eq_floor, ← mem_Iic, ← sigma_set_eq_Iic, mem_ofPred_eq]

/-- Characterization $\sigma_n < \ell \iff T_n < n + (\ell - 1)$. -/
theorem sigma_lt_iff (n : ℕ) (ℓ : ℤ) : sigma n < ℓ ↔ radfordT n < (n : ℝ) + ((ℓ : ℝ) - 1) := by
  rw [← not_le, le_sigma_iff, not_le]

/-- Exact characterization $\sigma_n = \ell \iff n + (\ell - 1) \le T_n < n + \ell$. -/
theorem sigma_eq_iff (n : ℕ) (ℓ : ℤ) :
    sigma n = ℓ ↔ (n : ℝ) + ((ℓ : ℝ) - 1) ≤ radfordT n ∧ radfordT n < (n : ℝ) + (ℓ : ℝ) := by
  rw [le_antisymm_iff, and_comm, le_sigma_iff, show sigma n ≤ ℓ ↔ sigma n < ℓ + 1 by omega,
    sigma_lt_iff]
  push_cast; ring_nf

/-- Scaled bounds $\frac{\sigma_n}{n} - \frac{1}{n} \le e \frac{\sqrt[n]{n!}}{n} - 1 <
\frac{\sigma_n}{n}$ for $n \ge 1$. -/
theorem div_sigma_bounds {n : ℕ} (hn : 1 ≤ n) :
    (sigma n : ℝ) / n - 1 / n ≤ Real.exp 1 * (((n.factorial : ℝ) ^ (1 / (n : ℝ))) / n) - 1 ∧
      Real.exp 1 * (((n.factorial : ℝ) ^ (1 / (n : ℝ))) / n) - 1 < (sigma n : ℝ) / n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hlo, hhi⟩ := radfordT_bounds_sigma n
  rw [radfordT_def] at hlo hhi
  constructor
  · have hd := div_le_div_of_nonneg_right hlo hn_pos.le
    have h1 : ((n : ℝ) + (sigma n : ℝ) - 1) / n = 1 + ((sigma n : ℝ) / n - 1 / n) := by
      field_simp [hn_pos.ne']; ring
    linarith [show Real.exp 1 * (n.factorial : ℝ) ^ (1 / (n : ℝ)) / n =
      Real.exp 1 * (((n.factorial : ℝ) ^ (1 / (n : ℝ))) / n) by ring]
  · have hd := div_lt_div_of_pos_right hhi hn_pos
    have h1 : ((n : ℝ) + (sigma n : ℝ)) / n = 1 + (sigma n : ℝ) / n := by field_simp [hn_pos.ne']
    linarith [show Real.exp 1 * (n.factorial : ℝ) ^ (1 / (n : ℝ)) / n =
      Real.exp 1 * (((n.factorial : ℝ) ^ (1 / (n : ℝ))) / n) by ring]

/-- Initial value $\sigma_1 = 2$. -/
@[simp, grind =]
theorem sigma_one : sigma 1 = 2 := by
  rw [sigma_eq_floor, radfordT_one, Real.floor_exp_one_eq_two]; norm_num

/-- Stepwise increment property: for every $i \ge 1$, either $\sigma_{i+1} = \sigma_i$ or
$\sigma_{i+1} = \sigma_i + 1$. -/
theorem sigma_succ_eq_or {i : ℕ} (hi : 1 ≤ i) :
    sigma (i + 1) = sigma i ∨ sigma (i + 1) = sigma i + 1 := by
  have h1 : 1 < radfordT (i + 1) - radfordT i := one_lt_radfordS hi
  have h2 : radfordT (i + 1) - radfordT i < 2 := radfordS_lt_two hi
  have hlo : ⌊radfordT i⌋ + 1 ≤ ⌊radfordT (i + 1)⌋ :=
    Int.le_floor.mpr (by push_cast; linarith [Int.floor_le (radfordT i)])
  have hhi : ⌊radfordT (i + 1)⌋ < ⌊radfordT i⌋ + 3 :=
    Int.floor_lt.mpr (by push_cast; linarith [Int.lt_floor_add_one (radfordT i)])
  rw [sigma_eq_floor, sigma_eq_floor]; push_cast; omega

/-- Monotonicity of $\sigma$: for $1 \le i \le j$, $\sigma_i \le \sigma_j$. -/
theorem sigma_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : sigma i ≤ sigma j := by
  induction hij with
  | refl => exact le_rfl
  | @step k hik ih =>
      change sigma i ≤ sigma (k + 1)
      rcases sigma_succ_eq_or (hi.trans hik) with h | h <;> omega

/-- Lower bound $2 \le \sigma_n$ for all $n \ge 1$. -/
theorem two_le_sigma {n : ℕ} (hn : 1 ≤ n) : 2 ≤ sigma n :=
  sigma_one ▸ sigma_mono le_rfl hn

/-- Lower Robbins ratio bound $L(n) P(2n) - 1 < \frac{\sigma_n}{n}$ for $n \ge 1$. -/
theorem radfordL_mul_radfordP_sub_one_lt_div_sigma {n : ℕ} (hn : 1 ≤ n) :
    radfordL n * radfordP (2 * n) - 1 < (sigma n : ℝ) / n :=
  by linarith [radfordL_mul_radfordP_lt_exp_mul_root_factorial_div hn, (div_sigma_bounds hn).2]

/-- Upper Robbins ratio bound $\frac{\sigma_n}{n} < R(n) P(2n) - 1 + \frac{1}{n}$ for $n \ge 1$. -/
theorem div_sigma_lt_radfordR_mul_radfordP_sub_one_add_inv {n : ℕ} (hn : 1 ≤ n) :
    (sigma n : ℝ) / n < radfordR n * radfordP (2 * n) - 1 + 1 / n :=
  by linarith [exp_mul_root_factorial_div_lt_radfordR_mul_radfordP hn, (div_sigma_bounds hn).1]

/-- Lower Robbins sandwich $a_{\mathcal{L}}(n) < \sigma_n$ for $n \ge 1$. -/
theorem aOf_calL_lt_sigma {n : ℕ} (hn : 1 ≤ n) : aOf calL n < (sigma n : ℝ) :=
  by linarith [add_aOf_calL_lt_radfordT hn, (radfordT_bounds_sigma n).2]

/-- Upper Robbins sandwich $\sigma_n < a_{\mathcal{R}}(n) + 1$ for $n \ge 1$. -/
theorem sigma_lt_aOf_calR_add_one {n : ℕ} (hn : 1 ≤ n) : (sigma n : ℝ) < aOf calR n + 1 :=
  by linarith [(radfordT_bounds_sigma n).1, radfordT_lt_add_aOf_calR hn]

/-! ### Difference identities and asymptotic monotonicity estimates -/

/-- Exact decomposition $a_{\mathcal{L}}(x) - a_p(x) = a_L(x) P(2x)$. -/
theorem aOf_calL_sub_aOf_radfordP2 (x : ℝ) :
    aOf calL x - aOf radfordP2 x = aOf radfordL x * radfordP (2 * x) := by
  simp only [aOf_def, calL_def, radfordP2_def]; ring

/-- Exact decomposition $a_{\mathcal{R}}(x) - a_p(x) = a_R(x) P(2x)$. -/
theorem aOf_calR_sub_aOf_radfordP2 (x : ℝ) :
    aOf calR x - aOf radfordP2 x = aOf radfordR x * radfordP (2 * x) := by
  simp only [aOf_def, calR_def, radfordP2_def]; ring

/-- Exact decomposition $a_{\mathcal{R}}(x) - a_{\mathcal{L}}(x) = (a_R(x) - a_L(x)) P(2x)$. -/
theorem aOf_calR_sub_aOf_calL (x : ℝ) :
    aOf calR x - aOf calL x = (aOf radfordR x - aOf radfordL x) * radfordP (2 * x) := by
  simp only [aOf_def, calR_def, calL_def]; ring

/-- Factored form $\delta(x) = (a_R(x) - a_L(x)) P(2x)$. -/
theorem radfordDelta_eq (x : ℝ) :
    radfordDelta x = (aOf radfordR x - aOf radfordL x) * radfordP (2 * x) :=
  aOf_calR_sub_aOf_calL x

/-- For every $x > 0$, $a_p(x) < a_{\mathcal{L}}(x)$. -/
theorem aOf_radfordP2_lt_aOf_calL {x : ℝ} (hx : 0 < x) : aOf radfordP2 x < aOf calL x := by
  rw [← sub_pos, aOf_calL_sub_aOf_radfordP2]
  exact mul_pos (aOf_radfordL_pos hx) (radfordP_pos (by positivity))

/-- For every $x > 0$, $a_{\mathcal{L}}(x) < a_{\mathcal{R}}(x)$. -/
theorem aOf_calL_lt_aOf_calR {x : ℝ} (hx : 0 < x) : aOf calL x < aOf calR x := by
  rw [← sub_pos, aOf_calR_sub_aOf_calL]
  exact mul_pos (sub_pos.mpr (aOf_radfordL_lt_aOf_radfordR hx)) (radfordP_pos (by positivity))

/-- Strict positivity $0 < \delta(x)$ on $(0, \infty)$. -/
theorem radfordDelta_pos {x : ℝ} (hx : 0 < x) : 0 < radfordDelta x :=
  sub_pos.mpr (aOf_calL_lt_aOf_calR hx)

/-- Strict positivity $0 < a_{\mathcal{R}}(x)$ for every $x > 0$. -/
theorem aOf_calR_pos {x : ℝ} (hx : 0 < x) : 0 < aOf calR x := by
  rw [aOf_def, calR_eq_exp hx]
  refine mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ?_)) hx
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (6 * x)⁻¹)
  rw [Real.log_inv] at hlog
  have hmono : Real.log (6 * x) < Real.log (2 * Real.pi * x) :=
    Real.log_lt_log (by positivity) (by nlinarith [Real.pi_gt_three])
  have heq : (6 * x)⁻¹ / 2 = 1 / (12 * x) := by field_simp [hx.ne']; ring
  exact div_pos (by linarith) hx

/-- Strict positivity $0 < a_{\mathcal{L}}(x)$ for every $x \ge 1 / 2$. -/
theorem aOf_calL_pos {x : ℝ} (hx : 1 / 2 ≤ x) : 0 < aOf calL x := by
  have hx_pos : 0 < x := by linarith
  rw [aOf_def, calL_eq_exp hx_pos]
  refine mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ?_)) hx_pos
  have hlog : 0 < Real.log (2 * Real.pi * x) := Real.log_pos (by nlinarith [Real.pi_gt_three])
  exact div_pos (by linarith [show (0 : ℝ) < 1 / (12 * x + 1) by positivity]) hx_pos

/-- For $x > 0$, $0 < a_p(x)$ holds if and only if $1 / 2 < x$. -/
theorem aOf_radfordP2_pos_iff {x : ℝ} (hx : 0 < x) : 0 < aOf radfordP2 x ↔ 1 / 2 < x := by
  rw [aOf_def, radfordP2_def, mul_pos_iff_of_pos_right hx, sub_pos,
    one_lt_radfordP_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- Complete strict inequality chain $0 < a_p(x) < a_{\mathcal{L}}(x) < a_{\mathcal{R}}(x)$ on
$(1 / 2, \infty)$. -/
theorem lemma_sigma_x_estimates_a {x : ℝ} (hx : 1 / 2 < x) :
    0 < aOf radfordP2 x ∧ aOf radfordP2 x < aOf calL x ∧ aOf calL x < aOf calR x :=
  ⟨(aOf_radfordP2_pos_iff (by linarith)).mpr hx,
    aOf_radfordP2_lt_aOf_calL (by linarith), aOf_calL_lt_aOf_calR (by linarith)⟩

/-- Explicit value $a_p(1 / 4) = -3 / 16$ at $x = 1 / 4 > 0$. -/
theorem aOf_radfordP2_one_fourth : aOf radfordP2 (1 / 4) = -3 / 16 := by
  rw [aOf_def, radfordP2_def, radfordP_def, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
    show (1 : ℝ) / (1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Counterexample showing $0 < a_p(x)$ fails at $x = 1 / 4 > 0$. -/
theorem not_pos_aOf_radfordP2_one_fourth : ¬ 0 < aOf radfordP2 (1 / 4) := by
  rw [aOf_radfordP2_one_fourth]; norm_num

/-- The difference $a_{\mathcal{L}}(x) - a_p(x)$ is strictly decreasing on $[e / 2, \infty)$. -/
theorem strictAntiOn_aOf_calL_sub_aOf_radfordP2 :
    StrictAntiOn (fun x ↦ aOf calL x - aOf radfordP2 x) (Ici (Real.exp 1 / 2)) := by
  intro x hx y hy hxy; dsimp only
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) (mem_Ici.mp hx)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) (mem_Ici.mp hy)
  rw [aOf_calL_sub_aOf_radfordP2, aOf_calL_sub_aOf_radfordP2]
  exact mul_lt_mul'' (strictAntiOn_aOf_radfordL hx_pos hy_pos hxy)
    (strictAntiOn_radfordP (mem_Ici.mpr (by linarith [mem_Ici.mp hx]))
      (mem_Ici.mpr (by linarith [mem_Ici.mp hy])) (by linarith))
    (aOf_radfordL_pos hy_pos).le (radfordP_pos (by positivity)).le

/-- The difference $a_{\mathcal{R}}(x) - a_p(x)$ is strictly decreasing on $[e / 2, \infty)$. -/
theorem strictAntiOn_aOf_calR_sub_aOf_radfordP2 :
    StrictAntiOn (fun x ↦ aOf calR x - aOf radfordP2 x) (Ici (Real.exp 1 / 2)) := by
  intro x hx y hy hxy; dsimp only
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) (mem_Ici.mp hx)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) (mem_Ici.mp hy)
  rw [aOf_calR_sub_aOf_radfordP2, aOf_calR_sub_aOf_radfordP2]
  exact mul_lt_mul'' (strictAntiOn_aOf_radfordR hx_pos hy_pos hxy)
    (strictAntiOn_radfordP (mem_Ici.mpr (by linarith [mem_Ici.mp hx]))
      (mem_Ici.mpr (by linarith [mem_Ici.mp hy])) (by linarith))
    (aOf_radfordR_pos hy_pos).le (radfordP_pos (by positivity)).le

private noncomputable def wD (t : ℝ) : ℝ := t ^ 3 / (12 * (12 + t))

private noncomputable def wD' (t : ℝ) : ℝ := t / 6 - 1 + 144 / (12 + t) ^ 2

private theorem hasDerivAt_wD {t : ℝ} (ht : -12 < t) : HasDerivAt wD (wD' t) t := by
  have h12 : 12 + t ≠ 0 := by linarith
  have heq : ∀ᶠ s in 𝓝 t, wD s = s ^ 2 / 12 - s + 12 - 144 * (12 + s)⁻¹ := by
    filter_upwards [lt_mem_nhds ht] with s hs
    have hs12 : 12 + s ≠ 0 := by linarith
    dsimp [wD]; field_simp [hs12]; ring
  have hq : HasDerivAt (fun s ↦ s ^ 2 / 12 - s + 12) (t / 6 - 1) t :=
    ((((hasDerivAt_pow 2 t).div_const 12).congr_deriv (by ring)).sub (hasDerivAt_id t)).add_const 12
  have hinv : HasDerivAt (fun s ↦ 144 * (12 + s)⁻¹) (144 * (-1 / (12 + t) ^ 2)) t := by
    have ha : HasDerivAt (fun s ↦ 12 + s) 1 t := (hasDerivAt_id t).const_add 12
    exact (ha.inv h12).const_mul 144
  have hd : HasDerivAt (fun s ↦ s ^ 2 / 12 - s + 12 - 144 * (12 + s)⁻¹) (wD' t) t :=
    (hq.sub hinv).congr_deriv (by unfold wD'; field_simp [h12]; ring)
  exact hd.congr_of_eventuallyEq heq

/-- The envelope gap $\delta(x) = a_{\mathcal{R}}(x) - a_{\mathcal{L}}(x)$ is strictly decreasing
on $[e / 2, \infty)$. -/
theorem strictAntiOn_radfordDelta : StrictAntiOn radfordDelta (Ici (Real.exp 1 / 2)) := by
  have hwD_props : StrictMonoOn (fun t ↦ (Real.exp (wD t) - 1) / t) (Ioi 0) ∧
      Tendsto (fun t ↦ (Real.exp (wD t) - 1) / t) (𝓝[>] 0) (𝓝 0) ∧
      ∀ t > 0, 0 < (Real.exp (wD t) - 1) / t := by
    refine strictConvex_exp_secant_aux wD wD' 0
      (fun t ht ↦ (hasDerivAt_wD (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt)
      (by simp [wD]) ?_ (fun t ht ↦ hasDerivAt_wD (by linarith)) ?_ ?_
    · have h0 := hasDerivAt_wD (t := 0) (by norm_num)
      rwa [show wD' 0 = 0 by unfold wD'; norm_num] at h0
    · intro t ht; unfold wD'
      rw [show t / 6 - 1 + 144 / (12 + t) ^ 2 = (t ^ 2 * (t + 18)) / (6 * (12 + t) ^ 2) by
        field_simp [(by positivity : 12 + t ≠ 0)]; ring]
      positivity
    · intro t₁ ht₁ t₂ ht₂ hlt
      have ht₁' : 0 < t₁ := ht₁
      have ht₂' : 0 < t₂ := ht₂
      unfold wD'
      have hd1 : 0 < 12 + t₁ := by linarith
      have hd2 : 0 < 12 + t₂ := by linarith
      have hdiff : (t₂ / 6 - 1 + 144 / (12 + t₂) ^ 2) - (t₁ / 6 - 1 + 144 / (12 + t₁) ^ 2) =
          (t₂ - t₁) * ((12 + t₁) ^ 2 * (12 + t₂) ^ 2 - 864 * (24 + t₁ + t₂)) /
            (6 * (12 + t₁) ^ 2 * (12 + t₂) ^ 2) := by
        field_simp [hd1.ne', hd2.ne']; ring
      have hnum : 0 < (12 + t₁) ^ 2 * (12 + t₂) ^ 2 - 864 * (24 + t₁ + t₂) := by
        nlinarith [sq_nonneg t₁, sq_nonneg t₂, mul_pos ht₁' ht₂']
      have hden : 0 < 6 * (12 + t₁) ^ 2 * (12 + t₂) ^ 2 := by positivity
      have hpos := div_pos (mul_pos (sub_pos.mpr hlt) hnum) hden
      linarith
  intro x hx y hy hxy
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) (mem_Ici.mp hx)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) (mem_Ici.mp hy)
  have hdiff_eq : ∀ z > 0, aOf radfordR z - aOf radfordL z =
      radfordL z * ((Real.exp (wD z⁻¹) - 1) / z⁻¹) := fun z hz ↦ by
    rw [aOf_def, aOf_def, radfordL_eq_exp_wL_inv hz, radfordR_eq_exp_wR_inv z, div_inv_eq_mul]
    rw [show wR z⁻¹ = wL z⁻¹ + wD z⁻¹ by
      unfold wR wL wD; field_simp [(by positivity : 12 + z⁻¹ ≠ 0)]; ring, Real.exp_add]
    ring
  have hL_anti : radfordL y < radfordL x := by
    have ha := strictAntiOn_aOf_radfordL hx_pos hy_pos hxy
    rw [aOf_def, aOf_def] at ha; nlinarith [one_lt_radfordL hy_pos]
  have hd_anti : aOf radfordR y - aOf radfordL y < aOf radfordR x - aOf radfordL x := by
    rw [hdiff_eq y hy_pos, hdiff_eq x hx_pos]
    exact mul_lt_mul'' hL_anti
      (hwD_props.1 (inv_pos.mpr hy_pos) (inv_pos.mpr hx_pos) (inv_strictAnti₀ hx_pos hxy))
      (radfordL_pos y).le (hwD_props.2.2 y⁻¹ (inv_pos.mpr hy_pos)).le
  rw [radfordDelta_eq, radfordDelta_eq]
  exact mul_lt_mul'' hd_anti
    (strictAntiOn_radfordP (mem_Ici.mpr (by linarith [mem_Ici.mp hx]))
      (mem_Ici.mpr (by linarith [mem_Ici.mp hy])) (by linarith))
    (sub_pos.mpr (aOf_radfordL_lt_aOf_radfordR hy_pos)).le (radfordP_pos (by positivity)).le

/-- Limit $\lim_{x \to \infty} (a_{\mathcal{L}}(x) - a_p(x)) = \frac{\log \pi}{2}$. -/
theorem tendsto_aOf_calL_sub_aOf_radfordP2_atTop :
    Tendsto (fun x ↦ aOf calL x - aOf radfordP2 x) atTop (𝓝 (Real.log Real.pi / 2)) := by
  have hP2 : Tendsto (fun x ↦ radfordP (2 * x)) atTop (𝓝 1) :=
    tendsto_radfordP_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  simpa [aOf_calL_sub_aOf_radfordP2, mul_one] using tendsto_aOf_radfordL_atTop.mul hP2

/-- Limit $\lim_{x \to \infty} (a_{\mathcal{R}}(x) - a_p(x)) = \frac{\log \pi}{2}$. -/
theorem tendsto_aOf_calR_sub_aOf_radfordP2_atTop :
    Tendsto (fun x ↦ aOf calR x - aOf radfordP2 x) atTop (𝓝 (Real.log Real.pi / 2)) := by
  have hP2 : Tendsto (fun x ↦ radfordP (2 * x)) atTop (𝓝 1) :=
    tendsto_radfordP_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  simpa [aOf_calR_sub_aOf_radfordP2, mul_one] using tendsto_aOf_radfordR_atTop.mul hP2

/-- Limit $\lim_{x \to \infty} (a_{\mathcal{R}}(x) - a_{\mathcal{L}}(x)) = 0$. -/
theorem tendsto_aOf_calR_sub_aOf_calL_atTop :
    Tendsto (fun x ↦ aOf calR x - aOf calL x) atTop (𝓝 0) := by
  have h := tendsto_aOf_calR_sub_aOf_radfordP2_atTop.sub tendsto_aOf_calL_sub_aOf_radfordP2_atTop
  rw [sub_self] at h
  exact h.congr fun x ↦ by ring

/-- Limit $\lim_{x \to \infty} \delta(x) = 0$. -/
theorem tendsto_radfordDelta_atTop : Tendsto radfordDelta atTop (𝓝 0) :=
  tendsto_aOf_calR_sub_aOf_calL_atTop

end Papers.arxiv_2106_02109
