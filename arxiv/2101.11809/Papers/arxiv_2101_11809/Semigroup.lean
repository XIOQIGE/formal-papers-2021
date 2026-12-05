module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. H. Bingham, Tasmin L. Symons, "Integral
   Representations of Ultraspherical Polynomials II", arXiv:2101.11809 (v1),
   https://arxiv.org/abs/2101.11809v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11809.Preliminaries

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerLaplace
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Gegenbauer's Multiplication Theorem, Feldheim–Vilenkin Integral, and Main Theorem

Establishes the remaining integral formulas of §2 (Eqs. (2.9)–(2.10)) and the
main theorem of §3 (Theorem 3.1, Eqs. (3.1)–(3.2)) under standard Lean axioms
for N. H. Bingham and Tasmin L. Symons, "Integral Representations of Ultraspherical Polynomials II"
(`arXiv:2101.11809v1`):

1. **Gegenbauer's multiplication theorem** (`ultrasphericalW_mul_eq_integral`, Eq. (2.9)):
   for $0 < \lambda$, $n \in \mathbb{N}$, and $x, y \in [-1, 1]$,
   $$W_n^\lambda(x) W_n^\lambda(y) =
     \int W_n^\lambda\bigl(x y + t\sqrt{1 - x^2}\sqrt{1 - y^2}\bigr)\,
       G_{\lambda - 1/2}(\mathrm{d}t),$$
   proved via polynomial expansion in $x$, parametric differentiation on $(-1, 1)$, integration by
   parts against $G_{\lambda - 1/2}$, and Jacobi ODE uniqueness.
2. **Feldheim–Vilenkin integral representation** (`feldheimQuad`,
   `eval_ultrasphericalW_eq_feldheim_vilenkin`, Eq. (2.10)): for $0 < \nu < \lambda$,
   $n \in \mathbb{N}$, and $x \in [-1, 1]$,
   $$W_n^\lambda(x) =
     \int \bigl(x^2 - x^2 u^2 + u^2\bigr)^{n/2}
       W_n^\nu\Bigl(\frac{x}{\sqrt{x^2 - x^2 u^2 + u^2}}\Bigr)\,H_\nu^\lambda(\mathrm{d}u),$$
   proved directly from the mixed-parameter Gegenbauer integral identity of `GegenbauerGenerating`
   and Euler's Beta integral, together with the continuous-domain specialization on $[-1, 1]$ and
   vanishing at $x = 0, u = 0$.
3. **Main Theorem (Theorem 3.1, Eqs. (3.1)–(3.2))** (`askeyFitchKernel`,
   `binintDenom`, `binintIntegrand`, `askeyFitch_series_eq_double_integral`): for
   $0 < \nu < \lambda$, $x, y \in [-1, 1]$, and $r \in (-1, 1)$, the Abel-regularized Askey–Fitch
   series (Eq. (2.2)) equals the explicit double integral
   $$\sum_{n=0}^\infty \omega_n^\nu r^n W_n^\lambda(x) W_n^\nu(y) =
     \int H_\nu^\lambda(\mathrm{d}u) \int G_{\nu - 1/2}(\mathrm{d}v)\,
       \frac{1 - r^2 (x^2 - x^2 u^2 + u^2)}{I(r, x, y, u, v)^{\nu + 1}},$$
   with the exact Poisson-kernel denominator
   $$I(r, x, y, u, v) =
     1 - 2 r \bigl(x y + u v \sqrt{1 - x^2}\sqrt{1 - y^2}\bigr) + r^2 (x^2 - x^2 u^2 + u^2),$$
   together with concrete counterexamples documenting the typographical discrepancies in the
   printed display of $I$ (Eq. (3.2), and the subsequent $r = 1$ display Eqs. (3.5)–(3.7)) in §3
   of the paper.

## Main declarations

* `Papers.«arxiv-2101.11809».ultrasphericalW_mul_eq_integral`: Gegenbauer's multiplication theorem
  (Eq. (2.9)).
* `Papers.«arxiv-2101.11809».feldheimQuad`, `Papers.«arxiv-2101.11809».feldheimIntegrand`,
  `Papers.«arxiv-2101.11809».eval_ultrasphericalW_eq_feldheim_vilenkin`: the Feldheim–Vilenkin
  quadratic form $x^2 - x^2 u^2 + u^2$ and integral representation (Eq. (2.10)).
* `Papers.«arxiv-2101.11809».askeyFitchKernel`, `Papers.«arxiv-2101.11809».binintDenom`,
  `Papers.«arxiv-2101.11809».binintIntegrand`,
  `Papers.«arxiv-2101.11809».summable_askeyFitch_series`,
  `Papers.«arxiv-2101.11809».askeyFitch_series_eq_double_integral`: main double-integral
  summation theorem (Theorem 3.1, Eqs. (3.1)–(3.2)).
* `Papers.«arxiv-2101.11809».askeyFitch_printed_I_counterexample`,
  `Papers.«arxiv-2101.11809».askeyFitch_printed_display_counterexample`: explicit counterexample
  witnesses for the typographical discrepancies in §3 of the source.

## Source correspondence

* `intrep_new.tex` (`arXiv:2101.11809v1`, §2–§3):
  - §2 (Eq. (2.9)): `ultrasphericalW_mul_eq_integral`.
  - §2 (Eq. (2.10)): `feldheimQuad`, `feldheimIntegrand`,
    `eval_ultrasphericalW_eq_feldheim_vilenkin`.
  - §3 (Theorem 3.1, Eqs. (3.1)–(3.2)): `askeyFitchKernel`, `binintDenom`,
    `binintIntegrand`, `summable_askeyFitch_series`, `askeyFitch_series_eq_double_integral`.

## Formalization Notes

Two typographical discrepancies in §3 of `arXiv:2101.11809v1` are repaired in `binintDenom` and
`askeyFitch_series_eq_double_integral`, and witnessed explicitly:
1. In the printed display for $I$, substituting $r \mapsto r\sqrt{x^2 - x^2 u^2 + u^2}$ and
   $x \mapsto (xy + uv\sqrt{1 - x^2}\sqrt{1 - y^2})/\sqrt{x^2 - x^2 u^2 + u^2}$ into the
   incorrectly printed generating function `(1 - r^2)/(1 - 2rx + x^2)^{\nu+1}` (cf. §2) gave
   $1 - 2r \frac{xy + uv\sqrt{1-x^2}\sqrt{1-y^2}}{\sqrt{x^2 - x^2 u^2 + u^2}} +
   \frac{(xy + uv\sqrt{1-x^2}\sqrt{1-y^2})^2}{x^2 - x^2 u^2 + u^2}$ instead of the exact
   Poisson-kernel denominator
   $1 - 2r(xy + uv\sqrt{1-x^2}\sqrt{1-y^2}) + r^2(x^2 - x^2 u^2 + u^2)$
   (`askeyFitch_printed_I_counterexample`).
2. In the subsequent simplified $r = 1$ display of §3, the printed measure $G_{\nu + 1/2}$ vs
   $G_{\nu - 1/2}$ normalization and denominator power $I^{2(\nu + 1)}$ (and exponent
   $\lambda - \nu - 1/2$) differ from the direct substitution of $H_\nu^\lambda(\mathrm{d}u)$
   and $G_{\nu - 1/2}(\mathrm{d}v)$ (`askeyFitch_printed_display_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2101_11809

/-! ### 1. Gegenbauer's multiplication theorem -/

private lemma ibp_ultrasphericalMeasure_poly {lam : ℝ} (hlam : 0 < lam) (a c d : ℝ)
    (Q : Polynomial ℝ) :
    c * d * ∫ t, (1 - t ^ 2) * Q.derivative.eval (a + c * d * t)
        ∂ultrasphericalMeasure (lam - 1 / 2) =
      2 * lam * ∫ t, t * Q.eval (a + c * d * t) ∂ultrasphericalMeasure (lam - 1 / 2) := by
  have hμ : -1 / 2 < lam - 1 / 2 := by linarith
  have hw_int : ∀ g : ℝ → ℝ, ContinuousOn g (Icc (-1 : ℝ) 1) →
      IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (lam - 1) * g t) volume (-1) 1 := by
    intro g hg
    refine (Polynomial.intervalIntegrable_jacobiWeight_mul (α := lam - 1) (β := lam - 1)
      (by linarith) (by linarith) hg).congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
      Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1])]
  rw [integral_ultrasphericalMeasure_eq_intervalIntegral hμ,
    integral_ultrasphericalMeasure_eq_intervalIntegral hμ,
    show lam - 1 / 2 - 1 / 2 = lam - 1 by ring]
  set κ := Real.Gamma (lam - 1 / 2 + 1) / (Real.sqrt Real.pi * Real.Gamma (lam - 1 / 2 + 1 / 2))
  let F : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ lam * Q.eval (a + c * d * t)
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (lam - 1) *
      ((1 - t ^ 2) * Q.derivative.eval (a + c * d * t))) volume (-1) 1 :=
    hw_int _ ((continuous_const.sub (continuous_pow 2)).continuousOn.mul
      (Q.derivative.continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn)
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (lam - 1) *
      (t * Q.eval (a + c * d * t))) volume (-1) 1 :=
    hw_int _ (continuous_id.continuousOn.mul
      (Q.continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn)
  have hFTC : ∫ t in (-1 : ℝ)..1,
        (c * d * ((1 - t ^ 2) ^ (lam - 1) * ((1 - t ^ 2) * Q.derivative.eval (a + c * d * t))) -
          2 * lam * ((1 - t ^ 2) ^ (lam - 1) * (t * Q.eval (a + c * d * t)))) =
      F 1 - F (-1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) ?_ ?_
      ((hi1.const_mul (c * d)).sub (hi2.const_mul (2 * lam)))
    · dsimp only [F]
      exact ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
        fun _ _ ↦ Or.inr hlam.le).mul
        (Q.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    · intro t ht
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h1t : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t :=
        ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
      have hw_d : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ lam)
          (lam * (1 - t ^ 2) ^ (lam - 1) * (-2 * t)) t :=
        (h1t.rpow_const (p := lam) (Or.inl ht2.ne')).congr_deriv (by ring)
      have hlin_d : HasDerivAt (fun s : ℝ ↦ a + c * d * s) (c * d) t :=
        (((hasDerivAt_id' t).const_mul (c * d)).const_add a).congr_deriv (by ring)
      have hQ_d : HasDerivAt (fun s : ℝ ↦ Q.eval (a + c * d * s))
          (c * d * Q.derivative.eval (a + c * d * t)) t := by
        have hc0 := HasDerivAt.comp t (Q.hasDerivAt (a + c * d * t)) hlin_d
        exact hc0.congr_deriv (by ring)
      have hrpow_split : (1 - t ^ 2) ^ lam = (1 - t ^ 2) ^ (lam - 1) * (1 - t ^ 2) := by
        conv_lhs => rw [show lam = (lam - 1) + 1 by ring, Real.rpow_add ht2, Real.rpow_one]
      refine (hw_d.mul hQ_d).congr_deriv ?_
      rw [hrpow_split]; ring
  have hF0 : F 1 - F (-1) = 0 := by simp [F, Real.zero_rpow hlam.ne']
  rw [hF0, intervalIntegral.integral_sub (hi1.const_mul (c * d)) (hi2.const_mul (2 * lam)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sub_eq_zero] at hFTC
  linear_combination κ * hFTC

private lemma hasDerivAt_integral_poly_shift {lam : ℝ} (hlam : 0 < lam) (y sy : ℝ)
    (Q : Polynomial ℝ) (g : ℝ → ℝ → ℝ) (g' : ℝ → ℝ → ℝ)
    (hg_cont : ∀ w ∈ Ioo (-1 : ℝ) 1, Continuous (g w))
    (hg'_cont : ∀ w ∈ Ioo (-1 : ℝ) 1, Continuous (g' w))
    {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1)
    (hg_deriv : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ w ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun z ↦ g z t) (g' w t) w)
    (Cg Cg' : ℝ)
    (hg_le : ∀ w ∈ Metric.ball u ((1 - |u|) / 2), ∀ t ∈ Icc (-1 : ℝ) 1, |g w t| ≤ Cg)
    (hg'_le : ∀ w ∈ Metric.ball u ((1 - |u|) / 2), ∀ t ∈ Icc (-1 : ℝ) 1, |g' w t| ≤ Cg') :
    HasDerivAt
      (fun w : ℝ ↦ ∫ t, Q.eval (w * y + t * Real.sqrt (1 - w ^ 2) * sy) * g w t
        ∂ultrasphericalMeasure (lam - 1 / 2))
      (∫ t, (Q.derivative.eval (u * y + t * Real.sqrt (1 - u ^ 2) * sy) *
          (y - t * u * sy / Real.sqrt (1 - u ^ 2)) * g u t +
        Q.eval (u * y + t * Real.sqrt (1 - u ^ 2) * sy) * g' u t)
        ∂ultrasphericalMeasure (lam - 1 / 2)) u := by
  have hμ : -1 / 2 < lam - 1 / 2 := by linarith
  have hprob : IsProbabilityMeasure (ultrasphericalMeasure (lam - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure hμ
  set δ : ℝ := (1 - |u|) / 2 with hδ_def
  have hu_abs : |u| < 1 := abs_lt.mpr hu
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  set r : ℝ := (1 + |u|) / 2 with hr_def
  have hr_pos : 0 < r := by rw [hr_def]; positivity
  have hr_lt : r < 1 := by rw [hr_def]; linarith
  have hsr_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hball : ∀ w ∈ Metric.ball u δ, w ∈ Ioo (-1 : ℝ) 1 ∧ |w| ≤ r := fun w hw ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hw
    have := abs_sub_abs_le_abs_sub w u
    have hwr : |w| ≤ r := by rw [hr_def, hδ_def] at *; linarith [le_abs_self (w - u)]
    exact ⟨abs_lt.mp (hwr.trans_lt hr_lt), hwr⟩
  have hsw_ge : ∀ w ∈ Metric.ball u δ, Real.sqrt (1 - r ^ 2) ≤ Real.sqrt (1 - w ^ 2) :=
    fun w hw ↦ Real.sqrt_le_sqrt (by have := (hball w hw).2; nlinarith [sq_abs w, abs_nonneg w])
  set B : ℝ := |y| + |sy| + 1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨CQ, hCQ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Q.continuous.continuousOn (s := Icc (-B) B))
  obtain ⟨CQ', hCQ'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Q.derivative.continuous.continuousOn (s := Icc (-B) B))
  have hCQ_nn : 0 ≤ CQ := (norm_nonneg _).trans (hCQ 0 ⟨by linarith, by linarith⟩)
  have hCQ'_nn : 0 ≤ CQ' := (norm_nonneg _).trans (hCQ' 0 ⟨by linarith, by linarith⟩)
  have hae_Icc : ∀ᵐ t ∂ultrasphericalMeasure (lam - 1 / 2), t ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc (lam - 1 / 2)
  let F : ℝ → ℝ → ℝ := fun w t ↦ Q.eval (w * y + t * Real.sqrt (1 - w ^ 2) * sy) * g w t
  let F' : ℝ → ℝ → ℝ := fun w t ↦
    Q.derivative.eval (w * y + t * Real.sqrt (1 - w ^ 2) * sy) *
      (y - t * w * sy / Real.sqrt (1 - w ^ 2)) * g w t +
    Q.eval (w * y + t * Real.sqrt (1 - w ^ 2) * sy) * g' w t
  have hnhds : Metric.ball u δ ∈ 𝓝 u := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  have hF_meas : ∀ᶠ w in 𝓝 u, AEStronglyMeasurable (F w)
      (ultrasphericalMeasure (lam - 1 / 2)) := by
    filter_upwards [hnhds] with w hw
    exact ((Q.continuous.comp (continuous_const.add
      ((continuous_id.mul continuous_const).mul continuous_const))).mul
      (hg_cont w (hball w hw).1)).aestronglyMeasurable
  have hF_int : Integrable (F u) (ultrasphericalMeasure (lam - 1 / 2)) :=
    integrable_ultrasphericalMeasure_of_continuousOn hμ
      (((Q.continuous.comp (continuous_const.add
        ((continuous_id.mul continuous_const).mul continuous_const))).mul
        (hg_cont u hu))).continuousOn
  have hF'_meas : AEStronglyMeasurable (F' u) (ultrasphericalMeasure (lam - 1 / 2)) :=
    ((((Q.derivative.continuous.comp (continuous_const.add
      ((continuous_id.mul continuous_const).mul continuous_const))).mul
      (continuous_const.sub (((continuous_id.mul continuous_const).mul
        continuous_const).div_const _))).mul (hg_cont u hu)).add
      ((Q.continuous.comp (continuous_const.add
        ((continuous_id.mul continuous_const).mul continuous_const))).mul
        (hg'_cont u hu))).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun _ : ℝ ↦ CQ' * (|y| + |sy| / Real.sqrt (1 - r ^ 2)) * Cg + CQ * Cg')
    hnhds hF_meas hF_int hF'_meas ?_ (integrable_const _) ?_).2
  · filter_upwards [hae_Icc] with t ht w hw
    dsimp only [F']
    have hwr := (hball w hw).2
    have hsw_le : Real.sqrt (1 - w ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg w])
    have harg : w * y + t * Real.sqrt (1 - w ^ 2) * sy ∈ Icc (-B) B := by
      have h1 : |w * y| ≤ |y| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg y) (hwr.trans hr_lt.le)
      have h2 : |t * Real.sqrt (1 - w ^ 2) * sy| ≤ |sy| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hts : |t| * Real.sqrt (1 - w ^ 2) ≤ 1 * 1 :=
          mul_le_mul (abs_le.mpr ht) hsw_le (Real.sqrt_nonneg _) zero_le_one
        rw [one_mul] at hts
        exact mul_le_of_le_one_left (abs_nonneg sy) hts
      have hs := (abs_add_le (w * y) (t * Real.sqrt (1 - w ^ 2) * sy)).trans (add_le_add h1 h2)
      dsimp only [B]; exact ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩
    have hsw_pos : 0 < Real.sqrt (1 - w ^ 2) := lt_of_lt_of_le hsr_pos (hsw_ge w hw)
    have hfac : |y - t * w * sy / Real.sqrt (1 - w ^ 2)| ≤
        |y| + |sy| / Real.sqrt (1 - r ^ 2) := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hsw_pos]
      have htw : |t| * |w| ≤ 1 := by
        simpa using mul_le_mul (abs_le.mpr ht) (hwr.trans hr_lt.le) (abs_nonneg w) zero_le_one
      calc |t| * |w| * |sy| / Real.sqrt (1 - w ^ 2)
          ≤ 1 * |sy| / Real.sqrt (1 - w ^ 2) := by gcongr
        _ = |sy| / Real.sqrt (1 - w ^ 2) := by rw [one_mul]
        _ ≤ |sy| / Real.sqrt (1 - r ^ 2) :=
          div_le_div_of_nonneg_left (abs_nonneg sy) hsr_pos (hsw_ge w hw)
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul]
      exact mul_le_mul
        (mul_le_mul (by simpa only [Real.norm_eq_abs] using hCQ' _ harg) hfac (abs_nonneg _)
          hCQ'_nn)
        (hg_le w hw t ht) (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hCQ _ harg)
        (hg'_le w hw t ht) (abs_nonneg _) hCQ_nn
  · filter_upwards [hae_Icc] with t ht w hw
    have hw_Ioo := (hball w hw).1
    have hw1 : 0 < 1 - w ^ 2 := by nlinarith [hw_Ioo.1, hw_Ioo.2]
    have h1w : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-2 * w) w :=
      ((hasDerivAt_pow 2 w).const_sub 1).congr_deriv (by ring)
    have hsw_d : HasDerivAt (fun z : ℝ ↦ Real.sqrt (1 - z ^ 2)) (-w / Real.sqrt (1 - w ^ 2)) w := by
      have hs0 := h1w.sqrt hw1.ne'
      exact hs0.congr_deriv (by field_simp [(Real.sqrt_pos.mpr hw1).ne'])
    have hlin_w : HasDerivAt (fun z : ℝ ↦ z * y) y w :=
      ((hasDerivAt_id' w).mul_const y).congr_deriv (by ring)
    have hmul_w : HasDerivAt (fun z : ℝ ↦ t * Real.sqrt (1 - z ^ 2) * sy)
        (-t * w * sy / Real.sqrt (1 - w ^ 2)) w :=
      ((hsw_d.const_mul t).mul_const sy).congr_deriv (by ring)
    have harg_d : HasDerivAt (fun z : ℝ ↦ z * y + t * Real.sqrt (1 - z ^ 2) * sy)
        (y - t * w * sy / Real.sqrt (1 - w ^ 2)) w :=
      (hlin_w.add hmul_w).congr_deriv (by ring)
    have hQ_d : HasDerivAt (fun z : ℝ ↦ Q.eval (z * y + t * Real.sqrt (1 - z ^ 2) * sy))
        (Q.derivative.eval (w * y + t * Real.sqrt (1 - w ^ 2) * sy) *
          (y - t * w * sy / Real.sqrt (1 - w ^ 2))) w := by
      have hc0 := HasDerivAt.comp w (Q.hasDerivAt _) harg_d
      exact hc0.congr_deriv (by ring)
    exact hQ_d.mul (hg_deriv t ht w hw_Ioo)

private lemma ultrasphericalW_bivar_poly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (y : ℝ) :
    ∃ R : Polynomial ℝ, R.natDegree ≤ n ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        R.eval x = ∫ t, (ultrasphericalW lam n).eval
          (x * y + t * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2))
          ∂ultrasphericalMeasure (lam - 1 / 2) := by
  have hμ : -1 / 2 < lam - 1 / 2 := by linarith
  set sy := Real.sqrt (1 - y ^ 2)
  set P := ultrasphericalW lam n
  let term : ℕ → ℕ → Polynomial ℝ := fun k j ↦
    Polynomial.C (P.coeff k * (k.choose (2 * j) : ℝ) * (sy ^ (2 * j)) *
      ∫ t, t ^ (2 * j) ∂ultrasphericalMeasure (lam - 1 / 2)) *
      (Polynomial.C y * Polynomial.X) ^ (k - 2 * j) * (1 - Polynomial.X ^ 2) ^ j
  let R : Polynomial ℝ := ∑ k ∈ range (n + 1), ∑ j ∈ range (k / 2 + 1), term k j
  refine ⟨R, ?_, ?_⟩
  · refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    have h2jk : 2 * j ≤ k := by have := Finset.mem_range.mp hj; omega
    dsimp only [term]
    have hd1 : (Polynomial.C y * Polynomial.X).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by simp)
    have hd2 : (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (by simp)
    have hp1 : ((Polynomial.C y * Polynomial.X) ^ (k - 2 * j)).natDegree ≤ k - 2 * j :=
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd1)).trans (by omega)
    have hp2 : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ j).natDegree ≤ 2 * j :=
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd2)).trans (by omega)
    have hp1c : (Polynomial.C (P.coeff k * (k.choose (2 * j) : ℝ) * sy ^ (2 * j) *
        ∫ t, t ^ (2 * j) ∂ultrasphericalMeasure (lam - 1 / 2)) *
        (Polynomial.C y * Polynomial.X) ^ (k - 2 * j)).natDegree ≤ k - 2 * j :=
      (natDegree_C_mul_le _ _).trans hp1
    exact natDegree_mul_le.trans ((add_le_add hp1c hp2).trans (by omega))
  · intro x hx
    set sx := Real.sqrt (1 - x ^ 2)
    have hsx2 : sx ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
    have hodd_int : ∀ m : ℕ, Odd m →
        ∫ t, t ^ m ∂ultrasphericalMeasure (lam - 1 / 2) = 0 := by
      rintro m ⟨q, rfl⟩
      rw [integral_ultrasphericalMeasure_eq_intervalIntegral hμ]
      let f : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (lam - 1 / 2 - 1 / 2) * t ^ (2 * q + 1)
      have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
      have hn : ∫ t in (-1 : ℝ)..1, f (-t) = -(∫ t in (-1 : ℝ)..1, f t) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ ↦ by
          dsimp only [f]; rw [neg_sq, Odd.neg_pow ⟨q, rfl⟩, mul_neg]
      rw [neg_neg, hn] at hc
      have h0 : ∫ t in (-1 : ℝ)..1, f t = 0 := by linarith
      dsimp only [f] at h0; rw [h0, mul_zero]
    have hsum_int : ∀ (N : ℕ) (F : ℕ → ℝ → ℝ),
        (∀ m ∈ range N, Integrable (F m) (ultrasphericalMeasure (lam - 1 / 2))) →
        (Integrable (fun t ↦ ∑ m ∈ range N, F m t) (ultrasphericalMeasure (lam - 1 / 2)) ∧
          ∫ t, (∑ m ∈ range N, F m t) ∂ultrasphericalMeasure (lam - 1 / 2) =
            ∑ m ∈ range N, ∫ t, F m t ∂ultrasphericalMeasure (lam - 1 / 2)) := by
      intro N F hF
      induction N with
      | zero => simp
      | succ M ih =>
        have hM : ∀ m ∈ range M, Integrable (F m) (ultrasphericalMeasure (lam - 1 / 2)) :=
          fun m hm ↦ hF m (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)))
        obtain ⟨hiM, heqM⟩ := ih hM
        have hi_last := hF M (Finset.mem_range.mpr (Nat.lt_succ_self M))
        simp_rw [Finset.sum_range_succ]
        exact ⟨hiM.add hi_last, by rw [integral_add hiM hi_last, heqM]⟩
    have hpow_int : ∀ k : ℕ,
        ∫ t, (x * y + t * sx * sy) ^ k ∂ultrasphericalMeasure (lam - 1 / 2) =
        ∑ j ∈ range (k / 2 + 1),
          (k.choose (2 * j) : ℝ) * sy ^ (2 * j) *
            (∫ t, t ^ (2 * j) ∂ultrasphericalMeasure (lam - 1 / 2)) *
            (y * x) ^ (k - 2 * j) * (1 - x ^ 2) ^ j := fun k ↦ by
      have hexp : (fun t : ℝ ↦ (x * y + t * sx * sy) ^ k) =
          fun t ↦ ∑ m ∈ range (k + 1),
            ((k.choose m : ℝ) * (x * y) ^ (k - m) * (sx * sy) ^ m) * t ^ m := by
        ext t
        rw [add_comm (x * y), add_pow]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show t * sx * sy = t * (sx * sy) by ring, mul_pow]; ring
      rw [hexp, (hsum_int (k + 1) _ fun m _ ↦
        (integrable_ultrasphericalMeasure_of_continuousOn hμ
          (continuous_pow m).continuousOn).const_mul _).2]
      simp_rw [integral_const_mul]
      rw [← Finset.sum_filter_add_sum_filter_not (range (k + 1)) Even,
        Finset.sum_eq_zero (s := (range (k + 1)).filter (fun m ↦ ¬Even m)) fun m hm ↦ by
          rw [hodd_int m (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hm).2), mul_zero],
        add_zero]
      refine Finset.sum_nbij' (fun m ↦ m / 2) (fun j ↦ 2 * j) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        have hm1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        exact Finset.mem_range.mpr (by omega)
      · intro j hj
        have hj1 := Finset.mem_range.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, by omega⟩⟩
      · intro m hm; rcases (Finset.mem_filter.mp hm).2 with ⟨j, rfl⟩; omega
      · intro j _; omega
      · intro m hm
        rcases (Finset.mem_filter.mp hm).2 with ⟨j, rfl⟩
        rw [show j + j = 2 * j by omega, Nat.mul_div_cancel_left j (by omega : 0 < 2),
          mul_pow sx sy (2 * j), pow_mul sx 2 j, hsx2]
        ring
    have hP_sum : (fun t : ℝ ↦ P.eval (x * y + t * sx * sy)) =
        fun t ↦ ∑ k ∈ range (n + 1), P.coeff k * (x * y + t * sx * sy) ^ k := by
      ext t
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_ultrasphericalW_le lam n))]
    rw [hP_sum, (hsum_int (n + 1) (fun k t ↦ P.coeff k * (x * y + t * sx * sy) ^ k) fun k _ ↦
      (integrable_ultrasphericalMeasure_of_continuousOn hμ
        ((continuous_const.add ((continuous_id.mul continuous_const).mul
          continuous_const)).pow k).continuousOn).const_mul _).2]
    dsimp only [R, term]
    simp only [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, hpow_int k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_C, eval_X]
    ring

/-- **Gegenbauer's multiplication theorem**: for $0 < \lambda$, $n \in \mathbb{N}$, and
$x, y \in [-1, 1]$,
$W_n^\lambda(x) W_n^\lambda(y) =
\int W_n^\lambda(x y + t\sqrt{1 - x^2}\sqrt{1 - y^2})\,G_{\lambda - 1/2}(\mathrm{d}t)$. -/
theorem ultrasphericalW_mul_eq_integral {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (ultrasphericalW lam n).eval x * (ultrasphericalW lam n).eval y =
      ∫ t, (ultrasphericalW lam n).eval
        (x * y + t * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2))
        ∂ultrasphericalMeasure (lam - 1 / 2) := by
  have hμ : -1 / 2 < lam - 1 / 2 := by linarith
  have hprob : IsProbabilityMeasure (ultrasphericalMeasure (lam - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure hμ
  obtain ⟨R, hR_deg, hR_eval⟩ := ultrasphericalW_bivar_poly hlam n y
  set P := ultrasphericalW lam n
  set sy := Real.sqrt (1 - y ^ 2)
  have hsy2 : sy ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.1, hy.2])
  have hdiff : ∀ u ∈ Ioo (-1 : ℝ) 1,
      ((1 - Polynomial.X ^ 2) * R.derivative.derivative -
        Polynomial.C (2 * lam + 1) * Polynomial.X * R.derivative +
        Polynomial.C ((n : ℝ) * ((n : ℝ) + 2 * lam)) * R).eval u = 0 := by
    intro u hu
    set su := Real.sqrt (1 - u ^ 2) with hsu_def
    have hsu_pos : 0 < su := Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2])
    have hsu2 : su ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith [hu.1, hu.2])
    have hd1 : ∀ v ∈ Ioo (-1 : ℝ) 1,
        R.derivative.eval v =
          ∫ t, P.derivative.eval (v * y + t * Real.sqrt (1 - v ^ 2) * sy) *
            (y - t * v * sy / Real.sqrt (1 - v ^ 2))
            ∂ultrasphericalMeasure (lam - 1 / 2) := by
      intro v hv
      have hdom := hasDerivAt_integral_poly_shift hlam y sy P (fun _ _ ↦ 1) (fun _ _ ↦ 0)
        (fun _ _ ↦ continuous_const) (fun _ _ ↦ continuous_const) hv
        (fun _ _ w _ ↦ hasDerivAt_const w 1) 1 0
        (fun _ _ _ _ ↦ by norm_num) (fun _ _ _ _ ↦ by norm_num)
      have hev : (fun w : ℝ ↦ R.eval w) =ᶠ[𝓝 v]
          fun w ↦ ∫ t, P.eval (w * y + t * Real.sqrt (1 - w ^ 2) * sy) * 1
            ∂ultrasphericalMeasure (lam - 1 / 2) := by
        filter_upwards [isOpen_Ioo.mem_nhds hv] with w hw
        simpa only [mul_one] using hR_eval w (Ioo_subset_Icc_self hw)
      simpa only [mul_one, mul_zero, add_zero] using
        ((R.hasDerivAt v).congr_of_eventuallyEq hev.symm).unique hdom
    set r : ℝ := (1 + |u|) / 2 with hr_def
    have hu_abs : |u| < 1 := abs_lt.mpr hu
    have hr_pos : 0 < r := by rw [hr_def]; positivity
    have hr_lt : r < 1 := by rw [hr_def]; linarith
    have hsr_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hball_r : ∀ w ∈ Metric.ball u ((1 - |u|) / 2), |w| ≤ r := fun w hw ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hw
      have := abs_sub_abs_le_abs_sub w u
      rw [hr_def]; linarith [le_abs_self (w - u)]
    let g1 : ℝ → ℝ → ℝ := fun w t ↦ y - t * w * sy / Real.sqrt (1 - w ^ 2)
    let g1' : ℝ → ℝ → ℝ := fun w t ↦ -(t * sy / (Real.sqrt (1 - w ^ 2)) ^ 3)
    have hd2_dom := hasDerivAt_integral_poly_shift hlam y sy P.derivative g1 g1'
      (fun w _ ↦ continuous_const.sub
        (((continuous_id.mul continuous_const).mul continuous_const).div_const _))
      (fun w _ ↦ ((continuous_id.mul continuous_const).div_const _).neg) hu
      (fun t _ w hw ↦ by
        have hw1 : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
        have hsw_pos : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr hw1
        have h1w : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-2 * w) w :=
          ((hasDerivAt_pow 2 w).const_sub 1).congr_deriv (by ring)
        have hsw_d : HasDerivAt (fun z : ℝ ↦ Real.sqrt (1 - z ^ 2))
            (-w / Real.sqrt (1 - w ^ 2)) w := by
          have hs0 := h1w.sqrt hw1.ne'
          exact hs0.congr_deriv (by field_simp [hsw_pos.ne'])
        have hnum_d : HasDerivAt (fun z : ℝ ↦ t * z * sy) (t * sy) w :=
          (((hasDerivAt_id' w).const_mul t).mul_const sy).congr_deriv (by ring)
        refine ((hasDerivAt_const w y).sub (hnum_d.div hsw_d hsw_pos.ne')).congr_deriv ?_
        have hsqw : (Real.sqrt (1 - w ^ 2)) ^ 2 = 1 - w ^ 2 := Real.sq_sqrt hw1.le
        dsimp only [g1']; field_simp [hsw_pos.ne']
        linear_combination -t * sy * hsqw)
      (|y| + |sy| / Real.sqrt (1 - r ^ 2)) (|sy| / (Real.sqrt (1 - r ^ 2)) ^ 3)
      (fun w hw t ht ↦ by
        have hwr := hball_r w hw
        have hsw_ge : Real.sqrt (1 - r ^ 2) ≤ Real.sqrt (1 - w ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_abs w, abs_nonneg w])
        have hsw_pos : 0 < Real.sqrt (1 - w ^ 2) := lt_of_lt_of_le hsr_pos hsw_ge
        dsimp only [g1]
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hsw_pos]
        have htw : |t| * |w| ≤ 1 := by
          simpa using mul_le_mul (abs_le.mpr ht) (hwr.trans hr_lt.le) (abs_nonneg w) zero_le_one
        calc |t| * |w| * |sy| / Real.sqrt (1 - w ^ 2)
            ≤ 1 * |sy| / Real.sqrt (1 - w ^ 2) := by gcongr
          _ = |sy| / Real.sqrt (1 - w ^ 2) := by rw [one_mul]
          _ ≤ |sy| / Real.sqrt (1 - r ^ 2) :=
            div_le_div_of_nonneg_left (abs_nonneg sy) hsr_pos hsw_ge)
      (fun w hw t ht ↦ by
        have hwr := hball_r w hw
        have hsw_ge : Real.sqrt (1 - r ^ 2) ≤ Real.sqrt (1 - w ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_abs w, abs_nonneg w])
        have hsw_pos : 0 < Real.sqrt (1 - w ^ 2) := lt_of_lt_of_le hsr_pos hsw_ge
        dsimp only [g1']
        rw [abs_neg, abs_div, abs_mul, abs_pow, abs_of_pos hsw_pos]
        calc |t| * |sy| / (Real.sqrt (1 - w ^ 2)) ^ 3
            ≤ 1 * |sy| / (Real.sqrt (1 - w ^ 2)) ^ 3 := by have := abs_le.mpr ht; gcongr
          _ = |sy| / (Real.sqrt (1 - w ^ 2)) ^ 3 := by rw [one_mul]
          _ ≤ |sy| / (Real.sqrt (1 - r ^ 2)) ^ 3 :=
            div_le_div_of_nonneg_left (abs_nonneg sy) (pow_pos hsr_pos 3)
              (pow_le_pow_left₀ hsr_pos.le hsw_ge 3))
    have hev1 : (fun w : ℝ ↦ R.derivative.eval w) =ᶠ[𝓝 u]
        fun w ↦ ∫ t, P.derivative.eval (w * y + t * Real.sqrt (1 - w ^ 2) * sy) * g1 w t
          ∂ultrasphericalMeasure (lam - 1 / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
      exact hd1 w hw
    have hR'' := ((R.derivative.hasDerivAt u).congr_of_eventuallyEq hev1.symm).unique hd2_dom
    have hRu := hR_eval u (Ioo_subset_Icc_self hu)
    have hR'u := hd1 u hu
    rw [← hsu_def] at hR'' hR'u hRu
    have hibp := ibp_ultrasphericalMeasure_poly hlam (u * y) su sy P.derivative
    have hi_G2 : Integrable (fun t ↦ P.derivative.derivative.eval (u * y + t * su * sy) *
        (y - t * u * sy / su) * g1 u t + P.derivative.eval (u * y + t * su * sy) * g1' u t)
        (ultrasphericalMeasure (lam - 1 / 2)) :=
      integrable_ultrasphericalMeasure_of_continuousOn hμ
        (((((P.derivative.derivative.continuous.comp (continuous_const.add
          ((continuous_id.mul continuous_const).mul continuous_const))).mul
          (continuous_const.sub (((continuous_id.mul continuous_const).mul
            continuous_const).div_const _))).mul
          (continuous_const.sub (((continuous_id.mul continuous_const).mul
            continuous_const).div_const _))).add
          ((P.derivative.continuous.comp (continuous_const.add
            ((continuous_id.mul continuous_const).mul continuous_const))).mul
            (((continuous_id.mul continuous_const).div_const _).neg)))).continuousOn
    have hi_R' : Integrable
        (fun t ↦ P.derivative.eval (u * y + t * su * sy) * (y - t * u * sy / su))
        (ultrasphericalMeasure (lam - 1 / 2)) :=
      integrable_ultrasphericalMeasure_of_continuousOn hμ
        (((P.derivative.continuous.comp (continuous_const.add
          ((continuous_id.mul continuous_const).mul continuous_const))).mul
          (continuous_const.sub (((continuous_id.mul continuous_const).mul
            continuous_const).div_const _)))).continuousOn
    have hi_R : Integrable (fun t ↦ P.eval (u * y + t * su * sy))
        (ultrasphericalMeasure (lam - 1 / 2)) :=
      integrable_ultrasphericalMeasure_of_continuousOn hμ
        (P.continuous.comp (continuous_const.add
          ((continuous_id.mul continuous_const).mul continuous_const))).continuousOn
    have hi_ibp1 : Integrable
        (fun t ↦ (1 - t ^ 2) * P.derivative.derivative.eval (u * y + su * sy * t))
        (ultrasphericalMeasure (lam - 1 / 2)) :=
      integrable_ultrasphericalMeasure_of_continuousOn hμ
        (((continuous_const.sub (continuous_pow 2)).mul
          (P.derivative.derivative.continuous.comp (continuous_const.add
            (continuous_const.mul continuous_id))))).continuousOn
    have hi_ibp2 : Integrable
        (fun t ↦ t * P.derivative.eval (u * y + su * sy * t))
        (ultrasphericalMeasure (lam - 1 / 2)) :=
      integrable_ultrasphericalMeasure_of_continuousOn hμ
        ((continuous_id.mul (P.derivative.continuous.comp (continuous_const.add
          (continuous_const.mul continuous_id))))).continuousOn
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_C, eval_X]
    rw [hR'', hR'u, hRu,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    have hsub_int := integral_sub (hi_G2.const_mul (1 - u ^ 2))
      (hi_R'.const_mul ((2 * lam + 1) * u))
    have hadd_int := integral_add
      ((hi_G2.const_mul (1 - u ^ 2)).sub (hi_R'.const_mul ((2 * lam + 1) * u)))
      (hi_R.const_mul ((n : ℝ) * ((n : ℝ) + 2 * lam)))
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub_int hadd_int
    rw [← hsub_int, ← hadd_int]
    have hzero_ibp : ∫ t, (su * sy * ((1 - t ^ 2) *
          P.derivative.derivative.eval (u * y + su * sy * t)) -
        2 * lam * (t * P.derivative.eval (u * y + su * sy * t)))
        ∂ultrasphericalMeasure (lam - 1 / 2) = 0 := by
      rw [integral_sub (hi_ibp1.const_mul _) (hi_ibp2.const_mul _),
        integral_const_mul, integral_const_mul, hibp, sub_self]
    have hcomb_eq : ∫ t, ((1 - u ^ 2) * (P.derivative.derivative.eval (u * y + t * su * sy) *
          (y - t * u * sy / su) * g1 u t + P.derivative.eval (u * y + t * su * sy) * g1' u t) -
          (2 * lam + 1) * u * (P.derivative.eval (u * y + t * su * sy) *
            (y - t * u * sy / su)) +
          (n : ℝ) * ((n : ℝ) + 2 * lam) * P.eval (u * y + t * su * sy))
        ∂ultrasphericalMeasure (lam - 1 / 2) =
      ∫ t, (-(sy / su) * (su * sy * ((1 - t ^ 2) *
          P.derivative.derivative.eval (u * y + su * sy * t)) -
        2 * lam * (t * P.derivative.eval (u * y + su * sy * t))))
        ∂ultrasphericalMeasure (lam - 1 / 2) := by
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [g1, g1']
      rw [← hsu_def]
      set z := u * y + t * su * sy with hz_def
      have hz_eq : u * y + su * sy * t = z := by rw [hz_def]; ring
      have hode_z := congrArg (Polynomial.eval z) (ultrasphericalW_ode lam n)
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_C, eval_X,
        eval_zero] at hode_z
      change (1 - u ^ 2) * (P.derivative.derivative.eval z * (y - t * u * sy / su) *
          (y - t * u * sy / su) + P.derivative.eval z * -(t * sy / su ^ 3)) -
        (2 * lam + 1) * u * (P.derivative.eval z * (y - t * u * sy / su)) +
        (n : ℝ) * ((n : ℝ) + 2 * lam) * P.eval z =
        -(sy / su) * (su * sy * ((1 - t ^ 2) * P.derivative.derivative.eval (u * y + su * sy * t)) -
          2 * lam * (t * P.derivative.eval (u * y + su * sy * t)))
      rw [hz_eq]
      have hsu_ne : su ≠ 0 := hsu_pos.ne'
      have hu2 : 1 - u ^ 2 = su ^ 2 := hsu2.symm
      have hy2 : 1 - y ^ 2 = sy ^ 2 := hsy2.symm
      have hz_sq : 1 - z ^ 2 = (su * y - t * u * sy) ^ 2 + sy ^ 2 * (1 - t ^ 2) := by
        rw [hz_def]
        linear_combination (y ^ 2 + t ^ 2 * sy ^ 2) * hu2 + hy2
      have hz_lin : su * z = u * (su * y - t * u * sy) + t * sy := by
        rw [hz_def]
        linear_combination -t * sy * hu2
      rw [hu2]
      field_simp [hsu_ne]
      linear_combination su * hode_z - su * P.derivative.derivative.eval z * hz_sq +
        (2 * lam + 1) * P.derivative.eval z * hz_lin
    rw [hcomb_eq, integral_const_mul, hzero_ibp, mul_zero]
  have hode_poly : (1 - Polynomial.X ^ 2) * R.derivative.derivative +
      (Polynomial.C ((lam - 2⁻¹) - (lam - 2⁻¹)) -
        Polynomial.C ((lam - 2⁻¹) + (lam - 2⁻¹) + 2) * Polynomial.X) * R.derivative +
      Polynomial.C ((n : ℝ) * ((n : ℝ) + (lam - 2⁻¹) + (lam - 2⁻¹) + 1)) * R = 0 := by
    set Dpoly := (1 - Polynomial.X ^ 2) * R.derivative.derivative -
      Polynomial.C (2 * lam + 1) * Polynomial.X * R.derivative +
      Polynomial.C ((n : ℝ) * ((n : ℝ) + 2 * lam)) * R
    have hD0 : Dpoly = 0 := by
      by_contra hne
      have hfin : (Ioo (-1 : ℝ) 1).Finite := by
        refine (Dpoly.roots.toFinset.finite_toSet).subset fun u hu ↦ ?_
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
        exact hdiff u hu
      exact (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)) hfin
    rw [sub_self, map_zero, zero_sub,
      show (lam - 2⁻¹) + (lam - 2⁻¹) + 2 = 2 * lam + 1 by ring,
      show (n : ℝ) + (lam - 2⁻¹) + (lam - 2⁻¹) + 1 = (n : ℝ) + 2 * lam by ring]
    linear_combination hD0
  have hreg : ∀ k < n, (k : ℝ) + (n : ℝ) + (lam - 2⁻¹) + (lam - 2⁻¹) + 1 ≠ 0 := fun k _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have huniq := Polynomial.eq_C_mul_jacobiPoly_of_ode (lam - 2⁻¹) (lam - 2⁻¹) n hreg hR_deg
    hode_poly
  have hR1 : R.eval 1 = P.eval y := by
    rw [hR_eval 1 ⟨by norm_num, le_rfl⟩]
    simp only [one_pow, sub_self, Real.sqrt_zero, mul_zero, zero_mul, add_zero, one_mul,
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hev1 := congrArg (Polynomial.eval (1 : ℝ)) huniq
  rw [hR1, eval_mul, eval_C] at hev1
  have hJ1_pos : 0 < (Polynomial.jacobiPoly ℝ (lam - 2⁻¹) (lam - 2⁻¹) n).eval 1 := by
    simpa [Polynomial.ultrasphericalPoly_def] using
      Polynomial.eval_one_ultrasphericalPoly_pos (by linarith : -1 / 2 < lam) n
  have hc_val : R.coeff n / (Polynomial.jacobiPoly ℝ (lam - 2⁻¹) (lam - 2⁻¹) n).coeff n =
      P.eval y * ((Polynomial.ultrasphericalPoly ℝ lam n).eval 1)⁻¹ := by
    rw [Polynomial.ultrasphericalPoly_def, eq_mul_inv_iff_mul_eq₀ hJ1_pos.ne']
    exact hev1.symm
  have hR_eq : R = Polynomial.C (P.eval y) * P := by
    rw [hc_val] at huniq
    rw [huniq, ← Polynomial.ultrasphericalPoly_def, map_mul, mul_assoc, ← ultrasphericalW_def]
  rw [← hR_eval x hx, hR_eq, eval_mul, eval_C, mul_comm]

/-! ### 2. Feldheim–Vilenkin integral representation -/

/-- The Feldheim–Vilenkin radial quadratic form $x^2 - x^2 u^2 + u^2$. -/
def feldheimQuad (x u : ℝ) : ℝ :=
  x ^ 2 - x ^ 2 * u ^ 2 + u ^ 2

/-- Definitional expansion of `feldheimQuad`. -/
theorem feldheimQuad_def (x u : ℝ) :
    feldheimQuad x u = x ^ 2 - x ^ 2 * u ^ 2 + u ^ 2 := rfl

/-- Equivalent sum-of-squares decomposition $x^2 - x^2 u^2 + u^2 = x^2 + (1 - x^2) u^2$. -/
theorem feldheimQuad_eq (x u : ℝ) :
    feldheimQuad x u = x ^ 2 + (1 - x ^ 2) * u ^ 2 := by
  rw [feldheimQuad_def]; ring

/-- On $[-1, 1] \times [0, 1]$, `feldheimQuad x u` lies in $[0, 1]$. -/
theorem feldheimQuad_mem_Icc {x u : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    feldheimQuad x u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [feldheimQuad_eq]
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hu1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  exact ⟨by nlinarith, by nlinarith⟩

/-- On $[-1, 1] \times (0, 1)$, `feldheimQuad x u` is strictly positive. -/
theorem feldheimQuad_pos {x u : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < feldheimQuad x u := by
  rw [feldheimQuad_eq]
  have hx1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu.1
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using hu2
  · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    nlinarith

/-- On $[-1, 1] \times (0, 1)$, the rescaled coordinate $x / \sqrt{x^2 - x^2 u^2 + u^2}$ lies
in $[-1, 1]$. -/
theorem div_sqrt_feldheimQuad_mem_Icc {x u : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    x / Real.sqrt (feldheimQuad x u) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpos := feldheimQuad_pos hx hu
  have hsq : x ^ 2 ≤ feldheimQuad x u := by
    rw [feldheimQuad_eq]
    have hx1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    nlinarith [sq_nonneg u]
  have hle : |x| ≤ Real.sqrt (feldheimQuad x u) := by
    have : |x| ≤ Real.sqrt (x ^ 2) := by rw [Real.sqrt_sq_eq_abs]
    exact this.trans (Real.sqrt_le_sqrt hsq)
  rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos)]
  exact div_le_one_of_le₀ hle (Real.sqrt_nonneg _)

/-- The Feldheim–Vilenkin integrand
$(x^2 - x^2 u^2 + u^2)^{n/2} W_n^\nu\bigl(x / \sqrt{x^2 - x^2 u^2 + u^2}\bigr)$, extended at
the removable point $(x, u) = (0, 0)$ by $1$ for $n = 0$ and $0$ for $n > 0$. -/
def feldheimIntegrand (ν : ℝ) (n : ℕ) (x u : ℝ) : ℝ :=
  (feldheimQuad x u) ^ ((n : ℝ) / 2) *
    (if feldheimQuad x u = 0 then (if n = 0 then 1 else 0)
     else (ultrasphericalW ν n).eval (x / Real.sqrt (feldheimQuad x u)))

/-- Definitional expansion of `feldheimIntegrand`. -/
theorem feldheimIntegrand_def (ν : ℝ) (n : ℕ) (x u : ℝ) :
    feldheimIntegrand ν n x u =
      (feldheimQuad x u) ^ ((n : ℝ) / 2) *
        (if feldheimQuad x u = 0 then (if n = 0 then 1 else 0)
         else (ultrasphericalW ν n).eval (x / Real.sqrt (feldheimQuad x u))) := rfl

/-- When $u \in (0, 1)$ and $x \in [-1, 1]$, `feldheimIntegrand ν n x u` simplifies without
the removable-singularity branch. -/
theorem feldheimIntegrand_of_mem_Ioo {ν : ℝ} (n : ℕ) {x u : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    feldheimIntegrand ν n x u =
      (feldheimQuad x u) ^ ((n : ℝ) / 2) *
        (ultrasphericalW ν n).eval (x / Real.sqrt (feldheimQuad x u)) := by
  rw [feldheimIntegrand_def, ite_eq_right (feldheimQuad_pos hx hu).ne']

/-- Uniform bound $|`feldheimIntegrand ν n x u`| \le (x^2 - x^2 u^2 + u^2)^{n/2} \le 1$ on
$[-1, 1] \times (0, 1)$ for $0 < \nu$. -/
theorem abs_feldheimIntegrand_le {ν : ℝ} (hν : 0 < ν) (n : ℕ) {x u : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    |feldheimIntegrand ν n x u| ≤ (feldheimQuad x u) ^ ((n : ℝ) / 2) := by
  rw [feldheimIntegrand_of_mem_Ioo n hx hu, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (feldheimQuad_pos hx hu).le _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (feldheimQuad_pos hx hu).le _)
    (abs_eval_ultrasphericalW_le_one hν.le n (div_sqrt_feldheimQuad_mem_Icc hx hu))

private lemma sqrt_feldheimQuad_mul_sqrt_one_sub_sq {x u : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sqrt (feldheimQuad x u) * Real.sqrt (1 - (x / Real.sqrt (feldheimQuad x u)) ^ 2) =
      u * Real.sqrt (1 - x ^ 2) := by
  have hS_pos : 0 < Real.sqrt (feldheimQuad x u) := Real.sqrt_pos.mpr (feldheimQuad_pos hx hu)
  have hS2 : Real.sqrt (feldheimQuad x u) ^ 2 = feldheimQuad x u :=
    Real.sq_sqrt (feldheimQuad_pos hx hu).le
  have hz := div_sqrt_feldheimQuad_mem_Icc hx hu
  have h1z : Real.sqrt (feldheimQuad x u) ^ 2 * (1 - (x / Real.sqrt (feldheimQuad x u)) ^ 2) =
      u ^ 2 * (1 - x ^ 2) := by
    rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hS_pos.ne'), hS2,
      feldheimQuad_eq]
    ring
  have hz1 : 0 ≤ 1 - (x / Real.sqrt (feldheimQuad x u)) ^ 2 := by nlinarith [hz.1, hz.2]
  have hx1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hLHS_sq : (Real.sqrt (feldheimQuad x u) *
        Real.sqrt (1 - (x / Real.sqrt (feldheimQuad x u)) ^ 2)) ^ 2 =
      (u * Real.sqrt (1 - x ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hz1, Real.sq_sqrt hx1, h1z]
  have hL0 : 0 ≤ Real.sqrt (feldheimQuad x u) *
      Real.sqrt (1 - (x / Real.sqrt (feldheimQuad x u)) ^ 2) :=
    mul_nonneg hS_pos.le (Real.sqrt_nonneg _)
  have hR0 : 0 ≤ u * Real.sqrt (1 - x ^ 2) := mul_nonneg hu.1.le (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (Real.sqrt (feldheimQuad x u) *
    Real.sqrt (1 - (x / Real.sqrt (feldheimQuad x u)) ^ 2) - u * Real.sqrt (1 - x ^ 2))]

private lemma integral_laplace_ultrasphericalW {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (((ultrasphericalW lam n).eval x : ℝ) : ℂ) =
      ∫ t, ((x : ℂ) + Complex.I * (t : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ n
        ∂ultrasphericalMeasure (lam - 1 / 2) := by
  have hμ : -1 / 2 < lam - 1 / 2 := by linarith
  have hlap := Polynomial.eval_gegenbauerPoly_div_eval_one_eq_laplace_integral hlam n hx
  rw [← eval_ultrasphericalW_eq_div_gegenbauerPoly hlam n x] at hlap
  have hmeas : Measurable (ultrasphericalDensity (lam - 1 / 2)) := by
    have hfun : ultrasphericalDensity (lam - 1 / 2) = fun t ↦
        (Real.Gamma (lam - 1 / 2 + 1) / (Real.sqrt Real.pi * Real.Gamma (lam - 1 / 2 + 1 / 2))) *
          (1 - t ^ 2) ^ (lam - 1 / 2 - 1 / 2) :=
      funext (ultrasphericalDensity_def (lam - 1 / 2))
    rw [hfun]
    exact measurable_const.mul ((continuous_const.sub (continuous_pow 2)).measurable.pow_const _)
  rw [hlap, ultrasphericalMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [ENNReal.toReal_ofReal (ultrasphericalDensity_nonneg hμ hs), Complex.real_smul,
    ultrasphericalDensity_def, show lam - 1 / 2 + 1 = lam + 1 / 2 by ring,
    show lam - 1 / 2 + 1 / 2 = lam by ring, show lam - 1 / 2 - 1 / 2 = lam - 1 by ring]
  push_cast; ring

/-- **Feldheim–Vilenkin integral representation**: for $0 < \nu < \lambda$, $n \in \mathbb{N}$,
and $x \in [-1, 1]$,
$$W_n^\lambda(x) =
  \int \bigl(x^2 - x^2 u^2 + u^2\bigr)^{n/2}
    W_n^\nu\Bigl(\frac{x}{\sqrt{x^2 - x^2 u^2 + u^2}}\Bigr)\,H_\nu^\lambda(\mathrm{d}u),$$
where the integrand is `feldheimIntegrand ν n x u`. -/
theorem eval_ultrasphericalW_eq_feldheim_vilenkin {ν lam : ℝ} (hν : 0 < ν) (hlam : ν < lam)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (ultrasphericalW lam n).eval x =
      ∫ u, feldheimIntegrand ν n x u ∂sonineMeasure ν lam := by
  have hμv : -1 / 2 < ν - 1 / 2 := by linarith
  have hμl : -1 / 2 < lam - 1 / 2 := by linarith
  have hprob_v : IsProbabilityMeasure (ultrasphericalMeasure (ν - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure hμv
  have hprob_l : IsProbabilityMeasure (ultrasphericalMeasure (lam - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure hμl
  have hprob_s : IsProbabilityMeasure (sonineMeasure ν lam) :=
    isProbabilityMeasure_sonineMeasure (by linarith) hlam
  have h_odd : ∀ (μ : ℝ) (m : ℕ), -1 / 2 < μ → Odd m →
      ∫ t, t ^ m ∂ultrasphericalMeasure μ = 0 := by
    rintro μ m hμ ⟨q, rfl⟩
    rw [integral_ultrasphericalMeasure_eq_intervalIntegral hμ]
    let f : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (μ - 1 / 2) * t ^ (2 * q + 1)
    have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
    have hn : ∫ t in (-1 : ℝ)..1, f (-t) = -(∫ t in (-1 : ℝ)..1, f t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [f]; rw [neg_sq, Odd.neg_pow ⟨q, rfl⟩, mul_neg]
    rw [neg_neg, hn] at hc
    have h0 : ∫ t in (-1 : ℝ)..1, f t = 0 := by linarith
    dsimp only [f] at h0; rw [h0, mul_zero]
  have h_even : ∀ (μ : ℝ) (j : ℕ), -1 / 2 < μ →
      ∫ t, t ^ (2 * j) ∂ultrasphericalMeasure μ =
        (Real.Gamma (μ + 1) * Real.Gamma ((j : ℝ) + 1 / 2)) /
          (Real.sqrt Real.pi * Real.Gamma (μ + (j : ℝ) + 1)) := by
    intro μ j hμ
    rw [integral_ultrasphericalMeasure_eq_intervalIntegral hμ]
    have hsplit : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) * t ^ (2 * j) =
        2 * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) * t ^ (2 * j) := by
      let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (μ - 1 / 2) * t ^ (2 * j)
      have hneg := intervalIntegral.integral_comp_neg g (a := (-1 : ℝ)) (b := 0)
      rw [neg_neg, neg_zero] at hneg
      have hg_even : ∫ s in (-1 : ℝ)..0, g (-s) = ∫ s in (-1 : ℝ)..0, g s :=
        intervalIntegral.integral_congr fun s _ ↦ by
          dsimp only [g]; rw [neg_sq, pow_mul, neg_sq, ← pow_mul]
      have hfull : IntervalIntegrable g volume (-1) 1 := by
        refine (Polynomial.intervalIntegrable_jacobiWeight_mul (α := μ - 1 / 2) (β := μ - 1 / 2)
          (by linarith) (by linarith) (continuous_pow (2 * j)).continuousOn).congr fun t ht ↦ ?_
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        dsimp only [g]
        rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
          Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1])]
      have hsub1 : Set.uIcc (-1 : ℝ) 0 ⊆ Set.uIcc (-1 : ℝ) 1 := by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc_right zero_le_one
      have hsub2 : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc (-1 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc_left (by norm_num)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hfull.mono_set hsub1) (hfull.mono_set hsub2)
      change ∫ t in (-1 : ℝ)..1, g t = 2 * ∫ t in (0 : ℝ)..1, g t
      linarith
    have h01 : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) * t ^ (2 * j) =
        ProbabilityTheory.beta ((j : ℝ) + 1 / 2) (μ + 1 / 2) / 2 := by
      have himg : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
        ext s; simp only [mem_image, Set.mem_Ioo]
        refine ⟨fun ⟨t, ⟨ht0, ht1⟩, hts⟩ ↦ hts ▸ ⟨by positivity, by nlinarith⟩,
          fun ⟨hs0, hs1⟩ ↦ ⟨Real.sqrt s, ⟨Real.sqrt_pos.mpr hs0, ?_⟩, Real.sq_sqrt hs0.le⟩⟩
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hs0.le hs1
      have hinj : InjOn (fun t : ℝ ↦ t ^ 2) (Ioo (0 : ℝ) 1) := fun t ht s hs hts ↦ by
        nlinarith [sq_nonneg (t - s), ht.1, hs.1]
      have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt) hinj
        (fun s ↦ s ^ ((j : ℝ) + 1 / 2 - 1) * (1 - s) ^ (μ + 1 / 2 - 1))
      rw [himg, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        TauCeti.integral_rpow_mul_one_sub_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j])
          (by linarith)] at hsub
      have hcongr : ∫ t in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
            ((t ^ 2) ^ ((j : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ (μ + 1 / 2 - 1)) =
          2 * ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (μ - 1 / 2) * t ^ (2 * j) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have ht0 : 0 < t := ht.1
        have hpow : t * (t ^ 2) ^ ((j : ℝ) + 1 / 2 - 1) = t ^ (2 * j) := by
          rw [← Real.rpow_two, ← Real.rpow_mul ht0.le]
          nth_rw 1 [← Real.rpow_one t]
          rw [← Real.rpow_add ht0, show 1 + (2 : ℝ) * ((j : ℝ) + 1 / 2 - 1) = ((2 * j : ℕ) : ℝ) by
            push_cast; ring, Real.rpow_natCast]
        simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one, smul_eq_mul,
          abs_of_pos (mul_pos two_pos ht0)]
        rw [show μ + 1 / 2 - 1 = μ - 1 / 2 by ring]
        linear_combination 2 * (1 - t ^ 2) ^ (μ - 1 / 2) * hpow
      rw [hcongr] at hsub
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      linarith
    rw [hsplit, h01, ProbabilityTheory.beta,
      show (j : ℝ) + 1 / 2 + (μ + 1 / 2) = μ + (j : ℝ) + 1 by ring]
    set G1 := Real.Gamma (μ + 1)
    set G2 := Real.Gamma (μ + 1 / 2)
    set G3 := Real.Gamma ((j : ℝ) + 1 / 2)
    set G4 := Real.Gamma (μ + (j : ℝ) + 1)
    have hG2 : G2 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG4 : G4 ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hG2, hG4, hpi]
  have hmoment : ∀ k : ℕ,
      ∫ t, t ^ k ∂ultrasphericalMeasure (lam - 1 / 2) =
        (∫ u, u ^ k ∂sonineMeasure ν lam) *
          (∫ y, y ^ k ∂ultrasphericalMeasure (ν - 1 / 2)) := by
    intro k
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hk
    · rw [show j + j = 2 * j by omega, h_even _ j hμl, h_even _ j hμv,
        integral_pow_even_sonineMeasure (by linarith) hlam j,
        show lam - 1 / 2 + 1 = lam + 1 / 2 by ring,
        show lam - 1 / 2 + (j : ℝ) + 1 = lam + (j : ℝ) + 1 / 2 by ring,
        show ν - 1 / 2 + 1 = ν + 1 / 2 by ring,
        show ν - 1 / 2 + (j : ℝ) + 1 = ν + (j : ℝ) + 1 / 2 by ring]
      set Gl := Real.Gamma (lam + 1 / 2)
      set Gv := Real.Gamma (ν + 1 / 2)
      set Glj := Real.Gamma (lam + (j : ℝ) + 1 / 2)
      set Gvj := Real.Gamma (ν + (j : ℝ) + 1 / 2)
      have hGv : Gv ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hGvj : Gvj ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
      have hGlj : Glj ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hGv, hGvj, hGlj, hpi]
    · rw [h_odd _ k hμl hk, h_odd _ k hμv hk, mul_zero]
  let c : ℕ → ℂ := fun k ↦
    (n.choose k : ℂ) * (x : ℂ) ^ (n - k) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ k
  have h_pow_int_c : ∀ (μ : ℝ) (k : ℕ), -1 / 2 < μ →
      ∫ t : ℝ, (t : ℂ) ^ k ∂ultrasphericalMeasure μ =
        ((∫ t : ℝ, t ^ k ∂ultrasphericalMeasure μ : ℝ) : ℂ) := by
    intro μ k hμ
    have hint := integrable_ultrasphericalMeasure_of_continuousOn hμ (continuous_pow k).continuousOn
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint
  have h_pow_int_s : ∀ k : ℕ,
      ∫ u : ℝ, (u : ℂ) ^ k ∂sonineMeasure ν lam =
        ((∫ u : ℝ, u ^ k ∂sonineMeasure ν lam : ℝ) : ℂ) := by
    intro k
    have hint := integrable_sonineMeasure_of_continuousOn (by linarith) hlam
      (continuous_pow k).continuousOn
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint
  have hsum_int_c : ∀ (μ : ℝ) (N : ℕ) (G : ℕ → ℝ → ℂ), -1 / 2 < μ →
      (∀ k ∈ range N, Integrable (G k) (ultrasphericalMeasure μ)) →
      (Integrable (fun t ↦ ∑ k ∈ range N, G k t) (ultrasphericalMeasure μ) ∧
        ∫ t, (∑ k ∈ range N, G k t) ∂ultrasphericalMeasure μ =
          ∑ k ∈ range N, ∫ t, G k t ∂ultrasphericalMeasure μ) := by
    intro μ N G hμ hG
    have : IsProbabilityMeasure (ultrasphericalMeasure μ) :=
      isProbabilityMeasure_ultrasphericalMeasure hμ
    induction N with
    | zero => simp
    | succ M ih =>
      have hM : ∀ k ∈ range M, Integrable (G k) (ultrasphericalMeasure μ) :=
        fun k hk ↦ hG k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
      obtain ⟨hiM, heqM⟩ := ih hM
      have hi_last := hG M (Finset.mem_range.mpr (Nat.lt_succ_self M))
      simp_rw [Finset.sum_range_succ]
      exact ⟨hiM.add hi_last, by rw [integral_add hiM hi_last, heqM]⟩
  have hsum_int_s : ∀ (N : ℕ) (G : ℕ → ℝ → ℂ),
      (∀ k ∈ range N, Integrable (G k) (sonineMeasure ν lam)) →
      (Integrable (fun u ↦ ∑ k ∈ range N, G k u) (sonineMeasure ν lam) ∧
        ∫ u, (∑ k ∈ range N, G k u) ∂sonineMeasure ν lam =
          ∑ k ∈ range N, ∫ u, G k u ∂sonineMeasure ν lam) := by
    intro N G hG
    induction N with
    | zero => simp
    | succ M ih =>
      have hM : ∀ k ∈ range M, Integrable (G k) (sonineMeasure ν lam) :=
        fun k hk ↦ hG k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
      obtain ⟨hiM, heqM⟩ := ih hM
      have hi_last := hG M (Finset.mem_range.mpr (Nat.lt_succ_self M))
      simp_rw [Finset.sum_range_succ]
      exact ⟨hiM.add hi_last, by rw [integral_add hiM hi_last, heqM]⟩
  have hLHS : (((ultrasphericalW lam n).eval x : ℝ) : ℂ) =
      ∑ k ∈ range (n + 1), c k * ((∫ t, t ^ k ∂ultrasphericalMeasure (lam - 1 / 2) : ℝ) : ℂ) := by
    rw [integral_laplace_ultrasphericalW (by linarith : 0 < lam) n hx]
    have hexp : (fun t : ℝ ↦ ((x : ℂ) + Complex.I * (t : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ n) =
        fun t : ℝ ↦ ∑ k ∈ range (n + 1), c k * (t : ℂ) ^ k := by
      ext t
      rw [add_comm (x : ℂ), add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [c]
      rw [show Complex.I * (t : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) =
        (t : ℂ) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) by ring, mul_pow]
      ring
    rw [hexp, (hsum_int_c (lam - 1 / 2) (n + 1) (fun k (t : ℝ) ↦ c k * (t : ℂ) ^ k) hμl fun k _ ↦ by
      have hint := (Complex.ofRealCLM.integrable_comp
        (integrable_ultrasphericalMeasure_of_continuousOn hμl
          (continuous_pow k).continuousOn)).const_mul (c k)
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using hint).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, h_pow_int_c (lam - 1 / 2) k hμl]
  have hRHS_complex : ((∫ u, feldheimIntegrand ν n x u ∂sonineMeasure ν lam : ℝ) : ℂ) =
      ∑ k ∈ range (n + 1), c k *
        ((∫ u, u ^ k ∂sonineMeasure ν lam : ℝ) : ℂ) *
        ((∫ y, y ^ k ∂ultrasphericalMeasure (ν - 1 / 2) : ℝ) : ℂ) := by
    have hint_F : Integrable (feldheimIntegrand ν n x) (sonineMeasure ν lam) := by
      have hae : ∀ᵐ u ∂sonineMeasure ν lam, u ∈ Ioo (0 : ℝ) 1 := by
        rw [ae_iff]; exact sonineMeasure_compl_Ioo ν lam
      have hmeas : AEStronglyMeasurable (feldheimIntegrand ν n x) (sonineMeasure ν lam) := by
        have hcont : ContinuousOn (fun u : ℝ ↦ (feldheimQuad x u) ^ ((n : ℝ) / 2) *
            (ultrasphericalW ν n).eval (x / Real.sqrt (feldheimQuad x u))) (Ioo (0 : ℝ) 1) := by
          refine ContinuousOn.mul ?_ ?_
          · exact (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).add
              (continuous_pow 2)).continuousOn.rpow_const fun _ _ ↦ Or.inr (by positivity))
          · refine (ultrasphericalW ν n).continuous.comp_continuousOn ?_
            refine ContinuousOn.div continuousOn_const ?_ fun u hu ↦
              (Real.sqrt_pos.mpr (feldheimQuad_pos hx hu)).ne'
            exact (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).add
              (continuous_pow 2)).continuousOn.sqrt)
        refine AEStronglyMeasurable.congr (f := Set.indicator (Ioo (0 : ℝ) 1)
          (fun u ↦ (feldheimQuad x u) ^ ((n : ℝ) / 2) *
            (ultrasphericalW ν n).eval (x / Real.sqrt (feldheimQuad x u))))
          ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
            (hcont.aestronglyMeasurable measurableSet_Ioo)) ?_
        filter_upwards [hae] with u hu
        simp [hu, feldheimIntegrand_of_mem_Ioo n hx hu]
      refine Integrable.of_bound hmeas 1 ?_
      filter_upwards [hae] with u hu
      rw [Real.norm_eq_abs]
      refine (abs_feldheimIntegrand_le hν n hx hu).trans ?_
      have hqm := feldheimQuad_mem_Icc hx (Ioo_subset_Icc_self hu)
      exact Real.rpow_le_one hqm.1 hqm.2 (by positivity)
    have hcomp_F := Complex.ofRealCLM.integral_comp_comm hint_F
    simp only [Complex.ofRealCLM_apply] at hcomp_F
    rw [← hcomp_F]
    have hae_u : ∀ᵐ u ∂sonineMeasure ν lam, u ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_iff]; exact sonineMeasure_compl_Ioo ν lam
    have hcongr_u : ∫ u, ((feldheimIntegrand ν n x u : ℝ) : ℂ) ∂sonineMeasure ν lam =
        ∫ u, ∑ k ∈ range (n + 1), c k * (u : ℂ) ^ k *
          ((∫ y, y ^ k ∂ultrasphericalMeasure (ν - 1 / 2) : ℝ) : ℂ)
          ∂sonineMeasure ν lam := by
      refine integral_congr_ae ?_
      filter_upwards [hae_u] with u hu
      have hqp := feldheimQuad_pos hx hu
      set S := Real.sqrt (feldheimQuad x u)
      have hS_pos : 0 < S := Real.sqrt_pos.mpr hqp
      have hS2 : S ^ 2 = feldheimQuad x u := Real.sq_sqrt hqp.le
      set z := x / S
      have hz : z ∈ Icc (-1 : ℝ) 1 := div_sqrt_feldheimQuad_mem_Icc hx hu
      rw [feldheimIntegrand_of_mem_Ioo n hx hu]
      have hSn : (feldheimQuad x u) ^ ((n : ℝ) / 2) = S ^ n := by
        rw [← hS2, ← Real.rpow_natCast S 2, ← Real.rpow_mul hS_pos.le,
          show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [hSn, Complex.ofReal_mul, integral_laplace_ultrasphericalW hν n hz]
      have hS_mul : (S : ℂ) ^ n *
          ∫ y, ((z : ℂ) + Complex.I * (y : ℂ) * (Real.sqrt (1 - z ^ 2) : ℂ)) ^ n
            ∂ultrasphericalMeasure (ν - 1 / 2) =
          ∫ y, ((x : ℂ) + Complex.I * (u : ℂ) * (y : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ n
            ∂ultrasphericalMeasure (ν - 1 / 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [← mul_pow]
        congr 1
        have hS_sq_z : S * Real.sqrt (1 - z ^ 2) = u * Real.sqrt (1 - x ^ 2) :=
          sqrt_feldheimQuad_mul_sqrt_one_sub_sq hx hu
        have hS_mul_c : (S : ℂ) * (Real.sqrt (1 - z ^ 2) : ℂ) =
            (u : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) := by exact_mod_cast hS_sq_z
        calc (S : ℂ) * ((z : ℂ) + Complex.I * (y : ℂ) * (Real.sqrt (1 - z ^ 2) : ℂ))
            = (S : ℂ) * (z : ℂ) + Complex.I * (y : ℂ) * ((S : ℂ) * (Real.sqrt (1 - z ^ 2) : ℂ)) :=
              by ring
          _ = (x : ℂ) + Complex.I * (u : ℂ) * (y : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) := by
            rw [show (S : ℂ) * (z : ℂ) = (x : ℂ) by
              exact_mod_cast (mul_div_cancel₀ x hS_pos.ne'), hS_mul_c]; ring
      rw [Complex.ofReal_pow, hS_mul]
      have hexp_y : (fun y : ℝ ↦
            ((x : ℂ) + Complex.I * (u : ℂ) * (y : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ n) =
          fun y : ℝ ↦ ∑ k ∈ range (n + 1), (c k * (u : ℂ) ^ k) * (y : ℂ) ^ k := by
        ext y
        rw [add_comm (x : ℂ), add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [c]
        rw [show Complex.I * (u : ℂ) * (y : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) =
          ((u : ℂ) * (y : ℂ)) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) by ring,
          mul_pow, mul_pow]
        ring
      rw [hexp_y, (hsum_int_c (ν - 1 / 2) (n + 1)
          (fun k (y : ℝ) ↦ (c k * (u : ℂ) ^ k) * (y : ℂ) ^ k)
          hμv fun k _ ↦ by
        have hint := (Complex.ofRealCLM.integrable_comp
          (integrable_ultrasphericalMeasure_of_continuousOn hμv
            (continuous_pow k).continuousOn)).const_mul (c k * (u : ℂ) ^ k)
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using hint).2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, h_pow_int_c (ν - 1 / 2) k hμv, mul_assoc]
    rw [hcongr_u, (hsum_int_s (n + 1) (fun k (u : ℝ) ↦ c k * (u : ℂ) ^ k *
        ((∫ y, y ^ k ∂ultrasphericalMeasure (ν - 1 / 2) : ℝ) : ℂ)) fun k _ ↦ by
      have hint := ((Complex.ofRealCLM.integrable_comp
        (integrable_sonineMeasure_of_continuousOn (by linarith) hlam
          (continuous_pow k).continuousOn)).const_mul (c k)).mul_const
        ((∫ y, y ^ k ∂ultrasphericalMeasure (ν - 1 / 2) : ℝ) : ℂ)
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using hint).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_mul_const, integral_const_mul, h_pow_int_s k, mul_assoc]
  exact Complex.ofReal_injective <| hLHS.trans (by
    rw [hRHS_complex]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hmoment k, Complex.ofReal_mul]
    dsimp only [c]; ring)

/-! ### 3. Main Theorem: Double-Integral Summation of the Askey–Fitch Series -/

/-- The Askey–Fitch series kernel with Abel parameter $r$. -/
def askeyFitchKernel (ν lam r x y : ℝ) : ℝ :=
  ∑' n : ℕ, ultrasphericalWeight ν n * r ^ n *
    (ultrasphericalW lam n).eval x * (ultrasphericalW ν n).eval y

/-- The quadratic Poisson-kernel denominator $I(r, x, y, u, v)$, equal to
$1 - 2 r' w + (r')^2$ for $r' = r \sqrt{x^2 - x^2 u^2 + u^2}$ and
$w = (x y + u v \sqrt{1 - x^2}\sqrt{1 - y^2}) / \sqrt{x^2 - x^2 u^2 + u^2}$:
$I(r, x, y, u, v) =
1 - 2 r (x y + u v \sqrt{1 - x^2}\sqrt{1 - y^2}) + r^2 (x^2 - x^2 u^2 + u^2)$. -/
def binintDenom (r x y u v : ℝ) : ℝ :=
  1 - 2 * r * (x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) +
    r ^ 2 * feldheimQuad x u

/-- Definitional expansion of `binintDenom`. -/
theorem binintDenom_def (r x y u v : ℝ) :
    binintDenom r x y u v =
      1 - 2 * r * (x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) +
        r ^ 2 * feldheimQuad x u := rfl

/-- The double-integral Poisson kernel integrand
$\bigl[1 - r^2 (x^2 - x^2 u^2 + u^2)\bigr] / I(r, x, y, u, v)^{\nu + 1}$. -/
def binintIntegrand (ν r x y u v : ℝ) : ℝ :=
  (1 - r ^ 2 * feldheimQuad x u) / (binintDenom r x y u v) ^ (ν + 1)

/-- Definitional expansion of `binintIntegrand`. -/
theorem binintIntegrand_def (ν r x y u v : ℝ) :
    binintIntegrand ν r x y u v =
      (1 - r ^ 2 * feldheimQuad x u) / (binintDenom r x y u v) ^ (ν + 1) := rfl

/-- Summability of the Abel-regularized Askey–Fitch series for $r \in (-1, 1)$, $0 < \nu$,
$0 < \lambda$, and $x, y \in [-1, 1]$. -/
theorem summable_askeyFitch_series {ν lam r x y : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ultrasphericalWeight ν n * r ^ n *
      (ultrasphericalW lam n).eval x * (ultrasphericalW ν n).eval y) := by
  have hs := summable_ultrasphericalWeight_mul_pow hν (abs_nonneg r) (abs_lt.mpr hr)
  refine hs.of_norm_bounded fun n ↦ ?_
  have hw_nn : 0 ≤ ultrasphericalWeight ν n := (ultrasphericalWeight_pos hν n).le
  have hWx := abs_eval_ultrasphericalW_le_one hlam.le n hx
  have hWy := abs_eval_ultrasphericalW_le_one hν.le n hy
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_pow]
  calc ultrasphericalWeight ν n * |r| ^ n * |(ultrasphericalW lam n).eval x| *
        |(ultrasphericalW ν n).eval y|
      ≤ ultrasphericalWeight ν n * |r| ^ n * 1 * 1 := by
        gcongr
    _ = ultrasphericalWeight ν n * |r| ^ n := by ring

private lemma binint_w_mem_Icc {x y u v : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    (x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) /
        Real.sqrt (feldheimQuad x u) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hqp := feldheimQuad_pos hx hu
  set S := Real.sqrt (feldheimQuad x u)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hqp
  have hS2 : S ^ 2 = feldheimQuad x u := Real.sq_sqrt hqp.le
  set z := x / S
  have hz : z ∈ Icc (-1 : ℝ) 1 := div_sqrt_feldheimQuad_mem_Icc hx hu
  have hS_sq_z : S * Real.sqrt (1 - z ^ 2) = u * Real.sqrt (1 - x ^ 2) :=
    sqrt_feldheimQuad_mul_sqrt_one_sub_sq hx hu
  have hw_eq : (x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S =
      z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2) := by
    refine (div_eq_iff hS_pos.ne').mpr ?_
    calc x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)
        = (z * S) * y + v * (S * Real.sqrt (1 - z ^ 2)) * Real.sqrt (1 - y ^ 2) := by
          rw [div_mul_cancel₀ x hS_pos.ne', hS_sq_z]; ring
      _ = (z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)) * S := by ring
  rw [hw_eq, Set.mem_Icc, ← abs_le]
  have hz_sq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith [hz.1, hz.2])
  have hy_sq : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.1, hy.2])
  have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
  have hcs : (z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 ≤ 1 := by
    have h2 : (z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 +
        (z * (v * Real.sqrt (1 - y ^ 2)) - y * Real.sqrt (1 - z ^ 2)) ^ 2 =
        (z ^ 2 + Real.sqrt (1 - z ^ 2) ^ 2) * (y ^ 2 + v ^ 2 * Real.sqrt (1 - y ^ 2) ^ 2) := by
      ring
    rw [hz_sq, hy_sq] at h2
    have hRHS : (z ^ 2 + (1 - z ^ 2)) * (y ^ 2 + v ^ 2 * (1 - y ^ 2)) ≤ 1 := by
      have hy1 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      nlinarith
    nlinarith [sq_nonneg (z * (v * Real.sqrt (1 - y ^ 2)) - y * Real.sqrt (1 - z ^ 2))]
  nlinarith [sq_abs (z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)),
    abs_nonneg (z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2))]

/-- **Double-integral sum of the Askey–Fitch series** for $0 < \nu < \lambda$, $r \in (-1, 1)$,
and $x, y \in [-1, 1]$:
$$\sum_{n=0}^\infty \omega_n^\nu r^n W_n^\lambda(x) W_n^\nu(y) =
  \int H_\nu^\lambda(\mathrm{d}u) \int G_{\nu - 1/2}(\mathrm{d}v)\,
    \frac{1 - r^2 (x^2 - x^2 u^2 + u^2)}{I(r, x, y, u, v)^{\nu + 1}}.$$ -/
theorem askeyFitch_series_eq_double_integral {ν lam r x y : ℝ} (hν : 0 < ν) (hlam : ν < lam)
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    askeyFitchKernel ν lam r x y =
      ∫ u, ∫ v, binintIntegrand ν r x y u v
        ∂ultrasphericalMeasure (ν - 1 / 2) ∂sonineMeasure ν lam := by
  have hμv : -1 / 2 < ν - 1 / 2 := by linarith
  have hprob_v : IsProbabilityMeasure (ultrasphericalMeasure (ν - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure hμv
  have hprob_s : IsProbabilityMeasure (sonineMeasure ν lam) :=
    isProbabilityMeasure_sonineMeasure (by linarith) hlam
  have hae_u : ∀ᵐ u ∂sonineMeasure ν lam, u ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; exact sonineMeasure_compl_Ioo ν lam
  have hae_v : ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2), v ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc (ν - 1 / 2)
  let F : ℕ → ℝ → ℝ := fun n u ↦
    ultrasphericalWeight ν n * r ^ n * (feldheimIntegrand ν n x u * (ultrasphericalW ν n).eval y)
  have hterm_eq : ∀ n : ℕ,
      ultrasphericalWeight ν n * r ^ n * (ultrasphericalW lam n).eval x *
          (ultrasphericalW ν n).eval y =
        ∫ u, F n u ∂sonineMeasure ν lam := by
    intro n
    dsimp only [F]
    rw [eval_ultrasphericalW_eq_feldheim_vilenkin hν hlam n hx]
    have hcongr : (fun u : ℝ ↦ ultrasphericalWeight ν n * r ^ n *
        (feldheimIntegrand ν n x u * (ultrasphericalW ν n).eval y)) =
        fun u ↦ (ultrasphericalWeight ν n * r ^ n * (ultrasphericalW ν n).eval y) *
          feldheimIntegrand ν n x u := by
      ext u; ring
    rw [hcongr, integral_const_mul]; ring
  let bnd : ℕ → ℝ → ℝ := fun n _ ↦ ultrasphericalWeight ν n * |r| ^ n
  have hbnd_sum : Summable (fun n : ℕ ↦ ultrasphericalWeight ν n * |r| ^ n) :=
    summable_ultrasphericalWeight_mul_pow hν (abs_nonneg r) (abs_lt.mpr hr)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (sonineMeasure ν lam) := by
    intro n
    have hcont : ContinuousOn (fun u : ℝ ↦ ultrasphericalWeight ν n * r ^ n *
        ((feldheimQuad x u) ^ ((n : ℝ) / 2) *
          (ultrasphericalW ν n).eval (x / Real.sqrt (feldheimQuad x u)) *
          (ultrasphericalW ν n).eval y)) (Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul (ContinuousOn.mul ?_ ?_)
        continuousOn_const)
      · exact (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).add
          (continuous_pow 2)).continuousOn.rpow_const fun _ _ ↦ Or.inr (by positivity))
      · refine (ultrasphericalW ν n).continuous.comp_continuousOn ?_
        refine ContinuousOn.div continuousOn_const ?_ fun u hu ↦
          (Real.sqrt_pos.mpr (feldheimQuad_pos hx hu)).ne'
        exact (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).add
          (continuous_pow 2)).continuousOn.sqrt)
    refine AEStronglyMeasurable.congr (f := Set.indicator (Ioo (0 : ℝ) 1)
      (fun u ↦ ultrasphericalWeight ν n * r ^ n *
        ((feldheimQuad x u) ^ ((n : ℝ) / 2) *
          (ultrasphericalW ν n).eval (x / Real.sqrt (feldheimQuad x u)) *
          (ultrasphericalW ν n).eval y)))
      ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (hcont.aestronglyMeasurable measurableSet_Ioo)) ?_
    filter_upwards [hae_u] with u hu
    simp [F, hu, feldheimIntegrand_of_mem_Ioo n hx hu]
  have hF_le : ∀ n : ℕ, ∀ᵐ u ∂sonineMeasure ν lam, ‖F n u‖ ≤ bnd n u := fun n ↦ by
    filter_upwards [hae_u] with u hu
    dsimp only [F, bnd]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (ultrasphericalWeight_pos hν n).le, abs_pow]
    have hqm := feldheimQuad_mem_Icc hx (Ioo_subset_Icc_self hu)
    have hfi : |feldheimIntegrand ν n x u| ≤ 1 :=
      (abs_feldheimIntegrand_le hν n hx hu).trans (Real.rpow_le_one hqm.1 hqm.2 (by positivity))
    have hwy : |(ultrasphericalW ν n).eval y| ≤ 1 := abs_eval_ultrasphericalW_le_one hν.le n hy
    have hnonneg : 0 ≤ ultrasphericalWeight ν n * |r| ^ n :=
      mul_nonneg (ultrasphericalWeight_pos hν n).le (by positivity)
    calc ultrasphericalWeight ν n * |r| ^ n *
          (|feldheimIntegrand ν n x u| * |(ultrasphericalW ν n).eval y|)
        ≤ ultrasphericalWeight ν n * |r| ^ n * (1 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hfi hwy (abs_nonneg _) zero_le_one) hnonneg
      _ = ultrasphericalWeight ν n * |r| ^ n := by ring
  have hinner : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ F n u)
        (∫ v, binintIntegrand ν r x y u v ∂ultrasphericalMeasure (ν - 1 / 2)) := by
    intro u hu
    have hqp := feldheimQuad_pos hx hu
    have hqm := feldheimQuad_mem_Icc hx (Ioo_subset_Icc_self hu)
    set S := Real.sqrt (feldheimQuad x u)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hqp
    have hS_le : S ≤ 1 := Real.sqrt_le_one.mpr hqm.2
    have hS2 : S ^ 2 = feldheimQuad x u := Real.sq_sqrt hqp.le
    set z := x / S
    have hz : z ∈ Icc (-1 : ℝ) 1 := div_sqrt_feldheimQuad_mem_Icc hx hu
    have hS_sq_z : S * Real.sqrt (1 - z ^ 2) = u * Real.sqrt (1 - x ^ 2) :=
      sqrt_feldheimQuad_mul_sqrt_one_sub_sq hx hu
    let G : ℕ → ℝ → ℝ := fun n v ↦
      ultrasphericalWeight ν n * (r * S) ^ n *
        (ultrasphericalW ν n).eval
          ((x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S)
    let bnd_v : ℕ → ℝ → ℝ := fun n _ ↦ ultrasphericalWeight ν n * |r| ^ n
    have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (G n) (ultrasphericalMeasure (ν - 1 / 2)) := by
      intro n
      have hcont : Continuous fun v : ℝ ↦ ultrasphericalWeight ν n * (r * S) ^ n *
          (ultrasphericalW ν n).eval
            ((x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S) := by
        refine continuous_const.mul ((ultrasphericalW ν n).continuous.comp ?_)
        exact (Continuous.add continuous_const
          (((continuous_const.mul continuous_id).mul continuous_const).mul
            continuous_const)).div_const S
      exact hcont.aestronglyMeasurable
    have hG_le : ∀ n : ℕ, ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2), ‖G n v‖ ≤ bnd_v n v := by
      intro n
      filter_upwards [hae_v] with v hv
      dsimp only [G, bnd_v]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ultrasphericalWeight_pos hν n).le,
        abs_pow, abs_mul, abs_of_pos hS_pos, mul_pow]
      have hw_mem := binint_w_mem_Icc hx hy hu hv
      have hWw := abs_eval_ultrasphericalW_le_one hν.le n hw_mem
      have hSn_le : S ^ n ≤ 1 := pow_le_one₀ hS_pos.le hS_le
      have hnonneg1 : 0 ≤ |r| ^ n := by positivity
      have hnonneg2 : 0 ≤ ultrasphericalWeight ν n := (ultrasphericalWeight_pos hν n).le
      calc ultrasphericalWeight ν n * (|r| ^ n * S ^ n) *
            |(ultrasphericalW ν n).eval
              ((x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S)|
          ≤ ultrasphericalWeight ν n * (|r| ^ n * 1) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hSn_le hnonneg1) hnonneg2) hWw (abs_nonneg _)
              (mul_nonneg hnonneg2 (mul_nonneg hnonneg1 zero_le_one))
        _ = ultrasphericalWeight ν n * |r| ^ n := by ring
    have hG_lim : ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2),
        HasSum (fun n ↦ G n v) (binintIntegrand ν r x y u v) := by
      filter_upwards [hae_v] with v hv
      have hrS : r * S ∈ Ioo (-1 : ℝ) 1 := by
        rw [Set.mem_Ioo, ← abs_lt, abs_mul, abs_of_pos hS_pos]
        exact (mul_le_of_le_one_right (abs_nonneg r) hS_le).trans_lt (abs_lt.mpr hr)
      have hw_mem := binint_w_mem_Icc hx hy hu hv
      have hpk := hasSum_ultraspherical_poissonKernel hν hw_mem hrS
      refine (hpk.congr_fun fun n ↦ rfl).trans_eq ?_
      dsimp only [binintIntegrand, binintDenom]
      rw [mul_pow, hS2]
      congr 2
      have hS_ne : S ≠ 0 := hS_pos.ne'
      set Z := x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)
      rw [show S = Real.sqrt (feldheimQuad x u) by rfl] at hS_ne ⊢
      field_simp [hS_ne]
    have hdom_v := hasSum_integral_of_dominated_convergence bnd_v hG_meas hG_le
      (Eventually.of_forall fun _ ↦ hbnd_sum)
      (integrable_const (∑' n, ultrasphericalWeight ν n * |r| ^ n)) hG_lim
    refine hdom_v.congr_fun fun n ↦ ?_
    dsimp only [F, G]
    rw [feldheimIntegrand_of_mem_Ioo n hx hu]
    have hSn : (feldheimQuad x u) ^ ((n : ℝ) / 2) = S ^ n := by
      rw [← hS2, ← Real.rpow_natCast S 2, ← Real.rpow_mul hS_pos.le,
        show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hSn]
    have hmul_G := ultrasphericalW_mul_eq_integral hν n hz hy
    have hmul_congr :
        ∫ v, (ultrasphericalW ν n).eval
          (z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2))
          ∂ultrasphericalMeasure (ν - 1 / 2) =
        ∫ v, (ultrasphericalW ν n).eval
          ((x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S)
          ∂ultrasphericalMeasure (ν - 1 / 2) := by
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      congr 1
      refine (eq_div_iff hS_pos.ne').mpr ?_
      calc (z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)) * S
          = (z * S) * y + v * (S * Real.sqrt (1 - z ^ 2)) * Real.sqrt (1 - y ^ 2) := by ring
        _ = x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
          rw [div_mul_cancel₀ x hS_pos.ne', hS_sq_z]; ring
    rw [hmul_congr] at hmul_G
    rw [integral_const_mul, ← hmul_G, mul_pow]
    ring
  have hdom_u := hasSum_integral_of_dominated_convergence bnd hF_meas hF_le
    (Eventually.of_forall fun _ ↦ hbnd_sum)
    (integrable_const (∑' n, ultrasphericalWeight ν n * |r| ^ n))
    (by filter_upwards [hae_u] with u hu; exact hinner u hu)
  rw [askeyFitchKernel]
  exact (hdom_u.congr_fun fun n ↦ hterm_eq n).tsum_eq

/-! ### 4. Section 3 source discrepancy counterexample witnesses -/

/-- Counterexample witness for the printed denominator $I$ in the double-integral representation:
at $\nu = 1/2, \lambda = 1, r = 1/2, x = 1, y = 0$, the exact series equals
$(3/4) / (5/4)^{3/2}$ whereas integrating the printed formula
(missing $r^2$ in the third term and dividing $x y + u v \sqrt{1 - x^2}\sqrt{1 - y^2}$ by
$\sqrt{x^2 - x^2 u^2 + u^2}$) gives $3/4$. -/
theorem askeyFitch_printed_I_counterexample :
    ∃ (ν lam r x y : ℝ), 0 < ν ∧ ν < lam ∧ r ∈ Set.Ioo (-1 : ℝ) 1 ∧
      x ∈ Set.Icc (-1 : ℝ) 1 ∧ y ∈ Set.Icc (-1 : ℝ) 1 ∧
      askeyFitchKernel ν lam r x y ≠
        ∫ u, ∫ v, (1 - r ^ 2 * feldheimQuad x u) /
            (1 - 2 * r * ((x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) /
              Real.sqrt (feldheimQuad x u)) +
              (x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 /
                feldheimQuad x u) ^ (ν + 1)
          ∂ultrasphericalMeasure (ν - 1 / 2) ∂sonineMeasure ν lam := by
  refine ⟨1 / 2, 1, 1 / 2, 1, 0, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hprob_v : IsProbabilityMeasure (ultrasphericalMeasure ((1 / 2 : ℝ) - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure (by norm_num)
  have hprob_s : IsProbabilityMeasure (sonineMeasure (1 / 2) 1) :=
    isProbabilityMeasure_sonineMeasure (by norm_num) (by norm_num)
  have hLHS : askeyFitchKernel (1 / 2) 1 (1 / 2) 1 0 =
      (1 - (1 / 2 : ℝ) ^ 2) / (1 + (1 / 2 : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + 1) := by
    rw [askeyFitchKernel]
    have hpk := tsum_ultraspherical_poissonKernel (ν := 1 / 2) (x := 0) (r := 1 / 2)
      (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hcongr : (fun n : ℕ ↦ ultrasphericalWeight (1 / 2) n * (1 / 2 : ℝ) ^ n *
          (ultrasphericalW 1 n).eval 1 * (ultrasphericalW (1 / 2) n).eval 0) =
        fun n ↦ ultrasphericalWeight (1 / 2) n * (1 / 2 : ℝ) ^ n *
          (ultrasphericalW (1 / 2) n).eval 0 := by
      ext n; rw [eval_one_ultrasphericalW (by norm_num : (-1 / 2 : ℝ) < 1), mul_one]
    rw [hcongr, hpk]; norm_num
  have hRHS : ∫ u, ∫ v, (1 - (1 / 2 : ℝ) ^ 2 * feldheimQuad 1 u) /
          (1 - 2 * (1 / 2) * (((1 : ℝ) * 0 + u * v * Real.sqrt (1 - (1 : ℝ) ^ 2) *
            Real.sqrt (1 - (0 : ℝ) ^ 2)) / Real.sqrt (feldheimQuad 1 u)) +
            ((1 : ℝ) * 0 + u * v * Real.sqrt (1 - (1 : ℝ) ^ 2) *
              Real.sqrt (1 - (0 : ℝ) ^ 2)) ^ 2 / feldheimQuad 1 u) ^ ((1 / 2 : ℝ) + 1)
        ∂ultrasphericalMeasure ((1 / 2 : ℝ) - 1 / 2) ∂sonineMeasure (1 / 2) 1 = 3 / 4 := by
    have hconst : ∀ u v : ℝ, (1 - (1 / 2 : ℝ) ^ 2 * feldheimQuad 1 u) /
          (1 - 2 * (1 / 2) * (((1 : ℝ) * 0 + u * v * Real.sqrt (1 - (1 : ℝ) ^ 2) *
            Real.sqrt (1 - (0 : ℝ) ^ 2)) / Real.sqrt (feldheimQuad 1 u)) +
            ((1 : ℝ) * 0 + u * v * Real.sqrt (1 - (1 : ℝ) ^ 2) *
              Real.sqrt (1 - (0 : ℝ) ^ 2)) ^ 2 / feldheimQuad 1 u) ^ ((1 / 2 : ℝ) + 1) =
        (3 / 4 : ℝ) := fun u v ↦ by
      simp only [feldheimQuad_def]
      norm_num
    have hcongr : ∫ u, ∫ v, (1 - (1 / 2 : ℝ) ^ 2 * feldheimQuad 1 u) /
          (1 - 2 * (1 / 2) * (((1 : ℝ) * 0 + u * v * Real.sqrt (1 - (1 : ℝ) ^ 2) *
            Real.sqrt (1 - (0 : ℝ) ^ 2)) / Real.sqrt (feldheimQuad 1 u)) +
            ((1 : ℝ) * 0 + u * v * Real.sqrt (1 - (1 : ℝ) ^ 2) *
              Real.sqrt (1 - (0 : ℝ) ^ 2)) ^ 2 / feldheimQuad 1 u) ^ ((1 / 2 : ℝ) + 1)
        ∂ultrasphericalMeasure ((1 / 2 : ℝ) - 1 / 2) ∂sonineMeasure (1 / 2) 1 =
        ∫ _u, ∫ _v, (3 / 4 : ℝ)
          ∂ultrasphericalMeasure ((1 / 2 : ℝ) - 1 / 2) ∂sonineMeasure (1 / 2) 1 := by
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      exact integral_congr_ae (Eventually.of_forall fun v ↦ hconst u v)
    rw [hcongr, integral_const, smul_eq_mul, integral_const, smul_eq_mul, Measure.real,
      Measure.real, measure_univ (μ := ultrasphericalMeasure ((1 / 2 : ℝ) - 1 / 2)),
      measure_univ (μ := sonineMeasure (1 / 2) 1)]
    norm_num
  rw [hLHS, hRHS]
  intro heq
  have h54 : ((5 / 4 : ℝ) ^ (3 / 2 : ℝ)) = 1 := by
    have : (3 / 4 : ℝ) / (5 / 4 : ℝ) ^ (3 / 2 : ℝ) = 3 / 4 := by norm_num at heq ⊢; exact heq
    have hp : (5 / 4 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hp] at this
    linarith
  have hgt : (1 : ℝ) < (5 / 4 : ℝ) ^ (3 / 2 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-- Counterexample witness for the simplified $r = 1$ display:
for $x = 0, y = 1/2, \nu = 1/2, \lambda = 1, u = 1/2, v = 0$, the printed power $I^{2(\nu + 1)}$
disagrees with the true Poisson-kernel power $I^{\nu + 1}$ appearing in `binintIntegrand`. -/
theorem askeyFitch_printed_display_counterexample :
    ∃ (ν lam x y : ℝ), 0 < ν ∧ ν < lam ∧
      x ∈ Set.Icc (-1 : ℝ) 1 ∧ y ∈ Set.Icc (-1 : ℝ) 1 ∧
      (1 - feldheimQuad x (1 / 2)) /
          (1 - (x * y + (1 / 2) * 0 * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) /
            Real.sqrt (feldheimQuad x (1 / 2))) ^ (4 * (ν + 1)) ≠
        binintIntegrand ν 1 x y (1 / 2) 0 := by
  refine ⟨1 / 2, 1, 0, 1 / 2, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [binintIntegrand_def, binintDenom_def]
  norm_num [feldheimQuad_def]
  have h54 : (5 / 4 : ℝ) ^ (3 / 2 : ℝ) ≠ 1 :=
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 5 / 4) (by norm_num : (0 : ℝ) < 3 / 2)).ne'
  intro h
  have h1 : (3 / 4 : ℝ) = (3 / 4 : ℝ) / (5 / 4 : ℝ) ^ (3 / 2 : ℝ) := h
  have h2 : (3 / 4 : ℝ) * (5 / 4 : ℝ) ^ (3 / 2 : ℝ) = 3 / 4 :=
    (eq_div_iff (Real.rpow_pos_of_pos (by norm_num) _).ne').mp h1
  apply h54; linarith

end Papers.arxiv_2101_11809
