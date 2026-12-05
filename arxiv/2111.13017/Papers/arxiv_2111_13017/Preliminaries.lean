module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhang, Xianzheng Jia, Gongsheng Li,
   "Uniqueness in determination of the fractional order in the TFDE using one measurement",
   arXiv:2111.13017 (v1), https://arxiv.org/abs/2111.13017. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Gamma, Digamma, and Mittag-Leffler Preliminaries

This module formalizes Section 2.1 of Yi Zhang, Xianzheng Jia, and Gongsheng Li,
*Uniqueness in determination of the fractional order in the TFDE using one measurement*
(`arXiv:2111.13017v1`).

## Main declarations

- `Papers.arxiv_2111_13017.gamma_ratio_le_gautschi` and
  `Papers.arxiv_2111_13017.gamma_ratio_tendsto_zero`: Gautschi upper bound and limit
  $\lim_{j \to \infty} \Gamma(\alpha j)/\Gamma(\alpha j + \alpha) = 0$ (Lemma 1).
- `Papers.arxiv_2111_13017.digamma_eq_series` and
  `Papers.arxiv_2111_13017.deriv_Gamma_div_Gamma_eq_series`: Series representation of the real
  digamma function $\Gamma'(z)/\Gamma(z)$ (eq. (2.3)).
- `Papers.arxiv_2111_13017.not_mittagLefflerOne_global_bound`,
  `Papers.arxiv_2111_13017.not_mittagLefflerOne_two_neg_bound`,
  `Papers.arxiv_2111_13017.mittagLefflerOne_sectorial_bound`,
  `Papers.arxiv_2111_13017.mittagLefflerOne_neg_bound`,
  `Papers.arxiv_2111_13017.not_antitoneOn_mittagLefflerOne_Iio`,
  `Papers.arxiv_2111_13017.strictMonoOn_mittagLefflerOne_Ici`,
  `Papers.arxiv_2111_13017.strictAntiOn_mittagLefflerOne_neg_Ici`, and
  `Papers.arxiv_2111_13017.strictMono_mittagLefflerOne`: Disproofs of literal Lemma 2(i)-(ii)
  and sharp repaired bounds and monotonicity statements.
- `Papers.arxiv_2111_13017.gammaTerm`,
  `Papers.arxiv_2111_13017.mittagLefflerOrderMap`,
  `Papers.arxiv_2111_13017.gammaTerm_ratio_tendsto_one`,
  `Papers.arxiv_2111_13017.hasDerivAt_mittagLefflerOrderMap`, and
  `Papers.arxiv_2111_13017.contDiffOn_one_mittagLefflerOrderMap`: Termwise differentiation
  and $C^1$ regularity of $\alpha \mapsto E_\alpha(-c t^\alpha)$ (Lemma 3).

## Source correspondence

- Equation (2.3) (`Identification_orders_one-data.tex:90-92`): `digamma_eq_series`.
- Lemma 1 (`Identification_orders_one-data.tex:94-99`): `gamma_ratio_tendsto_zero`.
- Lemma 2 (`Identification_orders_one-data.tex:131-134`):
  `not_mittagLefflerOne_global_bound`, `not_mittagLefflerOne_two_neg_bound`,
  `mittagLefflerOne_sectorial_bound`, `mittagLefflerOne_neg_bound`,
  `not_antitoneOn_mittagLefflerOne_Iio`, `strictMonoOn_mittagLefflerOne_Ici`,
  `strictAntiOn_mittagLefflerOne_neg_Ici`, `strictMono_mittagLefflerOne`.
- Lemma 3 (`Identification_orders_one-data.tex:135-141`):
  `gammaTerm_ratio_tendsto_one`, `hasDerivAt_mittagLefflerOrderMap`,
  `contDiffOn_one_mittagLefflerOrderMap`.

## Formalization Notes

- Lemma 2(i) (`Identification_orders_one-data.tex:132`) states $|E_\alpha(z)| \le c/(1+|z|)$
  for all $\alpha > 0$ without the sector restriction $\mu \le |\arg z|$ and $0 < \alpha < 2$;
  refuted by `not_mittagLefflerOne_global_bound` and `not_mittagLefflerOne_two_neg_bound`, and
  repaired by `mittagLefflerOne_sectorial_bound` and `mittagLefflerOne_neg_bound`.
- Lemma 2(ii) (`Identification_orders_one-data.tex:133`) states that $E_\alpha(z)$ is
  decreasing on $z < 0$ for real $z$; for $0 < \alpha \le 1$, $E_\alpha(z)$ is in fact strictly
  increasing on all of $\mathbb{R}$ (so $x \mapsto E_\alpha(-x)$ is strictly decreasing on
  $x > 0$), while for $\alpha = 2$ it oscillates; refuted by
  `not_antitoneOn_mittagLefflerOne_Iio` and repaired by `strictMonoOn_mittagLefflerOne_Ici`,
  `strictAntiOn_mittagLefflerOne_neg_Ici`, and `strictMono_mittagLefflerOne`.
-/

public section

namespace Papers.arxiv_2111_13017

open Filter Set Topology

/-! ### Lemma 1: Ratio of Gamma functions -/

/-- Gautschi upper bound via log-convexity of the Gamma function: for $\alpha \in (0, 1)$ and
$x > 0$, $\Gamma(x) / \Gamma(x + \alpha) \le (x + \alpha)^{1 - \alpha} / x$. -/
theorem gamma_ratio_le_gautschi {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    Real.Gamma x / Real.Gamma (x + α) ≤ (x + α) ^ (1 - α) / x := by
  have hxa : 0 < x + α := add_pos hx hα0
  have hxa1 : 0 < x + α + 1 := by linarith
  have hconv := Real.convexOn_log_Gamma.2 (mem_Ioi.mpr hxa) (mem_Ioi.mpr hxa1)
    hα0.le (sub_nonneg.mpr hα1.le) (by ring : α + (1 - α) = 1)
  have hcomb : α • (x + α) + (1 - α) • (x + α + 1) = x + 1 := by
    simp only [smul_eq_mul]; ring
  rw [hcomb] at hconv
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hGxa : 0 < Real.Gamma (x + α) := Real.Gamma_pos_of_pos hxa
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  rw [Real.Gamma_add_one hx.ne', Real.Gamma_add_one hxa.ne',
    Real.log_mul hxa.ne' hGxa.ne'] at hconv
  have hlog : Real.log (x * Real.Gamma x) ≤
      Real.log (Real.Gamma (x + α) * (x + α) ^ (1 - α)) := by
    rw [Real.log_mul hGxa.ne' (Real.rpow_pos_of_pos hxa _).ne',
      Real.log_rpow hxa]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (mul_pos hx hGx),
    Real.exp_log (mul_pos hGxa (Real.rpow_pos_of_pos hxa _))] at hexp
  rw [div_le_div_iff₀ hGxa hx]
  linarith

/-- For $\alpha \in (0, 1)$, $\lim_{j \to \infty} \Gamma(\alpha j) / \Gamma(\alpha j + \alpha)
= 0$. -/
theorem gamma_ratio_tendsto_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun j : ℕ ↦ Real.Gamma (α * j) / Real.Gamma (α * j + α)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (1 - α) * (α * (j : ℝ)) ^ (-α)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun j : ℕ ↦ α * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hα0 tendsto_natCast_atTop_atTop
    have hrpow : Tendsto (fun j : ℕ ↦ (α * (j : ℝ)) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα0).comp hmul
    simpa using hrpow.const_mul ((2 : ℝ) ^ (1 - α))
  refine squeeze_zero' ?_ ?_ hpow
  · filter_upwards [eventually_ge_atTop 1] with j hj
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_nonneg (Real.Gamma_pos_of_pos (mul_pos hα0 hjpos)).le
      (Real.Gamma_pos_of_pos (add_pos (mul_pos hα0 hjpos) hα0)).le
  · filter_upwards [eventually_ge_atTop 1] with j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
    have hxj : 0 < α * (j : ℝ) := mul_pos hα0 (by linarith)
    have h1 := gamma_ratio_le_gautschi hα0 hα1 hxj
    have hle : α * (j : ℝ) + α ≤ 2 * (α * (j : ℝ)) := by nlinarith
    have hpow_le : (α * (j : ℝ) + α) ^ (1 - α) ≤ (2 * (α * (j : ℝ))) ^ (1 - α) :=
      Real.rpow_le_rpow (add_pos hxj hα0).le hle (sub_nonneg.mpr hα1.le)
    calc Real.Gamma (α * (j : ℝ)) / Real.Gamma (α * (j : ℝ) + α)
        ≤ (α * (j : ℝ) + α) ^ (1 - α) / (α * (j : ℝ)) := h1
      _ ≤ (2 * (α * (j : ℝ))) ^ (1 - α) / (α * (j : ℝ)) :=
          div_le_div_of_nonneg_right hpow_le hxj.le
      _ = (2 : ℝ) ^ (1 - α) * (α * (j : ℝ)) ^ (-α) := by
          rw [Real.mul_rpow (by norm_num) hxj.le, mul_div_assoc,
            ← Real.rpow_sub_one hxj.ne']
          ring_nf

/-! ### Equation (2.3): Digamma series identity -/

private lemma summable_digamma_series_term (z : ℝ) (hz : 0 < z) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + z)) := by
  have hdom : Summable (fun n : ℕ ↦ z / ((n : ℝ) + 1) ^ 2) := by
    have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
      simpa [one_div] using (summable_nat_add_iff 1).mpr
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    simpa [div_eq_mul_inv] using h2.mul_left z
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hdom
  · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hn1 (by linarith)
  · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnz : (0 : ℝ) < (n : ℝ) + 1 + z := by linarith
    have heq : (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + z) =
        z / (((n : ℝ) + 1) * ((n : ℝ) + 1 + z)) := by
      field_simp
      ring
    rw [heq]
    exact div_le_div_of_nonneg_left hz.le (by positivity)
      (by nlinarith : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1 + z))

private lemma summable_gauss_series_term (z : ℝ) (hz : 0 < z) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) - 1 / (z + (n : ℝ))) := by
  have hm : 0 < min 1 z := lt_min zero_lt_one hz
  have hdom : Summable (fun n : ℕ ↦ |z - 1| / (min 1 z * ((n : ℝ) + 1) ^ 2)) := by
    have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
      simpa [one_div] using (summable_nat_add_iff 1).mpr
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    have h3 := h2.mul_left (|z - 1| / min 1 z)
    refine h3.congr fun n ↦ ?_
    have hn1 : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp [hm.ne', hn1]
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hzn : (0 : ℝ) < z + (n : ℝ) := by positivity
  have hlow : min 1 z * ((n : ℝ) + 1) ≤ z + (n : ℝ) := by
    have h1 : min 1 z ≤ 1 := min_le_left _ _
    have h2 : min 1 z ≤ z := min_le_right _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have heq : (1 : ℝ) / ((n : ℝ) + 1) - 1 / (z + (n : ℝ)) =
      (z - 1) / (((n : ℝ) + 1) * (z + (n : ℝ))) := by
    field_simp
    ring
  rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos (mul_pos hn1 hzn)]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
  nlinarith

/-- Series representation of the real digamma function for $z > 0$:
$$\frac{\Gamma'(z)}{\Gamma(z)} = -\gamma - \frac{1}{z}
  + \sum_{n=1}^\infty \left(\frac{1}{n} - \frac{1}{n + z}\right).$$ -/
theorem digamma_eq_series {z : ℝ} (hz : 0 < z) :
    Real.digamma z = -Real.eulerMascheroniConstant - 1 / z +
      ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + z)) := by
  have hne : ∀ m : ℕ, (z : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congr_arg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcg := Complex.digamma_eq_gaussSeries hne
  have hs_real := summable_gauss_series_term z hz
  have hre_tsum : (∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1) - 1 / ((z : ℂ) + (n : ℂ)))).re =
      ∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / (z + (n : ℝ))) := by
    have hof : (fun n : ℕ ↦ ((1 : ℂ) / ((n : ℂ) + 1) - 1 / ((z : ℂ) + (n : ℂ)))) =
        fun n : ℕ ↦ (((1 : ℝ) / ((n : ℝ) + 1) - 1 / (z + (n : ℝ)) : ℝ) : ℂ) := by
      ext n; push_cast; rfl
    rw [hof, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hdig : Real.digamma z = -Real.eulerMascheroniConstant +
      ∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / (z + (n : ℝ))) := by
    have := congr_arg Complex.re hcg
    rw [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re,
      Complex.neg_re, Complex.ofReal_re, hre_tsum] at this
    exact this
  have hpartial : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / (z + (n : ℝ))) =
        (-1 / z + ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + z))) +
        1 / ((N : ℝ) + z) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_zero, Nat.cast_zero, zero_add, add_zero]
      ring
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      push_cast
      ring
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      ((1 : ℝ) / ((n : ℝ) + 1) - 1 / (z + (n : ℝ)))) atTop
      (𝓝 (∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / (z + (n : ℝ))))) :=
    hs_real.hasSum.tendsto_sum_nat
  have hlim2 : Tendsto (fun N : ℕ ↦
      (-1 / z + ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + z))) +
      1 / ((N : ℝ) + z)) atTop
      (𝓝 ((-1 / z + ∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + z))) + 0)) := by
    have hs2 := (summable_digamma_series_term z hz).hasSum.tendsto_sum_nat
    have htail : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + z)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (tendsto_const_nhds.add hs2).add htail
  have heq : ∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / (z + (n : ℝ))) =
      -1 / z + ∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + z)) := by
    have hlim1' : Tendsto (fun N : ℕ ↦
        (-1 / z + ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + z))) +
        1 / ((N : ℝ) + z)) atTop
        (𝓝 (∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / (z + (n : ℝ))))) := by
      simpa only [← hpartial] using hlim1
    have huniq := tendsto_nhds_unique hlim1' hlim2
    simpa using huniq
  rw [hdig, heq]
  ring

/-- Derivative-quotient form of the real digamma series identity for $z > 0$. -/
theorem deriv_Gamma_div_Gamma_eq_series {z : ℝ} (hz : 0 < z) :
    deriv Real.Gamma z / Real.Gamma z = -Real.eulerMascheroniConstant - 1 / z +
      ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + z)) := by
  rw [← digamma_eq_series hz, Real.digamma_def, logDeriv_apply]

/-! ### Mittag-Leffler bounds and monotonicity: disproofs and sharp statements -/

/-- For every $\alpha > 0$, there is no constant $c > 0$ such that
$\|E_\alpha(z)\| \le c / (1 + \|z\|)$ for all $z \in \mathbb{C}$, because
$E_\alpha(x) \ge 1$ on $x \ge 0$. -/
theorem not_mittagLefflerOne_global_bound {α : ℝ} (hα : 0 < α) :
    ¬ (∃ c > 0, ∀ z : ℂ, ‖Complex.mittagLefflerOne α z‖ ≤ c / (1 + ‖z‖)) := by
  rintro ⟨c, hc, hbound⟩
  have hsum := Real.hasSum_mittagLeffler hα 1 c
  have hge : (1 : ℝ) ≤ Real.mittagLefflerOne α c := by
    rw [Real.mittagLefflerOne_def, ← hsum.tsum_eq]
    have h0 := hsum.summable.le_tsum 0 fun j _ ↦
      div_nonneg (pow_nonneg hc.le j) (Real.Gamma_pos_of_pos (by positivity)).le
    simpa [Real.Gamma_one] using h0
  have h1 := hbound (c : ℂ)
  rw [← Complex.ofReal_mittagLefflerOne, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith), abs_of_pos hc] at h1
  have hlt : c / (1 + c) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

/-- Sharpness of the upper bound $\alpha < 2$ on the negative real axis:
for $\alpha = 2$, $E_2(-\xi) = \cos(\sqrt{\xi})$ does not decay as $O(1/(1+\xi))$. -/
theorem not_mittagLefflerOne_two_neg_bound :
    ¬ (∃ C > 0, ∀ ξ : ℝ, 0 ≤ ξ → |Real.mittagLefflerOne 2 (-ξ)| ≤ C / (1 + ξ)) := by
  simpa only [Real.mittagLefflerOne_def] using
    Real.not_exists_abs_mittagLeffler_two_one_neg_le_div_one_add

/-- Sectorial decay bound for the one-parameter Mittag-Leffler function: for $\alpha > 0$ and
$\pi\alpha/2 < r < \min(\pi, \pi\alpha)$, there exists $C > 0$ with
$\|E_\alpha(z)\| \le C / (1 + \|z\|)$ whenever $r \le |\arg z|$. -/
theorem mittagLefflerOne_sectorial_bound {α r : ℝ} (hα : 0 < α)
    (hr₁ : Real.pi * α / 2 < r) (hr₂ : r < min Real.pi (Real.pi * α)) :
    ∃ C > 0, ∀ z : ℂ, r ≤ |Complex.arg z| →
      ‖Complex.mittagLefflerOne α z‖ ≤ C / (1 + ‖z‖) := by
  simpa only [Complex.mittagLefflerOne_def] using
    Complex.exists_norm_mittagLeffler_le_div_one_add_norm hα 1 hr₁ hr₂

/-- Decay bound on the negative real half-line: for $0 < \alpha < 2$, there exists
$C > 0$ such that $|E_\alpha(x)| \le C / (1 + |x|)$ for all $x \le 0$. -/
theorem mittagLefflerOne_neg_bound {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ x : ℝ, x ≤ 0 → |Real.mittagLefflerOne α x| ≤ C / (1 + |x|) := by
  obtain ⟨C, hC, hb⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hα0 hα2 1
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have h1 := hb (-x) (neg_nonneg.mpr hx)
  rw [neg_neg, ← Real.mittagLefflerOne_def, ← abs_of_nonpos hx] at h1
  exact h1

/-- For every $\alpha > 0$, $x \mapsto E_\alpha(x)$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_mittagLefflerOne_Ici {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (Real.mittagLefflerOne α) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact (Real.contDiff_mittagLefflerOne hα).continuous.continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    have hfun : Real.mittagLefflerOne α = Real.mittagLeffler α 1 :=
      funext (Real.mittagLefflerOne_def α)
    have hd : HasDerivAt (Real.mittagLefflerOne α) (Real.prabhakar α (α + 1) 2 x) x := by
      rw [hfun]
      exact Real.hasDerivAt_mittagLeffler hα 1 x
    rw [hd.deriv]
    exact Real.prabhakar_pos hα (by linarith) (by norm_num) (mem_Ioi.mp hx).le

/-- For $0 < \alpha \le 1$, the map $\xi \mapsto E_\alpha(-\xi)$ is strictly decreasing on
$[0, \infty)$. -/
theorem strictAntiOn_mittagLefflerOne_neg_Ici {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    StrictAntiOn (fun ξ : ℝ ↦ Real.mittagLefflerOne α (-ξ)) (Ici 0) := by
  let g : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne α (-(t ^ α))
  have hg_cont : ContinuousOn g (Ici 0) := by
    have hc1 : Continuous (fun t : ℝ ↦ -(t ^ α)) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).neg
    exact ((Real.contDiff_mittagLefflerOne hα0).continuous.comp hc1).continuousOn
  have hg_anti : StrictAntiOn g (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0) hg_cont
    intro t ht
    rw [interior_Ici] at ht
    have hd := Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-1) (mem_Ioi.mp ht)
    have hfun : (fun s : ℝ ↦ Real.mittagLefflerOne α (-1 * s ^ α)) = g := by
      ext s; simp [g]
    rw [hfun] at hd
    rw [hd.deriv]
    have hpos : 0 < t ^ (α - 1) * Real.mittagLeffler α α (-(t ^ α)) :=
      mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _)
        (Real.mittagLeffler_neg_pos hα0 hα1 le_rfl (Real.rpow_nonneg (mem_Ioi.mp ht).le _))
    have heq : -1 * t ^ (α - 1) * Real.mittagLeffler α α (-1 * t ^ α) =
        -(t ^ (α - 1) * Real.mittagLeffler α α (-(t ^ α))) := by ring_nf
    rw [heq]
    linarith
  intro x hx y hy hxy
  dsimp only
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  have hy0 : 0 ≤ y := mem_Ici.mp hy
  have hinv : 0 < α⁻¹ := inv_pos.mpr hα0
  have hpow_lt : x ^ α⁻¹ < y ^ α⁻¹ := Real.rpow_lt_rpow hx0 hxy hinv
  have hgx : g (x ^ α⁻¹) = Real.mittagLefflerOne α (-x) := by
    simp only [g, ← Real.rpow_mul hx0, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  have hgy : g (y ^ α⁻¹) = Real.mittagLefflerOne α (-y) := by
    simp only [g, ← Real.rpow_mul hy0, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  rw [← hgx, ← hgy]
  exact hg_anti (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hy0 _) hpow_lt

/-- For $0 < \alpha \le 1$, $z \mapsto E_\alpha(z)$ is strictly increasing on all of
$\mathbb{R}$. -/
theorem strictMono_mittagLefflerOne {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    StrictMono (Real.mittagLefflerOne α) := by
  intro x y hxy
  by_cases hx : 0 ≤ x
  · exact strictMonoOn_mittagLefflerOne_Ici hα0 hx (hx.trans hxy.le) hxy
  · push Not at hx
    by_cases hy : 0 ≤ y
    · have h1 : Real.mittagLefflerOne α x < Real.mittagLefflerOne α 0 := by
        simpa using strictAntiOn_mittagLefflerOne_neg_Ici hα0 hα1
          (le_refl 0) (neg_nonneg.mpr hx.le) (neg_pos.mpr hx)
      have h2 : Real.mittagLefflerOne α 0 ≤ Real.mittagLefflerOne α y :=
        (strictMonoOn_mittagLefflerOne_Ici hα0).monotoneOn le_rfl hy hy
      exact lt_of_lt_of_le h1 h2
    · push Not at hy
      simpa using strictAntiOn_mittagLefflerOne_neg_Ici hα0 hα1
        (neg_nonneg.mpr hy.le) (neg_nonneg.mpr hx.le) (neg_lt_neg hxy)

/-- For every $0 < \alpha \le 1$, $E_\alpha$ is not antitone on $(-\infty, 0)$, and for
$\alpha = 2$, $E_2$ is neither monotone nor antitone on $(-\infty, 0)$. -/
theorem not_antitoneOn_mittagLefflerOne_Iio :
    (∀ α : ℝ, 0 < α → α ≤ 1 → ¬ AntitoneOn (Real.mittagLefflerOne α) (Iio 0)) ∧
    (¬ MonotoneOn (Real.mittagLefflerOne 2) (Iio 0) ∧
     ¬ AntitoneOn (Real.mittagLefflerOne 2) (Iio 0)) := by
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  refine ⟨fun α hα0 hα1 hanti ↦ ?_, ?_, ?_⟩
  · have hle : Real.mittagLefflerOne α (-1) ≤ Real.mittagLefflerOne α (-2) :=
      hanti (by norm_num : (-2 : ℝ) ∈ Iio 0) (by norm_num : (-1 : ℝ) ∈ Iio 0) (by norm_num)
    have hlt : Real.mittagLefflerOne α (-2) < Real.mittagLefflerOne α (-1) :=
      strictMono_mittagLefflerOne hα0 hα1 (by norm_num)
    linarith
  · intro hmono
    have h1 : Real.mittagLefflerOne 2 (-(Real.pi ^ 2)) = -1 := by
      rw [Real.mittagLefflerOne_def, Real.mittagLeffler_two_one_neg_sq, Real.cos_pi]
    have h2 : Real.mittagLefflerOne 2 (-((2 * Real.pi) ^ 2)) = 1 := by
      rw [Real.mittagLefflerOne_def, Real.mittagLeffler_two_one_neg_sq, Real.cos_two_pi]
    have hle := hmono (mem_Iio.mpr (by nlinarith : -((2 * Real.pi) ^ 2) < 0))
      (mem_Iio.mpr (by linarith : -(Real.pi ^ 2) < 0)) (by nlinarith)
    linarith
  · intro hanti
    have h1 : Real.mittagLefflerOne 2 (-(Real.pi ^ 2)) = -1 := by
      rw [Real.mittagLefflerOne_def, Real.mittagLeffler_two_one_neg_sq, Real.cos_pi]
    have h2 : Real.mittagLefflerOne 2 (-((Real.pi / 2) ^ 2)) = 0 := by
      rw [Real.mittagLefflerOne_def, Real.mittagLeffler_two_one_neg_sq, Real.cos_pi_div_two]
    have hle := hanti (mem_Iio.mpr (by linarith : -(Real.pi ^ 2) < 0))
      (mem_Iio.mpr (by nlinarith : -((Real.pi / 2) ^ 2) < 0)) (by nlinarith)
    linarith

/-! ### Elementary Gamma lower bound and Mittag-Leffler series truncation -/

/-- Elementary uniform lower bound $\Gamma(x) \ge 1/3$ for all $x \ge 1$. -/
theorem one_third_le_Gamma_of_one_le {x : ℝ} (hx : 1 ≤ x) : (1 / 3 : ℝ) ≤ Real.Gamma x := by
  have hx0 : 0 < x := by linarith
  rw [Real.Gamma_eq_integral hx0]
  have hint_all : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (x - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hx0
  have hint_one : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 1) :=
    integrableOn_exp_neg_Ioi 1
  have hsub : Ioi (1 : ℝ) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi zero_le_one
  have h1 : ∫ t in Ioi (1 : ℝ), Real.exp (-t) ≤
      ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1) := by
    refine MeasureTheory.setIntegral_mono_on hint_one (hint_all.mono_set hsub)
      measurableSet_Ioi fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (mem_Ioi.mp ht).le
    have hpow : 1 ≤ t ^ (x - 1) := Real.one_le_rpow ht1 (sub_nonneg.mpr hx)
    nlinarith [Real.exp_pos (-t)]
  have h2 : ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1) := by
    refine MeasureTheory.setIntegral_mono_set hint_all ?_ hsub.eventuallySubset
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
  have hval : ∫ t in Ioi (1 : ℝ), Real.exp (-t) = Real.exp (-1) := by
    have hprim : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := fun t ↦ by
      simpa using ((hasDerivAt_neg t).exp).fun_neg
    have hlim : Tendsto (fun s : ℝ ↦ -Real.exp (-s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).neg
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hprim t) hint_one hlim]
    ring
  have hexp : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  linarith

/-- First-order truncation bound for the Mittag-Leffler series: for $\alpha > 0$ and
$0 \le r < 1$, $|E_\alpha(-r) - (1 - r / \Gamma(\alpha + 1))| \le 3 r^2 / (1 - r)$. -/
theorem abs_mittagLefflerOne_neg_sub_linear_le {α r : ℝ} (hα : 0 < α) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    |Real.mittagLefflerOne α (-r) - (1 - r / Real.Gamma (α + 1))| ≤ 3 * r ^ 2 / (1 - r) := by
  have hsum := Real.hasSum_mittagLeffler hα 1 (-r)
  have htsum : Real.mittagLefflerOne α (-r) =
      ∑' j : ℕ, (-r) ^ j / Real.Gamma (α * j + 1) := by
    rw [Real.mittagLefflerOne_def, hsum.tsum_eq]
  have hs : Summable (fun j : ℕ ↦ (-r) ^ j / Real.Gamma (α * j + 1)) := hsum.summable
  have hsplit := hs.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  have h0 : (-r) ^ 0 / Real.Gamma (α * (0 : ℕ) + 1) = 1 := by simp [Real.Gamma_one]
  have h1 : (-r) ^ 1 / Real.Gamma (α * (1 : ℕ) + 1) = -(r / Real.Gamma (α + 1)) := by
    simp [neg_div]
  have hdiff : Real.mittagLefflerOne α (-r) - (1 - r / Real.Gamma (α + 1)) =
      ∑' k : ℕ, (-r) ^ (k + 2) / Real.Gamma (α * (k + 2 : ℕ) + 1) := by
    rw [htsum, ← hsplit, h0, h1]; ring
  rw [hdiff]
  have hgeo : Summable (fun k : ℕ ↦ 3 * r ^ (k + 2)) :=
    ((summable_geometric_of_lt_one hr0 hr1).comp_injective (add_left_injective 2)).mul_left 3
  have hbound : ∀ k : ℕ, ‖(-r) ^ (k + 2) / Real.Gamma (α * (k + 2 : ℕ) + 1)‖ ≤
      3 * r ^ (k + 2) := by
    intro k
    have hx : 1 ≤ α * (k + 2 : ℕ) + 1 := by
      have : 0 ≤ α * (k + 2 : ℕ) := mul_nonneg hα.le (Nat.cast_nonneg _)
      linarith
    have hG : (1 / 3 : ℝ) ≤ Real.Gamma (α * (k + 2 : ℕ) + 1) := one_third_le_Gamma_of_one_le hx
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg hr0,
      abs_of_pos (lt_of_lt_of_le (by norm_num) hG)]
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hG)]
    nlinarith [pow_nonneg hr0 (k + 2)]
  have hnorm_le := norm_tsum_le_tsum_norm (hgeo.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound)
  have htsum_le := Summable.tsum_le_tsum hbound
    (hgeo.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound) hgeo
  have hgeo_val : ∑' k : ℕ, (3 : ℝ) * r ^ (k + 2) = 3 * r ^ 2 / (1 - r) := by
    have hpow : (fun k : ℕ ↦ (3 : ℝ) * r ^ (k + 2)) = fun k : ℕ ↦ (3 * r ^ 2) * r ^ k := by
      ext k; ring
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    ring
  rw [← Real.norm_eq_abs]
  exact (hnorm_le.trans htsum_le).trans_eq hgeo_val

/-! ### Differentiation of $\alpha \mapsto E_\alpha(-c t^\alpha)$ -/

/-- The auxiliary coefficient $\gamma_j(\alpha) = \gamma + \frac{1}{\alpha j + 1} -
\sum_{n=1}^\infty (\frac{1}{n} - \frac{1}{n + \alpha j + 1})$ appearing in the derivative of
$\alpha \mapsto E_\alpha(-c t^\alpha)$. -/
noncomputable def gammaTerm (α : ℝ) (j : ℕ) : ℝ :=
  Real.eulerMascheroniConstant + 1 / (α * j + 1) -
    ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + (α * j + 1)))

/-- Definitional unfolding of `gammaTerm`. -/
theorem gammaTerm_def (α : ℝ) (j : ℕ) :
    gammaTerm α j = Real.eulerMascheroniConstant + 1 / (α * j + 1) -
      ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + (α * j + 1))) := by
  rfl

/-- Identification $\gamma_j(\alpha) = -\psi(\alpha j + 1)$ for $\alpha > 0$. -/
theorem gammaTerm_eq_neg_digamma {α : ℝ} (hα : 0 < α) (j : ℕ) :
    gammaTerm α j = -Real.digamma (α * j + 1) := by
  have hz : 0 < α * j + 1 := by positivity
  rw [gammaTerm_def, digamma_eq_series hz]
  ring

/-- The order-parameter map $G(\alpha) = E_\alpha(-c t^\alpha)$ for fixed $c, t \in \mathbb{R}$. -/
noncomputable def mittagLefflerOrderMap (c t α : ℝ) : ℝ :=
  Real.mittagLefflerOne α (-c * t ^ α)

/-- Definitional unfolding of `mittagLefflerOrderMap`. -/
theorem mittagLefflerOrderMap_def (c t α : ℝ) :
    mittagLefflerOrderMap c t α = Real.mittagLefflerOne α (-c * t ^ α) := by
  rfl

/-- Ratio limit $\lim_{j \to \infty} \gamma_{j+1}(\alpha) / \gamma_j(\alpha) = 1$ for
$\alpha > 0$. -/
theorem gammaTerm_ratio_tendsto_one {α : ℝ} (hα : 0 < α) :
    Tendsto (fun j : ℕ ↦ gammaTerm α (j + 1) / gammaTerm α j) atTop (𝓝 1) := by
  have hlog_atTop : Tendsto (fun j : ℕ ↦ Real.log (α * (j : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
  have hdig_div : Tendsto (fun j : ℕ ↦ Real.digamma (α * (j : ℝ) + 1) /
      Real.log (α * (j : ℝ) + 1)) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun j : ℕ ↦ (Real.digamma (α * (j : ℝ) + 1) -
        Real.log (α * (j : ℝ) + 1)) / Real.log (α * (j : ℝ) + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hlog_atTop :
        Tendsto (fun j : ℕ ↦ (1 : ℝ) / Real.log (α * (j : ℝ) + 1)) atTop (𝓝 0))
      filter_upwards [hlog_atTop.eventually_gt_atTop 0] with j hj
      have hx : 1 ≤ α * (j : ℝ) + 1 := by
        have : 0 ≤ α * (j : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg _)
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hj]
      refine div_le_div_of_nonneg_right ?_ hj.le
      exact (Real.abs_digamma_sub_log_le (by linarith)).trans
        (div_le_one_of_le₀ hx (by linarith))
    have h1 := hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hlog_atTop.eventually_gt_atTop 0] with j hj
    field_simp [hj.ne']
    ring
  have hlog_ratio : Tendsto (fun j : ℕ ↦ Real.log (α * ((j + 1 : ℕ) : ℝ) + 1) /
      Real.log (α * (j : ℝ) + 1)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun j : ℕ ↦ Real.log (1 + α / (α * (j : ℝ) + 1)) /
        Real.log (α * (j : ℝ) + 1)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun j : ℕ ↦ Real.log (1 + α / (α * (j : ℝ) + 1))) atTop (𝓝 0) := by
        have hq : Tendsto (fun j : ℕ ↦ α / (α * (j : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) + α / (α * (j : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hq
        have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
        simpa [Real.log_one, Function.comp_def] using hcomp
      exact hnum.div_atTop hlog_atTop
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hsub
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hlog_atTop.eventually_gt_atTop 0] with j hj
    have hx : 0 < α * (j : ℝ) + 1 := by positivity
    have hmul : α * ((j + 1 : ℕ) : ℝ) + 1 = (α * (j : ℝ) + 1) * (1 + α / (α * (j : ℝ) + 1)) := by
      push_cast; field_simp [hx.ne']; ring
    rw [hmul, Real.log_mul hx.ne' (by positivity), add_div, div_self hj.ne']
  have hshift := hdig_div.comp (tendsto_add_atTop_nat 1)
  have hprod := (hshift.mul hlog_ratio).div hdig_div one_ne_zero
  simp only [mul_one, div_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hlog_atTop.eventually_gt_atTop 0,
    (hlog_atTop.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop 0] with j hj hj1
  simp only [Pi.div_apply, Function.comp_apply,
    gammaTerm_eq_neg_digamma hα, neg_div_neg_eq]
  have h1 : Real.log (α * ((j + 1 : ℕ) : ℝ) + 1) ≠ 0 := hj1.ne'
  have h2 : Real.log (α * (j : ℝ) + 1) ≠ 0 := hj.ne'
  field_simp [h1, h2]

private lemma hasDerivAt_ml_term {c t α : ℝ} (ht : 0 < t) (hα : 0 < α) (j : ℕ) :
    HasDerivAt (fun a : ℝ ↦ (-c * t ^ a) ^ j / Real.Gamma (a * j + 1))
      ((-c) ^ j * (j : ℝ) * t ^ (α * j) *
        ((Real.log t + gammaTerm α j) / Real.Gamma (α * j + 1))) α := by
  have hfun : (fun a : ℝ ↦ (-c * t ^ a) ^ j / Real.Gamma (a * j + 1)) =
      fun a : ℝ ↦ (-c) ^ j * (t ^ (a * j) * (Real.Gamma (a * j + 1))⁻¹) := by
    ext a
    rw [mul_pow, ← Real.rpow_natCast (t ^ a), ← Real.rpow_mul ht.le, div_eq_mul_inv, mul_assoc]
  rw [hfun]
  have hd_lin : HasDerivAt (fun a : ℝ ↦ a * (j : ℝ)) (j : ℝ) α := by
    simpa using (hasDerivAt_id α).mul_const (j : ℝ)
  have hd_lin1 : HasDerivAt (fun a : ℝ ↦ a * (j : ℝ) + 1) (j : ℝ) α := hd_lin.add_const 1
  have hd_pow : HasDerivAt (fun a : ℝ ↦ t ^ (a * (j : ℝ)))
      (t ^ (α * (j : ℝ)) * Real.log t * (j : ℝ)) α := by
    have hexp_eq : (fun a : ℝ ↦ t ^ (a * (j : ℝ))) =
        fun a : ℝ ↦ Real.exp (Real.log t * (a * (j : ℝ))) := by
      ext a
      rw [Real.rpow_def_of_pos ht]
    rw [hexp_eq]
    have hd1 := (hd_lin.const_mul (Real.log t)).exp
    refine hd1.congr_deriv ?_
    rw [← Real.rpow_def_of_pos ht]
    ring
  have hne : ∀ m : ℕ, α * (j : ℝ) + 1 ≠ -(m : ℝ) := fun m hm ↦ by
    have : 0 < α * (j : ℝ) + 1 := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGpos : 0 < Real.Gamma (α * (j : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hd_Gamma : HasDerivAt Real.Gamma
      (Real.Gamma (α * (j : ℝ) + 1) * Real.digamma (α * (j : ℝ) + 1)) (α * (j : ℝ) + 1) := by
    have hdiff : DifferentiableAt ℝ Real.Gamma (α * (j : ℝ) + 1) :=
      Real.differentiableAt_Gamma hne
    have h1 := hdiff.hasDerivAt
    have h2 : deriv (Real.log ∘ Real.Gamma) (α * (j : ℝ) + 1) =
        deriv Real.Gamma (α * (j : ℝ) + 1) / Real.Gamma (α * (j : ℝ) + 1) := by
      have hc := (Real.hasDerivAt_log hGpos.ne').comp (α * (j : ℝ) + 1) h1
      rw [hc.deriv, inv_mul_eq_div]
    rw [← Real.digamma_eq_deriv_log_Gamma hne] at h2
    have h3 : deriv Real.Gamma (α * (j : ℝ) + 1) =
        Real.Gamma (α * (j : ℝ) + 1) * Real.digamma (α * (j : ℝ) + 1) := by
      field_simp [hGpos.ne'] at h2 ⊢
      linarith
    rwa [h3] at h1
  have hd_Gcomp : HasDerivAt (fun a : ℝ ↦ Real.Gamma (a * (j : ℝ) + 1))
      (Real.Gamma (α * (j : ℝ) + 1) * Real.digamma (α * (j : ℝ) + 1) * (j : ℝ)) α := by
    simpa [Function.comp_def] using hd_Gamma.comp α hd_lin1
  have hd_inv : HasDerivAt (fun a : ℝ ↦ (Real.Gamma (a * (j : ℝ) + 1))⁻¹)
      (-(Real.Gamma (α * (j : ℝ) + 1) * Real.digamma (α * (j : ℝ) + 1) * (j : ℝ)) /
        Real.Gamma (α * (j : ℝ) + 1) ^ 2) α :=
    hd_Gcomp.inv hGpos.ne'
  have hd_prod := (hd_pow.mul hd_inv).const_mul ((-c) ^ j)
  refine hd_prod.congr_deriv ?_
  rw [gammaTerm_eq_neg_digamma hα j]
  field_simp [hGpos.ne']

private lemma factorial_mul_Gamma_le {k : ℕ} {r : ℝ} (hr : 1 ≤ r) :
    (k.factorial : ℝ) * Real.Gamma r ≤ Real.Gamma (r + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrk : r + (k : ℝ) ≠ 0 := by positivity
    have heq : r + ((k + 1 : ℕ) : ℝ) = (r + (k : ℝ)) + 1 := by push_cast; ring
    rw [heq, Real.Gamma_add_one hrk, Nat.factorial_succ]
    push_cast
    have h1 : ((k : ℝ) + 1) ≤ r + (k : ℝ) := by linarith
    nlinarith [Real.Gamma_pos_of_pos (by positivity : 0 < r + (k : ℝ)),
      Real.Gamma_pos_of_pos (by positivity : 0 < r),
      Nat.cast_nonneg (α := ℝ) k.factorial]

private lemma summable_ml_deriv_bound {c t a b : ℝ} (hc : 0 < c) (ht : 0 < t)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ j : ℕ, ∀ α ∈ Icc a b,
        ‖(-c) ^ j * (j : ℝ) * t ^ (α * j) *
          ((Real.log t + gammaTerm α j) / Real.Gamma (α * j + 1))‖ ≤ u j := by
  have hb : 0 < b := ha.trans_le hab
  let M : ℝ := max 1 t
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMt : t ≤ M := le_max_right _ _
  have hMpos : 0 < M := by linarith
  let R : ℝ := c * M ^ b
  have hR : 0 ≤ R := by positivity
  let C : ℝ := 3 * (|Real.log t| + b + 2)
  have hC : 0 ≤ C := by positivity
  let u : ℕ → ℝ := fun j ↦
    C * ((j : ℝ) + 1) ^ 2 * R ^ j / ((Nat.floor (a * j)).factorial : ℝ)
  refine ⟨u, ?_, ?_⟩
  · have hratio : Tendsto (fun j : ℕ ↦ u j / (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
      let q : ℕ := Nat.ceil a⁻¹ + 1
      have hq : 1 ≤ q := by omega
      have hqa : 1 ≤ a * (q : ℝ) := by
        have h1 : a⁻¹ ≤ (Nat.ceil a⁻¹ : ℝ) := Nat.le_ceil a⁻¹
        have h2 : (Nat.ceil a⁻¹ : ℝ) ≤ (q : ℝ) := by simp [q]
        calc (1 : ℝ) = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
          _ ≤ a * (q : ℝ) := mul_le_mul_of_nonneg_left (h1.trans h2) ha.le
      let B : ℝ := (2 * R + 1) ^ q
      have hB : 1 ≤ B := one_le_pow₀ (by linarith)
      have hsub : ∀ j : ℕ, (2 * R) ^ j ≤ B * B ^ (Nat.floor (a * j)) := by
        intro j
        have hjm : (j : ℝ) ≤ (q : ℝ) * ((Nat.floor (a * j) : ℝ) + 1) := by
          have hlt : a * (j : ℝ) < (Nat.floor (a * j) : ℝ) + 1 := Nat.lt_floor_add_one _
          have h1 : a * (j : ℝ) ≤ a * (q : ℝ) * ((Nat.floor (a * j) : ℝ) + 1) := by
            have := mul_le_mul_of_nonneg_right hqa
              (by positivity : (0 : ℝ) ≤ (Nat.floor (a * j) : ℝ) + 1)
            nlinarith
          nlinarith
        have hjm_nat : j ≤ q * (Nat.floor (a * j) + 1) := by
          exact_mod_cast hjm
        calc (2 * R) ^ j
            ≤ (2 * R + 1) ^ j := pow_le_pow_left₀ (by linarith) (by linarith) j
          _ ≤ (2 * R + 1) ^ (q * (Nat.floor (a * j) + 1)) :=
              pow_le_pow_right₀ (by linarith) hjm_nat
          _ = B ^ (Nat.floor (a * j) + 1) := by rw [pow_mul]
          _ = B * B ^ (Nat.floor (a * j)) := by rw [pow_succ, mul_comm]
      have hfac_lim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2) ^ 2 * B ^ m / (m.factorial : ℝ))
          atTop (𝓝 0) := by
        have h2B : Tendsto (fun m : ℕ ↦ (2 * B) ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
          FloorSemiring.tendsto_pow_div_factorial_atTop (2 * B)
        have hpoly : ∀ᶠ m : ℕ in atTop, ((m : ℝ) + 2) ^ 2 ≤ (2 : ℝ) ^ m := by
          have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
          have hsh := hlim.comp (tendsto_add_atTop_nat 2)
          filter_upwards [hsh.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with m hm
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat] at hm
          rw [div_lt_iff₀ (by positivity)] at hm
          have hpow : (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by ring
          linarith
        refine squeeze_zero' (Eventually.of_forall fun m ↦ by positivity) ?_ h2B
        filter_upwards [hpoly] with m hm
        have h1 : ((m : ℝ) + 2) ^ 2 * B ^ m ≤ (2 * B) ^ m := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hm (pow_nonneg (by linarith) m)
        exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
      have hfloor_atTop : Tendsto (fun j : ℕ ↦ Nat.floor (a * (j : ℝ))) atTop atTop :=
        tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop)
      have hdom := (hfac_lim.comp hfloor_atTop).const_mul (C * (q : ℝ) ^ 2 * B)
      rw [mul_zero] at hdom
      refine squeeze_zero' (Eventually.of_forall fun j ↦ by positivity) ?_ hdom
      filter_upwards with j
      have hjm : (j : ℝ) + 1 ≤ (q : ℝ) * ((Nat.floor (a * j) : ℝ) + 2) := by
        have hlt : a * (j : ℝ) < (Nat.floor (a * j) : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1 : a * (j : ℝ) ≤ a * (q : ℝ) * ((Nat.floor (a * j) : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_right hqa
            (by positivity : (0 : ℝ) ≤ (Nat.floor (a * j) : ℝ) + 1)
          nlinarith
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        nlinarith
      have hsq : ((j : ℝ) + 1) ^ 2 ≤ (q : ℝ) ^ 2 * ((Nat.floor (a * j) : ℝ) + 2) ^ 2 := by
        have := sq_le_sq' (by nlinarith) hjm
        linarith [mul_pow (q : ℝ) ((Nat.floor (a * j) : ℝ) + 2) 2]
      have hdiv_eq : u j / (1 / 2 : ℝ) ^ j =
          C * ((j : ℝ) + 1) ^ 2 * (2 * R) ^ j / ((Nat.floor (a * j)).factorial : ℝ) := by
        simp only [u, div_div, one_div, inv_pow]
        field_simp
        ring
      rw [hdiv_eq]
      simp only [Function.comp_apply]
      have hnum : C * ((j : ℝ) + 1) ^ 2 * (2 * R) ^ j ≤
          C * (q : ℝ) ^ 2 * B * (((Nat.floor (a * j) : ℝ) + 2) ^ 2 * B ^ Nat.floor (a * j)) := by
        have h1 := hsub j
        have h2 : C * ((j : ℝ) + 1) ^ 2 ≤ C * ((q : ℝ) ^ 2 * ((Nat.floor (a * j) : ℝ) + 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hC
        have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
        linarith
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
    have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hgeom.of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hratio.eventually_lt_const zero_lt_one] with j hj
    have hu_nonneg : 0 ≤ u j := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hu_nonneg]
    exact ((div_lt_one (by positivity)).mp hj).le
  · intro j α hα
    have hα0 : 0 < α := lt_of_lt_of_le ha hα.1
    have hGpos : 0 < Real.Gamma (α * j + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hG_low : ((Nat.floor (a * j)).factorial : ℝ) / 3 ≤ Real.Gamma (α * j + 1) := by
      let m : ℕ := Nat.floor (a * j)
      have hm_le : (m : ℝ) ≤ α * j :=
        (Nat.floor_le (mul_nonneg ha.le (Nat.cast_nonneg j))).trans
          (mul_le_mul_of_nonneg_right hα.1 (Nat.cast_nonneg j))
      have hr_ge : 1 ≤ (α * j - m) + 1 := by linarith
      have hmain := factorial_mul_Gamma_le (k := m) hr_ge
      have harg : (α * j - m) + 1 + (m : ℝ) = α * j + 1 := by ring
      rw [harg] at hmain
      have hG3 := one_third_le_Gamma_of_one_le hr_ge
      have hfac_nonneg : (0 : ℝ) ≤ (m.factorial : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hdig_bound : |gammaTerm α j| ≤ (b + 2) * ((j : ℝ) + 1) := by
      rw [gammaTerm_eq_neg_digamma hα0 j, abs_neg]
      have hx1 : 1 ≤ α * j + 1 := by
        have : 0 ≤ α * j := mul_nonneg hα0.le (Nat.cast_nonneg j)
        linarith
      have hdiff := Real.abs_digamma_sub_log_le (by linarith : 0 < α * j + 1)
      have hlog_le : |Real.log (α * j + 1)| ≤ α * j := by
        rw [abs_of_nonneg (Real.log_nonneg hx1)]
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < α * j + 1)]
      have htri : |Real.digamma (α * j + 1)| ≤ |Real.digamma (α * j + 1) - Real.log (α * j + 1)| +
          |Real.log (α * j + 1)| := by
        simpa using abs_add_le (Real.digamma (α * j + 1) - Real.log (α * j + 1))
          (Real.log (α * j + 1))
      have hinv : 1 / (α * j + 1) ≤ 1 := div_le_one_of_le₀ hx1 (by linarith)
      have hab_j : α * (j : ℝ) ≤ b * (j : ℝ) :=
        mul_le_mul_of_nonneg_right hα.2 (Nat.cast_nonneg j)
      nlinarith [Nat.cast_nonneg (α := ℝ) j, hb]
    have ht_pow : t ^ (α * j) ≤ (M ^ b) ^ j := by
      calc t ^ (α * j)
          ≤ M ^ (α * j) := Real.rpow_le_rpow ht.le hMt (mul_nonneg hα0.le (Nat.cast_nonneg j))
        _ ≤ M ^ (b * j) := Real.rpow_le_rpow_of_exponent_le hM1
            (mul_le_mul_of_nonneg_right hα.2 (Nat.cast_nonneg j))
        _ = (M ^ b) ^ j := by rw [Real.rpow_mul hMpos.le, Real.rpow_natCast]
    have hfac_pos : (0 : ℝ) < ((Nat.floor (a * j)).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg,
      abs_of_pos hc, abs_of_nonneg (Nat.cast_nonneg j),
      abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos hGpos]
    have hsum_abs : |Real.log t + gammaTerm α j| ≤ (|Real.log t| + b + 2) * ((j : ℝ) + 1) := by
      have h1 := abs_add_le (Real.log t) (gammaTerm α j)
      have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      nlinarith [abs_nonneg (Real.log t)]
    have hnum_le : c ^ j * (j : ℝ) * t ^ (α * j) * |Real.log t + gammaTerm α j| ≤
        (|Real.log t| + b + 2) * ((j : ℝ) + 1) ^ 2 * R ^ j := by
      have hR_eq : R ^ j = c ^ j * (M ^ b) ^ j := mul_pow c (M ^ b) j
      rw [hR_eq]
      have hcj : 0 ≤ c ^ j := pow_nonneg hc.le j
      have hj_le : (j : ℝ) ≤ (j : ℝ) + 1 := by linarith
      have hprod1 : c ^ j * t ^ (α * j) ≤ c ^ j * (M ^ b) ^ j :=
        mul_le_mul_of_nonneg_left ht_pow hcj
      have hprod2 : (j : ℝ) * |Real.log t + gammaTerm α j| ≤
          (|Real.log t| + b + 2) * ((j : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) j, abs_nonneg (Real.log t + gammaTerm α j)]
      nlinarith [mul_le_mul hprod1 hprod2 (by positivity) (by positivity)]
    have hnum_nonneg : 0 ≤ (|Real.log t| + b + 2) * ((j : ℝ) + 1) ^ 2 * R ^ j := by
      have h1 : 0 ≤ |Real.log t| + b + 2 := by linarith [abs_nonneg (Real.log t), hb]
      positivity
    calc c ^ j * (j : ℝ) * t ^ (α * j) * (|Real.log t + gammaTerm α j| / Real.Gamma (α * j + 1))
        = (c ^ j * (j : ℝ) * t ^ (α * j) * |Real.log t + gammaTerm α j|) /
            Real.Gamma (α * j + 1) := by ring
      _ ≤ ((|Real.log t| + b + 2) * ((j : ℝ) + 1) ^ 2 * R ^ j) /
            (((Nat.floor (a * j)).factorial : ℝ) / 3) :=
          div_le_div₀ hnum_nonneg hnum_le (by positivity) hG_low
      _ = u j := by simp only [u, C]; ring

/-- Summability of the termwise derivative series of $\alpha \mapsto E_\alpha(-c t^\alpha)$ for
$\alpha > 0$ and $c, t > 0$. -/
theorem summable_mittagLefflerOrderMap_deriv_term {c t α : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hα0 : 0 < α) :
    Summable (fun j : ℕ ↦ (-c) ^ j * (j : ℝ) * t ^ (α * j) *
      ((Real.log t + gammaTerm α j) / Real.Gamma (α * j + 1))) := by
  obtain ⟨u, hu, hbound⟩ := summable_ml_deriv_bound hc ht hα0 (le_refl α)
  exact Summable.of_norm_bounded hu fun j ↦ hbound j α ⟨le_rfl, le_rfl⟩

/-- For $c, t > 0$ and $\alpha \in (0, 1)$, the function $G(\alpha) = E_\alpha(-c t^\alpha)$ is
differentiable at $\alpha$ with derivative
$$G'(\alpha) = \sum_{j=1}^\infty (-c)^j j t^{\alpha j}
  \frac{\ln(t) + \gamma_j}{\Gamma(\alpha j + 1)},$$
where the $j = 0$ term vanishes identically. -/
theorem hasDerivAt_mittagLefflerOrderMap {c t α : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hα0 : 0 < α) (hα1 : α < 1) :
    HasDerivAt (mittagLefflerOrderMap c t)
      (∑' j : ℕ, (-c) ^ j * (j : ℝ) * t ^ (α * j) *
        ((Real.log t + gammaTerm α j) / Real.Gamma (α * j + 1))) α := by
  let a : ℝ := α / 2
  let b : ℝ := (α + 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hα_mem : α ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  obtain ⟨u, hu, hbound⟩ := summable_ml_deriv_bound hc ht ha hab
  have hsum_tsum := hasDerivAt_tsum_of_isPreconnected
    (g := fun j a ↦ (-c * t ^ a) ^ j / Real.Gamma (a * j + 1))
    (g' := fun j a ↦ (-c) ^ j * (j : ℝ) * t ^ (a * j) *
      ((Real.log t + gammaTerm a j) / Real.Gamma (a * j + 1)))
    (t := Ioo a b) (u := u) (y₀ := α) (y := α)
    hu isOpen_Ioo isPreconnected_Ioo
    (fun j y hy ↦ hasDerivAt_ml_term ht (lt_trans ha hy.1) j)
    (fun j y hy ↦ hbound j y ⟨hy.1.le, hy.2.le⟩)
    hα_mem
    (Real.hasSum_mittagLeffler hα0 1 (-c * t ^ α)).summable
    hα_mem
  refine hsum_tsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hα_mem] with y hy
  have hy0 : 0 < y := lt_trans ha hy.1
  rw [mittagLefflerOrderMap_def, Real.mittagLefflerOne_def,
    (Real.hasSum_mittagLeffler hy0 1 (-c * t ^ y)).tsum_eq]

private lemma continuousAt_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    ContinuousAt Real.digamma x := by
  have hc_an : AnalyticAt ℂ Complex.Gamma (x : ℂ) := by
    have hhol : DifferentiableOn ℂ Complex.Gamma (Metric.ball (x : ℂ) (x / 2)) := by
      intro w hw
      refine (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
      intro m hm
      have hdist : ‖w - (x : ℂ)‖ < x / 2 := by
        rw [← dist_eq_norm]
        exact Metric.mem_ball.mp hw
      have hre := (Complex.abs_re_le_norm (w - (x : ℂ))).trans_lt hdist
      rw [hm] at hre
      simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.ofReal_re] at hre
      have := (abs_lt.mp hre).1
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hhol.analyticAt (Metric.ball_mem_nhds _ (half_pos hx))
  have hr_an : AnalyticAt ℝ Real.Gamma x := by
    have h1 : AnalyticAt ℝ (fun y : ℝ ↦ (Complex.Gamma (y : ℂ)).re) x :=
      (Complex.reCLM.analyticAt _).comp
        (hc_an.restrictScalars.comp (Complex.ofRealCLM.analyticAt _))
    exact h1.congr (Eventually.of_forall fun y : ℝ ↦ by
      simp only [Complex.Gamma_ofReal, Complex.ofReal_re])
  have hGpos : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have hdiv : ContinuousAt (fun y : ℝ ↦ deriv Real.Gamma y / Real.Gamma y) x :=
    hr_an.deriv.continuousAt.div hr_an.continuousAt hGpos
  refine hdiv.congr (Eventually.of_forall fun y ↦ ?_)
  rw [Real.digamma_def, logDeriv_apply]

/-- $C^1$ regularity of $G(\alpha) = E_\alpha(-c t^\alpha)$ on $(0, 1)$ for $c, t > 0$. -/
theorem contDiffOn_one_mittagLefflerOrderMap {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    ContDiffOn ℝ 1 (mittagLefflerOrderMap c t) (Ioo 0 1) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun α hα ↦
    (hasDerivAt_mittagLefflerOrderMap hc ht hα.1 hα.2).differentiableAt.differentiableWithinAt,
    ?_⟩
  refine ContinuousOn.congr ?_ (fun α hα ↦ derivWithin_of_isOpen isOpen_Ioo hα)
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro ⟨α, hα⟩
  have hα0 : 0 < α := hα.1
  have hα1 : α < 1 := hα.2
  let a : ℝ := α / 2
  let b : ℝ := (α + 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  obtain ⟨u, hu, hbound⟩ := summable_ml_deriv_bound hc ht ha hab
  have hterm_cont : ∀ j : ℕ, ContinuousOn
      (fun y : ℝ ↦ (-c) ^ j * (j : ℝ) * t ^ (y * j) *
        ((Real.log t + gammaTerm y j) / Real.Gamma (y * j + 1))) (Icc a b) := by
    intro j
    have hpow : ContinuousOn (fun y : ℝ ↦ t ^ (y * (j : ℝ))) (Icc a b) :=
      (continuous_const.rpow (continuous_id.mul continuous_const)
        (fun _ ↦ Or.inl ht.ne')).continuousOn
    have hlin_cont : Continuous (fun y : ℝ ↦ y * (j : ℝ) + 1) :=
      (continuous_id.mul continuous_const).add continuous_const
    have hG_cont : ContinuousOn (fun y : ℝ ↦ Real.Gamma (y * (j : ℝ) + 1)) (Icc a b) := by
      intro y hy
      have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
      have hne : ∀ m : ℕ, y * (j : ℝ) + 1 ≠ -(m : ℝ) := fun m hm ↦ by
        have : 0 < y * (j : ℝ) + 1 := by positivity
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hcomp : ContinuousAt (fun z : ℝ ↦ Real.Gamma (z * (j : ℝ) + 1)) y :=
        ContinuousAt.comp (g := Real.Gamma) (f := fun z : ℝ ↦ z * (j : ℝ) + 1)
          (Real.differentiableAt_Gamma hne).continuousAt (hlin_cont.continuousAt (x := y))
      exact hcomp.continuousWithinAt
    have hdig_cont : ContinuousOn (fun y : ℝ ↦ gammaTerm y j) (Icc a b) := by
      have heq : EqOn (fun y : ℝ ↦ gammaTerm y j)
          (fun y : ℝ ↦ -Real.digamma (y * (j : ℝ) + 1)) (Icc a b) :=
        fun y hy ↦ gammaTerm_eq_neg_digamma (lt_of_lt_of_le ha hy.1) j
      refine ContinuousOn.congr ?_ heq
      intro y hy
      have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
      have hcdig : ContinuousAt (fun z : ℝ ↦ -Real.digamma z) (y * (j : ℝ) + 1) :=
        (continuousAt_digamma_of_pos (by positivity : 0 < y * (j : ℝ) + 1)).neg
      have hcomp : ContinuousAt (fun z : ℝ ↦ -Real.digamma (z * (j : ℝ) + 1)) y :=
        ContinuousAt.comp (g := fun z : ℝ ↦ -Real.digamma z) (f := fun z : ℝ ↦ z * (j : ℝ) + 1)
          hcdig (hlin_cont.continuousAt (x := y))
      exact hcomp.continuousWithinAt
    refine (((continuousOn_const.mul continuousOn_const).mul hpow).mul
      ((continuousOn_const.add hdig_cont).div hG_cont fun y hy ↦ ?_))
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hunif := tendstoUniformlyOn_tsum hu hbound
  have hsum_cont : ContinuousOn (fun y : ℝ ↦ ∑' j : ℕ, (-c) ^ j * (j : ℝ) * t ^ (y * j) *
      ((Real.log t + gammaTerm y j) / Real.Gamma (y * j + 1))) (Icc a b) := by
    refine hunif.continuousOn (Frequently.of_forall fun s ↦ ?_)
    classical
    induction s using Finset.induction with
    | empty => simpa using continuousOn_const
    | @insert j s' hj ih =>
      have hfun : (fun y : ℝ ↦ ∑ k ∈ insert j s', (-c) ^ k * (k : ℝ) * t ^ (y * k) *
          ((Real.log t + gammaTerm y k) / Real.Gamma (y * k + 1))) =
          fun y : ℝ ↦ ((-c) ^ j * (j : ℝ) * t ^ (y * j) *
            ((Real.log t + gammaTerm y j) / Real.Gamma (y * j + 1))) +
            ∑ k ∈ s', (-c) ^ k * (k : ℝ) * t ^ (y * k) *
              ((Real.log t + gammaTerm y k) / Real.Gamma (y * k + 1)) := by
        ext y; exact Finset.sum_insert hj
      rw [hfun]
      exact (hterm_cont j).add ih
  have hnhds : Icc a b ∈ 𝓝 α := Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  have hca_sum : ContinuousAt (fun y : ℝ ↦ ∑' j : ℕ, (-c) ^ j * (j : ℝ) * t ^ (y * j) *
      ((Real.log t + gammaTerm y j) / Real.Gamma (y * j + 1))) α :=
    hsum_cont.continuousAt hnhds
  have hca_deriv : ContinuousAt (deriv (mittagLefflerOrderMap c t)) α := by
    refine hca_sum.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hα] with y hy
    exact (hasDerivAt_mittagLefflerOrderMap hc ht hy.1 hy.2).deriv.symm
  exact hca_deriv.comp continuous_subtype_val.continuousAt

end Papers.arxiv_2111_13017
