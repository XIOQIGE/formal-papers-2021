module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Aceto, Paolo Novati, "Exponentially
   convergent trapezoidal rules to approximate fractional powers of operators", arXiv:2107.05860
   (v1), https://arxiv.org/abs/2107.05860, DOI: https://doi.org/10.1007/s10915-022-01837-4.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_05860.DoubleExpScalar

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Double-Exponential Minimax Analysis and Scalar Error Asymptotics (Section 4.4)

This module formalizes the minimax scalar error analysis from Section 4.4 (lines 847–1046) of
Lidia Aceto and Paolo Novati, *"Exponentially convergent trapezoidal rules to approximate fractional
powers of operators"* (`arXiv:2107.05860v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_05860.deXi_gt_two`, `deXi_le_of_le_substrip`,
  `cos_mul_cos_sin_bounds_on_substrip`, `tendsto_deXi_nhdsGT_zero`: exact substrip bounds
  $2 < \xi(d) \le \xi(r\pi/2)$ on $0 < d \le r\pi/2$ and $\lim_{d \to 0^+} \xi(d) = 2$.
* `Papers.arxiv_2107_05860.deErrorFactor_pos`, `deErrorFactor_self_eq`,
  `tendsto_deErrorFactor_atTop_lam`: positivity, $\lambda = \tau$ evaluation, and $\lambda \to
  +\infty$ decay of $\varphi(\lambda, \tau)$.
* `Papers.arxiv_2107_05860.deC1`, `deC2`, `deQ`, `deAsympErr`, `hasDerivAt_deAsympErr`,
  `deriv_deAsympErr_eq_zero_iff`: asymptotic error model (``) and exact critical-point
  derivative equation (``).
* `Papers.arxiv_2107_05860.deApproxLocalMax`, `deSn`, `deApproxLocalMax_eq_deSn`,
  `tendsto_deStripWidth_approxLocalMax_div`, `deStepCond_asymp_le_third_sqrt`,
  `eventually_deStepCond_approxLocalMax`: approximate local maximum (``), strip-width
  asymptotic (``), and step-size condition (``).
* `Papers.arxiv_2107_05860.tendsto_log_div_log_sn`, `tendsto_log_deErrorFactor_exp_sn_ray`,
  `tendsto_log_deErrorFactor_approxLocalMax`, `tendsto_log_deErrorFactor_one_of_slow_tau`,
  `tendsto_log_deErrorFactor_one_of_sn_tau`: logarithmic error asymptotics at $\lambda^*$
  (``) and at $\lambda = 1$ (``).

## Source correspondence

* `Aceto_Novati_ArXiv2021.tex` L849–895 (``, ``): `deXi` and
  `deErrorFactor` bounds and limits.
* `Aceto_Novati_ArXiv2021.tex` L897–962 (``, ``, ``,
  ``): `deC1`, `deC2`, `deQ`, `deAsympErr`, `hasDerivAt_deAsympErr`,
  `deApproxLocalMax`, and step-size bounds.
* `Aceto_Novati_ArXiv2021.tex` L966–1046 (``, ``, ``):
  `deSn`, `tendsto_log_div_log_sn`, `tendsto_log_deErrorFactor_approxLocalMax`,
  `tendsto_log_deErrorFactor_one_of_slow_tau`, `tendsto_log_deErrorFactor_one_of_sn_tau`.

## Formalization Notes

* All inequalities using `\le` in Section 4.4 (specifically L888–894) hold verbatim.
* In Section 4.4.3 (L1042), dropping $-\ln(\ln \tau)$ from $\ln(c_2 n) - \ln(\ln \tau)$ yields
  exponent $-s_n^2 / \ln \tau$ when $\ln(\ln \tau) = o(\ln n)$
  (`tendsto_log_deErrorFactor_one_of_slow_tau`), whereas along $\tau_n = \exp(c s_n)$ (as in
  Section 4.5) one has $\ln(\ln \tau_n) / \ln(c_2 n) \to 1/2$, giving limit $-2 s_n^2 / \ln \tau_n$
  (`tendsto_log_deErrorFactor_one_of_sn_tau`).
-/

public section

namespace Papers.arxiv_2107_05860

open Filter Set
open scoped Topology

/-! ### Section 4.4: `deXi` and `deErrorFactor` bounds and limits -/

theorem deXi_zero : deXi 0 = 2 := by
  simp [deXi_apply]

/-- For $0 < d < \pi / 2$, the strip prefactor satisfies $\xi(d) > 2$. -/
theorem deXi_gt_two {d : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2) : 2 < deXi d := by
  rw [deXi_apply]
  have hcos1 : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd⟩
  have hcos1_lt : Real.cos d < 1 :=
    Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨hd0.le, by linarith [Real.pi_pos]⟩ hd0
  have hsin_pos : 0 < Real.sin d :=
    Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin d < 1 := Real.sin_pi_div_two ▸
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hd.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hd
  have harg_lt : Real.pi / 2 * Real.sin d < Real.pi / 2 :=
    mul_lt_of_lt_one_right (half_pos Real.pi_pos) hsin_lt
  have hcos2 : 0 < Real.cos (Real.pi / 2 * Real.sin d) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hsin_pos], harg_lt⟩
  have hprod_pos : 0 < Real.cos d * Real.cos (Real.pi / 2 * Real.sin d) := mul_pos hcos1 hcos2
  have hprod_lt : Real.cos d * Real.cos (Real.pi / 2 * Real.sin d) < 1 :=
    (mul_le_of_le_one_right hcos1.le (Real.cos_le_one _)).trans_lt hcos1_lt
  exact (lt_div_iff₀ hprod_pos).mpr (by linarith)

/-- Monotonicity of $\xi(d)$ on $[0, \pi / 2)$. -/
theorem deXi_le_of_le {d y : ℝ} (hd0 : 0 ≤ d) (hdy : d ≤ y) (hy : y < Real.pi / 2) :
    deXi d ≤ deXi y := by
  rw [deXi_apply, deXi_apply]
  have hcos_y : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy⟩
  have hcos_le : Real.cos y ≤ Real.cos d :=
    Real.antitoneOn_cos ⟨hd0, by linarith [Real.pi_pos]⟩
      ⟨hd0.trans hdy, by linarith [Real.pi_pos]⟩ hdy
  have hsin_le : Real.sin d ≤ Real.sin y :=
    Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], hdy.trans hy.le⟩
      ⟨by linarith [Real.pi_pos], hy.le⟩ hdy
  have hsin_nn : 0 ≤ Real.sin d :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [Real.pi_pos])
  have hsin_y_lt : Real.sin y < 1 := Real.sin_pi_div_two ▸
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hy.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hy
  have hcos2_y : 0 < Real.cos (Real.pi / 2 * Real.sin y) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos2_le : Real.cos (Real.pi / 2 * Real.sin y) ≤ Real.cos (Real.pi / 2 * Real.sin d) :=
    Real.antitoneOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
  exact div_le_div_of_nonneg_left two_pos.le (mul_pos hcos_y hcos2_y)
    (mul_le_mul hcos_le hcos2_le hcos2_y.le (hcos_y.le.trans hcos_le))

/-- On $0 < d \le r\pi/2$ ($0 < r < 1$), $2 < \xi(d) \le \xi(r\pi/2)$. -/
theorem deXi_le_of_le_substrip {r d : ℝ} (hr1 : r < 1) (hd0 : 0 < d) (hd : d ≤ r * Real.pi / 2) :
    2 < deXi d ∧ deXi d ≤ deXi (r * Real.pi / 2) := by
  have hrpi : r * Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  exact ⟨deXi_gt_two hd0 (hd.trans_lt hrpi), deXi_le_of_le hd0.le hd hrpi⟩

/-- Exact Section 4.4 L888–894 bounds: for $0 < r < 1$ and $0 < d \le r\pi/2$,
$0 < C \le \cos d \cos(\frac{\pi}{2}\sin d) < 1$ and $2 < \xi(d) \le 2/C$ with
$C = \cos(r\pi/2)\cos(\frac{\pi}{2}\sin(r\pi/2))$. -/
theorem cos_mul_cos_sin_bounds_on_substrip {r d : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hd0 : 0 < d) (hd : d ≤ r * Real.pi / 2) :
    let C := Real.cos (r * Real.pi / 2) * Real.cos (Real.pi / 2 * Real.sin (r * Real.pi / 2))
    0 < C ∧ C ≤ Real.cos d * Real.cos (Real.pi / 2 * Real.sin d) ∧
      Real.cos d * Real.cos (Real.pi / 2 * Real.sin d) < 1 ∧ 2 < deXi d ∧ deXi d ≤ 2 / C := by
  intro C
  have hrpi_pos : 0 < r * Real.pi / 2 := by positivity
  have hrpi_lt : r * Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hcos_r : 0 < Real.cos (r * Real.pi / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hrpi_lt⟩
  have hsin_r_nn : 0 ≤ Real.sin (r * Real.pi / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hrpi_pos.le (by linarith [Real.pi_pos])
  have hsin_r_lt : Real.sin (r * Real.pi / 2) < 1 := Real.sin_pi_div_two ▸
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hrpi_lt.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hrpi_lt
  have hcos2_r : 0 < Real.cos (Real.pi / 2 * Real.sin (r * Real.pi / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hC_pos : 0 < C := mul_pos hcos_r hcos2_r
  obtain ⟨hgt, hle⟩ := deXi_le_of_le_substrip hr1 hd0 hd
  have hcos_d : 0 < Real.cos d :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd.trans_lt hrpi_lt⟩
  have hcos_d_lt : Real.cos d < 1 := Real.cos_zero ▸
    Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨hd0.le, by linarith [Real.pi_pos]⟩ hd0
  have hsin_d_nn : 0 ≤ Real.sin d :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd0.le (by linarith [Real.pi_pos])
  have hsin_d_lt : Real.sin d < 1 := Real.sin_pi_div_two ▸
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], (hd.trans_lt hrpi_lt).le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (hd.trans_lt hrpi_lt)
  have hcos2_d : 0 < Real.cos (Real.pi / 2 * Real.sin d) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hprod_lt : Real.cos d * Real.cos (Real.pi / 2 * Real.sin d) < 1 :=
    (mul_le_of_le_one_right hcos_d.le (Real.cos_le_one _)).trans_lt hcos_d_lt
  have hle_div : deXi d ≤ 2 / C := by simpa only [C, ← deXi_apply] using hle
  have hC_le : C ≤ Real.cos d * Real.cos (Real.pi / 2 * Real.sin d) := by
    rw [deXi_apply] at hle_div
    exact (div_le_div_iff_of_pos_left two_pos (mul_pos hcos_d hcos2_d) hC_pos).mp hle_div
  exact ⟨hC_pos, hC_le, hprod_lt, hgt, hle_div⟩

/-- `deXi` is continuous at `0`. -/
theorem continuousAt_deXi_zero : ContinuousAt deXi 0 := by
  rw [deXi_def]
  refine continuousAt_const.div (Real.continuous_cos.continuousAt.mul ?_) ?_
  · exact Real.continuous_cos.continuousAt.comp
      (continuousAt_const.mul Real.continuous_sin.continuousAt)
  · simp

/-- $\xi(d) \to 2$ as $d \to 0$. -/
theorem tendsto_deXi_nhds_zero : Tendsto deXi (𝓝 0) (𝓝 2) := by
  simpa only [deXi_zero] using continuousAt_deXi_zero.tendsto

/-- $\xi(d) \to 2$ as $d \to 0^+$ (L969). -/
theorem tendsto_deXi_nhdsGT_zero : Tendsto deXi (𝓝[>] 0) (𝓝 2) :=
  tendsto_deXi_nhds_zero.mono_left nhdsWithin_le_nhds

/-- For $r > 0$, `deStripWidth r lam τ` is strictly positive. -/
theorem deStripWidth_pos {r : ℝ} (hr0 : 0 < r) (lam τ : ℝ) : 0 < deStripWidth r lam τ := by
  rw [deStripWidth_apply]; exact mul_pos hr0 (dePrincipalPole_im_pos lam τ)

/-- For $r \ge 0$, `deStripWidth r lam τ ≤ r * π / 2`. -/
theorem deStripWidth_le_substrip {r : ℝ} (hr0 : 0 ≤ r) (lam τ : ℝ) :
    deStripWidth r lam τ ≤ r * Real.pi / 2 := by
  rw [deStripWidth_apply]
  exact (mul_le_mul_of_nonneg_left (dePrincipalPole_im_le_pi_div_two lam τ) hr0).trans_eq
    (by ring)

/-- At $\lambda = \tau > 0$, $d(\tau, \tau) = r\pi/2$ (L874). -/
theorem deStripWidth_self_eq (r : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    deStripWidth r τ τ = r * Real.pi / 2 := by
  rw [deStripWidth_apply, (dePrincipalPole_im_eq_pi_div_two_iff hτ hτ).mpr rfl]; ring

/-- Scaling invariance: `deStripWidth r lam τ = deStripWidth r (lam / τ) 1` for $\lambda, \tau > 0$.
-/
theorem deStripWidth_eq_div_one (r : ℝ) {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    deStripWidth r lam τ = deStripWidth r (lam / τ) 1 := by
  rw [deStripWidth_apply, deStripWidth_apply, dePrincipalPole_apply, dePrincipalPole_apply,
    show τ / lam = (1 : ℝ) / (lam / τ) by field_simp [hlam.ne', hτ.ne']]

/-- `deStripWidth r (τ₁ * u) τ₁ = deStripWidth r (τ₂ * u) τ₂` for positive arguments. -/
theorem deStripWidth_mul_eq (r : ℝ) {τ₁ τ₂ u : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hu : 0 < u) :
    deStripWidth r (τ₁ * u) τ₁ = deStripWidth r (τ₂ * u) τ₂ := by
  rw [deStripWidth_eq_div_one r (mul_pos hτ₁ hu) hτ₁,
    deStripWidth_eq_div_one r (mul_pos hτ₂ hu) hτ₂,
    mul_div_cancel_left₀ u hτ₁.ne', mul_div_cancel_left₀ u hτ₂.ne']

/-- Positivity of `deErrorFactor` for $0 < r < 1$ and $\lambda > 0$. -/
theorem deErrorFactor_pos {α r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam) (τ : ℝ) : 0 < deErrorFactor α r n lam τ := by
  rw [deErrorFactor_apply]
  have hd_pos : 0 < deStripWidth r lam τ := deStripWidth_pos hr0 lam τ
  have hd_pi : deStripWidth r lam τ < Real.pi / 2 :=
    (deStripWidth_le_substrip hr0.le lam τ).trans_lt (by nlinarith [Real.pi_pos])
  have hxi : 0 < deXi (deStripWidth r lam τ) := deXi_pos (by rw [abs_of_pos hd_pos]; exact hd_pi)
  exact mul_pos (mul_pos hxi (Real.rpow_pos_of_pos hlam (-α))) (Real.exp_pos _)

/-- Exact evaluation of `deErrorFactor` at $\lambda = \tau > 0$ (L874). -/
theorem deErrorFactor_self_eq (α r : ℝ) (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    deErrorFactor α r n τ τ = deXi (r * Real.pi / 2) * τ ^ (-α) *
      Real.exp (-Real.pi ^ 2 * r * (n : ℝ) / Real.log (2 * Real.pi * r * (n : ℝ) / deMu α)) := by
  rw [deErrorFactor_apply, deStripWidth_self_eq r hτ]
  congr 2; congr 1 <;> ring

/-- For fixed $r \in \mathbb{R}, \tau > 0$, $d(\lambda, \tau) \to 0$ as $\lambda \to +\infty$. -/
theorem tendsto_deStripWidth_atTop_lam (r : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun lam : ℝ ↦ deStripWidth r lam τ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun lam : ℝ ↦ (dePrincipalPole lam τ).im / (Real.pi / Real.log (lam / τ)))
      atTop (𝓝 1) := tendsto_dePrincipalPole_im_div_atTop_lam hτ
  have h2 : Tendsto (fun lam : ℝ ↦ Real.pi / Real.log (lam / τ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hτ))
  have h3 : Tendsto (fun lam : ℝ ↦ (dePrincipalPole lam τ).im) atTop (𝓝 0) := by
    have hprod := h1.mul h2
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop τ] with lam hlam
    have hne : Real.pi / Real.log (lam / τ) ≠ 0 :=
      (div_pos Real.pi_pos (Real.log_pos ((one_lt_div hτ).mpr hlam))).ne'
    exact div_mul_cancel₀ _ hne
  simpa only [deStripWidth_def, mul_zero] using h3.const_mul r

/-- For $\alpha \in (0, 1)$, $r > 0$, $\tau > 0$, and $n \in \mathbb{N}$,
$\varphi(\lambda, \tau) \to 0$ as $\lambda \to +\infty$ (L875). -/
theorem tendsto_deErrorFactor_atTop_lam {α r τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hτ : 0 < τ) (n : ℕ) :
    Tendsto (fun lam : ℝ ↦ deErrorFactor α r n lam τ) atTop (𝓝 0) := by
  have hξ : Tendsto (fun lam : ℝ ↦ deXi (deStripWidth r lam τ)) atTop (𝓝 2) :=
    tendsto_deXi_nhds_zero.comp (tendsto_deStripWidth_atTop_lam r hτ)
  have hrpow : Tendsto (fun lam : ℝ ↦ lam ^ (-α)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hα0
  have hexp : Tendsto (fun lam : ℝ ↦ Real.exp (-2 * Real.pi * deStripWidth r lam τ * (n : ℝ) /
      Real.log (4 * deStripWidth r lam τ * (n : ℝ) / deMu α))) atTop (𝓝 1) := by
    by_cases hn : n = 0
    · subst hn; simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hμ : 0 < deMu α := deMu_pos hα0 hα1
      have hd_zero := tendsto_deStripWidth_atTop_lam r hτ
      have harg0 : Tendsto (fun lam : ℝ ↦ 4 * deStripWidth r lam τ * (n : ℝ) / deMu α)
          atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun lam ↦
          div_pos (mul_pos (mul_pos (by norm_num) (deStripWidth_pos hr0 lam τ)) hn_pos) hμ⟩
        simpa using ((hd_zero.const_mul 4).mul_const (n : ℝ)).div_const (deMu α)
      have hlog_bot : Tendsto (fun lam : ℝ ↦ Real.log (4 * deStripWidth r lam τ * (n : ℝ) /
          deMu α)) atTop atBot := Real.tendsto_log_nhdsGT_zero.comp harg0
      have hquot : Tendsto (fun lam : ℝ ↦ -2 * Real.pi * deStripWidth r lam τ * (n : ℝ) /
          Real.log (4 * deStripWidth r lam τ * (n : ℝ) / deMu α)) atTop (𝓝 0) := by
        have hnum : Tendsto (fun lam : ℝ ↦ -2 * Real.pi * deStripWidth r lam τ * (n : ℝ))
            atTop (𝓝 0) := by
          simpa [mul_assoc] using (hd_zero.const_mul (-2 * Real.pi)).mul_const (n : ℝ)
        exact hnum.div_atBot hlog_bot
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.continuousAt.tendsto (x := (0 : ℝ))).comp hquot
  have hprod := (hξ.mul hrpow).mul hexp
  rw [mul_zero, zero_mul] at hprod
  exact hprod.congr fun lam ↦ (deErrorFactor_apply α r n lam τ).symm

/-! ### Section 4.4.1: Critical-point equation (``, ``) & local maximum -/

/-- Constant $c_1 = 2\pi^2 r$ (``, L911). -/
noncomputable def deC1 (r : ℝ) : ℝ := 2 * Real.pi ^ 2 * r
theorem deC1_def : deC1 = fun r ↦ 2 * Real.pi ^ 2 * r := by rfl
@[simp, grind =] theorem deC1_apply (r : ℝ) : deC1 r = 2 * Real.pi ^ 2 * r := by rfl

/-- Constant $c_2 = \frac{4}{\mu}\pi r$ (``, L912). -/
noncomputable def deC2 (μ r : ℝ) : ℝ := 4 / μ * Real.pi * r
theorem deC2_def : deC2 = fun μ r ↦ 4 / μ * Real.pi * r := by rfl
@[simp, grind =] theorem deC2_apply (μ r : ℝ) : deC2 μ r = 4 / μ * Real.pi * r := by rfl

/-- Auxiliary logarithmic term $q(\lambda) = \ln(c_2 n) - \ln(\ln(\lambda / \tau))$
(``, L911). -/
noncomputable def deQ (c₂ : ℝ) (n : ℕ) (lam τ : ℝ) : ℝ :=
  Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (lam / τ))
theorem deQ_def (c₂ : ℝ) (n : ℕ) :
    deQ c₂ n = fun lam τ ↦ Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (lam / τ)) := by rfl
@[simp, grind =] theorem deQ_apply (c₂ : ℝ) (n : ℕ) (lam τ : ℝ) :
    deQ c₂ n lam τ = Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (lam / τ)) := by rfl

/-- Large-$\lambda$ asymptotic approximation of the scalar error factor (L906):
$\lambda^{-\alpha} \exp\left(-\frac{c_1 n}{\ln(\lambda / \tau)\,q(\lambda)}\right)$. -/
noncomputable def deAsympErr (α r : ℝ) (n : ℕ) (lam τ : ℝ) : ℝ :=
  lam ^ (-α) * Real.exp (-deC1 r * (n : ℝ) /
    (Real.log (lam / τ) * deQ (deC2 (deMu α) r) n lam τ))
theorem deAsympErr_def (α r : ℝ) (n : ℕ) :
    deAsympErr α r n = fun lam τ ↦ lam ^ (-α) * Real.exp (-deC1 r * (n : ℝ) /
      (Real.log (lam / τ) * deQ (deC2 (deMu α) r) n lam τ)) := by rfl
@[simp, grind =] theorem deAsympErr_apply (α r : ℝ) (n : ℕ) (lam τ : ℝ) :
    deAsympErr α r n lam τ = lam ^ (-α) * Real.exp (-deC1 r * (n : ℝ) /
      (Real.log (lam / τ) * deQ (deC2 (deMu α) r) n lam τ)) := by rfl

theorem deC1_pos {r : ℝ} (hr0 : 0 < r) : 0 < deC1 r := by rw [deC1_apply]; positivity

theorem deC2_pos {μ r : ℝ} (hμ : 0 < μ) (hr0 : 0 < r) : 0 < deC2 μ r := by
  rw [deC2_apply]; positivity

theorem deAsympErr_pos (α r : ℝ) (n : ℕ) {lam : ℝ} (hlam : 0 < lam) (τ : ℝ) :
    0 < deAsympErr α r n lam τ := by
  rw [deAsympErr_apply]; exact mul_pos (Real.rpow_pos_of_pos hlam _) (Real.exp_pos _)

/-- Algebraic identity equating `deAsympErr` to the
$\mathrm{Im}\,x_0 \approx \pi / \ln(\lambda/\tau)$ substitution (L900–913). -/
theorem deAsympErr_eq_app1 {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r)
    {n : ℕ} (hn : 0 < n) {lam τ : ℝ} (hτ : 0 < τ) (hlam : τ < lam) :
    deAsympErr α r n lam τ = lam ^ (-α) *
      Real.exp (-2 * Real.pi * (r * Real.pi / Real.log (lam / τ)) * (n : ℝ) /
        Real.log (4 * (r * Real.pi / Real.log (lam / τ)) * (n : ℝ) / deMu α)) := by
  have hμ : 0 < deMu α := deMu_pos hα0 hα1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (lam / τ) := Real.log_pos ((one_lt_div hτ).mpr hlam)
  rw [deAsympErr_apply, deQ_apply, deC1_apply, deC2_apply]
  have hc2n : 0 < 4 / deMu α * Real.pi * r * (n : ℝ) := by positivity
  rw [show 4 * (r * Real.pi / Real.log (lam / τ)) * (n : ℝ) / deMu α =
      (4 / deMu α * Real.pi * r * (n : ℝ)) / Real.log (lam / τ) by ring,
    Real.log_div hc2n.ne' hlog_pos.ne']
  congr 2; field_simp [hlog_pos.ne']

/-- Exact derivative of `deAsympErr α r n · τ` (L917–929). -/
theorem hasDerivAt_deAsympErr (α r : ℝ) (n : ℕ) {lam τ : ℝ} (hτ : 0 < τ) (hlam : τ < lam)
    (hq : deQ (deC2 (deMu α) r) n lam τ ≠ 0) :
    HasDerivAt (fun x ↦ deAsympErr α r n x τ)
      (-(lam ^ (-α - 1)) *
        Real.exp (-deC1 r * (n : ℝ) / (Real.log (lam / τ) * deQ (deC2 (deMu α) r) n lam τ)) *
        (α + deC1 r * (n : ℝ) * (1 - deQ (deC2 (deMu α) r) n lam τ) /
          (Real.log (lam / τ) ^ 2 * deQ (deC2 (deMu α) r) n lam τ ^ 2))) lam := by
  have hlam0 : 0 < lam := hτ.trans hlam
  have hlog : 0 < Real.log (lam / τ) := Real.log_pos ((one_lt_div hτ).mpr hlam)
  set q := deQ (deC2 (deMu α) r) n lam τ
  set L := Real.log (lam / τ)
  have hu : HasDerivAt (fun x ↦ Real.log (x / τ)) (1 / lam) lam := by
    have hdiv : HasDerivAt (fun x ↦ x / τ) (1 / τ) lam := (hasDerivAt_id lam).div_const τ
    refine ((Real.hasDerivAt_log (div_pos hlam0 hτ).ne').comp lam hdiv).congr_deriv ?_
    field_simp [hτ.ne', hlam0.ne']
  have hq_deriv : HasDerivAt (fun x ↦ deQ (deC2 (deMu α) r) n x τ) (-(1 / (lam * L))) lam := by
    have hlogL := (Real.hasDerivAt_log hlog.ne').comp lam hu
    refine ((hasDerivAt_const lam (Real.log (deC2 (deMu α) r * (n : ℝ)))).sub hlogL).congr_deriv ?_
    rw [zero_sub]; field_simp [hlam0.ne', hlog.ne']
  have hprod_deriv : HasDerivAt (fun x ↦ Real.log (x / τ) * deQ (deC2 (deMu α) r) n x τ)
      ((q - 1) / lam) lam := by
    refine (hu.mul hq_deriv).congr_deriv ?_
    change 1 / lam * q + L * -(1 / (lam * L)) = (q - 1) / lam
    field_simp [hlam0.ne', hlog.ne']; ring
  have hexp_arg : HasDerivAt (fun x ↦ -deC1 r * (n : ℝ) /
      (Real.log (x / τ) * deQ (deC2 (deMu α) r) n x τ))
      (-(deC1 r * (n : ℝ) * (1 - q) / (lam * (L ^ 2 * q ^ 2)))) lam := by
    have hden : L * q ≠ 0 := mul_ne_zero hlog.ne' hq
    refine ((hasDerivAt_const lam (-deC1 r * (n : ℝ))).mul (hprod_deriv.inv hden)).congr_deriv ?_
    change 0 * (L * q)⁻¹ + -deC1 r * (n : ℝ) * (-((q - 1) / lam) / (L * q) ^ 2) =
      -(deC1 r * (n : ℝ) * (1 - q) / (lam * (L ^ 2 * q ^ 2)))
    field_simp [hlam0.ne', hlog.ne', hq]; ring
  have hrpow : HasDerivAt (fun x ↦ x ^ (-α)) ((-α) * lam ^ (-α - 1)) lam :=
    Real.hasDerivAt_rpow_const (Or.inl hlam0.ne')
  have hlam_eq : lam ^ (-α) = lam * lam ^ (-α - 1) := by
    calc lam ^ (-α) = lam ^ (1 + (-α - 1)) := by congr 1; ring
      _ = lam ^ (1 : ℝ) * lam ^ (-α - 1) := Real.rpow_add hlam0 1 (-α - 1)
      _ = lam * lam ^ (-α - 1) := by rw [Real.rpow_one]
  refine (hrpow.mul hexp_arg.exp).congr_deriv ?_
  change (-α) * lam ^ (-α - 1) * Real.exp (-deC1 r * (n : ℝ) / (L * q)) +
    lam ^ (-α) * (Real.exp (-deC1 r * (n : ℝ) / (L * q)) *
      -(deC1 r * (n : ℝ) * (1 - q) / (lam * (L ^ 2 * q ^ 2)))) =
    -(lam ^ (-α - 1)) * Real.exp (-deC1 r * (n : ℝ) / (L * q)) *
      (α + deC1 r * (n : ℝ) * (1 - q) / (L ^ 2 * q ^ 2))
  rw [hlam_eq]; field_simp [hlam0.ne', hlog.ne', hq]; ring

/-- Critical-point characterization of `deAsympErr` (``, L928). -/
theorem deriv_deAsympErr_eq_zero_iff (α r : ℝ) (n : ℕ) {lam τ : ℝ} (hτ : 0 < τ) (hlam : τ < lam)
    (hq : deQ (deC2 (deMu α) r) n lam τ ≠ 0) :
    deriv (fun x ↦ deAsympErr α r n x τ) lam = 0 ↔
      α + deC1 r * (n : ℝ) * (1 - deQ (deC2 (deMu α) r) n lam τ) /
        (Real.log (lam / τ) ^ 2 * deQ (deC2 (deMu α) r) n lam τ ^ 2) = 0 := by
  have hlam0 : 0 < lam := hτ.trans hlam
  rw [(hasDerivAt_deAsympErr α r n hτ hlam hq).deriv, mul_eq_zero]
  have hpre_ne : -(lam ^ (-α - 1)) * Real.exp (-deC1 r * (n : ℝ) /
      (Real.log (lam / τ) * deQ (deC2 (deMu α) r) n lam τ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Real.rpow_pos_of_pos hlam0 _).ne') (Real.exp_pos _).ne'
  exact or_iff_right hpre_ne

/-- Approximate local maximum $\lambda^* = \tau \exp\sqrt{\frac{c_1 n}{\alpha \ln(c_2 n)}}$
(``, L940). -/
noncomputable def deApproxLocalMax (α r : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  τ * Real.exp (Real.sqrt (deC1 r * (n : ℝ) / (α * Real.log (deC2 (deMu α) r * (n : ℝ)))))
theorem deApproxLocalMax_def (α r : ℝ) (n : ℕ) :
    deApproxLocalMax α r n = fun τ ↦ τ * Real.exp (Real.sqrt (deC1 r * (n : ℝ) /
      (α * Real.log (deC2 (deMu α) r * (n : ℝ))))) := by rfl
@[simp, grind =] theorem deApproxLocalMax_apply (α r : ℝ) (n : ℕ) (τ : ℝ) :
    deApproxLocalMax α r n τ = τ * Real.exp (Real.sqrt (deC1 r * (n : ℝ) /
      (α * Real.log (deC2 (deMu α) r * (n : ℝ))))) := by rfl

/-- Asymptotic convergence scale $s_n = \sqrt{\frac{c_1 n}{\ln(c_2 n)}}$ (``, L979). -/
noncomputable def deSn (r c₂ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (deC1 r * (n : ℝ) / Real.log (c₂ * (n : ℝ)))
theorem deSn_def (r c₂ : ℝ) :
    deSn r c₂ = fun n : ℕ ↦ Real.sqrt (deC1 r * (n : ℝ) / Real.log (c₂ * (n : ℝ))) := by rfl
@[simp, grind =] theorem deSn_apply (r c₂ : ℝ) (n : ℕ) :
    deSn r c₂ n = Real.sqrt (deC1 r * (n : ℝ) / Real.log (c₂ * (n : ℝ))) := by rfl

theorem deApproxLocalMax_pos (α r : ℝ) (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    0 < deApproxLocalMax α r n τ := by
  rw [deApproxLocalMax_apply]; exact mul_pos hτ (Real.exp_pos _)

theorem deSn_pos {r c₂ : ℝ} (hr0 : 0 < r) (hc₂ : 0 < c₂) {n : ℕ} (hn : 1 / c₂ < (n : ℝ)) :
    0 < deSn r c₂ n := by
  rw [deSn_apply]; refine Real.sqrt_pos.mpr ?_
  have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn
  exact div_pos (mul_pos (deC1_pos hr0) hn_pos) (Real.log_pos ((div_lt_iff₀' hc₂).mp hn))

/-- Identity $\lambda^* = \tau \exp(s_n / \sqrt{\alpha})$ (L983). -/
theorem deApproxLocalMax_eq_deSn {α : ℝ} (hα0 : 0 ≤ α) (r : ℝ) (n : ℕ) (τ : ℝ) :
    deApproxLocalMax α r n τ = τ * Real.exp (deSn r (deC2 (deMu α) r) n / Real.sqrt α) := by
  rw [deApproxLocalMax_apply, deSn_apply]
  congr 2
  rw [show deC1 r * (n : ℝ) / (α * Real.log (deC2 (deMu α) r * (n : ℝ))) =
    (deC1 r * (n : ℝ) / Real.log (deC2 (deMu α) r * (n : ℝ))) / α by ring]
  rcases le_or_gt 0 (deC1 r * (n : ℝ) / Real.log (deC2 (deMu α) r * (n : ℝ))) with h | h
  · exact Real.sqrt_div h α
  · have hdiv : (deC1 r * (n : ℝ) / Real.log (deC2 (deMu α) r * (n : ℝ))) / α ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg h.le hα0
    rw [Real.sqrt_eq_zero_of_nonpos hdiv, Real.sqrt_eq_zero_of_nonpos h.le, zero_div]

theorem log_deApproxLocalMax_div {α : ℝ} (hα0 : 0 ≤ α) (r : ℝ) (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Real.log (deApproxLocalMax α r n τ / τ) = deSn r (deC2 (deMu α) r) n / Real.sqrt α := by
  rw [deApproxLocalMax_eq_deSn hα0, mul_div_cancel_left₀ _ hτ.ne', Real.log_exp]

private lemma tendsto_sqrt_nat_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max 0 b ^ 2), fun _ hn ↦
    (le_max_right 0 b).trans ((Real.sqrt_sq (le_max_left 0 b)).symm.trans_le
      (Real.sqrt_le_sqrt (Nat.ceil_le.mp hn)))⟩

private lemma tendsto_log_div_rpow_half_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero.congr
    fun x ↦ by rw [Real.sqrt_eq_rpow]

/-- Asymptotic divergence $s_n \to +\infty$ as $n \to \infty$. -/
theorem tendsto_deSn_atTop {r c₂ : ℝ} (hr0 : 0 < r) (hc₂ : 0 < c₂) :
    Tendsto (deSn r c₂) atTop atTop := by
  have hc₁ : 0 < deC1 r := deC1_pos hr0
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ)) / Real.sqrt (c₂ * (n : ℝ)))
      atTop (𝓝 0) :=
    tendsto_log_div_rpow_half_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc₂)
  have hinv : Tendsto (fun n : ℕ ↦ Real.sqrt (c₂ * (n : ℝ)) / Real.log (c₂ * (n : ℝ)))
      atTop atTop := by
    have ht : Tendsto (fun n : ℕ ↦ (Real.log (c₂ * (n : ℝ)) / Real.sqrt (c₂ * (n : ℝ)))⁻¹)
        atTop atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hlog, ?_⟩)
      filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
      have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
      have h1 : 1 < c₂ * (n : ℝ) := (div_lt_iff₀' hc₂).mp hn'
      exact div_pos (Real.log_pos h1) (Real.sqrt_pos.mpr (zero_lt_one.trans h1))
    exact ht.congr fun n ↦ inv_div _ _
  have hratio : Tendsto (fun n : ℕ ↦
      Real.sqrt (c₂ * (n : ℝ)) * (Real.sqrt (c₂ * (n : ℝ)) / Real.log (c₂ * (n : ℝ))))
      atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc₂)).atTop_mul_atTop₀ hinv
  have hmul := Real.tendsto_sqrt_atTop.comp (hratio.const_mul_atTop (show 0 < deC1 r / c₂ by
    positivity))
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
  have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
  have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
  dsimp only [Function.comp_def]; rw [deSn_apply]; congr 1
  rw [← mul_div_assoc, Real.mul_self_sqrt (mul_pos hc₂ hn_pos).le]
  field_simp [hc₂.ne']

/-- `s_n / √n → 0` as $n \to \infty$. -/
theorem tendsto_deSn_div_sqrt_atTop {r c₂ : ℝ} (hc₂ : 0 < c₂) :
    Tendsto (fun n : ℕ ↦ deSn r c₂ n / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  by_cases hr0 : r ≤ 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hnonpos : deC1 r * (n : ℝ) / Real.log (c₂ * (n : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (by rw [deC1_apply]; nlinarith [Real.pi_pos]) (Nat.cast_nonneg n))
        (Real.log_pos ((div_lt_iff₀' hc₂).mp hn')).le
    rw [deSn_apply, Real.sqrt_eq_zero_of_nonpos hnonpos, zero_div]
  · push Not at hr0
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc₂)
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (deC1 r / Real.log (c₂ * (n : ℝ)))) atTop
        (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto (x := (0 : ℝ))).comp
          (tendsto_const_nhds.div_atTop hlog)
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
    have hlog_p : 0 < Real.log (c₂ * (n : ℝ)) := Real.log_pos ((div_lt_iff₀' hc₂).mp hn')
    rw [deSn_apply, ← Real.sqrt_div (div_nonneg (mul_nonneg (deC1_pos hr0).le hn_pos.le)
      hlog_p.le) (n : ℝ), div_div, mul_comm (Real.log _), ← div_div,
      mul_div_cancel_right₀ _ hn_pos.ne']

private lemma tendsto_nat_div_deSn_atTop {r c₂ : ℝ} (hr0 : 0 < r) (hc₂ : 0 < c₂) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / deSn r c₂ n) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / deSn r c₂ n) atTop atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_deSn_div_sqrt_atTop (r := r) hc₂, ?_⟩)).congr' ?_
    · filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
      have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
      exact div_pos (deSn_pos hr0 hc₂ hn') (Real.sqrt_pos.mpr ((div_pos one_pos hc₂).trans hn'))
    · filter_upwards with n; simp [inv_div]
  refine (h1.atTop_mul_atTop₀ tendsto_sqrt_nat_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_mul_eq_mul_div, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- General ratio limit: if $\tau_n > 0$ eventually and $\lambda_n / \tau_n \to +\infty$, then
$d(\lambda_n, \tau_n) / (r \pi / \ln(\lambda_n / \tau_n)) \to 1$. -/
theorem tendsto_deStripWidth_div_of_tendsto_div {r : ℝ} (hr0 : 0 < r) {lam τ : ℕ → ℝ}
    (hτ : ∀ᶠ n in atTop, 0 < τ n) (hratio : Tendsto (fun n ↦ lam n / τ n) atTop atTop) :
    Tendsto (fun n ↦ deStripWidth r (lam n) (τ n) / (r * Real.pi / Real.log (lam n / τ n)))
      atTop (𝓝 1) := by
  have hρ0 : Tendsto (fun n ↦ Real.pi / Real.log (lam n / τ n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hratio)
  have hlow : Tendsto (fun n ↦ 1 / (1 + 2 * (Real.pi / Real.log (lam n / τ n)) ^ 2))
      atTop (𝓝 1) := by
    have hsq : Tendsto (fun n ↦ 1 + 2 * (Real.pi / Real.log (lam n / τ n)) ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((hρ0.pow 2).const_mul 2)
    simpa [one_div] using hsq.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hτ, hratio.eventually_gt_atTop 1] with n hnτ hgt
    have hlam : τ n < lam n := (one_lt_div hnτ).mp hgt
    have hlog : 0 < Real.log (lam n / τ n) := Real.log_pos hgt
    set ρ := Real.pi / Real.log (lam n / τ n)
    have hρ : 0 < ρ := div_pos Real.pi_pos hlog
    have hbd := (dePrincipalPole_im_bounds_of_gt hnτ hlam).1
    rw [deStripWidth_apply, show r * (dePrincipalPole (lam n) (τ n)).im /
        (r * Real.pi / Real.log (lam n / τ n)) = (dePrincipalPole (lam n) (τ n)).im / ρ by
          dsimp [ρ]; field_simp [hr0.ne', hlog.ne'],
      show 1 / (1 + 2 * ρ ^ 2) = (ρ / (1 + 2 * ρ ^ 2)) / ρ by
        rw [div_right_comm, div_self hρ.ne']]
    exact (div_le_div_iff_of_pos_right hρ).mpr hbd.le
  · filter_upwards [hτ, hratio.eventually_gt_atTop 1] with n hnτ hgt
    have hlam : τ n < lam n := (one_lt_div hnτ).mp hgt
    have hlog : 0 < Real.log (lam n / τ n) := Real.log_pos hgt
    set ρ := Real.pi / Real.log (lam n / τ n)
    have hρ : 0 < ρ := div_pos Real.pi_pos hlog
    have hbd := (dePrincipalPole_im_bounds_of_gt hnτ hlam).2
    rw [deStripWidth_apply, show r * (dePrincipalPole (lam n) (τ n)).im /
        (r * Real.pi / Real.log (lam n / τ n)) = (dePrincipalPole (lam n) (τ n)).im / ρ by
          dsimp [ρ]; field_simp [hr0.ne', hlog.ne']]
    exact (div_le_one hρ).mpr hbd.le

/-- Asymptotic strip-width formula `` (L950):
$d(\lambda^*, \tau) / (r \pi \sqrt{\alpha \ln(c_2 n) / (c_1 n)}) \to 1$ as $n \to \infty$. -/
theorem tendsto_deStripWidth_approxLocalMax_div {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (τ : ℕ → ℝ) (hτ : ∀ᶠ n in atTop, 0 < τ n) :
    Tendsto (fun n : ℕ ↦ deStripWidth r (deApproxLocalMax α r n (τ n)) (τ n) /
      (r * Real.pi * Real.sqrt (α * Real.log (deC2 (deMu α) r * (n : ℝ)) /
        (deC1 r * (n : ℝ))))) atTop (𝓝 1) := by
  have hc₂ : 0 < deC2 (deMu α) r := deC2_pos (deMu_pos hα0 hα1) hr0
  have hsn : Tendsto (deSn r (deC2 (deMu α) r)) atTop atTop := tendsto_deSn_atTop hr0 hc₂
  have hratio : Tendsto (fun n : ℕ ↦ deApproxLocalMax α r n (τ n) / τ n) atTop atTop := by
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (deSn r (deC2 (deMu α) r) n / Real.sqrt α))
        atTop atTop :=
      Real.tendsto_exp_atTop.comp (hsn.atTop_div_const (Real.sqrt_pos.mpr hα0))
    refine hexp.congr' ?_
    filter_upwards [hτ] with n hnτ
    rw [deApproxLocalMax_eq_deSn hα0.le, mul_div_cancel_left₀ _ hnτ.ne']
  refine (tendsto_deStripWidth_div_of_tendsto_div hr0 hτ hratio).congr' ?_
  filter_upwards [hτ, eventually_gt_atTop (Nat.ceil (1 / deC2 (deMu α) r) + 1)] with n hnτ hn
  have hn' : 1 / deC2 (deMu α) r < (n : ℝ) :=
    Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / deC2 (deMu α) r) < n)
  have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
  have hlog_c₂ : 0 < Real.log (deC2 (deMu α) r * (n : ℝ)) :=
    Real.log_pos ((div_lt_iff₀' hc₂).mp hn')
  rw [log_deApproxLocalMax_div hα0.le r n hnτ]
  congr 1
  have hsn_inv : (deSn r (deC2 (deMu α) r) n / Real.sqrt α)⁻¹ =
      Real.sqrt (α * Real.log (deC2 (deMu α) r * (n : ℝ)) / (deC1 r * (n : ℝ))) := by
    rw [deSn_apply, inv_div, ← Real.sqrt_div hα0.le]
    congr 1; field_simp [hlog_c₂.ne', (deC1_pos hr0).ne', hn_pos.ne']
  rw [div_eq_mul_inv, hsn_inv]

/-- Quantitative Section 4.4.1 inequality (L959): for $\alpha \in (0, 1)$, $9/10 < r$, and
$n \ge 1$,
$\frac{\mu e}{4\pi r} \sqrt{\frac{c_1 n}{\alpha \ln(c_2 n)}} \le \frac{1}{3} \sqrt{n / \alpha}$. -/
theorem deStepCond_asymp_le_third_sqrt {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 9 / 10 < r)
    {n : ℕ} (hn : 1 ≤ n) :
    deMu α * Real.exp 1 / (4 * Real.pi * r) *
        Real.sqrt (deC1 r * (n : ℝ) / (α * Real.log (deC2 (deMu α) r * (n : ℝ)))) ≤
      (1 / 3 : ℝ) * Real.sqrt ((n : ℝ) / α) := by
  have hμ_pos : 0 < deMu α := deMu_pos hα0 hα1
  have hμ_le : deMu α ≤ 1 / 2 := by
    rw [deMu_apply]; linarith [min_le_left α (1 - α), min_le_right α (1 - α)]
  have hr_pos : 0 < r := by linarith
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc2n_ge : (216 / 10 : ℝ) < deC2 (deMu α) r * (n : ℝ) := by
    rw [deC2_apply]
    have hdiv : (8 : ℝ) ≤ 4 / deMu α := (le_div_iff₀ hμ_pos).mpr (by linarith)
    have hprod1 : (36 / 5 : ℝ) * Real.pi ≤ 4 / deMu α * Real.pi * r := by
      have : (36 / 5 : ℝ) ≤ 4 / deMu α * r := by nlinarith
      nlinarith [Real.pi_pos]
    have hprod2 : (216 / 10 : ℝ) < (36 / 5 : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
    nlinarith [mul_pos (div_pos (by norm_num : (0 : ℝ) < 4) hμ_pos) (mul_pos Real.pi_pos hr_pos)]
  have hexp1 : Real.exp 1 < 11 / 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp3_lt : Real.exp 3 < 216 / 10 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h1 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num : 3 ≠ 0)
    linarith [show ((11 / 4 : ℝ) ^ 3) = 1331 / 64 by norm_num]
  have hlog_gt : 3 < Real.log (deC2 (deMu α) r * (n : ℝ)) := by
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (Real.exp_pos 3) (hexp3_lt.trans hc2n_ge)
  have hlog_pos : 0 < Real.log (deC2 (deMu α) r * (n : ℝ)) := by linarith
  have hsqrt_log : 0 < Real.sqrt (Real.log (deC2 (deMu α) r * (n : ℝ))) :=
    Real.sqrt_pos.mpr hlog_pos
  have hsqrt_r : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hsqrt_α : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hn_pos : (0 : ℝ) < n := by positivity
  have hfac : deMu α * Real.exp 1 / (4 * Real.pi * r) *
      Real.sqrt (deC1 r * (n : ℝ) / (α * Real.log (deC2 (deMu α) r * (n : ℝ)))) =
      (deMu α * Real.exp 1 * Real.sqrt 2 / (4 * Real.sqrt (r * Real.log (deC2 (deMu α) r *
        (n : ℝ))))) * Real.sqrt ((n : ℝ) / α) := by
    rw [deC1_apply, show 2 * Real.pi ^ 2 * r * (n : ℝ) / (α * Real.log (deC2 (deMu α) r *
        (n : ℝ))) = (2 * Real.pi ^ 2 * r) * (n : ℝ) / (α * Real.log (deC2 (deMu α) r *
        (n : ℝ))) by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq Real.pi_pos.le, Real.sqrt_mul hr_pos.le, Real.sqrt_div hn_pos.le]
    have hr_sq' : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
    field_simp [Real.pi_ne_zero, hr_pos.ne', hsqrt_r.ne', hsqrt_log.ne', hsqrt_α.ne']
    rw [hr_sq', mul_assoc, mul_comm (Real.sqrt _) (Real.sqrt α), ← Real.sqrt_mul hα0.le]
  rw [hfac]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hden_pos : 0 < 4 * Real.sqrt (r * Real.log (deC2 (deMu α) r * (n : ℝ))) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hsq : (3 * (deMu α * Real.exp 1 * Real.sqrt 2)) ^ 2 ≤
      (4 * Real.sqrt (r * Real.log (deC2 (deMu α) r * (n : ℝ)))) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (mul_pos hr_pos hlog_pos).le]
    have hμ_sq : deMu α ^ 2 ≤ 1 / 4 := by nlinarith
    have he_sq : Real.exp 1 ^ 2 < 121 / 16 := by nlinarith [Real.exp_pos 1]
    have hrlog : (27 / 10 : ℝ) < r * Real.log (deC2 (deMu α) r * (n : ℝ)) := by nlinarith
    nlinarith
  nlinarith [show 0 ≤ 3 * (deMu α * Real.exp 1 * Real.sqrt 2) by positivity]

/-- Under $n \ge 1 / (9\alpha)$ (with $\alpha \in (0, 1)$, $r > 9/10$, $n \ge 1$), the asymptotic
strip-width formula from `` satisfies the step-size threshold `μ e ≤ 4 d_asymp n`
(L961). -/
theorem deStepCond_asymp_ge_of_ge {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 9 / 10 < r)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : 1 / (9 * α) ≤ (n : ℝ)) :
    deMu α * Real.exp 1 ≤
      4 * (r * Real.pi * Real.sqrt (α * Real.log (deC2 (deMu α) r * (n : ℝ)) /
        (deC1 r * (n : ℝ)))) * (n : ℝ) := by
  have hμ_pos : 0 < deMu α := deMu_pos hα0 hα1
  have hr_pos : 0 < r := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hbd := deStepCond_asymp_le_third_sqrt hα0 hα1 hr0 hn1
  have hc2n : 1 < deC2 (deMu α) r * (n : ℝ) := by
    rw [deC2_apply]
    have hμ_le : deMu α ≤ 1 / 2 := by
      rw [deMu_apply]; linarith [min_le_left α (1 - α), min_le_right α (1 - α)]
    have h1 : (72 / 10 : ℝ) < 4 / deMu α * r := by
      have : (8 : ℝ) ≤ 4 / deMu α := (le_div_iff₀ hμ_pos).mpr (by linarith)
      nlinarith
    have h2 : (216 / 10 : ℝ) < 4 / deMu α * Real.pi * r := by nlinarith [Real.pi_gt_three]
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    exact lt_of_lt_of_le (by norm_num)
      (le_trans h2.le (le_mul_of_one_le_right (by positivity) hn_ge))
  have hlog : 0 < Real.log (deC2 (deMu α) r * (n : ℝ)) := Real.log_pos hc2n
  have hsqrt_den : 0 < Real.sqrt (deC1 r * (n : ℝ) / (α * Real.log (deC2 (deMu α) r * (n : ℝ)))) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (deC1_pos hr_pos) hn_pos) (mul_pos hα0 hlog))
  have hsqrt_inv : (Real.sqrt (deC1 r * (n : ℝ) / (α * Real.log (deC2 (deMu α) r *
      (n : ℝ)))))⁻¹ = Real.sqrt (α * Real.log (deC2 (deMu α) r * (n : ℝ)) /
      (deC1 r * (n : ℝ))) := by
    rw [← Real.sqrt_inv, inv_div]
  have h13 : (1 / 3 : ℝ) * Real.sqrt ((n : ℝ) / α) ≤ (n : ℝ) := by
    have hsq : ((1 / 3 : ℝ) * Real.sqrt ((n : ℝ) / α)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hn_pos.le hα0.le)]
      have hna : 1 ≤ 9 * α * (n : ℝ) := by
        linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 9 * α)).mp hn]
      have hna' : (n : ℝ) / α ≤ 9 * (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ hα0]; nlinarith
      nlinarith
    nlinarith [Real.sqrt_nonneg ((n : ℝ) / α)]
  have hcomb : deMu α * Real.exp 1 *
      Real.sqrt (deC1 r * (n : ℝ) / (α * Real.log (deC2 (deMu α) r * (n : ℝ)))) ≤
      (4 * Real.pi * r) * (n : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * Real.pi * r)] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_right h13 (by positivity)).trans_eq (by ring))
  have hcomb' := (le_div_iff₀ hsqrt_den).mpr hcomb
  rw [div_eq_mul_inv, hsqrt_inv] at hcomb'
  exact hcomb'.trans_eq (by ring)

private lemma tendsto_deStripWidth_approxLocalMax_mul_nat {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (τ : ℕ → ℝ) (hτ : ∀ᶠ n in atTop, 0 < τ n) :
    Tendsto (fun n : ℕ ↦ deStripWidth r (deApproxLocalMax α r n (τ n)) (τ n) * (n : ℝ))
      atTop atTop := by
  have hc₂ : 0 < deC2 (deMu α) r := deC2_pos (deMu_pos hα0 hα1) hr0
  have hd_lim := tendsto_deStripWidth_approxLocalMax_div hα0 hα1 hr0 τ hτ
  have h0 : Tendsto (fun n : ℕ ↦ (r * Real.pi * Real.sqrt α) *
      ((n : ℝ) / deSn r (deC2 (deMu α) r) n)) atTop atTop :=
    (tendsto_nat_div_deSn_atTop hr0 hc₂).const_mul_atTop (by positivity)
  refine (hd_lim.pos_mul_atTop zero_lt_one h0).congr' ?_
  filter_upwards [eventually_gt_atTop (Nat.ceil (1 / deC2 (deMu α) r) + 1)] with n hn
  have hn' : 1 / deC2 (deMu α) r < (n : ℝ) :=
    Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / deC2 (deMu α) r) < n)
  have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
  have hlog : 0 < Real.log (deC2 (deMu α) r * (n : ℝ)) :=
    Real.log_pos ((div_lt_iff₀' hc₂).mp hn')
  have hsqrt_den : 0 < Real.sqrt (α * Real.log (deC2 (deMu α) r * (n : ℝ)) /
      (deC1 r * (n : ℝ))) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos hα0 hlog) (mul_pos (deC1_pos hr0) hn_pos))
  have hsn_eq : deSn r (deC2 (deMu α) r) n = Real.sqrt α /
      Real.sqrt (α * Real.log (deC2 (deMu α) r * (n : ℝ)) / (deC1 r * (n : ℝ))) := by
    rw [deSn_apply, ← Real.sqrt_div hα0.le]; congr 1
    field_simp [hα0.ne', (deC1_pos hr0).ne', hn_pos.ne', hlog.ne']
  rw [hsn_eq]
  field_simp [hsqrt_den.ne', (Real.sqrt_pos.mpr hα0).ne', hr0.ne', Real.pi_ne_zero]
  rw [mul_comm (n : ℝ) (deC1 r)]
  exact mul_div_cancel_right₀ _ hsqrt_den.ne'

/-- Eventually in $n$, the actual strip width at $\lambda^*$ satisfies the step-size condition
`deMu α * exp 1 ≤ 4 * d(λ^*, τ) * n` (``, L946–961). -/
theorem eventually_deStepCond_approxLocalMax {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r)
    (τ : ℕ → ℝ) (hτ : ∀ᶠ n in atTop, 0 < τ n) :
    ∀ᶠ n : ℕ in atTop,
      deMu α * Real.exp 1 ≤ 4 * deStripWidth r (deApproxLocalMax α r n (τ n)) (τ n) * (n : ℝ) := by
  have hdn := ((tendsto_deStripWidth_approxLocalMax_mul_nat hα0 hα1 hr0 τ hτ).const_mul_atTop
    (by norm_num : (0 : ℝ) < 4)).eventually_ge_atTop (deMu α * Real.exp 1)
  filter_upwards [hdn] with n hn; linarith

/-- Eventually in $n$, `deStepSize (deStripWidth r (deApproxLocalMax α r n τ) τ) (deMu α) n > 0`
and `quadError_deIntegrand_le_const_of_large_MN` holds at $\lambda^*$. -/
theorem eventually_quadError_deIntegrand_approxLocalMax_le {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop,
      let lam := deApproxLocalMax α r n τ
      let d := deStripWidth r lam τ
      let h := deStepSize d (deMu α) n
      0 < h ∧ quadError n n h (deIntegrand α lam τ) ≤
        (1 / (α * (1 - α))) * deStripBoundConst r * lam ^ (-α) *
          (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) +
        deLeftTailBound τ α n h + deRightTailBound lam τ α n h := by
  have hμ : 0 < deMu α := deMu_pos hα0 hα1
  have hstep := eventually_deStepCond_approxLocalMax hα0 hα1 hr0 (fun _ ↦ τ)
    (Eventually.of_forall fun _ ↦ hτ)
  have hdn_top : Tendsto (fun n : ℕ ↦
      4 * deStripWidth r (deApproxLocalMax α r n τ) τ * (n : ℝ) / deMu α) atTop atTop :=
    ((tendsto_deStripWidth_approxLocalMax_mul_nat hα0 hα1 hr0 (fun _ ↦ τ)
      (Eventually.of_forall fun _ ↦ hτ)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 4)).atTop_div_const hμ |>.congr fun n ↦ by ring
  have hlog_top := Real.tendsto_log_atTop.comp hdn_top
  filter_upwards [hstep, eventually_gt_atTop 0,
    hlog_top.eventually_ge_atTop (Real.arsinh (1 / (α * Real.pi))),
    hlog_top.eventually_ge_atTop (Real.arsinh (1 / ((1 - α) * Real.pi)))] with n hn hn0 hL hR
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hd_pos : 0 < deStripWidth r (deApproxLocalMax α r n τ) τ := deStripWidth_pos hr0 _ τ
  have hh_pos : 0 < deStepSize (deStripWidth r (deApproxLocalMax α r n τ) τ) (deMu α) n :=
    deStepSize_pos hd_pos hμ hn
  refine ⟨hh_pos, quadError_deIntegrand_le_const_of_large_MN hα0 hα1
    (deApproxLocalMax_pos α r n hτ) hτ hr0 hr1 hd_pos (by rw [deStripWidth_apply])
    n n hh_pos ?_ ?_⟩
  · simpa [deStepSize_apply, mul_div_cancel₀ _ hn_pos.ne'] using hL
  · simpa [deStepSize_apply, mul_div_cancel₀ _ hn_pos.ne'] using hR

/-! ### Section 4.4.2 & 4.4.3: Logarithmic error asymptotics (``, ``) -/

/-- General logarithmic ratio limit for `deSn` (L1009 when $\kappa = \sqrt{\alpha}$):
$\frac{\ln(c_2 n)}{\ln(c_2 n \kappa / s_n)} \to 2$ as $n \to \infty$. -/
theorem tendsto_log_div_log_sn_const {r c₂ κ : ℝ} (hr0 : 0 < r) (hc₂ : 0 < c₂) (hκ : 0 < κ) :
    Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ)) / Real.log (c₂ * (n : ℝ) * κ / deSn r c₂ n))
      atTop (𝓝 2) := by
  have hc₁ : 0 < deC1 r := deC1_pos hr0
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc₂)
  have hlog_log_div : Tendsto (fun n : ℕ ↦
      Real.log (Real.log (c₂ * (n : ℝ))) / Real.log (c₂ * (n : ℝ))) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog_top).congr fun _ ↦ rfl
  have hrec : Tendsto (fun n : ℕ ↦
      Real.log (c₂ * (n : ℝ) * κ / deSn r c₂ n) / Real.log (c₂ * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    have ht1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + Real.log κ / Real.log (c₂ * (n : ℝ)))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hlog_top)
    have ht2 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 : ℝ) + Real.log (deC1 r / c₂) /
        Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (c₂ * (n : ℝ))) / Real.log (c₂ * (n : ℝ))))
        atTop (𝓝 (1 / 2)) := by
      have ha := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := Real.log (deC1 r / c₂))).div_atTop hlog_top)
      simpa using (ha.sub hlog_log_div).const_mul (1 / 2 : ℝ)
    have h1 := ht1.sub ht2
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
    have hlog_pos : 0 < Real.log (c₂ * (n : ℝ)) := Real.log_pos ((div_lt_iff₀' hc₂).mp hn')
    have hsn_pos : 0 < deSn r c₂ n := deSn_pos hr0 hc₂ hn'
    have hlog_sn : Real.log (deSn r c₂ n) = (1 / 2 : ℝ) * (Real.log (deC1 r / c₂) +
        Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (c₂ * (n : ℝ)))) := by
      rw [deSn_apply, Real.sqrt_eq_rpow, Real.log_rpow (by positivity),
        show deC1 r * (n : ℝ) / Real.log (c₂ * (n : ℝ)) =
          (deC1 r / c₂ * (c₂ * (n : ℝ))) / Real.log (c₂ * (n : ℝ)) by
            field_simp [hc₂.ne'],
        Real.log_div (by positivity) hlog_pos.ne', Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_div (by positivity) hsn_pos.ne', Real.log_mul (by positivity) hκ.ne', hlog_sn]
    field_simp [hlog_pos.ne']; ring
  have hinv := hrec.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rw [one_div, inv_inv] at hinv
  exact hinv.congr fun n ↦ inv_div _ _

/-- Section 4.4.2 limit (L1009):
$\frac{\ln(c_2 n)}{\ln(c_2 n \sqrt{\alpha} / s_n)} \to 2$ as $n \to \infty$. -/
theorem tendsto_log_div_log_sn {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r) :
    Tendsto (fun n : ℕ ↦ Real.log (deC2 (deMu α) r * (n : ℝ)) /
      Real.log (deC2 (deMu α) r * (n : ℝ) * Real.sqrt α / deSn r (deC2 (deMu α) r) n))
      atTop (𝓝 2) :=
  tendsto_log_div_log_sn_const hr0 (deC2_pos (deMu_pos hα0 hα1) hr0) (Real.sqrt_pos.mpr hα0)

/-- Master logarithmic asymptotic along any ray $\lambda_n = \tau_n \exp(\beta s_n / \sqrt{\alpha})$
($\beta > 0$):
$\frac{\ln \varphi(\lambda_n, \tau_n) + \ln(\tau_n^\alpha)}{\sqrt{\alpha} s_n} \to
-(\beta + 2/\beta)$. -/
theorem tendsto_log_deErrorFactor_exp_sn_ray {α r β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hβ : 0 < β) (τ : ℕ → ℝ) (hτ : ∀ᶠ n in atTop, 0 < τ n) :
    Tendsto (fun n : ℕ ↦ (Real.log (deErrorFactor α r n
      (τ n * Real.exp (β * deSn r (deC2 (deMu α) r) n / Real.sqrt α)) (τ n)) +
      Real.log (τ n ^ α)) / (Real.sqrt α * deSn r (deC2 (deMu α) r) n))
      atTop (𝓝 (-(β + 2 / β))) := by
  set c₂ := deC2 (deMu α) r
  have hμ : 0 < deMu α := deMu_pos hα0 hα1
  have hc₂ : 0 < c₂ := deC2_pos hμ hr0
  have hsn_top : Tendsto (deSn r c₂) atTop atTop := tendsto_deSn_atTop hr0 hc₂
  let lam : ℕ → ℝ := fun n ↦ τ n * Real.exp (β * deSn r c₂ n / Real.sqrt α)
  let d : ℕ → ℝ := fun n ↦ deStripWidth r (lam n) (τ n)
  let d_asy : ℕ → ℝ := fun n ↦ r * Real.pi * Real.sqrt α / (β * deSn r c₂ n)
  have hratio_top : Tendsto (fun n : ℕ ↦ lam n / τ n) atTop atTop := by
    have ht := Real.tendsto_exp_atTop.comp
      ((hsn_top.const_mul_atTop hβ).atTop_div_const (Real.sqrt_pos.mpr hα0))
    refine ht.congr' ?_
    filter_upwards [hτ] with n hnτ
    dsimp only [Function.comp_def, lam]; rw [mul_div_cancel_left₀ _ hnτ.ne']
  have hd_ratio : Tendsto (fun n : ℕ ↦ d n / d_asy n) atTop (𝓝 1) := by
    refine (tendsto_deStripWidth_div_of_tendsto_div hr0 hτ hratio_top).congr' ?_
    filter_upwards [hτ, eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hnτ hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hsn_pos : 0 < deSn r c₂ n := deSn_pos hr0 hc₂ hn'
    simp only [d, d_asy, lam, mul_div_cancel_left₀ _ hnτ.ne', Real.log_exp]
    congr 1; field_simp [(Real.sqrt_pos.mpr hα0).ne', hsn_pos.ne']
  have hd_zero : Tendsto d atTop (𝓝 0) := by
    have hd_asy0 : Tendsto d_asy atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hsn_top.const_mul_atTop hβ)
    simpa using (hd_ratio.mul hd_asy0).congr' (by
      filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
      have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
      have hd_asy_pos : 0 < d_asy n := by
        have := deSn_pos hr0 hc₂ hn'; dsimp [d_asy]; positivity
      exact div_mul_cancel₀ _ hd_asy_pos.ne')
  have hlog_xi_div : Tendsto (fun n : ℕ ↦
      Real.log (deXi (d n)) / (Real.sqrt α * deSn r c₂ n)) atTop (𝓝 0) := by
    have hlog_xi : Tendsto (fun n : ℕ ↦ Real.log (deXi (d n))) atTop (𝓝 (Real.log 2)) := by
      simpa only [Function.comp_def] using
        (Real.continuousAt_log two_ne_zero).tendsto.comp (tendsto_deXi_nhds_zero.comp hd_zero)
    exact hlog_xi.div_atTop (hsn_top.const_mul_atTop (Real.sqrt_pos.mpr hα0))
  have harg_asy_top : Tendsto (fun n : ℕ ↦ 4 * d_asy n * (n : ℝ) / deMu α) atTop atTop :=
    ((tendsto_nat_div_deSn_atTop hr0 hc₂).const_mul_atTop
      (show 0 < 4 * r * Real.pi * Real.sqrt α / (β * deMu α) by positivity)).congr
      fun n ↦ by dsimp [d_asy]; ring
  have harg_top : Tendsto (fun n : ℕ ↦ 4 * d n * (n : ℝ) / deMu α) atTop atTop := by
    refine (hd_ratio.pos_mul_atTop zero_lt_one harg_asy_top).congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hd_asy_pos : 0 < d_asy n := by have := deSn_pos hr0 hc₂ hn'; dsimp [d_asy]; positivity
    field_simp [hd_asy_pos.ne', hμ.ne']
  have hlog_den_ratio : Tendsto (fun n : ℕ ↦
      Real.log (4 * d_asy n * (n : ℝ) / deMu α) / Real.log (4 * d n * (n : ℝ) / deMu α))
      atTop (𝓝 1) := by
    have hlog_asy_top := Real.tendsto_log_atTop.comp harg_asy_top
    have hlog_diff : Tendsto (fun n : ℕ ↦ Real.log (d n / d_asy n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hd_ratio
    have hinner : Tendsto (fun n : ℕ ↦ Real.log (4 * d n * (n : ℝ) / deMu α) /
        Real.log (4 * d_asy n * (n : ℝ) / deMu α)) atTop (𝓝 1) := by
      have ht := (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_diff.div_atTop hlog_asy_top)
      rw [add_zero] at ht
      refine ht.congr' ?_
      filter_upwards [hlog_asy_top.eventually_gt_atTop 0, harg_asy_top.eventually_gt_atTop 0,
        eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hlog_p harg_p hn
      dsimp only [Function.comp_def] at hlog_p ⊢
      have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
      have hd_asy_pos : 0 < d_asy n := by have := deSn_pos hr0 hc₂ hn'; dsimp [d_asy]; positivity
      have hd_pos : 0 < d n := deStripWidth_pos hr0 _ _
      have harg_eq : 4 * d n * (n : ℝ) / deMu α =
          (4 * d_asy n * (n : ℝ) / deMu α) * (d n / d_asy n) := by
        field_simp [hd_asy_pos.ne', hμ.ne']
      rw [harg_eq, Real.log_mul harg_p.ne' (div_pos hd_pos hd_asy_pos).ne', one_add_div hlog_p.ne']
    simpa using (hinner.inv₀ one_ne_zero).congr fun n ↦ inv_div _ _
  have hlog_c2_div : Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ)) /
      Real.log (4 * d_asy n * (n : ℝ) / deMu α)) atTop (𝓝 2) := by
    refine (tendsto_log_div_log_sn_const hr0 hc₂
      (show 0 < Real.sqrt α / β by positivity)).congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hsn_pos : 0 < deSn r c₂ n := deSn_pos hr0 hc₂ hn'
    congr 2; dsimp [d_asy, c₂]; rw [deC2_apply]; field_simp [hμ.ne', hβ.ne', hsn_pos.ne']
  have hexp_term : Tendsto (fun n : ℕ ↦
      (2 * Real.pi * d n * (n : ℝ) / Real.log (4 * d n * (n : ℝ) / deMu α)) /
        (Real.sqrt α * deSn r c₂ n)) atTop (𝓝 (2 / β)) := by
    have hprod := ((hd_ratio.mul hlog_den_ratio).mul hlog_c2_div).const_mul (1 / β)
    rw [one_mul, one_mul, show (1 / β) * 2 = 2 / β by ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [harg_asy_top.eventually_gt_atTop 1, harg_top.eventually_gt_atTop 1,
      eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hA1 hB1 hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
    have hlog_pos : 0 < Real.log (c₂ * (n : ℝ)) := Real.log_pos ((div_lt_iff₀' hc₂).mp hn')
    have hsn_pos : 0 < deSn r c₂ n := deSn_pos hr0 hc₂ hn'
    have hd_asy_pos : 0 < d_asy n := by dsimp [d_asy]; positivity
    have hsn_sq : deSn r c₂ n ^ 2 = deC1 r * (n : ℝ) / Real.log (c₂ * (n : ℝ)) := by
      rw [deSn_apply, Real.sq_sqrt (div_nonneg (mul_nonneg (deC1_pos hr0).le hn_pos.le)
        hlog_pos.le)]
    have hc1 : deC1 r * (n : ℝ) = Real.log (c₂ * (n : ℝ)) * deSn r c₂ n ^ 2 := by
      rw [hsn_sq, mul_div_cancel₀ _ hlog_pos.ne']
    have hnum : 2 * Real.pi * d n * (n : ℝ) * (β * d_asy n) =
        d n * Real.log (c₂ * (n : ℝ)) * (Real.sqrt α * deSn r c₂ n) := by
      dsimp [d_asy]
      calc 2 * Real.pi * d n * (n : ℝ) * (β * (r * Real.pi * Real.sqrt α / (β * deSn r c₂ n)))
          = d n * (deC1 r * (n : ℝ)) * Real.sqrt α / deSn r c₂ n := by
            rw [deC1_apply]; field_simp [hβ.ne', hsn_pos.ne']
        _ = d n * Real.log (c₂ * (n : ℝ)) * (Real.sqrt α * deSn r c₂ n) := by
            rw [hc1]; field_simp [hsn_pos.ne']
    set A := Real.log (4 * d_asy n * (n : ℝ) / deMu α)
    set B := Real.log (4 * d n * (n : ℝ) / deMu α)
    have hA : 0 < A := Real.log_pos hA1
    have hB : 0 < B := Real.log_pos hB1
    field_simp [hA.ne', hB.ne', hβ.ne', hd_asy_pos.ne', (Real.sqrt_pos.mpr hα0).ne', hsn_pos.ne']
    linear_combination -hnum
  have hcomb := (hlog_xi_div.sub (tendsto_const_nhds (x := β))).sub hexp_term
  rw [zero_sub, show -β - 2 / β = -(β + 2 / β) by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hτ, eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hnτ hn
  have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
  have hsn_pos : 0 < deSn r c₂ n := deSn_pos hr0 hc₂ hn'
  have hd_pos : 0 < d n := deStripWidth_pos hr0 _ _
  have hd_pi : d n < Real.pi / 2 :=
    (deStripWidth_le_substrip hr0.le _ _).trans_lt (by nlinarith [Real.pi_pos])
  have hxi_pos : 0 < deXi (d n) := deXi_pos (by rw [abs_of_pos hd_pos]; exact hd_pi)
  have hlam_pos : 0 < lam n := mul_pos hnτ (Real.exp_pos _)
  have hlog_lam : Real.log (lam n ^ (-α)) + Real.log (τ n ^ α) =
      -(β * (Real.sqrt α * deSn r c₂ n)) := by
    rw [Real.log_rpow hlam_pos, Real.log_rpow hnτ]
    dsimp [lam]; rw [Real.log_mul hnτ.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hsqrt_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0.le
    calc (-α) * (Real.log (τ n) + β * deSn r c₂ n / Real.sqrt α) + α * Real.log (τ n)
        = -(Real.sqrt α ^ 2 / Real.sqrt α * β * deSn r c₂ n) := by rw [hsqrt_sq]; ring
      _ = -(β * (Real.sqrt α * deSn r c₂ n)) := by
          field_simp [(Real.sqrt_pos.mpr hα0).ne']
  rw [deErrorFactor_apply]
  change _ = (Real.log (deXi (d n) * lam n ^ (-α) *
      Real.exp (-2 * Real.pi * d n * (n : ℝ) / Real.log (4 * d n * (n : ℝ) / deMu α))) +
      Real.log (τ n ^ α)) / (Real.sqrt α * deSn r c₂ n)
  rw [Real.log_mul (mul_pos hxi_pos (Real.rpow_pos_of_pos hlam_pos (-α))).ne'
      (Real.exp_pos _).ne',
    Real.log_mul hxi_pos.ne' (Real.rpow_pos_of_pos hlam_pos (-α)).ne', Real.log_exp]
  symm
  calc (Real.log (deXi (d n)) + Real.log (lam n ^ (-α)) +
        -2 * Real.pi * d n * (n : ℝ) / Real.log (4 * d n * (n : ℝ) / deMu α) +
        Real.log (τ n ^ α)) / (Real.sqrt α * deSn r c₂ n)
      = Real.log (deXi (d n)) / (Real.sqrt α * deSn r c₂ n) +
          (Real.log (lam n ^ (-α)) + Real.log (τ n ^ α)) / (Real.sqrt α * deSn r c₂ n) -
          (2 * Real.pi * d n * (n : ℝ) / Real.log (4 * d n * (n : ℝ) / deMu α)) /
            (Real.sqrt α * deSn r c₂ n) := by ring
    _ = Real.log (deXi (d n)) / (Real.sqrt α * deSn r c₂ n) - β -
          2 * Real.pi * d n * (n : ℝ) / Real.log (4 * d n * (n : ℝ) / deMu α) /
            (Real.sqrt α * deSn r c₂ n) := by
        rw [hlog_lam, neg_div, mul_div_cancel_right₀ _
          (mul_pos (Real.sqrt_pos.mpr hα0) hsn_pos).ne', ← sub_eq_add_neg]

/-- Section 4.4.2 exact logarithmic asymptotic at $\lambda^*$ (``, L1014–1018):
$\frac{\ln \varphi(\lambda^*, \tau) - \ln(2 \tau^{-\alpha})}{\sqrt{\alpha}\,s_n} \to -3$ as
$n \to \infty$. -/
theorem tendsto_log_deErrorFactor_approxLocalMax {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ ↦ (Real.log (deErrorFactor α r n (deApproxLocalMax α r n τ) τ) -
      Real.log (2 * τ ^ (-α))) / (Real.sqrt α * deSn r (deC2 (deMu α) r) n))
      atTop (𝓝 (-3)) := by
  have hc₂ : 0 < deC2 (deMu α) r := deC2_pos (deMu_pos hα0 hα1) hr0
  have hray := tendsto_log_deErrorFactor_exp_sn_ray hα0 hα1 hr0 hr1 one_pos
    (fun _ ↦ τ) (Eventually.of_forall fun _ ↦ hτ)
  have hlog2 : Tendsto (fun n : ℕ ↦
      Real.log 2 / (Real.sqrt α * deSn r (deC2 (deMu α) r) n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_deSn_atTop hr0 hc₂).const_mul_atTop (Real.sqrt_pos.mpr hα0))
  have hsub := hray.sub hlog2
  rw [sub_zero, show -(1 + 2 / (1 : ℝ)) = -3 by norm_num] at hsub
  refine hsub.congr' ?_
  filter_upwards with n
  rw [deApproxLocalMax_eq_deSn hα0.le, one_mul,
    Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hτ _).ne',
    Real.log_rpow hτ, Real.log_rpow hτ]; ring

/-- Equivalent residual form of ``:
$(\ln \varphi(\lambda^*, \tau) + \ln(\tau^\alpha) + 3\sqrt{\alpha} s_n) / (\sqrt{\alpha} s_n)
\to 0$. -/
theorem tendsto_log_deErrorFactor_approxLocalMax_sub {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ ↦ (Real.log (deErrorFactor α r n (deApproxLocalMax α r n τ) τ) +
      Real.log (τ ^ α) + 3 * Real.sqrt α * deSn r (deC2 (deMu α) r) n) /
      (Real.sqrt α * deSn r (deC2 (deMu α) r) n)) atTop (𝓝 0) := by
  have hc₂ : 0 < deC2 (deMu α) r := deC2_pos (deMu_pos hα0 hα1) hr0
  have hray := tendsto_log_deErrorFactor_exp_sn_ray hα0 hα1 hr0 hr1 one_pos
    (fun _ ↦ τ) (Eventually.of_forall fun _ ↦ hτ)
  have hadd := hray.add_const (3 : ℝ)
  rw [show -(1 + 2 / (1 : ℝ)) + 3 = 0 by norm_num] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop (Nat.ceil (1 / deC2 (deMu α) r) + 1)] with n hn
  have hn' : 1 / deC2 (deMu α) r < (n : ℝ) :=
    Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / deC2 (deMu α) r) < n)
  have hsqrt_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα0).ne'
  have hsn_ne : deSn r (deC2 (deMu α) r) n ≠ 0 := (deSn_pos hr0 hc₂ hn').ne'
  rw [deApproxLocalMax_eq_deSn hα0.le, one_mul]; field_simp [hsqrt_ne, hsn_ne]

/-- Section 4.4.3 exact intermediate limit (L1040–1041) when $\tau(n) \to +\infty$,
$\ln(c_2 n) - \ln(\ln \tau_n) \to +\infty$, and $d(1, \tau_n) n / \ln(\dots) \to +\infty$. -/
theorem tendsto_log_deErrorFactor_one_exact {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) (τ : ℕ → ℝ) (hτ_top : Tendsto τ atTop atTop)
    (hden_top : Tendsto (fun n : ℕ ↦
      Real.log (deC2 (deMu α) r * (n : ℝ)) - Real.log (Real.log (τ n))) atTop atTop)
    (hexp_top : Tendsto (fun n : ℕ ↦ deC1 r * (n : ℝ) /
      (Real.log (τ n) * (Real.log (deC2 (deMu α) r * (n : ℝ)) - Real.log (Real.log (τ n)))))
      atTop atTop) :
    Tendsto (fun n : ℕ ↦ Real.log (deErrorFactor α r n 1 (τ n)) /
      (deC1 r * (n : ℝ) / (Real.log (τ n) *
        (Real.log (deC2 (deMu α) r * (n : ℝ)) - Real.log (Real.log (τ n))))))
      atTop (𝓝 (-1)) := by
  set c₂ := deC2 (deMu α) r
  have hμ : 0 < deMu α := deMu_pos hα0 hα1
  let d : ℕ → ℝ := fun n ↦ deStripWidth r 1 (τ n)
  let d_asy : ℕ → ℝ := fun n ↦ r * Real.pi / Real.log (τ n)
  have hd_ratio : Tendsto (fun n : ℕ ↦ d n / d_asy n) atTop (𝓝 1) := by
    refine (tendsto_dePrincipalPole_one_im_div_atTop_tau.comp hτ_top).congr' ?_
    filter_upwards [hτ_top.eventually_gt_atTop 1] with n hnτ
    have hlogτ : 0 < Real.log (τ n) := Real.log_pos hnτ
    dsimp only [Function.comp_def, d, d_asy]; rw [deStripWidth_apply]
    field_simp [hr0.ne', Real.pi_ne_zero, hlogτ.ne']
  have hd_zero : Tendsto d atTop (𝓝 0) := by
    have hlogτ := Real.tendsto_log_atTop.comp hτ_top
    simpa using (hd_ratio.mul (tendsto_const_nhds.div_atTop hlogτ)).congr' (by
      filter_upwards [hτ_top.eventually_gt_atTop 1] with n hnτ
      have hd_asy_pos : 0 < d_asy n := div_pos (mul_pos hr0 Real.pi_pos) (Real.log_pos hnτ)
      exact div_mul_cancel₀ _ hd_asy_pos.ne')
  have hlog_xi_div : Tendsto (fun n : ℕ ↦ Real.log (deXi (d n)) / (deC1 r * (n : ℝ) /
      (Real.log (τ n) * (Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (τ n))))))
      atTop (𝓝 0) :=
    ((Real.continuousAt_log two_ne_zero).tendsto.comp
      (tendsto_deXi_nhds_zero.comp hd_zero)).div_atTop hexp_top
  have hlog_den_ratio : Tendsto (fun n : ℕ ↦
      (Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (τ n))) /
        Real.log (4 * d n * (n : ℝ) / deMu α)) atTop (𝓝 1) := by
    have hlog_diff : Tendsto (fun n : ℕ ↦ Real.log (d n / d_asy n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hd_ratio
    have hinner : Tendsto (fun n : ℕ ↦
        Real.log (4 * d n * (n : ℝ) / deMu α) /
          (Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (τ n)))) atTop (𝓝 1) := by
      have ht := (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_diff.div_atTop hden_top)
      rw [add_zero] at ht
      refine ht.congr' ?_
      filter_upwards [hτ_top.eventually_gt_atTop 1, eventually_gt_atTop 0,
        hden_top.eventually_gt_atTop 0] with n hnτ hn0 hden_p
      have hlogτ : 0 < Real.log (τ n) := Real.log_pos hnτ
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have hd_asy_pos : 0 < d_asy n := div_pos (mul_pos hr0 Real.pi_pos) hlogτ
      have hd_pos : 0 < d n := deStripWidth_pos hr0 1 (τ n)
      have hc2n : 0 < c₂ * (n : ℝ) := mul_pos (deC2_pos hμ hr0) hn_pos
      have h4_eq : 4 * d n * (n : ℝ) / deMu α = (c₂ * (n : ℝ) / Real.log (τ n)) *
          (d n / d_asy n) := by
        dsimp [d_asy, c₂]; rw [deC2_apply]; field_simp [hμ.ne', hlogτ.ne', hd_asy_pos.ne']
      rw [h4_eq, Real.log_mul (div_pos hc2n hlogτ).ne' (div_pos hd_pos hd_asy_pos).ne',
        Real.log_div hc2n.ne' hlogτ.ne']
      field_simp [hden_p.ne']
    simpa using (hinner.inv₀ one_ne_zero).congr fun n ↦ inv_div _ _
  have hmain := hlog_xi_div.sub (hd_ratio.mul hlog_den_ratio)
  rw [zero_sub, one_mul] at hmain
  refine hmain.congr' ?_
  filter_upwards [hτ_top.eventually_gt_atTop 1, eventually_gt_atTop 0,
    hden_top.eventually_gt_atTop 0] with n hnτ hn0 hden_p
  have hd_pos : 0 < d n := deStripWidth_pos hr0 1 (τ n)
  have hd_pi : d n < Real.pi / 2 :=
    (deStripWidth_le_substrip hr0.le 1 (τ n)).trans_lt (by nlinarith [Real.pi_pos])
  have hxi_pos : 0 < deXi (d n) := deXi_pos (by rw [abs_of_pos hd_pos]; exact hd_pi)
  have hlogτ : 0 < Real.log (τ n) := Real.log_pos hnτ
  have hd_asy_pos : 0 < d_asy n := div_pos (mul_pos hr0 Real.pi_pos) hlogτ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hnum_eq : 2 * Real.pi * d n * (n : ℝ) /
      (deC1 r * (n : ℝ) / (Real.log (τ n) * (Real.log (c₂ * (n : ℝ)) -
        Real.log (Real.log (τ n))))) =
      (d n / d_asy n) * (Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (τ n))) := by
    dsimp [d_asy]; rw [deC1_apply]
    field_simp [Real.pi_ne_zero, hr0.ne', hn_pos.ne', hlogτ.ne', hden_p.ne']
  rw [deErrorFactor_apply, Real.one_rpow, mul_one,
    Real.log_mul hxi_pos.ne' (Real.exp_pos _).ne', Real.log_exp, add_div,
    show -2 * Real.pi * d n * (n : ℝ) / Real.log (4 * d n * (n : ℝ) / deMu α) /
      (deC1 r * (n : ℝ) / (Real.log (τ n) * (Real.log (c₂ * (n : ℝ)) -
        Real.log (Real.log (τ n))))) =
      -((2 * Real.pi * d n * (n : ℝ) / (deC1 r * (n : ℝ) / (Real.log (τ n) *
        (Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (τ n)))))) /
        Real.log (4 * d n * (n : ℝ) / deMu α)) by ring,
    hnum_eq, ← sub_eq_add_neg]
  congr 1; exact (mul_div_assoc _ _ _).symm

/-- Section 4.4.3 slow-$\tau$ limit (``, L1044): when $\tau(n) \to +\infty$ with
$\ln(\ln \tau(n)) / \ln(c_2 n) \to 0$ and $\ln \tau(n) / s_n^2 \to 0$,
$\frac{\ln \varphi(1, \tau(n))}{s_n^2 / \ln \tau(n)} \to -1$. -/
theorem tendsto_log_deErrorFactor_one_of_slow_tau {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) (τ : ℕ → ℝ) (hτ_top : Tendsto τ atTop atTop)
    (hslow : Tendsto (fun n : ℕ ↦
      Real.log (Real.log (τ n)) / Real.log (deC2 (deMu α) r * (n : ℝ))) atTop (𝓝 0))
    (hdiv_sn : Tendsto (fun n : ℕ ↦
      Real.log (τ n) / deSn r (deC2 (deMu α) r) n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.log (deErrorFactor α r n 1 (τ n)) /
      (deSn r (deC2 (deMu α) r) n ^ 2 / Real.log (τ n))) atTop (𝓝 (-1)) := by
  set c₂ := deC2 (deMu α) r
  have hc₂ : 0 < c₂ := deC2_pos (deMu_pos hα0 hα1) hr0
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc₂)
  have hrec : Tendsto (fun n : ℕ ↦ (Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (τ n))) /
      Real.log (c₂ * (n : ℝ))) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hslow
    rw [sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hlog_top.eventually_gt_atTop 0] with n hlog_p
    field_simp [hlog_p.ne']
  have hfac_lim : Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ)) /
      (Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (τ n)))) atTop (𝓝 1) := by
    simpa using (hrec.inv₀ one_ne_zero).congr fun n ↦ inv_div _ _
  have hden_top : Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (τ n)))
      atTop atTop := by
    refine (hrec.pos_mul_atTop zero_lt_one hlog_top).congr' ?_
    filter_upwards [hlog_top.eventually_gt_atTop 0] with n hlog_p
    exact div_mul_cancel₀ _ hlog_p.ne'
  have hsn2_div_tau : Tendsto (fun n : ℕ ↦ deSn r c₂ n ^ 2 / Real.log (τ n)) atTop atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hdiv_sn, ?_⟩)).congr' ?_
    · filter_upwards [hτ_top.eventually_gt_atTop 1,
        eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hnτ hn
      have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
      exact div_pos (Real.log_pos hnτ) (pow_pos (deSn_pos hr0 hc₂ hn') 2)
    · filter_upwards with n; simp [inv_div]
  have hexp_top : Tendsto (fun n : ℕ ↦ deC1 r * (n : ℝ) / (Real.log (τ n) *
      (Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (τ n))))) atTop atTop := by
    refine (hfac_lim.pos_mul_atTop zero_lt_one hsn2_div_tau).congr' ?_
    filter_upwards [hlog_top.eventually_gt_atTop 0,
      eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hlog_p hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
    rw [deSn_apply, Real.sq_sqrt (div_nonneg (mul_nonneg (deC1_pos hr0).le hn_pos.le) hlog_p.le)]
    field_simp [hlog_p.ne']
  have hmain := (tendsto_log_deErrorFactor_one_exact hα0 hα1 hr0 hr1 τ hτ_top hden_top
    hexp_top).mul hfac_lim
  rw [mul_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [hlog_top.eventually_gt_atTop 0, hden_top.eventually_gt_atTop 0,
    hτ_top.eventually_gt_atTop 1, eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)]
    with n hlog_p hden_p hnτ hn
  have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
  have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
  have hlogτ : 0 < Real.log (τ n) := Real.log_pos hnτ
  have hsn_sq : deSn r c₂ n ^ 2 = deC1 r * (n : ℝ) / Real.log (c₂ * (n : ℝ)) := by
    rw [deSn_apply, Real.sq_sqrt (div_nonneg (mul_nonneg (deC1_pos hr0).le hn_pos.le) hlog_p.le)]
  dsimp only [c₂] at hsn_sq hlog_p hden_p ⊢
  have hden_ne : Real.log ((n : ℝ) * deC2 (deMu α) r) - Real.log (Real.log (τ n)) ≠ 0 := by
    simpa only [mul_comm] using hden_p.ne'
  rw [hsn_sq]; field_simp [hlog_p.ne', hden_p.ne', hden_ne, hlogτ.ne']

/-- Section 4.4.3 optimal-scale limit (`` along $\tau(n) = \exp(c s_n + o(s_n))$):
when $\ln \tau(n) / s_n \to c > 0$, $\ln(\ln \tau(n)) / \ln(c_2 n) \to 1/2$, so
$\frac{\ln \varphi(1, \tau(n))}{s_n^2 / \ln \tau(n)} \to -2$. -/
theorem tendsto_log_deErrorFactor_one_of_sn_tau {α r c : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) (τ : ℕ → ℝ)
    (hτ_pos : ∀ᶠ n in atTop, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ ↦ Real.log (τ n) / deSn r (deC2 (deMu α) r) n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ Real.log (deErrorFactor α r n 1 (τ n)) /
      (deSn r (deC2 (deMu α) r) n ^ 2 / Real.log (τ n))) atTop (𝓝 (-2)) := by
  set c₂ := deC2 (deMu α) r
  have hc₂ : 0 < c₂ := deC2_pos (deMu_pos hα0 hα1) hr0
  have hsn_top : Tendsto (deSn r c₂) atTop atTop := tendsto_deSn_atTop hr0 hc₂
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc₂)
  have hlogτ_top : Tendsto (fun n : ℕ ↦ Real.log (τ n)) atTop atTop := by
    refine (hτ.pos_mul_atTop hc hsn_top).congr' ?_
    filter_upwards [hsn_top.eventually_gt_atTop 0] with n hsn_p
    exact div_mul_cancel₀ _ hsn_p.ne'
  have hτ_top : Tendsto τ atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp hlogτ_top).congr' ?_
    filter_upwards [hτ_pos] with n hnτ; exact Real.exp_log hnτ
  have hsn_ratio : Tendsto (fun n : ℕ ↦
      Real.log (c₂ * (n : ℝ) * 1 / deSn r c₂ n) / Real.log (c₂ * (n : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hinv := (tendsto_log_div_log_sn_const hr0 hc₂ one_pos).inv₀ two_ne_zero
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at hinv
    exact hinv.congr fun n ↦ inv_div _ _
  have hlog_ratio_diff : Tendsto (fun n : ℕ ↦
      Real.log (Real.log (τ n) / deSn r c₂ n) / Real.log (c₂ * (n : ℝ))) atTop (𝓝 0) :=
    ((Real.continuousAt_log hc.ne').tendsto.comp hτ).div_atTop hlog_top
  have hrec : Tendsto (fun n : ℕ ↦
      (Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (τ n))) / Real.log (c₂ * (n : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hsub := hsn_ratio.sub hlog_ratio_diff
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hlog_top.eventually_gt_atTop 0, hlogτ_top.eventually_gt_atTop 0,
      eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hlog_p hlogτ_p hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
    have hsn_pos : 0 < deSn r c₂ n := deSn_pos hr0 hc₂ hn'
    have hc2n : 0 < c₂ * (n : ℝ) := mul_pos hc₂ hn_pos
    rw [mul_one, Real.log_div hc2n.ne' hsn_pos.ne', Real.log_div hlogτ_p.ne' hsn_pos.ne']
    ring
  have hfac_lim : Tendsto (fun n : ℕ ↦
      Real.log (c₂ * (n : ℝ)) / (Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (τ n))))
      atTop (𝓝 2) := by
    have hinv := hrec.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rw [one_div, inv_inv] at hinv
    exact hinv.congr fun n ↦ inv_div _ _
  have hden_top : Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (τ n)))
      atTop atTop := by
    refine (hrec.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hlog_top).congr' ?_
    filter_upwards [hlog_top.eventually_gt_atTop 0] with n hlog_p
    exact div_mul_cancel₀ _ hlog_p.ne'
  have hsn2_div_tau : Tendsto (fun n : ℕ ↦ deSn r c₂ n ^ 2 / Real.log (τ n)) atTop atTop := by
    refine ((hτ.inv₀ hc.ne').pos_mul_atTop (inv_pos.mpr hc) hsn_top).congr' ?_
    filter_upwards with n; rw [inv_div, div_mul_eq_mul_div, ← sq]
  have hexp_top : Tendsto (fun n : ℕ ↦ deC1 r * (n : ℝ) / (Real.log (τ n) *
      (Real.log (c₂ * (n : ℝ)) - Real.log (Real.log (τ n))))) atTop atTop := by
    refine (hfac_lim.pos_mul_atTop two_pos hsn2_div_tau).congr' ?_
    filter_upwards [hlog_top.eventually_gt_atTop 0,
      eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hlog_p hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
    rw [deSn_apply, Real.sq_sqrt (div_nonneg (mul_nonneg (deC1_pos hr0).le hn_pos.le) hlog_p.le)]
    field_simp [hlog_p.ne']
  have hmain := (tendsto_log_deErrorFactor_one_exact hα0 hα1 hr0 hr1 τ hτ_top hden_top
    hexp_top).mul hfac_lim
  rw [show (-1 : ℝ) * 2 = -2 by norm_num] at hmain
  refine hmain.congr' ?_
  filter_upwards [hlog_top.eventually_gt_atTop 0, hden_top.eventually_gt_atTop 0,
    hlogτ_top.eventually_gt_atTop 0, eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)]
    with n hlog_p hden_p hlogτ_p hn
  have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
  have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
  have hsn_sq : deSn r c₂ n ^ 2 = deC1 r * (n : ℝ) / Real.log (c₂ * (n : ℝ)) := by
    rw [deSn_apply, Real.sq_sqrt (div_nonneg (mul_nonneg (deC1_pos hr0).le hn_pos.le) hlog_p.le)]
  dsimp only [c₂] at hsn_sq hlog_p hden_p ⊢
  have hden_ne : Real.log ((n : ℝ) * deC2 (deMu α) r) - Real.log (Real.log (τ n)) ≠ 0 := by
    simpa only [mul_comm] using hden_p.ne'
  rw [hsn_sq]; field_simp [hlog_p.ne', hden_p.ne', hden_ne, hlogτ_p.ne']

end Papers.arxiv_2107_05860
