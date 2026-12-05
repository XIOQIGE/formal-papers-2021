module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Du, M. Monir Uddin, A. Mostakim Fony,
   Md. Tanzim Hossain, and Mohammaed Sahadat-Hossain, "Frequency Limited H_2 Optimal Model
   Reduction of Large-Scale Sparse Dynamical Systems", arXiv:2101.04566 (v1),
   https://arxiv.org/abs/2101.04566. Original paper copyright (c) 2021 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2101_04566.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# Scalar Resolvent Integrals and Upper-Triangular Frequency-Limited Filter Limits

This module establishes the exact scalar imaginary-axis resolvent integral formula and the
symmetric principal-value limits on $[-R, R]$ as $R \to +\infty$ for Hurwitz poles and
upper-triangular Schur matrices, connecting the frequency-limited filter integrals of Section 3 of
Xin Du, M. Monir Uddin, A. Mostakim Fony, Md. Tanzim Hossain, and Mohammaed Sahadat-Hossain,
*Frequency Limited $\mathcal{H}_2$ Optimal Model Reduction of Large-Scale Sparse Dynamical Systems*
(`arXiv:2101.04566v1`) to the infinite-horizon Lyapunov equations of Section 2 under standard Lean
axioms:

1. **Exact arctangent-logarithm resolvent integral and principal-value limits**:
   * `integral_inv_imag_sub_eq_arctan_sub_log`: explicit real-and-imaginary evaluation of
     $\int_{\omega_1}^{\omega_2} (\imath \nu - \mu)^{-1}\,d\nu$ for $\mathrm{Re}(\mu) < 0$.
   * `tendsto_pv_inv_imag_sub`: $\lim_{R \to +\infty} \int_{-R}^R (\imath \nu - \mu)^{-1}\,d\nu
     = \pi$ for $\mathrm{Re}(\mu) < 0$.
   * `tendsto_pv_pow_inv_imag_sub`: $\lim_{R \to +\infty} \int_{-R}^R (\imath \nu - \mu)^{-m}\,d\nu
     = 0$ for $\mathrm{Re}(\mu) < 0$ and $m \ge 2$.
2. **Upper-triangular matrix filter limit**:
   * `tendsto_freqLimitedFilterLeft_of_isUpperTriangular`: for any upper-triangular matrix
     $S \in M_d(\mathbb{C})$ with $\mathrm{Re}(S_{jj}) < 0$, expanding $(\imath \nu I_d - S)^{-1}$
     as a finite nilpotent Neumann series shows that `freqLimitedFilterLeft 1 S (-R) R` converges
     to $\frac{1}{2} I_d$ as $R \to +\infty$ without diagonalizability assumptions.

## Main declarations

* `Papers.arxiv_2101_04566.integral_inv_imag_sub_eq_arctan_sub_log`
* `Papers.arxiv_2101_04566.tendsto_pv_inv_imag_sub`
* `Papers.arxiv_2101_04566.tendsto_pv_pow_inv_imag_sub`
* `Papers.arxiv_2101_04566.tendsto_freqLimitedFilterLeft_of_isUpperTriangular`

## Source correspondence

All references are to `main1.tex` (`arXiv:2101.04566v1`):
* Section 2, \eqref{eq:stablyapunov}, and Section 3,
  \eqref{eq:sec:flmor:flgram}--\eqref{eq:flmor:flimgrams}.
-/

@[expose] public section

namespace Papers.arxiv_2101_04566

open Filter Matrix MeasureTheory Topology
open scoped Matrix

/-! ### 1. Scalar Resolvent Integral and Principal-Value Limits -/

section ScalarResolventLimits

/-- Explicit real-and-imaginary evaluation of the scalar imaginary-axis resolvent integral for a
Hurwitz pole $\mu \in \mathbb{C}$ ($\mathrm{Re}(\mu) < 0$, with $a = -\mathrm{Re}(\mu) > 0$ and
$b = \mathrm{Im}(\mu)$):
$$\int_{\omega_1}^{\omega_2} (\imath \nu - \mu)^{-1}\,d\nu
  = \left(\arctan\frac{\omega_2 - b}{a} - \arctan\frac{\omega_1 - b}{a}\right)
    - \frac{\imath}{2}\left(\ln((\omega_2 - b)^2 + a^2) - \ln((\omega_1 - b)^2 + a^2)\right).$$ -/
theorem integral_inv_imag_sub_eq_arctan_sub_log {μ : ℂ} (hμ : μ.re < 0) (ω₁ ω₂ : ℝ) :
    let a : ℝ := -μ.re
    let b : ℝ := μ.im
    ∫ ν in ω₁..ω₂, (Complex.I * (ν : ℂ) - μ)⁻¹ =
      ((Real.arctan ((ω₂ - b) / a) - Real.arctan ((ω₁ - b) / a) : ℝ) : ℂ) -
        (Complex.I / 2) *
          ((Real.log ((ω₂ - b) ^ 2 + a ^ 2) - Real.log ((ω₁ - b) ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  intro a b
  have ha : 0 < a := neg_pos.mpr hμ
  have hden_pos : ∀ t : ℝ, 0 < (t - b) ^ 2 + a ^ 2 := fun t ↦ by positivity
  let F : ℝ → ℂ := fun t ↦
    ((Real.arctan ((t - b) / a) : ℝ) : ℂ) -
      (Complex.I / 2) * ((Real.log ((t - b) ^ 2 + a ^ 2) : ℝ) : ℂ)
  have hderiv : ∀ t ∈ Set.uIcc ω₁ ω₂, HasDerivAt F (Complex.I * (t : ℂ) - μ)⁻¹ t := by
    intro t _
    have hd_lin : HasDerivAt (fun s : ℝ ↦ (s - b) / a) (1 / a) t := by
      simpa using ((hasDerivAt_id t).sub_const b).div_const a
    have hd_atan : HasDerivAt (fun s : ℝ ↦ Real.arctan ((s - b) / a))
        (a / ((t - b) ^ 2 + a ^ 2)) t := by
      refine ((Real.hasDerivAt_arctan ((t - b) / a)).comp t hd_lin).congr_deriv ?_
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp [ha_ne]
      ring
    have hd_quad : HasDerivAt (fun s : ℝ ↦ (s - b) ^ 2 + a ^ 2) (2 * (t - b)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ s - b) 1 t := (hasDerivAt_id t).sub_const b
      have hsq : HasDerivAt (fun s : ℝ ↦ (s - b) * (s - b)) (1 * (t - b) + (t - b) * 1) t :=
        hsub.mul hsub
      have hsq2 : HasDerivAt (fun s : ℝ ↦ (s - b) ^ 2) (2 * (t - b)) t := by
        convert hsq using 1
        · ext s; ring
        · ring
      exact hsq2.add_const (a ^ 2)
    have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log ((s - b) ^ 2 + a ^ 2))
        (2 * (t - b) / ((t - b) ^ 2 + a ^ 2)) t :=
      hd_quad.log (hden_pos t).ne'
    have hd_F : HasDerivAt F
        (((a / ((t - b) ^ 2 + a ^ 2) : ℝ) : ℂ) -
          (Complex.I / 2) * ((2 * (t - b) / ((t - b) ^ 2 + a ^ 2) : ℝ) : ℂ)) t :=
      hd_atan.ofReal_comp.sub (hd_log.ofReal_comp.const_mul (Complex.I / 2))
    refine hd_F.congr_deriv ?_
    have hz : Complex.I * (t : ℂ) - μ = ((a : ℝ) : ℂ) + Complex.I * ((t - b : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [a, b]
    have hprod : ((((a / ((t - b) ^ 2 + a ^ 2) : ℝ) : ℂ) -
        (Complex.I / 2) * ((2 * (t - b) / ((t - b) ^ 2 + a ^ 2) : ℝ) : ℂ))) *
        (Complex.I * (t : ℂ) - μ) = 1 := by
      rw [hz]
      set D : ℂ := (((t - b) ^ 2 + a ^ 2 : ℝ) : ℂ)
      have hden_c : D ≠ 0 := Complex.ofReal_ne_zero.mpr (hden_pos t).ne'
      have hlhs : (((a / ((t - b) ^ 2 + a ^ 2) : ℝ) : ℂ) -
          (Complex.I / 2) * ((2 * (t - b) / ((t - b) ^ 2 + a ^ 2) : ℝ) : ℂ)) =
          (((a : ℝ) : ℂ) - Complex.I * ((t - b : ℝ) : ℂ)) / D := by
        simp only [D, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [hden_c]
      have hnum_eq : (((a : ℝ) : ℂ) - Complex.I * ((t - b : ℝ) : ℂ)) *
          (((a : ℝ) : ℂ) + Complex.I * ((t - b : ℝ) : ℂ)) = D := by
        have hI2 : (((a : ℝ) : ℂ) - Complex.I * ((t - b : ℝ) : ℂ)) *
            (((a : ℝ) : ℂ) + Complex.I * ((t - b : ℝ) : ℂ)) =
            ((a : ℝ) : ℂ) ^ 2 - Complex.I ^ 2 * ((t - b : ℝ) : ℂ) ^ 2 := by ring
        rw [hI2, Complex.I_sq]
        simp only [D]
        push_cast
        ring
      rw [hlhs, div_mul_eq_mul_div, hnum_eq, div_self hden_c]
    exact eq_inv_of_mul_eq_one_left hprod
  have hcont : Continuous fun ν : ℝ ↦ (Complex.I * (ν : ℂ) - μ)⁻¹ :=
    ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const).inv₀ fun ν h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable ω₁ ω₂)
  dsimp only [F] at hftc
  rw [hftc]
  push_cast
  ring

/-- **Symmetric Cauchy principal-value limit for a simple Hurwitz pole**: for
$\mathrm{Re}(\mu) < 0$, $\lim_{R \to +\infty} \int_{-R}^R (\imath \nu - \mu)^{-1}\,d\nu = \pi$. -/
theorem tendsto_pv_inv_imag_sub {μ : ℂ} (hμ : μ.re < 0) :
    Tendsto (fun R : ℝ ↦ ∫ ν in (-R)..R, (Complex.I * (ν : ℂ) - μ)⁻¹)
      atTop (𝓝 (Real.pi : ℂ)) := by
  let a : ℝ := -μ.re
  let b : ℝ := μ.im
  have ha : 0 < a := neg_pos.mpr hμ
  have htop : Tendsto (fun R : ℝ ↦ (R - b) / a) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const ha
  have hbot : Tendsto (fun R : ℝ ↦ (-R - b) / a) atTop atBot := by
    have h1 : Tendsto (fun R : ℝ ↦ -R + (-b)) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds
    have h2 : Tendsto (fun R : ℝ ↦ (-R + (-b)) * a⁻¹) atTop atBot :=
      h1.atBot_mul_const (inv_pos.mpr ha)
    simpa only [sub_eq_add_neg, div_eq_mul_inv] using h2
  have hatan1 : Tendsto (fun R : ℝ ↦ Real.arctan ((R - b) / a)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htop
  have hatan2 : Tendsto (fun R : ℝ ↦ Real.arctan ((-R - b) / a)) atTop (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hbot
  have hreal : Tendsto (fun R : ℝ ↦ Real.arctan ((R - b) / a) - Real.arctan ((-R - b) / a))
      atTop (𝓝 Real.pi) := by
    simpa [sub_neg_eq_add] using hatan1.sub hatan2
  have hrat : Tendsto (fun R : ℝ ↦ ((R - b) ^ 2 + a ^ 2) / ((-R - b) ^ 2 + a ^ 2))
      atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
    have hnum : Tendsto (fun R : ℝ ↦ (1 - b * R⁻¹) ^ 2 + (a * R⁻¹) ^ 2) atTop (𝓝 (1 : ℝ)) := by
      have h0 := (((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := b)).mul hinv)).pow 2).add
        (((tendsto_const_nhds (x := a)).mul hinv).pow 2)
      simpa using h0
    have hden : Tendsto (fun R : ℝ ↦ (1 + b * R⁻¹) ^ 2 + (a * R⁻¹) ^ 2) atTop (𝓝 (1 : ℝ)) := by
      have h0 := (((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := b)).mul hinv)).pow 2).add
        (((tendsto_const_nhds (x := a)).mul hinv).pow 2)
      simpa using h0
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hR_ne : R ≠ 0 := hR.ne'
    have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR_ne
    calc ((1 - b * R⁻¹) ^ 2 + (a * R⁻¹) ^ 2) / ((1 + b * R⁻¹) ^ 2 + (a * R⁻¹) ^ 2)
        = (((1 - b * R⁻¹) ^ 2 + (a * R⁻¹) ^ 2) * R ^ 2) /
            (((1 + b * R⁻¹) ^ 2 + (a * R⁻¹) ^ 2) * R ^ 2) :=
          (mul_div_mul_right _ _ hR2).symm
      _ = ((R - b) ^ 2 + a ^ 2) / ((-R - b) ^ 2 + a ^ 2) := by
          congr 1
          · field_simp [hR_ne]
          · field_simp [hR_ne]; ring
  have hlog : Tendsto (fun R : ℝ ↦
      Real.log ((R - b) ^ 2 + a ^ 2) - Real.log ((-R - b) ^ 2 + a ^ 2)) atTop (𝓝 (0 : ℝ)) := by
    have hcomp : Tendsto (fun R : ℝ ↦
        Real.log (((R - b) ^ 2 + a ^ 2) / ((-R - b) ^ 2 + a ^ 2))) atTop (𝓝 (0 : ℝ)) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
    refine hcomp.congr fun R ↦ ?_
    exact Real.log_div (by positivity) (by positivity)
  have hcomb : Tendsto (fun R : ℝ ↦
      (((Real.arctan ((R - b) / a) - Real.arctan ((-R - b) / a) : ℝ) : ℂ) -
        (Complex.I / 2) *
          ((Real.log ((R - b) ^ 2 + a ^ 2) - Real.log ((-R - b) ^ 2 + a ^ 2) : ℝ) : ℂ)))
      atTop (𝓝 (Real.pi : ℂ)) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).sub
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlog).const_mul (Complex.I / 2))
  refine hcomb.congr fun R ↦ ?_
  exact (integral_inv_imag_sub_eq_arctan_sub_log hμ (-R) R).symm

private noncomputable def resolventChain (L : List ℂ) (ν : ℝ) : ℂ :=
  (L.map fun μ ↦ (Complex.I * (ν : ℂ) - μ)⁻¹).prod

private lemma continuous_resolventChain {L : List ℂ} (hL : ∀ μ ∈ L, μ.re < 0) :
    Continuous (resolventChain L) := by
  induction L with
  | nil =>
    exact (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℂ)).congr fun ν ↦ by
      simp [resolventChain]
  | cons μ rest ih =>
    have hμ : μ.re < 0 := hL μ List.mem_cons_self
    have hc1 : Continuous fun ν : ℝ ↦ (Complex.I * (ν : ℂ) - μ)⁻¹ :=
      ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const).inv₀ fun ν h0 ↦ by
        have hre := congrArg Complex.re h0; simp at hre; linarith
    exact (hc1.mul (ih fun z hz ↦ hL z (List.mem_cons_of_mem μ hz))).congr fun ν ↦ by
      simp [resolventChain]

/-- **Vanishing symmetric principal-value limit for higher Hurwitz resolvent powers** ($m \ge 2$):
for $\mathrm{Re}(\mu) < 0$ and $m \ge 2$,
$\lim_{R \to +\infty} \int_{-R}^R (\imath \nu - \mu)^{-m}\,d\nu = 0$. -/
theorem tendsto_pv_pow_inv_imag_sub {μ : ℂ} (hμ : μ.re < 0) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun R : ℝ ↦ ∫ ν in (-R)..R, (Complex.I * (ν : ℂ) - μ)⁻¹ ^ m)
      atTop (𝓝 (0 : ℂ)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, (Nat.sub_add_cancel hm).symm⟩
  have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  let F : ℝ → ℂ := fun t ↦ (Complex.I / ((k + 1 : ℕ) : ℂ)) * (Complex.I * (t : ℂ) - μ)⁻¹ ^ (k + 1)
  have hne : ∀ t : ℝ, Complex.I * (t : ℂ) - μ ≠ 0 := fun t h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hderiv : ∀ R : ℝ, ∀ t ∈ Set.uIcc (-R) R,
      HasDerivAt F ((Complex.I * (t : ℂ) - μ)⁻¹ ^ (k + 2)) t := by
    intro R t _
    set z : ℂ := Complex.I * (t : ℂ) - μ
    have hz : z ≠ 0 := hne t
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) - μ) Complex.I t := by
      simpa using (((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).sub_const μ)
    have hinv : HasDerivAt (fun s : ℝ ↦ (Complex.I * (s : ℂ) - μ)⁻¹)
        (-(z ^ 2)⁻¹ * Complex.I) t :=
      (hasDerivAt_inv hz).comp t hlin
    have hpow_raw : HasDerivAt ((fun s : ℝ ↦ (Complex.I * (s : ℂ) - μ)⁻¹) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * z⁻¹ ^ k * (-(z ^ 2)⁻¹ * Complex.I)) t := by
      simpa [z] using hinv.pow (k + 1)
    have hpow : HasDerivAt (fun s : ℝ ↦ (Complex.I * (s : ℂ) - μ)⁻¹ ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * z⁻¹ ^ k * (-(z ^ 2)⁻¹ * Complex.I)) t :=
      hpow_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine (hpow.const_mul (Complex.I / ((k + 1 : ℕ) : ℂ))).congr_deriv ?_
    change (Complex.I / ((k + 1 : ℕ) : ℂ)) *
        (((k + 1 : ℕ) : ℂ) * z⁻¹ ^ k * (-(z ^ 2)⁻¹ * Complex.I)) = z⁻¹ ^ (k + 2)
    have hI2 : (Complex.I / ((k + 1 : ℕ) : ℂ)) *
        (((k + 1 : ℕ) : ℂ) * z⁻¹ ^ k * (-(z ^ 2)⁻¹ * Complex.I)) =
        (-Complex.I ^ 2) * (((k + 1 : ℕ) : ℂ) / ((k + 1 : ℕ) : ℂ)) *
          (z⁻¹ ^ k * (z ^ 2)⁻¹) := by ring
    rw [hI2, Complex.I_sq, div_self hk1_ne, ← inv_pow z 2, ← pow_add]
    ring
  have hcont : Continuous fun ν : ℝ ↦ (Complex.I * (ν : ℂ) - μ)⁻¹ ^ (k + 2) :=
    (((continuous_const.mul Complex.continuous_ofReal).sub continuous_const).inv₀ hne).pow (k + 2)
  have hnorm_inv : ∀ s : ℝ → ℝ, Tendsto (fun R : ℝ ↦ |s R|) atTop atTop →
      Tendsto (fun R : ℝ ↦ (Complex.I * (s R : ℂ) - μ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    intro s hs
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_top : Tendsto (fun R : ℝ ↦ ‖Complex.I * (s R : ℂ) - μ‖) atTop atTop :=
      tendsto_atTop_mono (fun R ↦ by
        have h1 : ‖Complex.I * (s R : ℂ)‖ - ‖μ‖ ≤ ‖Complex.I * (s R : ℂ) - μ‖ :=
          norm_sub_norm_le _ _
        have h2 : ‖Complex.I * (s R : ℂ)‖ = |s R| := by simp
        linarith) (hs.atTop_add (tendsto_const_nhds (x := -‖μ‖)))
    simpa [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hnorm_top
  have hF_top : Tendsto F atTop (𝓝 (0 : ℂ)) := by
    have h1 := ((hnorm_inv id tendsto_abs_atTop_atTop).pow (k + 1)).const_mul
      (Complex.I / ((k + 1 : ℕ) : ℂ))
    simpa [F] using h1
  have hF_neg : Tendsto (fun R : ℝ ↦ F (-R)) atTop (𝓝 (0 : ℂ)) := by
    have habs : Tendsto (fun R : ℝ ↦ |-R|) atTop atTop := by
      simpa [abs_neg] using tendsto_abs_atTop_atTop
    have h1 := ((hnorm_inv (fun R ↦ -R) habs).pow (k + 1)).const_mul
      (Complex.I / ((k + 1 : ℕ) : ℂ))
    simpa [F] using h1
  have hdiff : Tendsto (fun R : ℝ ↦ F R - F (-R)) atTop (𝓝 (0 : ℂ)) := by
    simpa using hF_top.sub hF_neg
  refine hdiff.congr fun R ↦ ?_
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv R)
    (hcont.intervalIntegrable (-R) R)).symm

private lemma inv_imag_sub_mul_eq_sub {μ₁ μ₂ : ℂ} (h1 : μ₁.re < 0) (h2 : μ₂.re < 0)
    (hne : μ₁ ≠ μ₂) (ν : ℝ) :
    (Complex.I * (ν : ℂ) - μ₁)⁻¹ * (Complex.I * (ν : ℂ) - μ₂)⁻¹ =
      (μ₁ - μ₂)⁻¹ * ((Complex.I * (ν : ℂ) - μ₁)⁻¹ - (Complex.I * (ν : ℂ) - μ₂)⁻¹) := by
  have hz1 : Complex.I * (ν : ℂ) - μ₁ ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hz2 : Complex.I * (ν : ℂ) - μ₂ ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hd : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hz1, hz2, hd]
  ring

private lemma resolventChain_all_eq {L : List ℂ} {μ₀ : ℂ} (hall : ∀ μ ∈ L, μ = μ₀) (ν : ℝ) :
    resolventChain L ν = (Complex.I * (ν : ℂ) - μ₀)⁻¹ ^ L.length := by
  induction L with
  | nil => simp [resolventChain]
  | cons μ rest ih =>
    have hμ : μ = μ₀ := hall μ List.mem_cons_self
    have hih := ih fun z hz ↦ hall z (List.mem_cons_of_mem μ hz)
    change (Complex.I * (ν : ℂ) - μ)⁻¹ * resolventChain rest ν = _
    rw [hμ, hih, List.length_cons, pow_succ']

private lemma tendsto_pv_resolventChain :
    ∀ n : ℕ, ∀ {L : List ℂ}, L.length = n → 2 ≤ n → (∀ μ ∈ L, μ.re < 0) →
      Tendsto (fun R : ℝ ↦ ∫ ν in (-R)..R, resolventChain L ν) atTop (𝓝 (0 : ℂ)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L hlen hn2 hL
    cases L with
    | nil => simp at hlen; omega
    | cons μ₀ rest =>
      by_cases hall : ∀ μ ∈ μ₀ :: rest, μ = μ₀
      · have hμ₀ : μ₀.re < 0 := hL μ₀ List.mem_cons_self
        have hp := tendsto_pv_pow_inv_imag_sub hμ₀ (hlen ▸ hn2)
        exact hp.congr fun R ↦ intervalIntegral.integral_congr fun ν _ ↦
          (resolventChain_all_eq hall ν).symm
      · push Not at hall
        obtain ⟨μ₁, hmem, hne⟩ := hall
        have hmem_rest : μ₁ ∈ rest := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl hne
          · exact h
        obtain ⟨L₁, L₂, rfl⟩ := List.mem_iff_append.mp hmem_rest
        have hperm : ∀ ν : ℝ, resolventChain (μ₀ :: (L₁ ++ μ₁ :: L₂)) ν =
            resolventChain (μ₀ :: μ₁ :: (L₁ ++ L₂)) ν := fun ν ↦ by
          simp only [resolventChain, List.map_cons, List.map_append, List.prod_cons,
            List.prod_append]
          ring
        have hμ₀ : μ₀.re < 0 := hL μ₀ List.mem_cons_self
        have hμ₁ : μ₁.re < 0 := hL μ₁ (List.mem_cons_of_mem μ₀ hmem_rest)
        have hL12 : ∀ μ ∈ L₁ ++ L₂, μ.re < 0 := fun μ hμ ↦ by
          rcases List.mem_append.mp hμ with h1 | h2
          · exact hL μ (List.mem_cons_of_mem μ₀ (List.mem_append_left _ h1))
          · exact hL μ (List.mem_cons_of_mem μ₀
              (List.mem_append_right _ (List.mem_cons_of_mem μ₁ h2)))
        cases htail : L₁ ++ L₂ with
        | nil =>
          have hc0 : Continuous fun ν : ℝ ↦ (Complex.I * (ν : ℂ) - μ₀)⁻¹ :=
            (continuous_resolventChain (L := [μ₀]) (by simp [hμ₀])).congr fun ν ↦ by
              simp [resolventChain]
          have hc1 : Continuous fun ν : ℝ ↦ (Complex.I * (ν : ℂ) - μ₁)⁻¹ :=
            (continuous_resolventChain (L := [μ₁]) (by simp [hμ₁])).congr fun ν ↦ by
              simp [resolventChain]
          have hsub : Tendsto (fun R : ℝ ↦ (μ₀ - μ₁)⁻¹ *
              ((∫ ν in (-R)..R, (Complex.I * (ν : ℂ) - μ₀)⁻¹) -
                (∫ ν in (-R)..R, (Complex.I * (ν : ℂ) - μ₁)⁻¹))) atTop (𝓝 (0 : ℂ)) := by
            simpa using ((tendsto_pv_inv_imag_sub hμ₀).sub
              (tendsto_pv_inv_imag_sub hμ₁)).const_mul (μ₀ - μ₁)⁻¹
          refine hsub.congr fun R ↦ ?_
          rw [← intervalIntegral.integral_sub (hc0.intervalIntegrable (-R) R)
            (hc1.intervalIntegrable (-R) R), ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun ν _ ↦ ?_
          rw [hperm ν, htail]
          simpa [resolventChain] using (inv_imag_sub_mul_eq_sub hμ₀ hμ₁ hne.symm ν).symm
        | cons μ₂ tail' =>
          let La : List ℂ := μ₀ :: μ₂ :: tail'
          let Lb : List ℂ := μ₁ :: μ₂ :: tail'
          have hLa_re : ∀ μ ∈ La, μ.re < 0 := fun μ hμ ↦ by
            rcases List.mem_cons.mp hμ with rfl | hm
            · exact hμ₀
            · exact hL12 μ (htail ▸ hm)
          have hLb_re : ∀ μ ∈ Lb, μ.re < 0 := fun μ hμ ↦ by
            rcases List.mem_cons.mp hμ with rfl | hm
            · exact hμ₁
            · exact hL12 μ (htail ▸ hm)
          have hlen_sum : L₁.length + L₂.length + 2 = n := by
            simp [List.length_append] at hlen; omega
          have hlen_tail : (μ₂ :: tail').length = L₁.length + L₂.length := by
            simpa [List.length_append] using congrArg List.length htail.symm
          have hLa_len : La.length = n - 1 := by
            dsimp [La]; simp at hlen_tail; omega
          have hLb_len : Lb.length = n - 1 := by
            dsimp [Lb]; simp at hlen_tail; omega
          have hn_lt : n - 1 < n := by omega
          have hn1_ge : 2 ≤ n - 1 := by simp at hlen_tail; omega
          have hta := ih (n - 1) hn_lt hLa_len hn1_ge hLa_re
          have htb := ih (n - 1) hn_lt hLb_len hn1_ge hLb_re
          have hcLa := continuous_resolventChain hLa_re
          have hcLb := continuous_resolventChain hLb_re
          have hsub : Tendsto (fun R : ℝ ↦ (μ₀ - μ₁)⁻¹ *
              ((∫ ν in (-R)..R, resolventChain La ν) -
                (∫ ν in (-R)..R, resolventChain Lb ν))) atTop (𝓝 (0 : ℂ)) := by
            simpa using (hta.sub htb).const_mul (μ₀ - μ₁)⁻¹
          refine hsub.congr fun R ↦ ?_
          rw [← intervalIntegral.integral_sub (hcLa.intervalIntegrable (-R) R)
            (hcLb.intervalIntegrable (-R) R), ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun ν _ ↦ ?_
          rw [hperm ν, htail]
          simp only [La, Lb, resolventChain, List.map_cons, List.prod_cons]
          have hid := inv_imag_sub_mul_eq_sub hμ₀ hμ₁ hne.symm ν
          calc (μ₀ - μ₁)⁻¹ * ((Complex.I * (ν : ℂ) - μ₀)⁻¹ *
                ((Complex.I * (ν : ℂ) - μ₂)⁻¹ *
                  (List.map (fun μ ↦ (Complex.I * (ν : ℂ) - μ)⁻¹) tail').prod) -
                (Complex.I * (ν : ℂ) - μ₁)⁻¹ *
                ((Complex.I * (ν : ℂ) - μ₂)⁻¹ *
                  (List.map (fun μ ↦ (Complex.I * (ν : ℂ) - μ)⁻¹) tail').prod))
              = ((μ₀ - μ₁)⁻¹ *
                  ((Complex.I * (ν : ℂ) - μ₀)⁻¹ - (Complex.I * (ν : ℂ) - μ₁)⁻¹)) *
                  ((Complex.I * (ν : ℂ) - μ₂)⁻¹ *
                    (List.map (fun μ ↦ (Complex.I * (ν : ℂ) - μ)⁻¹) tail').prod) := by ring
            _ = (Complex.I * (ν : ℂ) - μ₀)⁻¹ *
                ((Complex.I * (ν : ℂ) - μ₁)⁻¹ *
                  ((Complex.I * (ν : ℂ) - μ₂)⁻¹ *
                    (List.map (fun μ ↦ (Complex.I * (ν : ℂ) - μ)⁻¹) tail').prod)) := by
                rw [← hid]; ring

end ScalarResolventLimits

/-! ### 2. Upper-Triangular Schur Resolvent Filter Limit -/

section UpperTriangularFilterLimit

open scoped Matrix.Norms.L2Operator

private noncomputable def evalChainSum (terms : List (ℂ × List ℂ)) (ν : ℝ) : ℂ :=
  (terms.map fun p ↦ p.1 * resolventChain p.2 ν).sum

private lemma continuous_evalChainSum {terms : List (ℂ × List ℂ)}
    (ht : ∀ p ∈ terms, ∀ μ ∈ p.2, μ.re < 0) :
    Continuous (evalChainSum terms) := by
  induction terms with
  | nil =>
    exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ)).congr fun ν ↦ by
      simp [evalChainSum]
  | cons p rest ih =>
    have hc1 : Continuous fun ν : ℝ ↦ p.1 * resolventChain p.2 ν :=
      continuous_const.mul (continuous_resolventChain (ht p List.mem_cons_self))
    exact (hc1.add (ih fun q hq ↦ ht q (List.mem_cons_of_mem p hq))).congr fun ν ↦ by
      simp [evalChainSum]

private lemma evalChainSum_append (t₁ t₂ : List (ℂ × List ℂ)) (ν : ℝ) :
    evalChainSum (t₁ ++ t₂) ν = evalChainSum t₁ ν + evalChainSum t₂ ν := by
  simp [evalChainSum, List.map_append, List.sum_append]

private lemma tendsto_pv_evalChainSum {terms : List (ℂ × List ℂ)}
    (ht : ∀ p ∈ terms, 2 ≤ p.2.length ∧ ∀ μ ∈ p.2, μ.re < 0) :
    Tendsto (fun R : ℝ ↦ ∫ ν in (-R)..R, evalChainSum terms ν) atTop (𝓝 (0 : ℂ)) := by
  induction terms with
  | nil =>
    exact tendsto_const_nhds.congr fun R ↦ by simp [evalChainSum]
  | cons p rest ih =>
    obtain ⟨hp_len, hp_re⟩ := ht p List.mem_cons_self
    have hrest := fun q hq ↦ ht q (List.mem_cons_of_mem p hq)
    have hc1 : Continuous fun ν : ℝ ↦ p.1 * resolventChain p.2 ν :=
      continuous_const.mul (continuous_resolventChain hp_re)
    have hc2 : Continuous (evalChainSum rest) :=
      continuous_evalChainSum fun q hq ↦ (hrest q hq).2
    have ht1 : Tendsto (fun R : ℝ ↦ ∫ ν in (-R)..R, p.1 * resolventChain p.2 ν)
        atTop (𝓝 (0 : ℂ)) := by
      have hpv := (tendsto_pv_resolventChain p.2.length rfl hp_len hp_re).const_mul p.1
      rw [mul_zero] at hpv
      exact hpv.congr fun R ↦ (intervalIntegral.integral_const_mul p.1 _).symm
    have hsum : Tendsto (fun R : ℝ ↦
        (∫ ν in (-R)..R, p.1 * resolventChain p.2 ν) +
          (∫ ν in (-R)..R, evalChainSum rest ν)) atTop (𝓝 (0 : ℂ)) := by
      simpa using ht1.add (ih hrest)
    refine hsum.congr fun R ↦ ?_
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable (-R) R)
      (hc2.intervalIntegrable (-R) R)]
    exact intervalIntegral.integral_congr fun ν _ ↦ by simp [evalChainSum]

private def triChainTerms {d : ℕ} (S N : Matrix (Fin d) (Fin d) ℂ) :
    ℕ → Fin d → Fin d → List (ℂ × List ℂ)
  | 0, i, j => if i = j then [(1, [S i i])] else []
  | k + 1, i, j =>
      (List.finRange d).flatMap fun m ↦
        (triChainTerms S N k m j).map fun p ↦ (N i m * p.1, S i i :: p.2)

private lemma mem_triChainTerms_spec {d : ℕ} {S N : Matrix (Fin d) (Fin d) ℂ}
    (hre : ∀ j : Fin d, (S j j).re < 0) :
    ∀ (k : ℕ) (i j : Fin d) (p : ℂ × List ℂ),
      p ∈ triChainTerms S N k i j → p.2.length = k + 1 ∧ ∀ μ ∈ p.2, μ.re < 0 := by
  intro k
  induction k with
  | zero =>
    intro i j p hp
    simp only [triChainTerms] at hp
    split_ifs at hp with hij
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨rfl, fun μ hμ ↦ by simp only [List.mem_singleton] at hμ; subst hμ; exact hre i⟩
    · simp at hp
  | succ k ih =>
    intro i j p hp
    simp only [triChainTerms, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hp
    obtain ⟨m, q, hq, rfl⟩ := hp
    obtain ⟨hq_len, hq_re⟩ := ih m j q hq
    refine ⟨by simp [hq_len], fun μ hμ ↦ ?_⟩
    rcases List.mem_cons.mp hμ with rfl | hm
    · exact hre i
    · exact hq_re μ hm

private lemma evalChainSum_map_cons (a μ₀ : ℂ) (terms : List (ℂ × List ℂ)) (ν : ℝ) :
    evalChainSum (terms.map fun p ↦ (a * p.1, μ₀ :: p.2)) ν =
      a * (Complex.I * (ν : ℂ) - μ₀)⁻¹ * evalChainSum terms ν := by
  induction terms with
  | nil => simp [evalChainSum]
  | cons p rest ih =>
    simp only [List.map_cons, evalChainSum, List.sum_cons, resolventChain, List.prod_cons] at ih ⊢
    rw [ih]
    ring

private lemma evalChainSum_flatMap_finRange {d : ℕ} (f : Fin d → List (ℂ × List ℂ)) (ν : ℝ) :
    evalChainSum ((List.finRange d).flatMap f) ν = ∑ m : Fin d, evalChainSum (f m) ν := by
  have h1 : ∀ L : List (Fin d),
      evalChainSum (L.flatMap f) ν = (L.map fun m ↦ evalChainSum (f m) ν).sum := by
    intro L
    induction L with
    | nil => simp [evalChainSum]
    | cons m rest ih =>
      simp only [List.flatMap_cons, evalChainSum_append, List.map_cons, List.sum_cons, ih]
  rw [h1, ← Fin.sum_univ_def]

private lemma tri_resolvent_eq_geom {d : ℕ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hS : S.IsUpperTriangular) (hre : ∀ j : Fin d, (S j j).re < 0) (ν : ℝ) :
    let D : Matrix (Fin d) (Fin d) ℂ := diagonal (diag S)
    let N : Matrix (Fin d) (Fin d) ℂ := S - D
    let R₀ : Matrix (Fin d) (Fin d) ℂ := diagonal fun j ↦ (Complex.I * (ν : ℂ) - S j j)⁻¹
    let U : Matrix (Fin d) (Fin d) ℂ := R₀ * N
    ((Complex.I * (ν : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) - S)⁻¹ =
      ∑ k ∈ Finset.range d, U ^ k * R₀ := by
  intro D N R₀ U
  have hne : ∀ j : Fin d, Complex.I * (ν : ℂ) - S j j ≠ 0 := fun j h0 ↦ by
    have hr := congrArg Complex.re h0; simp at hr; linarith [hre j]
  have hU_strict : ∀ i j : Fin d, U i j ≠ 0 → i.val < j.val := by
    intro i j hij
    have hmul : U i j = (Complex.I * (ν : ℂ) - S i i)⁻¹ * N i j := by
      simp [U, R₀, diagonal_mul]
    rw [hmul] at hij
    have hNij : N i j ≠ 0 := right_ne_zero_of_mul hij
    by_contra hnot
    have hle : j ≤ i := not_lt.mp hnot
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hS0 : S i j = 0 := hS hlt
      have hD0 : D i j = 0 := diagonal_apply_ne _ (ne_of_gt hlt)
      exact hNij (by simp [N, hS0, hD0])
    · exact hNij (by simp [N, D])
  have hU_pow : ∀ (k : ℕ) (i j : Fin d), (U ^ k) i j ≠ 0 → i.val + k ≤ j.val := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      simp only [pow_zero] at hij
      by_contra hne_ij
      have hij_ne : i ≠ j := fun heq ↦ hne_ij (by simp [heq])
      exact hij (Matrix.one_apply_ne hij_ne)
    | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply] at hij
      obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
      have h1 := ih i m (left_ne_zero_of_mul hm)
      have h2 := hU_strict m j (right_ne_zero_of_mul hm)
      omega
  have hUd : U ^ d = 0 := by
    ext i j
    by_contra hij
    have hle := hU_pow d i j hij
    omega
  have hgeom : (1 - U) * ∑ k ∈ Finset.range d, U ^ k = 1 := by
    have htel : (U - 1) * ∑ k ∈ Finset.range d, U ^ k = U ^ d - 1 := mul_geom_sum U d
    rw [hUd, zero_sub] at htel
    calc (1 - U) * ∑ k ∈ Finset.range d, U ^ k
        = -((U - 1) * ∑ k ∈ Finset.range d, U ^ k) := by rw [← Matrix.neg_mul, neg_sub]
      _ = 1 := by rw [htel, neg_neg]
  have hD_inv : diagonal (fun j : Fin d ↦ Complex.I * (ν : ℂ) - S j j) * R₀ = 1 := by
    simp only [R₀, diagonal_mul_diagonal]
    convert diagonal_one (n := Fin d) (α := ℂ) using 2
    ext j
    exact mul_inv_cancel₀ (hne j)
  have hpen : (Complex.I * (ν : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) - S =
      diagonal (fun j : Fin d ↦ Complex.I * (ν : ℂ) - S j j) * (1 - U) := by
    have h1 : diagonal (fun j : Fin d ↦ Complex.I * (ν : ℂ) - S j j) * U = N := by
      rw [← Matrix.mul_assoc, hD_inv, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.mul_one, h1]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [N, D]
    · simp [N, D, hij]
  refine Matrix.inv_eq_right_inv ?_
  rw [hpen, ← Finset.sum_mul, Matrix.mul_assoc _ (1 - U),
    ← Matrix.mul_assoc (1 - U), hgeom, Matrix.one_mul, hD_inv]

private lemma tri_pow_entry_eq_evalChainSum {d : ℕ} (S : Matrix (Fin d) (Fin d) ℂ) (ν : ℝ) :
    let D : Matrix (Fin d) (Fin d) ℂ := diagonal (diag S)
    let N : Matrix (Fin d) (Fin d) ℂ := S - D
    let R₀ : Matrix (Fin d) (Fin d) ℂ := diagonal fun j ↦ (Complex.I * (ν : ℂ) - S j j)⁻¹
    let U : Matrix (Fin d) (Fin d) ℂ := R₀ * N
    ∀ (k : ℕ) (i j : Fin d), (U ^ k * R₀) i j = evalChainSum (triChainTerms S N k i j) ν := by
  intro D N R₀ U k
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_mul, triChainTerms]
    by_cases hij : i = j
    · subst hij; simp [R₀, evalChainSum, resolventChain]
    · simp [R₀, hij, evalChainSum]
  | succ k ih =>
    intro i j
    have hstep : U ^ (k + 1) * R₀ = U * (U ^ k * R₀) := by rw [pow_succ', Matrix.mul_assoc]
    rw [hstep, Matrix.mul_apply, triChainTerms, evalChainSum_flatMap_finRange]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hUim : U i m = (Complex.I * (ν : ℂ) - S i i)⁻¹ * N i m := by
      simp [U, R₀, diagonal_mul]
    rw [hUim, ih m j, evalChainSum_map_cons]
    ring

/-- **Principal-value limit of `freqLimitedFilterLeft 1 S (-R) R` for upper-triangular Hurwitz
matrices**: for any upper-triangular $S \in M_d(\mathbb{C})$ with $\mathrm{Re}(S_{jj}) < 0$,
`freqLimitedFilterLeft 1 S (-R) R` converges to $\frac{1}{2} I_d$ as $R \to +\infty$. -/
theorem tendsto_freqLimitedFilterLeft_of_isUpperTriangular {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℂ}
    (hS : S.IsUpperTriangular) (hre : ∀ j : Fin d, (S j j).re < 0) :
    Tendsto (fun R : ℝ ↦ freqLimitedFilterLeft 1 S (-R) R)
      atTop (𝓝 ((2⁻¹ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) := by
  have hunit_imag : ∀ (R : ℝ), ∀ ν ∈ Set.uIcc (-R) R,
      IsUnit ((Complex.I * (ν : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) - S) := by
    intro R ν _
    have htri : ((Complex.I * (ν : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) - S).IsUpperTriangular :=
      fun i j hij ↦ by
        change j < i at hij
        simp [Matrix.one_apply_ne (ne_of_gt hij), hS hij]
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular htri, isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
    have hr := congrArg Complex.re h0; simp at hr; linarith [hre j]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  let D : Matrix (Fin d) (Fin d) ℂ := diagonal (diag S)
  let N : Matrix (Fin d) (Fin d) ℂ := S - D
  have hentry : ∀ R : ℝ, freqLimitedFilterLeft 1 S (-R) R i j =
      ((2 * Real.pi : ℂ)⁻¹) * ∑ k ∈ Finset.range d,
        ∫ ν in (-R)..R, evalChainSum (triChainTerms S N k i j) ν := by
    intro R
    have hcont : Continuous fun ν : ℝ ↦
        ((Complex.I * (ν : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) - S)⁻¹ := by
      rw [continuous_iff_continuousAt]
      intro ν
      have hdet_ne : ((Complex.I * (ν : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) - S).det ≠ 0 :=
        isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
          (hunit_imag |ν| ν (by rw [Set.mem_uIcc]; left; exact ⟨neg_abs_le ν, le_abs_self ν⟩)))
      have hlin : Continuous fun t : ℝ ↦
          (Complex.I * (t : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) - S :=
        ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const).sub
          continuous_const
      exact ContinuousAt.comp (g := fun M : Matrix (Fin d) (Fin d) ℂ ↦ M⁻¹)
        (f := fun t : ℝ ↦ (Complex.I * (t : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) - S)
        (continuousAt_matrix_inv _ (by
          simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet_ne))
        hlin.continuousAt
    let projIJ : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply j).comp (continuous_apply i) }
    have hproj := projIJ.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) (-R) R)
    rw [freqLimitedFilterLeft_def, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.one_mul]
    change ((2 * Real.pi : ℂ)⁻¹) *
        projIJ (∫ ν in (-R)..R,
          ((Complex.I * (ν : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) - S)⁻¹) = _
    rw [← hproj]
    congr 1
    have hfun : (fun ν : ℝ ↦
        projIJ (((Complex.I * (ν : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) - S)⁻¹)) =
        fun ν : ℝ ↦ ∑ k ∈ Finset.range d, evalChainSum (triChainTerms S N k i j) ν := by
      ext ν
      change (((Complex.I * (ν : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) - S)⁻¹) i j = _
      rw [tri_resolvent_eq_geom hS hre ν, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ tri_pow_entry_eq_evalChainSum S ν k i j
    rw [hfun]
    have hsum_int : ∀ m : ℕ,
        (∫ ν in (-R)..R, ∑ k ∈ Finset.range m, evalChainSum (triChainTerms S N k i j) ν) =
          ∑ k ∈ Finset.range m, ∫ ν in (-R)..R, evalChainSum (triChainTerms S N k i j) ν := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        have hc_sum : Continuous fun ν : ℝ ↦
            ∑ k ∈ Finset.range m, evalChainSum (triChainTerms S N k i j) ν :=
          continuous_finsetSum _ fun k _ ↦ continuous_evalChainSum fun p hp ↦
            (mem_triChainTerms_spec hre k i j p hp).2
        have hc_last : Continuous (evalChainSum (triChainTerms S N m i j)) :=
          continuous_evalChainSum fun p hp ↦ (mem_triChainTerms_spec hre m i j p hp).2
        rw [intervalIntegral.integral_add (hc_sum.intervalIntegrable (-R) R)
          (hc_last.intervalIntegrable (-R) R), ih]
    exact hsum_int d
  simp_rw [hentry]
  cases d with
  | zero => exact Fin.elim0 i
  | succ d' =>
    have hsum_lim : Tendsto (fun R : ℝ ↦ ∑ k ∈ Finset.range (d' + 1),
        ∫ ν in (-R)..R, evalChainSum (triChainTerms S N k i j) ν)
        atTop (𝓝 (if i = j then (Real.pi : ℂ) else 0)) := by
      simp_rw [Finset.sum_range_succ']
      have h0 : Tendsto (fun R : ℝ ↦ ∫ ν in (-R)..R, evalChainSum (triChainTerms S N 0 i j) ν)
          atTop (𝓝 (if i = j then (Real.pi : ℂ) else 0)) := by
        by_cases hij : i = j
        · subst hij
          simpa [triChainTerms, evalChainSum, resolventChain] using tendsto_pv_inv_imag_sub (hre i)
        · simp [triChainTerms, hij, evalChainSum]
      have htail : ∀ m : ℕ, Tendsto (fun R : ℝ ↦ ∑ k ∈ Finset.range m,
          ∫ ν in (-R)..R, evalChainSum (triChainTerms S N (k + 1) i j) ν)
          atTop (𝓝 (0 : ℂ)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          simpa using ih.add (tendsto_pv_evalChainSum fun p hp ↦ by
            obtain ⟨hlen, hm⟩ := mem_triChainTerms_spec hre (m + 1) i j p hp
            exact ⟨by omega, hm⟩)
      simpa using (htail d').add h0
    have hmul := hsum_lim.const_mul ((2 * Real.pi : ℂ)⁻¹)
    have htarget : ((2 * Real.pi : ℂ)⁻¹) * (if i = j then (Real.pi : ℂ) else 0) =
        ((2⁻¹ : ℂ) • (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℂ)) i j := by
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      by_cases hij : i = j
      · subst hij; simp; field_simp [hpi_ne]
      · simp [hij]
    rwa [htarget] at hmul

end UpperTriangularFilterLimit

end Papers.arxiv_2101_04566
