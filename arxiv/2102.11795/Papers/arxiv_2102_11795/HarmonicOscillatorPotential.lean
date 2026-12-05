module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schr\"odinger evolution of superoscillations
   and supershifts", arXiv:2102.11795, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.ElementaryPotentials
public import Papers.arxiv_2102_11795.HarmonicOscillatorODE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Time-Dependent Harmonic Oscillator Potential and Green's Function

This module formalizes Potential (III) and Remark 5.2 of Section 5 (`EXAMP`) of Aharonov,
Behrndt, Colombo, and Schlosser (`arXiv:2102.11795`):

* `harmonicOscillatorGreen` and `harmonicOscillator_greensFunctionAssumptions`: Verification of
  `GreensFunctionAssumptions` (`ass_Greensfunction`) for $V(t, x) = \lambda(t) x^2$.
* `harmonicOscillator_constPos_eq`, `harmonicOscillator_constPos_greensFunctionAssumptions`,
  `harmonicOscillator_constNeg_eq`, and `harmonicOscillator_constNeg_greensFunctionAssumptions`:
  Remark 5.2 specialization to $V(t, x) = \omega^2 x^2$ and $V(t, x) = -\omega^2 x^2$
  ($\omega > 0$).

## Source correspondence

* `Eq_Greensfunction_Harmonic_oscillator` (`main.tex:1001`): `harmonicOscillatorGreen`.
* Remark 5.2 (`main.tex:1043-1052`): `harmonicOscillator_constPos_eq` and
  `harmonicOscillator_constNeg_eq`.

## Formalization notes

* In `main.tex:1009` and `main.tex:1046`, the text sets $T > 0$ to be the smallest positive zero
  of $\alpha$ (which equals $\pi / (2\omega)$ for $V(t,x) = \omega^2 x^2$) while choosing
  $a(t, x) = \beta(t) / (4\alpha(t))$ in `main.tex:1020`. Because Assumption 3.1
  (`ass_Greensfunction` (ii)) requires $a(t) > 0$ on $(0, T)$, $T$ must be chosen as the smallest
  positive zero of $\alpha \cdot \beta$ (which equals $\pi / (4\omega)$ for
  $V(t,x) = \omega^2 x^2$, where $\beta(t) = \cos(2\omega t)$ changes sign at
  $t = \pi / (4\omega)$). For $V(t,x) = -\omega^2 x^2$, both
  $\alpha(t) = \sinh(2\omega t)/(2\omega)$ and $\beta(t) = \cosh(2\omega t)$ stay positive for all
  $t > 0$, so $T = \infty$ holds.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Metric Set Topology

/-! ### Harmonic Oscillator Green's Function (`Eq_Greensfunction_Harmonic_oscillator`) -/

/-- **Equation (5.14)** (`Eq_Greensfunction_Harmonic_oscillator`, `main.tex:1001`):
Green's function for the time-dependent harmonic oscillator potential $V(t, x) = \lambda(t) x^2$:
$$G(t, x, z) = \frac{1}{2\sqrt{i\pi\alpha(t)}}
  \exp\left(-\frac{\alpha'(t) x^2 - 2xz + \beta(t) z^2}{4i\alpha(t)}\right).$$ -/
noncomputable def harmonicOscillatorGreen (α_osc β_osc : ℝ → ℝ) (t x : ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * Complex.sqrt (Complex.I * Real.pi * (α_osc t : ℂ)))) *
    Complex.exp (-(((deriv α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 - 2 * (x : ℂ) * z +
      (β_osc t : ℂ) * z ^ 2) / (4 * Complex.I * (α_osc t : ℂ)))

/-- Verification of `GreensFunctionAssumptions` (`ass_Greensfunction`) for the time-dependent
harmonic oscillator potential $V(t, x) = \lambda(t) x^2$ on
$(0, T) = \mathrm{timeInterval}(\mathrm{harmonicOscillatorTimeHorizon}\,\alpha\,\beta)$. -/
noncomputable def harmonicOscillator_greensFunctionAssumptions {lam α_osc β_osc : ℝ → ℝ}
    (hlam : ContinuousOn lam (Ici 0))
    (hα : IsHarmonicOscillatorCoeff lam α_osc 0 1)
    (hβ : IsHarmonicOscillatorCoeff lam β_osc 1 0) :
    GreensFunctionAssumptions (harmonicOscillatorTimeHorizon α_osc β_osc)
      (fun t x => (lam t : ℂ) * (x : ℂ) ^ 2)
      (harmonicOscillatorGreen α_osc β_osc) := by
  let T : EReal := harmonicOscillatorTimeHorizon α_osc β_osc
  have hα_pos : ∀ t ∈ timeInterval T, 0 < α_osc t :=
    fun t ht => alpha_pos_of_mem_timeInterval hα hβ ht
  have hβ_pos : ∀ t ∈ timeInterval T, 0 < β_osc t :=
    fun t ht => beta_pos_of_mem_timeInterval hα hβ ht
  have ht_nonneg : ∀ t ∈ timeInterval T, 0 ≤ t := fun t ht => (EReal.coe_pos.mp ht.1).le
  have ht0_nonneg : ∀ t ∈ timeIntervalZero T, 0 ≤ t := fun t ht => EReal.coe_nonneg.mp ht.1
  have hβ_pos_zero : ∀ t ∈ timeIntervalZero T, 0 < β_osc t := by
    intro t ht
    rcases eq_or_lt_of_le (ht0_nonneg t ht) with rfl | ht_pos
    · rw [hβ.1]; exact zero_lt_one
    · exact hβ_pos t ⟨EReal.coe_pos.mpr ht_pos, ht.2⟩
  have h4_ne : (4 : ℂ) ≠ 0 := by norm_num
  have h4_pos : (0 : ℝ) < 4 := by norm_num
  let a : ℝ → ℝ := fun t => β_osc t / (4 * α_osc t)
  let Gtilde : ℝ → ℝ → ℂ → ℂ := fun t x z =>
    (1 / (2 * Complex.sqrt (Complex.I * Real.pi * (α_osc t : ℂ)))) *
      Complex.exp ((((β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
        2 * (x : ℂ) * z * ((1 - β_osc t : ℝ) : ℂ)) / (4 * Complex.I * (α_osc t : ℂ)))
  let A₀ : ℝ → ℝ → ℝ := fun t _ => 1 / (2 * Real.sqrt (Real.pi * α_osc t))
  let B₀ : ℝ → ℝ → ℝ := fun t x => |x| * |1 - β_osc t| / (2 * α_osc t)
  let A₀_ext : ℝ → ℝ → ℝ := fun t _ => 1 / Real.sqrt (Real.pi * β_osc t)
  let B₀_ext : ℝ → ℝ → ℝ := fun t x => if t = 0 then 0 else B₀ t x
  let M_dx : ℝ → ℝ → ℝ := fun t x =>
    (2 * |β_osc t - deriv α_osc t| * |x| + 2 * |1 - β_osc t|) / (4 * α_osc t)
  let M_dxx : ℝ → ℝ → ℝ := fun t x =>
    2 * |β_osc t - deriv α_osc t| / (4 * α_osc t) +
      2 * ((2 * |β_osc t - deriv α_osc t| * |x|) / (4 * α_osc t)) ^ 2 +
      2 * ((2 * |1 - β_osc t|) / (4 * α_osc t)) ^ 2
  let M_dt : ℝ → ℝ → ℝ := fun t x =>
    |deriv α_osc t| / (2 * α_osc t) +
      ((|deriv β_osc t + 4 * lam t * α_osc t| * x ^ 2 + 2 * |x| * |deriv β_osc t|) * α_osc t +
        (|β_osc t - deriv α_osc t| * x ^ 2 + 2 * |x| * |1 - β_osc t|) * |deriv α_osc t|) /
        (4 * α_osc t ^ 2)
  let B₁ : ℝ → ℝ → ℝ := fun t x => B₀ t x + 1
  let A₁ : ℝ → ℝ → ℝ := fun t x => A₀ t x * 2 * (M_dx t x + M_dxx t x + M_dt t x)
  have hB₀_eq_fn : ∀ t ∈ timeInterval T, ∀ x : ℝ, ∀ z : ℂ,
      ‖Gtilde t x z‖ ≤ A₀ t x * Real.exp (B₀ t x * ‖z‖) := by
    intro t ht x z
    have hαt : 0 < α_osc t := hα_pos t ht
    have hpit : 0 ≤ Real.pi * α_osc t := mul_nonneg Real.pi_pos.le hαt.le
    dsimp only [Gtilde, A₀, B₀]
    rw [norm_mul, one_div, norm_inv, norm_mul, Complex.norm_ofNat, mul_assoc Complex.I,
      ← Complex.ofReal_mul, norm_sqrt_I_mul_ofReal hpit, Complex.norm_exp]
    have hre : ((((β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
        2 * (x : ℂ) * z * ((1 - β_osc t : ℝ) : ℂ)) /
        (4 * Complex.I * (α_osc t : ℂ))).re =
        (x * (1 - β_osc t) / (2 * α_osc t)) * z.im := by
      have hαc : (α_osc t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαt.ne'
      have hdiv : (((β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
          2 * (x : ℂ) * z * ((1 - β_osc t : ℝ) : ℂ)) /
          (4 * Complex.I * (α_osc t : ℂ)) =
          -Complex.I * (((((β_osc t - deriv α_osc t) * x ^ 2 : ℝ) : ℂ) +
            ((2 * x * (1 - β_osc t) : ℝ) : ℂ) * z) / ((4 * α_osc t : ℝ) : ℂ)) := by
        push_cast
        field_simp [hαc, Complex.I_ne_zero]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hdiv]
      simp only [neg_mul, neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub,
        div_ofReal_im, add_im, ofReal_im, ofReal_re, mul_im, zero_add]
      ring
    rw [hre, ← one_div]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    calc (x * (1 - β_osc t) / (2 * α_osc t)) * z.im
      _ ≤ |(x * (1 - β_osc t) / (2 * α_osc t)) * z.im| := le_abs_self _
      _ = (|x| * |1 - β_osc t| / (2 * α_osc t)) * |z.im| := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * α_osc t)]
      _ ≤ (|x| * |1 - β_osc t| / (2 * α_osc t)) * ‖z‖ := by
          gcongr; exact Complex.abs_im_le_norm z
  have hA₁_cont : ContinuousOn (fun p : ℝ × ℝ => A₁ p.1 p.2) (timeInterval T ×ˢ univ) := by
    have hαc : ContinuousOn (fun p : ℝ × ℝ => α_osc p.1) (timeInterval T ×ˢ univ) :=
      (hα.continuous.comp continuous_fst).continuousOn
    have hdαc : ContinuousOn (fun p : ℝ × ℝ => deriv α_osc p.1) (timeInterval T ×ˢ univ) :=
      (hα.continuousOn_deriv.comp continuous_fst.continuousOn
        fun p hp => ht_nonneg p.1 hp.1)
    have hβc : ContinuousOn (fun p : ℝ × ℝ => β_osc p.1) (timeInterval T ×ˢ univ) :=
      (hβ.continuous.comp continuous_fst).continuousOn
    have hdβc : ContinuousOn (fun p : ℝ × ℝ => deriv β_osc p.1) (timeInterval T ×ˢ univ) :=
      (hβ.continuousOn_deriv.comp continuous_fst.continuousOn
        fun p hp => ht_nonneg p.1 hp.1)
    have hlamc : ContinuousOn (fun p : ℝ × ℝ => lam p.1) (timeInterval T ×ˢ univ) :=
      hlam.comp continuous_fst.continuousOn fun p hp => ht_nonneg p.1 hp.1
    have hxc : ContinuousOn (fun p : ℝ × ℝ => p.2) (timeInterval T ×ˢ univ) :=
      continuous_snd.continuousOn
    have hα_ne : ∀ p ∈ timeInterval T ×ˢ (univ : Set ℝ), 4 * α_osc p.1 ≠ 0 :=
      fun p hp => mul_ne_zero h4_pos.ne' (hα_pos p.1 hp.1).ne'
    have hα2_ne : ∀ p ∈ timeInterval T ×ˢ (univ : Set ℝ), 2 * α_osc p.1 ≠ 0 :=
      fun p hp => mul_ne_zero two_ne_zero (hα_pos p.1 hp.1).ne'
    have hαsq_ne : ∀ p ∈ timeInterval T ×ˢ (univ : Set ℝ), 4 * α_osc p.1 ^ 2 ≠ 0 :=
      fun p hp => mul_ne_zero h4_pos.ne' (pow_ne_zero 2 (hα_pos p.1 hp.1).ne')
    have hA₀c : ContinuousOn (fun p : ℝ × ℝ => A₀ p.1 p.2) (timeInterval T ×ˢ univ) := by
      dsimp only [A₀]
      refine continuousOn_const.div (continuousOn_const.mul ?_) fun p hp =>
        mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (mul_pos Real.pi_pos (hα_pos p.1 hp.1)))
      exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hαc)
    have hMdxc : ContinuousOn (fun p : ℝ × ℝ => M_dx p.1 p.2) (timeInterval T ×ˢ univ) := by
      dsimp only [M_dx]
      exact (((continuousOn_const.mul (hβc.sub hdαc).abs).mul hxc.abs).add
        (continuousOn_const.mul (continuousOn_const.sub hβc).abs)).div
        (continuousOn_const.mul hαc) hα_ne
    have hMdxxc : ContinuousOn (fun p : ℝ × ℝ => M_dxx p.1 p.2) (timeInterval T ×ˢ univ) := by
      dsimp only [M_dxx]
      refine (((continuousOn_const.mul (hβc.sub hdαc).abs).div
          (continuousOn_const.mul hαc) hα_ne).add
        (continuousOn_const.mul ((((continuousOn_const.mul (hβc.sub hdαc).abs).mul hxc.abs).div
          (continuousOn_const.mul hαc) hα_ne).pow 2))).add
        (continuousOn_const.mul (((continuousOn_const.mul (continuousOn_const.sub hβc).abs).div
          (continuousOn_const.mul hαc) hα_ne).pow 2))
    have hMdtc : ContinuousOn (fun p : ℝ × ℝ => M_dt p.1 p.2) (timeInterval T ×ˢ univ) := by
      dsimp only [M_dt]
      refine (hdαc.abs.div (continuousOn_const.mul hαc) hα2_ne).add ?_
      refine ContinuousOn.div ?_ (continuousOn_const.mul (hαc.pow 2)) hαsq_ne
      exact (((((hdβc.add ((continuousOn_const.mul hlamc).mul hαc)).abs.mul (hxc.pow 2)).add
          ((continuousOn_const.mul hxc.abs).mul hdβc.abs)).mul hαc).add
        ((((hβc.sub hdαc).abs.mul (hxc.pow 2)).add
          ((continuousOn_const.mul hxc.abs).mul (continuousOn_const.sub hβc).abs)).mul hdαc.abs))
    dsimp only [A₁]
    exact (hA₀c.mul continuousOn_const).mul ((hMdxc.add hMdxxc).add hMdtc)
  have hB₁_cont : ContinuousOn (fun p : ℝ × ℝ => B₁ p.1 p.2) (timeInterval T ×ˢ univ) := by
    dsimp only [B₁, B₀]
    refine (ContinuousOn.div ?_ ?_ ?_).add continuousOn_const
    · exact continuous_snd.continuousOn.abs.mul
        (continuousOn_const.sub (hβ.continuous.comp continuous_fst).continuousOn).abs
    · exact continuousOn_const.mul (hα.continuous.comp continuous_fst).continuousOn
    · intro p hp; exact mul_ne_zero two_ne_zero (hα_pos p.1 hp.1).ne'
  refine
    { hT := harmonicOscillatorTimeHorizon_pos hα hβ
      α := Real.pi / 4
      hα₀ := by positivity
      hαπ := by linarith [Real.pi_pos]
      Ω := univ
      hΩ := isOpen_univ
      hS := subset_univ _
      hholo := fun t ht x => by
        refine Differentiable.differentiableOn ?_
        dsimp only [harmonicOscillatorGreen]
        refine (Differentiable.cexp ?_).const_mul _
        refine Differentiable.div_const ?_ _
        refine Differentiable.neg ?_
        exact ((differentiable_const _).sub (differentiable_id.const_mul _)).add
          ((differentiable_id.pow 2).const_mul _)
      hpde := fun z _ => by
        let G : ℝ → ℝ → ℂ := fun t x => harmonicOscillatorGreen α_osc β_osc t x z
        let c : ℝ → ℂ := fun t => 1 / (2 * Complex.sqrt (Complex.I * Real.pi * (α_osc t : ℂ)))
        let Θ : ℝ → ℝ → ℂ := fun t x =>
          -(((deriv α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 - 2 * (x : ℂ) * z +
            (β_osc t : ℂ) * z ^ 2) / (4 * Complex.I * (α_osc t : ℂ))
        let Θt : ℝ → ℝ → ℂ := fun t x =>
          -((-4 * (lam t : ℂ) * (α_osc t : ℂ) * (x : ℂ) ^ 2 +
            ((deriv β_osc t : ℝ) : ℂ) * z ^ 2) * (α_osc t : ℂ) -
            (((deriv α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 - 2 * (x : ℂ) * z +
            (β_osc t : ℂ) * z ^ 2) * ((deriv α_osc t : ℝ) : ℂ)) /
            (4 * Complex.I * (α_osc t : ℂ) ^ 2)
        let Θx : ℝ → ℝ → ℂ := fun t x =>
          -(2 * ((deriv α_osc t : ℝ) : ℂ) * (x : ℂ) - 2 * z) / (4 * Complex.I * (α_osc t : ℂ))
        let Θxx : ℝ → ℝ → ℂ := fun t _ =>
          -(2 * ((deriv α_osc t : ℝ) : ℂ)) / (4 * Complex.I * (α_osc t : ℂ))
        let Gt : ℝ → ℝ → ℂ := fun t x =>
          (-(((deriv α_osc t : ℝ) : ℂ) / (2 * (α_osc t : ℂ))) + Θt t x) * G t x
        let Gx : ℝ → ℝ → ℂ := fun t x => Θx t x * G t x
        let Gxx : ℝ → ℝ → ℂ := fun t x => (Θxx t x + Θx t x ^ 2) * G t x
        have hΘ_dt : ∀ t ∈ timeInterval T, ∀ x : ℝ,
            HasDerivAt (fun s => Θ s x) (Θt t x) t := by
          intro t ht x
          have hαt : 0 < α_osc t := hα_pos t ht
          have hαc : (α_osc t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαt.ne'
          have hd1 : HasDerivAt (fun s => ((deriv α_osc s : ℝ) : ℂ))
              ((-4 * lam t * α_osc t : ℝ) : ℂ) t :=
            (hα.2.2.2 t (ht_nonneg t ht)).ofReal_comp
          have hd2 : HasDerivAt (fun s => (β_osc s : ℂ)) ((deriv β_osc t : ℝ) : ℂ) t :=
            (hβ.2.2.1 t).ofReal_comp
          have hd3 : HasDerivAt (fun s => (α_osc s : ℂ)) ((deriv α_osc t : ℝ) : ℂ) t :=
            (hα.2.2.1 t).ofReal_comp
          have hnum := ((hd1.mul_const ((x : ℂ) ^ 2)).sub_const (2 * (x : ℂ) * z)).fun_add
            (hd2.mul_const (z ^ 2))
          have hden := hd3.const_mul (4 * Complex.I)
          have hdiv := hnum.neg.fun_div hden
            (mul_ne_zero (mul_ne_zero h4_ne Complex.I_ne_zero) hαc)
          refine hdiv.congr_deriv ?_
          dsimp only [Θt, Pi.neg_apply]
          push_cast
          field_simp [hαc, Complex.I_ne_zero]
          ring
        have hG_dt : ∀ t ∈ timeInterval T, ∀ x : ℝ,
            HasDerivAt (fun s => G s x) (Gt t x) t := by
          intro t ht x
          have hc := hasDerivAt_inv_two_sqrt_I_mul (hα_pos t ht) (hα.2.2.1 t)
          have hexp := (hΘ_dt t ht x).cexp
          refine (hc.mul hexp).congr_deriv ?_
          dsimp only [Gt, G, harmonicOscillatorGreen, c, Θ]
          ring
        have hG_dx : ∀ t ∈ timeInterval T, ∀ x : ℝ,
            HasDerivAt (fun y => G t y) (Gx t x) x := by
          intro t ht x
          have hαc : (α_osc t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα_pos t ht).ne'
          have hxc : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
          have hsq : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (x : ℂ)) x :=
            (hxc.fun_pow 2).congr_deriv (by ring)
          have hnum := ((hsq.const_mul ((deriv α_osc t : ℝ) : ℂ)).fun_sub
            (hxc.const_mul (2 * z))).add_const ((β_osc t : ℂ) * z ^ 2)
          have hΘx : HasDerivAt (fun y => Θ t y) (Θx t x) x := by
            refine ((hnum.neg.div_const (4 * Complex.I * (α_osc t : ℂ))).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun y => by
                dsimp only [Θ, Pi.neg_apply]; ring)).congr_deriv ?_
            dsimp only [Θx]
            field_simp [hαc, Complex.I_ne_zero]
          refine (hΘx.cexp.const_mul (c t)).congr_deriv ?_
          dsimp only [Gx, G, harmonicOscillatorGreen, c, Θ]
          ring
        have hG_dxx : ∀ t ∈ timeInterval T, ∀ x : ℝ,
            HasDerivAt (fun y => Gx t y) (Gxx t x) x := by
          intro t ht x
          have hxc : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
          have h1 : HasDerivAt (fun y => Θx t y) (Θxx t x) x := by
            have hnum := (hxc.const_mul (2 * ((deriv α_osc t : ℝ) : ℂ))).sub_const (2 * z)
            refine (hnum.neg.div_const (4 * Complex.I * (α_osc t : ℂ))).congr_deriv ?_
            dsimp only [Θxx]; ring
          refine (h1.mul (hG_dx t ht x)).congr_deriv ?_
          dsimp only [Gxx, Gx]; ring
        refine isSchrodingerPDE_of_hasDerivAt hG_dt ?_ hG_dx ?_ hG_dxx ?_ ?_
        · intro x
          have hαc_cont : ContinuousOn (fun t => (α_osc t : ℂ)) (timeInterval T) :=
            Complex.continuous_ofReal.comp_continuousOn hα.continuous.continuousOn
          have hdαc_cont : ContinuousOn (fun t => ((deriv α_osc t : ℝ) : ℂ)) (timeInterval T) :=
            Complex.continuous_ofReal.comp_continuousOn
              (hα.continuousOn_deriv.mono fun t ht => ht_nonneg t ht)
          have hdβc_cont : ContinuousOn (fun t => ((deriv β_osc t : ℝ) : ℂ)) (timeInterval T) :=
            Complex.continuous_ofReal.comp_continuousOn
              (hβ.continuousOn_deriv.mono fun t ht => ht_nonneg t ht)
          have hlamc_cont : ContinuousOn (fun t => (lam t : ℂ)) (timeInterval T) :=
            Complex.continuous_ofReal.comp_continuousOn
              (hlam.mono fun t ht => ht_nonneg t ht)
          have hne : ∀ t ∈ timeInterval T, (α_osc t : ℂ) ≠ 0 :=
            fun t ht => Complex.ofReal_ne_zero.mpr (hα_pos t ht).ne'
          have hG_cont : ContinuousOn (fun t => G t x) (timeInterval T) := by
            dsimp only [G, harmonicOscillatorGreen]
            refine (continuousOn_const.div (continuousOn_const.mul
              (continuousOn_sqrt_I_pi_mul hα.continuous.continuousOn hα_pos))
              fun t ht => two_mul_sqrt_I_pi_ne_zero (hα_pos t ht)).mul ?_
            refine Complex.continuous_exp.comp_continuousOn ?_
            refine ContinuousOn.div ?_ (continuousOn_const.mul hαc_cont) ?_
            · exact (((hdαc_cont.mul continuousOn_const).sub continuousOn_const).add
                ((Complex.continuous_ofReal.comp_continuousOn hβ.continuous.continuousOn).mul
                  continuousOn_const)).neg
            · intro t ht; exact mul_ne_zero (mul_ne_zero h4_ne Complex.I_ne_zero) (hne t ht)
          dsimp only [Gt, Θt]
          refine (ContinuousOn.add ?_ ?_).mul hG_cont
          · exact (hdαc_cont.div (continuousOn_const.mul hαc_cont)
              (fun t ht => mul_ne_zero two_ne_zero (hne t ht))).neg
          · refine ContinuousOn.div ?_
              (continuousOn_const.mul (hαc_cont.pow 2))
              (fun t ht => mul_ne_zero (mul_ne_zero h4_ne Complex.I_ne_zero)
                (pow_ne_zero 2 (hne t ht)))
            exact (((((continuousOn_const.mul hlamc_cont).mul hαc_cont).mul continuousOn_const).add
              (hdβc_cont.mul continuousOn_const)).mul hαc_cont).sub
              ((((hdαc_cont.mul continuousOn_const).sub continuousOn_const).add
                ((Complex.continuous_ofReal.comp_continuousOn hβ.continuous.continuousOn).mul
                  continuousOn_const)).mul hdαc_cont) |>.neg
        · intro t _
          dsimp only [Gx, Θx, G, harmonicOscillatorGreen]
          apply Continuous.continuousOn
          fun_prop
        · intro t _
          dsimp only [Gxx, Θxx, Θx, G, harmonicOscillatorGreen]
          apply Continuous.continuousOn
          fun_prop
        · intro t ht x
          have hαc : (α_osc t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα_pos t ht).ne'
          have hwr : ((deriv α_osc t : ℝ) : ℂ) * (β_osc t : ℂ) -
              (α_osc t : ℂ) * ((deriv β_osc t : ℝ) : ℂ) = 1 := by
            exact_mod_cast harmonicOscillator_wronskian hα hβ (ht_nonneg t ht)
          dsimp only [Gt, Gxx, Θt, Θx, Θxx, G]
          suffices h : Complex.I * (-(((deriv α_osc t : ℝ) : ℂ) / (2 * (α_osc t : ℂ))) +
              -((-4 * (lam t : ℂ) * (α_osc t : ℂ) * (x : ℂ) ^ 2 +
                ((deriv β_osc t : ℝ) : ℂ) * z ^ 2) * (α_osc t : ℂ) -
                (((deriv α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 - 2 * (x : ℂ) * z +
                (β_osc t : ℂ) * z ^ 2) * ((deriv α_osc t : ℝ) : ℂ)) /
                (4 * Complex.I * (α_osc t : ℂ) ^ 2)) =
              -(-(2 * ((deriv α_osc t : ℝ) : ℂ)) / (4 * Complex.I * (α_osc t : ℂ)) +
                (-(2 * ((deriv α_osc t : ℝ) : ℂ) * (x : ℂ) - 2 * z) /
                  (4 * Complex.I * (α_osc t : ℂ))) ^ 2) +
              (lam t : ℂ) * (x : ℂ) ^ 2 by
            linear_combination harmonicOscillatorGreen α_osc β_osc t x z * h
          field_simp [hαc, Complex.I_ne_zero]
          ring_nf
          rw [show Complex.I ^ 2 = -1 from Complex.I_sq,
            show Complex.I ^ 3 = -Complex.I from by rw [pow_succ, Complex.I_sq]; ring]
          linear_combination -8 * z ^ 2 * hwr
      a := a
      ha_ac := by
        have hda : ∀ t ∈ timeInterval T, HasDerivAt (fun s => (a s : ℂ))
            (((deriv β_osc t * α_osc t - β_osc t * deriv α_osc t) /
              (4 * α_osc t ^ 2) : ℝ) : ℂ) t := by
          intro t ht
          have hαt : 0 < α_osc t := hα_pos t ht
          have hd := ((hβ.2.2.1 t).div ((hα.2.2.1 t).const_mul 4) (by positivity)).ofReal_comp
          refine hd.congr_deriv ?_
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr hαt.ne']
        refine IsAbsContOn.of_hasDerivAt_continuousOn
          (isOpen_timeInterval T).measurableSet (convex_timeInterval T) hda ?_
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        refine ContinuousOn.div ?_ (continuousOn_const.mul (hα.continuous.continuousOn.pow 2))
          fun t ht => by have := hα_pos t ht; positivity
        exact ((hβ.continuousOn_deriv.mono fun t ht => ht_nonneg t ht).mul
          hα.continuous.continuousOn).sub
          (hβ.continuous.continuousOn.mul
            (hα.continuousOn_deriv.mono fun t ht => ht_nonneg t ht))
      ha_pos := fun t ht => div_pos (hβ_pos t ht) (mul_pos h4_pos (hα_pos t ht))
      ha_lim := by
        obtain ⟨δ, hδ, hpos⟩ := exists_delta_alpha_beta_pos hα hβ
        have h0 : 4 * α_osc 0 = 0 := by rw [hα.1]; ring
        have hα_lim : Tendsto (fun t => 4 * α_osc t) (𝓝[>] 0) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc_fn : Continuous (fun t => 4 * α_osc t) :=
              continuous_const.mul hα.continuous
            have hc : Tendsto (fun t => 4 * α_osc t) (𝓝 0) (𝓝 0) := by
              simpa [h0] using (hc_fn.continuousAt (x := 0)).tendsto
            exact hc.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
            exact mul_pos h4_pos (hpos t ht).1
        have hinv : Tendsto (fun t => (4 * α_osc t)⁻¹) (𝓝[>] 0) atTop :=
          tendsto_inv_nhdsGT_zero.comp hα_lim
        have hβ1 : Tendsto β_osc (𝓝[>] 0) (𝓝 1) := by
          rw [← hβ.1]; exact hβ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa [a, div_eq_mul_inv] using hβ1.pos_mul_atTop zero_lt_one hinv
      Gtilde := Gtilde
      hdecomp := fun t ht x z _ => by
        have hαc : (α_osc t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα_pos t ht).ne'
        dsimp only [harmonicOscillatorGreen, Gtilde, a]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        field_simp [hαc, Complex.I_ne_zero]
        ring_nf
        rw [Complex.I_sq]
        ring
      A₀ := A₀
      B₀ := B₀
      hA₀_nn := fun _ _ _ => by positivity
      hB₀_nn := fun t ht x => div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (by have := hα_pos t ht; positivity)
      hbound₀ := fun t ht x z _ => hB₀_eq_fn t ht x z
      A₀_ext := A₀_ext
      B₀_ext := B₀_ext
      hA₀_cont := by
        dsimp only [A₀_ext]
        refine continuousOn_const.div
          (Real.continuous_sqrt.comp_continuousOn
            (continuousOn_const.mul (hβ.continuous.comp continuous_fst).continuousOn))
          fun p hp => Real.sqrt_ne_zero'.mpr (mul_pos Real.pi_pos (hβ_pos_zero p.1 hp.1))
      hB₀_cont := by
        let g : ℝ → ℝ := fun t => if t = 0 then 0 else |1 - β_osc t| / (2 * α_osc t)
        have hg_cont : ContinuousOn g (timeIntervalZero T) := by
          intro t ht
          rcases eq_or_lt_of_le (ht0_nonneg t ht) with ht0 | ht_pos
          · have ht_eq : t = 0 := ht0.symm
            rw [ht_eq, ContinuousWithinAt]
            have hg0 : g 0 = 0 := ite_eq_left_iff.mpr fun h => (h rfl).elim
            rw [hg0]
            have hlim : Tendsto (fun s => |1 - β_osc s| / (2 * α_osc s)) (𝓝[>] 0) (𝓝 0) := by
              obtain ⟨δ₀, hδ₀, hpos₀⟩ := exists_delta_alpha_beta_pos hα hβ
              have h1 := (tendsto_one_sub_beta_div_alpha hα hβ).abs
              rw [abs_zero] at h1
              have h2 : Tendsto (fun s => (2 : ℝ)⁻¹ * |(1 - β_osc s) / α_osc s|)
                  (𝓝[>] 0) (𝓝 ((2 : ℝ)⁻¹ * 0)) := h1.const_mul (2⁻¹ : ℝ)
              rw [mul_zero] at h2
              refine h2.congr' ?_
              filter_upwards [Ioo_mem_nhdsGT hδ₀] with s hs
              rw [abs_div, abs_of_pos (hpos₀ s hs).1]
              ring
            rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
            intro ε hε
            obtain ⟨δ, hδ, hlim'⟩ := hlim ε hε
            refine ⟨δ, hδ, fun s hs hdist => ?_⟩
            rcases eq_or_lt_of_le (ht0_nonneg s hs) with hs0 | hs_pos
            · have hs_eq : s = 0 := hs0.symm
              rw [hs_eq, hg0, dist_self]; exact hε
            · have hgs : g s = |1 - β_osc s| / (2 * α_osc s) :=
                ite_eq_right_iff.mpr fun h => (hs_pos.ne' h).elim
              rw [hgs]; exact hlim' hs_pos hdist
          · have ht_mem : t ∈ timeInterval T := ⟨EReal.coe_pos.mpr ht_pos, ht.2⟩
            have hopen : IsOpen (timeInterval T) := isOpen_timeInterval T
            have hc_open : ContinuousOn (fun s => |1 - β_osc s| / (2 * α_osc s)) (timeInterval T) :=
              (continuousOn_const.sub hβ.continuous.continuousOn).abs.div
                (continuousOn_const.mul hα.continuous.continuousOn)
                fun s hs => by have := hα_pos s hs; positivity
            have hc_at : ContinuousAt (fun s => |1 - β_osc s| / (2 * α_osc s)) t :=
              hc_open.continuousAt (hopen.mem_nhds ht_mem)
            have hev : g =ᶠ[𝓝 t] fun s => |1 - β_osc s| / (2 * α_osc s) := by
              filter_upwards [Ioi_mem_nhds ht_pos] with s hs
              exact ite_eq_right_iff.mpr fun h => (hs.ne' h).elim
            exact (hc_at.congr_of_eventuallyEq hev).continuousWithinAt
        have heq : (fun p : ℝ × ℝ => B₀_ext p.1 p.2) = fun p : ℝ × ℝ => |p.2| * g p.1 := by
          ext p
          dsimp only [B₀_ext, B₀, g]
          split_ifs with h
          · simp
          · ring
        rw [heq]
        exact continuous_snd.continuousOn.abs.mul
          (hg_cont.comp continuous_fst.continuousOn fun _ hp => hp.1)
      hA₀_eq := fun t ht x => by
        have hαt : 0 < α_osc t := hα_pos t ht
        have hβt : 0 < β_osc t := hβ_pos t ht
        dsimp only [A₀, a, A₀_ext]
        rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le,
          Real.sqrt_div hβt.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by norm_num [Real.sqrt_eq_iff_mul_self_eq_of_pos]]
        have h1 : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
        have h2 : Real.sqrt (α_osc t) ≠ 0 := Real.sqrt_ne_zero'.mpr hαt
        have h3 : Real.sqrt (β_osc t) ≠ 0 := Real.sqrt_ne_zero'.mpr hβt
        field_simp [h1, h2, h3]
      hB₀_eq := fun t ht x => by
        dsimp only [B₀_ext]
        exact (ite_eq_right_iff.mpr fun h => ((EReal.coe_pos.mp ht.1).ne' h).elim).symm
      hinit := fun x z _ => by
        obtain ⟨δ, hδ, hpos⟩ := exists_delta_alpha_beta_pos hα hβ
        have hexp_lim : Tendsto (fun t =>
            Complex.exp ((((β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
              2 * (x : ℂ) * z * ((1 - β_osc t : ℝ) : ℂ)) / (4 * Complex.I * (α_osc t : ℂ))))
            (𝓝[>] 0) (𝓝 1) := by
          rw [← Complex.exp_zero]
          refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
          have h1 : Tendsto (fun t => (((β_osc t - deriv α_osc t) / α_osc t : ℝ) : ℂ))
              (𝓝[>] 0) (𝓝 0) := by
            have hc : ContinuousAt (fun r : ℝ => (r : ℂ)) 0 :=
              Complex.continuous_ofReal.continuousAt
            simpa only [Function.comp_def, Complex.ofReal_zero] using
              hc.tendsto.comp (tendsto_beta_sub_deriv_alpha_div_alpha hα hβ)
          have h2 : Tendsto (fun t => (((1 - β_osc t) / α_osc t : ℝ) : ℂ))
              (𝓝[>] 0) (𝓝 0) := by
            have hc : ContinuousAt (fun r : ℝ => (r : ℂ)) 0 :=
              Complex.continuous_ofReal.continuousAt
            simpa only [Function.comp_def, Complex.ofReal_zero] using
              hc.tendsto.comp (tendsto_one_sub_beta_div_alpha hα hβ)
          have hcomb : Tendsto (fun t =>
              ((((β_osc t - deriv α_osc t) / α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
                2 * (x : ℂ) * z * (((1 - β_osc t) / α_osc t : ℝ) : ℂ)) / (4 * Complex.I))
              (𝓝[>] 0) (𝓝 0) := by
            have h0 := ((h1.mul_const ((x : ℂ) ^ 2)).add
              (h2.const_mul (2 * (x : ℂ) * z))).div_const (4 * Complex.I)
            simpa only [ zero_mul, mul_zero, add_zero, zero_div] using h0
          refine hcomb.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
          have hαt : 0 < α_osc t := (hpos t ht).1
          have hαc : (α_osc t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαt.ne'
          push_cast
          field_simp [hαc, Complex.I_ne_zero]
        have hβ_lim : Tendsto (fun t => ((Real.sqrt (β_osc t) : ℝ) : ℂ)⁻¹) (𝓝[>] 0) (𝓝 1) := by
          have hc_sqrt : Continuous (fun t : ℝ => ((Real.sqrt (β_osc t) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hβ.continuous)
          have hβ1 : Tendsto (fun t => ((Real.sqrt (β_osc t) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
            simpa [hβ.1] using (hc_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
          simpa using hβ1.inv₀ one_ne_zero
        have hprod := (tendsto_const_nhds (x := 1 / Complex.sqrt (Complex.I * (Real.pi : ℂ)))).mul
          (hβ_lim.mul hexp_lim)
        rw [mul_one, mul_one] at hprod
        refine hprod.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
        obtain ⟨hαt, hβt⟩ := hpos t ht
        dsimp only [Gtilde, a]
        have hpi_α : 0 ≤ Real.pi * α_osc t := mul_nonneg Real.pi_pos.le hαt.le
        rw [mul_assoc Complex.I, ← Complex.ofReal_mul, sqrt_I_mul_ofReal hpi_α,
          Real.sqrt_mul Real.pi_pos.le, Complex.ofReal_mul,
          sqrt_I_mul_ofReal Real.pi_pos.le,
          Real.sqrt_div hβt.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by norm_num [Real.sqrt_eq_iff_mul_self_eq_of_pos]]
        have hC_ne : Complex.sqrt Complex.I ≠ 0 := by
          intro h; have := congrArg norm h; simp [norm_sqrt_I] at this
        have h1 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
        have h2 : (Real.sqrt (α_osc t) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hαt)
        have h3 : (Real.sqrt (β_osc t) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hβt)
        push_cast
        field_simp [hC_ne, h1, h2, h3]
      A₁ := A₁
      B₁ := B₁
      hA₁_nn := fun t ht x => by
        have := hα_pos t ht
        dsimp only [A₁, A₀, M_dx, M_dxx, M_dt]
        positivity
      hA₁_loc :=
        hA₁_cont.locallyIntegrableOn ((isOpen_timeInterval T).prod isOpen_univ).measurableSet
      hA₁_slice_t := fun x =>
        (hA₁_cont.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
          fun _ ht => ⟨ht, mem_univ _⟩).locallyIntegrableOn (isOpen_timeInterval T).measurableSet
      hA₁_slice_x := fun t ht =>
        (hA₁_cont.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
          fun _ _ => ⟨ht, mem_univ _⟩).locallyIntegrableOn MeasurableSet.univ
      hB₁_nn := fun t ht x => by
        have := hα_pos t ht
        dsimp only [B₁, B₀]
        positivity
      hB₁_cont := hB₁_cont
      hbound_dx := fun t ht x z _ => by
        have hαt : 0 < α_osc t := hα_pos t ht
        let c : ℂ := 1 / (2 * Complex.sqrt (Complex.I * Real.pi * (α_osc t : ℂ)))
        let Ψ : ℝ → ℂ := fun y =>
          (((β_osc t - deriv α_osc t : ℝ) : ℂ) * (y : ℂ) ^ 2 +
            2 * (y : ℂ) * z * ((1 - β_osc t : ℝ) : ℂ)) / (4 * Complex.I * (α_osc t : ℂ))
        let Ψx : ℂ :=
          ((2 * (β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) +
            2 * z * ((1 - β_osc t : ℝ) : ℂ)) / (4 * Complex.I * (α_osc t : ℂ))
        have hΨ_deriv : HasDerivAt Ψ Ψx x := by
          have hxc : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
          have hsq : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (x : ℂ)) x :=
            (hxc.fun_pow 2).congr_deriv (by ring)
          have hnum := (hsq.const_mul ((β_osc t - deriv α_osc t : ℝ) : ℂ)).fun_add
            ((hxc.const_mul (2 : ℂ)).mul_const (z * ((1 - β_osc t : ℝ) : ℂ)))
          refine ((hnum.div_const (4 * Complex.I * (α_osc t : ℂ))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y => by dsimp only [Ψ]; ring)).congr_deriv ?_
          dsimp only [Ψx]; ring
        have hG_deriv : HasDerivAt (fun y => Gtilde t y z) (Ψx * Gtilde t x z) x := by
          refine (hΨ_deriv.cexp.const_mul c).congr_deriv ?_
          dsimp only [Gtilde, c, Ψ]; ring
        rw [hG_deriv.deriv]
        have hΨx_norm : ‖Ψx‖ ≤ M_dx t x * (1 + ‖z‖) := by
          dsimp only [Ψx, M_dx]
          rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg hαt.le]
          have hnum : ‖(2 * (β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) +
              2 * z * ((1 - β_osc t : ℝ) : ℂ)‖ ≤
              (2 * |β_osc t - deriv α_osc t| * |x| + 2 * |1 - β_osc t|) * (1 + ‖z‖) := by
            calc ‖(2 * (β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) +
                  2 * z * ((1 - β_osc t : ℝ) : ℂ)‖
              _ ≤ ‖(2 * (β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ)‖ +
                  ‖2 * z * ((1 - β_osc t : ℝ) : ℂ)‖ := norm_add_le _ _
              _ = 2 * |β_osc t - deriv α_osc t| * |x| + 2 * |1 - β_osc t| * ‖z‖ := by
                  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
                  ring
              _ ≤ (2 * |β_osc t - deriv α_osc t| * |x| + 2 * |1 - β_osc t|) * (1 + ‖z‖) := by
                  have hax_nn : 0 ≤ |β_osc t - deriv α_osc t| * |x| :=
                    mul_nonneg (abs_nonneg _) (abs_nonneg _)
                  nlinarith [norm_nonneg z, hax_nn, abs_nonneg (1 - β_osc t)]
          exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
        have hexp1 : 1 + ‖z‖ ≤ 2 * Real.exp ‖z‖ := by
          have := Real.add_one_le_exp ‖z‖
          linarith [norm_nonneg z]
        have hMdx_nn : 0 ≤ M_dx t x := by dsimp only [M_dx]; positivity
        have hMdxx_nn : 0 ≤ M_dxx t x := by dsimp only [M_dxx]; positivity
        have hMdt_nn : 0 ≤ M_dt t x := by dsimp only [M_dt]; positivity
        have hA₀_nn' : 0 ≤ A₀ t x := by dsimp only [A₀]; positivity
        exact norm_mul_Gtilde_le (M := M_dx t x) (M_tot := M_dx t x + M_dxx t x + M_dt t x)
          hMdx_nn (by linarith) hA₀_nn'
          ((hΨx_norm.trans (mul_le_mul_of_nonneg_left hexp1 hMdx_nn)).trans_eq (by ring))
          (hB₀_eq_fn t ht x z)
      hbound_dxx := fun t ht x z _ => by
        have hαt : 0 < α_osc t := hα_pos t ht
        let c : ℂ := 1 / (2 * Complex.sqrt (Complex.I * Real.pi * (α_osc t : ℂ)))
        let Ψ : ℝ → ℂ := fun y =>
          (((β_osc t - deriv α_osc t : ℝ) : ℂ) * (y : ℂ) ^ 2 +
            2 * (y : ℂ) * z * ((1 - β_osc t : ℝ) : ℂ)) / (4 * Complex.I * (α_osc t : ℂ))
        let Ψx : ℝ → ℂ := fun y =>
          ((2 * (β_osc t - deriv α_osc t : ℝ) : ℂ) * (y : ℂ) +
            2 * z * ((1 - β_osc t : ℝ) : ℂ)) / (4 * Complex.I * (α_osc t : ℂ))
        let Ψxx : ℂ :=
          (2 * (β_osc t - deriv α_osc t : ℝ) : ℂ) / (4 * Complex.I * (α_osc t : ℂ))
        have hΨ_deriv : ∀ y : ℝ, HasDerivAt Ψ (Ψx y) y := by
          intro y
          have hyc : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
          have hsq : HasDerivAt (fun w : ℝ => (w : ℂ) ^ 2) (2 * (y : ℂ)) y :=
            (hyc.fun_pow 2).congr_deriv (by ring)
          have hnum := (hsq.const_mul ((β_osc t - deriv α_osc t : ℝ) : ℂ)).fun_add
            ((hyc.const_mul (2 : ℂ)).mul_const (z * ((1 - β_osc t : ℝ) : ℂ)))
          refine ((hnum.div_const (4 * Complex.I * (α_osc t : ℂ))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun w => by dsimp only [Ψ]; ring)).congr_deriv ?_
          dsimp only [Ψx]; ring
        have hG_dx_all : ∀ y : ℝ, deriv (fun w => Gtilde t w z) y = Ψx y * Gtilde t y z := by
          intro y
          refine ((hΨ_deriv y).cexp.const_mul c).congr_deriv (by dsimp only [Gtilde, c, Ψ]; ring)
            |>.deriv
        have hΨx_deriv : HasDerivAt Ψx Ψxx x := by
          have hxc : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
          have hnum := (hxc.const_mul (2 * (β_osc t - deriv α_osc t : ℝ) : ℂ)).add_const
            (2 * z * ((1 - β_osc t : ℝ) : ℂ))
          refine (hnum.div_const (4 * Complex.I * (α_osc t : ℂ))).congr_deriv ?_
          dsimp only [Ψxx]; ring
        have hG_dxx : HasDerivAt (fun y => deriv (fun w => Gtilde t w z) y)
            ((Ψxx + Ψx x ^ 2) * Gtilde t x z) x := by
          have heq : (fun y => deriv (fun w => Gtilde t w z) y) = fun y => Ψx y * Gtilde t y z :=
            funext hG_dx_all
          rw [heq]
          have hGd : HasDerivAt (fun y => Gtilde t y z) (Ψx x * Gtilde t x z) x :=
            ((hΨ_deriv x).cexp.const_mul c).congr_deriv (by dsimp only [Gtilde, c, Ψ]; ring)
          refine (hΨx_deriv.mul hGd).congr_deriv ?_
          ring
        rw [hG_dxx.deriv]
        have hpref : ‖Ψxx + Ψx x ^ 2‖ ≤ 2 * M_dxx t x * Real.exp ‖z‖ := by
          have h1 : ‖Ψxx‖ = 2 * |β_osc t - deriv α_osc t| / (4 * α_osc t) := by
            simp only [Ψxx, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hαt]
          have h2 : ‖Ψx x‖ ≤ (2 * |β_osc t - deriv α_osc t| * |x|) / (4 * α_osc t) +
              (2 * |1 - β_osc t|) / (4 * α_osc t) * ‖z‖ := by
            dsimp only [Ψx]
            rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_of_nonneg hαt.le]
            have hnum : ‖(2 * (β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) +
                2 * z * ((1 - β_osc t : ℝ) : ℂ)‖ ≤
                2 * |β_osc t - deriv α_osc t| * |x| + 2 * |1 - β_osc t| * ‖z‖ := by
              calc ‖(2 * (β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) +
                    2 * z * ((1 - β_osc t : ℝ) : ℂ)‖
                _ ≤ ‖(2 * (β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ)‖ +
                    ‖2 * z * ((1 - β_osc t : ℝ) : ℂ)‖ := norm_add_le _ _
                _ = 2 * |β_osc t - deriv α_osc t| * |x| + 2 * |1 - β_osc t| * ‖z‖ := by
                    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
                    ring
            calc ‖(2 * (β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) +
                  2 * z * ((1 - β_osc t : ℝ) : ℂ)‖ / (4 * α_osc t)
              _ ≤ (2 * |β_osc t - deriv α_osc t| * |x| + 2 * |1 - β_osc t| * ‖z‖) / (4 * α_osc t) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ = (2 * |β_osc t - deriv α_osc t| * |x|) / (4 * α_osc t) +
                  (2 * |1 - β_osc t|) / (4 * α_osc t) * ‖z‖ := by ring
          let u : ℝ := (2 * |β_osc t - deriv α_osc t| * |x|) / (4 * α_osc t)
          let v : ℝ := (2 * |1 - β_osc t|) / (4 * α_osc t)
          have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
          have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
          have hsq_le : ‖Ψx x ^ 2‖ ≤ 2 * u ^ 2 + 2 * v ^ 2 * ‖z‖ ^ 2 := by
            rw [norm_pow]
            calc ‖Ψx x‖ ^ 2 ≤ (u + v * ‖z‖) ^ 2 := by gcongr
              _ ≤ 2 * u ^ 2 + 2 * (v * ‖z‖) ^ 2 := by nlinarith [sq_nonneg (u - v * ‖z‖)]
              _ = 2 * u ^ 2 + 2 * v ^ 2 * ‖z‖ ^ 2 := by ring
          have hpoly := poly2_le_two_exp
            (p₀ := 2 * |β_osc t - deriv α_osc t| / (4 * α_osc t) + 2 * u ^ 2)
            (p₁ := 0) (p₂ := 2 * v ^ 2) (r := ‖z‖) (by positivity) le_rfl (by positivity)
            (norm_nonneg z)
          calc ‖Ψxx + Ψx x ^ 2‖ ≤ ‖Ψxx‖ + ‖Ψx x ^ 2‖ := norm_add_le _ _
            _ ≤ (2 * |β_osc t - deriv α_osc t| / (4 * α_osc t) + 2 * u ^ 2) +
                0 * ‖z‖ + (2 * v ^ 2) * ‖z‖ ^ 2 := by linarith
            _ ≤ 2 * ((2 * |β_osc t - deriv α_osc t| / (4 * α_osc t) + 2 * u ^ 2) + 0 +
                2 * v ^ 2) * Real.exp ‖z‖ := hpoly
            _ = 2 * M_dxx t x * Real.exp ‖z‖ := by dsimp only [M_dxx, u, v]; ring
        have hMdx_nn : 0 ≤ M_dx t x := by dsimp only [M_dx]; positivity
        have hMdxx_nn : 0 ≤ M_dxx t x := by dsimp only [M_dxx]; positivity
        have hMdt_nn : 0 ≤ M_dt t x := by dsimp only [M_dt]; positivity
        have hA₀_nn' : 0 ≤ A₀ t x := by dsimp only [A₀]; positivity
        exact norm_mul_Gtilde_le hMdxx_nn (by linarith) hA₀_nn' hpref (hB₀_eq_fn t ht x z)
      hbound_dt := fun t ht x z _ => by
        have hαt : 0 < α_osc t := hα_pos t ht
        have hαc : (α_osc t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαt.ne'
        let Ψ : ℝ → ℂ := fun s =>
          (((β_osc s - deriv α_osc s : ℝ) : ℂ) * (x : ℂ) ^ 2 +
            2 * (x : ℂ) * z * ((1 - β_osc s : ℝ) : ℂ)) / (4 * Complex.I * (α_osc s : ℂ))
        let Ψt : ℂ :=
          ((((deriv β_osc t + 4 * lam t * α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
            2 * (x : ℂ) * z * ((-deriv β_osc t : ℝ) : ℂ)) * (α_osc t : ℂ) -
            (((β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
              2 * (x : ℂ) * z * ((1 - β_osc t : ℝ) : ℂ)) * ((deriv α_osc t : ℝ) : ℂ)) /
            (4 * Complex.I * (α_osc t : ℂ) ^ 2)
        have hΨ_dt : HasDerivAt Ψ Ψt t := by
          have hd1 : HasDerivAt (fun s => ((β_osc s - deriv α_osc s : ℝ) : ℂ))
              (((deriv β_osc t - (-4 * lam t * α_osc t) : ℝ) : ℂ)) t :=
            ((hβ.2.2.1 t).fun_sub (hα.2.2.2 t (ht_nonneg t ht))).ofReal_comp
          have hd2 : HasDerivAt (fun s => ((1 - β_osc s : ℝ) : ℂ))
              (((-deriv β_osc t : ℝ) : ℂ)) t :=
            (((hβ.2.2.1 t).const_sub 1).congr_deriv (by ring)).ofReal_comp
          have hd3 : HasDerivAt (fun s => (α_osc s : ℂ)) ((deriv α_osc t : ℝ) : ℂ) t :=
            (hα.2.2.1 t).ofReal_comp
          have hnum := (hd1.mul_const ((x : ℂ) ^ 2)).fun_add
            (hd2.const_mul (2 * (x : ℂ) * z))
          have hdiv := hnum.fun_div (hd3.const_mul (4 * Complex.I))
            (mul_ne_zero (mul_ne_zero h4_ne Complex.I_ne_zero) hαc)
          refine hdiv.congr_deriv ?_
          dsimp only [Ψt]
          push_cast
          field_simp [hαc, Complex.I_ne_zero]
          ring
        have hc := hasDerivAt_inv_two_sqrt_I_mul hαt (hα.2.2.1 t)
        have hG_dt : HasDerivAt (fun s => Gtilde s x z)
            ((-(((deriv α_osc t : ℝ) : ℂ) / (2 * (α_osc t : ℂ))) + Ψt) * Gtilde t x z) t := by
          refine (hc.mul hΨ_dt.cexp).congr_deriv ?_
          dsimp only [Gtilde, Ψ]; ring
        rw [hG_dt.deriv]
        have hΨt_norm : ‖Ψt‖ ≤
            ((|deriv β_osc t + 4 * lam t * α_osc t| * x ^ 2 + 2 * |x| * |deriv β_osc t|) * α_osc t +
              (|β_osc t - deriv α_osc t| * x ^ 2 + 2 * |x| * |1 - β_osc t|) * |deriv α_osc t|) /
              (4 * α_osc t ^ 2) * (1 + ‖z‖) := by
          dsimp only [Ψt]
          rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            norm_pow, Complex.norm_real, Real.norm_of_nonneg hαt.le]
          have h1 : ‖(((deriv β_osc t + 4 * lam t * α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
              2 * (x : ℂ) * z * ((-deriv β_osc t : ℝ) : ℂ)) * (α_osc t : ℂ)‖ ≤
              (|deriv β_osc t + 4 * lam t * α_osc t| * x ^ 2 +
                2 * |x| * |deriv β_osc t| * ‖z‖) * α_osc t := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hαt.le]
            refine mul_le_mul_of_nonneg_right ?_ hαt.le
            calc ‖((deriv β_osc t + 4 * lam t * α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
                  2 * (x : ℂ) * z * ((-deriv β_osc t : ℝ) : ℂ)‖
              _ ≤ ‖((deriv β_osc t + 4 * lam t * α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2‖ +
                  ‖2 * (x : ℂ) * z * ((-deriv β_osc t : ℝ) : ℂ)‖ := norm_add_le _ _
              _ = |deriv β_osc t + 4 * lam t * α_osc t| * x ^ 2 +
                  2 * |x| * |deriv β_osc t| * ‖z‖ := by
                  simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
                    Real.norm_eq_abs, abs_neg, sq_abs]; ring
          have h2 : ‖(((β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
              2 * (x : ℂ) * z * ((1 - β_osc t : ℝ) : ℂ)) * ((deriv α_osc t : ℝ) : ℂ)‖ ≤
              (|β_osc t - deriv α_osc t| * x ^ 2 +
                2 * |x| * |1 - β_osc t| * ‖z‖) * |deriv α_osc t| := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            calc ‖((β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
                  2 * (x : ℂ) * z * ((1 - β_osc t : ℝ) : ℂ)‖
              _ ≤ ‖((β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2‖ +
                  ‖2 * (x : ℂ) * z * ((1 - β_osc t : ℝ) : ℂ)‖ := norm_add_le _ _
              _ = |β_osc t - deriv α_osc t| * x ^ 2 +
                  2 * |x| * |1 - β_osc t| * ‖z‖ := by
                  simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
                    Real.norm_eq_abs, sq_abs]; ring
          have hnum : ‖(((deriv β_osc t + 4 * lam t * α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
              2 * (x : ℂ) * z * ((-deriv β_osc t : ℝ) : ℂ)) * (α_osc t : ℂ) -
              (((β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
                2 * (x : ℂ) * z * ((1 - β_osc t : ℝ) : ℂ)) * ((deriv α_osc t : ℝ) : ℂ)‖ ≤
              ((|deriv β_osc t + 4 * lam t * α_osc t| * x ^ 2 +
                  2 * |x| * |deriv β_osc t|) * α_osc t +
                (|β_osc t - deriv α_osc t| * x ^ 2 +
                  2 * |x| * |1 - β_osc t|) * |deriv α_osc t|) *
                (1 + ‖z‖) := by
            let C₁ : ℝ := |deriv β_osc t + 4 * lam t * α_osc t| * x ^ 2 * α_osc t +
              |β_osc t - deriv α_osc t| * x ^ 2 * |deriv α_osc t|
            let C₂ : ℝ := 2 * |x| * |deriv β_osc t| * α_osc t +
              2 * |x| * |1 - β_osc t| * |deriv α_osc t|
            have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
            have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
            calc _ ≤ ‖(((deriv β_osc t + 4 * lam t * α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
                  2 * (x : ℂ) * z * ((-deriv β_osc t : ℝ) : ℂ)) * (α_osc t : ℂ)‖ +
                ‖(((β_osc t - deriv α_osc t : ℝ) : ℂ) * (x : ℂ) ^ 2 +
                  2 * (x : ℂ) * z * ((1 - β_osc t : ℝ) : ℂ)) * ((deriv α_osc t : ℝ) : ℂ)‖ :=
                  norm_sub_le _ _
              _ ≤ (|deriv β_osc t + 4 * lam t * α_osc t| * x ^ 2 +
                    2 * |x| * |deriv β_osc t| * ‖z‖) * α_osc t +
                  (|β_osc t - deriv α_osc t| * x ^ 2 +
                    2 * |x| * |1 - β_osc t| * ‖z‖) * |deriv α_osc t| := add_le_add h1 h2
              _ = C₁ + C₂ * ‖z‖ := by dsimp only [C₁, C₂]; ring
              _ ≤ (C₁ + C₂) * (1 + ‖z‖) := by nlinarith [norm_nonneg z]
              _ = ((|deriv β_osc t + 4 * lam t * α_osc t| * x ^ 2 +
                    2 * |x| * |deriv β_osc t|) * α_osc t +
                  (|β_osc t - deriv α_osc t| * x ^ 2 +
                    2 * |x| * |1 - β_osc t|) * |deriv α_osc t|) * (1 + ‖z‖) := by
                  dsimp only [C₁, C₂]; ring
          exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
        have hpref_norm : ‖-(((deriv α_osc t : ℝ) : ℂ) / (2 * (α_osc t : ℂ))) + Ψt‖ ≤
            2 * M_dt t x * Real.exp ‖z‖ := by
          have hc_norm : ‖-(((deriv α_osc t : ℝ) : ℂ) / (2 * (α_osc t : ℂ)))‖ =
              |deriv α_osc t| / (2 * α_osc t) := by
            rw [norm_neg, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hαt.le]
          have hexp1 : 1 + ‖z‖ ≤ 2 * Real.exp ‖z‖ := by
            have := Real.add_one_le_exp ‖z‖; linarith [norm_nonneg z]
          have h1_le : 1 ≤ 2 * Real.exp ‖z‖ := by linarith [norm_nonneg z, Real.add_one_le_exp ‖z‖]
          calc ‖-(((deriv α_osc t : ℝ) : ℂ) / (2 * (α_osc t : ℂ))) + Ψt‖
            _ ≤ ‖-(((deriv α_osc t : ℝ) : ℂ) / (2 * (α_osc t : ℂ)))‖ + ‖Ψt‖ := norm_add_le _ _
            _ ≤ (|deriv α_osc t| / (2 * α_osc t)) * (2 * Real.exp ‖z‖) +
                (((|deriv β_osc t + 4 * lam t * α_osc t| * x ^ 2 +
                  2 * |x| * |deriv β_osc t|) * α_osc t +
                  (|β_osc t - deriv α_osc t| * x ^ 2 + 2 * |x| * |1 - β_osc t|) *
                  |deriv α_osc t|) / (4 * α_osc t ^ 2)) * (2 * Real.exp ‖z‖) := by
                rw [hc_norm]
                refine add_le_add (le_mul_of_one_le_right (by positivity) h1_le)
                  (hΨt_norm.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity)))
            _ = 2 * M_dt t x * Real.exp ‖z‖ := by dsimp only [M_dt]; ring
        have hMdx_nn : 0 ≤ M_dx t x := by dsimp only [M_dx]; positivity
        have hMdxx_nn : 0 ≤ M_dxx t x := by dsimp only [M_dxx]; positivity
        have hMdt_nn : 0 ≤ M_dt t x := by dsimp only [M_dt]; positivity
        have hA₀_nn' : 0 ≤ A₀ t x := by dsimp only [A₀]; positivity
        exact norm_mul_Gtilde_le hMdt_nn (by linarith) hA₀_nn' hpref_norm (hB₀_eq_fn t ht x z) }

/-- Instantiation of `harmonicOscillator_greensFunctionAssumptions` using the canonical
Picard–Lindelöf solutions `harmonicOscillatorAlpha` and `harmonicOscillatorBeta`. -/
noncomputable def harmonicOscillator_greensFunctionAssumptions_of_continuousOn {lam : ℝ → ℝ}
    (hlam : ContinuousOn lam (Ici 0)) :
    GreensFunctionAssumptions
      (harmonicOscillatorTimeHorizon (harmonicOscillatorAlpha hlam) (harmonicOscillatorBeta hlam))
      (fun t x => (lam t : ℂ) * (x : ℂ) ^ 2)
      (harmonicOscillatorGreen (harmonicOscillatorAlpha hlam) (harmonicOscillatorBeta hlam)) :=
  harmonicOscillator_greensFunctionAssumptions hlam
    (harmonicOscillatorAlpha_spec hlam) (harmonicOscillatorBeta_spec hlam)

/-! ### Remark 5.2: Time-Independent Harmonic Oscillator ($V(t, x) = \pm \omega^2 x^2$) -/

/-- Explicit coefficient functions for $V(t, x) = \omega^2 x^2$ ($\omega > 0$):
$\alpha(t) = \frac{\sin(2\omega t)}{2\omega}$ and $\beta(t) = \cos(2\omega t)$. -/
theorem harmonicOscillator_constPos_coeff {ω : ℝ} (hω : 0 < ω) :
    IsHarmonicOscillatorCoeff (fun _ => ω ^ 2) (fun t => Real.sin (2 * ω * t) / (2 * ω)) 0 1 ∧
    IsHarmonicOscillatorCoeff (fun _ => ω ^ 2) (fun t => Real.cos (2 * ω * t)) 1 0 := by
  have hd_sin : ∀ t : ℝ, HasDerivAt (fun s => Real.sin (2 * ω * s) / (2 * ω))
      (Real.cos (2 * ω * t)) t := by
    intro t
    have h1 := (Real.hasDerivAt_sin (2 * ω * t)).comp t ((hasDerivAt_id t).const_mul (2 * ω))
    refine (h1.div_const (2 * ω)).congr_deriv ?_
    field_simp [hω.ne']
  have hd_cos : ∀ t : ℝ, HasDerivAt (fun s => Real.cos (2 * ω * s))
      (-2 * ω * Real.sin (2 * ω * t)) t := by
    intro t
    have h1 := (Real.hasDerivAt_cos (2 * ω * t)).comp t ((hasDerivAt_id t).const_mul (2 * ω))
    refine h1.congr_deriv ?_
    ring
  have heq_sin : deriv (fun s => Real.sin (2 * ω * s) / (2 * ω)) =
      fun s => Real.cos (2 * ω * s) := funext fun s => (hd_sin s).deriv
  have heq_cos : deriv (fun s => Real.cos (2 * ω * s)) =
      fun s => -2 * ω * Real.sin (2 * ω * s) := funext fun s => (hd_cos s).deriv
  refine ⟨⟨by simp, by rw [heq_sin]; simp, fun t => by rw [heq_sin]; exact hd_sin t,
      fun t _ => ?_⟩,
    ⟨by simp, by rw [heq_cos]; simp, fun t => by rw [heq_cos]; exact hd_cos t,
      fun t _ => ?_⟩⟩
  · rw [heq_sin]
    refine (hd_cos t).congr_deriv ?_
    field_simp [hω.ne']
    ring
  · rw [heq_cos]
    refine (((hd_sin t).const_mul (-4 * ω ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by field_simp [hω.ne']; ring)).congr_deriv ?_
    ring

/-- Time horizon for $V(t, x) = \omega^2 x^2$ ($\omega > 0$): $T = \frac{\pi}{4\omega}$. -/
theorem harmonicOscillator_constPos_timeHorizon {ω : ℝ} (hω : 0 < ω) :
    harmonicOscillatorTimeHorizon (fun t => Real.sin (2 * ω * t) / (2 * ω))
      (fun t => Real.cos (2 * ω * t)) = ((Real.pi / (4 * ω) : ℝ) : EReal) := by
  let t₀ : ℝ := Real.pi / (4 * ω)
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
  have hβ₀ : Real.cos (2 * ω * t₀) = 0 := by
    have : 2 * ω * t₀ = Real.pi / 2 := by dsimp only [t₀]; field_simp [hω.ne']; ring
    rw [this, Real.cos_pi_div_two]
  apply le_antisymm
  · exact sInf_le ⟨t₀, ⟨ht₀_pos, Or.inr hβ₀⟩, rfl⟩
  · apply le_sInf
    rintro _ ⟨t, ⟨ht_pos, hzero⟩, rfl⟩
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have h2ωt_pos : 0 < 2 * ω * t := by positivity
    have h2ωt_lt : 2 * ω * t < Real.pi / 2 := by
      calc 2 * ω * t < 2 * ω * (Real.pi / (4 * ω)) := by gcongr
        _ = Real.pi / 2 := by field_simp [hω.ne']; ring
    have hsin_pos : 0 < Real.sin (2 * ω * t) :=
      Real.sin_pos_of_pos_of_lt_pi h2ωt_pos (by linarith [Real.pi_pos])
    have hcos_pos : 0 < Real.cos (2 * ω * t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, h2ωt_lt⟩
    rcases hzero with h1 | h2
    · exact (div_pos hsin_pos (by positivity)).ne' h1
    · exact hcos_pos.ne' h2

/-- **Remark 5.2** (oscillatory case, `main.tex:1046`): Reduction of the Green's function for
$V(t, x) = \omega^2 x^2$ ($\omega > 0$) on
$(0, \frac{\pi}{2\omega}) \setminus \{\frac{\pi}{4\omega}\}$. -/
theorem harmonicOscillator_constPos_eq {ω t x y : ℝ} (hω : 0 < ω)
    (ht0 : 0 < t) (ht_hi : t < Real.pi / (2 * ω)) (ht_ne : t ≠ Real.pi / (4 * ω)) :
    harmonicOscillatorGreen (fun s => Real.sin (2 * ω * s) / (2 * ω))
      (fun s => Real.cos (2 * ω * s)) t x y =
      (Real.sqrt ω / Complex.sqrt (2 * Complex.I * Real.pi * (Real.sin (2 * ω * t) : ℂ))) *
        Complex.exp (-((ω : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2) /
          (2 * Complex.I * (Real.tan (2 * ω * t) : ℂ)) -
          Complex.I * (ω : ℂ) * (x : ℂ) * (y : ℂ) * (Real.tan (ω * t) : ℂ)) := by
  have hd_sin : deriv (fun s => Real.sin (2 * ω * s) / (2 * ω)) t = Real.cos (2 * ω * t) := by
    have h1 := (Real.hasDerivAt_sin (2 * ω * t)).comp t ((hasDerivAt_id t).const_mul (2 * ω))
    refine (h1.div_const (2 * ω)).congr_deriv (by field_simp [hω.ne']) |>.deriv
  have h2ωt_pos : 0 < 2 * ω * t := by positivity
  have h2ωt_lt : 2 * ω * t < Real.pi := by
    calc 2 * ω * t < 2 * ω * (Real.pi / (2 * ω)) := by gcongr
      _ = Real.pi := by field_simp [hω.ne']
  have hsin2_pos : 0 < Real.sin (2 * ω * t) := Real.sin_pos_of_pos_of_lt_pi h2ωt_pos h2ωt_lt
  have hcos2_ne : Real.cos (2 * ω * t) ≠ 0 := by
    intro hcos0
    rw [Real.cos_eq_zero_iff] at hcos0
    obtain ⟨k, hk⟩ := hcos0
    have hk_bound : (-1 : ℝ) < (2 * (k : ℝ) + 1) ∧ (2 * (k : ℝ) + 1) < 2 := by
      constructor
      · rw [hk] at h2ωt_pos; nlinarith [Real.pi_pos]
      · rw [hk] at h2ωt_lt; nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by
      have : (-1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ)),
        by exact_mod_cast (by linarith : (k : ℝ) < 1)⟩
      omega
    subst hk0
    apply ht_ne
    have : 2 * ω * t = Real.pi / 2 := by simpa using hk
    calc t = (2 * ω * t) / (2 * ω) := by field_simp [hω.ne']
      _ = (Real.pi / 2) / (2 * ω) := by rw [this]
      _ = Real.pi / (4 * ω) := by ring
  have hcos1_pos : 0 < Real.cos (ω * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [show 0 < ω * t by positivity], by linarith⟩
  have hsin1_pos : 0 < Real.sin (ω * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  dsimp only [harmonicOscillatorGreen]
  rw [hd_sin]
  congr 1
  · have h1 : 0 ≤ Real.pi * (Real.sin (2 * ω * t) / (2 * ω)) := by positivity
    have h2 : 0 ≤ 2 * Real.pi * Real.sin (2 * ω * t) := by positivity
    rw [mul_assoc Complex.I, ← Complex.ofReal_mul, sqrt_I_mul_ofReal h1,
      show 2 * Complex.I * Real.pi * (Real.sin (2 * ω * t) : ℂ) =
        Complex.I * ((2 * Real.pi * Real.sin (2 * ω * t) : ℝ) : ℂ) by push_cast; ring,
      sqrt_I_mul_ofReal h2]
    have hC_ne : Complex.sqrt Complex.I ≠ 0 := by
      intro h; have := congrArg norm h; simp [norm_sqrt_I] at this
    have hr1 : Real.sqrt (Real.pi * (Real.sin (2 * ω * t) / (2 * ω))) =
        Real.sqrt Real.pi * Real.sqrt (Real.sin (2 * ω * t)) / (Real.sqrt 2 * Real.sqrt ω) := by
      rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div hsin2_pos.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hr2 : Real.sqrt (2 * Real.pi * Real.sin (2 * ω * t)) =
        Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt (Real.sin (2 * ω * t)) := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hr1, hr2]
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hne1 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    have hne2 : (Real.sqrt (Real.sin (2 * ω * t)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hsin2_pos)
    have hne3 : (Real.sqrt ω : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hω)
    have hne4 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    push_cast
    field_simp [hC_ne, hne1, hne2, hne3, hne4]
    exact hsq2
  · congr 1
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      show 2 * ω * t = 2 * (ω * t) by ring, Real.sin_two_mul, Real.cos_two_mul]
    have hsin1c : (Real.sin (ω * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin1_pos.ne'
    have hcos1c : (Real.cos (ω * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos1_pos.ne'
    have hcos2c : ((2 * Real.cos (ω * t) ^ 2 - 1 : ℝ) : ℂ) ≠ 0 := by
      have : 2 * Real.cos (ω * t) ^ 2 - 1 = Real.cos (2 * ω * t) := by
        rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]
      exact Complex.ofReal_ne_zero.mpr (this ▸ hcos2_ne)
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    have hpyth : Complex.sin ((ω : ℂ) * (t : ℂ)) ^ 2 +
        Complex.cos ((ω : ℂ) * (t : ℂ)) ^ 2 = 1 :=
      Complex.sin_sq_add_cos_sq _
    push_cast
    field_simp [hsin1c, hcos1c, hcos2c, hωc, Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination -16 * (x : ℂ) * (y : ℂ) *
      (Complex.cos ((ω : ℂ) * (t : ℂ)))⁻¹ * (Complex.sin ((ω : ℂ) * (t : ℂ)))⁻¹ * hpyth

/-- Verification of `GreensFunctionAssumptions` (`ass_Greensfunction`) for the time-independent
harmonic oscillator $V(t, x) = \omega^2 x^2$ ($\omega > 0$) on $(0, \frac{\pi}{4\omega})$. -/
noncomputable def harmonicOscillator_constPos_greensFunctionAssumptions {ω : ℝ} (hω : 0 < ω) :
    GreensFunctionAssumptions ((Real.pi / (4 * ω) : ℝ) : EReal)
      (fun _ x => ((ω ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)
      (harmonicOscillatorGreen (fun s => Real.sin (2 * ω * s) / (2 * ω))
        (fun s => Real.cos (2 * ω * s))) :=
  harmonicOscillator_constPos_timeHorizon hω ▸
    harmonicOscillator_greensFunctionAssumptions continuousOn_const
      (harmonicOscillator_constPos_coeff hω).1 (harmonicOscillator_constPos_coeff hω).2

/-- **Counterexample to the $\alpha$-only horizon claim in `main.tex:1009, 1046` (Erratum 2)**:
For $V(t, x) = \omega^2 x^2$ ($\omega > 0$), $\alpha(t) = \frac{\sin(2\omega t)}{2\omega}$ has
smallest positive zero $T_\alpha = \frac{\pi}{2\omega}$, yet the quadratic phase coefficient
$a(t) = \frac{\beta(t)}{4\alpha(t)} = \frac{\cos(2\omega t)}{4\alpha(t)}$ (`main.tex:1020`)
vanishes at $t = \frac{\pi}{4\omega} \in (0, \frac{\pi}{2\omega})$ and satisfies $a(t) < 0$ on
$(\frac{\pi}{4\omega}, \frac{\pi}{2\omega})$, violating `ass_Greensfunction` (ii) ($a(t) > 0$). -/
theorem harmonicOscillator_constPos_phase_not_pos_on_alpha_horizon {ω : ℝ} (hω : 0 < ω) :
    (∀ t ∈ Ioo 0 (Real.pi / (2 * ω)), 0 < Real.sin (2 * ω * t) / (2 * ω)) ∧
    Real.sin (2 * ω * (Real.pi / (2 * ω))) / (2 * ω) = 0 ∧
    Real.pi / (4 * ω) ∈ Ioo 0 (Real.pi / (2 * ω)) ∧
    Real.cos (2 * ω * (Real.pi / (4 * ω))) /
        (4 * (Real.sin (2 * ω * (Real.pi / (4 * ω))) / (2 * ω))) = 0 ∧
    (∀ t ∈ Ioo (Real.pi / (4 * ω)) (Real.pi / (2 * ω)),
      Real.cos (2 * ω * t) / (4 * (Real.sin (2 * ω * t) / (2 * ω))) < 0) ∧
    ¬ (∀ t ∈ Ioo 0 (Real.pi / (2 * ω)),
      0 < Real.cos (2 * ω * t) / (4 * (Real.sin (2 * ω * t) / (2 * ω)))) := by
  have h2ω : 0 < 2 * ω := by positivity
  have hα_pos : ∀ t ∈ Ioo 0 (Real.pi / (2 * ω)), 0 < Real.sin (2 * ω * t) / (2 * ω) := by
    intro t ht
    have hlt : 2 * ω * t < Real.pi := by
      have h := (mul_lt_mul_of_pos_left ht.2 h2ω)
      have heq : 2 * ω * (Real.pi / (2 * ω)) = Real.pi := by field_simp [hω.ne']
      rwa [heq] at h
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos h2ω ht.1) hlt) h2ω
  have hα_zero : Real.sin (2 * ω * (Real.pi / (2 * ω))) / (2 * ω) = 0 := by
    have heq : 2 * ω * (Real.pi / (2 * ω)) = Real.pi := by field_simp [hω.ne']
    rw [heq, Real.sin_pi, zero_div]
  have ht0_mem : Real.pi / (4 * ω) ∈ Ioo 0 (Real.pi / (2 * ω)) :=
    ⟨by positivity, div_lt_div_of_pos_left Real.pi_pos h2ω (by linarith)⟩
  have ha_zero : Real.cos (2 * ω * (Real.pi / (4 * ω))) /
      (4 * (Real.sin (2 * ω * (Real.pi / (4 * ω))) / (2 * ω))) = 0 := by
    have heq : 2 * ω * (Real.pi / (4 * ω)) = Real.pi / 2 := by field_simp [hω.ne']; ring
    rw [heq, Real.cos_pi_div_two, zero_div]
  have ha_neg : ∀ t ∈ Ioo (Real.pi / (4 * ω)) (Real.pi / (2 * ω)),
      Real.cos (2 * ω * t) / (4 * (Real.sin (2 * ω * t) / (2 * ω))) < 0 := by
    intro t ht
    have hgt : Real.pi / 2 < 2 * ω * t := by
      have h := mul_lt_mul_of_pos_left ht.1 h2ω
      have heq : 2 * ω * (Real.pi / (4 * ω)) = Real.pi / 2 := by field_simp [hω.ne']; ring
      rwa [heq] at h
    have hlt : 2 * ω * t < Real.pi := by
      have h := mul_lt_mul_of_pos_left ht.2 h2ω
      have heq : 2 * ω * (Real.pi / (2 * ω)) = Real.pi := by field_simp [hω.ne']
      rwa [heq] at h
    have hcos_neg : Real.cos (2 * ω * t) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])
    have hden_pos : 0 < 4 * (Real.sin (2 * ω * t) / (2 * ω)) :=
      mul_pos (by norm_num) (hα_pos t ⟨lt_trans ht0_mem.1 ht.1, ht.2⟩)
    exact div_neg_of_neg_of_pos hcos_neg hden_pos
  refine ⟨hα_pos, hα_zero, ht0_mem, ha_zero, ha_neg, fun hall => ?_⟩
  have hpos := hall (Real.pi / (4 * ω)) ht0_mem
  rw [ha_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Explicit coefficient functions for $V(t, x) = -\omega^2 x^2$ ($\omega > 0$):
$\alpha(t) = \frac{\sinh(2\omega t)}{2\omega}$ and $\beta(t) = \cosh(2\omega t)$. -/
theorem harmonicOscillator_constNeg_coeff {ω : ℝ} (hω : 0 < ω) :
    IsHarmonicOscillatorCoeff (fun _ => -(ω ^ 2)) (fun t => Real.sinh (2 * ω * t) / (2 * ω)) 0 1 ∧
    IsHarmonicOscillatorCoeff (fun _ => -(ω ^ 2)) (fun t => Real.cosh (2 * ω * t)) 1 0 := by
  have hd_sinh : ∀ t : ℝ, HasDerivAt (fun s => Real.sinh (2 * ω * s) / (2 * ω))
      (Real.cosh (2 * ω * t)) t := by
    intro t
    have h1 := (Real.hasDerivAt_sinh (2 * ω * t)).comp t ((hasDerivAt_id t).const_mul (2 * ω))
    refine (h1.div_const (2 * ω)).congr_deriv ?_
    field_simp [hω.ne']
  have hd_cosh : ∀ t : ℝ, HasDerivAt (fun s => Real.cosh (2 * ω * s))
      (2 * ω * Real.sinh (2 * ω * t)) t := by
    intro t
    have h1 := (Real.hasDerivAt_cosh (2 * ω * t)).comp t ((hasDerivAt_id t).const_mul (2 * ω))
    refine h1.congr_deriv ?_
    ring
  have heq_sinh : deriv (fun s => Real.sinh (2 * ω * s) / (2 * ω)) =
      fun s => Real.cosh (2 * ω * s) := funext fun s => (hd_sinh s).deriv
  have heq_cosh : deriv (fun s => Real.cosh (2 * ω * s)) =
      fun s => 2 * ω * Real.sinh (2 * ω * s) := funext fun s => (hd_cosh s).deriv
  refine ⟨⟨by simp, by rw [heq_sinh]; simp, fun t => by rw [heq_sinh]; exact hd_sinh t,
      fun t _ => ?_⟩,
    ⟨by simp, by rw [heq_cosh]; simp, fun t => by rw [heq_cosh]; exact hd_cosh t,
      fun t _ => ?_⟩⟩
  · rw [heq_sinh]
    refine (hd_cosh t).congr_deriv ?_
    field_simp [hω.ne']
    ring
  · rw [heq_cosh]
    refine (((hd_sinh t).const_mul (4 * ω ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by field_simp [hω.ne']; ring)).congr_deriv ?_
    ring

/-- Time horizon for $V(t, x) = -\omega^2 x^2$ ($\omega > 0$): $T = \infty$. -/
theorem harmonicOscillator_constNeg_timeHorizon {ω : ℝ} (hω : 0 < ω) :
    harmonicOscillatorTimeHorizon (fun t => Real.sinh (2 * ω * t) / (2 * ω))
      (fun t => Real.cosh (2 * ω * t)) = ⊤ := by
  have hemp : {t : ℝ | 0 < t ∧
      (Real.sinh (2 * ω * t) / (2 * ω) = 0 ∨ Real.cosh (2 * ω * t) = 0)} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro ht
    have hsinh : 0 < Real.sinh (2 * ω * t) / (2 * ω) :=
      div_pos (Real.sinh_pos_iff.mpr (by positivity)) (by positivity)
    have hcosh : 0 < Real.cosh (2 * ω * t) := Real.cosh_pos _
    rintro (h1 | h2)
    · exact hsinh.ne' h1
    · exact hcosh.ne' h2
  rw [harmonicOscillatorTimeHorizon_def, hemp]
  simp

/-- **Remark 5.2** (inverted oscillator case, `main.tex:1050`): Reduction of the Green's function
for $V(t, x) = -\omega^2 x^2$ ($\omega > 0$) on $(0, \infty)$. -/
theorem harmonicOscillator_constNeg_eq {ω t x y : ℝ} (hω : 0 < ω) (ht0 : 0 < t) :
    harmonicOscillatorGreen (fun s => Real.sinh (2 * ω * s) / (2 * ω))
      (fun s => Real.cosh (2 * ω * s)) t x y =
      (Real.sqrt ω / Complex.sqrt (2 * Complex.I * Real.pi * (Real.sinh (2 * ω * t) : ℂ))) *
        Complex.exp (-((ω : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2) /
          (2 * Complex.I * (Real.tanh (2 * ω * t) : ℂ)) +
          Complex.I * (ω : ℂ) * (x : ℂ) * (y : ℂ) * (Real.tanh (ω * t) : ℂ)) := by
  have hd_sinh : deriv (fun s => Real.sinh (2 * ω * s) / (2 * ω)) t = Real.cosh (2 * ω * t) := by
    have h1 := (Real.hasDerivAt_sinh (2 * ω * t)).comp t ((hasDerivAt_id t).const_mul (2 * ω))
    refine (h1.div_const (2 * ω)).congr_deriv (by field_simp [hω.ne']) |>.deriv
  have hsinh2_pos : 0 < Real.sinh (2 * ω * t) := Real.sinh_pos_iff.mpr (by positivity)
  have hsinh1_pos : 0 < Real.sinh (ω * t) := Real.sinh_pos_iff.mpr (by positivity)
  have hcosh1_pos : 0 < Real.cosh (ω * t) := Real.cosh_pos _
  have hcosh2_pos : 0 < Real.cosh (2 * ω * t) := Real.cosh_pos _
  dsimp only [harmonicOscillatorGreen]
  rw [hd_sinh]
  congr 1
  · have h1 : 0 ≤ Real.pi * (Real.sinh (2 * ω * t) / (2 * ω)) := by positivity
    have h2 : 0 ≤ 2 * Real.pi * Real.sinh (2 * ω * t) := by positivity
    rw [mul_assoc Complex.I, ← Complex.ofReal_mul, sqrt_I_mul_ofReal h1,
      show 2 * Complex.I * Real.pi * (Real.sinh (2 * ω * t) : ℂ) =
        Complex.I * ((2 * Real.pi * Real.sinh (2 * ω * t) : ℝ) : ℂ) by push_cast; ring,
      sqrt_I_mul_ofReal h2]
    have hC_ne : Complex.sqrt Complex.I ≠ 0 := by
      intro h; have := congrArg norm h; simp [norm_sqrt_I] at this
    have hr1 : Real.sqrt (Real.pi * (Real.sinh (2 * ω * t) / (2 * ω))) =
        Real.sqrt Real.pi * Real.sqrt (Real.sinh (2 * ω * t)) / (Real.sqrt 2 * Real.sqrt ω) := by
      rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div hsinh2_pos.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hr2 : Real.sqrt (2 * Real.pi * Real.sinh (2 * ω * t)) =
        Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt (Real.sinh (2 * ω * t)) := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hr1, hr2]
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hne1 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    have hne2 : (Real.sqrt (Real.sinh (2 * ω * t)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hsinh2_pos)
    have hne3 : (Real.sqrt ω : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hω)
    have hne4 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    push_cast
    field_simp [hC_ne, hne1, hne2, hne3, hne4]
    exact hsq2
  · congr 1
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      show 2 * ω * t = 2 * (ω * t) by ring, Real.sinh_two_mul, Real.cosh_two_mul]
    have hsinh1c : (Real.sinh (ω * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinh1_pos.ne'
    have hcosh1c : (Real.cosh (ω * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcosh1_pos.ne'
    have hcosh2c : ((2 * Real.cosh (ω * t) ^ 2 - 1 : ℝ) : ℂ) ≠ 0 := by
      have : 2 * Real.cosh (ω * t) ^ 2 - 1 = Real.cosh (2 * ω * t) := by
        rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cosh_two_mul]
        linear_combination Real.cosh_sq_sub_sinh_sq (ω * t)
      exact Complex.ofReal_ne_zero.mpr (this ▸ hcosh2_pos.ne')
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    have hhyp : Complex.cosh ((ω : ℂ) * (t : ℂ)) ^ 2 -
        Complex.sinh ((ω : ℂ) * (t : ℂ)) ^ 2 = 1 :=
      Complex.cosh_sq_sub_sinh_sq _
    push_cast
    field_simp [hsinh1c, hcosh1c, hcosh2c, hωc, Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination -8 * (x : ℂ) * (y : ℂ) *
      (Complex.cosh ((ω : ℂ) * (t : ℂ)))⁻¹ * (Complex.sinh ((ω : ℂ) * (t : ℂ)))⁻¹ * hhyp

/-- Verification of `GreensFunctionAssumptions` (`ass_Greensfunction`) for the inverted harmonic
oscillator $V(t, x) = -\omega^2 x^2$ ($\omega > 0$) on $(0, \infty)$. -/
noncomputable def harmonicOscillator_constNeg_greensFunctionAssumptions {ω : ℝ} (hω : 0 < ω) :
    GreensFunctionAssumptions ⊤
      (fun _ x => ((-(ω ^ 2) : ℝ) : ℂ) * (x : ℂ) ^ 2)
      (harmonicOscillatorGreen (fun s => Real.sinh (2 * ω * s) / (2 * ω))
        (fun s => Real.cosh (2 * ω * s))) :=
  harmonicOscillator_constNeg_timeHorizon hω ▸
    harmonicOscillator_greensFunctionAssumptions continuousOn_const
      (harmonicOscillator_constNeg_coeff hω).1 (harmonicOscillator_constNeg_coeff hω).2

/-- Opening sector angle $\alpha = \pi/4$ of `harmonicOscillator_greensFunctionAssumptions`. -/
theorem harmonicOscillator_greensFunctionAssumptions_alpha {lam α_osc β_osc : ℝ → ℝ}
    (hlam : ContinuousOn lam (Ici 0))
    (hα : IsHarmonicOscillatorCoeff lam α_osc 0 1)
    (hβ : IsHarmonicOscillatorCoeff lam β_osc 1 0) :
    (harmonicOscillator_greensFunctionAssumptions hlam hα hβ).α = Real.pi / 4 := by
  rfl

/-- Holomorphy domain $\Omega = \mathbb{C}$ of `harmonicOscillator_greensFunctionAssumptions`. -/
theorem harmonicOscillator_greensFunctionAssumptions_domain {lam α_osc β_osc : ℝ → ℝ}
    (hlam : ContinuousOn lam (Ici 0))
    (hα : IsHarmonicOscillatorCoeff lam α_osc 0 1)
    (hβ : IsHarmonicOscillatorCoeff lam β_osc 1 0) :
    (harmonicOscillator_greensFunctionAssumptions hlam hα hβ).Ω = univ := by
  rfl

end Papers.arxiv_2102_11795
