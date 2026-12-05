module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Marzban, Ahmed El Shafie, Naofal
   Al-Dhahir, "Novel Secret-Key-Assisted Schemes for Secure MISOME-OFDM Systems",
   arXiv:2110.08707 (v1), https://arxiv.org/abs/2110.08707. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaPochhammer
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.MellinInversion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Cdf

/-!
# Shifted Exponential Distributions and Mellin--Incomplete-Gamma Identities

This module formalizes the shifted-exponential fading density, survival tail, and complex
Mellin transform / vertical-strip integrability estimates used in Section III.B and Section V.A
of `arXiv:2110.08707v1` (*Novel Secret-Key-Assisted Schemes for Secure MISOME-OFDM Systems* by
M. Marzban, A. El Shafie, and N. Al-Dhahir).

## Main declarations

* `shiftedExpPDF`, `shiftedExpTail`: density and tail survival function of $Y = 1 + \gamma X$
  for $X \sim \mathrm{Exp}(1)$ and $\gamma > 0$.
* `expMeasure_one_shifted_tail`, `expMeasure_one_shifted_tail_le`, `integral_Ioi_shiftedExpPDF`:
  exact pushforward tail probabilities under `ProbabilityTheory.expMeasure 1` and tail
  density integral.
* `shiftedExpPDF_mellin_eq`, `mellin_shiftedExpTail_eq`: closed-form Mellin transforms of
  `shiftedExpPDF` and `shiftedExpTail` in terms of `Complex.upperIncompleteGamma`.
* `norm_upperIncompleteGamma_inv_le`, `verticalIntegrable_inv_sq_sum`,
  `continuous_upperIncompleteGamma_vertical`, `verticalIntegrable_mellin_shiftedExpTail`:
  vertical-strip continuity, $O(|t|^{-1})$ incomplete-Gamma decay, and $L^1$ vertical
  integrability for Mellin inversion (`mellinInv_mellin_eq`).

## Source correspondence

* `main.tex`: Section III.B (Eqs. (16)--(19), `main.tex:775--806`).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2110_08707/README.md` for paper-wide notes.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2110_08707

/-- Density of $Y = 1 + \gamma X$ when $X \sim \mathrm{Exp}(1)$ and $\gamma > 0$:
$p_Y(y) = \gamma^{-1} \exp(-(y - 1)/\gamma)$ for $y \ge 1$ and $0$ otherwise (Section III.B). -/
@[expose] def shiftedExpPDF (γ y : ℝ) : ℝ :=
  if 1 ≤ y then γ⁻¹ * Real.exp (-((y - 1) / γ)) else 0

/-- Definitional unfolding for `shiftedExpPDF`. -/
theorem shiftedExpPDF_def (γ y : ℝ) :
    shiftedExpPDF γ y = if 1 ≤ y then γ⁻¹ * Real.exp (-((y - 1) / γ)) else 0 :=
  rfl

/-- Tail survival function $t \mapsto \mathbb{P}_{X \sim \mathrm{Exp}(1)}(1 + \gamma X > t) =
\exp(-\max(t - 1, 0) / \gamma)$ appearing in the CDF/CCDF Mellin--Barnes inversion (Eq. (19)). -/
@[expose] def shiftedExpTail (γ y : ℝ) : ℝ :=
  if 1 ≤ y then Real.exp (-((y - 1) / γ)) else 1

/-- Definitional unfolding for `shiftedExpTail`. -/
theorem shiftedExpTail_def (γ y : ℝ) :
    shiftedExpTail γ y = if 1 ≤ y then Real.exp (-((y - 1) / γ)) else 1 :=
  rfl

/-- Exact pushforward tail probability $\mathbb{P}_{X \sim \mathrm{Exp}(1)}(1 + \gamma X > t)$
equals $\exp(-\max(t - 1, 0) / \gamma)$ for $\gamma > 0$. -/
theorem expMeasure_one_shifted_tail {γ t : ℝ} (hγ : 0 < γ) :
    (ProbabilityTheory.expMeasure 1).real {x : ℝ | t < 1 + γ * x} =
      Real.exp (-(max (t - 1) 0 / γ)) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have hset : {x : ℝ | t < 1 + γ * x} = Set.Ioi ((t - 1) / γ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    rw [div_lt_iff₀' hγ]
    constructor <;> intro h <;> linarith
  rw [hset, Measure.measureReal_Ioi_eq_one_sub_cdf,
    ProbabilityTheory.cdf_expMeasure_eq zero_lt_one]
  split_ifs with hcond
  · have ht1 : 0 ≤ t - 1 := by
      have := mul_nonneg hcond hγ.le
      rw [div_mul_cancel₀ _ hγ.ne'] at this
      exact this
    rw [max_eq_left ht1, one_mul]
    ring
  · have ht1 : t - 1 ≤ 0 := by
      by_contra hlt
      exact hcond (div_nonneg (by linarith) hγ.le)
    rw [max_eq_right ht1, zero_div, neg_zero, Real.exp_zero, sub_zero]

/-- For `t : ℝ`, `(ProbabilityTheory.expMeasure 1).real {x : ℝ | t ≤ 1 + γ * x}` equals
$\exp(-\max(t - 1, 0) / \gamma)$ when $\gamma > 0$. -/
theorem expMeasure_one_shifted_tail_le {γ t : ℝ} (hγ : 0 < γ) :
    (ProbabilityTheory.expMeasure 1).real {x : ℝ | t ≤ 1 + γ * x} =
      Real.exp (-(max (t - 1) 0 / γ)) := by
  let μ := ProbabilityTheory.expMeasure 1
  have hset : {x : ℝ | t ≤ 1 + γ * x} = Set.Ici ((t - 1) / γ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    rw [div_le_iff₀' hγ]
    constructor <;> intro h <;> linarith
  have hIoi : {x : ℝ | t < 1 + γ * x} = Set.Ioi ((t - 1) / γ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    rw [div_lt_iff₀' hγ]
    constructor <;> intro h <;> linarith
  have hsing : μ {(t - 1) / γ} = 0 := by
    change ProbabilityTheory.gammaMeasure 1 1 {(t - 1) / γ} = 0
    rw [ProbabilityTheory.gammaMeasure]
    exact (MeasureTheory.withDensity_absolutelyContinuous volume _)
      (measure_singleton ((t - 1) / γ))
  have heq : μ (Set.Ici ((t - 1) / γ)) = μ (Set.Ioi ((t - 1) / γ)) := by
    have hunion : {(t - 1) / γ} ∪ Set.Ioi ((t - 1) / γ) = Set.Ici ((t - 1) / γ) := by
      ext x
      simp [le_iff_eq_or_lt, eq_comm]
    rw [← hunion, measure_union (Set.disjoint_singleton_left.mpr Set.self_notMem_Ioi)
      measurableSet_Ioi, hsing, zero_add]
  rw [hset, Measure.real_def, heq, ← Measure.real_def, ← hIoi]
  exact expMeasure_one_shifted_tail hγ

/-- The pushforward tail integral $\int_{u}^{\infty} \text{shiftedExpPDF}\,\gamma\,y\,dy$ equals
$\exp(-(u - 1)/\gamma)$ for $1 \le u$ and $\gamma > 0$. -/
theorem integral_Ioi_shiftedExpPDF {γ u : ℝ} (hγ : 0 < γ) (hu : 1 ≤ u) :
    ∫ y in Set.Ioi u, shiftedExpPDF γ y = Real.exp (-((u - 1) / γ)) := by
  have heq :
      ∫ y in Set.Ioi u, shiftedExpPDF γ y =
        ∫ y in Set.Ioi u, γ⁻¹ * Real.exp (-((y - 1) / γ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : u < y) ↦ ?_
    rw [shiftedExpPDF_def, ite_eq_left (hu.trans hy.le)]
  rw [heq]
  have hint : IntegrableOn (fun y : ℝ ↦ γ⁻¹ * Real.exp (-((y - 1) / γ))) (Set.Ioi u) := by
    have hfun : (fun y : ℝ ↦ γ⁻¹ * Real.exp (-((y - 1) / γ))) =
        fun y : ℝ ↦ (γ⁻¹ * Real.exp (γ⁻¹)) * Real.exp (-(γ⁻¹ * y)) := by
      ext y
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hfun]
    have hbase : IntegrableOn (fun y : ℝ ↦ Real.exp (-(γ⁻¹ * y))) (Set.Ioi u) := by
      simpa only [neg_mul] using exp_neg_integrableOn_Ioi u (inv_pos.mpr hγ)
    exact MeasureTheory.Integrable.const_mul hbase (γ⁻¹ * Real.exp (γ⁻¹))
  have hderiv : ∀ y ∈ Set.Ici u,
      HasDerivAt (fun z : ℝ ↦ -Real.exp (-((z - 1) / γ))) (γ⁻¹ * Real.exp (-((y - 1) / γ))) y :=
    fun y _ ↦ by
      have hd : HasDerivAt (fun z : ℝ ↦ -((z - 1) / γ)) (-γ⁻¹) y := by
        have h1 : HasDerivAt (fun z : ℝ ↦ (z - 1) / γ) (1 / γ) y :=
          ((hasDerivAt_id y).sub_const 1).div_const γ
        have h2 : HasDerivAt (fun z : ℝ ↦ -((z - 1) / γ)) (-(1 / γ)) y := h1.neg
        simpa [one_div] using h2
      convert hd.exp.neg using 1
      ring
  have htend : Tendsto (fun z : ℝ ↦ -Real.exp (-((z - 1) / γ))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun z : ℝ ↦ -((z - 1) / γ)) atTop atBot := by
      have h1 : Tendsto (fun z : ℝ ↦ (z - 1) / γ) atTop atTop :=
        (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_div_const hγ
      exact tendsto_neg_atTop_atBot.comp h1
    simpa using (Real.tendsto_exp_atBot.comp hlin).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  ring

private lemma integral_Ioi_cpow_mul_exp_neg_mul (s : ℂ) {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∫ t in Set.Ioi a, (t : ℂ) ^ (s - 1) * Complex.exp (-((c : ℂ) * (t : ℂ))) =
      (c : ℂ) ^ (-s) * Complex.upperIncompleteGamma s (c * a) := by
  have hcongr :
      ∫ t in Set.Ioi a, (t : ℂ) ^ (s - 1) * Complex.exp (-((c : ℂ) * (t : ℂ))) =
        ∫ t in Set.Ioi a,
          (c : ℂ) ^ (1 - s) * (((c * t : ℝ) : ℂ) ^ (s - 1) *
            Complex.exp (-((c * t : ℝ) : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : a < t) ↦ ?_
    have hmul : ((c : ℂ) * (t : ℂ)) ^ (s - 1) = (c : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1) :=
      Complex.mul_cpow_ofReal_nonneg hc.le (ha.trans ht).le _
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hcpow : (c : ℂ) ^ (1 - s) * (c : ℂ) ^ (s - 1) = 1 := by
      rw [← Complex.cpow_add _ _ hc0, show (1 - s) + (s - 1) = 0 by ring, Complex.cpow_zero]
    rw [Complex.ofReal_mul, hmul]
    calc
      (t : ℂ) ^ (s - 1) * Complex.exp (-((c : ℂ) * (t : ℂ)))
          = ((c : ℂ) ^ (1 - s) * (c : ℂ) ^ (s - 1)) *
              ((t : ℂ) ^ (s - 1) * Complex.exp (-((c : ℂ) * (t : ℂ)))) := by rw [hcpow, one_mul]
      _ = (c : ℂ) ^ (1 - s) *
            ((c : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1) * Complex.exp (-((c : ℂ) * (t : ℂ)))) := by
          ring
  rw [hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * Complex.exp (-(u : ℂ))) a hc,
    Complex.real_smul, ← mul_assoc,
    ← Complex.upperIncompleteGamma_eq_integral (mul_pos hc ha).le (Or.inr (mul_pos hc ha))]
  congr 1
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [Complex.ofReal_inv, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hc0]
  congr 1
  ring

/-- Exact power inversion identity `((γ⁻¹ : ℝ) : ℂ) ^ (-s) = (γ : ℂ) ^ s` for `0 < γ`. -/
theorem inv_cpow_neg_eq_cpow {γ : ℝ} (hγ : 0 < γ) (s : ℂ) :
    ((γ⁻¹ : ℝ) : ℂ) ^ (-s) = (γ : ℂ) ^ s := by
  have hmul : (γ : ℂ) ^ s * ((γ⁻¹ : ℝ) : ℂ) ^ s = 1 := by
    rw [← Complex.mul_cpow_ofReal_nonneg hγ.le (inv_pos.mpr hγ).le s, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hγ.ne', Complex.ofReal_one, Complex.one_cpow]
  have hinv : ((γ⁻¹ : ℝ) : ℂ) ^ (-s) * ((γ⁻¹ : ℝ) : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hγ).ne'),
      neg_add_cancel, Complex.cpow_zero]
  exact mul_right_cancel₀ (by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hγ).ne')]
    exact Complex.exp_ne_zero _) (hinv.trans hmul.symm)

/-- Exact Mellin transform of `shiftedExpPDF γ` for `0 < γ` and arbitrary `s : ℂ`, matching the
$d$-th factor in `productShiftedExpFoxHPDF`:
$$\mathcal{M}[p_Y](s) = \gamma^{-1} e^{1/\gamma} \gamma^{s} \Gamma(s, 1/\gamma).$$ -/
theorem shiftedExpPDF_mellin_eq {γ : ℝ} (hγ : 0 < γ) (s : ℂ) :
    mellin (fun u : ℝ ↦ (shiftedExpPDF γ u : ℂ)) s =
      (γ⁻¹ * Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ s * Complex.upperIncompleteGamma s (γ⁻¹) := by
  have hint_pos : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) *
      ((γ⁻¹ * Real.exp (-((y - 1) / γ)) : ℝ) : ℂ)) (Set.Ioi 1) := by
    have hmul : (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) *
        ((γ⁻¹ * Real.exp (-((y - 1) / γ)) : ℝ) : ℂ)) =
        fun y : ℝ ↦ ((γ⁻¹ * Real.exp (γ⁻¹) : ℝ) : ℂ) *
          ((y : ℂ) ^ (s - 1) * Complex.exp (-(((γ⁻¹ : ℝ) : ℂ) * (y : ℂ)))) := by
      ext y
      rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div]
      push_cast
      have hexp : Complex.exp (-(((y : ℂ) - 1) / (γ : ℂ))) =
          Complex.exp ((γ : ℂ)⁻¹) * Complex.exp (-((γ : ℂ)⁻¹ * (y : ℂ))) := by
        rw [← Complex.exp_add]
        congr 1
        field_simp [Complex.ofReal_ne_zero.mpr hγ.ne']
        ring
      rw [hexp]
      ring
    rw [hmul]
    refine MeasureTheory.Integrable.const_mul ?_ _
    refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := s.re) (inv_pos.mpr hγ)
      zero_lt_one).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul ?_ ?_
      · exact continuousOn_of_forall_continuousAt fun y (hy : 1 < y) ↦
          (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2
            (zero_lt_one.trans hy))).comp Complex.continuous_ofReal.continuousAt
      · exact (Complex.continuous_exp.comp (by fun_prop)).continuousOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
      have hy0 : 0 < y := zero_lt_one.trans hy
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.norm_exp]
      simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact le_rfl
  have hint_oi1 : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • (shiftedExpPDF γ u : ℂ)) (Set.Ioi 1) := by
    refine hint_pos.congr_fun (fun u (hu : 1 < u) ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, shiftedExpPDF_def, ite_eq_left hu.le]
  have hcongr_oo :
      EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (shiftedExpPDF γ t : ℂ)) 0 (Set.Ioo 0 1) :=
    fun t ⟨_, ht1⟩ ↦ by simp [shiftedExpPDF_def, not_le.mpr ht1]
  have hint_ioc : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (shiftedExpPDF γ t : ℂ)) (Set.Ioc 0 1) :=
    ((integrableOn_zero.congr_fun hcongr_oo.symm measurableSet_Ioo).congr_set_ae
      Ioo_ae_eq_Ioc.symm)
  rw [mellin, ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_ioc hint_oi1]
  have hzero_ioc :
      ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 1) • (shiftedExpPDF γ t : ℂ) = 0 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hcongr_oo ht
  have hoi1_eq :
      ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (s - 1) • (shiftedExpPDF γ u : ℂ) =
        ((γ⁻¹ * Real.exp (γ⁻¹) : ℝ) : ℂ) *
          ∫ u in Set.Ioi (1 : ℝ),
            (u : ℂ) ^ (s - 1) * Complex.exp (-(((γ⁻¹ : ℝ) : ℂ) * (u : ℂ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
    rw [smul_eq_mul, shiftedExpPDF_def, ite_eq_left hu.le, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_div]
    push_cast
    have hexp : Complex.exp (-(((u : ℂ) - 1) / (γ : ℂ))) =
        Complex.exp ((γ : ℂ)⁻¹) * Complex.exp (-((γ : ℂ)⁻¹ * (u : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      field_simp [Complex.ofReal_ne_zero.mpr hγ.ne']
      ring
    rw [hexp]
    ring
  rw [hzero_ioc, zero_add, hoi1_eq,
    integral_Ioi_cpow_mul_exp_neg_mul s (inv_pos.mpr hγ) one_pos, mul_one,
    inv_cpow_neg_eq_cpow hγ s]
  push_cast
  ring

private lemma shiftedExpTail_eq_exp_neg_max (γ y : ℝ) :
    shiftedExpTail γ y = Real.exp (-(max (y - 1) 0 / γ)) := by
  rw [shiftedExpTail_def]
  by_cases hy : 1 ≤ y
  · rw [ite_eq_left hy, max_eq_left (sub_nonneg.mpr hy)]
  · rw [ite_eq_right hy, max_eq_right (sub_nonpos.mpr (not_le.mp hy).le), zero_div, neg_zero,
      Real.exp_zero]

/-- Continuity of `shiftedExpTail γ` on `ℝ`. -/
theorem continuous_shiftedExpTail (γ : ℝ) : Continuous (shiftedExpTail γ) := by
  rw [show shiftedExpTail γ = fun y ↦ Real.exp (-(max (y - 1) 0 / γ)) from
    funext (shiftedExpTail_eq_exp_neg_max γ)]
  fun_prop

/-- Mellin transform convergence of `shiftedExpTail γ` throughout the open right half-plane
$\mathrm{Re}(w) > 0$. -/
theorem mellinConvergent_shiftedExpTail {γ : ℝ} (hγ : 0 < γ) {w : ℂ} (hw : 0 < w.re) :
    MellinConvergent (fun u : ℝ ↦ (shiftedExpTail γ u : ℂ)) w := by
  have hloc : LocallyIntegrableOn (fun u : ℝ ↦ (shiftedExpTail γ u : ℂ)) (Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp (continuous_shiftedExpTail γ)).continuousOn.locallyIntegrableOn
      measurableSet_Ioi
  have htop : (fun u : ℝ ↦ (shiftedExpTail γ u : ℂ)) =O[atTop]
      fun u : ℝ ↦ Real.exp (-γ⁻¹ * u) := by
    refine Asymptotics.IsBigO.of_bound (Real.exp (γ⁻¹)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    rw [Complex.norm_real,
      Real.norm_of_nonneg (by rw [shiftedExpTail_def, ite_eq_left hu]; positivity),
      Real.norm_of_nonneg (Real.exp_pos _).le, shiftedExpTail_def, ite_eq_left hu, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by field_simp [hγ.ne']; linarith)
  have hbot : (fun u : ℝ ↦ (shiftedExpTail γ u : ℂ)) =O[𝓝[>] 0]
      (fun u : ℝ ↦ u ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [shiftedExpTail_eq_exp_neg_max, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, neg_zero, Real.rpow_zero, norm_one, one_mul,
      Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (le_max_right _ _) hγ.le)
  exact mellinConvergent_of_isBigO_rpow_exp (inv_pos.mpr hγ) hloc htop hbot (by simpa using hw)

/-- Vertical-line $O(|t|^{-1})$ bound for `Complex.upperIncompleteGamma ((σ : ℂ) + t * I) x`
when `0 < σ` and `0 < x`. -/
theorem norm_upperIncompleteGamma_inv_le {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖Complex.upperIncompleteGamma ((σ : ℂ) + t * Complex.I) x‖ ≤
        C * ‖(σ : ℂ) + t * Complex.I‖⁻¹ := by
  refine ⟨Real.upperIncompleteGamma (σ + 1) x + x ^ σ * Real.exp (-x),
    add_nonneg (Real.upperIncompleteGamma_nonneg (σ + 1) x) (by positivity), fun t ↦ ?_⟩
  let s : ℂ := (σ : ℂ) + t * Complex.I
  have hs0 : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
    linarith
  have hrec := Complex.upperIncompleteGamma_add_one_of_pos_right s hx
  have heq : Complex.upperIncompleteGamma s x =
      (Complex.upperIncompleteGamma (s + 1) x - (x : ℂ) ^ s * Complex.exp (-x)) / s := by
    rw [hrec]
    field_simp [hs0]
    ring
  rw [heq, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg s)
  calc
    ‖Complex.upperIncompleteGamma (s + 1) x - (x : ℂ) ^ s * Complex.exp (-x)‖
        ≤ ‖Complex.upperIncompleteGamma (s + 1) x‖ + ‖(x : ℂ) ^ s * Complex.exp (-x)‖ :=
          norm_sub_le _ _
    _ ≤ Real.upperIncompleteGamma (s + 1).re x + x ^ s.re * Real.exp (-x) := by
          refine add_le_add (Complex.norm_upperIncompleteGamma_le_of_pos hx) ?_
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp]
          simp [Complex.ofReal_re]
    _ = Real.upperIncompleteGamma (σ + 1) x + x ^ σ * Real.exp (-x) := by
          simp [s]

/-- Integrability of $t \mapsto (\sigma^2 + t^2)^{-1}$ on $\mathbb{R}$ for $\sigma > 0$. -/
theorem verticalIntegrable_inv_sq_sum {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ ↦ (σ ^ 2 + t ^ 2)⁻¹) := by
  have hbound : ∀ t : ℝ, ‖(σ ^ 2 + t ^ 2)⁻¹‖ ≤ max 1 (σ ^ (-2 : ℝ)) * (1 + t ^ 2)⁻¹ := by
    intro t
    have hpos : 0 < σ ^ 2 + t ^ 2 := by positivity
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    by_cases hσ1 : 1 ≤ σ
    · have hle : 1 + t ^ 2 ≤ σ ^ 2 + t ^ 2 := by nlinarith
      calc (σ ^ 2 + t ^ 2)⁻¹ ≤ (1 + t ^ 2)⁻¹ := inv_anti₀ (by positivity) hle
        _ = 1 * (1 + t ^ 2)⁻¹ := (one_mul _).symm
        _ ≤ max 1 (σ ^ (-2 : ℝ)) * (1 + t ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hσlt : σ < 1 := not_le.mp hσ1
      have hsq : σ ^ 2 ≤ 1 := by nlinarith
      have hle : σ ^ 2 * (1 + t ^ 2) ≤ σ ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
      calc (σ ^ 2 + t ^ 2)⁻¹ ≤ (σ ^ 2 * (1 + t ^ 2))⁻¹ :=
            inv_anti₀ (by positivity) hle
        _ = σ ^ (-2 : ℝ) * (1 + t ^ 2)⁻¹ := by
            rw [mul_inv, show (σ ^ 2)⁻¹ = σ ^ (-2 : ℝ) by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hσ.le,
                Real.rpow_natCast]]
        _ ≤ max 1 (σ ^ (-2 : ℝ)) * (1 + t ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  exact (integrable_inv_one_add_sq.const_mul (max 1 (σ ^ (-2 : ℝ)))).mono'
    (by fun_prop) (Eventually.of_forall hbound)

/-- Continuity of `t ↦ Complex.upperIncompleteGamma ((σ : ℂ) + t * I) x` along vertical
contours for `0 < x`. -/
theorem continuous_upperIncompleteGamma_vertical {σ x : ℝ} (hx : 0 < x) :
    Continuous (fun t : ℝ ↦ Complex.upperIncompleteGamma ((σ : ℂ) + t * Complex.I) x) := by
  have heq : (fun t : ℝ ↦ Complex.upperIncompleteGamma ((σ : ℂ) + t * Complex.I) x) =
      fun t : ℝ ↦ ∫ u in Set.Ioi x,
        (u : ℂ) ^ ((σ : ℂ) + t * Complex.I - 1) * Complex.exp (-(u : ℂ)) := by
    ext t
    exact Complex.upperIncompleteGamma_eq_integral hx.le (Or.inr hx)
  rw [heq]
  refine MeasureTheory.continuous_of_dominated
    (bound := fun u : ℝ ↦ u ^ (σ - 1) * Real.exp (-u)) ?_ ?_
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := σ) zero_lt_one hx |>.congr_fun
      (fun u _ ↦ by simp) measurableSet_Ioi) ?_
  · intro t
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_of_forall_continuousAt fun u (hu : x < u) ↦
        (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2
          (hx.trans hu))).comp Complex.continuous_ofReal.continuousAt
    · exact (Complex.continuous_exp.comp (by fun_prop)).continuousOn
  · intro t
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : x < u)
    have hu0 : 0 < u := hx.trans hu
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.norm_exp]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      Complex.one_re, Complex.neg_re]
    exact le_rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : x < u)
    have hu0 : 0 < u := hx.trans hu
    refine continuous_iff_continuousAt.2 fun t ↦ ContinuousAt.mul ?_ continuousAt_const
    exact ContinuousAt.cpow continuousAt_const (by fun_prop) (Or.inl (by simpa using hu0))

/-- Closed-form Mellin transform of the survival tail `shiftedExpTail γ` for `0 < γ` and
`0 < w.re`:
$$\mathcal{M}[\mathrm{shiftedExpTail}(\gamma)](w) = w^{-1} e^{1/\gamma} \gamma^w
\Gamma(w + 1, 1/\gamma).$$ -/
theorem mellin_shiftedExpTail_eq {γ : ℝ} (hγ : 0 < γ) {w : ℂ} (hw : 0 < w.re) :
    mellin (fun u : ℝ ↦ (shiftedExpTail γ u : ℂ)) w =
      w⁻¹ * (Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ w *
        Complex.upperIncompleteGamma (w + 1) (γ⁻¹) := by
  have hmc := mellinConvergent_shiftedExpTail hγ hw
  have hint_full : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ (w - 1) • (shiftedExpTail γ u : ℂ)) (Set.Ioi 0) := by
    simpa [MellinConvergent] using hmc
  have hint_ioc : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ (w - 1) • (shiftedExpTail γ u : ℂ)) (Set.Ioc 0 1) :=
    hint_full.mono_set Set.Ioc_subset_Ioi_self
  have hint_ioi : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ (w - 1) • (shiftedExpTail γ u : ℂ)) (Set.Ioi 1) :=
    hint_full.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hioc_eq :
      ∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (w - 1) • (shiftedExpTail γ u : ℂ) = w⁻¹ := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    have hcongr :
        ∫ u in Set.Ioo (0 : ℝ) 1, (u : ℂ) ^ (w - 1) • (shiftedExpTail γ u : ℂ) =
          ∫ u in Set.Ioo (0 : ℝ) 1, (u : ℂ) ^ (w - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨_, hu1⟩ ↦ ?_
      rw [shiftedExpTail_def, ite_eq_right (not_le.mpr hu1), Complex.ofReal_one,
        smul_eq_mul, mul_one]
    rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hint_iv : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (w - 1)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine hint_ioc.congr_fun (fun u ⟨_, hu1⟩ ↦ ?_) measurableSet_Ioc
      rcases hu1.eq_or_lt with rfl | hu1_lt
      · simp [shiftedExpTail_def]
      · simp [shiftedExpTail_def, not_le.mpr hu1_lt]
    have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ w / w) ((u : ℂ) ^ (w - 1)) u := fun u ⟨hu0, _⟩ ↦ by
      have hd : HasDerivAt (fun z : ℂ ↦ z ^ w) (w * (u : ℂ) ^ (w - 1) * 1) (u : ℂ) :=
        (hasDerivAt_id (u : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.2 hu0)
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ w) (w * (u : ℂ) ^ (w - 1)) u := by
        convert hd.comp_ofReal using 1
        rw [mul_one]
      convert h1.div_const w using 1
      field_simp [hw0]
    have htend0 : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ w / w) (𝓝[>] 0) (𝓝 0) := by
      rw [← zero_div w]
      refine Tendsto.div_const ?_ w
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun x : ℝ ↦ ‖(x : ℂ) ^ w‖) =ᶠ[𝓝[>] 0] fun x : ℝ ↦ x ^ w.re := by
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact Complex.norm_cpow_eq_rpow_re_of_pos hx w
      refine (tendsto_congr' hnorm).mpr ?_
      have hcont : Tendsto (fun x : ℝ ↦ x ^ w.re) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ w.re)) :=
        (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ w.re)).continuousAt.tendsto
      rw [Real.zero_rpow (by linarith : w.re ≠ 0)] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    have hcont1 : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ w / w) 1 := by
      refine ContinuousAt.div_const ?_ w
      exact (continuousAt_cpow_const
        (Complex.ofReal_mem_slitPlane.2 zero_lt_one)).comp Complex.continuous_ofReal.continuousAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
      hderiv hint_iv htend0 hcont1.continuousWithinAt
    simp only [Complex.ofReal_one, Complex.one_cpow, one_div, sub_zero] at hftc
    exact hftc
  have hioi_eq :
      ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (w - 1) • (shiftedExpTail γ u : ℂ) =
        (Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ w * Complex.upperIncompleteGamma w (γ⁻¹) := by
    have hcongr :
        ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (w - 1) • (shiftedExpTail γ u : ℂ) =
          (Real.exp (γ⁻¹) : ℂ) *
            ∫ u in Set.Ioi (1 : ℝ),
              (u : ℂ) ^ (w - 1) * Complex.exp (-(((γ⁻¹ : ℝ) : ℂ) * (u : ℂ))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
      rw [smul_eq_mul, shiftedExpTail_def, ite_eq_left hu.le, Complex.ofReal_exp,
        Complex.ofReal_neg, Complex.ofReal_div]
      push_cast
      have hexp : Complex.exp (-(((u : ℂ) - 1) / (γ : ℂ))) =
          Complex.exp ((γ : ℂ)⁻¹) * Complex.exp (-((γ : ℂ)⁻¹ * (u : ℂ))) := by
        rw [← Complex.exp_add]
        congr 1
        field_simp [Complex.ofReal_ne_zero.mpr hγ.ne']
        ring
      rw [hexp]
      ring
    rw [hcongr, integral_Ioi_cpow_mul_exp_neg_mul w (inv_pos.mpr hγ) one_pos, mul_one,
      inv_cpow_neg_eq_cpow hγ w, mul_assoc]
  rw [mellin, ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_ioc hint_ioi,
    hioc_eq, hioi_eq]
  have hrec := Complex.upperIncompleteGamma_add_one_of_pos_right w (inv_pos.mpr hγ)
  have hcancel :
      (Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ w *
        (((γ⁻¹ : ℝ) : ℂ) ^ w * Complex.exp (-((γ⁻¹ : ℝ) : ℂ))) = 1 := by
    have hpow1 : (γ : ℂ) ^ w * ((γ⁻¹ : ℝ) : ℂ) ^ w = 1 := by
      rw [← Complex.mul_cpow_ofReal_nonneg hγ.le (inv_pos.mpr hγ).le w, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hγ.ne', Complex.ofReal_one, Complex.one_cpow]
    have hexp1 : (Real.exp (γ⁻¹) : ℂ) * Complex.exp (-((γ⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_exp, Complex.ofReal_inv, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero]
    calc
      (Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ w *
          (((γ⁻¹ : ℝ) : ℂ) ^ w * Complex.exp (-((γ⁻¹ : ℝ) : ℂ)))
          = ((Real.exp (γ⁻¹) : ℂ) * Complex.exp (-((γ⁻¹ : ℝ) : ℂ))) *
              ((γ : ℂ) ^ w * ((γ⁻¹ : ℝ) : ℂ) ^ w) := by ring
      _ = 1 := by rw [hexp1, hpow1, mul_one]
  calc
    w⁻¹ + (Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ w * Complex.upperIncompleteGamma w (γ⁻¹)
        = w⁻¹ * (1 + (Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ w *
            (w * Complex.upperIncompleteGamma w (γ⁻¹))) := by
          field_simp [hw0]
    _ = w⁻¹ * (1 + (Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ w *
            (Complex.upperIncompleteGamma (w + 1) (γ⁻¹) -
              ((γ⁻¹ : ℝ) : ℂ) ^ w * Complex.exp (-((γ⁻¹ : ℝ) : ℂ)))) := by
          rw [eq_sub_of_add_eq hrec.symm]
    _ = w⁻¹ * (Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ w *
          Complex.upperIncompleteGamma (w + 1) (γ⁻¹) := by
          calc
            w⁻¹ * (1 + (Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ w *
                (Complex.upperIncompleteGamma (w + 1) (γ⁻¹) -
                  ((γ⁻¹ : ℝ) : ℂ) ^ w * Complex.exp (-((γ⁻¹ : ℝ) : ℂ))))
                = w⁻¹ * (Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ w *
                    Complex.upperIncompleteGamma (w + 1) (γ⁻¹) +
                  w⁻¹ * (1 - (Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ w *
                    (((γ⁻¹ : ℝ) : ℂ) ^ w * Complex.exp (-((γ⁻¹ : ℝ) : ℂ)))) := by ring
            _ = w⁻¹ * (Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ w *
                  Complex.upperIncompleteGamma (w + 1) (γ⁻¹) := by
                  rw [hcancel, sub_self, mul_zero, add_zero]

/-- Vertical-line integrability of `mellin (shiftedExpTail γ)` along $\mathrm{Re}(s) = \sigma$
for any `0 < γ` and `0 < σ`. -/
theorem verticalIntegrable_mellin_shiftedExpTail {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) :
    Complex.VerticalIntegrable (mellin (fun u : ℝ ↦ (shiftedExpTail γ u : ℂ))) σ := by
  rw [Complex.VerticalIntegrable]
  obtain ⟨C, hC0, hC⟩ := norm_upperIncompleteGamma_inv_le (σ := σ + 1) (x := γ⁻¹)
    (by linarith) (inv_pos.mpr hγ)
  have heq : (fun t : ℝ ↦ mellin (fun u : ℝ ↦ (shiftedExpTail γ u : ℂ)) ((σ : ℂ) + t * Complex.I)) =
      fun t : ℝ ↦ ((σ : ℂ) + t * Complex.I)⁻¹ * (Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ (σ : ℂ) *
        (γ : ℂ) ^ (t * Complex.I) *
        Complex.upperIncompleteGamma (((σ + 1 : ℝ) : ℂ) + t * Complex.I) (γ⁻¹) := by
    ext t
    rw [mellin_shiftedExpTail_eq hγ (by simp [hσ]),
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hγ.ne')]
    have hadd1 : ((σ : ℂ) + t * Complex.I + 1) = ((σ + 1 : ℝ) : ℂ) + t * Complex.I := by
      push_cast; ring
    rw [hadd1]
    ring
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ mellin (fun u : ℝ ↦ (shiftedExpTail γ u : ℂ)) ((σ : ℂ) + t * Complex.I))
      volume := by
    rw [heq]
    refine Continuous.aestronglyMeasurable ?_
    have hcont_inv : Continuous fun t : ℝ ↦ ((σ : ℂ) + t * Complex.I)⁻¹ := by
      refine continuous_iff_continuousAt.mpr fun t ↦ (continuousAt_inv₀ ?_).comp (by fun_prop)
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hcont_it : Continuous fun t : ℝ ↦ (γ : ℂ) ^ (t * Complex.I) :=
      Continuous.cpow continuous_const (by fun_prop) (fun t ↦ Or.inl (by simp [hγ]))
    exact (((hcont_inv.mul continuous_const).mul continuous_const).mul hcont_it).mul
      (continuous_upperIncompleteGamma_vertical (inv_pos.mpr hγ))
  refine ((verticalIntegrable_inv_sq_sum hσ).const_mul
      (Real.exp (γ⁻¹) * γ ^ σ * C)).mono' hmeas ?_
  filter_upwards with t
  rw [congrFun heq t]
  have hnorm_inv :
      ‖((σ : ℂ) + t * Complex.I)⁻¹‖ * ‖((σ + 1 : ℝ) : ℂ) + t * Complex.I‖⁻¹ ≤
        (σ ^ 2 + t ^ 2)⁻¹ := by
    have hsq1 : σ ^ 2 + t ^ 2 = ‖(σ : ℂ) + t * Complex.I‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring
    have hsq2 : σ ^ 2 + t ^ 2 ≤ ‖((σ + 1 : ℝ) : ℂ) + t * Complex.I‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      nlinarith
    have hle_norm : ‖(σ : ℂ) + t * Complex.I‖ ≤ ‖((σ + 1 : ℝ) : ℂ) + t * Complex.I‖ := by
      nlinarith [norm_nonneg ((σ : ℂ) + t * Complex.I),
        norm_nonneg (((σ + 1 : ℝ) : ℂ) + t * Complex.I), hsq1, hsq2]
    have hpos1 : 0 < ‖(σ : ℂ) + t * Complex.I‖ := by
      rw [norm_pos_iff]
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hinv_le :
        ‖((σ + 1 : ℝ) : ℂ) + t * Complex.I‖⁻¹ ≤ ‖(σ : ℂ) + t * Complex.I‖⁻¹ :=
      inv_anti₀ hpos1 hle_norm
    calc
      ‖((σ : ℂ) + t * Complex.I)⁻¹‖ * ‖((σ + 1 : ℝ) : ℂ) + t * Complex.I‖⁻¹
          = ‖(σ : ℂ) + t * Complex.I‖⁻¹ * ‖((σ + 1 : ℝ) : ℂ) + t * Complex.I‖⁻¹ := by
            rw [norm_inv]
      _ ≤ ‖(σ : ℂ) + t * Complex.I‖⁻¹ * ‖(σ : ℂ) + t * Complex.I‖⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr (norm_nonneg _))
      _ = (σ ^ 2 + t ^ 2)⁻¹ := by
          rw [← sq (‖(σ : ℂ) + t * Complex.I‖⁻¹), inv_pow, ← hsq1]
  have hnorm_it : ‖(γ : ℂ) ^ (t * Complex.I)‖ = 1 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne'),
      ← Complex.ofReal_log hγ.le, Complex.norm_exp]
    simp
  have hnorm_gam : ‖(γ : ℂ) ^ (σ : ℂ)‖ = γ ^ σ := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hγ (σ : ℂ)
  have hnorm_re :
      ‖((σ : ℂ) + t * Complex.I)⁻¹ * (Real.exp (γ⁻¹) : ℂ) * (γ : ℂ) ^ (σ : ℂ) *
          (γ : ℂ) ^ (t * Complex.I) *
          Complex.upperIncompleteGamma (((σ + 1 : ℝ) : ℂ) + t * Complex.I) (γ⁻¹)‖ ≤
        (Real.exp (γ⁻¹) * γ ^ σ * C) * (σ ^ 2 + t ^ 2)⁻¹ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, hnorm_gam, hnorm_it, mul_one]
    have hg := hC t
    calc
      ‖((σ : ℂ) + t * Complex.I)⁻¹‖ * Real.exp (γ⁻¹) * γ ^ σ *
          ‖Complex.upperIncompleteGamma (((σ + 1 : ℝ) : ℂ) + t * Complex.I) (γ⁻¹)‖
          ≤ ‖((σ : ℂ) + t * Complex.I)⁻¹‖ * Real.exp (γ⁻¹) * γ ^ σ *
              (C * ‖((σ + 1 : ℝ) : ℂ) + t * Complex.I‖⁻¹) := by
            gcongr
      _ = (Real.exp (γ⁻¹) * γ ^ σ * C) *
            (‖((σ : ℂ) + t * Complex.I)⁻¹‖ * ‖((σ + 1 : ℝ) : ℂ) + t * Complex.I‖⁻¹) := by
          ring
      _ ≤ (Real.exp (γ⁻¹) * γ ^ σ * C) * (σ ^ 2 + t ^ 2)⁻¹ := by
          gcongr
  simpa using hnorm_re

end Papers.arxiv_2110_08707
