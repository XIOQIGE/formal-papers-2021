module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caterina Balzotti, Mirko D'Ovidio, Anna
   Chiara Lai, Paola Loreti, "Effects of fractional derivatives in epidemic models",
   arXiv:2107.02877, https://arxiv.org/abs/2107.02877. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02877.CaputoInvariance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Caputo SIS Model: Volterra Fixed-Point Existence, Regularity, and Uniqueness

Picard–Bielecki fixed-point existence, interior shift-difference regularity, absolute continuity on
compact intervals, and Bielecki uniqueness for the mixed-order Caputo SIS Volterra integral system
in Caterina Balzotti, Mirko D'Ovidio, Anna Chiara Lai, and Paola Loreti, *Effects of fractional
derivatives in epidemic models* (`arXiv:2107.02877`, 2021), formalized in Lean with standard
axioms.

## Main declarations

- `exists_volterra_fixedPt_of_lipschitz`: Picard–Bielecki contraction fixed point on `[0, T]`
  inside any closed invariant set `P` for a coupled Riemann–Liouville Volterra system.
- `caputoSISVolterra_shift_bound`, `caputoSISVolterraSolOn_of_continuous`: interior shift
  regularity and absolute continuity of continuous nonnegative Volterra solutions with $S + I > 0$.
- `caputoSISVolterraSolOn_unique`, `caputoSISVolterraSol_unique`: Bielecki uniqueness of
  nonnegative Volterra SIS solutions on $[0, T]$ and $[0, \infty)$.

## Source correspondence

* `fract_SIS_BDLL.tex`:
  - Section `\label{s21}`, `\eqref{soldef}` and Theorem 1:
    `exists_volterra_fixedPt_of_lipschitz`, `caputoSISVolterraSolOn_of_continuous`,
    `caputoSISVolterraSolOn_unique`, `caputoSISVolterraSol_unique`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2107_02877

/-! ### 1. Bielecki Integral Bounds and Clamped Volterra Fixed Points -/

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-(r * u))) (Ioi 0) := by
  have h1 := Real.GammaIntegral_convergent hα
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(r * u)) * (r * u) ^ (α - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ Real.exp (-x) * x ^ (α - 1)) 0 hr).mpr
      (by simpa only [mul_zero] using h1)
  have h3 : IntegrableOn
      (fun u : ℝ ↦ r ^ (1 - α) * (Real.exp (-(r * u)) * (r * u) ^ (α - 1))) (Ioi 0) :=
    h2.const_mul (r ^ (1 - α))
  refine h3.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.mul_rpow hr.le (mem_Ioi.mp hu).le]
  have hc : r ^ (1 - α) * r ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hr, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
  calc r ^ (1 - α) * (Real.exp (-(r * u)) * (r ^ (α - 1) * u ^ (α - 1)))
      = (r ^ (1 - α) * r ^ (α - 1)) * (u ^ (α - 1) * Real.exp (-(r * u))) := by ring
    _ = u ^ (α - 1) * Real.exp (-(r * u)) := by rw [hc, one_mul]

private lemma riemannLiouvilleIntegral_exp_le {α r t : ℝ}
    (hα : 0 < α) (hr : 0 < r) (ht : 0 ≤ t) :
    riemannLiouvilleIntegral α 0 (fun s ↦ Real.exp (r * s)) t ≤ r ^ (-α) * Real.exp (r * t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [riemannLiouvilleIntegral_same]; positivity
  · have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hshift : ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (r * s) =
        Real.exp (r * t) * ∫ u in Ioo 0 t, u ^ (α - 1) * Real.exp (-(r * u)) := by
      rw [← integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht_pos.le, ← intervalIntegral.integral_of_le ht_pos.le]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (r * (t - u))) t (a := 0) (b := t)
      simp only [sub_self, sub_zero] at hcomp
      have h1 : (∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * Real.exp (r * s)) =
          ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * Real.exp (r * (t - (t - s))) :=
        intervalIntegral.integral_congr fun s _ ↦ by rw [sub_sub_cancel]
      rw [h1, hcomp]
      exact intervalIntegral.integral_congr fun u _ ↦ by
        rw [show r * (t - u) = r * t + -(r * u) by ring, Real.exp_add]; ring
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-(r * u)) := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun u hu ↦
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _) (Real.exp_pos _).le
    have hmono := setIntegral_mono_set (integrableOn_rpow_mul_exp_neg_mul_Ioi hα hr) hnn
      (show Ioo 0 t ≤ᵐ[volume] Ioi 0 from
        Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioi_self hx)
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hα hr] at hmono
    have hpull : riemannLiouvilleIntegral α 0 (fun s ↦ Real.exp (r * s)) t =
        (Real.Gamma α)⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (r * s) := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [smul_eq_mul]; ring
    rw [hpull, hshift]
    calc (Real.Gamma α)⁻¹ * (Real.exp (r * t) * ∫ u in Ioo 0 t, u ^ (α - 1) * Real.exp (-(r * u)))
        ≤ (Real.Gamma α)⁻¹ * (Real.exp (r * t) * ((1 / r) ^ α * Real.Gamma α)) := by gcongr
      _ = r ^ (-α) * Real.exp (r * t) := by
          rw [one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]; field_simp [hG.ne']

private lemma exists_bielecki_rate {α₁ α₂ L : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hL : 0 ≤ L) :
    ∃ r ≥ (1 : ℝ), L * (r ^ (-α₁) + r ^ (-α₂)) ≤ 1 / 2 := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · exact ⟨1, le_rfl, by norm_num⟩
  · have hev1 :=
      (tendsto_rpow_neg_atTop hα₁).eventually (gt_mem_nhds (by positivity : 0 < 1 / (4 * L)))
    have hev2 :=
      (tendsto_rpow_neg_atTop hα₂).eventually (gt_mem_nhds (by positivity : 0 < 1 / (4 * L)))
    obtain ⟨r, hr1, hrα₁, hrα₂⟩ := ((eventually_ge_atTop (1 : ℝ)).and (hev1.and hev2)).exists
    have hhalf : 1 / (4 * L) + 1 / (4 * L) = 1 / (2 * L) := by field_simp [hL_pos.ne']; ring
    have hsum : r ^ (-α₁) + r ^ (-α₂) ≤ 1 / (2 * L) := by linarith
    exact ⟨r, hr1, (mul_le_mul_of_nonneg_left hsum hL_pos.le).trans_eq (by field_simp [hL_pos.ne'])⟩

private noncomputable def volterraStep (α₁ α₂ S₀ I₀ : ℝ) (F : ℝ × ℝ → ℝ)
    (x y : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun t ↦ S₀ + riemannLiouvilleIntegral α₁ 0 (fun s ↦ F (x s, y s)) t,
   fun t ↦ I₀ - riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (x s, y s)) t)

private lemma volterraStep_continuousOn {α₁ α₂ S₀ I₀ T : ℝ} {F : ℝ × ℝ → ℝ}
    {x y : ℝ → ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hT : 0 ≤ T) (hF : Continuous F)
    (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)) :
    ContinuousOn (volterraStep α₁ α₂ S₀ I₀ F x y).1 (Icc 0 T) ∧
      ContinuousOn (volterraStep α₁ α₂ S₀ I₀ F x y).2 (Icc 0 T) :=
  ⟨continuousOn_const.add
      (continuousOn_riemannLiouvilleIntegral hα₁ hT (hF.comp_continuousOn (hx.prodMk hy))),
    continuousOn_const.sub
      (continuousOn_riemannLiouvilleIntegral hα₂ hT (hF.comp_continuousOn (hx.prodMk hy)))⟩

private lemma abs_riemannLiouvilleIntegral_sub_le {α t L C r : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hα : 0 < α) (ht : 0 ≤ t) (hL : 0 ≤ L) (hC : 0 ≤ C) (hr : 0 < r)
    (hf₁ : ContinuousOn f₁ (Icc 0 t)) (hf₂ : ContinuousOn f₂ (Icc 0 t))
    (hbound : ∀ s ∈ Ioo 0 t, |f₁ s - f₂ s| ≤ L * C * Real.exp (r * s)) :
    |riemannLiouvilleIntegral α 0 f₁ t - riemannLiouvilleIntegral α 0 f₂ t| ≤
      L * (r ^ (-α) * C * Real.exp (r * t)) := by
  rw [← riemannLiouvilleIntegral_sub (ContinuousOn.riemannLiouvilleIntegrable hα hf₁)
    (ContinuousOn.riemannLiouvilleIntegrable hα hf₂), riemannLiouvilleIntegral_def]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hint_exp : IntegrableOn
      (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * ((L * C) * Real.exp (r * s))) (Ioo 0 t) :=
    riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hα
      (continuousOn_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn))
  have hnorm : |∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) • (f₁ s - f₂ s)| ≤
      ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * ((L * C) * Real.exp (r * s)) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint_exp ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hc : 0 ≤ (t - s) ^ (α - 1) / Real.Gamma α :=
      div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hbound s hs) hc
  have hrhs : (∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) *
        ((L * C) * Real.exp (r * s))) =
      (L * C) * riemannLiouvilleIntegral α 0 (fun s ↦ Real.exp (r * s)) t := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [smul_eq_mul]; ring
  calc |∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) • (f₁ s - f₂ s)|
      ≤ (L * C) * riemannLiouvilleIntegral α 0 (fun s ↦ Real.exp (r * s)) t := hnorm.trans_eq hrhs
    _ ≤ (L * C) * (r ^ (-α) * Real.exp (r * t)) :=
        mul_le_mul_of_nonneg_left (riemannLiouvilleIntegral_exp_le hα hr ht) (mul_nonneg hL hC)
    _ = L * (r ^ (-α) * C * Real.exp (r * t)) := by ring

private lemma volterraStep_sub_bound {α₁ α₂ S₀ I₀ T L C r : ℝ} {F : ℝ × ℝ → ℝ}
    {x₁ y₁ x₂ y₂ : ℝ → ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hL : 0 ≤ L) (hC : 0 ≤ C) (hr : 0 < r)
    (hF₁ : ContinuousOn (fun s ↦ F (x₁ s, y₁ s)) (Icc 0 T))
    (hF₂ : ContinuousOn (fun s ↦ F (x₂ s, y₂ s)) (Icc 0 T))
    (hFlip : ∀ s ∈ Icc 0 T, |F (x₁ s, y₁ s) - F (x₂ s, y₂ s)| ≤ L * (|x₁ s - x₂ s| + |y₁ s - y₂ s|))
    (hprev : ∀ t ∈ Icc 0 T, |x₁ t - x₂ t| + |y₁ t - y₂ t| ≤ C * Real.exp (r * t)) :
    ∀ t ∈ Icc 0 T,
      |(volterraStep α₁ α₂ S₀ I₀ F x₁ y₁).1 t - (volterraStep α₁ α₂ S₀ I₀ F x₂ y₂).1 t| +
          |(volterraStep α₁ α₂ S₀ I₀ F x₁ y₁).2 t - (volterraStep α₁ α₂ S₀ I₀ F x₂ y₂).2 t| ≤
        (L * (r ^ (-α₁) + r ^ (-α₂))) * C * Real.exp (r * t) := by
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hbd : ∀ s ∈ Ioo 0 t, |F (x₁ s, y₁ s) - F (x₂ s, y₂ s)| ≤ L * C * Real.exp (r * s) :=
    fun s hs ↦ (hFlip s (hsub (Ioo_subset_Icc_self hs))).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hprev s (hsub (Ioo_subset_Icc_self hs))) hL)
  have h1 := abs_riemannLiouvilleIntegral_sub_le hα₁ ht.1 hL hC hr
    (hF₁.mono hsub) (hF₂.mono hsub) hbd
  have h2 := abs_riemannLiouvilleIntegral_sub_le hα₂ ht.1 hL hC hr
    (hF₁.mono hsub) (hF₂.mono hsub) hbd
  have heq1 : |(volterraStep α₁ α₂ S₀ I₀ F x₁ y₁).1 t - (volterraStep α₁ α₂ S₀ I₀ F x₂ y₂).1 t| =
      |riemannLiouvilleIntegral α₁ 0 (fun s ↦ F (x₁ s, y₁ s)) t -
        riemannLiouvilleIntegral α₁ 0 (fun s ↦ F (x₂ s, y₂ s)) t| := by
    simp only [volterraStep]; ring_nf
  have heq2 : |(volterraStep α₁ α₂ S₀ I₀ F x₁ y₁).2 t - (volterraStep α₁ α₂ S₀ I₀ F x₂ y₂).2 t| =
      |riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (x₁ s, y₁ s)) t -
        riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (x₂ s, y₂ s)) t| := by
    simp only [volterraStep]
    rw [show (I₀ - riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (x₁ s, y₁ s)) t) -
        (I₀ - riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (x₂ s, y₂ s)) t) =
        -(riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (x₁ s, y₁ s)) t -
          riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (x₂ s, y₂ s)) t) by ring, abs_neg]
  rw [heq1, heq2]; linarith

private lemma volterra_unique_of_lipschitzOn {α₁ α₂ S₀ I₀ T L : ℝ} {F : ℝ × ℝ → ℝ}
    {x₁ y₁ x₂ y₂ : ℝ → ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hcx₁ : ContinuousOn x₁ (Icc 0 T)) (hcy₁ : ContinuousOn y₁ (Icc 0 T))
    (hcx₂ : ContinuousOn x₂ (Icc 0 T)) (hcy₂ : ContinuousOn y₂ (Icc 0 T))
    (hF₁ : ContinuousOn (fun s ↦ F (x₁ s, y₁ s)) (Icc 0 T))
    (hF₂ : ContinuousOn (fun s ↦ F (x₂ s, y₂ s)) (Icc 0 T))
    (hFlip : ∀ s ∈ Icc 0 T, |F (x₁ s, y₁ s) - F (x₂ s, y₂ s)| ≤ L * (|x₁ s - x₂ s| + |y₁ s - y₂ s|))
    (hsol₁ : ∀ t ∈ Icc 0 T,
      x₁ t = (volterraStep α₁ α₂ S₀ I₀ F x₁ y₁).1 t ∧
      y₁ t = (volterraStep α₁ α₂ S₀ I₀ F x₁ y₁).2 t)
    (hsol₂ : ∀ t ∈ Icc 0 T,
      x₂ t = (volterraStep α₁ α₂ S₀ I₀ F x₂ y₂).1 t ∧
      y₂ t = (volterraStep α₁ α₂ S₀ I₀ F x₂ y₂).2 t) :
    EqOn x₁ x₂ (Icc 0 T) ∧ EqOn y₁ y₂ (Icc 0 T) := by
  obtain ⟨r, hr1, hcontr⟩ := exists_bielecki_rate hα₁ hα₂ hL
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  obtain ⟨M, hM_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hcx₁.sub hcx₂).abs.add (hcy₁.sub hcy₂).abs)
  have hM : ∀ t ∈ Icc 0 T, |x₁ t - x₂ t| + |y₁ t - y₂ t| ≤ M := fun t ht ↦ by
    have hnn : 0 ≤ |x₁ t - x₂ t| + |y₁ t - y₂ t| := by positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hM_raw t ht
  have hM_nn : 0 ≤ M :=
    (by positivity : 0 ≤ |x₁ 0 - x₂ 0| + |y₁ 0 - y₂ 0|).trans (hM 0 ⟨le_rfl, hT⟩)
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      |x₁ t - x₂ t| + |y₁ t - y₂ t| ≤ (1 / 2 : ℝ) ^ n * M * Real.exp (r * t) := by
    intro n; induction n with
    | zero =>
      intro t ht
      simpa using (hM t ht).trans
        (le_mul_of_one_le_right hM_nn (Real.one_le_exp (mul_nonneg hr_pos.le ht.1)))
    | succ n ih =>
      intro t ht
      have hC_nn : 0 ≤ (1 / 2 : ℝ) ^ n * M := mul_nonneg (pow_nonneg (by norm_num) n) hM_nn
      have hstep := volterraStep_sub_bound (S₀ := S₀) (I₀ := I₀) hα₁ hα₂ hL hC_nn hr_pos
        hF₁ hF₂ hFlip (fun s hs ↦ by simpa [mul_assoc] using ih s hs) t ht
      rw [(hsol₁ t ht).1, (hsol₁ t ht).2, (hsol₂ t ht).1, (hsol₂ t ht).2]
      refine (hstep.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcontr hC_nn) (Real.exp_pos _).le)).trans_eq ?_
      rw [pow_succ']; ring
  have hzero : ∀ t ∈ Icc 0 T, |x₁ t - x₂ t| + |y₁ t - y₂ t| ≤ 0 := fun t ht ↦ by
    have hp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact ge_of_tendsto (by simpa using (hp.mul_const M).mul_const (Real.exp (r * t)))
      (Eventually.of_forall fun n ↦ hiter n t ht)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hle := hzero t ht; have hy := abs_nonneg (y₁ t - y₂ t)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
  · have hle := hzero t ht; have hx := abs_nonneg (x₁ t - x₂ t)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))

private noncomputable def picardSeq (α₁ α₂ S₀ I₀ : ℝ) (F : ℝ × ℝ → ℝ) :
    ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun _ ↦ S₀, fun _ ↦ I₀)
  | n + 1 => volterraStep α₁ α₂ S₀ I₀ F (picardSeq α₁ α₂ S₀ I₀ F n).1
      (picardSeq α₁ α₂ S₀ I₀ F n).2

private lemma riemannLiouvilleIntegral_eq_of_tendstoUniformlyOn {α T L : ℝ} {F : ℝ × ℝ → ℝ}
    {xSeq ySeq : ℕ → ℝ → ℝ} {S I : ℝ → ℝ} (hα : 0 < α) (hL : 0 ≤ L) (hF_cont : Continuous F)
    (hS_cont : ContinuousOn S (Icc 0 T)) (hI_cont : ContinuousOn I (Icc 0 T))
    (hx_cont : ∀ n, ContinuousOn (xSeq n) (Icc 0 T))
    (hy_cont : ∀ n, ContinuousOn (ySeq n) (Icc 0 T))
    (hS_unif : TendstoUniformlyOn xSeq S atTop (Icc 0 T))
    (hI_unif : TendstoUniformlyOn ySeq I atTop (Icc 0 T))
    (hF_lip : ∀ p q : ℝ × ℝ, |F p - F q| ≤ L * (|p.1 - q.1| + |p.2 - q.2|))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun N : ℕ ↦ riemannLiouvilleIntegral α 0 (fun s ↦ F (xSeq N s, ySeq N s)) t)
      atTop (𝓝 (riemannLiouvilleIntegral α 0 (fun s ↦ F (S s, I s)) t)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  let δ : ℝ := ε / (2 * (L + 1) * (T ^ α / Real.Gamma (α + 1) + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hS_unif δ hδ_pos)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hI_unif δ hδ_pos)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hint1 : RiemannLiouvilleIntegrable α 0 (fun s ↦ F (xSeq N s, ySeq N s)) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα
      ((hF_cont.comp_continuousOn ((hx_cont N).prodMk (hy_cont N))).mono
        (Icc_subset_Icc_right ht.2))
  have hint2 : RiemannLiouvilleIntegrable α 0 (fun s ↦ F (S s, I s)) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα
      ((hF_cont.comp_continuousOn (hS_cont.prodMk hI_cont)).mono (Icc_subset_Icc_right ht.2))
  rw [Real.dist_eq, ← riemannLiouvilleIntegral_sub hint1 hint2, ← Real.norm_eq_abs]
  have hbound : ∀ s ∈ Ioo 0 t,
      ‖((fun r ↦ F (xSeq N r, ySeq N r)) - fun r ↦ F (S r, I r)) s‖ ≤ L * (2 * δ) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hds : |xSeq N s - S s| < δ := by
      rw [abs_sub_comm]; simpa [Real.dist_eq] using hN₁ N (le_trans (le_max_left _ _) hN) s hsT
    have hdi : |ySeq N s - I s| < δ := by
      rw [abs_sub_comm]; simpa [Real.dist_eq] using hN₂ N (le_trans (le_max_right _ _) hN) s hsT
    rw [Pi.sub_apply, Real.norm_eq_abs]
    calc |F (xSeq N s, ySeq N s) - F (S s, I s)|
        ≤ L * (|xSeq N s - S s| + |ySeq N s - I s|) := hF_lip _ _
      _ ≤ L * (δ + δ) := mul_le_mul_of_nonneg_left (add_le_add hds.le hdi.le) hL
      _ = L * (2 * δ) := by ring
  have hrl : ‖riemannLiouvilleIntegral α 0
      ((fun r ↦ F (xSeq N r, ySeq N r)) - fun r ↦ F (S r, I r)) t‖ ≤
      L * (2 * δ) * T ^ α / Real.Gamma (α + 1) := by
    refine (norm_riemannLiouvilleIntegral_le hα ht.1 hbound).trans ?_
    rw [sub_zero]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.1 ht.2 hα.le) (mul_nonneg hL (by positivity))) hG.le
  have hT_nn : 0 ≤ T ^ α / Real.Gamma (α + 1) := div_nonneg (Real.rpow_nonneg hT _) hG.le
  have h1 : L * (2 * δ) * T ^ α / Real.Gamma (α + 1) <
      (L + 1) * (2 * δ) * (T ^ α / Real.Gamma (α + 1) + 1) := by
    rw [mul_div_assoc]
    have hmul : L * (2 * δ) < (L + 1) * (2 * δ) := by nlinarith
    have hle1 : L * (2 * δ) * (T ^ α / Real.Gamma (α + 1)) ≤
        L * (2 * δ) * (T ^ α / Real.Gamma (α + 1) + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    have hlt2 : L * (2 * δ) * (T ^ α / Real.Gamma (α + 1) + 1) <
        (L + 1) * (2 * δ) * (T ^ α / Real.Gamma (α + 1) + 1) :=
      mul_lt_mul_of_pos_right hmul (by positivity)
    exact hle1.trans_lt hlt2
  have hden : 2 * (L + 1) * (T ^ α / Real.Gamma (α + 1) + 1) ≠ 0 := by positivity
  have h2 : (L + 1) * (2 * δ) * (T ^ α / Real.Gamma (α + 1) + 1) = ε := by
    calc (L + 1) * (2 * (ε / (2 * (L + 1) * (T ^ α / Real.Gamma (α + 1) + 1)))) *
          (T ^ α / Real.Gamma (α + 1) + 1)
        = ε * ((2 * (L + 1) * (T ^ α / Real.Gamma (α + 1) + 1)) /
            (2 * (L + 1) * (T ^ α / Real.Gamma (α + 1) + 1))) := by ring
      _ = ε := by rw [div_self hden, mul_one]
  linarith

/-- Banach/Picard–Bielecki fixed-point existence on `[0, T]` inside a closed invariant set `P`
for a coupled Riemann–Liouville Volterra system with globally Lipschitz nonlinearity `F`. -/
theorem exists_volterra_fixedPt_of_lipschitz {α₁ α₂ S₀ I₀ T L : ℝ} {F : ℝ × ℝ → ℝ}
    {P : Set (ℝ × ℝ)} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hT : 0 ≤ T) (hF_cont : Continuous F)
    (hL : 0 ≤ L) (hF_lip : ∀ p q : ℝ × ℝ, |F p - F q| ≤ L * (|p.1 - q.1| + |p.2 - q.2|))
    (hP_closed : IsClosed P) (hP0 : (S₀, I₀) ∈ P)
    (hP_step : ∀ x y : ℝ → ℝ, ContinuousOn x (Icc 0 T) → ContinuousOn y (Icc 0 T) →
      (∀ t ∈ Icc 0 T, (x t, y t) ∈ P) →
      ∀ t ∈ Icc 0 T,
        (S₀ + riemannLiouvilleIntegral α₁ 0 (fun s ↦ F (x s, y s)) t,
         I₀ - riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (x s, y s)) t) ∈ P) :
    ∃ S I : ℝ → ℝ,
      ContinuousOn S (Icc 0 T) ∧ ContinuousOn I (Icc 0 T) ∧ S 0 = S₀ ∧ I 0 = I₀ ∧
      (∀ t ∈ Icc 0 T, (S t, I t) ∈ P) ∧
      ∀ t ∈ Icc 0 T,
        S t = S₀ + riemannLiouvilleIntegral α₁ 0 (fun s ↦ F (S s, I s)) t ∧
        I t = I₀ - riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (S s, I s)) t := by
  let z := picardSeq α₁ α₂ S₀ I₀ F
  have hz_cont : ∀ n, ContinuousOn (z n).1 (Icc 0 T) ∧ ContinuousOn (z n).2 (Icc 0 T) := by
    intro n; induction n with
    | zero => exact ⟨continuousOn_const, continuousOn_const⟩
    | succ n ih => exact volterraStep_continuousOn hα₁ hα₂ hT hF_cont ih.1 ih.2
  have hz_in : ∀ n, ∀ t ∈ Icc 0 T, ((z n).1 t, (z n).2 t) ∈ P := by
    intro n; induction n with
    | zero => intro t _; exact hP0
    | succ n ih => exact hP_step (z n).1 (z n).2 (hz_cont n).1 (hz_cont n).2 ih
  obtain ⟨r, hr1, hcontr⟩ := exists_bielecki_rate hα₁ hα₂ hL
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  let M₀ : ℝ := |F (S₀, I₀)| * (T ^ α₁ / Real.Gamma (α₁ + 1) + T ^ α₂ / Real.Gamma (α₂ + 1))
  have hM₀_nn : 0 ≤ M₀ := by
    have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < α₁ + 1)
    have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < α₂ + 1)
    positivity
  have hbase : ∀ {α t : ℝ}, 0 < α → t ∈ Icc 0 T →
      |riemannLiouvilleIntegral α 0 (fun _ ↦ F (S₀, I₀)) t| ≤
        |F (S₀, I₀)| * T ^ α / Real.Gamma (α + 1) := fun {α t} hα ht ↦ by
    have hbd := norm_riemannLiouvilleIntegral_le (E := ℝ) hα ht.1
      (f := fun _ ↦ F (S₀, I₀)) (M := |F (S₀, I₀)|) fun _ _ ↦ by simp
    rw [Real.norm_eq_abs, sub_zero] at hbd
    exact hbd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.1 ht.2 hα.le) (abs_nonneg _))
      (Real.Gamma_pos_of_pos (by linarith)).le)
  have hz_step : ∀ n t, t ∈ Icc 0 T →
      |(z (n + 1)).1 t - (z n).1 t| + |(z (n + 1)).2 t - (z n).2 t| ≤
        (1 / 2 : ℝ) ^ n * M₀ * Real.exp (r * t) := by
    intro n; induction n with
    | zero =>
      intro t ht
      have h1 : |(z 1).1 t - (z 0).1 t| ≤ |F (S₀, I₀)| * T ^ α₁ / Real.Gamma (α₁ + 1) := by
        simpa [z, picardSeq, volterraStep] using hbase hα₁ ht
      have h2 : |(z 1).2 t - (z 0).2 t| ≤ |F (S₀, I₀)| * T ^ α₂ / Real.Gamma (α₂ + 1) := by
        simpa [z, picardSeq, volterraStep, abs_neg] using hbase hα₂ ht
      have hsum : |(z 1).1 t - (z 0).1 t| + |(z 1).2 t - (z 0).2 t| ≤ M₀ :=
        (add_le_add h1 h2).trans_eq (by dsimp [M₀]; ring)
      simpa using hsum.trans
        (le_mul_of_one_le_right hM₀_nn (Real.one_le_exp (mul_nonneg hr_pos.le ht.1)))
    | succ n ih =>
      intro t ht
      have hC_nn : 0 ≤ (1 / 2 : ℝ) ^ n * M₀ := mul_nonneg (pow_nonneg (by norm_num) n) hM₀_nn
      have hstep := volterraStep_sub_bound (S₀ := S₀) (I₀ := I₀) hα₁ hα₂ hL hC_nn hr_pos
        (hF_cont.comp_continuousOn ((hz_cont (n + 1)).1.prodMk (hz_cont (n + 1)).2))
        (hF_cont.comp_continuousOn ((hz_cont n).1.prodMk (hz_cont n).2))
        (fun s _ ↦ hF_lip _ _) (fun s hs ↦ by simpa [mul_assoc] using ih s hs) t ht
      refine (hstep.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcontr hC_nn) (Real.exp_pos _).le)).trans_eq ?_
      rw [pow_succ']; ring
  let M₁ : ℝ := M₀ * Real.exp (r * T)
  let dx : ℕ → ℝ → ℝ := fun n t ↦ (z (n + 1)).1 t - (z n).1 t
  let dy : ℕ → ℝ → ℝ := fun n t ↦ (z (n + 1)).2 t - (z n).2 t
  let u : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n * M₁
  have hu_sum : Summable u :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right M₁
  have hdx_bd : ∀ n t, t ∈ Icc 0 T → ‖dx n t‖ ≤ u n := fun n t ht ↦ by
    have hexp : Real.exp (r * t) ≤ Real.exp (r * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hr_pos.le)
    have h1 : |dx n t| ≤ (1 / 2 : ℝ) ^ n * M₀ * Real.exp (r * t) := by
      have := hz_step n t ht; have := abs_nonneg ((z (n + 1)).2 t - (z n).2 t); dsimp [dx]; linarith
    rw [Real.norm_eq_abs]
    calc |dx n t| ≤ (1 / 2 : ℝ) ^ n * M₀ * Real.exp (r * t) := h1
      _ ≤ (1 / 2 : ℝ) ^ n * M₀ * Real.exp (r * T) := by gcongr
      _ = u n := by dsimp [u, M₁]; ring
  have hdy_bd : ∀ n t, t ∈ Icc 0 T → ‖dy n t‖ ≤ u n := fun n t ht ↦ by
    have hexp : Real.exp (r * t) ≤ Real.exp (r * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hr_pos.le)
    have h1 : |dy n t| ≤ (1 / 2 : ℝ) ^ n * M₀ * Real.exp (r * t) := by
      have := hz_step n t ht; have := abs_nonneg ((z (n + 1)).1 t - (z n).1 t); dsimp [dy]; linarith
    rw [Real.norm_eq_abs]
    calc |dy n t| ≤ (1 / 2 : ℝ) ^ n * M₀ * Real.exp (r * t) := h1
      _ ≤ (1 / 2 : ℝ) ^ n * M₀ * Real.exp (r * T) := by gcongr
      _ = u n := by dsimp [u, M₁]; ring
  let S : ℝ → ℝ := fun t ↦ S₀ + ∑' n, dx n t
  let I : ℝ → ℝ := fun t ↦ I₀ + ∑' n, dy n t
  have hS_cont : ContinuousOn S (Icc 0 T) := continuousOn_const.add
    (continuousOn_tsum (fun n ↦ (hz_cont (n + 1)).1.sub (hz_cont n).1) hu_sum hdx_bd)
  have hI_cont : ContinuousOn I (Icc 0 T) := continuousOn_const.add
    (continuousOn_tsum (fun n ↦ (hz_cont (n + 1)).2.sub (hz_cont n).2) hu_sum hdy_bd)
  have hcS : TendstoUniformlyOn (fun (_ : ℕ) (_ : ℝ) ↦ S₀) (fun _ ↦ S₀) atTop (Icc 0 T) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ S₀) atTop (𝓝 S₀)).tendstoUniformlyOn_const (Icc 0 T)
  have hcI : TendstoUniformlyOn (fun (_ : ℕ) (_ : ℝ) ↦ I₀) (fun _ ↦ I₀) atTop (Icc 0 T) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ I₀) atTop (𝓝 I₀)).tendstoUniformlyOn_const (Icc 0 T)
  have hS_unif : TendstoUniformlyOn (fun N t ↦ (z N).1 t) S atTop (Icc 0 T) :=
    (hcS.add (tendstoUniformlyOn_tsum_nat hu_sum hdx_bd)).congr (Eventually.of_forall fun N t _ ↦ by
      dsimp [dx]; rw [Finset.sum_range_sub (fun n ↦ (z n).1 t) N]; simp [z, picardSeq])
  have hI_unif : TendstoUniformlyOn (fun N t ↦ (z N).2 t) I atTop (Icc 0 T) :=
    (hcI.add (tendstoUniformlyOn_tsum_nat hu_sum hdy_bd)).congr (Eventually.of_forall fun N t _ ↦ by
      dsimp [dy]; rw [Finset.sum_range_sub (fun n ↦ (z n).2 t) N]; simp [z, picardSeq])
  have hS0 : S 0 = S₀ := by
    have hz0 : ∀ n, (z n).1 0 = S₀ := fun n ↦ by cases n <;> simp [z, picardSeq, volterraStep]
    simp [S, dx, hz0]
  have hI0 : I 0 = I₀ := by
    have hz0 : ∀ n, (z n).2 0 = I₀ := fun n ↦ by cases n <;> simp [z, picardSeq, volterraStep]
    simp [I, dy, hz0]
  have hP_lim : ∀ t ∈ Icc 0 T, (S t, I t) ∈ P := fun t ht ↦ by
    have hlim : Tendsto (fun N ↦ ((z N).1 t, (z N).2 t)) atTop (𝓝 (S t, I t)) := by
      rw [nhds_prod_eq]
      exact ((tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hS_unif).tendsto_at
          ⟨t, ht⟩).prodMk
        ((tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hI_unif).tendsto_at ⟨t, ht⟩)
    exact hP_closed.mem_of_tendsto hlim (Eventually.of_forall fun N ↦ hz_in N t ht)
  refine ⟨S, I, hS_cont, hI_cont, hS0, hI0, hP_lim, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact tendsto_nhds_unique
      (((tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hS_unif).tendsto_at ⟨t, ht⟩).comp
        (tendsto_add_atTop_nat 1))
      ((riemannLiouvilleIntegral_eq_of_tendstoUniformlyOn hα₁ hL hF_cont hS_cont hI_cont
        (fun n ↦ (hz_cont n).1) (fun n ↦ (hz_cont n).2) hS_unif hI_unif hF_lip ht).const_add S₀)
  · exact tendsto_nhds_unique
      (((tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hI_unif).tendsto_at ⟨t, ht⟩).comp
        (tendsto_add_atTop_nat 1))
      (tendsto_const_nhds.sub (riemannLiouvilleIntegral_eq_of_tendstoUniformlyOn hα₂ hL hF_cont
        hS_cont hI_cont (fun n ↦ (hz_cont n).1) (fun n ↦ (hz_cont n).2)
        hS_unif hI_unif hF_lip ht))

/-! ### 2. Shift-Difference Estimate and Absolute Continuity -/

private lemma bielecki_rpow_integral_le {α μ lam t : ℝ}
    (hμ : 0 < μ) (hμα : μ ≤ α) (hα : α ≤ 1) (hlam : 0 < lam) (ht : 0 < t) :
    IntegrableOn (fun r : ℝ ↦ (t - r) ^ (α - 1) * r ^ (μ - 1) * Real.exp (lam * r)) (Ioo 0 t) ∧
      ∫ r in Ioo 0 t, (t - r) ^ (α - 1) * r ^ (μ - 1) * Real.exp (lam * r) ≤
        ((2 ^ (1 - α - μ) / μ) * t ^ α * Real.exp (-(lam * t / 2)) +
          2 ^ (1 - μ) * Real.Gamma α * lam ^ (-α)) * t ^ (μ - 1) * Real.exp (lam * t) := by
  have hα_pos : 0 < α := hμ.trans_le hμα
  let ht2 : ℝ := t / 2
  have hht2_pos : 0 < ht2 := half_pos ht
  have hht2_lt : ht2 < t := half_lt_self ht
  let f : ℝ → ℝ := fun r ↦ (t - r) ^ (α - 1) * r ^ (μ - 1) * Real.exp (lam * r)
  have hf_cont : ContinuousOn f (Ioo 0 t) :=
    ((ContinuousOn.rpow_const (s := Ioo 0 t) (continuousOn_const.sub continuousOn_id) fun r hr ↦
      Or.inl (sub_ne_zero.mpr hr.2.ne')).mul
      (ContinuousOn.rpow_const (s := Ioo 0 t) continuousOn_id fun r hr ↦ Or.inl hr.1.ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 t)) :=
    hf_cont.aestronglyMeasurable measurableSet_Ioo
  have hle1 : ∀ r ∈ Ioc 0 ht2, f r ≤ (ht2 ^ (α - 1) * Real.exp (lam * ht2)) * r ^ (μ - 1) := by
    intro r hr
    have htr : ht2 ≤ t - r := by dsimp [ht2] at *; linarith [hr.2]
    have hpow := Real.rpow_le_rpow_of_nonpos hht2_pos htr (sub_nonpos.mpr hα)
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hlam.le)
    have hr1_nn : 0 ≤ r ^ (μ - 1) := Real.rpow_nonneg hr.1.le _
    calc f r ≤ ht2 ^ (α - 1) * r ^ (μ - 1) * Real.exp (lam * ht2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpow hr1_nn) hexp
            (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg hht2_pos.le _) hr1_nn)
      _ = _ := by ring
  have hle2 : ∀ r ∈ Ioc ht2 t,
      f r ≤ ht2 ^ (μ - 1) * ((t - r) ^ (α - 1) * Real.exp (lam * r)) := fun r hr ↦ by
    have hpow := Real.rpow_le_rpow_of_nonpos hht2_pos hr.1.le (sub_nonpos.mpr (hμα.trans hα))
    have htr_nn : 0 ≤ (t - r) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hr.2) _
    calc f r ≤ (t - r) ^ (α - 1) * ht2 ^ (μ - 1) * Real.exp (lam * r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow htr_nn) (Real.exp_pos _).le
      _ = _ := by ring
  have hpow1 : IntegrableOn (fun r : ℝ ↦ r ^ (μ - 1)) (Ioc 0 ht2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hht2_pos.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hint1 : IntegrableOn f (Ioc 0 ht2) := by
    refine (hpow1.const_mul (ht2 ^ (α - 1) * Real.exp (lam * ht2))).mono'
      (by
        rw [← restrict_Ioo_eq_restrict_Ioc]
        exact hf_meas.mono_set (Ioo_subset_Ioo_right hht2_lt.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have htr_nn : 0 ≤ t - r := by dsimp [ht2] at *; linarith [hr.2]
    have hf_nn : 0 ≤ f r := mul_nonneg (mul_nonneg (Real.rpow_nonneg htr_nn _)
      (Real.rpow_nonneg hr.1.le _)) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nn]; exact hle1 r hr
  have hint_exp : IntegrableOn (fun r : ℝ ↦ (t - r) ^ (α - 1) * Real.exp (lam * r)) (Ioc 0 t) := by
    have hpow_all : IntegrableOn (fun r : ℝ ↦ (t - r) ^ (α - 1)) (Ioc 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
        (by simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (by linarith) :
          IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 t).comp_sub_left t).symm)
    have hcont : ContinuousOn (fun r : ℝ ↦ (t - r) ^ (α - 1) * Real.exp (lam * r)) (Ioo 0 t) :=
      (ContinuousOn.rpow_const (s := Ioo 0 t) (continuousOn_const.sub continuousOn_id) fun r hr ↦
        Or.inl (sub_ne_zero.mpr hr.2.ne')).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    refine (hpow_all.const_mul (Real.exp (lam * t))).mono' (by
      rw [← restrict_Ioo_eq_restrict_Ioc]; exact hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hnn1 : 0 ≤ (t - r) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hr.2) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn1 (Real.exp_pos _).le)]
    calc (t - r) ^ (α - 1) * Real.exp (lam * r) ≤ (t - r) ^ (α - 1) * Real.exp (lam * t) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hlam.le)) hnn1
      _ = _ := by ring
  have hint2 : IntegrableOn f (Ioc ht2 t) := by
    refine ((hint_exp.mono_set (Ioc_subset_Ioc_left hht2_pos.le)).const_mul (ht2 ^ (μ - 1))).mono'
      (by
        rw [← restrict_Ioo_eq_restrict_Ioc]
        exact hf_meas.mono_set (Ioo_subset_Ioo_left hht2_pos.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hf_nn : 0 ≤ f r := mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _)
      (Real.rpow_nonneg (hht2_pos.trans hr.1).le _)) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nn]; exact hle2 r hr
  refine ⟨(by rw [← Ioc_union_Ioc_eq_Ioc hht2_pos.le hht2_lt.le]; exact hint1.union hint2 :
    IntegrableOn f (Ioc 0 t)).mono_set Ioo_subset_Ioc_self, ?_⟩
  have hsplit : ∫ r in Ioo 0 t, f r = (∫ r in Ioc 0 ht2, f r) + ∫ r in Ioc ht2 t, f r := by
    rw [← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hht2_pos.le hht2_lt.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2]
  have hb1 : ∫ r in Ioc 0 ht2, f r ≤ (2 ^ (1 - α - μ) / μ) * t ^ α *
      Real.exp (-(lam * t / 2)) * t ^ (μ - 1) * Real.exp (lam * t) := by
    have h1 := setIntegral_mono_on hint1 (hpow1.const_mul _) measurableSet_Ioc hle1
    have hev : ∫ r in Ioc 0 ht2, r ^ (μ - 1) = ht2 ^ μ / μ := by
      rw [← intervalIntegral.integral_of_le hht2_pos.le, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow hμ.ne', sub_zero]
    rw [integral_const_mul, hev] at h1
    refine h1.trans_eq ?_
    have hp : ht2 ^ (α - 1) * ht2 ^ μ = 2 ^ (1 - α - μ) * (t ^ α * t ^ (μ - 1)) := by
      rw [← Real.rpow_add hht2_pos]
      dsimp [ht2]; rw [div_eq_mul_inv, Real.mul_rpow ht.le (by norm_num),
        ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show -1 * (α - 1 + μ) = 1 - α - μ by ring,
        show t ^ (α - 1 + μ) = t ^ α * t ^ (μ - 1) by rw [← Real.rpow_add ht]; congr 1; ring]; ring
    have he : Real.exp (lam * ht2) = Real.exp (-(lam * t / 2)) * Real.exp (lam * t) := by
      rw [← Real.exp_add]; dsimp [ht2]; congr 1; ring
    rw [show ht2 ^ (α - 1) * Real.exp (lam * ht2) * (ht2 ^ μ / μ) =
      (ht2 ^ (α - 1) * ht2 ^ μ) * Real.exp (lam * ht2) / μ by ring, hp, he]; ring
  have hb2 : ∫ r in Ioc ht2 t, f r ≤
      (2 ^ (1 - μ) * Real.Gamma α * lam ^ (-α)) * t ^ (μ - 1) * Real.exp (lam * t) := by
    have h1 := setIntegral_mono_on hint2
      ((hint_exp.mono_set (Ioc_subset_Ioc_left hht2_pos.le)).const_mul _) measurableSet_Ioc hle2
    have h2 : ∫ r in Ioc ht2 t, (t - r) ^ (α - 1) * Real.exp (lam * r) ≤
        ∫ r in Ioc 0 t, (t - r) ^ (α - 1) * Real.exp (lam * r) := by
      refine setIntegral_mono_set hint_exp ?_
        (show Ioc ht2 t ≤ᵐ[volume] Ioc 0 t from
          Eventually.of_forall fun _ hr ↦ Ioc_subset_Ioc_left hht2_pos.le hr)
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun r hr ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _) (Real.exp_pos _).le
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα_pos
    have hrl : ∫ r in Ioc 0 t, (t - r) ^ (α - 1) * Real.exp (lam * r) =
        Real.Gamma α * riemannLiouvilleIntegral α 0 (fun s ↦ Real.exp (lam * s)) t := by
      rw [integral_Ioc_eq_integral_Ioo, riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
        rw [smul_eq_mul]; field_simp [hG.ne']
    have hp : ht2 ^ (μ - 1) = 2 ^ (1 - μ) * t ^ (μ - 1) := by
      dsimp [ht2]; rw [div_eq_mul_inv, Real.mul_rpow ht.le (by norm_num),
        ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    rw [integral_const_mul] at h1
    have hht2_nn : 0 ≤ ht2 ^ (μ - 1) := Real.rpow_nonneg hht2_pos.le _
    calc ∫ r in Ioc ht2 t, f r
        ≤ ht2 ^ (μ - 1) * ∫ r in Ioc ht2 t, (t - r) ^ (α - 1) * Real.exp (lam * r) := h1
      _ ≤ ht2 ^ (μ - 1) * ∫ r in Ioc 0 t, (t - r) ^ (α - 1) * Real.exp (lam * r) :=
          mul_le_mul_of_nonneg_left h2 hht2_nn
      _ = ht2 ^ (μ - 1) *
            (Real.Gamma α * riemannLiouvilleIntegral α 0 (fun s ↦ Real.exp (lam * s)) t) := by
          rw [hrl]
      _ ≤ ht2 ^ (μ - 1) * (Real.Gamma α * (lam ^ (-α) * Real.exp (lam * t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (riemannLiouvilleIntegral_exp_le hα_pos hlam ht.le) hG.le) hht2_nn
      _ = (2 ^ (1 - μ) * Real.Gamma α * lam ^ (-α)) * t ^ (μ - 1) * Real.exp (lam * t) := by
          rw [hp]; ring
  rw [hsplit]; linarith

private lemma riemannLiouvilleIntegral_shift_sub {α t h : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (ht : 0 < t) (hh : 0 < h) (hg : ContinuousOn g (Icc 0 (t + h))) :
    riemannLiouvilleIntegral α 0 g (t + h) - riemannLiouvilleIntegral α 0 g t =
      (Real.Gamma α)⁻¹ * (∫ s in Ioo 0 h, (t + h - s) ^ (α - 1) * g s) +
        (Real.Gamma α)⁻¹ * (∫ r in Ioo 0 t, (t - r) ^ (α - 1) * (g (r + h) - g r)) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hunit : IsUnit (Real.Gamma α)⁻¹ := isUnit_iff_ne_zero.mpr (inv_ne_zero hG.ne')
  have h_int_of : ∀ {a' : ℝ} {φ : ℝ → ℝ}, ContinuousOn φ (Icc 0 a') →
      IntegrableOn (fun s ↦ (a' - s) ^ (α - 1) * φ s) (Ioo 0 a') := fun hφ ↦ by
    have hrl := ContinuousOn.riemannLiouvilleIntegrable hα hφ
    rw [riemannLiouvilleIntegrable_iff] at hrl
    exact (integrable_const_mul_iff hunit _).mp (hrl.congr_fun (fun s _ ↦ by
      dsimp only; rw [smul_eq_mul]; ring) measurableSet_Ioo)
  have hint_full : IntegrableOn (fun s ↦ (t + h - s) ^ (α - 1) * g s) (Ioc 0 (t + h)) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo eNorm_ne_top).mpr (h_int_of hg)
  have hint_gh : IntegrableOn (fun r ↦ (t - r) ^ (α - 1) * g (r + h)) (Ioo 0 t) :=
    h_int_of (hg.comp (continuousOn_id.add continuousOn_const) fun r hr ↦
      ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hint_g : IntegrableOn (fun r ↦ (t - r) ^ (α - 1) * g r) (Ioo 0 t) :=
    h_int_of (hg.mono (Icc_subset_Icc_right (by linarith)))
  have hsplit : ∫ s in Ioo 0 (t + h), (t + h - s) ^ (α - 1) * g s =
      (∫ s in Ioo 0 h, (t + h - s) ^ (α - 1) * g s) +
        ∫ r in Ioo 0 t, (t - r) ^ (α - 1) * g (r + h) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hh.le (by linarith),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_full.mono_set (Ioc_subset_Ioc_right (by linarith)))
        (hint_full.mono_set (Ioc_subset_Ioc_left hh.le)),
      integral_Ioc_eq_integral_Ioo]
    congr 1
    rw [← intervalIntegral.integral_of_le (by linarith : h ≤ t + h),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun s ↦ (t + h - s) ^ (α - 1) * g s) h (a := 0) (b := t)
    simp only [zero_add] at hcomp
    have heq_sub : (∫ x in (0 : ℝ)..t, (t + h - (x + h)) ^ (α - 1) * g (x + h)) =
        ∫ x in (0 : ℝ)..t, (t - x) ^ (α - 1) * g (x + h) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [show t + h - (x + h) = t - x by ring]
    exact (heq_sub.symm.trans hcomp).symm
  have hsub_int : (∫ r in Ioo 0 t, (t - r) ^ (α - 1) * g (r + h)) -
        (∫ r in Ioo 0 t, (t - r) ^ (α - 1) * g r) =
      ∫ r in Ioo 0 t, (t - r) ^ (α - 1) * (g (r + h) - g r) := by
    rw [← integral_sub hint_gh hint_g]
    exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by ring
  have hp : ∀ {a' : ℝ}, riemannLiouvilleIntegral α 0 g a' =
      (Real.Gamma α)⁻¹ * ∫ s in Ioo 0 a', (a' - s) ^ (α - 1) * g s := fun {a'} ↦ by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [smul_eq_mul]; ring
  rw [hp, hp, hsplit]
  linear_combination (Real.Gamma α)⁻¹ * hsub_int

private lemma exists_shift_bielecki_rate_single {α μ L T : ℝ}
    (hμ : 0 < μ) (hμα : μ ≤ α) (hL : 0 ≤ L) (hT : 0 < T) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∀ t ∈ Ioc 0 T,
      (L / Real.Gamma α) *
        ((2 ^ (1 - α - μ) / μ) * t ^ α * Real.exp (-(lam * t / 2)) +
          2 ^ (1 - μ) * Real.Gamma α * lam ^ (-α)) ≤ 1 / 4 := by
  have hα_pos : 0 < α := hμ.trans_le hμα
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα_pos
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simp⟩
  · let A : ℝ := (L / Real.Gamma α) * (2 ^ (1 - α - μ) / μ)
    let B : ℝ := L * 2 ^ (1 - μ)
    have hA_nn : 0 ≤ A := by positivity
    have hB_nn : 0 ≤ B := by positivity
    have ht_zero : Tendsto (fun x : ℝ ↦ A * x ^ α) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ A * x ^ α) 0 :=
        (continuousAt_const (y := A)).mul ((Real.continuous_rpow_const hα_pos.le).continuousAt)
      simpa [Real.zero_rpow hα_pos.ne'] using hc.tendsto
    obtain ⟨δ_ball, hδ_ball_pos, hδ_ball⟩ :=
      Metric.tendsto_nhds_nhds.mp ht_zero (1 / 8) (by norm_num)
    let δ : ℝ := δ_ball / 2
    have hδ_pos : 0 < δ := half_pos hδ_ball_pos
    have hA_δ : A * δ ^ α ≤ 1 / 8 := by
      have hres := hδ_ball
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hδ_ball_pos)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg hδ_pos.le _))] at hres
      exact hres.le
    have hexp_lim :
        Tendsto (fun lam : ℝ ↦ A * T ^ α * Real.exp (-(lam * δ / 2))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun lam : ℝ ↦ -(lam * δ / 2)) atTop atBot := by
        rw [show (fun lam : ℝ ↦ -(lam * δ / 2)) = fun lam ↦ -((δ / 2) * lam) by ext; ring]
        exact tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < δ / 2))
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (A * T ^ α)
    obtain ⟨lam₁, hlam₁_pos, hlam₁_bd⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (hexp_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))).exists
    have hrpow_lim : Tendsto (fun lam : ℝ ↦ B * lam ^ (-α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα_pos).const_mul B
    obtain ⟨lam₂, hlam₂_pos, hlam₂_bd⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (hrpow_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))).exists
    refine ⟨max lam₁ lam₂, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun lam hlam t ht ↦ ?_⟩
    have hlam_pos : 0 < lam := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hlam)
    have hpart1 : A * t ^ α * Real.exp (-(lam * t / 2)) ≤ 1 / 8 := by
      rcases le_or_gt t δ with htδ | hδt
      · calc A * t ^ α * Real.exp (-(lam * t / 2))
            ≤ A * t ^ α * 1 := mul_le_mul_of_nonneg_left
              (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
              (mul_nonneg hA_nn (Real.rpow_nonneg ht.1.le _))
          _ ≤ A * δ ^ α := by
              simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le htδ hα_pos.le) hA_nn
          _ ≤ 1 / 8 := hA_δ
      · have hexp : Real.exp (-(lam * t / 2)) ≤ Real.exp (-(lam₁ * δ / 2)) :=
          Real.exp_le_exp.mpr
            (by have := mul_le_mul ((le_max_left _ _).trans hlam) hδt.le hδ_pos.le hlam_pos.le
                linarith)
        exact (mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 hα_pos.le) hA_nn)
          hexp (Real.exp_pos _).le (mul_nonneg hA_nn (Real.rpow_nonneg hT.le _))).trans hlam₁_bd.le
    have hpart2 : B * lam ^ (-α) ≤ 1 / 8 := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) ((le_max_right _ _).trans hlam) (by linarith))
      hB_nn).trans hlam₂_bd.le
    rw [show (L / Real.Gamma α) * ((2 ^ (1 - α - μ) / μ) * t ^ α * Real.exp (-(lam * t / 2)) +
        2 ^ (1 - μ) * Real.Gamma α * lam ^ (-α)) =
      A * t ^ α * Real.exp (-(lam * t / 2)) + B * lam ^ (-α) by dsimp [A, B]; field_simp [hG.ne']]
    linarith

/-- Interior shift-difference regularity bound $|S(t + h) - S(t)| + |I(t + h) - I(t)| \le
C t^{\min(\alpha_1, \alpha_2) - 1} h$ for continuous nonnegative Volterra SIS solutions on
$[0, T]$. -/
theorem caputoSISVolterra_shift_bound {α₁ α₂ β γ S₀ I₀ T : ℝ} {S I : ℝ → ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hT : 0 < T)
    (hcx : ContinuousOn S (Icc 0 T)) (hcy : ContinuousOn I (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ S t ∧ 0 ≤ I t ∧ 0 < S t + I t)
    (hsol : ∀ t ∈ Icc 0 T,
      S t = caputoStepX α₁ β γ S₀ S I t ∧ I t = caputoStepY α₂ β γ I₀ S I t) :
    ∃ C ≥ 0, ∀ t h : ℝ, 0 < t → 0 < h → t + h ≤ T →
      |S (t + h) - S t| + |I (t + h) - I t| ≤ C * t ^ (min α₁ α₂ - 1) * h := by
  let μ := min α₁ α₂
  have hμ : 0 < μ := lt_min hα₁.1 hα₂.1
  have hμ1 : μ ≤ α₁ := min_le_left _ _
  have hμ2 : μ ≤ α₂ := min_le_right _ _
  let g : ℝ → ℝ := fun s ↦ sisField β γ (S s) (I s)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (continuousOn_sisField β γ).comp (hcx.prodMk hcy) fun s hs ↦ (hpos s hs).2.2
  obtain ⟨M, hM_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hM_nn : 0 ≤ M := (norm_nonneg (g 0)).trans (hM_raw 0 ⟨le_rfl, hT.le⟩)
  have hM : ∀ s ∈ Icc 0 T, |g s| ≤ M := fun s hs ↦ by simpa [Real.norm_eq_abs] using hM_raw s hs
  let L : ℝ := |β| + |γ|
  have hL_nn : 0 ≤ L := add_nonneg (abs_nonneg β) (abs_nonneg γ)
  have hglip : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T,
      |g s₁ - g s₂| ≤ L * (|S s₁ - S s₂| + |I s₁ - I s₂|) := fun s₁ hs₁ s₂ hs₂ ↦
    abs_sisField_sub_sisField_le β γ (hpos s₁ hs₁).1 (hpos s₁ hs₁).2.1 (hpos s₁ hs₁).2.2
      (hpos s₂ hs₂).1 (hpos s₂ hs₂).2.1 (hpos s₂ hs₂).2.2
  obtain ⟨lam₁, hlam₁_pos, hlam₁⟩ := exists_shift_bielecki_rate_single hμ hμ1 hL_nn hT
  obtain ⟨lam₂, hlam₂_pos, hlam₂⟩ := exists_shift_bielecki_rate_single hμ hμ2 hL_nn hT
  let lam := max lam₁ lam₂
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₁_pos (le_max_left _ _)
  let M_T : ℝ := max 1 T
  have hG1 : 0 < Real.Gamma α₁ := Real.Gamma_pos_of_pos hα₁.1
  have hG2 : 0 < Real.Gamma α₂ := Real.Gamma_pos_of_pos hα₂.1
  let C₀ : ℝ := M * M_T * ((Real.Gamma α₁)⁻¹ + (Real.Gamma α₂)⁻¹)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have ht_pow_le : ∀ α ∈ Icc μ 1, ∀ t ∈ Ioc 0 T, t ^ (α - 1) ≤ M_T * t ^ (μ - 1) := by
    intro α hα t ht
    rw [show t ^ (α - 1) = t ^ (α - μ) * t ^ (μ - 1) by rw [← Real.rpow_add ht.1]; congr 1; ring]
    have h1 :=
      Real.rpow_le_rpow ht.1.le (ht.2.trans (le_max_right (1 : ℝ) T)) (sub_nonneg.mpr hα.1)
    have h2 : M_T ^ (α - μ) ≤ M_T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (le_max_left (1 : ℝ) T) (by linarith [hα.2, hμ])
    rw [Real.rpow_one] at h2
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg ht.1.le _)
  refine ⟨2 * C₀ * Real.exp (lam * T), by positivity, fun t h ht hh hth ↦ ?_⟩
  have hhT : h < T := by linarith
  let φ : ℝ → ℝ := fun r ↦
    r ^ (1 - μ) * Real.exp (-(lam * r)) / h * (|S (r + h) - S r| + |I (r + h) - I r|)
  have hIcc_sub : Icc 0 (T - h) ⊆ Icc 0 T := Icc_subset_Icc_right (by linarith)
  have hIcc_shift : MapsTo (fun r ↦ r + h) (Icc 0 (T - h)) (Icc 0 T) := fun r hr ↦
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hφ_cont : ContinuousOn φ (Icc 0 (T - h)) :=
    ((((Real.continuous_rpow_const (sub_nonneg.mpr (hμ1.trans hα₁.2))).continuousOn.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).div_const
      h).mul ((((hcx.comp (continuousOn_id.add continuousOn_const) hIcc_shift).sub
        (hcx.mono hIcc_sub)).abs).add (((hcy.comp (continuousOn_id.add continuousOn_const)
          hIcc_shift).sub (hcy.mono hIcc_sub)).abs)))
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (⟨0, le_rfl, by linarith⟩ : (Icc 0 (T - h)).Nonempty) hφ_cont
  let K : ℝ := φ r₀
  have hK_nn : 0 ≤ K :=
    (by
      dsimp [φ]; have : 0 ≤ (0 : ℝ) ^ (1 - μ) := Real.rpow_nonneg le_rfl _
      positivity : 0 ≤ φ 0).trans (hr₀_max ⟨le_rfl, by linarith⟩)
  have hK_bound : ∀ r ∈ Ioc 0 (T - h),
      |S (r + h) - S r| + |I (r + h) - I r| ≤ K * h * r ^ (μ - 1) * Real.exp (lam * r) := by
    intro r hr
    have hpow_mul : r ^ (1 - μ) * r ^ (μ - 1) = 1 := by
      rw [← Real.rpow_add hr.1, show (1 - μ) + (μ - 1) = 0 by ring, Real.rpow_zero]
    have hexp_mul : Real.exp (-(lam * r)) * Real.exp (lam * r) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hid : |S (r + h) - S r| + |I (r + h) - I r| =
        φ r * h * r ^ (μ - 1) * Real.exp (lam * r) := by
      dsimp [φ]
      calc |S (r + h) - S r| + |I (r + h) - I r|
          = (r ^ (1 - μ) * r ^ (μ - 1)) * (Real.exp (-(lam * r)) * Real.exp (lam * r)) *
              (|S (r + h) - S r| + |I (r + h) - I r|) := by rw [hpow_mul, hexp_mul]; ring
        _ = _ := by field_simp [hh.ne']
    rw [hid]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hr₀_max (Ioc_subset_Icc_self hr)) hh.le)
      (Real.rpow_nonneg hr.1.le _)) (Real.exp_pos _).le
  have hsingle_bound : ∀ {α : ℝ}, μ ≤ α → α ≤ 1 →
      (∀ t' ∈ Ioc 0 T, (L / Real.Gamma α) *
        ((2 ^ (1 - α - μ) / μ) * t' ^ α * Real.exp (-(lam * t' / 2)) +
          2 ^ (1 - μ) * Real.Gamma α * lam ^ (-α)) ≤ 1 / 4) →
      ∀ t' ∈ Ioc 0 (T - h),
        |riemannLiouvilleIntegral α 0 g (t' + h) - riemannLiouvilleIntegral α 0 g t'| ≤
          (M * M_T * (Real.Gamma α)⁻¹) * t' ^ (μ - 1) * h +
            (1 / 4) * K * h * t' ^ (μ - 1) * Real.exp (lam * t') := by
    intro α hμα hα1 hlam_bd t' ht'
    have hα_pos : 0 < α := hμ.trans_le hμα
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα_pos
    have ht'_T : t' ∈ Ioc 0 T := ⟨ht'.1, by linarith [ht'.2]⟩
    rw [riemannLiouvilleIntegral_shift_sub hα_pos ht'.1 hh
      (hg_cont.mono (Icc_subset_Icc_right (by linarith [ht'.2])))]
    have hterm1 : |(Real.Gamma α)⁻¹ * ∫ s in Ioo 0 h, (t' + h - s) ^ (α - 1) * g s| ≤
        (M * M_T * (Real.Gamma α)⁻¹) * t' ^ (μ - 1) * h := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hG)]
      have hnorm : |∫ s in Ioo 0 h, (t' + h - s) ^ (α - 1) * g s| ≤
          ∫ _ in Ioo 0 h, (t' ^ (α - 1) * M : ℝ) := by
        have hconst_int : IntegrableOn (fun _ : ℝ ↦ t' ^ (α - 1) * M) (Ioo 0 h) :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hconst_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hpow := Real.rpow_le_rpow_of_nonpos ht'.1 (by linarith [hs.2] : t' ≤ t' + h - s)
          (sub_nonpos.mpr hα1)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (by linarith [ht'.1, hs.2]) _)]
        exact mul_le_mul hpow (hM s ⟨hs.1.le, by linarith [hs.2, hhT]⟩) (abs_nonneg _)
          (Real.rpow_nonneg ht'.1.le _)
      have heval : ∫ _ in Ioo 0 h, (t' ^ (α - 1) * M : ℝ) = t' ^ (α - 1) * M * h := by
        rw [setIntegral_const (t' ^ (α - 1) * M), smul_eq_mul,
          Real.volume_real_Ioo_of_le hh.le, sub_zero]; ring
      have hpow_le := ht_pow_le α ⟨hμα, hα1⟩ t' ht'_T
      calc (Real.Gamma α)⁻¹ * |∫ s in Ioo 0 h, (t' + h - s) ^ (α - 1) * g s|
          ≤ (Real.Gamma α)⁻¹ * (t' ^ (α - 1) * M * h) :=
            mul_le_mul_of_nonneg_left (hnorm.trans_eq heval) (inv_nonneg.mpr hG.le)
        _ ≤ (Real.Gamma α)⁻¹ * (M_T * t' ^ (μ - 1) * M * h) := by gcongr
        _ = (M * M_T * (Real.Gamma α)⁻¹) * t' ^ (μ - 1) * h := by ring
    have hterm2 : |(Real.Gamma α)⁻¹ * ∫ r in Ioo 0 t', (t' - r) ^ (α - 1) * (g (r + h) - g r)| ≤
        (1 / 4) * K * h * t' ^ (μ - 1) * Real.exp (lam * t') := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hG)]
      obtain ⟨hint_bi, hbi_le⟩ := bielecki_rpow_integral_le hμ hμα hα1 hlam_pos ht'.1
      have hnorm : |∫ r in Ioo 0 t', (t' - r) ^ (α - 1) * (g (r + h) - g r)| ≤
          (L * K * h) * ∫ r in Ioo 0 t', (t' - r) ^ (α - 1) * r ^ (μ - 1) * Real.exp (lam * r) := by
        rw [← Real.norm_eq_abs, ← integral_const_mul]
        refine norm_integral_le_of_norm_le (hint_bi.const_mul (L * K * h)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hgl := hglip (r + h) ⟨by linarith [hr.1], by linarith [hr.2, ht'.2]⟩ r
          ⟨hr.1.le, by linarith [hr.2, ht'_T.2]⟩
        have hkr := hK_bound r ⟨hr.1, hr.2.le.trans ht'.2⟩
        have hpow_nn : 0 ≤ (t' - r) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nn]
        calc (t' - r) ^ (α - 1) * |g (r + h) - g r|
            ≤ (t' - r) ^ (α - 1) * (L * (K * h * r ^ (μ - 1) * Real.exp (lam * r))) :=
              mul_le_mul_of_nonneg_left (hgl.trans (mul_le_mul_of_nonneg_left hkr hL_nn)) hpow_nn
          _ = L * K * h * ((t' - r) ^ (α - 1) * r ^ (μ - 1) * Real.exp (lam * r)) := by ring
      have hbd1 : (Real.Gamma α)⁻¹ * |∫ r in Ioo 0 t', (t' - r) ^ (α - 1) * (g (r + h) - g r)| ≤
          (L / Real.Gamma α * ((2 ^ (1 - α - μ) / μ) * t' ^ α * Real.exp (-(lam * t' / 2)) +
            2 ^ (1 - μ) * Real.Gamma α * lam ^ (-α))) *
            K * h * t' ^ (μ - 1) * Real.exp (lam * t') := by
        calc (Real.Gamma α)⁻¹ * |∫ r in Ioo 0 t', (t' - r) ^ (α - 1) * (g (r + h) - g r)|
            ≤ (Real.Gamma α)⁻¹ * ((L * K * h) *
                ∫ r in Ioo 0 t', (t' - r) ^ (α - 1) * r ^ (μ - 1) * Real.exp (lam * r)) :=
              mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hG.le)
          _ ≤ (Real.Gamma α)⁻¹ * ((L * K * h) *
                (((2 ^ (1 - α - μ) / μ) * t' ^ α * Real.exp (-(lam * t' / 2)) +
                  2 ^ (1 - μ) * Real.Gamma α * lam ^ (-α)) *
                  t' ^ (μ - 1) * Real.exp (lam * t'))) := by gcongr
          _ = _ := by ring
      have hpos_tail : 0 ≤ K * h * t' ^ (μ - 1) * Real.exp (lam * t') :=
        mul_nonneg (mul_nonneg (mul_nonneg hK_nn hh.le) (Real.rpow_nonneg ht'.1.le _))
          (Real.exp_pos _).le
      exact hbd1.trans
        (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hlam_bd t' ht'_T) hpos_tail)
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hφ_Ioc : ∀ r ∈ Ioc 0 (T - h), φ r ≤ C₀ + (1 / 2) * K := by
    intro r hr
    have hrT : r ∈ Icc 0 T := Ioc_subset_Icc_self (Ioc_subset_Ioc_right (by linarith) hr)
    have hrhT : r + h ∈ Icc 0 T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hS_diff : |S (r + h) - S r| =
        |riemannLiouvilleIntegral α₁ 0 g (r + h) - riemannLiouvilleIntegral α₁ 0 g r| := by
      rw [(hsol (r + h) hrhT).1, (hsol r hrT).1, caputoStepX_def, caputoStepX_def]
      dsimp [g]; ring_nf
    have hI_diff : |I (r + h) - I r| =
        |riemannLiouvilleIntegral α₂ 0 g (r + h) - riemannLiouvilleIntegral α₂ 0 g r| := by
      rw [(hsol (r + h) hrhT).2, (hsol r hrT).2, caputoStepY_def, caputoStepY_def]; dsimp [g]
      rw [show (I₀ - riemannLiouvilleIntegral α₂ 0 (fun s ↦ sisField β γ (S s) (I s)) (r + h)) -
          (I₀ - riemannLiouvilleIntegral α₂ 0 (fun s ↦ sisField β γ (S s) (I s)) r) =
          -(riemannLiouvilleIntegral α₂ 0 (fun s ↦ sisField β γ (S s) (I s)) (r + h) -
            riemannLiouvilleIntegral α₂ 0 (fun s ↦ sisField β γ (S s) (I s)) r) by ring, abs_neg]
    have hb1 := hsingle_bound hμ1 hα₁.2 (hlam₁ lam (le_max_left _ _)) r hr
    have hb2 := hsingle_bound hμ2 hα₂.2 (hlam₂ lam (le_max_right _ _)) r hr
    have hC₀_eq : C₀ = M * M_T * (Real.Gamma α₁)⁻¹ + M * M_T * (Real.Gamma α₂)⁻¹ := by
      dsimp [C₀]; ring
    have hsum : |S (r + h) - S r| + |I (r + h) - I r| ≤
        C₀ * r ^ (μ - 1) * h + (1 / 2) * K * h * r ^ (μ - 1) * Real.exp (lam * r) := by
      rw [hS_diff, hI_diff]; linarith
    have hpow_mul : r ^ (1 - μ) * r ^ (μ - 1) = 1 := by
      rw [← Real.rpow_add hr.1, show (1 - μ) + (μ - 1) = 0 by ring, Real.rpow_zero]
    have hexp_mul : Real.exp (-(lam * r)) * Real.exp (lam * r) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_le1 : Real.exp (-(lam * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
    have hfac_nn : 0 ≤ r ^ (1 - μ) * Real.exp (-(lam * r)) / h :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.exp_pos _).le) hh.le
    calc φ r
        ≤ (r ^ (1 - μ) * Real.exp (-(lam * r)) / h) *
            (C₀ * r ^ (μ - 1) * h + (1 / 2) * K * h * r ^ (μ - 1) * Real.exp (lam * r)) :=
          mul_le_mul_of_nonneg_left hsum hfac_nn
      _ = C₀ * (r ^ (1 - μ) * r ^ (μ - 1)) * (h / h) * Real.exp (-(lam * r)) +
            (1 / 2) * K * (r ^ (1 - μ) * r ^ (μ - 1)) * (h / h) *
              (Real.exp (-(lam * r)) * Real.exp (lam * r)) := by ring
      _ = C₀ * Real.exp (-(lam * r)) + (1 / 2) * K := by
          rw [hpow_mul, hexp_mul, div_self hh.ne']; ring
      _ ≤ C₀ * 1 + (1 / 2) * K := by gcongr
      _ = C₀ + (1 / 2) * K := by ring
  have hφ_0 : φ 0 ≤ C₀ + (1 / 2) * K := by
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 (T - h)] 0 := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT (sub_pos.mpr hhT)) Ioo_subset_Icc_self))
    exact le_of_tendsto ((hφ_cont 0 ⟨le_rfl, by linarith⟩).tendsto.mono_left hsub)
      (mem_of_superset (Ioo_mem_nhdsGT (sub_pos.mpr hhT))
        fun r hr ↦ hφ_Ioc r (Ioo_subset_Ioc_self hr))
  have hK_le : K ≤ C₀ + (1 / 2) * K := by
    rcases eq_or_lt_of_le hr₀_mem.1 with hr₀ | hr₀
    · calc K = φ 0 := by dsimp [K]; rw [← hr₀]
        _ ≤ C₀ + (1 / 2) * K := hφ_0
    · exact hφ_Ioc r₀ ⟨hr₀, hr₀_mem.2⟩
  have hK_2C : K ≤ 2 * C₀ := by linarith
  have hexp_T : Real.exp (lam * t) ≤ Real.exp (lam * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le)
  calc |S (t + h) - S t| + |I (t + h) - I t|
      ≤ K * h * t ^ (μ - 1) * Real.exp (lam * t) := hK_bound t ⟨ht, by linarith⟩
    _ ≤ (2 * C₀) * h * t ^ (μ - 1) * Real.exp (lam * T) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_2C hh.le)
          (Real.rpow_nonneg ht.le _)) hexp_T (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (by positivity) hh.le) (Real.rpow_nonneg ht.le _))
    _ = 2 * C₀ * Real.exp (lam * T) * t ^ (μ - 1) * h := by ring

private lemma rpow_holder_of_shift_bound {u : ℝ → ℝ} {T μ C : ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hμ : μ ∈ Ioc 0 1) (hC : 0 ≤ C)
    (hshift : ∀ t h : ℝ, 0 < t → 0 < h → t + h ≤ T → |u (t + h) - u t| ≤ C * t ^ (μ - 1) * h) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → |u b - u a| ≤ (C / μ) * (b ^ μ - a ^ μ) := by
  have hmvt : ∀ p q : ℝ, 0 < p → p < q → q ^ (μ - 1) * (q - p) ≤ (q ^ μ - p ^ μ) / μ := by
    intro p q hp hpq
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ μ)
      (fun x ↦ μ * x ^ (μ - 1)) hpq (Real.continuous_rpow_const hμ.1.le).continuousOn
      fun x hx ↦ by simpa using (hasDerivAt_id' x).rpow_const (p := μ) (Or.inl (hp.trans hx.1).ne')
    have hq_le := Real.rpow_le_rpow_of_nonpos (hp.trans hξ.1) hξ.2.le (sub_nonpos.mpr hμ.2)
    have hs : q ^ μ - p ^ μ = μ * ξ ^ (μ - 1) * (q - p) := by
      rw [hslope]; field_simp [(sub_pos.mpr hpq).ne']
    calc q ^ (μ - 1) * (q - p) ≤ ξ ^ (μ - 1) * (q - p) :=
          mul_le_mul_of_nonneg_right hq_le (sub_pos.mpr hpq).le
      _ = (q ^ μ - p ^ μ) / μ := by rw [hs]; field_simp [hμ.1.ne']
  have hpos_pair : ∀ a b : ℝ, 0 < a → a < b → b ≤ T →
      |u b - u a| ≤ (C / μ) * (b ^ μ - a ^ μ) := by
    intro a b ha hab hbT
    have hN : ∀ N : ℕ, 1 ≤ N → |u b - u a| ≤
        (C / μ) * (b ^ μ - a ^ μ) + C * ((b - a) / (N : ℝ)) * (a ^ (μ - 1) - b ^ (μ - 1)) := by
      intro N hN1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp (by omega))
      let δ : ℝ := (b - a) / (N : ℝ)
      have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hab) hN_pos
      let p : ℕ → ℝ := fun k ↦ a + (k : ℝ) * δ
      have hp0 : p 0 = a := by simp [p]
      have hpN : p N = b := by dsimp [p, δ]; field_simp [hN_pos.ne']; ring
      have hp_pos : ∀ k, 0 < p k := fun k ↦ by
        dsimp [p]; have : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le; linarith
      have hp_succ : ∀ k, p (k + 1) = p k + δ := fun k ↦ by dsimp [p]; push_cast; ring
      have htri : |u b - u a| ≤ ∑ k ∈ Finset.range N, |u (p (k + 1)) - u (p k)| := by
        rw [← hpN, ← hp0, ← Finset.sum_range_sub (fun k ↦ u (p k)) N]
        exact Finset.abs_sum_le_sum_abs _ _
      have hsum1 : ∑ k ∈ Finset.range N, |u (p (k + 1)) - u (p k)| ≤
          ∑ k ∈ Finset.range N, C * (p k) ^ (μ - 1) * δ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkR : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
        rw [hp_succ]
        refine hshift (p k) δ (hp_pos k) hδ_pos ?_
        calc p k + δ = a + ((k + 1 : ℕ) : ℝ) * δ := by dsimp [p]; push_cast; ring
          _ ≤ a + (N : ℝ) * δ := by gcongr
          _ = b := by dsimp [δ]; field_simp [hN_pos.ne']; ring
          _ ≤ T := hbT
      have hsplit_sum : ∑ k ∈ Finset.range N, C * (p k) ^ (μ - 1) * δ =
          ∑ k ∈ Finset.range N, C * (p (k + 1)) ^ (μ - 1) * δ +
            C * δ * (a ^ (μ - 1) - b ^ (μ - 1)) := by
        have htel :
            ∑ k ∈ Finset.range N, (C * (p k) ^ (μ - 1) * δ - C * (p (k + 1)) ^ (μ - 1) * δ) =
              C * δ * (a ^ (μ - 1) - b ^ (μ - 1)) := by
          have hneg :
              (∑ k ∈ Finset.range N, (C * (p k) ^ (μ - 1) * δ - C * (p (k + 1)) ^ (μ - 1) * δ)) =
                -(∑ k ∈ Finset.range N,
                  (C * (p (k + 1)) ^ (μ - 1) * δ - C * (p k) ^ (μ - 1) * δ)) := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hneg, Finset.sum_range_sub (fun k ↦ C * (p k) ^ (μ - 1) * δ) N, hp0, hpN]; ring
        linarith [Finset.sum_sub_distrib (s := Finset.range N)
          (f := fun k ↦ C * (p k) ^ (μ - 1) * δ) (g := fun k ↦ C * (p (k + 1)) ^ (μ - 1) * δ)]
      have hsum2 : ∑ k ∈ Finset.range N, C * (p (k + 1)) ^ (μ - 1) * δ ≤
          (C / μ) * (b ^ μ - a ^ μ) := by
        calc ∑ k ∈ Finset.range N, C * (p (k + 1)) ^ (μ - 1) * δ
            ≤ ∑ k ∈ Finset.range N, (C / μ) * ((p (k + 1)) ^ μ - (p k) ^ μ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hm := hmvt (p k) (p (k + 1)) (hp_pos k) (by rw [hp_succ]; linarith)
              rw [show p (k + 1) - p k = δ by rw [hp_succ]; ring] at hm
              calc C * (p (k + 1)) ^ (μ - 1) * δ = C * ((p (k + 1)) ^ (μ - 1) * δ) := by ring
                _ ≤ C * (((p (k + 1)) ^ μ - (p k) ^ μ) / μ) := mul_le_mul_of_nonneg_left hm hC
                _ = (C / μ) * ((p (k + 1)) ^ μ - (p k) ^ μ) := by ring
          _ = (C / μ) * (b ^ μ - a ^ μ) := by
              rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ (p k) ^ μ) N, hp0, hpN]
      linarith
    have htend : Tendsto (fun N : ℕ ↦ (C / μ) * (b ^ μ - a ^ μ) +
        C * ((b - a) / (N : ℝ)) * (a ^ (μ - 1) - b ^ (μ - 1)))
        atTop (𝓝 ((C / μ) * (b ^ μ - a ^ μ))) := by
      simpa using tendsto_const_nhds.add
        (((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_mul C).mul_const
          (a ^ (μ - 1) - b ^ (μ - 1)))
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hN⟩)
  intro a b ha hab hbT
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT hab_lt) fun x hx ↦ ⟨hx.1.le, hx.2.le.trans hbT⟩))
      have htend_u : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
        (hu 0 ⟨le_rfl, hab_lt.le.trans hbT⟩).tendsto.mono_left hsub
      have htend_rhs : Tendsto (fun x : ℝ ↦ (C / μ) * (b ^ μ - x ^ μ)) (𝓝[>] 0)
          (𝓝 ((C / μ) * (b ^ μ - (0 : ℝ) ^ μ))) :=
        (tendsto_const_nhds.sub
          (((Real.continuous_rpow_const hμ.1.le).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds)).const_mul (C / μ)
      exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub htend_u).abs htend_rhs
        (mem_of_superset (Ioo_mem_nhdsGT hab_lt) fun x hx ↦ hpos_pair x b hx.1 hx.2 hbT)
    · exact hpos_pair a b ha_pos hab_lt hbT

private lemma ac_of_rpow_holder {u : ℝ → ℝ} {T μ C : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hholder : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → |u b - u a| ≤ C * (b ^ μ - a ^ μ)) :
    AbsolutelyContinuousOnInterval u 0 T := by
  let φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, μ * s ^ (μ - 1)
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 T :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul
      μ).absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
  have hφ_eq : ∀ t ∈ Icc 0 T, φ t = t ^ μ := fun t _ ↦ by
    dsimp [φ]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow hμ.ne', sub_zero]
    field_simp [hμ.ne']
  have hdist : ∀ a ∈ uIcc 0 T, ∀ b ∈ uIcc 0 T, dist (u a) (u b) ≤ C * dist (φ a) (φ b) := by
    intro a ha b hb
    rw [uIcc_of_le hT.le] at ha hb
    rw [Real.dist_eq, Real.dist_eq, hφ_eq a ha, hφ_eq b hb]
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm, abs_sub_comm (a ^ μ),
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha.1 hab hμ.le))]
      exact hholder a b ha.1 hab hb.2
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb.1 hba hμ.le))]
      exact hholder b a hb.1 hba ha.2
  unfold AbsolutelyContinuousOnInterval
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    ?_ (by simpa using Tendsto.const_mul C hφ_ac)
  rw [eventually_inf_principal]
  filter_upwards with E hE
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ hdist _ (hE.1 i hi).1 _ (hE.1 i hi).2

private lemma rpow_holder_of_caputoSISVolterra {α₁ α₂ β γ S₀ I₀ T : ℝ} {S I : ℝ → ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hT : 0 < T)
    (hcx : ContinuousOn S (Icc 0 T)) (hcy : ContinuousOn I (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ S t ∧ 0 ≤ I t ∧ 0 < S t + I t)
    (hsol : ∀ t ∈ Icc 0 T,
      S t = caputoStepX α₁ β γ S₀ S I t ∧ I t = caputoStepY α₂ β γ I₀ S I t) :
    ∃ C ≥ 0, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      |S b - S a| ≤ C * (b ^ (min α₁ α₂) - a ^ (min α₁ α₂)) ∧
      |I b - I a| ≤ C * (b ^ (min α₁ α₂) - a ^ (min α₁ α₂)) := by
  obtain ⟨C₀, hC₀_nn, hshift⟩ := caputoSISVolterra_shift_bound hα₁ hα₂ hT hcx hcy hpos hsol
  let μ := min α₁ α₂
  have hμ : μ ∈ Ioc 0 1 := ⟨lt_min hα₁.1 hα₂.1, min_le_of_left_le hα₁.2⟩
  refine ⟨C₀ / μ, div_nonneg hC₀_nn hμ.1.le, fun a b ha hab hbT ↦ ⟨?_, ?_⟩⟩
  · exact rpow_holder_of_shift_bound hcx hμ hC₀_nn
      (fun t h ht hh hth ↦ by linarith [hshift t h ht hh hth, abs_nonneg (I (t + h) - I t)])
      a b ha hab hbT
  · exact rpow_holder_of_shift_bound hcy hμ hC₀_nn
      (fun t h ht hh hth ↦ by linarith [hshift t h ht hh hth, abs_nonneg (S (t + h) - S t)])
      a b ha hab hbT

/-- Any continuous nonnegative pair $(S, I)$ with $S + I > 0$ on $[0, T]$ satisfying the initial
conditions and Riemann–Liouville Volterra equations is absolutely continuous on $[0, T]$, and
therefore satisfies `IsCaputoSISVolterraSolOn`. -/
theorem caputoSISVolterraSolOn_of_continuous {α₁ α₂ β γ S₀ I₀ T : ℝ} {S I : ℝ → ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hT : 0 ≤ T)
    (hcx : ContinuousOn S (Icc 0 T)) (hcy : ContinuousOn I (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ S t ∧ 0 ≤ I t ∧ 0 < S t + I t)
    (hS0 : S 0 = S₀) (hI0 : I 0 = I₀)
    (hsol : ∀ t ∈ Icc 0 T,
      S t = caputoStepX α₁ β γ S₀ S I t ∧ I t = caputoStepY α₂ β γ I₀ S I t) :
    IsCaputoSISVolterraSolOn α₁ α₂ β γ S₀ I₀ T S I := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · exact ⟨AbsolutelyContinuousOnInterval.refl S 0, AbsolutelyContinuousOnInterval.refl I 0,
      hS0, hI0, hsol⟩
  · obtain ⟨C, _, hholder⟩ :=
      rpow_holder_of_caputoSISVolterra hα₁ hα₂ hT_pos hcx hcy hpos hsol
    have hμ : 0 < min α₁ α₂ := lt_min hα₁.1 hα₂.1
    exact ⟨ac_of_rpow_holder hT_pos hμ fun a b ha hab hbT ↦ (hholder a b ha hab hbT).1,
      ac_of_rpow_holder hT_pos hμ fun a b ha hab hbT ↦ (hholder a b ha hab hbT).2,
      hS0, hI0, hsol⟩

/-! ### 3. Uniqueness of Nonnegative Volterra Solutions -/

/-- Uniqueness of nonnegative Volterra SIS solutions on $[0, T]$ with $S + I > 0$ on $[0, T]$. -/
theorem caputoSISVolterraSolOn_unique {α₁ α₂ β γ S₀ I₀ T : ℝ} {S₁ I₁ S₂ I₂ : ℝ → ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hT : 0 ≤ T)
    (hpos₁ : ∀ t ∈ Icc 0 T, 0 ≤ S₁ t ∧ 0 ≤ I₁ t ∧ 0 < S₁ t + I₁ t)
    (hpos₂ : ∀ t ∈ Icc 0 T, 0 ≤ S₂ t ∧ 0 ≤ I₂ t ∧ 0 < S₂ t + I₂ t)
    (hsol₁ : IsCaputoSISVolterraSolOn α₁ α₂ β γ S₀ I₀ T S₁ I₁)
    (hsol₂ : IsCaputoSISVolterraSolOn α₁ α₂ β γ S₀ I₀ T S₂ I₂) :
    EqOn S₁ S₂ (Icc 0 T) ∧ EqOn I₁ I₂ (Icc 0 T) := by
  have hcx₁ : ContinuousOn S₁ (Icc 0 T) := hsol₁.1.continuousOn.mono Icc_subset_uIcc
  have hcy₁ : ContinuousOn I₁ (Icc 0 T) := hsol₁.2.1.continuousOn.mono Icc_subset_uIcc
  have hcx₂ : ContinuousOn S₂ (Icc 0 T) := hsol₂.1.continuousOn.mono Icc_subset_uIcc
  have hcy₂ : ContinuousOn I₂ (Icc 0 T) := hsol₂.2.1.continuousOn.mono Icc_subset_uIcc
  have hF₁ : ContinuousOn (fun s ↦ sisField β γ (S₁ s) (I₁ s)) (Icc 0 T) :=
    (continuousOn_sisField β γ).comp (hcx₁.prodMk hcy₁) fun s hs ↦ (hpos₁ s hs).2.2
  have hF₂ : ContinuousOn (fun s ↦ sisField β γ (S₂ s) (I₂ s)) (Icc 0 T) :=
    (continuousOn_sisField β γ).comp (hcx₂.prodMk hcy₂) fun s hs ↦ (hpos₂ s hs).2.2
  exact volterra_unique_of_lipschitzOn (S₀ := S₀) (I₀ := I₀) (F := fun p ↦ sisField β γ p.1 p.2)
    hα₁ hα₂ hT (add_nonneg (abs_nonneg β) (abs_nonneg γ)) hcx₁ hcy₁ hcx₂ hcy₂ hF₁ hF₂
    (fun s hs ↦ abs_sisField_sub_sisField_le β γ (hpos₁ s hs).1 (hpos₁ s hs).2.1
      (hpos₁ s hs).2.2 (hpos₂ s hs).1 (hpos₂ s hs).2.1 (hpos₂ s hs).2.2)
    hsol₁.2.2.2.2 hsol₂.2.2.2.2

/-- Global uniqueness of nonnegative Volterra SIS solutions on $[0, \infty)$ with $S + I > 0$ on
$[0, \infty)$. -/
theorem caputoSISVolterraSol_unique {α₁ α₂ β γ S₀ I₀ : ℝ} {S₁ I₁ S₂ I₂ : ℝ → ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hpos₁ : ∀ t ∈ Ici 0, 0 ≤ S₁ t ∧ 0 ≤ I₁ t ∧ 0 < S₁ t + I₁ t)
    (hpos₂ : ∀ t ∈ Ici 0, 0 ≤ S₂ t ∧ 0 ≤ I₂ t ∧ 0 < S₂ t + I₂ t)
    (hsol₁ : IsCaputoSISVolterraSolIci α₁ α₂ β γ S₀ I₀ S₁ I₁)
    (hsol₂ : IsCaputoSISVolterraSolIci α₁ α₂ β γ S₀ I₀ S₂ I₂) :
    EqOn S₁ S₂ (Ici 0) ∧ EqOn I₁ I₂ (Ici 0) := by
  have h1 := isCaputoSISVolterraSolIci_iff_forall.mp hsol₁
  have h2 := isCaputoSISVolterraSolIci_iff_forall.mp hsol₂
  have hT : ∀ T ≥ 0, EqOn S₁ S₂ (Icc 0 T) ∧ EqOn I₁ I₂ (Icc 0 T) := fun T hT ↦
    caputoSISVolterraSolOn_unique hα₁ hα₂ hT (fun t ht ↦ hpos₁ t ht.1)
      (fun t ht ↦ hpos₂ t ht.1) (h1 T hT) (h2 T hT)
  exact ⟨fun t ht ↦ (hT t ht).1 ⟨ht, le_rfl⟩, fun t ht ↦ (hT t ht).2 ⟨ht, le_rfl⟩⟩


end Papers.arxiv_2107_02877
