module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Non-Parametric Quickest Mean Change Detection", arXiv:2108.11348 (v1),
   https://arxiv.org/abs/2108.11348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11348.Defs
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Probability.Moments.Variance

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import PaperLib.Statistics.Sequential.Ville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# False Alarm Analysis of the Mean-Change Test

This module formalizes Lemma 0.2 (Appendix, `int_bessel`), Section III-C.1 Lemma 3.2
(`mct:cross_fa`), and Theorem 3.3 (`mct:fa`, `thr_set`, `thr_set2`, and remark `eq:thrsh_set_3`)
from Yuchen Liang and Venugopal V. Veeravalli, *Non-Parametric Quickest Mean Change Detection*
(`arXiv:2108.11348v1`).

## Main declarations

- `integrableOn_exp_neg_add_div`, `int_bessel`, `exp_neg_lt_mul_besselK_one`: closed-form
  modified Bessel integral `\label{int_bessel}` via the Basset–Macdonald representation and a
  strict lower bound `exp (-z) < z * K_1(z)`.
- `bennettPhi_le_sq_div_two_mul_one_sub`, `mctUpcrossEvent`, `mct_cross_fa_exp_le`,
  `mct_cross_fa`, `mct_cross_fa_asymp`: Bernstein–Bennett exponential supermartingale bound,
  non-asymptotic Bessel upcrossing bound `\label{mct:cross_fa}`, and asymptotic equivalence as
  `b → ∞`.
- `mctThresholdEq_strictAntiOn`, `tendsto_mctThresholdEq_atTop`, `mct_threshold_exists`,
  `arl_mctRule_ge_inv_upcross`, `far_mctRule_le_upcross`, `mct_fa`, `thr_set2`, `thrsh_set_3`:
  unique large-threshold calibration `\label{thr_set}`, Siegmund excursion ARL lower bound,
  asymptotic false-alarm-rate control `\label{mct:fa}`, first-order threshold asymptotic
  `\label{thr_set2}`, and closed-form approximation `\label{eq:thrsh_set_3}`.

## Source correspondence

From `amain.tex` (`arXiv:2108.11348v1`):

- Lemma 0.2 (Appendix, `\label{int_bessel}`, lines 1025–1044): `integrableOn_exp_neg_add_div`,
  `int_bessel`.
- Section III-C.1 Lemma 3.2 (`\label{mct:cross_fa}`, lines 561–599): `mctUpcrossEvent`,
  `mct_cross_fa_exp_le`, `mct_cross_fa`, `mct_cross_fa_asymp`.
- Section III-C.1 Theorem 3.3 (`\label{mct:fa,thr_set,thr_set2}`, lines 606–671) and Remark
  (`\label{eq:thrsh_set_3}`, lines 673–678): `mctThresholdEq_strictAntiOn`,
  `mct_threshold_exists`, `arl_mctRule_ge_inv_upcross`, `far_mctRule_le_upcross`, `mct_fa`,
  `thr_set2`, `thrsh_set_3`.

## Formalization Notes

None (the proof of `mct_cross_fa` proves the sharp exponential bound `mct_cross_fa_exp_le` via
Bennett's MGF inequality and Ville's inequality and bounds it by `exp_neg_lt_mul_besselK_one`,
avoiding the unproved monotone-sum-to-integral step in the source proof).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_11348

/-! ### Lemma 0.2: Bessel integral and lower bound -/

section BesselIntegral

private lemma basset_integrand_one_congr {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (s : ℝ) :
    Real.exp (-(u * (Real.sqrt (v / u) * s) + v / (Real.sqrt (v / u) * s))) =
      s ^ ((1 : ℝ) - 1) *
        Real.exp (-((2 * Real.sqrt (u * v)) / 2) * (s + s⁻¹)) := by
  have hc : 0 < Real.sqrt (v / u) := Real.sqrt_pos.mpr (div_pos hv hu)
  have h1 : u * Real.sqrt (v / u) = Real.sqrt (u * v) := by
    calc u * Real.sqrt (v / u)
        = Real.sqrt (u ^ 2) * Real.sqrt (v / u) := by rw [Real.sqrt_sq hu.le]
      _ = Real.sqrt (u ^ 2 * (v / u)) := (Real.sqrt_mul (sq_nonneg u) _).symm
      _ = Real.sqrt (u * v) := by congr 1; field_simp [hu.ne']
  have h2 : v / Real.sqrt (v / u) = Real.sqrt (u * v) := by
    calc v / Real.sqrt (v / u)
        = Real.sqrt (v ^ 2) / Real.sqrt (v / u) := by rw [Real.sqrt_sq hv.le]
      _ = Real.sqrt (v ^ 2 / (v / u)) := (Real.sqrt_div (sq_nonneg v) _).symm
      _ = Real.sqrt (u * v) := by congr 1; field_simp [hu.ne', hv.ne']
  have harg : u * (Real.sqrt (v / u) * s) + v / (Real.sqrt (v / u) * s) =
      Real.sqrt (u * v) * (s + s⁻¹) := by
    calc u * (Real.sqrt (v / u) * s) + v / (Real.sqrt (v / u) * s)
        = (u * Real.sqrt (v / u)) * s + (v / Real.sqrt (v / u)) * s⁻¹ := by ring
      _ = Real.sqrt (u * v) * s + Real.sqrt (u * v) * s⁻¹ := by rw [h1, h2]
      _ = Real.sqrt (u * v) * (s + s⁻¹) := by ring
  rw [sub_self, Real.rpow_zero, one_mul, harg]
  congr 1; ring

/-- Integrability of `y ↦ exp (-(u * y + v / y))` on `(0, ∞)` for `0 < u` and `0 < v`. -/
theorem integrableOn_exp_neg_add_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(u * y + v / y))) (Ioi 0) := by
  let c : ℝ := Real.sqrt (v / u)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hv hu)
  have himg : (fun s : ℝ ↦ c * s) '' Ioi 0 = Ioi 0 := by
    ext y
    refine ⟨?_, fun (hy : 0 < y) ↦ ⟨y / c, div_pos hy hc, mul_div_cancel₀ y hc.ne'⟩⟩
    rintro ⟨s, hs : 0 < s, rfl⟩
    exact mul_pos hc hs
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun s _ ↦ ((hasDerivAt_id' s).const_mul c).hasDerivWithinAt)
    (mul_right_injective₀ hc.ne').injOn]
  have hx : 0 < 2 * Real.sqrt (u * v) := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hu hv))
  refine IntegrableOn.congr_fun ((Real.integrableOn_bassetMacdonald 1 hx).const_mul c) ?_
    measurableSet_Ioi
  intro s _
  dsimp only
  rw [mul_one, smul_eq_mul, abs_of_pos hc, basset_integrand_one_congr hu hv s]

/-- Closed-form modified Bessel integral: for `0 < u` and `0 < v`,
`∫ y in Ioi 0, exp (-(u * y + v / y)) = 2 * √(v / u) * K_1 (2 * √(u * v))`. -/
theorem int_bessel {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-(u * y + v / y)) =
      2 * Real.sqrt (v / u) * Real.besselK 1 (2 * Real.sqrt (u * v)) := by
  let c : ℝ := Real.sqrt (v / u)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hv hu)
  have himg : (fun s : ℝ ↦ c * s) '' Ioi 0 = Ioi 0 := by
    ext y
    refine ⟨?_, fun (hy : 0 < y) ↦ ⟨y / c, div_pos hy hc, mul_div_cancel₀ y hc.ne'⟩⟩
    rintro ⟨s, hs : 0 < s, rfl⟩
    exact mul_pos hc hs
  have hx : 0 < 2 * Real.sqrt (u * v) := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hu hv))
  calc ∫ y in Ioi (0 : ℝ), Real.exp (-(u * y + v / y))
      = ∫ y in (fun s : ℝ ↦ c * s) '' Ioi 0, Real.exp (-(u * y + v / y)) := by rw [himg]
    _ = ∫ s in Ioi (0 : ℝ), |c * 1| • Real.exp (-(u * (c * s) + v / (c * s))) :=
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun s _ ↦ ((hasDerivAt_id' s).const_mul c).hasDerivWithinAt)
          (mul_right_injective₀ hc.ne').injOn (fun y : ℝ ↦ Real.exp (-(u * y + v / y)))
    _ = c * ∫ s in Ioi (0 : ℝ),
          s ^ ((1 : ℝ) - 1) * Real.exp (-((2 * Real.sqrt (u * v)) / 2) * (s + s⁻¹)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        rw [mul_one, smul_eq_mul, abs_of_pos hc, basset_integrand_one_congr hu hv s]
    _ = 2 * c * Real.besselK 1 (2 * Real.sqrt (u * v)) := by
        rw [Real.besselK_eq_basset_integral 1 hx]; ring

/-- Elementary Bessel lower bound: `exp (-z) < z * K_1(z)` for every `0 < z`. -/
theorem exp_neg_lt_mul_besselK_one {z : ℝ} (hz : 0 < z) :
    Real.exp (-z) < z * Real.besselK 1 z := by
  let F : ℝ → ℝ := fun t ↦ -(1 / z) * Real.exp (-z * Real.cosh t)
  let g : ℝ → ℝ := fun t ↦ Real.exp (-z * Real.cosh t) * Real.sinh t
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (g t) t := by
    intro t _
    have hc : HasDerivAt (fun u ↦ -z * Real.cosh u) (-z * Real.sinh t) t :=
      ((Real.hasDerivAt_cosh t).const_mul (-z)).congr_deriv (by ring)
    refine (hc.exp.const_mul (-(1 / z))).congr_deriv ?_
    dsimp only [g]; field_simp [hz.ne']
  have hcosh_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-z * Real.cosh t) * Real.cosh t)
      (Ioi 0) := by
    simpa only [one_mul] using Real.integrableOn_exp_neg_mul_cosh_mul_cosh 1 hz
  have hg_int : IntegrableOn g (Ioi 0) := by
    refine hcosh_int.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hs_nn : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hs_nn)]
    exact mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh t).le (Real.exp_pos _).le
  have htop : Tendsto F atTop (𝓝 0) := by
    have hcosh_top : Tendsto Real.cosh atTop atTop := by
      refine tendsto_atTop_mono (fun t ↦ ?_) (Real.tendsto_exp_atTop.atTop_div_const two_pos)
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-t)]
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-z * Real.cosh t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hz)).mpr hcosh_top)
    have h0 : Tendsto (fun t : ℝ ↦ -(1 / z) * Real.exp (-z * Real.cosh t))
        atTop (𝓝 (-(1 / z) * 0)) :=
      hexp_lim.const_mul (-(1 / z))
    simpa only [mul_zero] using h0
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg_int htop
  have hF0 : F 0 = -(1 / z) * Real.exp (-z) := by simp [F]
  rw [hF0, zero_sub, neg_mul, neg_neg] at hftc
  have hdiff_pos : 0 < ∫ t in Ioi (0 : ℝ),
      (Real.exp (-z * Real.cosh t) * Real.cosh t - g t) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun t : ℝ ↦
          Real.exp (-z * Real.cosh t) * Real.cosh t - g t) = univ := by
        refine eq_univ_iff_forall.mpr fun t ↦ ?_
        simp only [Function.mem_support, g, ← mul_sub]
        exact mul_ne_zero (Real.exp_pos _).ne' (sub_ne_zero.mpr (Real.sinh_lt_cosh t).ne')
      rw [hsupp, univ_inter]; simp
    · exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t _ ↦ by
        dsimp only [g]; rw [← mul_sub]
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.sinh_lt_cosh t).le)
    · exact hcosh_int.sub hg_int
  rw [integral_sub hcosh_int hg_int, hftc, sub_pos] at hdiff_pos
  have hk_eq : ∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.cosh t =
      Real.besselK 1 z := by
    simp only [Real.besselK_def, one_mul]
  rw [hk_eq] at hdiff_pos
  calc Real.exp (-z) = z * ((1 / z) * Real.exp (-z)) := by field_simp [hz.ne']
    _ < z * Real.besselK 1 z := mul_lt_mul_of_pos_left hdiff_pos hz

end BesselIntegral

/-! ### Lemma 3.2: Exponential supermartingale and Bessel upcrossing bounds -/

section MCTUpcrossBound

private lemma one_sub_mul_exp_le_one (x : ℝ) : (1 - x) * Real.exp x ≤ 1 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Elementary Bernstein-type upper bound on `bennettPhi`: for `0 ≤ u < 3`,
`bennettPhi u ≤ u ^ 2 / (2 * (1 - u / 3))`. -/
theorem bennettPhi_le_sq_div_two_mul_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u < 3) :
    bennettPhi u ≤ u ^ 2 / (2 * (1 - u / 3)) := by
  let f : ℝ → ℝ := fun x ↦ (1 - x / 3) * (Real.exp x - 1 - x) - x ^ 2 / 2
  let f' : ℝ → ℝ := fun x ↦ (2 / 3 - x / 3) * Real.exp x - 2 / 3 - x / 3
  let f'' : ℝ → ℝ := fun x ↦ ((1 - x) * Real.exp x - 1) / 3
  have hf'_deriv : ∀ x : ℝ, HasDerivAt f' (f'' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 / 3 - t / 3) (-1 / 3) x := by
      refine (((hasDerivAt_id' x).div_const 3).const_sub (2 / 3)).congr_deriv ?_
      norm_num
    have h2 : HasDerivAt (fun t : ℝ ↦ (2 / 3 - t / 3) * Real.exp t)
        ((-1 / 3) * Real.exp x + (2 / 3 - x / 3) * Real.exp x) x :=
      h1.mul (Real.hasDerivAt_exp x)
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 / 3 + t / 3) (1 / 3) x := by
      refine (((hasDerivAt_id' x).div_const 3).const_add (2 / 3)).congr_deriv ?_
      norm_num
    refine ((h2.sub h3).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · dsimp only [f', Pi.sub_apply]; ring
    · dsimp only [f'']; ring
  have hf'_anti : Antitone f' := by
    refine antitone_of_deriv_nonpos (fun x ↦ (hf'_deriv x).differentiableAt) fun x ↦ ?_
    rw [(hf'_deriv x).deriv]
    dsimp only [f'']
    linarith [one_sub_mul_exp_le_one x]
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t / 3) (-1 / 3) x := by
      refine (((hasDerivAt_id' x).div_const 3).const_sub 1).congr_deriv ?_
      norm_num
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp t - 1 - t) (Real.exp x - 1) x :=
      ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_
      ring
    refine ((h1.mul h2).sub h3).congr_deriv ?_
    dsimp only [f']; ring
  have hf_anti : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro x (hx : 0 < x)
    rw [(hf_deriv x).deriv]
    have hle := hf'_anti hx.le
    have hf'0 : f' 0 = 0 := by simp [f']
    linarith
  have hfu := hf_anti (le_rfl : (0 : ℝ) ∈ Ici 0) hu0 hu0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hfu
  have hden : 0 < 1 - u / 3 := by linarith
  rw [bennettPhi_def]
  have hmul : (1 - u / 3) * (Real.exp u - 1 - u) ≤ u ^ 2 / 2 := by
    dsimp only [f] at hfu; linarith
  rw [le_div_iff₀ (by positivity : 0 < 2 * (1 - u / 3))]
  linarith

/-- Upward boundary-crossing event `{τ'(b) < ∞ ∧ S_{τ'(b)} ≥ b}` for the two-sided exit time
`twoSidedExitTime μ₀ η b`. -/
def mctUpcrossEvent (μ₀ η b : ℝ) : Set (ℕ → ℝ) :=
  {ω | twoSidedExitTime μ₀ η b ω ≠ ⊤ ∧
    b ≤ stoppedValue (mctPartialSum μ₀ η) (twoSidedExitTime μ₀ η b) ω}

/-- Definitional formula for `mctUpcrossEvent`. -/
theorem mctUpcrossEvent_def (μ₀ η b : ℝ) :
    mctUpcrossEvent μ₀ η b =
      {ω | twoSidedExitTime μ₀ η b ω ≠ ⊤ ∧
        b ≤ stoppedValue (mctPartialSum μ₀ η) (twoSidedExitTime μ₀ η b) ω} := by rfl

/-- Membership characterization for `mctUpcrossEvent`. -/
@[simp]
theorem mem_mctUpcrossEvent_iff {μ₀ η b : ℝ} {ω : ℕ → ℝ} :
    ω ∈ mctUpcrossEvent μ₀ η b ↔
      twoSidedExitTime μ₀ η b ω ≠ ⊤ ∧
        b ≤ stoppedValue (mctPartialSum μ₀ η) (twoSidedExitTime μ₀ η b) ω := by rfl

private lemma mctPartialSum_stronglyAdapted (μ₀ η : ℝ) :
    StronglyAdapted obsFiltration (mctPartialSum μ₀ η) := by
  rw [mctPartialSum_def]
  refine stronglyAdapted_partialSumProcess fun k ↦ ?_
  rw [funext (mctIncrement_apply μ₀ η k)]
  exact (measurable_obsFiltration_succ k).stronglyMeasurable.sub stronglyMeasurable_const

/-- `mctUpcrossEvent μ₀ η b` is measurable. -/
theorem measurableSet_mctUpcrossEvent (μ₀ η b : ℝ) :
    MeasurableSet (mctUpcrossEvent μ₀ η b) := by
  have hτ : IsStoppingTime obsFiltration (twoSidedExitTime μ₀ η b) :=
    isStoppingTime_twoSidedExitTime μ₀ η b
  have hstop : Measurable (stoppedValue (mctPartialSum μ₀ η) (twoSidedExitTime μ₀ η b)) :=
    (measurable_stoppedValue
      (mctPartialSum_stronglyAdapted μ₀ η).isStronglyProgressive_of_discrete
      hτ).mono hτ.measurableSpace_le le_rfl
  exact hτ.measurableSet_eq_top.compl.inter (measurableSet_le measurable_const hstop)

private lemma r0Param_pos (μ₀ : ℝ) {σ₀Sq Δ : ℝ} (hσ : 0 < σ₀Sq) (hΔ : 0 < Δ) :
    0 < r0Param μ₀ σ₀Sq Δ := by
  rw [r0Param_def]
  have hmax : (1 / 2 : ℝ) ≤ max μ₀ (1 - μ₀) := by
    rcases le_total μ₀ (1 - μ₀) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hden : 0 < σ₀Sq + Δ * max μ₀ (1 - μ₀) / 3 := by nlinarith
  exact div_pos hσ hden

private lemma mgf_mctIncrement_le_one {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {μ₀ η σ₀Sq : ℝ} (hsupp : ∀ᵐ x ∂P₀, x ∈ Icc (0 : ℝ) 1)
    (hmean : ∫ x, x ∂P₀ = μ₀) (hvar : variance id P₀ = σ₀Sq)
    (hσ : 0 < σ₀Sq) (hη : μ₀ < η) (n : ℕ) :
    let Δ := deltaGap μ₀ η
    let M := max μ₀ (1 - μ₀) / 3
    let θ := 2 * Δ / (σ₀Sq + 2 * M * Δ)
    mgf (fun ω ↦ mctIncrement μ₀ η n ω) (preChangeMeasure fun _ ↦ P₀) θ ≤ 1 := by
  intro Δ M θ
  have hΔ : 0 < Δ := by dsimp only [Δ]; rw [deltaGap_def]; linarith
  have hmax_pos : (1 / 2 : ℝ) ≤ max μ₀ (1 - μ₀) := by
    rcases le_total μ₀ (1 - μ₀) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have h3M_pos : 0 < 3 * M := by linarith
  have hθ3M_lt : θ * (3 * M) < 3 := by
    dsimp only [θ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < σ₀Sq + 2 * M * Δ)]
    linarith
  let P := preChangeMeasure fun _ : ℕ ↦ P₀
  let Y : ℝ → ℝ := fun x ↦ x - μ₀
  have hid_memLp : MemLp (id : ℝ → ℝ) 2 P₀ := by
    refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
    filter_upwards [hsupp] with x hx
    rw [id_eq, Real.norm_of_nonneg hx.1]; exact hx.2
  have hY_memLp : MemLp Y 2 P₀ := hid_memLp.sub (memLp_const μ₀)
  have hY_mean : P₀[Y] = 0 := by
    have hid_int : Integrable (fun x : ℝ ↦ x) P₀ := hid_memLp.integrable one_le_two
    change ∫ x, (x - μ₀) ∂P₀ = 0
    rw [integral_sub hid_int (integrable_const μ₀),
      integral_const, probReal_univ, one_smul, hmean, sub_self]
  have hY_le : ∀ᵐ x ∂P₀, Y x ≤ 3 * M := by
    filter_upwards [hsupp] with x hx
    dsimp only [Y, M]
    linarith [le_max_right μ₀ (1 - μ₀), hx.2]
  have hY_sq : ∫ x, Y x ^ 2 ∂P₀ = σ₀Sq := by
    rw [← hvar, variance_eq_integral aemeasurable_id]
    change ∫ x, (x - μ₀) ^ 2 ∂P₀ = ∫ ω, (id ω - ∫ x, id x ∂P₀) ^ 2 ∂P₀
    simp only [id_eq, hmean]
  have hmgf_Y : mgf Y P₀ θ ≤ Real.exp ((bennettPhi (θ * (3 * M)) / (3 * M) ^ 2) * σ₀Sq) := by
    simpa only [hY_sq] using
      mgf_le_exp_bennettPhi_of_ae_le hY_memLp hY_mean hY_le h3M_pos hθ_pos.le
  have hphi_le : bennettPhi (θ * (3 * M)) ≤
      (θ * (3 * M)) ^ 2 / (2 * (1 - (θ * (3 * M)) / 3)) :=
    bennettPhi_le_sq_div_two_mul_one_sub (mul_nonneg hθ_pos.le h3M_pos.le) hθ3M_lt
  have hmgf_map : mgf (fun ω ↦ mctIncrement μ₀ η n ω) P θ =
      Real.exp (-θ * Δ) * mgf Y P₀ θ := by
    have hmap : P.map (fun ω : ℕ → ℝ ↦ ω n) = P₀ := map_eval_preChangeMeasure _ n
    have hinc : ∀ ω : ℕ → ℝ,
        Real.exp (θ * mctIncrement μ₀ η n ω) = Real.exp (θ * (Y (ω n) - Δ)) := fun ω ↦ by
      rw [mctIncrement_apply]
      dsimp only [Y, Δ]; rw [deltaGap_def]; ring_nf
    have hcont : Continuous (fun x : ℝ ↦ Real.exp (θ * (Y x - Δ))) := by fun_prop
    rw [mgf, integral_congr_ae (Eventually.of_forall hinc),
      ← integral_map (μ := P) (φ := fun ω : ℕ → ℝ ↦ ω n) (measurable_pi_apply n).aemeasurable
        hcont.aestronglyMeasurable, hmap]
    have hsplit : (fun x : ℝ ↦ Real.exp (θ * (Y x - Δ))) =
        fun x ↦ Real.exp (-θ * Δ) * Real.exp (θ * Y x) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, integral_const_mul]; rfl
  have hexp_le : -θ * Δ + (bennettPhi (θ * (3 * M)) / (3 * M) ^ 2) * σ₀Sq ≤ 0 := by
    have hden : 0 < 1 - θ * M := by linarith
    have h1 : (bennettPhi (θ * (3 * M)) / (3 * M) ^ 2) * σ₀Sq ≤
        (θ ^ 2 / (2 * (1 - θ * M))) * σ₀Sq := by
      have hdiv : bennettPhi (θ * (3 * M)) / (3 * M) ^ 2 ≤ θ ^ 2 / (2 * (1 - θ * M)) := by
        calc bennettPhi (θ * (3 * M)) / (3 * M) ^ 2
            ≤ ((θ * (3 * M)) ^ 2 / (2 * (1 - (θ * (3 * M)) / 3))) / (3 * M) ^ 2 :=
              div_le_div_of_nonneg_right hphi_le (sq_nonneg _)
          _ = θ ^ 2 / (2 * (1 - θ * M)) := by
              field_simp [h3M_pos.ne', hden.ne']
      exact mul_le_mul_of_nonneg_right hdiv hσ.le
    have h2 : -θ * Δ + (θ ^ 2 / (2 * (1 - θ * M))) * σ₀Sq = 0 := by
      have hden2 : σ₀Sq + 2 * M * Δ ≠ 0 := by positivity
      have h1m : 1 - θ * M = σ₀Sq / (σ₀Sq + 2 * M * Δ) := by
        dsimp only [θ]; field_simp [hden2]; ring
      rw [h1m]
      dsimp only [θ]
      field_simp [hden2, hσ.ne']; ring
    linarith
  calc mgf (fun ω ↦ mctIncrement μ₀ η n ω) P θ
      = Real.exp (-θ * Δ) * mgf Y P₀ θ := hmgf_map
    _ ≤ Real.exp (-θ * Δ) * Real.exp ((bennettPhi (θ * (3 * M)) / (3 * M) ^ 2) * σ₀Sq) :=
        mul_le_mul_of_nonneg_left hmgf_Y (Real.exp_pos _).le
    _ = Real.exp (-θ * Δ + (bennettPhi (θ * (3 * M)) / (3 * M) ^ 2) * σ₀Sq) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp_le
    _ = 1 := Real.exp_zero

/-- **Exponential Bernstein–Ville upcrossing bound** for `mctUpcrossEvent`: under `[0, 1]`
pre-change support, `P (mctUpcrossEvent μ₀ η b) ≤ exp (-(2 * R₀^2 * Δ / σ₀Sq) * b)`. -/
theorem mct_cross_fa_exp_le {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {μ₀ η σ₀Sq b : ℝ} (hsupp : ∀ᵐ x ∂P₀, x ∈ Icc (0 : ℝ) 1)
    (hmean : ∫ x, x ∂P₀ = μ₀) (hvar : variance id P₀ = σ₀Sq)
    (hσ : 0 < σ₀Sq) (hη : μ₀ < η) (hb : 0 < b) :
    (preChangeMeasure fun _ ↦ P₀).real (mctUpcrossEvent μ₀ η b) ≤
      Real.exp (-(2 * r0Param μ₀ σ₀Sq (deltaGap μ₀ η) ^ 2 * deltaGap μ₀ η / σ₀Sq) * b) := by
  let P := preChangeMeasure fun _ : ℕ ↦ P₀
  let Δ := deltaGap μ₀ η
  let M := max μ₀ (1 - μ₀) / 3
  let θ := 2 * Δ / (σ₀Sq + 2 * M * Δ)
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ Real.exp (θ * mctPartialSum μ₀ η n ω)
  have hΔ : 0 < Δ := by dsimp only [Δ]; rw [deltaGap_def]; linarith
  have hmax_pos : (1 / 2 : ℝ) ≤ max μ₀ (1 - μ₀) := by
    rcases le_total μ₀ (1 - μ₀) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hZ_adp : StronglyAdapted obsFiltration Z := fun n ↦
    (Real.continuous_exp.comp (continuous_const_mul θ)).comp_stronglyMeasurable
      (mctPartialSum_stronglyAdapted μ₀ η n)
  have hZ_int : ∀ n : ℕ, Integrable (Z n) P := by
    intro n
    have hm : AEStronglyMeasurable (Z n) P :=
      ((hZ_adp n).mono (obsFiltration.le n)).aestronglyMeasurable
    let B : ℝ := 1 + |μ₀ + η| / 2
    have hB_nn : 0 ≤ B := by positivity
    refine Integrable.of_bound hm (Real.exp (n * (θ * B))) ?_
    have h_ae : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, ω k ∈ Icc (0 : ℝ) 1 := by
      rw [ae_all_iff]
      intro k
      have hmap : P.map (fun ω : ℕ → ℝ ↦ ω k) = P₀ := map_eval_preChangeMeasure _ k
      have hmp : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) P P₀ :=
        ⟨measurable_pi_apply k, hmap⟩
      have hk_ae : ∀ᵐ ω ∂P, ω k ∈ Icc (0 : ℝ) 1 := hmp.quasiMeasurePreserving.ae hsupp
      filter_upwards [hk_ae] with ω hω _ using hω
    filter_upwards [h_ae] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    rw [mctPartialSum_apply]
    have hsum_le : ∑ k ∈ Finset.range n, (ω k - (μ₀ + η) / 2) ≤ (n : ℝ) * B := by
      calc ∑ k ∈ Finset.range n, (ω k - (μ₀ + η) / 2)
          ≤ ∑ _k ∈ Finset.range n, B := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hxk := hω k hk
            have hle : -(μ₀ + η) / 2 ≤ |μ₀ + η| / 2 := by
              linarith [neg_le_abs (μ₀ + η)]
            dsimp only [B]; linarith [hxk.2]
        _ = (n : ℝ) * B := by simp
    calc θ * ∑ k ∈ Finset.range n, (ω k - (μ₀ + η) / 2)
        ≤ θ * ((n : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_le hθ_pos.le
      _ = n * (θ * B) := by ring
  have hZ_super : Supermartingale Z obsFiltration P := by
    refine supermartingale_of_setIntegral_succ_le hZ_adp hZ_int fun n s hs ↦ ?_
    let f : (ℕ → ℝ) → ℝ := s.indicator (Z n)
    let g : (ℕ → ℝ) → ℝ := fun ω ↦ Real.exp (θ * mctIncrement μ₀ η n ω)
    have hind :
        Indep (obsFiltration n)
          (MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω n) inferInstance) P := by
      rw [obsFiltration_def]
      exact (iIndepFun_preChangeMeasure fun _ ↦ P₀).indep_prefixFiltration measurable_pi_apply n
    have hf_meas : Measurable[obsFiltration n] f :=
      ((hZ_adp n).measurable).indicator hs
    have hg_meas : Measurable[MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω n) inferInstance] g := by
      have hg_comp : g = (fun x : ℝ ↦ Real.exp (θ * (x - (μ₀ + η) / 2))) ∘
          (fun ω : ℕ → ℝ ↦ ω n) := by
        ext ω; simp [g, mctIncrement_apply]
      rw [hg_comp]
      exact (by fun_prop : Measurable (fun x : ℝ ↦ Real.exp (θ * (x - (μ₀ + η) / 2)))).comp
        (Measurable.of_comap_le le_rfl)
    have hfg_indep : IndepFun f g P :=
      indep_of_indep_of_le_left
        (indep_of_indep_of_le_right hind hg_meas.comap_le) hf_meas.comap_le
    have hf_int : Integrable f P := (hZ_int n).indicator (obsFiltration.le n s hs)
    have hg_int : Integrable g P := by
      have hmap : P.map (fun ω : ℕ → ℝ ↦ ω n) = P₀ := map_eval_preChangeMeasure _ n
      have hmp : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω n) P P₀ :=
        ⟨measurable_pi_apply n, hmap⟩
      refine Integrable.of_bound
        (hg_meas.mono (measurable_pi_apply n).comap_le le_rfl).aestronglyMeasurable
        (Real.exp (θ * (1 + |μ₀ + η| / 2))) ?_
      filter_upwards [hmp.quasiMeasurePreserving.ae hsupp] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hθ_pos.le)
      rw [mctIncrement_apply]
      linarith [neg_le_abs (μ₀ + η), hω.2]
    have hprod_eq : (fun ω : ℕ → ℝ ↦ s.indicator (Z (n + 1)) ω) = fun ω ↦ f ω * g ω := by
      ext ω
      by_cases hω : ω ∈ s
      · simp only [f, g, Set.indicator_of_mem hω, Z, mctPartialSum_def, partialSumProcess_succ,
          mul_add, Real.exp_add]
      · simp [f, Set.indicator_of_notMem hω]
    have hmgf_le := mgf_mctIncrement_le_one hsupp hmean hvar hσ hη n
    have hmgf_eq : ∫ ω, g ω ∂P = mgf (fun ω ↦ mctIncrement μ₀ η n ω) P θ := rfl
    have h_int_f_nn : 0 ≤ ∫ ω in s, Z n ω ∂P :=
      setIntegral_nonneg (obsFiltration.le n s hs) fun ω _ ↦ (Real.exp_pos _).le
    rw [← integral_indicator (obsFiltration.le n s hs), hprod_eq,
      hfg_indep.integral_fun_mul_eq_mul_integral
        hf_int.aestronglyMeasurable hg_int.aestronglyMeasurable,
      show P[f] = ∫ ω in s, Z n ω ∂P from integral_indicator (obsFiltration.le n s hs), hmgf_eq]
    exact mul_le_of_le_one_right h_int_f_nn hmgf_le
  have hZ_nn : ∀ n : ℕ, 0 ≤ᵐ[P] Z n := fun n ↦
    Eventually.of_forall fun ω ↦ (Real.exp_pos _).le
  have hsub : mctUpcrossEvent μ₀ η b ⊆ {ω | ∃ n : ℕ, Real.exp (θ * b) ≤ Z n ω} := by
    rintro ω ⟨hne, hge⟩
    lift twoSidedExitTime μ₀ η b ω to ℕ using hne with n hn
    refine ⟨n, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hθ_pos.le)⟩
    have hstop : stoppedValue (mctPartialSum μ₀ η) (twoSidedExitTime μ₀ η b) ω =
        mctPartialSum μ₀ η n ω := by
      rw [stoppedValue, ← hn]; rfl
    exact hstop ▸ hge
  have hville := hZ_super.measureReal_exists_ge_le_div hZ_nn (Real.exp_pos (θ * b))
  have hZ0 : ∫ ω, Z 0 ω ∂P = 1 := by simp [Z]
  rw [hZ0, one_div, ← Real.exp_neg, ← neg_mul] at hville
  have hθ_ge : 2 * r0Param μ₀ σ₀Sq Δ ^ 2 * Δ / σ₀Sq ≤ θ := by
    rw [r0Param_def]
    dsimp only [θ, M]
    have hden1 : 0 < σ₀Sq + M * Δ := by positivity
    have hden2 : 0 < σ₀Sq + 2 * M * Δ := by positivity
    rw [show Δ * max μ₀ (1 - μ₀) / 3 = M * Δ by dsimp only [M]; ring]
    rw [div_le_div_iff₀ hσ hden2]
    have hrew : (2 * (σ₀Sq / (σ₀Sq + M * Δ)) ^ 2 * Δ) * (σ₀Sq + 2 * M * Δ) =
        2 * Δ * σ₀Sq * (σ₀Sq * (σ₀Sq + 2 * M * Δ)) / (σ₀Sq + M * Δ) ^ 2 := by
      field_simp [hden1.ne']
    rw [hrew, div_le_iff₀ (sq_pos_of_pos hden1)]
    have hsq : σ₀Sq * (σ₀Sq + 2 * M * Δ) ≤ (σ₀Sq + M * Δ) ^ 2 := by
      nlinarith [sq_nonneg (M * Δ)]
    nlinarith [mul_pos hΔ hσ]
  calc P.real (mctUpcrossEvent μ₀ η b)
      ≤ P.real {ω | ∃ n : ℕ, Real.exp (θ * b) ≤ Z n ω} :=
        measureReal_mono hsub
    _ ≤ Real.exp (-θ * b) := hville
    _ ≤ Real.exp (-(2 * r0Param μ₀ σ₀Sq Δ ^ 2 * Δ / σ₀Sq) * b) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [hb]

/-- Non-asymptotic modified Bessel bound on the upward crossing probability of `S_{τ'(b)}`:
under `[0, 1]` pre-change support and `η ≤ 1`, the probability of `mctUpcrossEvent μ₀ η b`
is at most
`2 * R₀ * √(b^2 / Δ^2) * K_1(R₀^2 * b * Δ / σ₀^2) * exp(-(R₀^2 * Δ / σ₀^2) * b)`. -/
theorem mct_cross_fa {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {μ₀ η σ₀Sq b : ℝ} (hsupp : ∀ᵐ x ∂P₀, x ∈ Icc (0 : ℝ) 1)
    (hmean : ∫ x, x ∂P₀ = μ₀) (hvar : variance id P₀ = σ₀Sq)
    (hσ : 0 < σ₀Sq) (hη : μ₀ < η) (hη1 : η ≤ 1) (hb : 0 < b) :
    (preChangeMeasure fun _ ↦ P₀).real (mctUpcrossEvent μ₀ η b) ≤
      2 * r0Param μ₀ σ₀Sq (deltaGap μ₀ η) * Real.sqrt (b ^ 2 / deltaGap μ₀ η ^ 2) *
        Real.besselK 1 (r0Param μ₀ σ₀Sq (deltaGap μ₀ η) ^ 2 * b * deltaGap μ₀ η / σ₀Sq) *
        Real.exp (-(r0Param μ₀ σ₀Sq (deltaGap μ₀ η) ^ 2 * deltaGap μ₀ η / σ₀Sq) * b) := by
  let Δ := deltaGap μ₀ η
  let R₀ := r0Param μ₀ σ₀Sq Δ
  let M := max μ₀ (1 - μ₀) / 3
  let z := R₀ ^ 2 * b * Δ / σ₀Sq
  have hΔ : 0 < Δ := by dsimp only [Δ]; rw [deltaGap_def]; linarith
  have hR₀ : 0 < R₀ := r0Param_pos μ₀ hσ hΔ
  have hz : 0 < z := by dsimp only [z]; positivity
  have hM_ge : 2 * Δ / 3 ≤ M := by
    dsimp only [M, Δ]
    rw [deltaGap_def]
    linarith [le_max_right μ₀ (1 - μ₀)]
  have hcoeff : z ≤ 2 * R₀ * Real.sqrt (b ^ 2 / Δ ^ 2) := by
    have hsqrt : Real.sqrt (b ^ 2 / Δ ^ 2) = b / Δ := by
      rw [Real.sqrt_div (sq_nonneg b), Real.sqrt_sq hb.le, Real.sqrt_sq hΔ.le]
    rw [hsqrt]
    have hden : 0 < σ₀Sq + M * Δ := by
      have : 0 ≤ M * Δ := mul_nonneg (by linarith) hΔ.le
      linarith
    have hR₀_eq : R₀ * Δ ^ 2 / σ₀Sq = Δ ^ 2 / (σ₀Sq + M * Δ) := by
      dsimp only [R₀]
      rw [r0Param_def]
      have hrew : Δ * max μ₀ (1 - μ₀) / 3 = M * Δ := by dsimp only [M]; ring
      rw [hrew]
      field_simp [hσ.ne', hden.ne']
    have hle2' : Δ ^ 2 / (σ₀Sq + M * Δ) ≤ 2 := by
      rw [div_le_iff₀ hden]
      nlinarith [hM_ge, sq_nonneg Δ]
    have hle2 : R₀ * Δ ^ 2 / σ₀Sq ≤ 2 := hR₀_eq.symm ▸ hle2'
    calc z = (R₀ * Δ ^ 2 / σ₀Sq) * (R₀ * b / Δ) := by
          dsimp only [z]; field_simp [hσ.ne', hΔ.ne']
      _ ≤ 2 * (R₀ * b / Δ) := mul_le_mul_of_nonneg_right hle2 (by positivity)
      _ = 2 * R₀ * (b / Δ) := by ring
  have hexp_bessel := (exp_neg_lt_mul_besselK_one hz).le
  have hexp_eq : -(2 * R₀ ^ 2 * Δ / σ₀Sq) * b = -z + -z := by
    dsimp only [z]; ring
  have hexp_eq2 : -(R₀ ^ 2 * Δ / σ₀Sq) * b = -z := by
    dsimp only [z]; ring
  calc (preChangeMeasure fun _ ↦ P₀).real (mctUpcrossEvent μ₀ η b)
      ≤ Real.exp (-(2 * R₀ ^ 2 * Δ / σ₀Sq) * b) :=
        mct_cross_fa_exp_le hsupp hmean hvar hσ hη hb
    _ = Real.exp (-z) * Real.exp (-z) := by rw [hexp_eq, Real.exp_add]
    _ ≤ (z * Real.besselK 1 z) * Real.exp (-z) :=
        mul_le_mul_of_nonneg_right hexp_bessel (Real.exp_pos _).le
    _ ≤ (2 * R₀ * Real.sqrt (b ^ 2 / Δ ^ 2) * Real.besselK 1 z) * Real.exp (-z) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff (Real.besselK_pos 1 hz).le) (Real.exp_pos _).le
    _ = 2 * R₀ * Real.sqrt (b ^ 2 / Δ ^ 2) * Real.besselK 1 z *
          Real.exp (-(R₀ ^ 2 * Δ / σ₀Sq) * b) := by
        rw [hexp_eq2]

/-- Asymptotic equivalence for the Bessel upcrossing bound: the Bessel upper bound divided by
`mctThresholdEq` tends to `1` as `b → ∞`. -/
theorem mct_cross_fa_asymp {μ₀ η σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) (hη : μ₀ < η) :
    Tendsto (fun b : ℝ ↦
      (2 * r0Param μ₀ σ₀Sq (deltaGap μ₀ η) * Real.sqrt (b ^ 2 / deltaGap μ₀ η ^ 2) *
        Real.besselK 1 (r0Param μ₀ σ₀Sq (deltaGap μ₀ η) ^ 2 * b * deltaGap μ₀ η / σ₀Sq) *
        Real.exp (-(r0Param μ₀ σ₀Sq (deltaGap μ₀ η) ^ 2 * deltaGap μ₀ η / σ₀Sq) * b)) /
      mctThresholdEq μ₀ σ₀Sq (deltaGap μ₀ η) b) atTop (𝓝 1) := by
  let Δ := deltaGap μ₀ η
  let R₀ := r0Param μ₀ σ₀Sq Δ
  have hΔ : 0 < Δ := by dsimp only [Δ]; rw [deltaGap_def]; linarith
  have hR₀ : 0 < R₀ := r0Param_pos μ₀ hσ hΔ
  have hrate : 0 < R₀ ^ 2 * Δ / σ₀Sq := by positivity
  have hx_top : Tendsto (fun b : ℝ ↦ R₀ ^ 2 * b * Δ / σ₀Sq) atTop atTop := by
    have hmul : (fun b : ℝ ↦ R₀ ^ 2 * b * Δ / σ₀Sq) =
        fun b : ℝ ↦ (R₀ ^ 2 * Δ / σ₀Sq) * b := by
      ext b; ring
    rw [hmul]
    exact tendsto_id.const_mul_atTop hrate
  have hlim := (Real.tendsto_sqrt_mul_exp_mul_besselK 1).comp hx_top
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  dsimp only [Function.comp_apply]
  rw [mctThresholdEq_def]
  have hsqrt_num : Real.sqrt (b ^ 2 / Δ ^ 2) = b / Δ := by
    rw [Real.sqrt_div (sq_nonneg b), Real.sqrt_sq hb.le, Real.sqrt_sq hΔ.le]
  have hsqrt_ratio :
      2 * R₀ * (b / Δ) / Real.sqrt (2 * Real.pi * σ₀Sq * b / Δ ^ 3) =
        Real.sqrt (2 * (R₀ ^ 2 * b * Δ / σ₀Sq) / Real.pi) := by
    have hpos_rhs : 0 ≤ Real.sqrt (2 * (R₀ ^ 2 * b * Δ / σ₀Sq) / Real.pi) := Real.sqrt_nonneg _
    have hpos_lhs : 0 ≤ 2 * R₀ * (b / Δ) / Real.sqrt (2 * Real.pi * σ₀Sq * b / Δ ^ 3) := by
      positivity
    rw [← Real.sqrt_sq hpos_lhs, div_pow, Real.sq_sqrt (by positivity)]
    congr 1
    field_simp [hb.ne', hΔ.ne', hσ.ne', Real.pi_ne_zero]
  have hexp_ratio :
      Real.exp (-(R₀ ^ 2 * Δ / σ₀Sq) * b) / Real.exp (-(2 * R₀ ^ 2 * Δ / σ₀Sq) * b) =
        Real.exp (R₀ ^ 2 * b * Δ / σ₀Sq) := by
    rw [← Real.exp_sub]
    congr 1; ring
  calc Real.sqrt (2 * (R₀ ^ 2 * b * Δ / σ₀Sq) / Real.pi) *
          Real.exp (R₀ ^ 2 * b * Δ / σ₀Sq) *
          Real.besselK 1 (R₀ ^ 2 * b * Δ / σ₀Sq)
      = (2 * R₀ * (b / Δ) / Real.sqrt (2 * Real.pi * σ₀Sq * b / Δ ^ 3)) *
          (Real.exp (-(R₀ ^ 2 * Δ / σ₀Sq) * b) /
            Real.exp (-(2 * R₀ ^ 2 * Δ / σ₀Sq) * b)) *
          Real.besselK 1 (R₀ ^ 2 * b * Δ / σ₀Sq) := by rw [hsqrt_ratio, hexp_ratio]
    _ = (2 * R₀ * Real.sqrt (b ^ 2 / Δ ^ 2) * Real.besselK 1 (R₀ ^ 2 * b * Δ / σ₀Sq) *
          Real.exp (-(R₀ ^ 2 * Δ / σ₀Sq) * b)) /
        (Real.sqrt (2 * Real.pi * σ₀Sq * b / Δ ^ 3) *
          Real.exp (-(2 * R₀ ^ 2 * Δ / σ₀Sq) * b)) := by
        rw [hsqrt_num]; ring

end MCTUpcrossBound

/-! ### Theorem 3.3: Threshold calibration, renewal ARL bound, and asymptotic FAR -/

section MCTFalseAlarmTheorem

/-- `mctThresholdEq μ₀ σ₀Sq Δ` is strictly decreasing on `[σ₀Sq / (4 * R₀^2 * Δ), ∞)`. -/
theorem mctThresholdEq_strictAntiOn {μ₀ σ₀Sq Δ : ℝ} (hσ : 0 < σ₀Sq) (hΔ : 0 < Δ) :
    StrictAntiOn (mctThresholdEq μ₀ σ₀Sq Δ)
      (Ici (σ₀Sq / (4 * r0Param μ₀ σ₀Sq Δ ^ 2 * Δ))) := by
  let R₀ := r0Param μ₀ σ₀Sq Δ
  let A := 2 * Real.pi * σ₀Sq / Δ ^ 3
  let c := 2 * R₀ ^ 2 * Δ / σ₀Sq
  let b₀ := σ₀Sq / (4 * R₀ ^ 2 * Δ)
  have hR₀ : 0 < R₀ := r0Param_pos μ₀ hσ hΔ
  have hA : 0 < A := by dsimp only [A]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  have hb₀ : 0 < b₀ := by dsimp only [b₀]; positivity
  have hrew : mctThresholdEq μ₀ σ₀Sq Δ = fun b : ℝ ↦ Real.sqrt (A * b) * Real.exp (-c * b) := by
    ext b; rw [mctThresholdEq_def]; dsimp only [A, c, R₀]; ring_nf
  rw [hrew]
  have hderiv : ∀ b : ℝ, 0 < b →
      HasDerivAt (fun x : ℝ ↦ Real.sqrt (A * x) * Real.exp (-c * x))
        (Real.exp (-c * b) * Real.sqrt A * (1 - 2 * c * b) / (2 * Real.sqrt b)) b := by
    intro b hb
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (A * x))
        (A / (2 * Real.sqrt (A * b))) b := by
      have hlin : HasDerivAt (fun x : ℝ ↦ A * x) A b := by
        simpa using (hasDerivAt_id' b).const_mul A
      have hsq := (Real.hasDerivAt_sqrt (mul_pos hA hb).ne').comp b hlin
      refine hsq.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x)) (-c * Real.exp (-c * b)) b :=
      (((hasDerivAt_id' b).const_mul (-c)).exp).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    rw [Real.sqrt_mul hA.le]
    have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    field_simp [hsA, hsb]
    rw [Real.sq_sqrt hA.le, Real.sq_sqrt hb.le]; ring
  refine strictAntiOn_of_deriv_neg (convex_Ici b₀) ?_ ?_
  · intro b (hb : b₀ ≤ b)
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.sqrt (A * x) * Real.exp (-c * x)) b := by
      fun_prop
    exact hcont.continuousWithinAt
  · rw [interior_Ici]
    intro b (hb : b₀ < b)
    have hb_pos : 0 < b := hb₀.trans hb
    rw [(hderiv b hb_pos).deriv]
    have hneg : 1 - 2 * c * b < 0 := by
      have h1 : 1 < 2 * c * b := by
        have h2c : 2 * c = b₀⁻¹ := by
          dsimp only [c, b₀]; field_simp [hσ.ne', hR₀.ne', hΔ.ne']; ring
        rw [h2c, mul_comm, ← div_eq_mul_inv]
        exact (one_lt_div hb₀).mpr hb
      linarith
    have hden_pos : 0 < 2 * Real.sqrt b := mul_pos two_pos (Real.sqrt_pos.mpr hb_pos)
    have hnum_neg : Real.exp (-c * b) * Real.sqrt A * (1 - 2 * c * b) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hA)) hneg
    exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- As `b → ∞`, `mctThresholdEq μ₀ σ₀Sq Δ b → 0`. -/
theorem tendsto_mctThresholdEq_atTop (μ₀ : ℝ) {σ₀Sq Δ : ℝ} (hσ : 0 < σ₀Sq) (hΔ : 0 < Δ) :
    Tendsto (mctThresholdEq μ₀ σ₀Sq Δ) atTop (𝓝 0) := by
  let R₀ := r0Param μ₀ σ₀Sq Δ
  let A := 2 * Real.pi * σ₀Sq / Δ ^ 3
  let c := 2 * R₀ ^ 2 * Δ / σ₀Sq
  have hR₀ : 0 < R₀ := r0Param_pos μ₀ hσ hΔ
  have hA : 0 < A := by dsimp only [A]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  have hlim_pow : Tendsto (fun b : ℝ ↦ Real.sqrt A / c * ((c * b) * Real.exp (-(c * b))))
      atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc)
    have h2 : (fun x : ℝ ↦ Real.sqrt A / c * ((c * x) ^ 1 * Real.exp (-(c * x)))) =
        fun b : ℝ ↦ Real.sqrt A / c * ((c * b) * Real.exp (-(c * b))) := by
      ext b; simp
    simpa [h2] using h1.const_mul (Real.sqrt A / c)
  refine squeeze_zero' (Eventually.of_forall fun b ↦ ?_) ?_ hlim_pow
  · rw [mctThresholdEq_def]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb1
    rw [mctThresholdEq_def]
    have hb_nn : 0 ≤ b := zero_le_one.trans hb1
    have hrew : Real.sqrt (2 * Real.pi * σ₀Sq * b / Δ ^ 3) = Real.sqrt A * Real.sqrt b := by
      rw [← Real.sqrt_mul hA.le]
      congr 1; dsimp only [A]; ring
    have hsb_le : Real.sqrt b ≤ b := by
      nlinarith [Real.sq_sqrt hb_nn]
    have hexp_eq : -(2 * R₀ ^ 2 * Δ / σ₀Sq) * b = -(c * b) := by
      dsimp only [c]; ring
    rw [hrew, hexp_eq]
    calc Real.sqrt A * Real.sqrt b * Real.exp (-(c * b))
        ≤ Real.sqrt A * b * Real.exp (-(c * b)) := by
          gcongr
      _ = Real.sqrt A / c * ((c * b) * Real.exp (-(c * b))) := by
          field_simp [hc.ne']

/-- Threshold existence, uniqueness, and divergence: for `0 < α` at most the peak
`mctThresholdEq μ₀ σ₀Sq Δ (σ₀Sq / (4 * R₀^2 * Δ))`, there exists a unique
`b ≥ σ₀Sq / (4 * R₀^2 * Δ)` solving `mctThresholdEq μ₀ σ₀Sq Δ b = α`, and any root family on
`Ici (σ₀Sq / (4 * R₀^2 * Δ))` diverges to `atTop` as `α → 0+`. -/
theorem mct_threshold_exists {μ₀ σ₀Sq Δ : ℝ} (hσ : 0 < σ₀Sq) (hΔ : 0 < Δ) :
    (∀ {α : ℝ}, 0 < α →
      α ≤ mctThresholdEq μ₀ σ₀Sq Δ (σ₀Sq / (4 * r0Param μ₀ σ₀Sq Δ ^ 2 * Δ)) →
      ∃! b : ℝ, b ∈ Ici (σ₀Sq / (4 * r0Param μ₀ σ₀Sq Δ ^ 2 * Δ)) ∧
        mctThresholdEq μ₀ σ₀Sq Δ b = α) ∧
    (∀ {b : ℝ → ℝ},
      (∀ᶠ α in 𝓝[>] 0,
        σ₀Sq / (4 * r0Param μ₀ σ₀Sq Δ ^ 2 * Δ) ≤ b α ∧ mctThresholdEq μ₀ σ₀Sq Δ (b α) = α) →
      Tendsto b (𝓝[>] 0) atTop) := by
  let R₀ := r0Param μ₀ σ₀Sq Δ
  let b₀ := σ₀Sq / (4 * R₀ ^ 2 * Δ)
  have hR₀ : 0 < R₀ := r0Param_pos μ₀ hσ hΔ
  have hb₀ : 0 < b₀ := by dsimp only [b₀]; positivity
  have hanti := mctThresholdEq_strictAntiOn (μ₀ := μ₀) hσ hΔ
  have hcont : ContinuousOn (mctThresholdEq μ₀ σ₀Sq Δ) (Ici b₀) := by
    intro b _
    have hfun : mctThresholdEq μ₀ σ₀Sq Δ =
        fun x : ℝ ↦ Real.sqrt (2 * Real.pi * σ₀Sq * x / Δ ^ 3) *
          Real.exp (-(2 * R₀ ^ 2 * Δ / σ₀Sq) * x) := by
      ext x; exact mctThresholdEq_def μ₀ σ₀Sq Δ x
    rw [hfun]
    exact Continuous.continuousWithinAt (by fun_prop)
  refine ⟨?_, ?_⟩
  · intro α hα hα_le
    obtain ⟨B, hB_ge, hB_lt⟩ : ∃ B : ℝ, b₀ ≤ B ∧ mctThresholdEq μ₀ σ₀Sq Δ B < α := by
      have hev := ((tendsto_mctThresholdEq_atTop μ₀ hσ hΔ).eventually (gt_mem_nhds hα)).and
        (eventually_ge_atTop b₀)
      obtain ⟨B, hB⟩ := hev.exists
      exact ⟨B, hB.2, hB.1⟩
    have hivt := intermediate_value_Icc' hB_ge (hcont.mono Icc_subset_Ici_self)
    obtain ⟨b, hb_mem, hb_eq⟩ := hivt ⟨hB_lt.le, hα_le⟩
    refine ⟨b, ⟨hb_mem.1, hb_eq⟩, fun b' ⟨hb', hb'_eq⟩ ↦ ?_⟩
    exact hanti.injOn hb' hb_mem.1 (hb'_eq.trans hb_eq.symm)
  · intro b hb_ev
    rw [tendsto_atTop]
    intro M
    let B := max b₀ M
    have hB_ge : b₀ ≤ B := le_max_left b₀ M
    have hB_pos : 0 < B := hb₀.trans_le hB_ge
    have hα₀ : 0 < mctThresholdEq μ₀ σ₀Sq Δ B := by
      rw [mctThresholdEq_def]
      exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)
    have hlt_ev : ∀ᶠ α in 𝓝[>] 0, α < mctThresholdEq μ₀ σ₀Sq Δ B :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually (gt_mem_nhds hα₀)
    filter_upwards [hb_ev, hlt_ev] with α ⟨hb_ge, hb_eq⟩ hlt
    have hB_lt : B < b α := by
      by_contra hle
      push Not at hle
      have hle' := hanti.antitoneOn hb_ge hB_ge hle
      linarith [hb_eq]
    exact (le_max_right b₀ M).trans hB_lt.le

private lemma mctPartialSum_mem_Ioo_of_lt_twoSidedExitTime {μ₀ η b : ℝ} {k : ℕ} {ω : ℕ → ℝ}
    (hk1 : 1 ≤ k) (hk : (k : WithTop ℕ) < twoSidedExitTime μ₀ η b ω) :
    mctPartialSum μ₀ η k ω ∈ Ioo 0 b := by
  by_contra hnot
  have hle : twoSidedExitTime μ₀ η b ω ≤ (k : WithTop ℕ) :=
    twoSidedExitTime_le_iff.mpr ⟨k, hk1, le_rfl, hnot⟩
  exact absurd hk hle.not_gt

private lemma mctPartialSum_notMem_Ioo_of_twoSidedExitTime_eq {μ₀ η b : ℝ} {n : ℕ} {ω : ℕ → ℝ}
    (hn : twoSidedExitTime μ₀ η b ω = (n : WithTop ℕ)) :
    1 ≤ n ∧ mctPartialSum μ₀ η n ω ∉ Ioo 0 b := by
  have hle : twoSidedExitTime μ₀ η b ω ≤ (n : WithTop ℕ) := hn.le
  obtain ⟨t, ht1, htn, ht_not⟩ := twoSidedExitTime_le_iff.mp hle
  have ht_eq : t = n := by
    by_contra hne
    have hlt : (t : WithTop ℕ) < twoSidedExitTime μ₀ η b ω := by
      rw [hn]; exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne htn hne)
    exact ht_not (mctPartialSum_mem_Ioo_of_lt_twoSidedExitTime ht1 hlt)
  subst ht_eq
  exact ⟨ht1, ht_not⟩

private lemma mctPartialSum_succ (μ₀ η : ℝ) (k : ℕ) (ω : ℕ → ℝ) :
    mctPartialSum μ₀ η (k + 1) ω = mctPartialSum μ₀ η k ω + mctIncrement μ₀ η k ω := by
  rw [mctPartialSum_def, partialSumProcess_succ]

private lemma stoppedValue_mctPartialSum_of_exit_eq {μ₀ η b : ℝ} {n : ℕ} {ω : ℕ → ℝ}
    (hn : twoSidedExitTime μ₀ η b ω = (n : WithTop ℕ)) :
    stoppedValue (mctPartialSum μ₀ η) (twoSidedExitTime μ₀ η b) ω = mctPartialSum μ₀ η n ω := by
  rw [stoppedValue, hn]; rfl

private lemma mctProcess_eq_mctPartialSum_of_lt_twoSidedExitTime {μ₀ η b : ℝ} {k : ℕ}
    {ω : ℕ → ℝ} (hk : (k : WithTop ℕ) < twoSidedExitTime μ₀ η b ω) :
    mctProcess μ₀ η k ω = mctPartialSum μ₀ η k ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : (k : WithTop ℕ) < twoSidedExitTime μ₀ η b ω :=
      lt_trans (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)) hk
    have hmem := mctPartialSum_mem_Ioo_of_lt_twoSidedExitTime (Nat.succ_pos k) hk
    have hsum_pos : 0 < mctPartialSum μ₀ η k ω + mctIncrement μ₀ η k ω := by
      rw [← mctPartialSum_succ]; exact hmem.1
    rw [mctProcess_succ, ih hk', max_eq_left hsum_pos.le, mctPartialSum_succ]

private lemma mctRule_eq_twoSidedExitTime_of_upcross {μ₀ η b : ℝ} (hb : 0 < b) {n : ℕ}
    {ω : ℕ → ℝ} (hn : twoSidedExitTime μ₀ η b ω = (n : WithTop ℕ))
    (hup : b ≤ mctPartialSum μ₀ η n ω) :
    mctRule μ₀ η b ω = (n : WithTop ℕ) := by
  obtain ⟨hn1, _⟩ := mctPartialSum_notMem_Ioo_of_twoSidedExitTime_eq hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn1)
  have hm_lt : (m : WithTop ℕ) < twoSidedExitTime μ₀ η b ω := by
    rw [hn]; exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)
  have hΛ_ge : b ≤ mctProcess μ₀ η (m + 1) ω := by
    rw [mctProcess_succ, mctProcess_eq_mctPartialSum_of_lt_twoSidedExitTime hm_lt,
      ← mctPartialSum_succ, max_eq_left (hb.le.trans hup)]
    exact hup
  refine le_antisymm ?_ ?_
  · rw [mctRule_def, cusumStoppingTime_le_iff]
    exact ⟨m + 1, le_rfl, by rwa [← mctProcess_def]⟩
  · rw [mctRule_def, cusumStoppingTime_def]
    refine le_sInf ?_
    rintro _ ⟨k, hk, rfl⟩
    refine WithTop.coe_le_coe.mpr ?_
    by_contra hlt
    push Not at hlt
    have hk_lt_exit : (k : WithTop ℕ) < twoSidedExitTime μ₀ η b ω := by
      rw [hn]; exact WithTop.coe_lt_coe.mpr hlt
    have hk_lt : mctProcess μ₀ η k ω < b := by
      rw [mctProcess_eq_mctPartialSum_of_lt_twoSidedExitTime hk_lt_exit]
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hb
      · exact (mctPartialSum_mem_Ioo_of_lt_twoSidedExitTime (Nat.pos_of_ne_zero hk0)
          hk_lt_exit).2
    rw [← mctProcess_def] at hk
    exact hk_lt.not_ge hk

private lemma mctRule_eq_add_shift_of_downcross {μ₀ η b : ℝ} (hb : 0 < b) {n : ℕ}
    {ω : ℕ → ℝ} (hn : twoSidedExitTime μ₀ η b ω = (n : WithTop ℕ))
    (hdn : mctPartialSum μ₀ η n ω < b) :
    mctRule μ₀ η b ω = (n : WithTop ℕ) + mctRule μ₀ η b (fun k ↦ ω (n + k)) := by
  obtain ⟨hn1, hnot⟩ := mctPartialSum_notMem_Ioo_of_twoSidedExitTime_eq hn
  have hS_le0 : mctPartialSum μ₀ η n ω ≤ 0 := by
    by_contra hgt
    push Not at hgt
    exact hnot ⟨hgt, hdn⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn1)
  have hm_lt : (m : WithTop ℕ) < twoSidedExitTime μ₀ η b ω := by
    rw [hn]; exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)
  have hΛ_n : mctProcess μ₀ η (m + 1) ω = 0 := by
    rw [mctProcess_succ, mctProcess_eq_mctPartialSum_of_lt_twoSidedExitTime hm_lt,
      ← mctPartialSum_succ, max_eq_right hS_le0]
  have hΛ_lt_le : ∀ k ≤ m + 1, mctProcess μ₀ η k ω < b := by
    intro k hk
    rcases hk.eq_or_lt with rfl | hk_lt
    · rw [hΛ_n]; exact hb
    · have hk_exit : (k : WithTop ℕ) < twoSidedExitTime μ₀ η b ω := by
        rw [hn]; exact WithTop.coe_lt_coe.mpr hk_lt
      rw [mctProcess_eq_mctPartialSum_of_lt_twoSidedExitTime hk_exit]
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hb
      · exact (mctPartialSum_mem_Ioo_of_lt_twoSidedExitTime (Nat.pos_of_ne_zero hk0) hk_exit).2
  have hΛ_shift : ∀ j : ℕ, mctProcess μ₀ η (m + 1 + j) ω =
      mctProcess μ₀ η j (fun k ↦ ω (m + 1 + k)) := by
    intro j
    induction j with
    | zero => simpa using hΛ_n
    | succ j ih =>
      rw [← Nat.add_assoc, mctProcess_succ, ih, mctProcess_succ,
        mctIncrement_apply, mctIncrement_apply, Nat.add_assoc]
  let S₁ : Set ℕ := {t : ℕ | b ≤ mctProcess μ₀ η t ω}
  let S₂ : Set ℕ := {j : ℕ | b ≤ mctProcess μ₀ η j (fun k ↦ ω (m + 1 + k))}
  have hS_eq : S₁ = (fun j ↦ m + 1 + j) '' S₂ := by
    ext t
    refine ⟨fun ht ↦ ?_, ?_⟩
    · have ht_gt : m + 1 < t := by
        by_contra hle
        push Not at hle
        exact (hΛ_lt_le t hle).not_ge ht
      refine ⟨t - (m + 1), ?_, Nat.add_sub_cancel' ht_gt.le⟩
      dsimp only [S₂, mem_ofPred_eq]
      rw [← hΛ_shift (t - (m + 1)), Nat.add_sub_cancel' ht_gt.le]
      exact ht
    · rintro ⟨j, hj, rfl⟩
      dsimp only [S₁, mem_ofPred_eq]
      rw [hΛ_shift j]
      exact hj
  simp_rw [mctRule_def, cusumStoppingTime_def, ← mctProcess_def]
  change sInf ((Nat.cast : ℕ → WithTop ℕ) '' S₁) =
    ((m + 1 : ℕ) : WithTop ℕ) + sInf ((Nat.cast : ℕ → WithTop ℕ) '' S₂)
  rw [hS_eq]
  classical
  by_cases hne : S₂.Nonempty
  · have hs₂_mem := Nat.sInf_mem hne
    have hsInf2 : sInf ((Nat.cast : ℕ → WithTop ℕ) '' S₂) = ((sInf S₂ : ℕ) : WithTop ℕ) := by
      refine le_antisymm (sInf_le (Set.mem_image_of_mem _ hs₂_mem)) (le_sInf ?_)
      rintro _ ⟨j, hj, rfl⟩
      exact WithTop.coe_le_coe.mpr (Nat.sInf_le hj)
    have hsInf1 : sInf ((Nat.cast : ℕ → WithTop ℕ) '' ((fun j ↦ m + 1 + j) '' S₂)) =
        ((m + 1 + sInf S₂ : ℕ) : WithTop ℕ) := by
      refine le_antisymm
        (sInf_le ⟨m + 1 + sInf S₂, Set.mem_image_of_mem _ hs₂_mem, rfl⟩) (le_sInf ?_)
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact WithTop.coe_le_coe.mpr (Nat.add_le_add_left (Nat.sInf_le hj) _)
    rw [hsInf1, hsInf2, Nat.cast_add]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

private lemma coe_nat_eq_some : ∀ n : ℕ, (n : WithTop ℕ) = WithTop.some n
  | 0 => rfl
  | k + 1 => by rw [Nat.cast_succ, coe_nat_eq_some k]; rfl

private lemma twoSidedExitTime_le_mctRule {μ₀ η b : ℝ} (hb : 0 < b) (ω : ℕ → ℝ) :
    twoSidedExitTime μ₀ η b ω ≤ mctRule μ₀ η b ω := by
  cases hτ : mctRule μ₀ η b ω with
  | top => exact le_top
  | coe k =>
    have hk : mctRule μ₀ η b ω = (k : WithTop ℕ) := hτ.trans (coe_nat_eq_some k).symm
    by_contra hgt
    push Not at hgt
    have hk_ge1 : (1 : WithTop ℕ) ≤ (k : WithTop ℕ) := by
      rw [← hk, mctRule_def]; exact one_le_cusumStoppingTime hb ω
    have hk1 : 1 ≤ k := by simpa using hk_ge1
    have hlt_exit : (k : WithTop ℕ) < twoSidedExitTime μ₀ η b ω := by
      rw [coe_nat_eq_some k]; exact hgt
    have hΛ_eq := mctProcess_eq_mctPartialSum_of_lt_twoSidedExitTime hlt_exit
    have hmem := mctPartialSum_mem_Ioo_of_lt_twoSidedExitTime hk1 hlt_exit
    have hge : b ≤ mctProcess μ₀ η k ω := by
      have hne : cusumStoppingTime (mctIncrement μ₀ η) b ω ≠ ⊤ := by
        rw [← mctRule_def, hk]; simp
      have hstopped := stoppedValue_cusumProcess_ge_of_ne_top hne
      rw [stoppedValue, ← mctRule_def, hk] at hstopped
      change b ≤ cusumProcess (mctIncrement μ₀ η) k ω at hstopped
      rwa [mctProcess_def]
    linarith [hmem.2]

/-- Renewal excursion ARL lower bound: for `0 < b`,
`(P (mctUpcrossEvent μ₀ η b))⁻¹ ≤ arl P (mctRule μ₀ η b)`. -/
theorem arl_mctRule_ge_inv_upcross {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {μ₀ η b : ℝ} (hb : 0 < b) :
    ((preChangeMeasure fun _ ↦ P₀) (mctUpcrossEvent μ₀ η b))⁻¹ ≤
      arl (preChangeMeasure fun _ ↦ P₀) (mctRule μ₀ η b) := by
  let P := preChangeMeasure fun _ : ℕ ↦ P₀
  let τ := mctRule μ₀ η b
  let τ' := twoSidedExitTime μ₀ η b
  let U := mctUpcrossEvent μ₀ η b
  change (P U)⁻¹ ≤ arl P τ
  by_cases harl : arl P τ = ⊤
  · simp [harl]
  have hτ'_st : IsStoppingTime obsFiltration τ' := isStoppingTime_twoSidedExitTime μ₀ η b
  have hτ_st : IsStoppingTime obsFiltration τ := isStoppingTime_mctRule μ₀ η b
  let B : ℕ → Set (ℕ → ℝ) := fun n ↦ {ω | τ' ω = (n : WithTop ℕ)}
  let D : ℕ → Set (ℕ → ℝ) := fun n ↦ B n ∩ {ω | mctPartialSum μ₀ η n ω < b}
  let U_n : ℕ → Set (ℕ → ℝ) := fun n ↦ B n ∩ U
  have hB_meas : ∀ n : ℕ, MeasurableSet[obsFiltration n] (B n) := fun n ↦
    hτ'_st.measurableSet_eq n
  have hB_meas' : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦ obsFiltration.le n _ (hB_meas n)
  have hU_meas : MeasurableSet U := measurableSet_mctUpcrossEvent μ₀ η b
  have hS_meas : ∀ n : ℕ, Measurable[obsFiltration n] (mctPartialSum μ₀ η n) := fun n ↦ by
    have heq : mctPartialSum μ₀ η n = fun ω ↦ ∑ k ∈ Finset.range n, (ω k - (μ₀ + η) / 2) :=
      funext (mctPartialSum_apply μ₀ η n)
    rw [heq]
    exact Finset.measurable_sum (Finset.range n) fun k hk ↦
      (measurable_obsFiltration_of_lt (Finset.mem_range.mp hk)).sub measurable_const
  have hD_meas : ∀ n : ℕ, MeasurableSet[obsFiltration n] (D n) := fun n ↦
    (hB_meas n).inter (@measurableSet_lt _ _ _ _ _ (obsFiltration n) _ _ _ _ _
      (hS_meas n) measurable_const)
  have hD_meas' : ∀ n : ℕ, MeasurableSet (D n) := fun n ↦ obsFiltration.le n _ (hD_meas n)
  have hT_null : P {ω | τ' ω = ⊤} = 0 := by
    by_contra hne
    have hsub : {ω | τ' ω = ⊤} ⊆ {ω | τ ω = ⊤} := fun ω (hω : τ' ω = ⊤) ↦
      top_le_iff.mp (hω ▸ twoSidedExitTime_le_mctRule hb ω)
    have h_top : (⊤ : ℝ≥0∞) ≤ arl P τ := by
      calc (⊤ : ℝ≥0∞) = ⊤ * P {ω | τ' ω = ⊤} := (ENNReal.top_mul hne).symm
        _ = ∫⁻ _ in {ω | τ' ω = ⊤}, (⊤ : ℝ≥0∞) ∂P := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ω in {ω | τ' ω = ⊤}, ENat.toENNReal (τ ω) ∂P :=
            setLIntegral_mono' (hτ'_st.measurableSet_eq_top) fun ω hω ↦ by
              have h_top' : ENat.toENNReal (τ ω) = ⊤ :=
                (congrArg ENat.toENNReal (hsub hω)).trans ENat.toENNReal_top
              rw [h_top']
        _ ≤ arl P τ := by
            rw [arl_def]
            exact setLIntegral_le_lintegral _ _
    exact harl (top_le_iff.mp h_top)
  have hne_top_meas : P {ω | τ' ω ≠ ⊤} = 1 := by
    have hcompl : {ω | τ' ω ≠ ⊤} = ({ω | τ' ω = ⊤})ᶜ := rfl
    rw [hcompl, prob_compl_eq_one_iff (hτ'_st.measurableSet_eq_top)]
    exact hT_null
  have hU_sub : U ⊆ {ω | τ' ω ≠ ⊤} := fun _ hω ↦ hω.1
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun m n hmn ↦
    Set.disjoint_left.2 fun ω hm hn ↦ hmn (WithTop.coe_injective (hm.symm.trans hn))
  have hD_disj : Pairwise (Function.onFun Disjoint D) := fun m n hmn ↦
    (hB_disj hmn).mono Set.inter_subset_left Set.inter_subset_left
  have hB_union : (⋃ n : ℕ, B n) = {ω | τ' ω ≠ ⊤} := by
    ext ω; cases h : τ' ω with
    | top => simp [B, h]
    | coe k => simp [B, h]
  have hU_union : (⋃ n : ℕ, U_n n) = U := by
    ext ω
    simp only [U_n, mem_iUnion, mem_inter_iff]
    refine ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ?_⟩
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp h.1
    exact ⟨n, hn, h⟩
  have hD_union_eq : (⋃ n : ℕ, D n) ∪ U = {ω | τ' ω ≠ ⊤} := by
    ext ω
    simp only [mem_union, mem_iUnion, D, B, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨n, hn, _⟩ | h)
      · rw [hn]; exact WithTop.coe_ne_top
      · exact h.1
    · intro hne
      obtain ⟨n, hn'⟩ := Option.ne_none_iff_exists'.mp hne
      have hn : τ' ω = (n : WithTop ℕ) := hn'.trans (coe_nat_eq_some n).symm
      have hn_ex : twoSidedExitTime μ₀ η b ω = (n : WithTop ℕ) := hn
      by_cases hup : b ≤ mctPartialSum μ₀ η n ω
      · right
        refine ⟨by rw [hn_ex]; simp, ?_⟩
        rwa [stoppedValue_mctPartialSum_of_exit_eq hn_ex]
      · left
        exact ⟨n, hn, lt_of_not_ge hup⟩
  have hDU_disj : Disjoint (⋃ n : ℕ, D n) U := by
    rw [Set.disjoint_left]
    rintro ω hD hU
    rw [mem_iUnion] at hD
    obtain ⟨n, hn, hlt⟩ := hD
    have hge : b ≤ mctPartialSum μ₀ η n ω :=
      (stoppedValue_mctPartialSum_of_exit_eq hn) ▸ hU.2
    exact hlt.not_ge hge
  have hsum_PD_PU : (∑' n : ℕ, P (D n)) + P U = 1 := by
    rw [← measure_iUnion hD_disj hD_meas',
      ← measure_union hDU_disj hU_meas,
      hD_union_eq, hne_top_meas]
  have hshift_indep : ∀ n : ℕ,
      Indep (obsFiltration n)
        (MeasurableSpace.comap (fun (ω : ℕ → ℝ) (k : ℕ) ↦ ω (n + k)) inferInstance) P := by
    intro n
    let m : ℕ → MeasurableSpace (ℕ → ℝ) := fun k ↦
      MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω k) inferInstance
    have hm_le : ∀ k : ℕ, m k ≤ MeasurableSpace.pi := fun k ↦
      (measurable_pi_apply k).comap_le
    have hm_ind : iIndep m P :=
      (iIndepFun_iff_iIndep _ _ _).mp (iIndepFun_preChangeMeasure fun _ ↦ P₀)
    have hdisj := indep_iSup_of_disjoint hm_le hm_ind (Set.Iio_disjoint_Ici (a := n) le_rfl)
    have hobs_le : obsFiltration n ≤ ⨆ k ∈ Iio n, m k := by
      rw [obsFiltration_def, prefixFiltration_def]
      exact iSup_le fun k ↦ iSup_le fun hk ↦ le_iSup₂ (f := fun k _ ↦ m k) k hk
    have htail_le : MeasurableSpace.comap (fun (ω : ℕ → ℝ) (k : ℕ) ↦ ω (n + k)) inferInstance ≤
        ⨆ k ∈ Ici n, m k := by
      change MeasurableSpace.comap (fun (ω : ℕ → ℝ) (k : ℕ) ↦ ω (n + k)) MeasurableSpace.pi ≤
        ⨆ k ∈ Ici n, m k
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun k ↦ ?_
      rw [MeasurableSpace.comap_comp]
      exact le_iSup₂ (f := fun j _ ↦ m j) (n + k) (Nat.le_add_right n k)
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hdisj htail_le) hobs_le
  have hshift_int : ∀ n : ℕ,
      ∫⁻ ω in D n, ENat.toENNReal (τ (fun k ↦ ω (n + k))) ∂P = P (D n) * arl P τ := by
    intro n
    let g : (ℕ → ℝ) → ℝ≥0∞ := fun ω ↦ ENat.toENNReal (τ (fun k ↦ ω (n + k)))
    have hφ_meas : Measurable (fun (ω : ℕ → ℝ) (k : ℕ) ↦ ω (n + k)) :=
      Measurable.of_eval fun k ↦ measurable_pi_apply (n + k)
    have hτ_enn : Measurable (fun y : ℕ → ℝ ↦ ENat.toENNReal (τ y)) :=
      (measurable_of_countable _).comp hτ_st.measurable'
    have hg_tail :
        Measurable[MeasurableSpace.comap (fun (ω : ℕ → ℝ) (k : ℕ) ↦ ω (n + k)) inferInstance]
          g :=
      hτ_enn.comp (Measurable.of_comap_le le_rfl)
    have hf_meas : Measurable[obsFiltration n] ((D n).indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
      measurable_const.indicator (hD_meas n)
    have hprod : ∫⁻ ω, ((D n).indicator (fun _ ↦ (1 : ℝ≥0∞))) ω * g ω ∂P =
        (∫⁻ ω, (D n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P) * ∫⁻ ω, g ω ∂P :=
      lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        (obsFiltration.le n) hφ_meas.comap_le (hshift_indep n) hf_meas hg_tail
    have hlhs : ∫⁻ ω in D n, g ω ∂P =
        ∫⁻ ω, ((D n).indicator (fun _ ↦ (1 : ℝ≥0∞))) ω * g ω ∂P := by
      rw [← lintegral_indicator (hD_meas' n)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ D n <;> simp [hω]
    have hmap_shift : P.map (fun (ω : ℕ → ℝ) (k : ℕ) ↦ ω (n + k)) = P := by
      simpa only [P, preChangeMeasure_def] using
        Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ P₀)
          (f := fun k : ℕ ↦ n + k) fun _ _ h ↦ Nat.add_left_cancel h
    have hrhs_g : ∫⁻ ω, g ω ∂P = arl P τ := by
      rw [arl_def]
      nth_rw 2 [← hmap_shift]
      exact (lintegral_map hτ_enn hφ_meas).symm
    rw [hlhs, hprod, lintegral_indicator (hD_meas' n), setLIntegral_one, hrhs_g]
  have harl_eq_pieces : ∀ n : ℕ,
      ∫⁻ ω in B n, ENat.toENNReal (τ ω) ∂P =
        (∫⁻ ω in B n, ENat.toENNReal (τ' ω) ∂P) + P (D n) * arl P τ := by
    intro n
    have hdisj_n : Disjoint (U_n n) (D n) := by
      rw [Set.disjoint_left]
      rintro ω ⟨_, hUω⟩ ⟨hn, hlt⟩
      have hge : b ≤ mctPartialSum μ₀ η n ω :=
        (stoppedValue_mctPartialSum_of_exit_eq hn) ▸ hUω.2
      exact hlt.not_ge hge
    have hunion_n : B n = U_n n ∪ D n := by
      ext ω
      simp only [U_n, D, mem_union, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun hn ↦ ?_, ?_⟩
      · by_cases hup : b ≤ mctPartialSum μ₀ η n ω
        · left
          have hn' : twoSidedExitTime μ₀ η b ω = (n : WithTop ℕ) := hn
          refine ⟨hn, by rw [hn']; simp, ?_⟩
          rwa [stoppedValue_mctPartialSum_of_exit_eq hn']
        · right; exact ⟨hn, lt_of_not_ge hup⟩
      · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    have hUn_meas : MeasurableSet (U_n n) := (hB_meas' n).inter hU_meas
    have hU_piece : ∫⁻ ω in U_n n, ENat.toENNReal (τ ω) ∂P =
        ∫⁻ ω in U_n n, ENat.toENNReal (τ' ω) ∂P := by
      refine setLIntegral_congr_fun hUn_meas fun ω ⟨hn, hUω⟩ ↦ ?_
      have hn' : twoSidedExitTime μ₀ η b ω = (n : WithTop ℕ) := hn
      have hge : b ≤ mctPartialSum μ₀ η n ω :=
        (stoppedValue_mctPartialSum_of_exit_eq hn') ▸ hUω.2
      dsimp only [τ, τ']
      rw [mctRule_eq_twoSidedExitTime_of_upcross hb hn' hge, hn']
    have hD_piece : ∫⁻ ω in D n, ENat.toENNReal (τ ω) ∂P =
        (∫⁻ ω in D n, ENat.toENNReal (τ' ω) ∂P) + P (D n) * arl P τ := by
      have hD_fun : ∀ ω ∈ D n,
          ENat.toENNReal (τ ω) =
            ENat.toENNReal (τ' ω) + ENat.toENNReal (τ (fun k ↦ ω (n + k))) := by
        intro ω ⟨hn, hlt⟩
        have hn' : twoSidedExitTime μ₀ η b ω = (n : WithTop ℕ) := hn
        dsimp only [τ, τ']
        rw [mctRule_eq_add_shift_of_downcross hb hn' hlt, hn']
        exact ENat.toENNReal_add (n : ℕ∞) _
      have hτ'_enn : Measurable (fun ω : ℕ → ℝ ↦ ENat.toENNReal (τ' ω)) :=
        (measurable_of_countable _).comp hτ'_st.measurable'
      rw [setLIntegral_congr_fun (hD_meas' n) hD_fun,
        lintegral_add_left hτ'_enn, hshift_int n]
    rw [hunion_n, lintegral_union (hD_meas' n) hdisj_n,
      lintegral_union (hD_meas' n) hdisj_n, hU_piece, hD_piece, add_assoc]
  have harl_eq_sum :
      arl P τ = (∫⁻ ω in {ω | τ' ω ≠ ⊤}, ENat.toENNReal (τ' ω) ∂P) +
        (∑' n : ℕ, P (D n)) * arl P τ := by
    have harl_restrict : arl P τ = ∫⁻ ω in {ω | τ' ω ≠ ⊤}, ENat.toENNReal (τ ω) ∂P := by
      have h_ae_set : ({ω | τ' ω ≠ ⊤} : Set (ℕ → ℝ)) =ᵐ[P] univ := by
        rw [ae_eq_univ, Set.compl_ofPred]
        simpa only [not_not] using hT_null
      rw [arl_def, ← setLIntegral_univ]
      exact (setLIntegral_congr h_ae_set).symm
    nth_rw 1 [harl_restrict]
    rw [← hB_union, lintegral_iUnion hB_meas' hB_disj]
    simp_rw [harl_eq_pieces]
    rw [_root_.tsum_add, ← lintegral_iUnion hB_meas' hB_disj, hB_union, ENNReal.tsum_mul_right]
  have hτ'_ge_one : 1 ≤ ∫⁻ ω in {ω | τ' ω ≠ ⊤}, ENat.toENNReal (τ' ω) ∂P := by
    calc (1 : ℝ≥0∞) = P {ω | τ' ω ≠ ⊤} := hne_top_meas.symm
      _ = ∫⁻ _ in {ω | τ' ω ≠ ⊤}, (1 : ℝ≥0∞) ∂P := (setLIntegral_one _).symm
      _ ≤ ∫⁻ ω in {ω | τ' ω ≠ ⊤}, ENat.toENNReal (τ' ω) ∂P := by
          refine setLIntegral_mono' hτ'_st.measurableSet_eq_top.compl fun ω _ ↦ ?_
          exact ENat.toENNReal_one.symm.trans_le
            (ENat.toENNReal_mono (one_le_twoSidedExitTime μ₀ η b ω))
  have harl_split : arl P τ = (∑' n : ℕ, P (D n)) * arl P τ + P U * arl P τ := by
    calc arl P τ = 1 * arl P τ := (one_mul _).symm
      _ = ((∑' n : ℕ, P (D n)) + P U) * arl P τ := by rw [hsum_PD_PU]
      _ = (∑' n : ℕ, P (D n)) * arl P τ + P U * arl P τ := add_mul _ _ _
  have hD_mul_ne_top : (∑' n : ℕ, P (D n)) * arl P τ ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ harl
    have hle : ∑' n : ℕ, P (D n) ≤ 1 := hsum_PD_PU ▸ le_self_add
    exact (hle.trans_lt ENNReal.one_lt_top).ne
  have h1_le : 1 ≤ P U * arl P τ := by
    have hle : (∑' n : ℕ, P (D n)) * arl P τ + 1 ≤
        (∑' n : ℕ, P (D n)) * arl P τ + P U * arl P τ := by
      calc (∑' n : ℕ, P (D n)) * arl P τ + 1
          = 1 + (∑' n : ℕ, P (D n)) * arl P τ := add_comm _ _
        _ ≤ (∫⁻ ω in {ω | τ' ω ≠ ⊤}, ENat.toENNReal (τ' ω) ∂P) +
              (∑' n : ℕ, P (D n)) * arl P τ := add_le_add_left hτ'_ge_one _
        _ = arl P τ := harl_eq_sum.symm
        _ = (∑' n : ℕ, P (D n)) * arl P τ + P U * arl P τ := harl_split
    exact (ENNReal.add_le_add_iff_left hD_mul_ne_top).mp hle
  by_cases hPU : P U = 0
  · simp [hPU] at h1_le
  · rwa [ENNReal.inv_le_iff_le_mul (fun _ ↦ hPU) (fun h ↦ absurd h (measure_ne_top P U))]

/-- False-alarm-rate bound in terms of the upward crossing probability: for `0 < b`,
`far (fun _ ↦ P₀) (mctRule μ₀ η b) ≤ (preChangeMeasure fun _ ↦ P₀) (mctUpcrossEvent μ₀ η b)`. -/
theorem far_mctRule_le_upcross {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {μ₀ η b : ℝ} (hb : 0 < b) :
    far (fun _ ↦ P₀) (mctRule μ₀ η b) ≤
      (preChangeMeasure fun _ ↦ P₀) (mctUpcrossEvent μ₀ η b) := by
  rw [far_def, ← ENNReal.inv_le_inv, inv_inv]
  exact arl_mctRule_ge_inv_upcross hb

/-- Asymptotic false-alarm-rate control for `mctRule`: if `b α → ∞` solves
`mctThresholdEq μ₀ σ₀Sq Δ (b α) = α` near `0+`, then for every `ε > 0`, eventually as `α → 0+`,
`far (fun _ ↦ P₀) (mctRule μ₀ η (b α)) ≤ ENNReal.ofReal ((1 + ε) * α)`. -/
theorem mct_fa {P₀ : Measure ℝ} [IsProbabilityMeasure P₀] {μ₀ η σ₀Sq : ℝ}
    (hsupp : ∀ᵐ x ∂P₀, x ∈ Icc (0 : ℝ) 1)
    (hmean : ∫ x, x ∂P₀ = μ₀) (hvar : variance id P₀ = σ₀Sq)
    (hσ : 0 < σ₀Sq) (hη : μ₀ < η) (hη1 : η ≤ 1)
    {b : ℝ → ℝ}
    (hb_eq : ∀ᶠ α in 𝓝[>] 0, mctThresholdEq μ₀ σ₀Sq (deltaGap μ₀ η) (b α) = α)
    (hb_lim : Tendsto b (𝓝[>] 0) atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α in 𝓝[>] 0,
      far (fun _ ↦ P₀) (mctRule μ₀ η (b α)) ≤ ENNReal.ofReal ((1 + ε) * α) := by
  let Δ := deltaGap μ₀ η
  let R₀ := r0Param μ₀ σ₀Sq Δ
  let U : ℝ → ℝ := fun y ↦
    2 * R₀ * Real.sqrt (y ^ 2 / Δ ^ 2) * Real.besselK 1 (R₀ ^ 2 * y * Δ / σ₀Sq) *
      Real.exp (-(R₀ ^ 2 * Δ / σ₀Sq) * y)
  have hratio : Tendsto (fun α : ℝ ↦ U (b α) / mctThresholdEq μ₀ σ₀Sq Δ (b α))
      (𝓝[>] 0) (𝓝 1) :=
    (mct_cross_fa_asymp hσ hη).comp hb_lim
  have hratio_le : ∀ᶠ α in 𝓝[>] 0, U (b α) / mctThresholdEq μ₀ σ₀Sq Δ (b α) ≤ 1 + ε :=
    hratio.eventually (ge_mem_nhds (by linarith))
  have hb_pos : ∀ᶠ α in 𝓝[>] 0, 0 < b α := hb_lim.eventually (eventually_gt_atTop 0)
  have hα_pos : ∀ᶠ α in 𝓝[>] 0, (0 : ℝ) < α := self_mem_nhdsWithin
  filter_upwards [hb_eq, hratio_le, hb_pos, hα_pos] with α hα_eq hrat hbα hα
  have hfar : far (fun _ ↦ P₀) (mctRule μ₀ η (b α)) ≤
      (preChangeMeasure fun _ ↦ P₀) (mctUpcrossEvent μ₀ η (b α)) :=
    far_mctRule_le_upcross hbα
  have hmeas_eq : (preChangeMeasure fun _ ↦ P₀) (mctUpcrossEvent μ₀ η (b α)) =
      ENNReal.ofReal ((preChangeMeasure fun _ ↦ P₀).real (mctUpcrossEvent μ₀ η (b α))) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hreal : (preChangeMeasure fun _ ↦ P₀).real (mctUpcrossEvent μ₀ η (b α)) ≤
      (1 + ε) * α := by
    calc (preChangeMeasure fun _ ↦ P₀).real (mctUpcrossEvent μ₀ η (b α))
        ≤ U (b α) := mct_cross_fa hsupp hmean hvar hσ hη hη1 hbα
      _ = (U (b α) / mctThresholdEq μ₀ σ₀Sq Δ (b α)) * α := by
          rw [hα_eq, div_mul_cancel₀ _ hα.ne']
      _ ≤ (1 + ε) * α := mul_le_mul_of_nonneg_right hrat hα.le
  exact hfar.trans (hmeas_eq ▸ ENNReal.ofReal_le_ofReal hreal)

/-- First-order threshold asymptotic: for any threshold family `b α → ∞` solving
`mctThresholdEq μ₀ σ₀Sq Δ (b α) = α`, `b α / (mctThresholdApprox σ₀Sq Δ α / R₀^2) → 1` as
`α → 0+`. -/
theorem thr_set2 {μ₀ σ₀Sq Δ : ℝ} (hσ : 0 < σ₀Sq) (hΔ : 0 < Δ)
    {b : ℝ → ℝ}
    (hb_eq : ∀ᶠ α in 𝓝[>] 0, mctThresholdEq μ₀ σ₀Sq Δ (b α) = α)
    (hb_lim : Tendsto b (𝓝[>] 0) atTop) :
    Tendsto (fun α : ℝ ↦ b α / (mctThresholdApprox σ₀Sq Δ α / r0Param μ₀ σ₀Sq Δ ^ 2))
      (𝓝[>] 0) (𝓝 1) := by
  let R₀ := r0Param μ₀ σ₀Sq Δ
  let A := 2 * Real.pi * σ₀Sq / Δ ^ 3
  let c := 2 * R₀ ^ 2 * Δ / σ₀Sq
  have hR₀ : 0 < R₀ := r0Param_pos μ₀ hσ hΔ
  have hA : 0 < A := by dsimp only [A]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlogA_div : Tendsto (fun x : ℝ ↦ Real.log A / (2 * c * x)) atTop (𝓝 0) := by
    have hmul : (fun x : ℝ ↦ Real.log A / (2 * c * x)) =
        fun x : ℝ ↦ (Real.log A / (2 * c)) * x⁻¹ := by
      ext x; ring
    rw [hmul]
    simpa using tendsto_inv_atTop_zero.const_mul (Real.log A / (2 * c))
  have hsub_lim : Tendsto (fun α : ℝ ↦
      1 - (Real.log A / (2 * c * b α) + (Real.log (b α) / b α) / (2 * c)))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 := (hlogA_div.comp hb_lim).add ((hlog_div.comp hb_lim).div_const (2 * c))
    simpa using tendsto_const_nhds.sub h1
  have hev_eq : ∀ᶠ α in 𝓝[>] 0,
      (mctThresholdApprox σ₀Sq Δ α / R₀ ^ 2) / b α =
        1 - (Real.log A / (2 * c * b α) + (Real.log (b α) / b α) / (2 * c)) := by
    have hα_pos : ∀ᶠ α in 𝓝[>] 0, (0 : ℝ) < α := self_mem_nhdsWithin
    have hα_lt : ∀ᶠ α : ℝ in 𝓝[>] 0, α < 1 :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually
        (gt_mem_nhds (one_pos : (0 : ℝ) < 1))
    have hb_pos : ∀ᶠ α in 𝓝[>] 0, 0 < b α := hb_lim.eventually (eventually_gt_atTop 0)
    filter_upwards [hb_eq, hα_pos, hα_lt, hb_pos] with α hα_eq hα hα1 hbα
    have hAb : 0 < A * b α := mul_pos hA hbα
    have hsqrt_pos : 0 < Real.sqrt (A * b α) := Real.sqrt_pos.mpr hAb
    have heq : Real.sqrt (A * b α) * Real.exp (-c * b α) = α := by
      calc Real.sqrt (A * b α) * Real.exp (-c * b α)
          = mctThresholdEq μ₀ σ₀Sq Δ (b α) := by
            rw [mctThresholdEq_def]; dsimp only [A, c, R₀]; ring_nf
        _ = α := hα_eq
    have hlog := congrArg Real.log heq
    rw [Real.log_mul hsqrt_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_sqrt hAb.le,
      Real.log_mul hA.ne' hbα.ne'] at hlog
    have hlog_neg : Real.log α < 0 := Real.log_neg hα hα1
    have happrox : mctThresholdApprox σ₀Sq Δ α / R₀ ^ 2 = |Real.log α| / c := by
      rw [mctThresholdApprox_def]
      dsimp only [c]; field_simp [hσ.ne', hR₀.ne', hΔ.ne']
    rw [happrox, abs_of_neg hlog_neg]
    have hneg_log : -Real.log α = c * b α - (Real.log A + Real.log (b α)) / 2 := by linarith
    rw [hneg_log]
    field_simp [hc.ne', hbα.ne']
  have hinv_lim : Tendsto (fun α : ℝ ↦ (mctThresholdApprox σ₀Sq Δ α / R₀ ^ 2) / b α)
      (𝓝[>] 0) (𝓝 1) :=
    hsub_lim.congr' (hev_eq.mono fun _ h ↦ h.symm)
  have hinv : Tendsto (fun α : ℝ ↦ ((mctThresholdApprox σ₀Sq Δ α / R₀ ^ 2) / b α)⁻¹)
      (𝓝[>] 0) (𝓝 1⁻¹) :=
    hinv_lim.inv₀ one_ne_zero
  simpa only [inv_one, inv_div] using hinv

/-- Closed-form threshold approximation `b̃_α / R₀^2 = σ₀^2 * |ln α| / (2 * R₀^2 * Δ)`. -/
theorem thrsh_set_3 (μ₀ σ₀Sq Δ α : ℝ) :
    mctThresholdApprox σ₀Sq Δ α / r0Param μ₀ σ₀Sq Δ ^ 2 =
      σ₀Sq * |Real.log α| / (2 * r0Param μ₀ σ₀Sq Δ ^ 2 * Δ) := by
  rw [mctThresholdApprox_def]
  ring

end MCTFalseAlarmTheorem

end Papers.arxiv_2108_11348
