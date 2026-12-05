module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "Asymptotics of some integrals
   involving modified Bessel and hyper-Bessel functions", arXiv:2102.02663,
   https://arxiv.org/abs/2102.02663. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Turan
public import Papers.arxiv_2102_02663.Defs
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Section 3 Infrastructure: Monotonicity, Connection Series, and Polynomial Engine

This module provides the Section 3 analytical and algebraic infrastructure for R. B. Paris,
*Asymptotics of some integrals involving modified Bessel and hyper-Bessel functions*
(`arXiv:2102.02663`):

- Monotonicity and derivative formulas for the `\mathcal{K}_n` integrand and phase map
  `\psi_K(x) = x + \log(2 (x/2)^\nu K_\nu(x) / \Gamma(\nu))` (`\nu > 1/2`), together with its
  global inverse `invPsiK` and the Laplace change-of-variables reduction.
- The convergent connection decomposition of `2 (x/2)^\nu K_\nu(x) / \Gamma(\nu)` in terms of
  real-analytic `{}_0F_1` series for non-integer `\nu`.
- A computable kernel-reducible bivariate polynomial engine over `ℚ[c, y]` represented via
  normalized `ℤ × ℕ` pairs for `decide`-verified Puiseux inversion in
  `Papers.arxiv-2102.02663.ModifiedBesselK`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2102_02663

/-! ### 1. Monotonicity, Phase Map `\psi_K`, and Change of Variables -/

/-- Schläfli-type integral representation for `K_\nu(x) - K_{\nu - 1}(x)` (`main.tex:211`). -/
theorem besselK_sub_besselK_pred_eq_integral (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.besselK ν x - Real.besselK (ν - 1) x =
      ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-x * Real.cosh t) * (Real.cosh (ν * t) - Real.cosh ((ν - 1) * t)) := by
  rw [Real.besselK_def, Real.besselK_def,
    ← integral_sub (Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν hx)
      (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (ν - 1) hx)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

/-- Positivity `0 < K_\nu(x) - K_{\nu - 1}(x)` for `1 / 2 < \nu` and `0 < x` (`main.tex:209`). -/
theorem besselK_sub_besselK_pred_pos {ν x : ℝ} (hν : 1 / 2 < ν) (hx : 0 < x) :
    0 < Real.besselK ν x - Real.besselK (ν - 1) x := by
  have habs : |ν - 1| < |ν| := by
    rw [abs_lt]
    constructor <;> cases abs_cases ν <;> linarith
  exact sub_pos.mpr (Real.besselK_lt_besselK_of_abs_lt habs hx)

/-- Derivative of `mathcalKIntegrand \nu` on `(0, \infty)` (`main.tex:209`). -/
theorem hasDerivAt_mathcalKIntegrand {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    HasDerivAt (mathcalKIntegrand ν)
      (2 * Real.exp x * (x / 2) ^ ν * (Real.besselK ν x - Real.besselK (ν - 1) x) /
        Real.Gamma ν) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp t) (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t : ℝ ↦ (t / 2) ^ ν) (ν * (x / 2) ^ (ν - 1) * (1 / 2)) x :=
    (HasDerivAt.rpow_const ((hasDerivAt_id x).div_const 2) (Or.inl (half_pos hx).ne')).congr_deriv
      (by simp only [id_eq]; ring)
  have h3 := Real.hasDerivAt_besselK ν hx
  have hmul := ((h1.mul h2).mul h3).const_mul (2 : ℝ) |>.div_const (Real.Gamma ν)
  have hrec := Real.besselK_add_one_sub_besselK_sub_one ν hx
  have hpow' : (x / 2) ^ (ν - 1) = 2 / x * (x / 2) ^ ν := by
    rw [Real.rpow_sub (half_pos hx), Real.rpow_one]; field_simp [hx.ne']
  have hK1 : Real.besselK (ν + 1) x = Real.besselK (ν - 1) x + 2 * ν / x * Real.besselK ν x := by
    linarith [hrec]
  refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.mul_apply]; rw [mathcalKIntegrand_apply]; ring
  · dsimp only [Pi.mul_apply]; rw [hpow', hK1]; field_simp [hx.ne']; ring

/-- Strict monotonicity of `mathcalKIntegrand \nu` on `(0, \infty)` for `1 / 2 < \nu`. -/
theorem strictMonoOn_mathcalKIntegrand {ν : ℝ} (hν : 1 / 2 < ν) :
    StrictMonoOn (mathcalKIntegrand ν) (Set.Ioi 0) := by
  have hν0 : 0 < ν := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_mathcalKIntegrand ν) fun x hx ↦ ?_
  have hx0 : 0 < x := by simpa using hx
  rw [(hasDerivAt_mathcalKIntegrand hν0 hx0).deriv]
  have hG : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν0
  have hp : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (half_pos hx0) ν
  have hsub := besselK_sub_besselK_pred_pos hν hx0
  positivity

/-- For `1 / 2 < \nu` and `0 < x`, `1 < mathcalKIntegrand \nu x`. -/
theorem one_lt_mathcalKIntegrand {ν x : ℝ} (hν : 1 / 2 < ν) (hx : 0 < x) :
    1 < mathcalKIntegrand ν x := by
  have hν0 : 0 < ν := by linarith
  have hhalf : 0 < x / 2 := half_pos hx
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), mathcalKIntegrand ν t < mathcalKIntegrand ν (x / 2) :=
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hhalf)) fun t ht ↦
      strictMonoOn_mathcalKIntegrand hν ht.1 hhalf ht.2
  have hle : 1 ≤ mathcalKIntegrand ν (x / 2) :=
    le_of_tendsto (tendsto_mathcalKIntegrand_nhdsGT_zero hν0) (hev.mono fun _ h ↦ h.le)
  exact hle.trans_lt (strictMonoOn_mathcalKIntegrand hν hhalf hx (half_lt_self hx))

/-- Continuous extension of `mathcalKIntegrand \nu` to `[0, \infty)` taking value `1` at `0`. -/
def mathcalKIntegrandExt (ν x : ℝ) : ℝ :=
  if 0 < x then mathcalKIntegrand ν x else 1

/-- Unfolds `mathcalKIntegrandExt`. -/
theorem mathcalKIntegrandExt_def :
    mathcalKIntegrandExt = fun ν x ↦ if 0 < x then mathcalKIntegrand ν x else 1 := by rfl

/-- Pointwise evaluation of `mathcalKIntegrandExt`. -/
@[simp, grind =]
theorem mathcalKIntegrandExt_apply (ν x : ℝ) :
    mathcalKIntegrandExt ν x = if 0 < x then mathcalKIntegrand ν x else 1 := by rfl

/-- Strict monotonicity of `mathcalKIntegrandExt \nu` on `[0, \infty)` for `1 / 2 < \nu`. -/
theorem strictMonoOn_mathcalKIntegrandExt {ν : ℝ} (hν : 1 / 2 < ν) :
    StrictMonoOn (mathcalKIntegrandExt ν) (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (mem_Ici.mp ha) with rfl | ha0
  · rw [mathcalKIntegrandExt_apply, mathcalKIntegrandExt_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hab h)]
    exact one_lt_mathcalKIntegrand hν hab
  · have hb0 : 0 < b := ha0.trans hab
    simpa [mathcalKIntegrandExt_apply, ha0, hb0] using
      strictMonoOn_mathcalKIntegrand hν ha0 hb0 hab

/-- Phase map `\psi_K(x) = x + \log(2 (x/2)^\nu K_\nu(x) / \Gamma(\nu))` (`main.tex:213`). -/
def psiK (ν x : ℝ) : ℝ :=
  x + Real.log (2 * (x / 2) ^ ν * Real.besselK ν x / Real.Gamma ν)

/-- Unfolds `psiK`. -/
theorem psiK_def :
    psiK = fun ν x ↦ x + Real.log (2 * (x / 2) ^ ν * Real.besselK ν x / Real.Gamma ν) := by rfl

/-- Pointwise evaluation of `psiK`. -/
@[simp, grind =]
theorem psiK_apply (ν x : ℝ) :
    psiK ν x = x + Real.log (2 * (x / 2) ^ ν * Real.besselK ν x / Real.Gamma ν) := by rfl

/-- For `0 < \nu` and `0 < x`, `psiK \nu x = Real.log (mathcalKIntegrand \nu x)`. -/
theorem psiK_eq_log_mathcalKIntegrand {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    psiK ν x = Real.log (mathcalKIntegrand ν x) := by
  have hG : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  have hK : 0 < Real.besselK ν x := Real.besselK_pos ν hx
  have hp : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (half_pos hx) ν
  have hpos : 0 < 2 * (x / 2) ^ ν * Real.besselK ν x / Real.Gamma ν := by positivity
  rw [psiK_apply, mathcalKIntegrand_apply,
    show x + Real.log (2 * (x / 2) ^ ν * Real.besselK ν x / Real.Gamma ν) =
      Real.log (Real.exp x) + Real.log (2 * (x / 2) ^ ν * Real.besselK ν x / Real.Gamma ν) by
      rw [Real.log_exp],
    ← Real.log_mul (Real.exp_pos x).ne' hpos.ne']
  congr 1; ring

/-- Derivative formula `1 - K_{\nu - 1}(x) / K_\nu(x)` for `\psi_K'(x)`. -/
def psiKDeriv (ν x : ℝ) : ℝ :=
  1 - Real.besselK (ν - 1) x / Real.besselK ν x

/-- Unfolds `psiKDeriv`. -/
theorem psiKDeriv_def :
    psiKDeriv = fun ν x ↦ 1 - Real.besselK (ν - 1) x / Real.besselK ν x := by rfl

/-- Pointwise evaluation of `psiKDeriv`. -/
@[simp, grind =]
theorem psiKDeriv_apply (ν x : ℝ) :
    psiKDeriv ν x = 1 - Real.besselK (ν - 1) x / Real.besselK ν x := by rfl

/-- Positivity `0 < psiKDeriv \nu x` for `1 / 2 < \nu` and `0 < x`. -/
theorem psiKDeriv_pos {ν x : ℝ} (hν : 1 / 2 < ν) (hx : 0 < x) :
    0 < psiKDeriv ν x := by
  have hK : 0 < Real.besselK ν x := Real.besselK_pos ν hx
  rw [psiKDeriv_apply, sub_pos, div_lt_one hK]
  linarith [besselK_sub_besselK_pred_pos hν hx]

/-- Limit `psiKDeriv \nu x \to 1` as `x \to 0^+` for `1 / 2 < \nu` with `\nu \ne 1`. -/
theorem tendsto_psiKDeriv_nhdsGT_zero {ν : ℝ} (hν : 1 / 2 < ν) (hν1 : ν ≠ 1) :
    Tendsto (psiKDeriv ν) (𝓝[>] 0) (𝓝 1) := by
  have hν0 : 0 < ν := by linarith
  have hμ : 0 < |ν - 1| := abs_pos.mpr (sub_ne_zero.mpr hν1)
  have hlt : |ν - 1| < ν := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h1 := Real.tendsto_rpow_mul_besselK_nhdsGT_zero hμ
  have h2 := Real.tendsto_rpow_mul_besselK_nhdsGT_zero hν0
  have hden_ne : (2 : ℝ) ^ (ν - 1) * Real.Gamma ν ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two _).ne' (Real.Gamma_pos_of_pos hν0).ne'
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (ν - |ν - 1|)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (ν - |ν - 1|)) 0 :=
      (Real.continuous_rpow_const (sub_pos.mpr hlt).le).continuousAt
    simpa [Real.zero_rpow (sub_pos.mpr hlt).ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hrat := ((h1.div h2 hden_ne).mul hpow).const_sub 1
  rw [mul_zero, sub_zero] at hrat
  refine hrat.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only [Pi.div_apply]; rw [psiKDeriv_apply, Real.besselK_abs_left]
  have hxp : x ^ |ν - 1| * x ^ (ν - |ν - 1|) = x ^ ν := by
    rw [← Real.rpow_add hx, add_sub_cancel]
  have hxν : x ^ ν ≠ 0 := (Real.rpow_pos_of_pos hx ν).ne'
  have hKν : Real.besselK ν x ≠ 0 := (Real.besselK_pos ν hx).ne'
  rw [show x ^ |ν - 1| * Real.besselK (ν - 1) x / (x ^ ν * Real.besselK ν x) *
      x ^ (ν - |ν - 1|) = x ^ |ν - 1| * x ^ (ν - |ν - 1|) * Real.besselK (ν - 1) x /
      (x ^ ν * Real.besselK ν x) by ring, hxp, mul_div_mul_left _ _ hxν]

/-- Differentiability of `psiK \nu` at `x > 0` for `0 < \nu`. -/
theorem hasDerivAt_psiK {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    HasDerivAt (psiK ν) (psiKDeriv ν x) x := by
  have hpos := mathcalKIntegrand_pos hν hx
  have hlog := (hasDerivAt_mathcalKIntegrand hν hx).log hpos.ne'
  have heq : (fun t : ℝ ↦ Real.log (mathcalKIntegrand ν t)) =ᶠ[𝓝 x] psiK ν :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦
      (psiK_eq_log_mathcalKIntegrand hν ht).symm
  refine (hlog.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [mathcalKIntegrand_apply, psiKDeriv_apply]
  have hG : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  have hK : Real.besselK ν x ≠ 0 := (Real.besselK_pos ν hx).ne'
  have hp : (x / 2) ^ ν ≠ 0 := (Real.rpow_pos_of_pos (half_pos hx) ν).ne'
  have hex : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  field_simp [hG, hK, hp, hex]

/-- Continuity of `psiK \nu` on `(0, \infty)` for `0 < \nu`. -/
theorem continuousOn_psiK {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (psiK ν) (Set.Ioi 0) :=
  ((continuousOn_mathcalKIntegrand ν).log fun _ ht ↦
    (mathcalKIntegrand_pos hν ht).ne').congr fun _ ht ↦ psiK_eq_log_mathcalKIntegrand hν ht

/-- Strict monotonicity of `psiK \nu` on `(0, \infty)` for `1 / 2 < \nu`. -/
theorem strictMonoOn_psiK {ν : ℝ} (hν : 1 / 2 < ν) :
    StrictMonoOn (psiK ν) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_psiK (by linarith)) fun x hx ↦ ?_
  have hx0 : 0 < x := by simpa using hx
  rw [(hasDerivAt_psiK (by linarith) hx0).deriv]
  exact psiKDeriv_pos hν hx0

/-- Right limit `psiK \nu x \to 0` as `x \to 0^+` for `0 < \nu`. -/
theorem tendsto_psiK_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (psiK ν) (𝓝[>] 0) (𝓝 0) := by
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp
    (tendsto_mathcalKIntegrand_nhdsGT_zero hν)
  rw [Real.log_one] at hlog
  exact hlog.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦
    (psiK_eq_log_mathcalKIntegrand hν hx).symm)

/-- Asymptotic growth `psiK \nu x \to +\infty` as `x \to +\infty` for `1 / 2 < \nu`. -/
theorem tendsto_psiK_atTop {ν : ℝ} (hν : 1 / 2 < ν) :
    Tendsto (psiK ν) atTop atTop := by
  have hν0 : 0 < ν := by linarith
  let C₁ : ℝ := (2 : ℝ) ^ (1 - ν) * Real.sqrt (Real.pi / 2) / Real.Gamma ν
  have hC₁ : 0 < C₁ := by have hG := Real.Gamma_pos_of_pos hν0; positivity
  have hlim : Tendsto (fun x : ℝ ↦ mathcalKIntegrand ν x * x ^ (-(ν - 1 / 2))) atTop (𝓝 C₁) := by
    have hmul := (Real.tendsto_sqrt_mul_exp_mul_besselK ν).const_mul C₁
    rw [mul_one] at hmul
    refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [C₁]
    rw [mathcalKIntegrand_apply, Real.div_rpow hx.le zero_le_two]
    have hs : Real.sqrt (Real.pi / 2) * Real.sqrt (2 * x / Real.pi) = Real.sqrt x := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2),
        show Real.pi / 2 * (2 * x / Real.pi) = x by field_simp [Real.pi_ne_zero]]
    have h2 : (2 : ℝ) ^ (1 - ν) = 2 * (2 ^ ν)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_neg zero_le_two]
    have hxpow : x ^ ν * x ^ (-(ν - 1 / 2)) = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    have hsq : Real.sqrt (Real.pi / 2) * (Real.sqrt (2 * x / Real.pi) * Real.exp x) =
        x ^ (1 / 2 : ℝ) * Real.exp x := by
      rw [← mul_assoc, hs, Real.sqrt_eq_rpow]
    rw [mul_comm (Real.sqrt (2 * x / Real.pi)) (Real.exp x)]
    calc C₁ * (Real.exp x * Real.sqrt (2 * x / Real.pi) * Real.besselK ν x)
        = (2 * (2 ^ ν)⁻¹ / Real.Gamma ν) *
            (Real.sqrt (Real.pi / 2) * (Real.sqrt (2 * x / Real.pi) * Real.exp x)) *
            Real.besselK ν x := by dsimp only [C₁]; rw [h2]; ring
      _ = (2 * (2 ^ ν)⁻¹ / Real.Gamma ν) * (x ^ ν * x ^ (-(ν - 1 / 2)) * Real.exp x) *
            Real.besselK ν x := by rw [hsq, ← hxpow]
      _ = 2 * Real.exp x * (x ^ ν / 2 ^ ν) * Real.besselK ν x / Real.Gamma ν *
            x ^ (-(ν - 1 / 2)) := by ring
  have hprod : Tendsto (fun x : ℝ ↦ mathcalKIntegrand ν x) atTop atTop := by
    refine (hlim.pos_mul_atTop hC₁ (tendsto_rpow_atTop (sub_pos.mpr hν))).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only; rw [mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, mul_one]
  exact (Real.tendsto_log_atTop.comp hprod).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ (psiK_eq_log_mathcalKIntegrand hν0 hx).symm)

/-- Bijectivity onto `(0, \infty)`: `psiK \nu '' Ioi 0 = Ioi 0` for `1 / 2 < \nu`. -/
theorem image_psiK_Ioi {ν : ℝ} (hν : 1 / 2 < ν) :
    psiK ν '' Set.Ioi 0 = Set.Ioi 0 := by
  have hν0 : 0 < ν := by linarith
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_Ioi, psiK_eq_log_mathcalKIntegrand hν0 hx]
    exact Real.log_pos (one_lt_mathcalKIntegrand hν hx)
  · intro τ (hτ : 0 < τ)
    have h0 : ∀ᶠ a in 𝓝[>] (0 : ℝ), psiK ν a < τ :=
      (tendsto_psiK_nhdsGT_zero hν0).eventually (Iio_mem_nhds hτ)
    have htop : ∀ᶠ b in atTop, τ < psiK ν b :=
      (tendsto_psiK_atTop hν).eventually (Ioi_mem_atTop τ)
    obtain ⟨a, ha0, haτ⟩ :=
      ((Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ h).and h0).exists
    obtain ⟨b, hb_gt, hbτ⟩ :=
      ((Filter.eventually_of_mem (Ioi_mem_atTop (max a 1)) fun _ h ↦ h).and htop).exists
    have hab : a ≤ b := (le_max_left a 1).trans hb_gt.le
    have hc : ContinuousOn (psiK ν) (Set.Icc a b) :=
      (continuousOn_psiK hν0).mono fun x hx ↦ ha0.1.trans_le hx.1
    have hmem : τ ∈ Set.Icc (psiK ν a) (psiK ν b) := ⟨haτ.le, hbτ.le⟩
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hab hc hmem
    exact ⟨x, ha0.1.trans_le hx_mem.1, hx_eq⟩

/-- Global monotone inverse `invPsiK \nu` of `psiK \nu` on `(0, \infty)`. -/
def invPsiK (ν τ : ℝ) : ℝ :=
  Function.invFunOn (psiK ν) (Set.Ioi 0) τ

/-- Unfolds `invPsiK`. -/
theorem invPsiK_def :
    invPsiK = fun ν τ ↦ Function.invFunOn (psiK ν) (Set.Ioi 0) τ := by rfl

/-- For `1 / 2 < \nu` and `0 < \tau`, `invPsiK \nu \tau \in Ioi 0`. -/
theorem invPsiK_mem_Ioi {ν τ : ℝ} (hν : 1 / 2 < ν) (hτ : 0 < τ) :
    invPsiK ν τ ∈ Set.Ioi (0 : ℝ) := by
  have hmem : τ ∈ psiK ν '' Set.Ioi 0 := (image_psiK_Ioi hν).symm ▸ hτ
  exact Function.invFunOn_mem hmem

/-- Right inverse identity `psiK \nu (invPsiK \nu \tau) = \tau`. -/
theorem psiK_invPsiK {ν τ : ℝ} (hν : 1 / 2 < ν) (hτ : 0 < τ) :
    psiK ν (invPsiK ν τ) = τ := by
  have hmem : τ ∈ psiK ν '' Set.Ioi 0 := (image_psiK_Ioi hν).symm ▸ hτ
  exact Function.invFunOn_eq hmem

/-- Left inverse identity `invPsiK \nu (psiK \nu x) = x`. -/
theorem invPsiK_psiK {ν x : ℝ} (hν : 1 / 2 < ν) (hx : 0 < x) :
    invPsiK ν (psiK ν x) = x := by
  have hψ : psiK ν x ∈ Set.Ioi 0 := (image_psiK_Ioi hν) ▸ ⟨x, hx, rfl⟩
  exact (strictMonoOn_psiK hν).injOn (invPsiK_mem_Ioi hν hψ) hx (psiK_invPsiK hν hψ)

/-- Right limit `invPsiK \nu \tau \to 0` as `\tau \to 0^+` for `1 / 2 < \nu`. -/
theorem tendsto_invPsiK_nhdsGT_zero {ν : ℝ} (hν : 1 / 2 < ν) :
    Tendsto (invPsiK ν) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hpos : 0 < psiK ν (ε / 2) := by
    have hmem : psiK ν (ε / 2) ∈ Set.Ioi 0 := (image_psiK_Ioi hν) ▸ ⟨ε / 2, half_pos hε, rfl⟩
    exact hmem
  refine ⟨psiK ν (ε / 2), hpos, fun {τ} hτ hdist ↦ ?_⟩
  have hτ0 : 0 < τ := mem_Ioi.mp hτ
  have hτ_lt : τ < psiK ν (ε / 2) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ0] at hdist
    exact hdist
  have hg0 : 0 < invPsiK ν τ := invPsiK_mem_Ioi hν hτ0
  have hg_lt : invPsiK ν τ < ε / 2 := by
    by_contra! hge
    have hmono := (strictMonoOn_psiK hν).monotoneOn (half_pos hε) hg0 hge
    rw [psiK_invPsiK hν hτ0] at hmono
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hg0]
  linarith

/-- Strict monotonicity, range, and derivative of `invPsiK \nu` on `(0, \infty)`. -/
theorem strictMonoOn_and_hasDerivAt_invPsiK {ν : ℝ} (hν : 1 / 2 < ν) :
    StrictMonoOn (invPsiK ν) (Set.Ioi 0) ∧ invPsiK ν '' Set.Ioi 0 = Set.Ioi 0 ∧
      ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt (invPsiK ν) (psiKDeriv ν (invPsiK ν τ))⁻¹ τ := by
  have hν0 : 0 < ν := by linarith
  exact strictMonoOn_and_hasDerivAt_inverse isOpen_Ioi (strictMonoOn_psiK hν)
    (image_psiK_Ioi hν) (fun x hx ↦ hasDerivAt_psiK hν0 hx)
    (fun x hx ↦ psiKDeriv_pos hν hx) (fun τ hτ ↦ invPsiK_mem_Ioi hν hτ)
    (fun τ hτ ↦ psiK_invPsiK hν hτ)

/-- Change-of-variables Laplace identity for `\mathcal{K}_n` (`main.tex:214`). -/
theorem mathcalK_eq_integral_deriv_invPsiK {ν : ℝ} (hν : 1 / 2 < ν) (n : ℝ) :
    (IntegrableOn (fun x ↦ (mathcalKIntegrand ν x) ^ (-n)) (Set.Ioi 0) volume ↔
        IntegrableOn (fun τ ↦ Real.exp (-n * τ) * deriv (invPsiK ν) τ) (Set.Ioi 0) volume) ∧
      mathcalK ν n = ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-n * τ) * deriv (invPsiK ν) τ := by
  have hν0 : 0 < ν := by linarith
  have hcov := integral_exp_neg_mul_eq_inverse isOpen_Ioi (strictMonoOn_psiK hν)
    (image_psiK_Ioi hν) (fun x hx ↦ hasDerivAt_psiK hν0 hx)
    (fun x hx ↦ psiKDeriv_pos hν hx) (fun τ hτ ↦ invPsiK_mem_Ioi hν hτ)
    (fun τ hτ ↦ psiK_invPsiK hν hτ) n
  have heq : EqOn (fun x ↦ (mathcalKIntegrand ν x) ^ (-n))
      (fun x ↦ Real.exp (-n * psiK ν x)) (Set.Ioi 0) := fun x hx ↦ by
    dsimp only
    rw [Real.rpow_def_of_pos (mathcalKIntegrand_pos hν0 hx), ← psiK_eq_log_mathcalKIntegrand hν0 hx]
    congr 1; ring
  refine ⟨?_, ?_⟩
  · rw [← hcov.1]
    exact integrableOn_congr_fun heq measurableSet_Ioi
  · rw [mathcalK_apply, ← hcov.2]
    exact setIntegral_congr_fun measurableSet_Ioi heq

/-! ### 2. Connection Series Decomposition for Non-Integer `\nu` -/

/-- Connection ratio `g_\nu = \Gamma(-\nu) / \Gamma(\nu)` (`main.tex:219,222`). -/
def besselKConnFactor (ν : ℝ) : ℝ :=
  Real.Gamma (-ν) / Real.Gamma ν

/-- Unfolds `besselKConnFactor`. -/
theorem besselKConnFactor_def :
    besselKConnFactor = fun ν ↦ Real.Gamma (-ν) / Real.Gamma ν := by rfl

/-- Pointwise evaluation of `besselKConnFactor`. -/
@[simp, grind =]
theorem besselKConnFactor_apply (ν : ℝ) :
    besselKConnFactor ν = Real.Gamma (-ν) / Real.Gamma ν := by rfl

/-- Scaled connection parameter `c_\nu = g_\nu 2^{-2\nu}` appearing in Puiseux expansions. -/
def sec3ConnConst (ν : ℝ) : ℝ :=
  besselKConnFactor ν * (2 : ℝ) ^ (-2 * ν)

/-- Unfolds `sec3ConnConst`. -/
theorem sec3ConnConst_def :
    sec3ConnConst = fun ν ↦ besselKConnFactor ν * (2 : ℝ) ^ (-2 * ν) := by rfl

/-- Pointwise evaluation of `sec3ConnConst`. -/
@[simp, grind =]
theorem sec3ConnConst_apply (ν : ℝ) :
    sec3ConnConst ν = besselKConnFactor ν * (2 : ℝ) ^ (-2 * ν) := by rfl

/-- Nonvanishing of `Real.sin (Real.pi * \nu)` for non-integer `\nu`. -/
theorem sin_pi_mul_ne_zero_of_not_int {ν : ℝ} (hν : ¬ ∃ k : ℤ, ν = k) :
    Real.sin (Real.pi * ν) ≠ 0 := by
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  exact hν ⟨k, mul_left_cancel₀ hpi (hk.symm.trans (mul_comm _ _))⟩

/-- Nonvanishing of `besselKConnFactor \nu` when `Real.sin (Real.pi * \nu) \ne 0`. -/
theorem besselKConnFactor_ne_zero {ν : ℝ} (hsin : Real.sin (Real.pi * ν) ≠ 0) :
    besselKConnFactor ν ≠ 0 := by
  have hmul := Real.Gamma_mul_Gamma_one_sub ν
  have hpi : Real.pi / Real.sin (Real.pi * ν) ≠ 0 := div_ne_zero Real.pi_ne_zero hsin
  have hGν : Real.Gamma ν ≠ 0 := left_ne_zero_of_mul (hmul.symm ▸ hpi)
  have hG1 : Real.Gamma (1 - ν) ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hpi)
  have hν0 : ν ≠ 0 := by
    rintro rfl
    simp at hsin
  have hrec : Real.Gamma (1 - ν) = (-ν) * Real.Gamma (-ν) := by
    rw [sub_eq_neg_add, Real.Gamma_add_one (neg_ne_zero.mpr hν0)]
  have hGneg : Real.Gamma (-ν) ≠ 0 := right_ne_zero_of_mul (hrec.symm ▸ hG1)
  rw [besselKConnFactor_apply]
  exact div_ne_zero hGneg hGν

/-- First hypergeometric series factor `H_1(\nu, x) = {}_0F_1(; 1 - \nu; x^2 / 4)`
(`main.tex:219`). -/
def besselKSeriesH1 (ν x : ℝ) : ℝ :=
  Real.Gamma (1 - ν) *
    (Complex.regularizedHGFun 0 {((1 - ν : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re

/-- Unfolds `besselKSeriesH1`. -/
theorem besselKSeriesH1_def :
    besselKSeriesH1 = fun ν x ↦ Real.Gamma (1 - ν) *
      (Complex.regularizedHGFun 0 {((1 - ν : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re := by rfl

/-- Pointwise evaluation of `besselKSeriesH1`. -/
@[simp, grind =]
theorem besselKSeriesH1_apply (ν x : ℝ) :
    besselKSeriesH1 ν x = Real.Gamma (1 - ν) *
      (Complex.regularizedHGFun 0 {((1 - ν : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re := by rfl

/-- Second hypergeometric series factor `H_2(\nu, x) = {}_0F_1(; 1 + \nu; x^2 / 4)`
(`main.tex:219`). -/
def besselKSeriesH2 (ν x : ℝ) : ℝ :=
  Real.Gamma (1 + ν) *
    (Complex.regularizedHGFun 0 {((1 + ν : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re

/-- Unfolds `besselKSeriesH2`. -/
theorem besselKSeriesH2_def :
    besselKSeriesH2 = fun ν x ↦ Real.Gamma (1 + ν) *
      (Complex.regularizedHGFun 0 {((1 + ν : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re := by rfl

/-- Pointwise evaluation of `besselKSeriesH2`. -/
@[simp, grind =]
theorem besselKSeriesH2_apply (ν x : ℝ) :
    besselKSeriesH2 ν x = Real.Gamma (1 + ν) *
      (Complex.regularizedHGFun 0 {((1 + ν : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re := by rfl

/-- Value at `0`: `besselKSeriesH1 \nu 0 = 1` when `Real.sin (Real.pi * \nu) \ne 0`. -/
theorem besselKSeriesH1_zero {ν : ℝ} (hsin : Real.sin (Real.pi * ν) ≠ 0) :
    besselKSeriesH1 ν 0 = 1 := by
  have hpi : Real.pi / Real.sin (Real.pi * ν) ≠ 0 := div_ne_zero Real.pi_ne_zero hsin
  have hG1 : Real.Gamma (1 - ν) ≠ 0 :=
    right_ne_zero_of_mul ((Real.Gamma_mul_Gamma_one_sub ν).symm ▸ hpi)
  rw [besselKSeriesH1_apply, zero_div, sq, mul_zero, Complex.ofReal_zero,
    Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]
  exact mul_inv_cancel₀ hG1

/-- Value at `0`: `besselKSeriesH2 \nu 0 = 1` when `0 < \nu`. -/
theorem besselKSeriesH2_zero {ν : ℝ} (hν : 0 < ν) :
    besselKSeriesH2 ν 0 = 1 := by
  have hG2 : Real.Gamma (1 + ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [besselKSeriesH2_apply, zero_div, sq, mul_zero, Complex.ofReal_zero,
    Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]
  exact mul_inv_cancel₀ hG2

/-- Real analyticity of `fun t ↦ (Complex.regularizedHGFun 0 {(a : ℂ)} t).re` at any `x`. -/
theorem analyticAt_regularizedHGFun_zero_singleton_re (a x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ (Complex.regularizedHGFun 0 {(a : ℂ)} t).re) x :=
  (Complex.analyticAt_regularizedHGFun_zero (x : ℂ)).re_ofReal

/-- Real analyticity of `besselKSeriesH1 \nu` everywhere. -/
theorem analyticAt_besselKSeriesH1 (ν x : ℝ) :
    AnalyticAt ℝ (besselKSeriesH1 ν) x := by
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ (t / 2) ^ 2) x :=
    ((analyticAt_id.div analyticAt_const two_ne_zero).pow 2)
  change AnalyticAt ℝ (fun t ↦ Real.Gamma (1 - ν) *
    (fun s : ℝ ↦ (Complex.regularizedHGFun 0 {((1 - ν : ℝ) : ℂ)} s).re) ((t / 2) ^ 2)) x
  exact analyticAt_const.mul ((analyticAt_regularizedHGFun_zero_singleton_re (1 - ν) _).comp hcomp)

/-- Real analyticity of `besselKSeriesH2 \nu` everywhere. -/
theorem analyticAt_besselKSeriesH2 (ν x : ℝ) :
    AnalyticAt ℝ (besselKSeriesH2 ν) x := by
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ (t / 2) ^ 2) x :=
    ((analyticAt_id.div analyticAt_const two_ne_zero).pow 2)
  change AnalyticAt ℝ (fun t ↦ Real.Gamma (1 + ν) *
    (fun s : ℝ ↦ (Complex.regularizedHGFun 0 {((1 + ν : ℝ) : ℂ)} s).re) ((t / 2) ^ 2)) x
  exact analyticAt_const.mul ((analyticAt_regularizedHGFun_zero_singleton_re (1 + ν) _).comp hcomp)

/-- Exact connection series decomposition for `2 (x/2)^\nu K_\nu(x) / \Gamma(\nu)`
(`main.tex:219`). -/
theorem two_mul_rpow_mul_besselK_div_Gamma_eq {ν x : ℝ}
    (hsin : Real.sin (Real.pi * ν) ≠ 0) (hx : 0 < x) :
    2 * (x / 2) ^ ν * Real.besselK ν x / Real.Gamma ν =
      besselKSeriesH1 ν x +
        besselKConnFactor ν * (x / 2) ^ (2 * ν) * besselKSeriesH2 ν x := by
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hsin
  have hpi : Real.pi / Real.sin (Real.pi * ν) = Real.Gamma ν * Real.Gamma (1 - ν) :=
    (Real.Gamma_mul_Gamma_one_sub ν).symm
  have hGν : Real.Gamma ν ≠ 0 := left_ne_zero_of_mul (hpi ▸ div_ne_zero Real.pi_ne_zero hsin)
  have hGneg : Real.Gamma (1 - ν) = (-ν) * Real.Gamma (-ν) := by
    rw [sub_eq_neg_add, Real.Gamma_add_one (neg_ne_zero.mpr hν0)]
  have hGpos : Real.Gamma (1 + ν) = ν * Real.Gamma ν := by
    rw [add_comm, Real.Gamma_add_one hν0]
  have hx2 : 0 < x / 2 := half_pos hx
  have hpow1 : (x / 2) ^ ν * (x / 2) ^ (-ν) = 1 := by
    rw [← Real.rpow_add hx2, add_neg_cancel, Real.rpow_zero]
  have hpow2 : (x / 2) ^ ν * (x / 2) ^ ν = (x / 2) ^ (2 * ν) := by
    rw [← Real.rpow_add hx2, two_mul]
  rw [Real.besselK_eq_pi_div_two_mul_sin hsin hx, Real.besselI_eq_rpow_mul (-ν) x,
    Real.besselI_eq_rpow_mul ν x, show ((-ν + 1 : ℝ) : ℂ) = ((1 - ν : ℝ) : ℂ) by congr 1; ring,
    show ((ν + 1 : ℝ) : ℂ) = ((1 + ν : ℝ) : ℂ) by congr 1; ring]
  set R1 := (Complex.regularizedHGFun 0 {((1 - ν : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re
  set R2 := (Complex.regularizedHGFun 0 {((1 + ν : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re
  have hpidiv : Real.pi / Real.sin (Real.pi * ν) / Real.Gamma ν = Real.Gamma (1 - ν) := by
    rw [hpi, mul_div_cancel_left₀ _ hGν]
  have hfront : 2 * (x / 2) ^ ν * (Real.pi / (2 * Real.sin (Real.pi * ν)) *
      ((x / 2) ^ (-ν) * R1 - (x / 2) ^ ν * R2)) / Real.Gamma ν =
      Real.Gamma (1 - ν) * (((x / 2) ^ ν * (x / 2) ^ (-ν)) * R1 -
        ((x / 2) ^ ν * (x / 2) ^ ν) * R2) := by
    rw [← hpidiv]; ring
  rw [hfront, hpow1, one_mul, hpow2, besselKSeriesH1_apply, besselKSeriesH2_apply,
    besselKConnFactor_apply, hGneg, hGpos]
  dsimp only [R1, R2]; field_simp [hGν]; ring

/-- Connection decomposition of `mathcalKIntegrand \nu x` for non-integer `\nu` and `0 < x`. -/
theorem mathcalKIntegrand_eq_exp_mul_conn {ν x : ℝ}
    (hsin : Real.sin (Real.pi * ν) ≠ 0) (hx : 0 < x) :
    mathcalKIntegrand ν x = Real.exp x * (besselKSeriesH1 ν x +
      besselKConnFactor ν * (x / 2) ^ (2 * ν) * besselKSeriesH2 ν x) := by
  rw [← two_mul_rpow_mul_besselK_div_Gamma_eq hsin hx, mathcalKIntegrand_apply]; ring

/-! ### 3. Computable Truncated Bivariate Polynomial Engine over `ℚ[c, y]` -/

/-- Canonical positive denominator for `ℤ × ℕ` rational pairs (`0` maps to `1`). -/
@[expose] def qDen (a : ℤ × ℕ) : ℕ := if a.2 = 0 then 1 else a.2

/-- Unfolds `qDen`. -/
theorem qDen_def : qDen = fun a : ℤ × ℕ ↦ if a.2 = 0 then 1 else a.2 := by rfl

/-- Pointwise evaluation of `qDen`. -/
theorem qDen_apply (a : ℤ × ℕ) : qDen a = if a.2 = 0 then 1 else a.2 := by rfl

/-- Real value of a `ℤ × ℕ` rational pair. -/
def qVal (a : ℤ × ℕ) : ℝ := (a.1 : ℝ) / (qDen a : ℝ)

/-- Unfolds `qVal`. -/
theorem qVal_def : qVal = fun a : ℤ × ℕ ↦ (a.1 : ℝ) / (qDen a : ℝ) := by rfl

/-- Pointwise evaluation of `qVal`. -/
@[simp, grind =]
theorem qVal_apply (a : ℤ × ℕ) : qVal a = (a.1 : ℝ) / (qDen a : ℝ) := by rfl

/-- Negation of `ℤ × ℕ` rational pairs. -/
@[expose] def qNeg (a : ℤ × ℕ) : ℤ × ℕ := (-a.1, a.2)

/-- Addition of `ℤ × ℕ` rational pairs. -/
@[expose] def qAdd (a b : ℤ × ℕ) : ℤ × ℕ :=
  if a.1 == 0 then b
  else if b.1 == 0 then a
  else
    let da := qDen a
    let db := qDen b
    if da == db then
      let s := a.1 + b.1
      if s == 0 then (0, 1) else (s, da)
    else
      let s := a.1 * (db : ℤ) + b.1 * (da : ℤ)
      if s == 0 then (0, 1) else (s, da * db)

/-- Subtraction of `ℤ × ℕ` rational pairs. -/
@[expose] def qSub (a b : ℤ × ℕ) : ℤ × ℕ := qAdd a (qNeg b)

/-- Multiplication of `ℤ × ℕ` rational pairs. -/
@[expose] def qMul (a b : ℤ × ℕ) : ℤ × ℕ :=
  if a.1 == 0 || b.1 == 0 then (0, 1) else (a.1 * b.1, qDen a * qDen b)

/-- Division of `ℤ × ℕ` rational pairs (`b.1 = 0` maps to `(0, 1)`). -/
@[expose] def qDiv (a b : ℤ × ℕ) : ℤ × ℕ :=
  if b.1 = 0 then (0, 1) else
    let s : ℤ := if 0 < b.1 then 1 else -1
    (s * a.1 * (qDen b : ℤ), qDen a * b.1.natAbs)

/-- Decidable equality check for `ℤ × ℕ` rational pairs. -/
@[expose] def qEq (a b : ℤ × ℕ) : Bool :=
  a.1 * (qDen b : ℤ) == b.1 * (qDen a : ℤ)

private lemma qDen_pos (a : ℤ × ℕ) : 0 < qDen a := by
  dsimp only [qDen]; split_ifs <;> omega

/-- Value of a `(a, b)` rational pair with nonzero denominator. -/
theorem qVal_pair (a : ℤ) {b : ℕ} (hb : b ≠ 0) : qVal (a, b) = (a : ℝ) / (b : ℝ) := by
  have hden : qDen (a, b) = b := by
    dsimp only [qDen]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hb
  rw [qVal_apply, hden]

/-- Unit rational pair evaluation `qVal (1, 1) = 1`. -/
theorem qVal_one_one : qVal (1, 1) = 1 := by rw [qVal_pair 1 one_ne_zero]; norm_num

private lemma qVal_zero_one : qVal (0, 1) = 0 := by rw [qVal_pair 0 one_ne_zero]; norm_num

/-- Negation compatibility for `qVal`. -/
theorem qVal_qNeg (a : ℤ × ℕ) : qVal (qNeg a) = -qVal a := by
  have hden : qDen (qNeg a) = qDen a := rfl
  rw [qVal_apply, qVal_apply, hden, qNeg, Int.cast_neg, neg_div]

/-- Addition compatibility for `qVal`. -/
theorem qVal_qAdd (a b : ℤ × ℕ) : qVal (qAdd a b) = qVal a + qVal b := by
  have ha : (qDen a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qDen_pos a).ne'
  have hb : (qDen b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qDen_pos b).ne'
  dsimp only [qAdd]
  split_ifs with ha0 hb0 hden hs1 hs2
  · rw [qVal_apply a, beq_iff_eq.mp ha0, Int.cast_zero, zero_div, zero_add]
  · rw [qVal_apply b, beq_iff_eq.mp hb0, Int.cast_zero, zero_div, add_zero]
  · have hsum : (a.1 : ℝ) + (b.1 : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp hs1
    have hdeq : (qDen a : ℝ) = (qDen b : ℝ) := by exact_mod_cast beq_iff_eq.mp hden
    rw [qVal_zero_one, qVal_apply, qVal_apply, ← hdeq, ← add_div, hsum, zero_div]
  · have hdeq : (qDen a : ℝ) = (qDen b : ℝ) := by exact_mod_cast beq_iff_eq.mp hden
    rw [qVal_pair _ (qDen_pos a).ne', qVal_apply, qVal_apply, ← hdeq]; push_cast; field_simp [ha]
  · have hsum : (a.1 : ℝ) * (qDen b : ℝ) + (b.1 : ℝ) * (qDen a : ℝ) = 0 := by
      exact_mod_cast beq_iff_eq.mp hs2
    rw [qVal_zero_one, qVal_apply, qVal_apply, div_add_div _ _ ha hb,
      mul_comm (qDen a : ℝ) (b.1 : ℝ), hsum, zero_div]
  · rw [qVal_pair _ (mul_ne_zero (qDen_pos a).ne' (qDen_pos b).ne'), qVal_apply, qVal_apply]
    push_cast; field_simp [ha, hb]

/-- Subtraction compatibility for `qVal`. -/
theorem qVal_qSub (a b : ℤ × ℕ) : qVal (qSub a b) = qVal a - qVal b := by
  rw [qSub, qVal_qAdd, qVal_qNeg, sub_eq_add_neg]

private lemma qVal_qMul (a b : ℤ × ℕ) : qVal (qMul a b) = qVal a * qVal b := by
  have ha : (qDen a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qDen_pos a).ne'
  have hb : (qDen b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qDen_pos b).ne'
  dsimp only [qMul]; split_ifs with hz
  · rw [qVal_zero_one, qVal_apply, qVal_apply]
    rcases Bool.or_eq_true_iff.mp hz with ha0 | hb0
    · rw [beq_iff_eq.mp ha0, Int.cast_zero, zero_div, zero_mul]
    · rw [beq_iff_eq.mp hb0, Int.cast_zero, zero_div, mul_zero]
  · rw [qVal_pair _ (mul_ne_zero (qDen_pos a).ne' (qDen_pos b).ne'), qVal_apply, qVal_apply]
    push_cast; field_simp [ha, hb]

private lemma qVal_qDiv (a b : ℤ × ℕ) (hb : b.1 ≠ 0) : qVal (qDiv a b) = qVal a / qVal b := by
  have ha_pos : (qDen a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qDen_pos a).ne'
  have hb_pos : (qDen b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qDen_pos b).ne'
  have hbn_nz : b.1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  dsimp only [qDiv]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
    qVal_pair _ (mul_ne_zero (qDen_pos a).ne' hbn_nz), qVal_apply, qVal_apply]
  have hs_mul : ((if 0 < b.1 then (1 : ℤ) else -1 : ℤ) : ℝ) * (b.1 : ℝ) = (b.1.natAbs : ℝ) := by
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hlt.le)),
        show (b.1.natAbs : ℝ) = -(b.1 : ℝ) by
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hlt.le, Int.cast_neg]]
      norm_num
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgt h),
        show (b.1.natAbs : ℝ) = (b.1 : ℝ) by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hgt.le]]
      norm_num
  have hbR : (b.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hbnR : (b.1.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbn_nz
  push_cast at hs_mul ⊢; field_simp [ha_pos, hb_pos, hbR, hbnR]; rw [← hs_mul]; ring

private lemma qVal_qEq {a b : ℤ × ℕ} (h : qEq a b = true) : qVal a = qVal b := by
  have ha : (qDen a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qDen_pos a).ne'
  have hb : (qDen b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qDen_pos b).ne'
  simp only [qEq, beq_iff_eq] at h
  have hR : (a.1 : ℝ) * (qDen b : ℝ) = (b.1 : ℝ) * (qDen a : ℝ) := by exact_mod_cast h
  rw [qVal_apply, qVal_apply, div_eq_div_iff ha hb]; exact hR

/-- Addition of univariate polynomials in `c` represented as `List (ℤ × ℕ)`. -/
@[expose] def addQPoly : List (ℤ × ℕ) → List (ℤ × ℕ) → List (ℤ × ℕ)
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => qAdd x y :: addQPoly xs ys

/-- Checks whether every rational coefficient in a `ℚ[c]` polynomial row is zero. -/
@[expose] def isZeroQRow (r : List (ℤ × ℕ)) : Bool :=
  r.all (fun q ↦ q.1 == 0)

/-- Checks whether every row of a bivariate `ℚ[c, y]` polynomial is zero. -/
@[expose] def isZeroBPoly (P : List (List (ℤ × ℕ))) : Bool :=
  P.all isZeroQRow

/-- Multiplication of univariate polynomials in `c` represented as `List (ℤ × ℕ)`. -/
@[expose] def mulQPoly : List (ℤ × ℕ) → List (ℤ × ℕ) → List (ℤ × ℕ)
  | [], _ => []
  | x :: xs, b =>
    if x.1 == 0 then
      if xs.isEmpty then [] else (0, 1) :: mulQPoly xs b
    else addQPoly (b.map (qMul x)) ((0, 1) :: mulQPoly xs b)

/-- Decidable equality up to trailing zeros for `List (ℤ × ℕ)`. -/
@[expose] def eqQPolyAux : List (ℤ × ℕ) → List (ℤ × ℕ) → Bool
  | [], b => b.all (fun q ↦ q.1 == 0)
  | a, [] => a.all (fun q ↦ q.1 == 0)
  | x :: xs, y :: ys => qEq x y && eqQPolyAux xs ys

/-- Addition of bivariate polynomials in `ℚ[c, y]` represented as `List (List (ℤ × ℕ))`. -/
@[expose] def addBPoly :
    List (List (ℤ × ℕ)) → List (List (ℤ × ℕ)) → List (List (ℤ × ℕ))
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => addQPoly x y :: addBPoly xs ys

/-- Scaling a bivariate polynomial by a `c`-polynomial. -/
@[expose] def scaleBPoly (s : List (ℤ × ℕ)) (a : List (List (ℤ × ℕ))) :
    List (List (ℤ × ℕ)) :=
  a.map (mulQPoly s)

/-- Truncated multiplication modulo `y ^ N` in `ℚ[c, y]`. -/
@[expose] def truncMulBPoly :
    ℕ → List (List (ℤ × ℕ)) → List (List (ℤ × ℕ)) → List (List (ℤ × ℕ))
  | 0, _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | n + 1, row :: rest, b =>
    if isZeroQRow row then [] :: truncMulBPoly n rest b
    else addBPoly ((b.take (n + 1)).map (mulQPoly row)) ([] :: truncMulBPoly n rest b)

/-- Truncated power helper modulo `y ^ N` by binary squaring (`m ≤ fuel`). -/
@[expose] def truncPowAux (N : ℕ) (a : List (List (ℤ × ℕ))) :
    ℕ → ℕ → List (List (ℤ × ℕ))
  | 0, _ => if N = 0 then [] else [[(1, 1)]]
  | fuel + 1, m =>
    match m with
    | 0 => if N = 0 then [] else [[(1, 1)]]
    | 1 => a
    | m + 2 =>
      let n := m + 2
      let h := truncPowAux N a fuel (n / 2)
      let sq := truncMulBPoly N h h
      if n % 2 == 0 then sq else truncMulBPoly N a sq

/-- Truncated power modulo `y ^ N` in `ℚ[c, y]`. -/
@[expose] def truncPowBPoly (N : ℕ) (a : List (List (ℤ × ℕ))) (m : ℕ) :
    List (List (ℤ × ℕ)) :=
  truncPowAux N a m m

/-- Shifts a bivariate polynomial by `y ^ m`. -/
@[expose] def shiftPowBPoly (m : ℕ) (P : List (List (ℤ × ℕ))) :
    List (List (ℤ × ℕ)) :=
  List.replicate m [] ++ P

/-- Binary-splitting composition `F(P)` helper modulo `y ^ N` (`F.length ≤ fuel`). -/
@[expose] def truncCompFuel :
    ℕ → ℕ → List (List (ℤ × ℕ)) → List (List (ℤ × ℕ)) → List (List (ℤ × ℕ))
  | 0, _, _, _ => []
  | fuel + 1, N, P, F =>
    if N = 0 then []
    else if isZeroBPoly F then []
    else match F with
    | [] => []
    | [row] => [row]
    | _ :: _ :: _ =>
      let m := F.length / 2
      let lo := truncCompFuel fuel N P (F.take m)
      let hiTerm := match P with
        | [] => []
        | p0 :: prest =>
          if isZeroQRow p0 then
            if N ≤ m then []
            else shiftPowBPoly m (truncMulBPoly (N - m) (truncPowBPoly (N - m) prest m)
              (truncCompFuel fuel (N - m) P (F.drop m)))
          else truncMulBPoly N (truncPowBPoly N P m) (truncCompFuel fuel N P (F.drop m))
      addBPoly lo hiTerm

/-- Truncated composition `F(P)` modulo `y ^ N` in `ℚ[c, y]`. -/
@[expose] def truncCompAux (N : ℕ) (P F : List (List (ℤ × ℕ))) :
    List (List (ℤ × ℕ)) :=
  truncCompFuel F.length N P F

/-- Auxiliary indexed derivative helper for `derivBPoly`. -/
@[expose] def derivAuxBPoly (k : ℕ) :
    List (List (ℤ × ℕ)) → List (List (ℤ × ℕ))
  | [] => []
  | row :: rest => row.map (fun q ↦ qMul q (k, 1)) :: derivAuxBPoly (k + 1) rest

/-- Formal `y`-derivative of a bivariate polynomial in `ℚ[c, y]`. -/
@[expose] def derivBPoly : List (List (ℤ × ℕ)) → List (List (ℤ × ℕ))
  | [] => []
  | _ :: rest => derivAuxBPoly 1 rest

/-- Boolean equality check modulo `y ^ N` in `ℚ[c, y]`. -/
@[expose] def eqModBPoly :
    ℕ → List (List (ℤ × ℕ)) → List (List (ℤ × ℕ)) → Bool
  | 0, _, _ => true
  | n + 1, [], b => match b with
    | [] => true
    | y :: ys => eqQPolyAux [] y && eqModBPoly n [] ys
  | n + 1, a, [] => match a with
    | [] => true
    | x :: xs => eqQPolyAux x [] && eqModBPoly n xs []
  | n + 1, x :: xs, y :: ys => eqQPolyAux x y && eqModBPoly n xs ys

/-- Monomial `q * y ^ k` in `ℚ[c, y]`. -/
@[expose] def monomBPoly (k : ℕ) (q : ℤ × ℕ) : List (List (ℤ × ℕ)) :=
  List.replicate k [] ++ [[q]]

/-- Rational ascending Pochhammer symbol `(a)_n`. -/
@[expose] def ascPochQ (a : ℤ × ℕ) : ℕ → ℤ × ℕ
  | 0 => (1, 1)
  | n + 1 => qMul (ascPochQ a n) (qAdd a (n, 1))

/-- Truncated Taylor polynomial of `\exp(y^p)` of index range `< M`. -/
@[expose] def expTruncBPoly (p M : ℕ) : List (List (ℤ × ℕ)) :=
  (List.range M).foldl (fun acc k ↦ addBPoly acc (monomBPoly (p * k) (1, k !))) []

/-- Truncated hypergeometric polynomial `{}_0F_1(; a; (y^p / 2)^2)` of index range `< M`. -/
@[expose] def hgTruncBPoly (p : ℕ) (a : ℤ × ℕ) (M : ℕ) : List (List (ℤ × ℕ)) :=
  (List.range M).foldl (fun acc j ↦
    addBPoly acc (monomBPoly (2 * p * j)
      (qDiv (1, 1) (qMul ((4 ^ j * j ! : ℤ), 1) (ascPochQ a j))))) []

/-- Truncated polynomial of `\exp(y^p)(H_1(y^p) + c y^m H_2(y^p))` modulo `y ^ N`. -/
@[expose] def peBPoly (ν : ℤ × ℕ) (p m N : ℕ) : List (List (ℤ × ℕ)) :=
  let mExp := if p = 0 then 0 else (N + p - 1) / p
  let mHg := if p = 0 then 0 else (N + 2 * p - 1) / (2 * p)
  let H1 := hgTruncBPoly p (qSub (1, 1) ν) mHg
  let H2 := shiftPowBPoly m ((hgTruncBPoly p (qAdd (1, 1) ν) mHg).map (fun r ↦ (0, 1) :: r))
  truncMulBPoly N (expTruncBPoly p mExp) (addBPoly H1 H2)

/-- Unfolds `peBPoly`. -/
theorem peBPoly_def :
    peBPoly = fun ν p m N ↦
      let mExp := if p = 0 then 0 else (N + p - 1) / p
      let mHg := if p = 0 then 0 else (N + 2 * p - 1) / (2 * p)
      let H1 := hgTruncBPoly p (qSub (1, 1) ν) mHg
      let H2 :=
        shiftPowBPoly m ((hgTruncBPoly p (qAdd (1, 1) ν) mHg).map (fun r ↦ (0, 1) :: r))
      truncMulBPoly N (expTruncBPoly p mExp) (addBPoly H1 H2) := by rfl

/-- Pointwise evaluation of `peBPoly`. -/
theorem peBPoly_apply (ν : ℤ × ℕ) (p m N : ℕ) :
    peBPoly ν p m N =
      let mExp := if p = 0 then 0 else (N + p - 1) / p
      let mHg := if p = 0 then 0 else (N + 2 * p - 1) / (2 * p)
      let H1 := hgTruncBPoly p (qSub (1, 1) ν) mHg
      let H2 :=
        shiftPowBPoly m ((hgTruncBPoly p (qAdd (1, 1) ν) mHg).map (fun r ↦ (0, 1) :: r))
      truncMulBPoly N (expTruncBPoly p mExp) (addBPoly H1 H2) := by rfl

/-- Drops the constant `y^0` coefficient of a bivariate polynomial. -/
@[expose] def tailDropZero (P : List (List (ℤ × ℕ))) : List (List (ℤ × ℕ)) :=
  match P with
  | [] => []
  | _ :: rest => [] :: rest

/-- Iterative Taylor accumulator for `\log(1 + \delta)` modulo `y ^ N`. -/
@[expose] def logOneAddAux (N : ℕ) (delta : List (List (ℤ × ℕ))) :
    ℕ → ℕ → List (List (ℤ × ℕ)) → List (List (ℤ × ℕ)) → List (List (ℤ × ℕ))
  | 0, _, _, acc => acc
  | rem + 1, idx, cur, acc =>
    if isZeroBPoly (cur.take N) then acc
    else
      let sign : ℤ × ℕ := ((-1 : ℤ) ^ idx, idx + 1)
      let nextAcc := addBPoly acc (scaleBPoly [sign] cur)
      let nextCur := truncMulBPoly N cur delta
      logOneAddAux N delta rem (idx + 1) nextCur nextAcc

/-- Truncated Taylor polynomial of `\log E_\nu(y)` modulo `y ^ N`. -/
@[expose] def qlBPoly (ν : ℤ × ℕ) (p m N : ℕ) : List (List (ℤ × ℕ)) :=
  let delta := tailDropZero (peBPoly ν p m N)
  match N with
  | 0 => []
  | n + 1 => logOneAddAux (n + 1) delta n 0 delta []

/-- Unfolds `qlBPoly`. -/
theorem qlBPoly_def :
    qlBPoly = fun ν p m N ↦
      let delta := tailDropZero (peBPoly ν p m N)
      match N with
      | 0 => []
      | n + 1 => logOneAddAux (n + 1) delta n 0 delta [] := by rfl

/-- Pointwise evaluation of `qlBPoly` at `N = n + 1`. -/
theorem qlBPoly_succ (ν : ℤ × ℕ) (p m n : ℕ) :
    qlBPoly ν p m (n + 1) =
      let delta := tailDropZero (peBPoly ν p m (n + 1))
      logOneAddAux (n + 1) delta n 0 delta [] := by rfl

/-- Evaluates a univariate `List (ℤ × ℕ)` polynomial at `c : ℝ`. -/
def evalQPoly (c : ℝ) : List (ℤ × ℕ) → ℝ
  | [] => 0
  | x :: xs => qVal x + c * evalQPoly c xs

/-- Nil evaluation lemma for `evalQPoly`. -/
@[simp] theorem evalQPoly_nil (c : ℝ) : evalQPoly c [] = 0 := by rfl

/-- Cons evaluation lemma for `evalQPoly`. -/
@[simp] theorem evalQPoly_cons (c : ℝ) (x : ℤ × ℕ) (xs : List (ℤ × ℕ)) :
    evalQPoly c (x :: xs) = qVal x + c * evalQPoly c xs := by rfl

/-- Converts a bivariate `List (List (ℤ × ℕ))` polynomial into `Polynomial ℝ` in `y`. -/
def bPolyToPoly (c : ℝ) : List (List (ℤ × ℕ)) → Polynomial ℝ
  | [] => 0
  | row :: rest => Polynomial.C (evalQPoly c row) + Polynomial.X * bPolyToPoly c rest

/-- Nil conversion lemma for `bPolyToPoly`. -/
@[simp] theorem bPolyToPoly_nil (c : ℝ) : bPolyToPoly c [] = 0 := by rfl

/-- Cons conversion lemma for `bPolyToPoly`. -/
@[simp] theorem bPolyToPoly_cons (c : ℝ) (row : List (ℤ × ℕ)) (rest : List (List (ℤ × ℕ))) :
    bPolyToPoly c (row :: rest) =
      Polynomial.C (evalQPoly c row) + Polynomial.X * bPolyToPoly c rest := by rfl

/-- Evaluates a bivariate `List (List (ℤ × ℕ))` polynomial at `(c, y)`. -/
def evalBPoly (c y : ℝ) (P : List (List (ℤ × ℕ))) : ℝ :=
  (bPolyToPoly c P).eval y

private lemma list_getD_cons_succ {α : Type*} (x : α) (xs : List α) (j : ℕ) (d : α) :
    (x :: xs).getD (j + 1) d = xs.getD j d := rfl

/-- Evaluation of `addQPoly`. -/
theorem evalQPoly_add (c : ℝ) (a b : List (ℤ × ℕ)) :
    evalQPoly c (addQPoly a b) = evalQPoly c a + evalQPoly c b := by
  induction a generalizing b with
  | nil => simp [addQPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [addQPoly]
    | cons y ys =>
      simp only [addQPoly, evalQPoly_cons, qVal_qAdd, ih]
      ring

private lemma evalQPoly_map_mul (c : ℝ) (x : ℤ × ℕ) (b : List (ℤ × ℕ)) :
    evalQPoly c (b.map (qMul x)) = qVal x * evalQPoly c b := by
  induction b with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, evalQPoly_cons, qVal_qMul, ih]
    ring

/-- Evaluation of `mulQPoly`. -/
theorem evalQPoly_mul (c : ℝ) (a b : List (ℤ × ℕ)) :
    evalQPoly c (mulQPoly a b) = evalQPoly c a * evalQPoly c b := by
  induction a generalizing b with
  | nil => simp [mulQPoly]
  | cons x xs ih =>
    dsimp only [mulQPoly]
    split_ifs with hx hxs
    · have hxs_nil : xs = [] := List.isEmpty_iff.mp hxs
      have hx0 : qVal x = 0 := by simp [qVal_apply, beq_iff_eq.mp hx]
      rw [hxs_nil, evalQPoly_nil, evalQPoly_cons, evalQPoly_nil, hx0]
      ring
    · have hx0 : qVal x = 0 := by simp [qVal_apply, beq_iff_eq.mp hx]
      have h0 : qVal (0, 1) = 0 := by simp [qVal_apply]
      rw [evalQPoly_cons, evalQPoly_cons, hx0, h0, zero_add, zero_add, ih, mul_assoc]
    · simp only [evalQPoly_add, evalQPoly_map_mul, evalQPoly_cons, ih]
      have h0 : qVal (0, 1) = 0 := by simp [qVal_apply]
      rw [h0, zero_add]
      ring

private lemma evalQPoly_eq_zero_of_all_zero (c : ℝ) {a : List (ℤ × ℕ)}
    (h : a.all (fun q ↦ q.1 == 0) = true) :
    evalQPoly c a = 0 := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hx : qVal x = 0 := by simp [qVal_apply, h.1]
    rw [evalQPoly_cons, hx, ih h.2, mul_zero, add_zero]

private lemma bPolyToPoly_eq_zero_of_isZeroBPoly (c : ℝ) {P : List (List (ℤ × ℕ))}
    (h : isZeroBPoly P = true) : bPolyToPoly c P = 0 := by
  induction P with
  | nil => simp
  | cons row rest ih =>
    simp only [isZeroBPoly, List.all_cons, Bool.and_eq_true] at h
    rw [bPolyToPoly_cons, evalQPoly_eq_zero_of_all_zero c h.1, ih h.2, map_zero, mul_zero,
      add_zero]

private lemma eqQPolyAux_sound (c : ℝ) {a b : List (ℤ × ℕ)} (h : eqQPolyAux a b = true) :
    evalQPoly c a = evalQPoly c b := by
  induction a generalizing b with
  | nil =>
    simp only [eqQPolyAux] at h
    rw [evalQPoly_nil, evalQPoly_eq_zero_of_all_zero c h]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [eqQPolyAux] at h
      rw [evalQPoly_eq_zero_of_all_zero c h, evalQPoly_nil]
    | cons y ys =>
      simp only [eqQPolyAux, Bool.and_eq_true] at h
      rw [evalQPoly_cons, evalQPoly_cons, qVal_qEq h.1, ih h.2]

/-- Coefficient formula for `bPolyToPoly`. -/
theorem bPolyToPoly_coeff (c : ℝ) (P : List (List (ℤ × ℕ))) (j : ℕ) :
    (bPolyToPoly c P).coeff j = evalQPoly c (P.getD j []) := by
  induction P generalizing j with
  | nil => simp
  | cons row rest ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [bPolyToPoly_cons, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih j, list_getD_cons_succ]

/-- Addition compatibility for `bPolyToPoly`. -/
theorem bPolyToPoly_add (c : ℝ) (a b : List (List (ℤ × ℕ))) :
    bPolyToPoly c (addBPoly a b) = bPolyToPoly c a + bPolyToPoly c b := by
  ext j
  simp only [Polynomial.coeff_add, bPolyToPoly_coeff]
  induction a generalizing b j with
  | nil => simp [addBPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [addBPoly]
    | cons y ys =>
      cases j with
      | zero => simp [addBPoly, evalQPoly_add]
      | succ j =>
        rw [addBPoly, list_getD_cons_succ, list_getD_cons_succ, list_getD_cons_succ, ih ys j]

private lemma bPolyToPoly_map_mul (c : ℝ) (s : List (ℤ × ℕ)) (a : List (List (ℤ × ℕ))) :
    bPolyToPoly c (a.map (mulQPoly s)) = Polynomial.C (evalQPoly c s) * bPolyToPoly c a := by
  induction a with
  | nil => simp
  | cons row rest ih =>
    simp only [List.map_cons, bPolyToPoly_cons, evalQPoly_mul, map_mul, ih]
    ring

/-- Scaling compatibility for `bPolyToPoly`. -/
theorem bPolyToPoly_scale (c : ℝ) (s : List (ℤ × ℕ)) (a : List (List (ℤ × ℕ))) :
    bPolyToPoly c (scaleBPoly s a) = Polynomial.C (evalQPoly c s) * bPolyToPoly c a :=
  bPolyToPoly_map_mul c s a

private lemma bPolyToPoly_take_coeff (c : ℝ) (N : ℕ) (a : List (List (ℤ × ℕ))) {k : ℕ}
    (hk : k < N) :
    (bPolyToPoly c (a.take N)).coeff k = (bPolyToPoly c a).coeff k := by
  rw [bPolyToPoly_coeff, bPolyToPoly_coeff]
  induction a generalizing N k with
  | nil => simp
  | cons row rest ih =>
    cases N with
    | zero => omega
    | succ N =>
      cases k with
      | zero => simp
      | succ k =>
        rw [List.take_succ_cons, list_getD_cons_succ, list_getD_cons_succ]
        exact ih N (Nat.lt_of_succ_lt_succ hk)

private lemma bPolyToPoly_cons_nil (c : ℝ) (a : List (List (ℤ × ℕ))) :
    bPolyToPoly c ([] :: a) = Polynomial.X * bPolyToPoly c a := by
  simp

/-- Truncated multiplication agreement modulo `y ^ N`. -/
theorem bPolyToPoly_truncMul_coeff (c : ℝ) (N : ℕ) (a b : List (List (ℤ × ℕ))) {k : ℕ}
    (hk : k < N) :
    (bPolyToPoly c (truncMulBPoly N a b)).coeff k =
      (bPolyToPoly c a * bPolyToPoly c b).coeff k := by
  induction N generalizing a b k with
  | zero => omega
  | succ n ih =>
    cases a with
    | nil => simp [truncMulBPoly]
    | cons row rest =>
      cases b with
      | nil => simp [truncMulBPoly]
      | cons brow brest =>
        dsimp only [truncMulBPoly]; split_ifs with hrow
        · rw [bPolyToPoly_cons_nil, bPolyToPoly_cons, evalQPoly_eq_zero_of_all_zero c hrow,
            map_zero, zero_add, mul_assoc]
          cases k with
          | zero => simp
          | succ k =>
            simp only [Polynomial.coeff_X_mul]; exact ih rest _ (Nat.lt_of_succ_lt_succ hk)
        · rw [bPolyToPoly_add, bPolyToPoly_map_mul, bPolyToPoly_cons_nil, bPolyToPoly_cons,
            add_mul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul, bPolyToPoly_take_coeff c (n + 1) _ hk]
          cases k with
          | zero => simp [mul_assoc]
          | succ k => simp only [mul_assoc, Polynomial.coeff_X_mul]; rw [ih rest _ (by omega)]

/-- Soundness of boolean equality modulo `y ^ N`. -/
theorem coeff_eq_of_eqMod (c : ℝ) {N : ℕ} {a b : List (List (ℤ × ℕ))}
    (h : eqModBPoly N a b = true) {k : ℕ} (hk : k < N) :
    (bPolyToPoly c a).coeff k = (bPolyToPoly c b).coeff k := by
  rw [bPolyToPoly_coeff, bPolyToPoly_coeff]
  induction N generalizing a b k with
  | zero => omega
  | succ n ih =>
    cases a <;> cases b
    · rfl
    all_goals
      simp only [eqModBPoly, Bool.and_eq_true] at h
      cases k with
      | zero => simpa using eqQPolyAux_sound c h.1
      | succ k => simpa using ih h.2 (Nat.lt_of_succ_lt_succ hk)

/-- Congruence of polynomial multiplication modulo `X ^ N`. -/
theorem coeff_eq_of_mod_add_mul {N : ℕ} {A A' B B' C : Polynomial ℝ}
    (hA : ∀ k < N, A.coeff k = A'.coeff k) (hB : ∀ k < N, B.coeff k = B'.coeff k)
    (hC : ∀ k < N, C.coeff k = (A' * B').coeff k) :
    ∀ k < N, C.coeff k = (A * B).coeff k := by
  intro k hk; rw [hC k hk, Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hij; rw [hA ij.1 (by omega), hB ij.2 (by omega)]

private lemma bPolyToPoly_truncPowAux_coeff (c : ℝ) (N : ℕ) (a : List (List (ℤ × ℕ)))
    (fuel : ℕ) :
    ∀ {m : ℕ} (_ : m ≤ fuel) {k : ℕ} (_ : k < N),
      (bPolyToPoly c (truncPowAux N a fuel m)).coeff k = ((bPolyToPoly c a) ^ m).coeff k := by
  induction fuel with
  | zero =>
    intro m hm k hk; obtain rfl : m = 0 := by omega
    rcases Nat.eq_zero_or_pos N with rfl | hN; · omega
    · simp [truncPowAux, hN.ne', qVal_apply, qDen]
  | succ fuel ih =>
    intro m hm k hk
    rcases m with _ | _ | m
    · rcases Nat.eq_zero_or_pos N with rfl | hN; · omega
      · simp [truncPowAux, hN.ne', qVal_apply, qDen]
    · simp [truncPowAux]
    · have hmf : (m + 2) / 2 ≤ fuel := by omega
      have hsq : ∀ j < N, (bPolyToPoly c (truncMulBPoly N (truncPowAux N a fuel ((m + 2) / 2))
          (truncPowAux N a fuel ((m + 2) / 2)))).coeff j =
          (bPolyToPoly c a ^ ((m + 2) / 2) * bPolyToPoly c a ^ ((m + 2) / 2)).coeff j :=
        fun j hj ↦ coeff_eq_of_mod_add_mul (fun i hi ↦ (ih hmf hi).symm)
          (fun i hi ↦ (ih hmf hi).symm) (fun i hi ↦ bPolyToPoly_truncMul_coeff c N _ _ hi) j hj
      dsimp only [truncPowAux]; split_ifs with hev
      · have hmod : m + 2 = (m + 2) / 2 + (m + 2) / 2 := by have := beq_iff_eq.mp hev; omega
        rw [hsq k hk, ← pow_add, ← hmod]
      · have : (m + 2) % 2 ≠ 0 := fun h ↦ hev (beq_iff_eq.mpr h)
        rw [coeff_eq_of_mod_add_mul (fun _ _ ↦ rfl) (fun j hj ↦ (hsq j hj).symm)
          (fun j hj ↦ bPolyToPoly_truncMul_coeff c N a _ hj) k hk, ← pow_add, ← pow_succ',
          show (m + 2) / 2 + (m + 2) / 2 + 1 = m + 1 + 1 by omega]

/-- Truncated power agreement modulo `y ^ N`. -/
theorem bPolyToPoly_truncPow_coeff (c : ℝ) (N : ℕ) (a : List (List (ℤ × ℕ))) (m : ℕ) {k : ℕ}
    (hk : k < N) :
    (bPolyToPoly c (truncPowBPoly N a m)).coeff k = ((bPolyToPoly c a) ^ m).coeff k :=
  bPolyToPoly_truncPowAux_coeff c N a m (le_refl m) hk

/-- Shift conversion for `bPolyToPoly`. -/
theorem bPolyToPoly_shiftPow (c : ℝ) (m : ℕ) (P : List (List (ℤ × ℕ))) :
    bPolyToPoly c (shiftPowBPoly m P) = Polynomial.X ^ m * bPolyToPoly c P := by
  induction m with
  | zero => simp [shiftPowBPoly]
  | succ m ih =>
    simp only [shiftPowBPoly, List.replicate_succ, List.cons_append, bPolyToPoly_cons,
      evalQPoly_nil, map_zero, zero_add]
    change Polynomial.X * bPolyToPoly c (shiftPowBPoly m P) =
      Polynomial.X ^ (m + 1) * bPolyToPoly c P
    rw [ih, pow_succ']; ring

private lemma bPolyToPoly_append (c : ℝ) (A B : List (List (ℤ × ℕ))) :
    bPolyToPoly c (A ++ B) = bPolyToPoly c A + Polynomial.X ^ A.length * bPolyToPoly c B := by
  induction A with
  | nil => simp
  | cons row rest ih =>
    simp only [List.cons_append, bPolyToPoly_cons, List.length_cons, ih, pow_succ']; ring

private lemma bPolyToPoly_truncCompFuel_coeff (c : ℝ) (fuel : ℕ) :
    ∀ (N : ℕ) (P F : List (List (ℤ × ℕ))) (_ : F.length ≤ fuel) {k : ℕ} (_ : k < N),
      (bPolyToPoly c (truncCompFuel fuel N P F)).coeff k =
        ((bPolyToPoly c F).comp (bPolyToPoly c P)).coeff k := by
  induction fuel with
  | zero =>
    intro N P F hF _ _; have hnil : F = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [truncCompFuel, hnil]
  | succ fuel ih =>
    intro N P F hF k hk
    dsimp only [truncCompFuel]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    cases hz : isZeroBPoly F
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases F with
      | nil => simp
      | cons r0 rs =>
        cases rs with
        | nil => simp [bPolyToPoly_cons]
        | cons r1 rs =>
          have hlen : (r0 :: r1 :: rs).length = rs.length + 2 := rfl
          let m := (r0 :: r1 :: rs).length / 2
          have hm_le : m ≤ (r0 :: r1 :: rs).length := Nat.div_le_self _ _
          have htake : ((r0 :: r1 :: rs).take m).length ≤ fuel := by
            rw [List.length_take_of_le hm_le]; rw [hlen] at hF; omega
          have hdrop : ((r0 :: r1 :: rs).drop m).length ≤ fuel := by
            rw [List.length_drop, hlen]; rw [hlen] at hF; omega
          have hsplit : bPolyToPoly c (r0 :: r1 :: rs) =
              bPolyToPoly c ((r0 :: r1 :: rs).take m) +
                Polynomial.X ^ m * bPolyToPoly c ((r0 :: r1 :: rs).drop m) := by
            have h := bPolyToPoly_append c ((r0 :: r1 :: rs).take m) ((r0 :: r1 :: rs).drop m)
            rwa [List.take_append_drop, List.length_take_of_le hm_le] at h
          conv_rhs =>
            rw [hsplit, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
              Polynomial.X_comp, Polynomial.coeff_add]
          rw [bPolyToPoly_add, Polynomial.coeff_add, ih N P _ htake hk]; congr 1
          cases P with
          | nil => simp [bPolyToPoly_nil, zero_pow (by dsimp [m]; omega : m ≠ 0)]
          | cons p0 prest =>
            dsimp only; cases hp0 : isZeroQRow p0
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact coeff_eq_of_mod_add_mul
                (fun j hj ↦ (bPolyToPoly_truncPow_coeff c N (p0 :: prest) m hj).symm)
                (fun j hj ↦ (ih N (p0 :: prest) _ hdrop hj).symm)
                (fun j hj ↦ bPolyToPoly_truncMul_coeff c N _ _ hj) k hk
            · have hP : bPolyToPoly c (p0 :: prest) = Polynomial.X * bPolyToPoly c prest := by
                rw [bPolyToPoly_cons, evalQPoly_eq_zero_of_all_zero c hp0, map_zero, zero_add]
              rw [hP, mul_pow, mul_assoc]; simp only [↓reduceIte]
              by_cases hNm : N ≤ m
              · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hNm h), bPolyToPoly_nil,
                  Polynomial.coeff_zero, Polynomial.coeff_X_pow_mul',
                  ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
              · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hNm), bPolyToPoly_shiftPow,
                  Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
                split_ifs with hmk
                · exact coeff_eq_of_mod_add_mul
                    (fun j hj ↦ (bPolyToPoly_truncPow_coeff c (N - m) prest m hj).symm)
                    (fun j hj ↦ by rw [← hP]; exact (ih (N - m) (p0 :: prest) _ hdrop hj).symm)
                    (fun j hj ↦ bPolyToPoly_truncMul_coeff c (N - m) _ _ hj) (k - m) (by omega)
                · rfl
    · simp only [↓reduceIte]
      rw [bPolyToPoly_eq_zero_of_isZeroBPoly c hz, Polynomial.zero_comp,
        bPolyToPoly_nil, Polynomial.coeff_zero]

/-- Truncated composition agreement modulo `y ^ N`. -/
theorem bPolyToPoly_truncComp_coeff (c : ℝ) (N : ℕ) (P F : List (List (ℤ × ℕ))) {k : ℕ}
    (hk : k < N) :
    (bPolyToPoly c (truncCompAux N P F)).coeff k =
      ((bPolyToPoly c F).comp (bPolyToPoly c P)).coeff k :=
  bPolyToPoly_truncCompFuel_coeff c F.length N P F (le_refl F.length) hk

private lemma bPolyToPoly_derivAux_coeff (c : ℝ) (m : ℕ) (a : List (List (ℤ × ℕ))) (j : ℕ) :
    (bPolyToPoly c (derivAuxBPoly m a)).coeff j =
      ((m + j : ℕ) : ℝ) * (bPolyToPoly c a).coeff j := by
  rw [bPolyToPoly_coeff, bPolyToPoly_coeff]
  induction a generalizing m j with
  | nil => simp [derivAuxBPoly]
  | cons row rest ih =>
    cases j with
    | zero =>
      simp only [derivAuxBPoly, List.getD_cons_zero]
      have hmap : ∀ r : List (ℤ × ℕ),
          evalQPoly c (r.map (fun q ↦ qMul q (m, 1))) = (m : ℝ) * evalQPoly c r := by
        intro r; induction r with
        | nil => simp
        | cons x xs ihr =>
          have hm1 : qVal (m, 1) = (m : ℝ) := by simp [qVal_apply, qDen]
          simp only [List.map_cons, evalQPoly_cons, qVal_qMul, hm1, ihr]; ring
      simp [hmap]
    | succ j =>
      rw [derivAuxBPoly, list_getD_cons_succ, list_getD_cons_succ, ih (m + 1) j]
      congr 1; push_cast; ring

/-- Derivative compatibility for `bPolyToPoly`. -/
theorem bPolyToPoly_deriv (c : ℝ) (a : List (List (ℤ × ℕ))) :
    bPolyToPoly c (derivBPoly a) = Polynomial.derivative (bPolyToPoly c a) := by
  ext j; cases a with
  | nil => simp [derivBPoly]
  | cons row rest =>
    rw [derivBPoly, bPolyToPoly_derivAux_coeff, Polynomial.coeff_derivative]
    simp only [bPolyToPoly_cons, Polynomial.coeff_add, Polynomial.coeff_C,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
      Polynomial.coeff_X_mul]
    push_cast; ring

/-- Polynomial difference `O(x ^ N)` from agreement of coefficients `< N`. -/
theorem poly_sub_isBigO_of_coeff_eq {N : ℕ} {A B : Polynomial ℝ}
    (h : ∀ k < N, A.coeff k = B.coeff k) :
    (fun x : ℝ ↦ A.eval x - B.eval x) =O[𝓝 0] (fun x ↦ x ^ N) := by
  obtain ⟨S, hS⟩ : Polynomial.X ^ N ∣ A - B :=
    Polynomial.X_pow_dvd_iff.mpr fun k hk ↦ by rw [Polynomial.coeff_sub, h k hk, sub_self]
  have hS_big : (fun x : ℝ ↦ S.eval x) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
    have hc : Continuous (fun x : ℝ ↦ S.eval x) := by
      simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
    exact Asymptotics.isBigO_const_of_tendsto hc.continuousAt.tendsto one_ne_zero
  have heq : (fun x : ℝ ↦ A.eval x - B.eval x) = fun x ↦ x ^ N * S.eval x := by
    ext x
    rw [← Polynomial.eval_sub, hS, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [heq]; simpa using (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ N) (𝓝 0)).mul hS_big

/-- Monomial conversion for `bPolyToPoly`. -/
theorem bPolyToPoly_monom (c : ℝ) (k : ℕ) (q : ℤ × ℕ) :
    bPolyToPoly c (monomBPoly k q) = Polynomial.C (qVal q) * Polynomial.X ^ k := by
  induction k with
  | zero => simp [monomBPoly]
  | succ k ih =>
    simp only [monomBPoly, List.replicate_succ, List.cons_append, bPolyToPoly_cons,
      evalQPoly_nil, map_zero, zero_add]
    change Polynomial.X * bPolyToPoly c (monomBPoly k q) =
      Polynomial.C (qVal q) * Polynomial.X ^ (k + 1)
    rw [ih, pow_succ']; ring

/-- Multiplication by `c` on coefficient rows for `bPolyToPoly`. -/
theorem bPolyToPoly_map_zero_cons (c : ℝ) (P : List (List (ℤ × ℕ))) :
    bPolyToPoly c (P.map (fun r ↦ (0, 1) :: r)) = Polynomial.C c * bPolyToPoly c P := by
  induction P with
  | nil => simp
  | cons row rest ih =>
    simp only [List.map_cons, bPolyToPoly_cons, evalQPoly_cons, qVal_zero_one, zero_add,
      map_mul, ih]; ring

private lemma gamma_add_nat_ne_zero {x : ℝ} (hx : ∀ k : ℕ, x ≠ -k) (j : ℕ) :
    Real.Gamma (x + j) ≠ 0 := by
  intro hg; obtain ⟨k, hk⟩ := (Real.Gamma_eq_zero_iff (x + j)).mp hg
  exact hx (j + k) (by push_cast; linarith)

private lemma list_range_map_sum {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ((List.range M).map f).sum = ∑ k ∈ Finset.range M, f k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma ascPochQ_val (a : ℤ × ℕ) (j : ℕ) (ha : ∀ k : ℕ, qVal a ≠ -k) :
    qVal (ascPochQ a j) = Real.Gamma (qVal a + j) / Real.Gamma (qVal a) := by
  have hG : Real.Gamma (qVal a) ≠ 0 := by simpa using gamma_add_nat_ne_zero ha 0
  induction j with
  | zero => rw [ascPochQ, qVal_one_one, Nat.cast_zero, add_zero, div_self hG]
  | succ j ih =>
    have hj : qVal (j, 1) = (j : ℝ) := by rw [qVal_pair _ one_ne_zero]; push_cast; rw [div_one]
    simp only [ascPochQ, qVal_qMul, qVal_qAdd, hj, ih]
    rw [show qVal a + ((j + 1 : ℕ) : ℝ) = (qVal a + j) + 1 by push_cast; ring,
      Real.Gamma_add_one (fun h0 ↦ ha j (by linarith))]; ring

private lemma ascPochQ_num_ne_zero (a : ℤ × ℕ) (j : ℕ) (ha : ∀ k : ℕ, qVal a ≠ -k) :
    (ascPochQ a j).1 ≠ 0 := by
  intro h0; have hv0 : qVal (ascPochQ a j) = 0 := by rw [qVal_apply, h0, Int.cast_zero, zero_div]
  rw [ascPochQ_val a j ha] at hv0
  exact (div_ne_zero (gamma_add_nat_ne_zero ha j) (by simpa using gamma_add_nat_ne_zero ha 0)) hv0

/-- Polynomial conversion for `expTruncBPoly`. -/
theorem bPolyToPoly_expTrunc (c : ℝ) (p M : ℕ) :
    bPolyToPoly c (expTruncBPoly p M) =
      ∑ k ∈ Finset.range M, Polynomial.C (1 / (k ! : ℝ)) * Polynomial.X ^ (p * k) := by
  have hfold : ∀ (L : List ℕ) (acc : List (List (ℤ × ℕ))),
      bPolyToPoly c (L.foldl (fun a k ↦ addBPoly a (monomBPoly (p * k) (1, k !))) acc) =
        bPolyToPoly c acc +
          (L.map fun k ↦ Polynomial.C (1 / (k ! : ℝ)) * Polynomial.X ^ (p * k)).sum := by
    intro L; induction L with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      have hv : qVal (1, x !) = 1 / (x ! : ℝ) := by
        rw [qVal_pair _ (Nat.factorial_pos x).ne']; push_cast; rfl
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, bPolyToPoly_add,
        bPolyToPoly_monom, hv]; ring
  rw [expTruncBPoly, hfold (List.range M) [], bPolyToPoly_nil, zero_add, list_range_map_sum]

/-- Polynomial conversion for `hgTruncBPoly`. -/
theorem bPolyToPoly_hgTrunc (c : ℝ) (p : ℕ) (a : ℤ × ℕ) (M : ℕ)
    (ha : ∀ k : ℕ, qVal a ≠ -k) :
    bPolyToPoly c (hgTruncBPoly p a M) =
      ∑ j ∈ Finset.range M,
        Polynomial.C (Real.Gamma (qVal a) / (4 ^ j * j ! * Real.Gamma (qVal a + j))) *
          Polynomial.X ^ (2 * p * j) := by
  have hfold : ∀ (L : List ℕ) (acc : List (List (ℤ × ℕ))),
      bPolyToPoly c (L.foldl (fun acc j ↦
          addBPoly acc (monomBPoly (2 * p * j)
            (qDiv (1, 1) (qMul ((4 ^ j * j ! : ℤ), 1) (ascPochQ a j))))) acc) =
        bPolyToPoly c acc + (L.map fun j ↦
          Polynomial.C (Real.Gamma (qVal a) / (4 ^ j * j ! * Real.Gamma (qVal a + j))) *
            Polynomial.X ^ (2 * p * j)).sum := by
    intro L; induction L with
    | nil => intro acc; simp
    | cons j js ih =>
      intro acc
      have hfac_nz : (4 ^ j * j ! : ℤ) ≠ 0 := by positivity
      have hap_nz : (ascPochQ a j).1 ≠ 0 := ascPochQ_num_ne_zero a j ha
      have hmul_nz : (qMul ((4 ^ j * j ! : ℤ), 1) (ascPochQ a j)).1 ≠ 0 := by
        dsimp only [qMul]; rw [ite_eq_right_iff.mpr (by simp [hfac_nz, hap_nz])]
        exact mul_ne_zero hfac_nz hap_nz
      have hG : Real.Gamma (qVal a) ≠ 0 := by simpa using gamma_add_nat_ne_zero ha 0
      have hterm : qVal (qDiv (1, 1) (qMul ((4 ^ j * j ! : ℤ), 1) (ascPochQ a j))) =
          Real.Gamma (qVal a) / (4 ^ j * j ! * Real.Gamma (qVal a + j)) := by
        rw [qVal_qDiv _ _ hmul_nz, qVal_qMul, qVal_one_one, qVal_pair _ one_ne_zero,
          ascPochQ_val a j ha]
        push_cast; field_simp [hG, gamma_add_nat_ne_zero ha j]
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, bPolyToPoly_add,
        bPolyToPoly_monom, hterm]; ring
  rw [hgTruncBPoly, hfold (List.range M) [], bPolyToPoly_nil, zero_add, list_range_map_sum]

/-- Constant-term subtraction for `tailDropZero`. -/
theorem bPolyToPoly_tailDropZero (c : ℝ) (P : List (List (ℤ × ℕ)))
    (h0 : (bPolyToPoly c P).coeff 0 = 1) :
    bPolyToPoly c (tailDropZero P) = bPolyToPoly c P - 1 := by
  cases P with
  | nil => simp at h0
  | cons row rest =>
    simp only [tailDropZero, bPolyToPoly_cons, evalQPoly_nil] at h0 ⊢
    have hcoeff : evalQPoly c row = 1 := by
      simpa [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul] using h0
    rw [hcoeff, map_zero, map_one, zero_add]; ring

/-- Polynomial agreement for `logOneAddAux` modulo `y ^ N`. -/
theorem bPolyToPoly_logOneAddAux (c : ℝ) (N : ℕ) (delta : List (List (ℤ × ℕ))) :
    ∀ (rem idx : ℕ) (cur acc : List (List (ℤ × ℕ))),
      (∀ k < N, (bPolyToPoly c cur).coeff k = ((bPolyToPoly c delta) ^ (idx + 1)).coeff k) →
      ∀ k < N, (bPolyToPoly c (logOneAddAux N delta rem idx cur acc)).coeff k =
        (bPolyToPoly c acc + ∑ j ∈ Finset.range rem,
          Polynomial.C ((-1 : ℝ) ^ (idx + j) / ((idx + j + 1 : ℕ) : ℝ)) *
            (bPolyToPoly c delta) ^ (idx + j + 1)).coeff k := by
  intro rem; induction rem with
  | zero => intro idx cur acc _ k _; simp [logOneAddAux]
  | succ rem ih =>
    intro idx cur acc hcur k hk
    dsimp only [logOneAddAux]; split_ifs with hzero
    · have hcur0 : bPolyToPoly c (cur.take N) = 0 := bPolyToPoly_eq_zero_of_isZeroBPoly c hzero
      have hdvd : Polynomial.X ^ N ∣ bPolyToPoly c delta ^ (idx + 1) :=
        Polynomial.X_pow_dvd_iff.mpr fun i hi ↦ by
          rw [← hcur i hi, ← bPolyToPoly_take_coeff c N cur hi, hcur0, Polynomial.coeff_zero]
      have hdvd_sum : Polynomial.X ^ N ∣ ∑ j ∈ Finset.range (rem + 1),
          Polynomial.C ((-1 : ℝ) ^ (idx + j) / ((idx + j + 1 : ℕ) : ℝ)) *
            bPolyToPoly c delta ^ (idx + j + 1) :=
        Finset.dvd_sum fun j _ ↦
          dvd_mul_of_dvd_right (hdvd.trans (pow_dvd_pow _ (by omega))) _
      rw [Polynomial.coeff_add, Polynomial.X_pow_dvd_iff.mp hdvd_sum k hk, add_zero]
    · have hnextCur : ∀ j < N, (bPolyToPoly c (truncMulBPoly N cur delta)).coeff j =
          ((bPolyToPoly c delta) ^ ((idx + 1) + 1)).coeff j := fun j hj ↦ by
        rw [pow_succ]; exact coeff_eq_of_mod_add_mul (fun i hi ↦ (hcur i hi).symm)
          (fun _ _ ↦ rfl) (fun i hi ↦ bPolyToPoly_truncMul_coeff c N cur delta hi) j hj
      have hrec := ih (idx + 1) (truncMulBPoly N cur delta)
        (addBPoly acc (scaleBPoly [((-1 : ℤ) ^ idx, idx + 1)] cur)) hnextCur k hk
      have hs : evalQPoly c [((-1 : ℤ) ^ idx, idx + 1)] =
          (-1 : ℝ) ^ idx / ((idx + 1 : ℕ) : ℝ) := by
        rw [evalQPoly_cons, evalQPoly_nil, mul_zero, add_zero,
          qVal_pair _ (Nat.succ_ne_zero idx)]; push_cast; rfl
      rw [hrec, bPolyToPoly_add, bPolyToPoly_scale, Finset.sum_range_succ',
        Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
        hs, Polynomial.coeff_C_mul, hcur k hk, Polynomial.coeff_C_mul]
      have hsum_eq : ∑ x ∈ Finset.range rem,
          Polynomial.C ((-1 : ℝ) ^ (idx + 1 + x) / ↑(idx + 1 + x + 1)) *
            bPolyToPoly c delta ^ (idx + 1 + x + 1) =
          ∑ x ∈ Finset.range rem,
            Polynomial.C ((-1 : ℝ) ^ (idx + (x + 1)) / ↑(idx + (x + 1) + 1)) *
              bPolyToPoly c delta ^ (idx + (x + 1) + 1) :=
        Finset.sum_congr rfl fun x _ ↦ by congr 2 <;> [congr 1 <;> ring_nf; ring_nf]
      rw [hsum_eq]; simp only [Nat.add_zero]; ring

end Papers.arxiv_2102_02663

end
