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

public import Mathlib.Analysis.Calculus.DSlope
public import Papers.arxiv_2102_02663.Defs

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.BesselI
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Section 2: Modified Bessel Integral `\mathcal{I}_n` and `\hat{\psi}` Analytic Inversion API

This module formalizes the `\mathcal{I}_n` portion of Section 2 of R. B. Paris, *Asymptotics of
some integrals involving modified Bessel and hyper-Bessel functions* (`arXiv:2102.02663`), plus
the logarithmic phase `phiHat` analytic inversion bridge used for `\hat{\mathcal{I}}_n` in
`Papers.«arxiv-2102.02663».ModifiedBesselIHat`:

1. Strict monotonicity and endpoint behavior of the base integrand of `\mathcal{I}_n`.
2. Global real-analytic extension `scaledBesselI` of `\Gamma(1 + \nu) I_\nu(x) / (x / 2)^\nu`,
   the monotone phase map `\psi_I`, and the Laplace-integral change of variable for `\mathcal{I}_n`.
3. Explicit series inversion coefficients `A_0, \dots, A_8` and Section 2 errata witnesses
   (`L125` `\tau^4` vs `\tau^5`, `L135` `1025 \nu^3` vs `1035 \nu^3`, and `L137` non-vanishing of
   the complex phase derivative on `i\mathbb{R}`).
4. Theorem 1 (`\ref{e33th}`): all-orders and explicit 7-term Poincaré expansions of `\mathcal{I}_n`.
5. Analytic and monotonicity API for `phiHat` and its local-inverse square-root series.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_02663

open Filter MeasureTheory Set
open scoped BigOperators Nat Topology

/-! ### 1. Monotonicity of the `\mathcal{I}_n` Integrand -/

/-- Derivative of the `\mathcal{I}_n` base integrand on `(0, ∞)` (`main.tex:110–111`). -/
theorem hasDerivAt_mathcalIIntegrand {ν x : ℝ} (hx : 0 < x) :
    HasDerivAt (mathcalIIntegrand ν)
      (-Real.exp (-x) * (Real.Gamma (1 + ν) *
        (Real.besselI ν x - Real.besselI (ν + 1) x) / (x / 2) ^ ν)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.Gamma (1 + ν) * Real.besselI ν t / (t / 2) ^ ν)
      (Real.Gamma (1 + ν) * ((x / 2) ^ (-ν) * Real.besselI (ν + 1) x)) x :=
    ((Real.hasDerivAt_rpow_neg_mul_besselI ν hx.ne').const_mul
      (Real.Gamma (1 + ν))).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hx)
        fun t (ht : 0 < t) ↦ by
          dsimp only; rw [Real.rpow_neg (half_pos ht).le, div_eq_mul_inv]; ring)
  refine ((h1.mul h2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [mathcalIIntegrand_apply])).congr_deriv ?_
  rw [Real.rpow_neg (half_pos hx).le]; simp only [div_eq_mul_inv]; ring

/-- The derivative of `mathcalIIntegrand ν` is strictly negative on `(0, ∞)` for `-1/2 ≤ ν`. -/
theorem deriv_mathcalIIntegrand_neg {ν x : ℝ} (hν : -1 / 2 ≤ ν) (hx : 0 < x) :
    deriv (mathcalIIntegrand ν) x < 0 := by
  rw [(hasDerivAt_mathcalIIntegrand hx).deriv]
  have hrat : Real.besselI (ν + 1) x / Real.besselI ν x < 1 := by
    rw [← Real.besselIRatio_eq_div ν hx]; exact Real.besselIRatio_lt_one hν x
  have hdiff := sub_pos.mpr ((div_lt_one (Real.besselI_pos (by linarith) hx)).mp hrat)
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + ν)
  nlinarith [Real.exp_pos (-x), div_pos (mul_pos hG hdiff) (Real.rpow_pos_of_pos (half_pos hx) ν)]

/-- Strict antitonicity of `mathcalIIntegrand ν` on `(0, ∞)` for `-1/2 ≤ ν`. -/
theorem strictAntiOn_mathcalIIntegrand_Ioi {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    StrictAntiOn (mathcalIIntegrand ν) (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) (continuousOn_mathcalIIntegrand ν)
    fun _ hx ↦ deriv_mathcalIIntegrand_neg hν (by simpa using hx)

/-- Strict antitonicity of `mathcalIIntegrand ν` extended at `0` by `1` on `[0, ∞)`
(`main.tex:109`). -/
theorem strictAntiOn_mathcalIIntegrand {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    StrictAntiOn (fun x : ℝ ↦ if x = 0 then 1 else mathcalIIntegrand ν x) (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx0
  · dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_right_iff.mpr fun h ↦ absurd h hxy.ne']
    have hle : mathcalIIntegrand ν (y / 2) ≤ 1 := by
      refine ge_of_tendsto (tendsto_mathcalIIntegrand_nhdsGT_zero (ν := ν) (by linarith)) ?_
      filter_upwards [Ioc_mem_nhdsGT (half_pos hxy)] with w hw
      rcases eq_or_lt_of_le hw.2 with rfl | hlt
      · exact le_rfl
      · exact (strictAntiOn_mathcalIIntegrand_Ioi hν hw.1 (half_pos hxy) hlt).le
    exact (strictAntiOn_mathcalIIntegrand_Ioi hν (half_pos hxy) hxy (half_lt_self hxy)).trans_le hle
  · dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0.ne',
      ite_eq_right_iff.mpr fun h ↦ absurd h (hx0.trans hxy).ne']
    exact strictAntiOn_mathcalIIntegrand_Ioi hν hx0 (hx0.trans hxy) hxy

/-! ### 2. Global Analytic Extension `scaledBesselI` and Phase Map `\psi_I` -/

/-- Global real-analytic function `v ↦ \Gamma(1 + \nu) \, {}_0\tilde{F}_1(; \nu + 1; v / 4)`,
equal to `\Gamma(1 + \nu) I_\nu(\sqrt{v}) / (\sqrt{v} / 2)^\nu` for `v > 0`. -/
def scaledBesselIVar (ν v : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (v / 4 : ℝ)).re * Real.Gamma (1 + ν)
/-- Unfolds `scaledBesselIVar`. -/
theorem scaledBesselIVar_def : scaledBesselIVar = fun ν v ↦
    (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (v / 4 : ℝ)).re *
      Real.Gamma (1 + ν) := by rfl
/-- Pointwise evaluation of `scaledBesselIVar`. -/
@[simp, grind =] theorem scaledBesselIVar_apply (ν v : ℝ) : scaledBesselIVar ν v =
    (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (v / 4 : ℝ)).re *
      Real.Gamma (1 + ν) := by rfl
/-- Global real-analytic extension of `\Gamma(1 + \nu) I_\nu(x) / (x / 2)^\nu`. -/
def scaledBesselI (ν x : ℝ) : ℝ := scaledBesselIVar ν (x ^ 2)
/-- Unfolds `scaledBesselI`. -/
theorem scaledBesselI_def : scaledBesselI = fun ν x ↦ scaledBesselIVar ν (x ^ 2) := by rfl
/-- Pointwise evaluation of `scaledBesselI`. -/
@[simp, grind =]
theorem scaledBesselI_apply (ν x : ℝ) : scaledBesselI ν x = scaledBesselIVar ν (x ^ 2) := by rfl
/-- Value of `scaledBesselIVar` at `0` for `-1 < ν`. -/
theorem scaledBesselIVar_zero {ν : ℝ} (hν : -1 < ν) : scaledBesselIVar ν 0 = 1 := by
  rw [scaledBesselIVar_apply, zero_div, Complex.ofReal_zero,
    Complex.regularizedHGFun_zero_singleton_ofReal_zero_re, add_comm ν 1,
    inv_mul_cancel₀ (Real.Gamma_pos_of_pos (by linarith)).ne']
/-- Value of `scaledBesselI` at `0` for `-1 < ν`. -/
theorem scaledBesselI_zero {ν : ℝ} (hν : -1 < ν) : scaledBesselI ν 0 = 1 := by
  rw [scaledBesselI_apply, sq, mul_zero, scaledBesselIVar_zero hν]
/-- Evenness of `scaledBesselI`. -/
theorem scaledBesselI_neg (ν x : ℝ) : scaledBesselI ν (-x) = scaledBesselI ν x := by
  simp only [scaledBesselI_apply, neg_sq]
/-- Coincidence with `mathcalIHatIntegrand` for `x > 0`. -/
theorem scaledBesselI_eq_mathcalIHatIntegrand {ν x : ℝ} (hx : 0 < x) :
    scaledBesselI ν x = mathcalIHatIntegrand ν x := by
  rw [scaledBesselI_apply, scaledBesselIVar_apply, mathcalIHatIntegrand_apply,
    Real.besselI_eq_rpow_mul, show x ^ 2 / 4 = (x / 2) ^ 2 by ring]
  field_simp [(Real.rpow_pos_of_pos (half_pos hx) ν).ne']
/-- Power series representation of `scaledBesselIVar ν v`. -/
theorem hasSum_scaledBesselIVar (ν v : ℝ) :
    HasSum (fun j : ℕ ↦ (Real.Gamma (1 + ν) / (4 ^ j * (j ! : ℝ) * Real.Gamma (1 + ν + j))) *
        v ^ j) (scaledBesselIVar ν v) := by
  refine ((Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (ν + 1) (v / 4)).mul_right
    (Real.Gamma (1 + ν))).congr_fun fun j ↦ ?_
  rw [div_pow, show (1 : ℝ) + ν + (j : ℝ) = ν + 1 + (j : ℝ) by ring]; ring
/-- Lower bound `1 ≤ scaledBesselIVar ν v` for `-1 < ν` and `0 ≤ v`. -/
theorem one_le_scaledBesselIVar {ν v : ℝ} (hν : -1 < ν) (hv : 0 ≤ v) :
    1 ≤ scaledBesselIVar ν v := by
  have h0 : (Real.Gamma (1 + ν) / (4 ^ 0 * ((0 : ℕ)! : ℝ) * Real.Gamma (1 + ν + (0 : ℕ)))) *
      v ^ 0 = 1 := by simp [div_self (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + ν)).ne']
  rw [← h0]; refine le_hasSum (hasSum_scaledBesselIVar ν v) 0 fun j _ ↦ ?_
  have := Real.Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)] : 0 < 1 + ν + j)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + ν); positivity
/-- Positivity of `scaledBesselIVar ν v` for `-1 < ν` and `0 ≤ v`. -/
theorem scaledBesselIVar_pos {ν v : ℝ} (hν : -1 < ν) (hv : 0 ≤ v) : 0 < scaledBesselIVar ν v :=
  zero_lt_one.trans_le (one_le_scaledBesselIVar hν hv)
/-- Lower bound `1 ≤ scaledBesselI ν x` for all `x : ℝ` when `-1 < ν`. -/
theorem one_le_scaledBesselI {ν : ℝ} (hν : -1 < ν) (x : ℝ) : 1 ≤ scaledBesselI ν x :=
  one_le_scaledBesselIVar hν (sq_nonneg x)
/-- Global positivity of `scaledBesselI ν x` for all `x : ℝ` when `-1 < ν`. -/
theorem scaledBesselI_pos {ν : ℝ} (hν : -1 < ν) (x : ℝ) : 0 < scaledBesselI ν x :=
  zero_lt_one.trans_le (one_le_scaledBesselI hν x)
/-- Global real-analyticity of `scaledBesselIVar ν`. -/
theorem analyticAt_scaledBesselIVar (ν v : ℝ) : AnalyticAt ℝ (scaledBesselIVar ν) v :=
  ((((Complex.reCLM.analyticAt _).comp (((Complex.analyticAt_regularizedHGFun_zero
    ((v / 4 : ℝ) : ℂ)).restrictScalars).comp (Complex.ofRealCLM.analyticAt (v / 4)))).comp_of_eq
    ((analyticAt_id (𝕜 := ℝ) (E := ℝ)).div analyticAt_const four_ne_zero) rfl).mul
    analyticAt_const).congr (Eventually.of_forall fun t ↦ (scaledBesselIVar_apply ν t).symm)
/-- Global real-analyticity of `scaledBesselI ν`. -/
theorem analyticAt_scaledBesselI (ν x : ℝ) : AnalyticAt ℝ (scaledBesselI ν) x :=
  ((analyticAt_scaledBesselIVar ν (x ^ 2)).comp_of_eq ((analyticAt_id (𝕜 := ℝ) (E := ℝ)).pow 2)
    rfl).congr (Eventually.of_forall fun t ↦ (scaledBesselI_apply ν t).symm)
/-- Derivative of `scaledBesselIVar ν` at any `v : ℝ`. -/
theorem hasDerivAt_scaledBesselIVar (ν v : ℝ) :
    HasDerivAt (scaledBesselIVar ν)
      ((1 / 4 : ℝ) * (Complex.regularizedHGFun 0 {((ν + 2 : ℝ) : ℂ)} (v / 4 : ℝ)).re *
        Real.Gamma (1 + ν)) v := by
  have hd := ((Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (ν + 1) (v / 4)).comp
    v ((hasDerivAt_id v).div_const 4)).mul_const (Real.Gamma (1 + ν))
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (scaledBesselIVar_apply ν t).symm)).congr_deriv ?_
  simp only [show ((ν + 1 : ℝ) : ℂ) + 1 = ((ν + 2 : ℝ) : ℂ) by push_cast; ring]; ring
/-- Derivative of `scaledBesselI ν` at any `x : ℝ` for `-1 < ν`. -/
theorem hasDerivAt_scaledBesselI {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
    HasDerivAt (scaledBesselI ν) (Real.besselIRatio ν x * scaledBesselI ν x) x := by
  refine (((hasDerivAt_scaledBesselIVar ν (x ^ 2)).comp x
    ((hasDerivAt_id x).pow 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hpos : (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (x ^ 2 / 4 : ℝ)).re ≠ 0 :=
    left_ne_zero_of_mul (by simpa [scaledBesselI_apply, scaledBesselIVar_apply] using
      (scaledBesselI_pos hν x).ne')
  rw [Real.besselIRatio_def, Real.besselIRatioDiv_def, scaledBesselI_apply, scaledBesselIVar_apply,
    show (((x / 2) ^ 2 : ℝ) : ℂ) = ((x ^ 2 / 4 : ℝ) : ℂ) from congrArg Complex.ofReal (by ring)]
  norm_num at hpos ⊢; field_simp [hpos]; ring
/-- Global real-analytic phase map `\psi_I(x) = x - \log(\Gamma(1 + \nu) I_\nu(x) / (x / 2)^\nu)`
for `\mathcal{I}_n` (`main.tex:115`). -/
def psiI (ν x : ℝ) : ℝ := x - Real.log (scaledBesselI ν x)
/-- Unfolds `psiI`. -/
theorem psiI_def : psiI = fun ν x ↦ x - Real.log (scaledBesselI ν x) := by rfl
/-- Pointwise evaluation of `psiI`. -/
@[simp, grind =]
theorem psiI_apply (ν x : ℝ) : psiI ν x = x - Real.log (scaledBesselI ν x) := by rfl
/-- Value at `0`: `\psi_I(0) = 0` for `-1 < ν`. -/
theorem psiI_zero {ν : ℝ} (hν : -1 < ν) : psiI ν 0 = 0 := by
  rw [psiI_apply, scaledBesselI_zero hν, Real.log_one, sub_zero]
/-- Connection to `mathcalIIntegrand` on `(0, ∞)`. -/
theorem psiI_eq_neg_log_mathcalIIntegrand {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    psiI ν x = -Real.log (mathcalIIntegrand ν x) := by
  rw [psiI_apply, mathcalIIntegrand_apply, ← mathcalIHatIntegrand_apply,
    ← scaledBesselI_eq_mathcalIHatIntegrand hx,
    Real.log_mul (Real.exp_pos _).ne' (scaledBesselI_pos hν x).ne', Real.log_exp]; ring
/-- Exponential identity `exp (-psiI ν x) = mathcalIIntegrand ν x` for `x > 0`. -/
theorem exp_neg_psiI_eq_mathcalIIntegrand {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    Real.exp (-psiI ν x) = mathcalIIntegrand ν x := by
  rw [psiI_eq_neg_log_mathcalIIntegrand hν hx, neg_neg, Real.exp_log (mathcalIIntegrand_pos hν hx)]
/-- Global real-analyticity of `psiI ν` for `-1 < ν`. -/
theorem analyticAt_psiI {ν : ℝ} (hν : -1 < ν) (x : ℝ) : AnalyticAt ℝ (psiI ν) x :=
  ((analyticAt_id (𝕜 := ℝ) (E := ℝ)).sub
    ((analyticAt_scaledBesselI ν x).log (scaledBesselI_pos hν x))).congr
    (Eventually.of_forall fun _ ↦ rfl)
/-- Global derivative of `psiI ν` for `-1 < ν`. -/
theorem hasDerivAt_psiI {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
    HasDerivAt (psiI ν) (1 - Real.besselIRatio ν x) x :=
  (((hasDerivAt_id x).sub ((hasDerivAt_scaledBesselI hν x).log
    (scaledBesselI_pos hν x).ne')).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by rw [mul_div_cancel_right₀ _ (scaledBesselI_pos hν x).ne'])
/-- Origin slope `deriv (psiI ν) 0 = 1` for `-1 < ν`. -/
theorem deriv_psiI_zero {ν : ℝ} (hν : -1 < ν) : deriv (psiI ν) 0 = 1 := by
  rw [(hasDerivAt_psiI hν 0).deriv, Real.besselIRatio_zero, sub_zero]
/-- Positivity of `deriv (psiI ν) x` on all of `ℝ` for `-1/2 ≤ ν`. -/
theorem deriv_psiI_pos {ν : ℝ} (hν : -1 / 2 ≤ ν) (x : ℝ) : 0 < deriv (psiI ν) x := by
  rw [(hasDerivAt_psiI (by linarith) x).deriv]; exact sub_pos.mpr (Real.besselIRatio_lt_one hν x)
/-- Global strict monotonicity of `psiI ν` on `ℝ` for `-1/2 ≤ ν`. -/
theorem strictMono_psiI {ν : ℝ} (hν : -1 / 2 ≤ ν) : StrictMono (psiI ν) :=
  strictMono_of_deriv_pos fun x ↦ deriv_psiI_pos hν x
/-- Strict monotonicity of `psiI ν` on `[0, ∞)` for `-1/2 ≤ ν`. -/
theorem strictMonoOn_psiI_Ici {ν : ℝ} (hν : -1 / 2 ≤ ν) : StrictMonoOn (psiI ν) (Set.Ici 0) :=
  (strictMono_psiI hν).strictMonoOn (Set.Ici 0)
/-- Growth `psiI ν x → +∞` as `x → +∞` for `-1/2 < ν` (`main.tex:116`). -/
theorem tendsto_psiI_atTop {ν : ℝ} (hν : -1 / 2 < ν) : Tendsto (psiI ν) atTop atTop := by
  have hν1 : -1 < ν := by linarith
  let C₀ : ℝ := Real.Gamma (1 + ν) * (2 : ℝ) ^ ν / Real.sqrt (2 * Real.pi)
  have hlim_base :
      Tendsto (fun x : ℝ ↦ mathcalIIntegrand ν x * x ^ (ν + 1 / 2)) atTop (𝓝 C₀) := by
    refine (show Tendsto _ atTop (𝓝 C₀) by
      simpa only [mul_one] using
        (Real.tendsto_sqrt_mul_exp_neg_mul_besselI ν).const_mul C₀).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [C₀]; rw [mathcalIIntegrand_apply, Real.div_rpow hx.le zero_le_two,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_eq_rpow x,
      show ν + 1 / 2 = ν + (1 / 2 : ℝ) by ring, Real.rpow_add hx]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
      (Real.rpow_pos_of_pos hx ν).ne', (Real.rpow_pos_of_pos zero_lt_two ν).ne']
  have hzero : Tendsto (mathcalIIntegrand ν) atTop (𝓝 0) :=
    (show Tendsto _ atTop (𝓝 (0 : ℝ)) by
      simpa only [mul_zero] using
        hlim_base.mul (tendsto_rpow_neg_atTop (by linarith : 0 < ν + 1 / 2))).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
        rw [mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, mul_one])
  exact (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ mathcalIIntegrand_pos hν1 hx)))).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ (psiI_eq_neg_log_mathcalIIntegrand hν1 hx).symm)
/-- Bijectivity onto `(0, ∞)`: `(psiI ν) '' Set.Ioi 0 = Set.Ioi 0` for `-1/2 < ν`. -/
theorem image_psiI_Ioi_zero {ν : ℝ} (hν : -1 / 2 < ν) : (psiI ν) '' Set.Ioi 0 = Set.Ioi 0 := by
  have hν1 : -1 < ν := by linarith
  refine subset_antisymm
    (by rintro _ ⟨x, hx, rfl⟩; rw [mem_Ioi, ← psiI_zero hν1]; exact strictMono_psiI hν.le hx)
    fun τ (hτ : 0 < τ) ↦ ?_
  obtain ⟨b, hb0, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_psiI_atTop hν).eventually (Ioi_mem_atTop τ))).exists
  have himg := (show ContinuousOn (psiI ν) (Set.Icc 0 b) from fun x _ ↦
    (analyticAt_psiI hν1 x).continuousAt.continuousWithinAt).image_Ioo_of_strictMonoOn hb0.le
    ((strictMono_psiI hν.le).strictMonoOn (Set.Icc 0 b))
  rw [psiI_zero hν1] at himg
  rcases himg.symm.subset ⟨hτ, hb⟩ with ⟨x, hx, rfl⟩; exact ⟨x, hx.1, rfl⟩
/-- Global inverse `x(\tau)` of `\tau = \psi_I(x)`. -/
def invPsiI (ν : ℝ) : ℝ → ℝ := Function.invFun (psiI ν)
/-- Unfolds `invPsiI`. -/
theorem invPsiI_def : invPsiI = fun ν ↦ Function.invFun (psiI ν) := by rfl
/-- Pointwise evaluation of `invPsiI`. -/
@[simp] theorem invPsiI_apply (ν τ : ℝ) : invPsiI ν τ = Function.invFun (psiI ν) τ := by rfl
/-- Left inverse `invPsiI ν (psiI ν x) = x` for `-1/2 ≤ ν`. -/
theorem invPsiI_psiI {ν : ℝ} (hν : -1 / 2 ≤ ν) (x : ℝ) : invPsiI ν (psiI ν x) = x :=
  Function.leftInverse_invFun (strictMono_psiI hν).injective x
/-- Origin value `invPsiI ν 0 = 0` for `-1/2 ≤ ν`. -/
theorem invPsiI_zero {ν : ℝ} (hν : -1 / 2 ≤ ν) : invPsiI ν 0 = 0 := by
  have h0 := invPsiI_psiI hν 0; rwa [psiI_zero (by linarith)] at h0
/-- Right inverse `psiI ν (invPsiI ν τ) = τ` for `0 ≤ τ` and `-1/2 < ν`. -/
theorem psiI_invPsiI {ν : ℝ} (hν : -1 / 2 < ν) {τ : ℝ} (hτ : 0 ≤ τ) :
    psiI ν (invPsiI ν τ) = τ := by
  rcases eq_or_lt_of_le hτ with rfl | hτ0
  · rw [invPsiI_zero hν.le, psiI_zero (by linarith)]
  · rcases (image_psiI_Ioi_zero hν).symm.subset hτ0 with ⟨x, _, rfl⟩
    exact Function.invFun_eq ⟨x, rfl⟩
/-- Positivity `0 < invPsiI ν τ` for `0 < τ` and `-1/2 < ν`. -/
theorem invPsiI_pos {ν : ℝ} (hν : -1 / 2 < ν) {τ : ℝ} (hτ : 0 < τ) : 0 < invPsiI ν τ :=
  (strictMono_psiI hν.le).lt_iff_lt.mp
    (by rw [psiI_zero (by linarith), psiI_invPsiI hν hτ.le]; exact hτ)
private lemma invPsiI_eventuallyEq_localInverse {ν : ℝ} (hν : -1 / 2 < ν) :
    let hν1 : -1 < ν := by linarith
    let hψ := analyticAt_psiI hν1 0
    let hψ' : deriv (psiI ν) 0 ≠ 0 := by rw [deriv_psiI_zero hν1]; exact one_ne_zero
    invPsiI ν =ᶠ[𝓝 (0 : ℝ)]
      hψ.hasStrictDerivAt.localInverse (psiI ν) (deriv (psiI ν) 0) 0 hψ' := by
  have hν1 : -1 < ν := by linarith
  have hψ := analyticAt_psiI hν1 0
  have hψ' : deriv (psiI ν) 0 ≠ 0 := by rw [deriv_psiI_zero hν1]; exact one_ne_zero
  have hg := hψ.hasStrictDerivAt.eventually_right_inverse hψ'; rw [psiI_zero hν1] at hg
  exact hg.mono fun _ hτ ↦ (congrArg (invPsiI ν) hτ.symm).trans (invPsiI_psiI hν.le _)
/-- Local analyticity of `invPsiI ν` at `0` for `-1/2 < ν`. -/
theorem analyticAt_invPsiI {ν : ℝ} (hν : -1 / 2 < ν) : AnalyticAt ℝ (invPsiI ν) 0 := by
  have hν1 : -1 < ν := by linarith
  have hψ := analyticAt_psiI hν1 0
  have hψ' : deriv (psiI ν) 0 ≠ 0 := by rw [deriv_psiI_zero hν1]; exact one_ne_zero
  have hg := hψ.analyticAt_localInverse hψ'; rw [psiI_zero hν1] at hg
  exact hg.congr (invPsiI_eventuallyEq_localInverse hν).symm
/-- Change-of-variable identity (`\ref{e32}`, `main.tex:118`) and integrability equivalence for
`\mathcal{I}_n`. -/
theorem mathcalI_eq_integral_invPsiI {ν : ℝ} (hν : -1 / 2 < ν) (n : ℝ) :
    (IntegrableOn (fun τ : ℝ ↦ Real.exp (-n * τ) * deriv (invPsiI ν) τ) (Set.Ioi 0) volume ↔
        1 < n * (ν + 1 / 2)) ∧
      mathcalI ν n = ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-n * τ) * deriv (invPsiI ν) τ := by
  have hν1 : -1 < ν := by linarith
  have hcov := integral_exp_neg_mul_eq_inverse isOpen_Ioi
    ((strictMono_psiI hν.le).strictMonoOn (Set.Ioi 0)) (image_psiI_Ioi_zero hν)
    (fun x _ ↦ hasDerivAt_psiI hν1 x) (fun x _ ↦ sub_pos.mpr (Real.besselIRatio_lt_one hν.le x))
    (fun τ hτ ↦ invPsiI_pos hν hτ) (fun τ hτ ↦ psiI_invPsiI hν hτ.le) n
  have hcongr : Set.EqOn (fun x : ℝ ↦ (mathcalIIntegrand ν x) ^ n)
      (fun x : ℝ ↦ Real.exp (-n * psiI ν x)) (Set.Ioi 0) := fun x (hx : 0 < x) ↦ by
    dsimp only; rw [← exp_neg_psiI_eq_mathcalIIntegrand hν1 hx, ← Real.exp_mul]; congr 1; ring
  exact ⟨by rw [← hcov.1, ← integrableOn_congr_fun hcongr measurableSet_Ioi,
    integrableOn_mathcalI_iff hν],
    by rw [mathcalI_apply, setIntegral_congr_fun measurableSet_Ioi hcongr, hcov.2]⟩

/-! ### 3. Series Inversion `A_0, \dots, A_8`, Explicit Coefficients, and Section 2 Errata -/

private def qadd : List ℤ → List ℤ → List ℤ
  | [], q => q | p, [] => p | a :: p, b :: q => (a + b) :: qadd p q
private def qsmul (c : ℤ) : List ℤ → List ℤ
  | [] => [] | a :: p => (c * a) :: qsmul c p
private def qmul : List ℤ → List ℤ → List ℤ
  | [], _ => [] | a :: p, q => qadd (qsmul a q) (0 :: qmul p q)
private def qisZero : List ℤ → Bool
  | [] => true | a :: p => a == 0 && qisZero p
private def qpow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1] | n + 1 => qmul p (qpow p n)
private def evalZ (p : List ℤ) (ν : ℝ) : ℝ := p.foldr (fun a acc ↦ (a : ℝ) + ν * acc) 0
private lemma evalZ_cons (a : ℤ) (p : List ℤ) (ν : ℝ) :
    evalZ (a :: p) ν = (a : ℝ) + ν * evalZ p ν := rfl
private lemma evalZ_qadd (p q : List ℤ) (ν : ℝ) : evalZ (qadd p q) ν = evalZ p ν + evalZ q ν := by
  induction p generalizing q with
  | nil => cases q <;> simp [qadd, evalZ]
  | cons a p ih => cases q with | nil => simp [qadd, evalZ] | cons b q =>
    simp only [qadd, evalZ_cons, Int.cast_add, ih q]; ring
private lemma evalZ_qsmul (c : ℤ) (p : List ℤ) (ν : ℝ) :
    evalZ (qsmul c p) ν = (c : ℝ) * evalZ p ν := by
  induction p with
  | nil => simp [qsmul, evalZ]
  | cons a p ih => simp only [qsmul, evalZ_cons, Int.cast_mul, ih]; ring
private lemma evalZ_qmul (p q : List ℤ) (ν : ℝ) : evalZ (qmul p q) ν = evalZ p ν * evalZ q ν := by
  induction p generalizing q with | nil => simp [qmul, evalZ] | cons a p ih =>
    simp only [qmul, evalZ_qadd, evalZ_qsmul, evalZ_cons, Int.cast_zero, zero_add, ih q]; ring
private lemma evalZ_eq_zero_of_qisZero {p : List ℤ} (hp : qisZero p = true) (ν : ℝ) :
    evalZ p ν = 0 := by
  induction p with | nil => rfl | cons a p ih =>
    simp only [qisZero, Bool.and_eq_true, beq_iff_eq] at hp; simp [evalZ_cons, hp.1, ih hp.2]
private lemma evalZ_qpow (p : List ℤ) (n : ℕ) (ν : ℝ) : evalZ (qpow p n) ν = (evalZ p ν) ^ n := by
  induction n with
  | zero => simp [qpow, evalZ]
  | succ n ih => simp [qpow, evalZ_qmul, ih, pow_succ']
private def factors : List (List ℤ) :=
  [[2], [3], [5], [1, 1], [2, 1], [3, 1], [4, 1], [5, 1], [6, 1]]
private lemma evalZ_mem_factors_pos {ν : ℝ} (hν : -1 < ν) {f : List ℤ} (hf : f ∈ factors) :
    0 < evalZ f ν := by
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [evalZ] <;> linarith
private structure RF where
  num : List ℤ
  exps : List ℕ
  deriving DecidableEq
private def rfzero : RF := ⟨[], []⟩
private def rfone : RF := ⟨[1], []⟩
private def rfnegOne : RF := ⟨[-1], []⟩
private def denExps : List (List ℤ) → List ℕ → ℝ → ℝ
  | [], _, _ => 1 | _ :: _, [], _ => 1 | f :: fs, e :: es, ν => evalZ f ν ^ e * denExps fs es ν
private def evalRF (r : RF) (ν : ℝ) : ℝ := evalZ r.num ν / denExps factors r.exps ν
private lemma evalRF_rfzero (ν : ℝ) : evalRF rfzero ν = 0 := by simp [evalRF, rfzero, evalZ]
private lemma denExps_pos (fs : List (List ℤ)) (es : List ℕ) (ν : ℝ)
    (hfs : ∀ f ∈ fs, 0 < evalZ f ν) : 0 < denExps fs es ν := by
  induction fs generalizing es with
  | nil => simp [denExps]
  | cons f fs ih => cases es with
    | nil => simp [denExps]
    | cons e es =>
      exact mul_pos (pow_pos (hfs f List.mem_cons_self) e)
        (ih es fun g hg ↦ hfs g (List.mem_cons_of_mem f hg))
private def maxExps : List ℕ → List ℕ → List ℕ
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => max x y :: maxExps xs ys
private def addExps : List ℕ → List ℕ → List ℕ
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: addExps xs ys
private def leExps : List ℕ → List ℕ → Prop
  | [], _ => True | _ :: _, [] => False | x :: xs, m :: ms => x ≤ m ∧ leExps xs ms
private def scaleZ : List (List ℤ) → List ℕ → List ℕ → List ℤ
  | [], _, _ => [1] | _, _, [] => [1]
  | f :: fs, [], m :: ms => let t := scaleZ fs [] ms; if m == 0 then t else qmul (qpow f m) t
  | f :: fs, e :: es, m :: ms =>
    let t := scaleZ fs es ms; if m ≤ e then t else qmul (qpow f (m - e)) t
private lemma leExps_maxExps_left (xs ys : List ℕ) : leExps xs (maxExps xs ys) := by
  induction xs generalizing ys with
  | nil => trivial
  | cons x xs ih => cases ys with
    | nil => exact ⟨le_rfl, by simpa [show maxExps xs [] = xs by cases xs <;> rfl] using ih []⟩
    | cons y ys => exact ⟨le_max_left x y, ih ys⟩
private lemma leExps_maxExps_right (xs ys : List ℕ) : leExps ys (maxExps xs ys) := by
  induction xs generalizing ys with
  | nil => induction ys with | nil => trivial | cons _ _ ih => exact ⟨le_rfl, ih⟩
  | cons x xs ih => cases ys with | nil => trivial | cons y ys => exact ⟨le_max_right x y, ih ys⟩
private lemma denExps_scaleZ (fs : List (List ℤ)) (es ms : List ℕ) (ν : ℝ) (hle : leExps es ms) :
    denExps fs ms ν = denExps fs es ν * evalZ (scaleZ fs es ms) ν := by
  induction fs generalizing es ms with
  | nil => simp [denExps, scaleZ, evalZ]
  | cons f fs ih => cases ms with
    | nil => cases es with | nil => simp [denExps, scaleZ, evalZ] | cons _ _ => exact hle.elim
    | cons m ms => cases es with
      | nil =>
        have hnil : denExps fs [] ν = 1 := by cases fs <;> rfl
        simp only [denExps, scaleZ, hnil, one_mul, ih [] ms True.intro]
        by_cases hm : m = 0
        · simp [hm]
        · simp only [beq_iff_eq, hm, ↓reduceIte, evalZ_qmul, evalZ_qpow]
      | cons e es =>
        simp only [leExps] at hle; simp only [denExps, scaleZ, ih es ms hle.2]
        split_ifs with hm
        · have hme : m = e := Nat.le_antisymm hm hle.1; subst hme; ring
        · rw [evalZ_qmul, evalZ_qpow, show evalZ f ν ^ m = evalZ f ν ^ e * evalZ f ν ^ (m - e) by
            rw [← pow_add, Nat.add_sub_of_le hle.1]]; ring
private lemma denExps_addExps (fs : List (List ℤ)) (xs ys : List ℕ) (ν : ℝ) :
    denExps fs (addExps xs ys) ν = denExps fs xs ν * denExps fs ys ν := by
  induction fs generalizing xs ys with
  | nil => simp [denExps]
  | cons f fs ih => cases xs with | nil => simp [addExps, denExps] | cons x xs =>
    cases ys with | nil => simp [addExps, denExps] | cons y ys =>
      simp only [addExps, denExps, pow_add, ih xs ys]; ring
private def rfadd (x y : RF) : RF :=
  if qisZero x.num then y else if qisZero y.num then x else
    let ms := maxExps x.exps y.exps
    ⟨qadd (qmul x.num (scaleZ factors x.exps ms)) (qmul y.num (scaleZ factors y.exps ms)), ms⟩
private def rfmul (x y : RF) : RF :=
  if qisZero x.num || qisZero y.num then rfzero else ⟨qmul x.num y.num, addExps x.exps y.exps⟩
private lemma evalRF_rfadd (x y : RF) {ν : ℝ} (hν : -1 < ν) :
    evalRF (rfadd x y) ν = evalRF x ν + evalRF y ν := by
  by_cases hx : qisZero x.num = true
  · simp [rfadd, hx, evalRF, evalZ_eq_zero_of_qisZero hx ν]
  · by_cases hy : qisZero y.num = true
    · simp [rfadd, hx, hy, evalRF, evalZ_eq_zero_of_qisZero hy ν]
    · have hden : ∀ es, denExps factors es ν ≠ 0 := fun es ↦
        (denExps_pos factors es ν fun _ hf ↦ evalZ_mem_factors_pos hν hf).ne'
      have hsc : ∀ (a : RF) (ms : List ℕ), leExps a.exps ms →
          evalZ a.num ν * evalZ (scaleZ factors a.exps ms) ν =
            evalRF a ν * denExps factors ms ν := fun a ms hle ↦ by
        rw [evalRF, denExps_scaleZ factors a.exps ms ν hle, ← mul_assoc,
          div_mul_cancel₀ _ (hden a.exps)]
      simp only [rfadd, hx, hy, Bool.false_eq_true, ↓reduceIte]
      rw [evalRF, evalZ_qadd, evalZ_qmul, evalZ_qmul, div_eq_iff (hden _), add_mul,
        hsc x _ (leExps_maxExps_left _ _), hsc y _ (leExps_maxExps_right _ _)]
private lemma evalRF_rfmul (x y : RF) (ν : ℝ) : evalRF (rfmul x y) ν = evalRF x ν * evalRF y ν := by
  by_cases h : (qisZero x.num || qisZero y.num) = true
  · simp only [rfmul, h, ↓reduceIte, evalRF_rfzero]
    rcases Bool.or_eq_true _ _ |>.mp h with hx | hy
    · simp [evalRF, evalZ_eq_zero_of_qisZero hx ν]
    · simp [evalRF, evalZ_eq_zero_of_qisZero hy ν]
  · simp only [rfmul, h, Bool.false_eq_true, ↓reduceIte, evalRF, evalZ_qmul, denExps_addExps]; ring
private def polySmul (c : RF) (f : List RF) : List RF :=
  if qisZero c.num then [] else f.map (rfmul c)
private def polyAdd : List RF → List RF → List RF
  | [], g => g | f, [] => f | a :: f, b :: g => rfadd a b :: polyAdd f g
private def polyTake : ℕ → List RF → List RF
  | 0, _ => [] | _ + 1, [] => [] | n + 1, a :: f => a :: polyTake n f
private def polyMulTrunc : ℕ → List RF → List RF → List RF
  | _, [], _ => [] | 0, _, _ => []
  | n + 1, a :: f, g => polyTake (n + 1) (polyAdd (polySmul a g) (rfzero :: polyMulTrunc n f g))
private def polyCompTrunc (N : ℕ) : List RF → List RF → List RF
  | [], _ => [] | c :: q', p => polyTake N (polyAdd [c] (polyMulTrunc N p (polyCompTrunc N q' p)))
private def toPolyRF : List RF → ℝ → Polynomial ℝ
  | [], _ => 0 | a :: f', ν => Polynomial.C (evalRF a ν) + Polynomial.X * toPolyRF f' ν
private lemma toPolyRF_polySmul (c : RF) (f : List RF) (ν : ℝ) :
    toPolyRF (polySmul c f) ν = Polynomial.C (evalRF c ν) * toPolyRF f ν := by
  by_cases hc : qisZero c.num = true
  · simp [polySmul, hc, evalRF, evalZ_eq_zero_of_qisZero hc ν, toPolyRF]
  · simp only [polySmul, hc, Bool.false_eq_true, ↓reduceIte]
    induction f with | nil => simp [toPolyRF] | cons a f ih =>
      simp only [List.map_cons, toPolyRF, evalRF_rfmul c a ν, ih, map_mul]; ring
private lemma toPolyRF_polyAdd (f g : List RF) {ν : ℝ} (hν : -1 < ν) :
    toPolyRF (polyAdd f g) ν = toPolyRF f ν + toPolyRF g ν := by
  induction f generalizing g with
  | nil => cases g <;> simp [polyAdd, toPolyRF]
  | cons a f ih => cases g with | nil => simp [polyAdd, toPolyRF] | cons b g =>
    simp only [polyAdd, toPolyRF, evalRF_rfadd a b hν, ih g, map_add]; ring
private lemma coeff_toPolyRF_polyTake (N : ℕ) (f : List RF) (ν : ℝ) {k : ℕ} (hk : k < N) :
    (toPolyRF (polyTake N f) ν).coeff k = (toPolyRF f ν).coeff k := by
  induction N generalizing f k with
  | zero => exact (Nat.not_lt_zero k hk).elim
  | succ n ih => cases f with | nil => simp [polyTake] | cons a f => cases k with
    | zero => simp [polyTake, toPolyRF]
    | succ k => simp only [polyTake, toPolyRF, Polynomial.coeff_add, Polynomial.coeff_C_succ,
        Polynomial.coeff_X_mul, zero_add]; exact ih f (Nat.lt_of_succ_lt_succ hk)
private lemma coeff_toPolyRF_polyMulTrunc (N : ℕ) (f g : List RF) {ν : ℝ} (hν : -1 < ν)
    {k : ℕ} (hk : k < N) :
    (toPolyRF (polyMulTrunc N f g) ν).coeff k = (toPolyRF f ν * toPolyRF g ν).coeff k := by
  induction N generalizing f k with
  | zero => exact (Nat.not_lt_zero k hk).elim
  | succ n ih => cases f with | nil => simp [polyMulTrunc, toPolyRF] | cons a f =>
    simp only [polyMulTrunc]
    rw [coeff_toPolyRF_polyTake (n + 1) _ ν hk, toPolyRF_polyAdd _ _ hν, toPolyRF_polySmul a g ν,
      show toPolyRF (a :: f) ν * toPolyRF g ν = Polynomial.C (evalRF a ν) * toPolyRF g ν +
        Polynomial.X * (toPolyRF f ν * toPolyRF g ν) by simp only [toPolyRF]; ring,
      Polynomial.coeff_add, Polynomial.coeff_add]
    congr 1; cases k with
    | zero => simp [toPolyRF, evalRF_rfzero]
    | succ k => simp only [toPolyRF, evalRF_rfzero, map_zero, zero_add, Polynomial.coeff_X_mul]
                exact ih f (Nat.lt_of_succ_lt_succ hk)
private lemma coeff_toPolyRF_polyCompTrunc (N : ℕ) (q p : List RF) {ν : ℝ} (hν : -1 < ν)
    {k : ℕ} (hk : k < N) :
    (toPolyRF (polyCompTrunc N q p) ν).coeff k = ((toPolyRF q ν).comp (toPolyRF p ν)).coeff k := by
  induction q generalizing k with | nil => simp [polyCompTrunc, toPolyRF] | cons c q' ih =>
    simp only [polyCompTrunc]
    rw [coeff_toPolyRF_polyTake N _ ν hk, toPolyRF_polyAdd _ _ hν, Polynomial.coeff_add,
      coeff_toPolyRF_polyMulTrunc N _ _ hν hk,
      show (toPolyRF (c :: q') ν).comp (toPolyRF p ν) = Polynomial.C (evalRF c ν) +
        toPolyRF p ν * (toPolyRF q' ν).comp (toPolyRF p ν) by simp [toPolyRF],
      show toPolyRF [c] ν = Polynomial.C (evalRF c ν) by simp [toPolyRF], Polynomial.coeff_add]
    congr 1; simp only [Polynomial.coeff_mul]
    exact Finset.sum_congr rfl fun pq hp ↦ by
      rw [ih (((Finset.mem_antidiagonal.mp hp) ▸ Nat.le_add_left pq.2 pq.1).trans_lt hk)]
private lemma toPolyRF_eq_zero_of_all {L : List RF} (h : L.all (fun r ↦ qisZero r.num) = true)
    (ν : ℝ) : toPolyRF L ν = 0 := by
  induction L with | nil => rfl | cons r L ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [toPolyRF, evalRF, evalZ_eq_zero_of_qisZero h.1 ν, ih h.2]
private lemma natDegree_toPolyRF_le (f : List RF) (ν : ℝ) :
    (toPolyRF f ν).natDegree ≤ f.length - 1 := by
  induction f with
  | nil => simp [toPolyRF]
  | cons a f ih =>
    by_cases hf : f = []
    · subst hf; simp [toPolyRF]
    · have hlen : 1 ≤ f.length := List.length_pos_of_ne_nil hf
      have hle := Polynomial.natDegree_add_le (Polynomial.C (evalRF a ν))
        (Polynomial.X * toPolyRF f ν)
      have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := toPolyRF f ν)
      rw [Polynomial.natDegree_C] at hle; rw [Polynomial.natDegree_X] at hmul
      simp only [toPolyRF, List.length_cons, Nat.add_sub_cancel]; omega
private lemma continuous_eval_poly (P : Polynomial ℝ) : Continuous (fun x : ℝ ↦ P.eval x) := by
  simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
private lemma isBigO_pow_mul_continuous {K : ℕ} {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    (fun x : ℝ ↦ x ^ K * g x) =O[𝓝 0] (fun x ↦ x ^ K) := by
  simpa using (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ K) (𝓝 0)).mul
    (Asymptotics.isBigO_const_of_tendsto hg.tendsto one_ne_zero)
private lemma isBigO_pow_of_le {a b : ℕ} (hab : a ≤ b) :
    (fun x : ℝ ↦ x ^ b) =O[𝓝 0] (fun x ↦ x ^ a) :=
  (show (fun x : ℝ ↦ x ^ b) = fun x ↦ x ^ a * x ^ (b - a) by
    ext x; rw [← pow_add, Nat.add_sub_of_le hab]) ▸
    isBigO_pow_mul_continuous (continuous_pow (b - a)).continuousAt
private lemma polynomial_eval_isBigO_sub {P : Polynomial ℝ} {f g : ℝ → ℝ} {N : ℕ}
    (hf : f =O[𝓝 0] (fun _ ↦ (1 : ℝ))) (hg : g =O[𝓝 0] (fun _ ↦ (1 : ℝ)))
    (hdiff : (fun x ↦ f x - g x) =O[𝓝 0] (fun x ↦ x ^ N)) :
    (fun x ↦ P.eval (f x) - P.eval (g x)) =O[𝓝 0] (fun x ↦ x ^ N) := by
  rw [show (fun x ↦ P.eval (f x) - P.eval (g x)) =
      fun x ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (f x ^ k - g x ^ k) by
    ext x; simp only [Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib, mul_sub]]
  refine Asymptotics.IsBigO.fun_sum fun k _ ↦ Asymptotics.IsBigO.const_mul_left ?_ (P.coeff k)
  have hbd : (fun x ↦ ∑ j ∈ Finset.range k, f x ^ j * g x ^ (k - 1 - j)) =O[𝓝 0]
      (fun _ ↦ (1 : ℝ)) :=
    Asymptotics.IsBigO.fun_sum fun j _ ↦ by simpa using (hf.pow j).mul (hg.pow (k - 1 - j))
  simpa [fun x ↦ (geom_sum₂_mul (f x) (g x) k).symm.trans (mul_comm _ _)] using hdiff.mul hbd
private lemma coeff_sub_eq_zero_of_all {N : ℕ} {P : Polynomial ℝ} {A B : List RF} {ν : ℝ}
    (hν : -1 < ν) (hPA : ∀ k < N, P.coeff k = (toPolyRF A ν).coeff k)
    (hchk : (polyAdd A (polySmul rfnegOne B)).all (fun r ↦ qisZero r.num) = true) :
    (fun x : ℝ ↦ P.eval x - (toPolyRF B ν).eval x) =O[𝓝 0] (fun x ↦ x ^ N) := by
  obtain ⟨S, hS⟩ := (Polynomial.X_pow_dvd_iff (f := P - toPolyRF B ν)).mpr fun k hk ↦ by
    rw [Polynomial.coeff_sub, hPA k hk]
    have hadd : (toPolyRF (polyAdd A (polySmul rfnegOne B)) ν).coeff k = 0 := by
      rw [toPolyRF_eq_zero_of_all hchk ν, Polynomial.coeff_zero]
    rw [toPolyRF_polyAdd _ _ hν, toPolyRF_polySmul _ _ ν, Polynomial.coeff_add] at hadd
    have hneg : evalRF rfnegOne ν = -1 := by simp [evalRF, rfnegOne, factors, denExps, evalZ]
    simpa [hneg, sub_eq_add_neg] using hadd
  exact (isBigO_pow_mul_continuous (continuous_eval_poly S).continuousAt).congr_left fun x ↦ by
    rw [← Polynomial.eval_sub, hS, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
private lemma coeff_comp_sub_X_of_check {N : ℕ} {q p : List RF} {ν : ℝ} (hν : -1 < ν)
    (hchk : (polyAdd (polyCompTrunc N q p) [rfzero, rfnegOne]).all (fun r ↦ qisZero r.num) = true) :
    ∀ k < N, ((toPolyRF q ν).comp (toPolyRF p ν) - Polynomial.X).coeff k = 0 := by
  intro k hk; rw [Polynomial.coeff_sub, ← coeff_toPolyRF_polyCompTrunc N q p hν hk]
  have hadd : (toPolyRF (polyAdd (polyCompTrunc N q p) [rfzero, rfnegOne]) ν).coeff k = 0 := by
    rw [toPolyRF_eq_zero_of_all hchk ν, Polynomial.coeff_zero]
  rw [toPolyRF_polyAdd _ _ hν] at hadd
  have h1 : toPolyRF [rfzero, rfnegOne] ν = -Polynomial.X := by
    simp [toPolyRF, evalRF, rfzero, rfnegOne, factors, denExps, evalZ]
  rwa [h1, Polynomial.coeff_add, Polynomial.coeff_neg] at hadd

private def logRF : List RF :=
  [ rfzero, rfone, ⟨[-1], [1]⟩, ⟨[1], [0, 1]⟩, ⟨[-1], [2]⟩, ⟨[1], [0, 0, 1]⟩, ⟨[-1], [1, 1]⟩ ]
private def uHRF : List RF :=
  [ rfzero, ⟨[1], [2, 0, 0, 1]⟩, ⟨[1], [5, 0, 0, 1, 1]⟩, ⟨[1], [7, 1, 0, 1, 1, 1]⟩,
    ⟨[1], [11, 1, 0, 1, 1, 1, 1]⟩, ⟨[1], [13, 1, 1, 1, 1, 1, 1, 1]⟩,
    ⟨[1], [16, 2, 1, 1, 1, 1, 1, 1, 1]⟩ ]
private def qHRF : List RF :=
  [ rfzero, ⟨[1], [2, 0, 0, 1]⟩, ⟨[-1], [5, 0, 0, 2, 1]⟩, ⟨[1], [5, 1, 0, 3, 1, 1]⟩,
    ⟨[-11, -5], [10, 0, 0, 4, 2, 1, 1]⟩, ⟨[19, 7], [9, 0, 1, 5, 2, 1, 1, 1]⟩,
    ⟨[-473, -513, -181, -21], [12, 1, 0, 6, 3, 2, 1, 1, 1]⟩ ]
private def qIRF : List RF :=
  [ rfzero, rfone, ⟨[-1], [2, 0, 0, 1]⟩, rfzero, ⟨[1], [5, 0, 0, 2, 1]⟩, rfzero,
    ⟨[-1], [5, 1, 0, 3, 1, 1]⟩, rfzero, ⟨[11, 5], [10, 0, 0, 4, 2, 1, 1]⟩ ]
private def pIRF : List RF :=
  [ rfzero, rfone, ⟨[1], [2, 0, 0, 1]⟩, ⟨[1], [3, 0, 0, 2]⟩, ⟨[8, 3], [6, 0, 0, 3, 1]⟩,
    ⟨[8, 1], [7, 0, 0, 4, 1]⟩, ⟨[142, 11, -5], [9, 1, 0, 5, 1, 1]⟩,
    ⟨[272, 8, -71, -5], [10, 1, 0, 6, 2, 1]⟩,
    ⟨[2656, -1364, -1602, -137, 19], [14, 0, 0, 7, 2, 1, 1]⟩,
    ⟨[6816, -11740, -4770, 1035, 119], [15, 1, 0, 8, 2, 1, 1]⟩ ]
private def vHRF : List RF :=
  [ rfzero, ⟨[4, 4], []⟩, ⟨[2, 2], [0, 0, 0, 0, 1]⟩, ⟨[2, 0, -2], [0, 1, 0, 0, 2, 1]⟩,
    ⟨[-8, -17, -4, 5], [1, 1, 0, 0, 3, 1, 1]⟩,
    ⟨[56, 607, 1136, 586, -40, -41], [1, 1, 1, 0, 4, 2, 1, 1]⟩,
    ⟨[3336, 6338, -7727, -22528, -12494, -226, 469], [2, 2, 1, 0, 5, 2, 1, 1, 1]⟩ ]
private def rHRF : List RF :=
  [ rfone, ⟨[1], [2, 0, 0, 0, 1]⟩, ⟨[-1, -11], [5, 1, 0, 0, 2, 1]⟩,
    ⟨[-20, -9, 17], [7, 0, 0, 0, 3, 1, 1]⟩,
    ⟨[75404, 262439, 182205, -28031, -19409], [11, 2, 1, 0, 4, 2, 1, 1]⟩,
    ⟨[127864, -364742, -1417421, -966731, 8605, 48361], [13, 1, 1, 0, 5, 2, 1, 1, 1]⟩ ]
private def gHRF : List RF :=
  [ rfone, ⟨[1], [1, 0, 0, 0, 1]⟩, ⟨[1, -1], [1, 1, 0, 0, 2, 1]⟩,
    ⟨[-8, -9, 5], [3, 1, 0, 0, 3, 1, 1]⟩,
    ⟨[56, 551, 585, 1, -41], [3, 1, 1, 0, 4, 2, 1, 1]⟩,
    ⟨[3336, 3002, -10729, -11799, -695, 469], [4, 2, 1, 0, 5, 2, 1, 1, 1]⟩ ]
private lemma check_log_uH : (polyAdd (polyCompTrunc 7 logRF uHRF)
    (polySmul rfnegOne qHRF)).all (fun r ↦ qisZero r.num) = true := by decide
private lemma check_qI_pI : (polyAdd (polyCompTrunc 10 qIRF pIRF)
    [rfzero, rfnegOne]).all (fun r ↦ qisZero r.num) = true := by decide +kernel
private lemma check_qH_vH : (polyAdd (polyCompTrunc 7 qHRF vHRF)
    [rfzero, rfnegOne]).all (fun r ↦ qisZero r.num) = true := by decide
private lemma check_rH_sq_gH : (polyAdd (polyMulTrunc 6 rHRF rHRF)
    (polySmul rfnegOne gHRF)).all (fun r ↦ qisZero r.num) = true := by decide

private def bCoeff (ν : ℝ) (j : ℕ) : ℝ :=
  Real.Gamma (1 + ν) / (4 ^ j * (j ! : ℝ) * Real.Gamma (1 + ν + j))
private lemma bCoeff_zero {ν : ℝ} (hν : -1 < ν) : bCoeff ν 0 = 1 := by
  simp [bCoeff, div_self (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + ν)).ne']
private lemma bCoeff_succ {ν : ℝ} (hν : -1 < ν) (j : ℕ) :
    bCoeff ν (j + 1) = bCoeff ν j / (4 * (j + 1 : ℝ) * (ν + 1 + j)) := by
  have hpos : 0 < 1 + ν + (j : ℝ) := by linarith [j.cast_nonneg (α := ℝ)]
  have hadd : (1 : ℝ) + ν + ((j + 1 : ℕ) : ℝ) = (1 + ν + (j : ℝ)) + 1 := by push_cast; ring
  simp only [bCoeff, hadd, Real.Gamma_add_one hpos.ne', Nat.factorial_succ, pow_succ]
  push_cast; field_simp [(Real.Gamma_pos_of_pos hpos).ne', hpos.ne',
    (by linarith : ν + 1 + (j : ℝ) ≠ 0), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]; ring
private lemma scaledBesselIVar_sub_poly_isBigO {ν : ℝ} (hν : -1 < ν) (N : ℕ) :
    (fun v : ℝ ↦ scaledBesselIVar ν v - ∑ j ∈ Finset.range N, bCoeff ν j * v ^ j) =O[𝓝 0]
      (fun v ↦ v ^ N) := by
  have htail : Summable (fun m : ℕ ↦ bCoeff ν (N + m)) :=
    ((summable_nat_add_iff N).mpr (show Summable (fun j ↦ bCoeff ν j) by
      simpa [bCoeff] using (hasSum_scaledBesselIVar ν 1).summable)).congr
      fun m ↦ by rw [Nat.add_comm]
  have hb_nn : ∀ j : ℕ, 0 ≤ bCoeff ν j := fun j ↦ by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + ν)
    have := Real.Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)] : 0 < 1 + ν + j)
    simp only [bCoeff]; positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨∑' m : ℕ, bCoeff ν (N + m),
    eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun v hv ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hv
  have hsumv : HasSum (fun j : ℕ ↦ bCoeff ν j * v ^ j) (scaledBesselIVar ν v) := by
    simpa [bCoeff] using hasSum_scaledBesselIVar ν v
  have heq : scaledBesselIVar ν v - ∑ j ∈ Finset.range N, bCoeff ν j * v ^ j =
      v ^ N * ∑' m : ℕ, bCoeff ν (N + m) * v ^ m := by
    rw [← hsumv.tsum_eq, ← hsumv.summable.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right,
      ← tsum_mul_left]; congr 1; ext m; rw [add_comm m N, pow_add]; ring
  have hle : ∀ m : ℕ, ‖bCoeff ν (N + m) * v ^ m‖ ≤ bCoeff ν (N + m) := fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nn _), abs_pow]
    exact mul_le_of_le_one_right (hb_nn _) (pow_le_one₀ (abs_nonneg v) hv.le)
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle htail
  rw [heq, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (v ^ N)]
  exact (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum hle htail)) (norm_nonneg _)).trans_eq (mul_comm _ _)
private lemma log_one_add_sub_poly_isBigO (M : ℕ) :
    (fun u : ℝ ↦ Real.log (1 + u) -
        ∑ i ∈ Finset.range M, ((-1 : ℝ) ^ i / (i + 1 : ℝ)) * u ^ (i + 1)) =O[𝓝 0]
      (fun u ↦ u ^ (M + 1)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    fun u hu ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
  have hle := Real.abs_log_sub_add_sum_range_le (by rw [abs_neg]; linarith : |-u| < 1) M
  have hsum : (∑ i ∈ Finset.range M, (-u) ^ (i + 1) / (i + 1 : ℝ)) + Real.log (1 - -u) =
      Real.log (1 + u) - ∑ i ∈ Finset.range M, ((-1 : ℝ) ^ i / (i + 1 : ℝ)) * u ^ (i + 1) := by
    rw [sub_neg_eq_add, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 2; ext i; rw [neg_pow, pow_succ']; ring
  rw [hsum, abs_neg] at hle; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  exact hle.trans ((div_le_iff₀ (by linarith : 0 < 1 - |u|)).mpr
    (by nlinarith [pow_nonneg (abs_nonneg u) (M + 1)]))
private lemma toPolyRF_uHRF_eq {ν : ℝ} (hν : -1 < ν) (v : ℝ) :
    (toPolyRF uHRF ν).eval v =
      ∑ j ∈ Finset.range 7, (if j = 0 then 0 else bCoeff ν j) * v ^ j := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ :
      1 + ν ≠ 0 ∧ 2 + ν ≠ 0 ∧ 3 + ν ≠ 0 ∧ 4 + ν ≠ 0 ∧ 5 + ν ≠ 0 ∧ 6 + ν ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hb : ∀ j, bCoeff ν (j + 1) = bCoeff ν j / (4 * (j + 1 : ℝ) * ((j + 1 : ℝ) + ν)) :=
    fun j ↦ by rw [bCoeff_succ hν j]; ring
  have hb1 := hb 0; rw [bCoeff_zero hν] at hb1; have hb2 := hb 1; rw [hb1] at hb2
  have hb3 := hb 2; rw [hb2] at hb3; have hb4 := hb 3; rw [hb3] at hb4
  have hb5 := hb 4; rw [hb4] at hb5; have hb6 := hb 5; rw [hb5] at hb6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ↓reduceIte,
    OfNat.ofNat_ne_zero, one_ne_zero, uHRF, toPolyRF, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero, evalRF, factors, denExps,
    evalZ, rfzero, hb1, hb2, hb3, hb4, hb5, hb6]
  push_cast; norm_num; field_simp [h1, h2, h3, h4, h5, h6]; ring
private lemma toPolyRF_logRF_eq (ν u : ℝ) : (toPolyRF logRF ν).eval u =
    ∑ i ∈ Finset.range 6, ((-1 : ℝ) ^ i / (i + 1 : ℝ)) * u ^ (i + 1) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, logRF,
    toPolyRF, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_zero, evalRF, factors, denExps, evalZ, rfzero, rfone]; norm_num; ring

/-- Logarithmic phase `\hat{\psi}(v) = \log(\Gamma(1 + \nu) \, {}_0\tilde{F}_1(; \nu + 1; v / 4))`
in the variable `v = x ^ 2` for `\hat{\mathcal{I}}_n` (`main.tex:179–180`). -/
def phiHat (ν v : ℝ) : ℝ := Real.log (scaledBesselIVar ν v)
/-- Unfolds `phiHat`. -/
theorem phiHat_def : phiHat = fun ν v ↦ Real.log (scaledBesselIVar ν v) := by rfl
/-- Pointwise evaluation of `phiHat`. -/
@[simp, grind =]
theorem phiHat_apply (ν v : ℝ) : phiHat ν v = Real.log (scaledBesselIVar ν v) := by rfl

private lemma phiHat_sub_poly_isBigO {ν : ℝ} (hν : -1 < ν) :
    (fun v : ℝ ↦ phiHat ν v - (toPolyRF qHRF ν).eval v) =O[𝓝 0] (fun v ↦ v ^ 7) := by
  let u : ℝ → ℝ := fun v ↦ scaledBesselIVar ν v - 1
  have hu_poly : (fun v : ℝ ↦ u v - (toPolyRF uHRF ν).eval v) =O[𝓝 0] (fun v ↦ v ^ 7) :=
    (scaledBesselIVar_sub_poly_isBigO hν 7).congr_left fun v ↦ by
      rw [toPolyRF_uHRF_eq hν v]
      simp only [u, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, bCoeff_zero hν, pow_zero, mul_one]; ring
  have hU0 : (toPolyRF uHRF ν).eval 0 = 0 := by
    rw [toPolyRF_uHRF_eq hν 0]; simp [Finset.sum_range_succ]
  obtain ⟨R, hR⟩ := (Polynomial.X_dvd_iff (f := toPolyRF uHRF ν)).mpr
    (by rw [Polynomial.coeff_zero_eq_eval_zero, hU0])
  have hU_big1 : (fun v : ℝ ↦ (toPolyRF uHRF ν).eval v) =O[𝓝 0] (fun v ↦ v) :=
    (isBigO_pow_mul_continuous (K := 1) (continuous_eval_poly R).continuousAt).congr'
      (Eventually.of_forall fun v ↦ by
        dsimp only; rw [pow_one, hR, Polynomial.eval_mul, Polynomial.eval_X])
      (Eventually.of_forall fun _ ↦ pow_one _)
  have hu_ten : Tendsto u (𝓝 0) (𝓝 0) := by
    have h0 : u 0 = 0 := by dsimp only [u]; rw [scaledBesselIVar_zero hν, sub_self]
    have hc : ContinuousAt u 0 :=
      (analyticAt_scaledBesselIVar ν 0).continuousAt.sub continuousAt_const
    simpa [h0] using hc.tendsto
  have hlog : (fun v : ℝ ↦ phiHat ν v - (toPolyRF logRF ν).eval (u v)) =O[𝓝 0] (fun v ↦ v ^ 7) :=
    (((log_one_add_sub_poly_isBigO 6).comp_tendsto hu_ten).trans
      ((((hu_poly.trans ((isBigO_pow_of_le (by norm_num : 1 ≤ 7)).congr_right fun _ ↦
        pow_one _)).add hU_big1).congr_left fun _ ↦ by ring).pow 7)).congr_left fun v ↦ by
      dsimp only [Function.comp_apply]; rw [phiHat_apply, toPolyRF_logRF_eq ν (u v)]; simp [u]
  have hcomp1 := polynomial_eval_isBigO_sub (P := toPolyRF logRF ν)
    (Asymptotics.isBigO_const_of_tendsto hu_ten one_ne_zero)
    (Asymptotics.isBigO_const_of_tendsto
      (by simpa [hU0] using (continuous_eval_poly _).continuousAt.tendsto) one_ne_zero) hu_poly
  have hcomp2 : (fun v : ℝ ↦ ((toPolyRF logRF ν).comp (toPolyRF uHRF ν)).eval v -
      (toPolyRF qHRF ν).eval v) =O[𝓝 0] (fun v ↦ v ^ 7) :=
    coeff_sub_eq_zero_of_all hν
      (fun k hk ↦ (coeff_toPolyRF_polyCompTrunc 7 logRF uHRF hν hk).symm) check_log_uH
  refine ((hlog.add hcomp1).add hcomp2).congr_left fun v ↦ ?_; rw [Polynomial.eval_comp]; ring

/-- Exact rational coefficients `A_0, \dots, A_8` (`main.tex:132–135`, with the corrected
`1035 \nu^3` numerator in `A_8`) of `dx / d\tau = \sum_{k=0}^\infty A_k \tau^k`. -/
def exactSec2CoeffA (ν : ℝ) : ℕ → ℝ
  | 0 => 1 | 1 => 1 / (2 * (1 + ν)) | 2 => 3 / (8 * (1 + ν) ^ 2)
  | 3 => (8 + 3 * ν) / (16 * (1 + ν) ^ 3 * (2 + ν))
  | 4 => 5 * (8 + ν) / (128 * (1 + ν) ^ 4 * (2 + ν))
  | 5 => (142 + 11 * ν - 5 * ν ^ 2) / (256 * (1 + ν) ^ 5 * (2 + ν) * (3 + ν))
  | 6 => 7 * (272 + 8 * ν - 71 * ν ^ 2 - 5 * ν ^ 3) /
      (3072 * (1 + ν) ^ 6 * (2 + ν) ^ 2 * (3 + ν))
  | 7 => (2656 - 1364 * ν - 1602 * ν ^ 2 - 137 * ν ^ 3 + 19 * ν ^ 4) /
      (2048 * (1 + ν) ^ 7 * (2 + ν) ^ 2 * (3 + ν) * (4 + ν))
  | 8 => 3 * (6816 - 11740 * ν - 4770 * ν ^ 2 + 1035 * ν ^ 3 + 119 * ν ^ 4) /
      (32768 * (1 + ν) ^ 8 * (2 + ν) ^ 2 * (3 + ν) * (4 + ν))
  | _ => 0
/-- Unfolds `exactSec2CoeffA`. -/
theorem exactSec2CoeffA_def : exactSec2CoeffA = fun ν ↦ fun
    | 0 => 1 | 1 => 1 / (2 * (1 + ν)) | 2 => 3 / (8 * (1 + ν) ^ 2)
    | 3 => (8 + 3 * ν) / (16 * (1 + ν) ^ 3 * (2 + ν))
    | 4 => 5 * (8 + ν) / (128 * (1 + ν) ^ 4 * (2 + ν))
    | 5 => (142 + 11 * ν - 5 * ν ^ 2) / (256 * (1 + ν) ^ 5 * (2 + ν) * (3 + ν))
    | 6 => 7 * (272 + 8 * ν - 71 * ν ^ 2 - 5 * ν ^ 3) /
        (3072 * (1 + ν) ^ 6 * (2 + ν) ^ 2 * (3 + ν))
    | 7 => (2656 - 1364 * ν - 1602 * ν ^ 2 - 137 * ν ^ 3 + 19 * ν ^ 4) /
        (2048 * (1 + ν) ^ 7 * (2 + ν) ^ 2 * (3 + ν) * (4 + ν))
    | 8 => 3 * (6816 - 11740 * ν - 4770 * ν ^ 2 + 1035 * ν ^ 3 + 119 * ν ^ 4) /
        (32768 * (1 + ν) ^ 8 * (2 + ν) ^ 2 * (3 + ν) * (4 + ν))
    | _ => 0 := by rfl
/-- Pointwise evaluation of `exactSec2CoeffA`. -/
theorem exactSec2CoeffA_apply (ν : ℝ) (k : ℕ) : exactSec2CoeffA ν k = match k with
    | 0 => 1 | 1 => 1 / (2 * (1 + ν)) | 2 => 3 / (8 * (1 + ν) ^ 2)
    | 3 => (8 + 3 * ν) / (16 * (1 + ν) ^ 3 * (2 + ν))
    | 4 => 5 * (8 + ν) / (128 * (1 + ν) ^ 4 * (2 + ν))
    | 5 => (142 + 11 * ν - 5 * ν ^ 2) / (256 * (1 + ν) ^ 5 * (2 + ν) * (3 + ν))
    | 6 => 7 * (272 + 8 * ν - 71 * ν ^ 2 - 5 * ν ^ 3) /
        (3072 * (1 + ν) ^ 6 * (2 + ν) ^ 2 * (3 + ν))
    | 7 => (2656 - 1364 * ν - 1602 * ν ^ 2 - 137 * ν ^ 3 + 19 * ν ^ 4) /
        (2048 * (1 + ν) ^ 7 * (2 + ν) ^ 2 * (3 + ν) * (4 + ν))
    | 8 => 3 * (6816 - 11740 * ν - 4770 * ν ^ 2 + 1035 * ν ^ 3 + 119 * ν ^ 4) /
        (32768 * (1 + ν) ^ 8 * (2 + ν) ^ 2 * (3 + ν) * (4 + ν))
    | _ => 0 := by cases k <;> rfl

private lemma psiI_sub_poly_isBigO {ν : ℝ} (hν : -1 < ν) :
    (fun x : ℝ ↦ psiI ν x - (toPolyRF qIRF ν).eval x) =O[𝓝 0] (fun x ↦ x ^ 10) := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ :
      1 + ν ≠ 0 ∧ 2 + ν ≠ 0 ∧ 3 + ν ≠ 0 ∧ 4 + ν ≠ 0 ∧ 5 + ν ≠ 0 ∧ 6 + ν ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hphi := ((phiHat_sub_poly_isBigO hν).comp_tendsto
    (by simpa using (continuous_pow 2).tendsto (0 : ℝ))).trans
    ((isBigO_pow_of_le (by norm_num : 10 ≤ 14)).congr_left fun x ↦ by
      dsimp only [Function.comp_apply]; ring)
  have hq_diff : (fun x : ℝ ↦ (toPolyRF qHRF ν).eval (x ^ 2) -
      (x - (toPolyRF qIRF ν).eval x)) =O[𝓝 0] (fun x ↦ x ^ 10) := by
    have hsplit : ∀ x : ℝ, (toPolyRF qHRF ν).eval (x ^ 2) - (x - (toPolyRF qIRF ν).eval x) =
        evalRF ⟨[19, 7], [9, 0, 1, 5, 2, 1, 1, 1]⟩ ν * x ^ 10 +
        evalRF ⟨[-473, -513, -181, -21], [12, 1, 0, 6, 3, 2, 1, 1, 1]⟩ ν * x ^ 12 := fun x ↦ by
      simp only [qHRF, qIRF, toPolyRF, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_zero, evalRF, factors, denExps, evalZ, rfzero, rfone]
      norm_num; field_simp [h1, h2, h3, h4, h5, h6]; ring
    simp_rw [hsplit]; exact ((Asymptotics.isBigO_refl _ _).const_mul_left _).add
      ((isBigO_pow_of_le (by norm_num : 10 ≤ 12)).const_mul_left _)
  refine (hphi.neg_left.sub hq_diff).congr_left fun x ↦ ?_
  dsimp only [Function.comp_apply]; rw [psiI_apply, scaledBesselI_apply, phiHat_apply]; ring
private lemma coeff_deriv_pIRF {ν : ℝ} (hν : -1 < ν) {k : ℕ} (hk : k < 9) :
    (Polynomial.derivative (toPolyRF pIRF ν)).coeff k = exactSec2CoeffA ν k := by
  have ⟨h1, h2, h3, h4⟩ : 1 + ν ≠ 0 ∧ 2 + ν ≠ 0 ∧ 3 + ν ≠ 0 ∧ 4 + ν ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [Polynomial.coeff_derivative]; rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals try omega
  · simp only [pIRF, toPolyRF, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add, exactSec2CoeffA_apply,
      evalRF, factors, denExps, evalZ, rfone]; norm_num
  all_goals
    simp only [pIRF, toPolyRF, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add, exactSec2CoeffA_apply,
      evalRF, factors, denExps, evalZ, rfone]
    norm_num; field_simp [h1, h2, h3, h4]; first | done | ring
private lemma toPolyRF_pIRF_deriv_eq {ν : ℝ} (hν : -1 < ν) (τ : ℝ) :
    (Polynomial.derivative (toPolyRF pIRF ν)).eval τ =
      ∑ k ∈ Finset.range 9, exactSec2CoeffA ν k * τ ^ k := by
  have hdeg : (Polynomial.derivative (toPolyRF pIRF ν)).natDegree < 9 :=
    (Polynomial.natDegree_derivative_le (p := toPolyRF pIRF ν)).trans_lt
      (by have := (natDegree_toPolyRF_le pIRF ν).trans_eq (by decide : pIRF.length - 1 = 9); omega)
  rw [Polynomial.eval_eq_sum_range' hdeg]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [coeff_deriv_pIRF hν (Finset.mem_range.mp hk)]
/-- Polynomial Taylor matching (`k = 0..8`) for `deriv (invPsiI ν)` at `0`
(`main.tex:128, 132–135`). -/
theorem invPsiI_deriv_sub_polynomial_isBigO {ν : ℝ} (hν : -1 / 2 < ν) :
    (fun τ : ℝ ↦ deriv (invPsiI ν) τ - ∑ k ∈ Finset.range 9, exactSec2CoeffA ν k * τ ^ k) =O[𝓝 0]
      (fun τ ↦ τ ^ 9) := by
  have hν1 : -1 < ν := by linarith
  have hloc := localInverse_deriv_sub_polynomial_isBigO (K := 9) (analyticAt_psiI hν1 0)
    (psiI_zero hν1) (by rw [deriv_psiI_zero hν1]; exact zero_lt_one)
    (by simp [pIRF, toPolyRF, evalRF, evalZ, rfzero]) (psiI_sub_poly_isBigO hν1)
    fun k hk ↦ coeff_comp_sub_X_of_check hν1 check_qI_pI k (Nat.lt_succ_of_le hk)
  exact hloc.congr' ((Filter.EventuallyEq.deriv (invPsiI_eventuallyEq_localInverse hν)).mono
    fun τ hτ ↦ by dsimp only; rw [hτ, toPolyRF_pIRF_deriv_eq hν1 τ]) EventuallyEq.rfl
/-- Exact Taylor coefficients `deriv^(k)(invPsiI ν')(0) / k! = exactSec2CoeffA ν k` for `k < 9`. -/
theorem iteratedDeriv_deriv_invPsiI_eq_exactSec2CoeffA {ν : ℝ} (hν : -1 / 2 < ν) {k : ℕ}
    (hk : k < 9) :
    iteratedDeriv k (deriv (invPsiI ν)) 0 / (k ! : ℝ) = exactSec2CoeffA ν k := by
  have hν1 : -1 < ν := by linarith
  rw [analyticAt_coeff_eq_of_sub_eval_isBigO (analyticAt_invPsiI hν).deriv
    ((invPsiI_deriv_sub_polynomial_isBigO hν).congr_left fun τ ↦ by
      rw [toPolyRF_pIRF_deriv_eq hν1 τ]) k hk, coeff_deriv_pIRF hν1 hk]
/-- Printed coefficient `A_8` from `main.tex:135` (containing the `1025 \nu^3` typo). -/
def printedSec2A8 (ν : ℝ) : ℝ :=
  3 * (6816 - 11740 * ν - 4770 * ν ^ 2 + 1025 * ν ^ 3 + 119 * ν ^ 4) /
    (32768 * (1 + ν) ^ 8 * (2 + ν) ^ 2 * (3 + ν) * (4 + ν))
/-- Unfolds `printedSec2A8`. -/
theorem printedSec2A8_def : printedSec2A8 = fun ν ↦
    3 * (6816 - 11740 * ν - 4770 * ν ^ 2 + 1025 * ν ^ 3 + 119 * ν ^ 4) /
      (32768 * (1 + ν) ^ 8 * (2 + ν) ^ 2 * (3 + ν) * (4 + ν)) := by rfl
/-- Pointwise evaluation of `printedSec2A8`. -/
@[simp, grind =] theorem printedSec2A8_apply (ν : ℝ) : printedSec2A8 ν =
    3 * (6816 - 11740 * ν - 4770 * ν ^ 2 + 1025 * ν ^ 3 + 119 * ν ^ 4) /
      (32768 * (1 + ν) ^ 8 * (2 + ν) ^ 2 * (3 + ν) * (4 + ν)) := by rfl
/-- Section 2 erratum (`main.tex:135`): printed `A_8` differs from `exactSec2CoeffA 1 8`
and from the true 8th derivative Taylor coefficient at `\nu = 1`. -/
theorem printedSec2A8_ne_exactSec2A8 :
    printedSec2A8 1 ≠ exactSec2CoeffA 1 8 ∧
      printedSec2A8 1 ≠ iteratedDeriv 8 (deriv (invPsiI 1)) 0 / ((8 : ℕ)! : ℝ) := by
  have hne : printedSec2A8 1 ≠ exactSec2CoeffA 1 8 := by
    rw [printedSec2A8_apply, exactSec2CoeffA_apply]; norm_num
  exact ⟨hne, fun h ↦ hne (h.trans (iteratedDeriv_deriv_invPsiI_eq_exactSec2CoeffA
    (ν := 1) (by norm_num) (k := 8) (by norm_num)))⟩
private lemma invPsiI_coeff_eq {ν : ℝ} (hν : -1 / 2 < ν) {k : ℕ} (hk : k < 9) :
    iteratedDeriv (k + 1) (invPsiI ν) 0 / (((k + 1)! : ℕ) : ℝ) =
      exactSec2CoeffA ν k / (k + 1 : ℝ) := by
  have hc := iteratedDeriv_deriv_invPsiI_eq_exactSec2CoeffA hν hk
  rw [← iteratedDeriv_succ' (n := k)] at hc
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← hc]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), (by positivity : (k : ℝ) + 1 ≠ 0)]
/-- Section 2 erratum (`main.tex:125`): the true `\tau^5` coefficient of `invPsiI \nu` at `0` is
`(8 + \nu) / (128 (1 + \nu)^4 (2 + \nu)) \ne 0` (printed with `\tau^4` in the text). -/
theorem iteratedDeriv_five_invPsiI_eq {ν : ℝ} (hν : -1 / 2 < ν) :
    iteratedDeriv 5 (invPsiI ν) 0 / ((5 : ℕ)! : ℝ) =
        (8 + ν) / (128 * (1 + ν) ^ 4 * (2 + ν)) ∧
      iteratedDeriv 5 (invPsiI ν) 0 / ((5 : ℕ)! : ℝ) ≠ 0 := by
  have ⟨h1, h2, h8⟩ : 0 < 1 + ν ∧ 0 < 2 + ν ∧ 0 < 8 + ν := ⟨by linarith, by linarith, by linarith⟩
  have h5 : iteratedDeriv 5 (invPsiI ν) 0 / ((5 : ℕ)! : ℝ) =
      (8 + ν) / (128 * (1 + ν) ^ 4 * (2 + ν)) := by
    rw [invPsiI_coeff_eq hν (k := 4) (by norm_num), exactSec2CoeffA_apply]
    push_cast; field_simp [h1.ne', h2.ne']; ring
  exact ⟨h5, h5 ▸ (by positivity : 0 < (8 + ν) / (128 * (1 + ν) ^ 4 * (2 + ν))).ne'⟩
/-- Section 2 erratum (`main.tex:125`): the sum of the two printed `\tau^4` coefficients differs
from the exact `\tau^4` coefficient `iteratedDeriv 4 (invPsiI \nu) 0 / 4!`. -/
theorem printedSec2Tau4Coeff_ne_exact {ν : ℝ} (hν : -1 / 2 < ν) :
    (8 + 3 * ν) / (64 * (1 + ν) ^ 3 * (2 + ν)) + (8 + ν) / (128 * (1 + ν) ^ 4 * (2 + ν)) ≠
      iteratedDeriv 4 (invPsiI ν) 0 / ((4 : ℕ)! : ℝ) := by
  have ⟨h1, h2, h8⟩ : 0 < 1 + ν ∧ 0 < 2 + ν ∧ 0 < 8 + ν := ⟨by linarith, by linarith, by linarith⟩
  rw [invPsiI_coeff_eq hν (k := 3) (by norm_num), exactSec2CoeffA_apply]; push_cast
  rw [show (8 + 3 * ν) / (16 * (1 + ν) ^ 3 * (2 + ν)) / (3 + 1 : ℝ) =
    (8 + 3 * ν) / (64 * (1 + ν) ^ 3 * (2 + ν)) by field_simp [h1.ne', h2.ne']; ring]
  intro heq; have h0 : (8 + ν) / (128 * (1 + ν) ^ 4 * (2 + ν)) = 0 := by linarith
  exact (by positivity : 0 < (8 + ν) / (128 * (1 + ν) ^ 4 * (2 + ν))).ne' h0
/-- Complex analytic extension of `\Gamma(1 + \nu) I_\nu(z) / (z / 2)^\nu`. -/
def scaledBesselIComplex (ν : ℝ) (z : ℂ) : ℂ :=
  Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (z ^ 2 / 4) * (Real.Gamma (1 + ν) : ℂ)
/-- Unfolds `scaledBesselIComplex`. -/
theorem scaledBesselIComplex_def : scaledBesselIComplex = fun ν z ↦
    Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (z ^ 2 / 4) * (Real.Gamma (1 + ν) : ℂ) := by
  rfl
/-- Pointwise evaluation of `scaledBesselIComplex`. -/
@[simp, grind =] theorem scaledBesselIComplex_apply (ν : ℝ) (z : ℂ) : scaledBesselIComplex ν z =
    Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (z ^ 2 / 4) * (Real.Gamma (1 + ν) : ℂ) := by
  rfl
/-- Global complex logarithmic derivative `1 - (scaledBesselIComplex ν)' / scaledBesselIComplex ν`
of `\psi_I` on `ℂ`. -/
def psiIComplexDeriv (ν : ℝ) (z : ℂ) : ℂ :=
  1 - deriv (scaledBesselIComplex ν) z / scaledBesselIComplex ν z
/-- Unfolds `psiIComplexDeriv`. -/
theorem psiIComplexDeriv_def : psiIComplexDeriv = fun ν z ↦
    1 - deriv (scaledBesselIComplex ν) z / scaledBesselIComplex ν z := by rfl
/-- Pointwise evaluation of `psiIComplexDeriv`. -/
@[simp, grind =] theorem psiIComplexDeriv_apply (ν : ℝ) (z : ℂ) : psiIComplexDeriv ν z =
    1 - deriv (scaledBesselIComplex ν) z / scaledBesselIComplex ν z := by rfl
/-- Principal-branch complex phase
`\psi_I(z) = z - \log(\Gamma(1 + \nu) I_\nu(z) / (z / 2)^\nu)`. -/
def psiIComplex (ν : ℝ) (z : ℂ) : ℂ := z - Complex.log (scaledBesselIComplex ν z)
/-- Unfolds `psiIComplex`. -/
theorem psiIComplex_def :
    psiIComplex = fun ν z ↦ z - Complex.log (scaledBesselIComplex ν z) := by rfl
/-- Pointwise evaluation of `psiIComplex`. -/
@[simp, grind =] theorem psiIComplex_apply (ν : ℝ) (z : ℂ) :
    psiIComplex ν z = z - Complex.log (scaledBesselIComplex ν z) := by rfl
/-- Complex differentiability and derivative of `scaledBesselIComplex ν`. -/
theorem hasDerivAt_scaledBesselIComplex (ν : ℝ) (z : ℂ) :
    HasDerivAt (scaledBesselIComplex ν)
      ((z / 2) * Complex.regularizedHGFun 0 {((ν + 2 : ℝ) : ℂ)} (z ^ 2 / 4) *
        (Real.Gamma (1 + ν) : ℂ)) z := by
  have hderiv_hgf : HasDerivAt (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)})
      (Complex.regularizedHGFun 0 {((ν + 2 : ℝ) : ℂ)} (z ^ 2 / 4)) (z ^ 2 / 4) := by
    have han := (Complex.analyticAt_regularizedHGFun_zero (b := {((ν + 1 : ℝ) : ℂ)})
      (z ^ 2 / 4)).differentiableAt.hasDerivAt
    have hsum1 := Complex.hasSum_deriv_regularizedHGFun
      (a := (0 : Multiset ℂ)) (b := {((ν + 1 : ℝ) : ℂ)}) (by simp) (z ^ 2 / 4)
    have hsum2 := Complex.hasSum_regularizedHGFun
      (a := (0 : Multiset ℂ)) (b := {((ν + 2 : ℝ) : ℂ)}) (by simp) (z ^ 2 / 4)
    have heq : (fun n : ℕ ↦ ((n : ℂ) + 1) *
          Complex.regularizedHGFunCoeff 0 {((ν + 1 : ℝ) : ℂ)} (n + 1) * (z ^ 2 / 4) ^ n) =
        fun n : ℕ ↦ Complex.regularizedHGFunCoeff 0 {((ν + 2 : ℝ) : ℂ)} n *
          (z ^ 2 / 4) ^ n := by
      ext n; simp only [Complex.regularizedHGFunCoeff_zero_singleton, Nat.factorial_succ]
      rw [show ((ν + 1 : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ) = ((ν + 2 : ℝ) : ℂ) + (n : ℂ) by
        push_cast; ring]; push_cast
      have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      by_cases hg : Complex.Gamma (((ν + 2 : ℝ) : ℂ) + n) = 0
      · push_cast at hg; rw [hg, mul_zero, inv_zero]; simp
      · push_cast at hg; field_simp [hn1, hg]
    rw [heq] at hsum1; rwa [hsum1.unique hsum2] at han
  refine (((hderiv_hgf.comp z ((hasDerivAt_pow 2 z).div_const 4)).mul_const
    (Real.Gamma (1 + ν) : ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
/-- Section 2 erratum (`main.tex:137`): on the entire imaginary axis `x = i y`, wherever
`scaledBesselIComplex ν (i y) ≠ 0`, the phase derivative has real part `1`, so
`psiIComplexDeriv ν (i y) ≠ 0`. -/
theorem not_psiI_deriv_eq_zero_on_imag (ν y : ℝ)
    (hne : scaledBesselIComplex ν (Complex.I * y) ≠ 0) :
    (psiIComplexDeriv ν (Complex.I * y)).re = 1 ∧ psiIComplexDeriv ν (Complex.I * y) ≠ 0 := by
  have harg : (Complex.I * (y : ℂ)) ^ 2 / 4 = ((-(y ^ 2 / 4) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  have him_val : (scaledBesselIComplex ν (Complex.I * y)).im = 0 := by
    rw [scaledBesselIComplex_apply, harg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.regularizedHGFun_zero_singleton_ofReal_im]; ring
  have hre_der : (deriv (scaledBesselIComplex ν) (Complex.I * y)).re = 0 := by
    rw [(hasDerivAt_scaledBesselIComplex ν (Complex.I * y)).deriv, harg]
    have him := Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 2) (-(y ^ 2 / 4))
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, him, zero_mul, mul_zero, sub_zero]; ring
  have hb_re : (scaledBesselIComplex ν (Complex.I * y)).re ≠ 0 :=
    fun h0 ↦ hne (Complex.ext h0 him_val)
  have hq_re : (deriv (scaledBesselIComplex ν) (Complex.I * y) /
      scaledBesselIComplex ν (Complex.I * y)).re *
      (scaledBesselIComplex ν (Complex.I * y)).re = 0 := by
    have hdiv := congrArg Complex.re (div_mul_cancel₀
      (deriv (scaledBesselIComplex ν) (Complex.I * y)) hne)
    rwa [Complex.mul_re, him_val, mul_zero, sub_zero, hre_der] at hdiv
  have hzero : (deriv (scaledBesselIComplex ν) (Complex.I * y) /
      scaledBesselIComplex ν (Complex.I * y)).re = 0 := (mul_eq_zero.mp hq_re).resolve_right hb_re
  have hre : (psiIComplexDeriv ν (Complex.I * y)).re = 1 := by
    rw [psiIComplexDeriv_apply, Complex.sub_re, Complex.one_re, hzero, sub_zero]
  exact ⟨hre, fun h0 ↦ by rw [h0, Complex.zero_re] at hre; norm_num at hre⟩
/-- Any local holomorphic branch `ψ : ℂ → ℂ` of `z - log(scaledBesselIComplex ν z)` around `i y`
satisfies `deriv ψ (i y) = psiIComplexDeriv ν (i y) ≠ 0`, refuting `main.tex:137`. -/
theorem not_local_branch_deriv_eq_zero_on_imag {ν y : ℝ} {ψ : ℂ → ℂ}
    (hdiff : DifferentiableAt ℂ ψ (Complex.I * y))
    (hbranch : ∀ᶠ z in 𝓝 (Complex.I * y), Complex.exp (z - ψ z) = scaledBesselIComplex ν z) :
    deriv ψ (Complex.I * y) = psiIComplexDeriv ν (Complex.I * y) ∧
      deriv ψ (Complex.I * y) ≠ 0 := by
  have hd : deriv (fun z ↦ Complex.exp (z - ψ z)) (Complex.I * y) =
      Complex.exp ((Complex.I * y) - ψ (Complex.I * y)) * (1 - deriv ψ (Complex.I * y)) :=
    (((Complex.hasDerivAt_exp _).comp (Complex.I * y)
      ((hasDerivAt_id _).sub hdiff.hasDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).deriv
  have hd_eq : Complex.exp ((Complex.I * y) - ψ (Complex.I * y)) * (1 - deriv ψ (Complex.I * y)) =
      deriv (scaledBesselIComplex ν) (Complex.I * y) := by
    rw [← hd, Filter.EventuallyEq.deriv_eq hbranch]
  rw [hbranch.self_of_nhds] at hd_eq
  have hne : scaledBesselIComplex ν (Complex.I * y) ≠ 0 :=
    hbranch.self_of_nhds ▸ Complex.exp_ne_zero _
  have hpsi_eq : deriv ψ (Complex.I * y) = psiIComplexDeriv ν (Complex.I * y) := by
    rw [psiIComplexDeriv_apply, ← hd_eq]; field_simp [hne]; ring
  exact ⟨hpsi_eq, hpsi_eq ▸ (not_psiI_deriv_eq_zero_on_imag ν y hne).2⟩
/-- Principal-branch version of `not_local_branch_deriv_eq_zero_on_imag` wherever
`scaledBesselIComplex ν (i y)` lies in `Complex.slitPlane`. -/
theorem not_psiIComplex_deriv_eq_zero_on_imag {ν y : ℝ}
    (hslit : scaledBesselIComplex ν (Complex.I * y) ∈ Complex.slitPlane) :
    deriv (psiIComplex ν) (Complex.I * y) = psiIComplexDeriv ν (Complex.I * y) ∧
      deriv (psiIComplex ν) (Complex.I * y) ≠ 0 := by
  have han : AnalyticAt ℂ (scaledBesselIComplex ν) (Complex.I * y) :=
    ((Complex.analyticAt_regularizedHGFun_zero _).comp
      (((analyticAt_id (𝕜 := ℂ) (E := ℂ)).pow 2).div analyticAt_const
        (by norm_num : (4 : ℂ) ≠ 0))).mul analyticAt_const
  exact not_local_branch_deriv_eq_zero_on_imag
    (((differentiableAt_id (𝕜 := ℂ)).sub (han.clog hslit).differentiableAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
    ((han.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hslit)).mono fun z hz ↦ by
      simp only [psiIComplex_apply, sub_sub_cancel]
      exact Complex.exp_log (Complex.slitPlane_ne_zero hz))

/-! ### 4. Theorem 1 (`\ref{e33th}`, `main.tex:143–150`): Poincaré Expansion of `\mathcal{I}_n` -/

/-- **Theorem 1 (All-orders Poincaré expansion of `\mathcal{I}_n`, `main.tex:143–150`)**:
For `-1 / 2 < ν`, `\mathcal{I}_n` admits an all-orders asymptotic expansion as `n → ∞` along
`n ^ (-(k + 1 : ℝ))` with coefficients `iteratedDeriv k (deriv (invPsiI ν)) 0`. -/
theorem theorem1_mathcalI_asymptotic {ν : ℝ} (hν : -1 / 2 < ν) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop (fun k (n : ℝ) ↦ n ^ (-(k + 1 : ℝ)))
      (mathcalI ν) (fun k ↦ iteratedDeriv k (deriv (invPsiI ν)) 0) := by
  let σ₀ : ℝ := 2 / (ν + 1 / 2)
  have hint : IntegrableOn (fun τ : ℝ ↦ Real.exp (-σ₀ * τ) • deriv (invPsiI ν) τ)
      (Set.Ioi 0) volume := by
    simpa [smul_eq_mul] using (mathcalI_eq_integral_invPsiI hν σ₀).1.mpr (by
      dsimp only [σ₀]; rw [div_mul_cancel₀ _ (by linarith : 0 < ν + 1 / 2).ne']; norm_num)
  have hf_exp : Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k (τ : ℝ) ↦ τ ^ k)
      (deriv (invPsiI ν)) (fun k ↦ iteratedDeriv k (deriv (invPsiI ν)) 0 / (k ! : ℝ)) := by
    rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]; intro N
    rw [Asymptotics.hasPoincareExpansion_iff]
    obtain ⟨G, hGa, hG⟩ :=
      AnalyticAt.exists_eventuallyEq_sum_add_pow_mul ((analyticAt_invPsiI hν).deriv) N
    refine ((isBigO_pow_mul_continuous hGa.continuousAt).mono nhdsWithin_le_nhds).congr'
      ((hG.mono fun τ hτ ↦ ?_).filter_mono nhdsWithin_le_nhds) (Eventually.of_forall fun _ ↦ rfl)
    have hs : ∑ i ∈ Finset.range N, (τ ^ i / (i ! : ℝ)) * iteratedDeriv i (deriv (invPsiI ν)) 0 =
        ∑ k ∈ Finset.range N, τ ^ k * (iteratedDeriv k (deriv (invPsiI ν)) 0 / (k ! : ℝ)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only; rw [hτ]; simp only [smul_eq_mul]; rw [hs, add_sub_cancel_left]
  have hlap := Asymptotics.hasAllOrdersPoincareExpansion_laplace_Ioi_pow hint hf_exp
  rw [Asymptotics.hasAllOrdersPoincareExpansion_iff] at hlap ⊢; intro N
  refine (Asymptotics.hasPoincareExpansion_iff.mp (hlap N)).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    simp_rw [smul_eq_mul]; rw [← (mathcalI_eq_integral_invPsiI hν n).2]
    refine congrArg (mathcalI ν n - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hpow : (n ^ (k + 1))⁻¹ = n ^ (-(k + 1 : ℝ)) := by
      rw [← Real.rpow_natCast n (k + 1), ← Real.rpow_neg hn.le]; push_cast; rfl
    rw [hpow, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    rw [← Real.rpow_natCast n (N + 1), ← Real.rpow_neg hn.le]; push_cast; rfl
/-- Order-`7` Poincaré expansion of `\mathcal{I}_n` in terms of `exactSec2CoeffA ν k`. -/
theorem theorem1_mathcalI_hasPoincareExpansion_seven {ν : ℝ} (hν : -1 / 2 < ν) :
    Asymptotics.HasPoincareExpansion atTop (fun k (n : ℝ) ↦ n ^ (-(k + 1 : ℝ)))
      (mathcalI ν) (fun k ↦ (k ! : ℝ) * exactSec2CoeffA ν k) 7 := by
  have h7 := Asymptotics.hasPoincareExpansion_iff.mp
    ((Asymptotics.hasAllOrdersPoincareExpansion_iff.mp (theorem1_mathcalI_asymptotic hν)) 7)
  rw [Asymptotics.hasPoincareExpansion_iff]
  refine h7.congr_left fun n ↦ congrArg (mathcalI ν n - ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hex := iteratedDeriv_deriv_invPsiI_eq_exactSec2CoeffA hν
    ((Finset.mem_range.mp hk).trans (by norm_num))
  dsimp only [smul_eq_mul]
  rw [← hex, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
/-- **Theorem 1 (Explicit 7-term expansion `\ref{e33th}`, `main.tex:145–148`)**. -/
theorem theorem1_mathcalI_explicit {ν : ℝ} (hν : -1 / 2 < ν) :
    (fun n : ℝ ↦ mathcalI ν n - n⁻¹ * (1 + 1 / (2 * (1 + ν) * n) +
        3 / (4 * (1 + ν) ^ 2 * n ^ 2) +
        3 * (8 + 3 * ν) / (8 * (1 + ν) ^ 3 * (2 + ν) * n ^ 3) +
        15 * (8 + ν) / (16 * (1 + ν) ^ 4 * (2 + ν) * n ^ 4) +
        15 * (142 + 11 * ν - 5 * ν ^ 2) / (32 * (1 + ν) ^ 5 * (2 + ν) * (3 + ν) * n ^ 5) +
        105 * (272 + 8 * ν - 71 * ν ^ 2 - 5 * ν ^ 3) /
          (64 * (1 + ν) ^ 6 * (2 + ν) ^ 2 * (3 + ν) * n ^ 6)))
      =O[atTop] (fun n : ℝ ↦ n ^ (-(8 : ℝ))) := by
  have h7 := Asymptotics.hasPoincareExpansion_iff.mp
    (theorem1_mathcalI_hasPoincareExpansion_seven hν)
  refine h7.congr' ?_ (Eventually.of_forall fun n ↦ by push_cast; ring_nf)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  have ⟨h1, h2, h3⟩ : 0 < 1 + ν ∧ 0 < 2 + ν ∧ 0 < 3 + ν := ⟨by linarith, by linarith, by linarith⟩
  have hrpow : ∀ m : ℕ, n ^ (-((m : ℝ) + 1)) = (n ^ (m + 1))⁻¹ := fun m ↦ by
    rw [Real.rpow_neg hn.le, ← Real.rpow_natCast n (m + 1)]; push_cast; rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    smul_eq_mul, exactSec2CoeffA_apply]
  rw [hrpow 0, hrpow 1, hrpow 2, hrpow 3, hrpow 4, hrpow 5, hrpow 6]
  norm_num; field_simp [hn.ne', h1.ne', h2.ne', h3.ne']; ring

/-! ### 5. Logarithmic Phase `\hat{\psi}` API (`phiHat`) and Local-Inverse Series -/

/-- Origin value `phiHat ν 0 = 0` for `-1 < ν`. -/
theorem phiHat_zero {ν : ℝ} (hν : -1 < ν) : phiHat ν 0 = 0 := by
  rw [phiHat_apply, scaledBesselIVar_zero hν, Real.log_one]

/-- Analyticity of `phiHat ν` at any `v ≥ 0` for `-1 < ν`. -/
theorem analyticAt_phiHat {ν v : ℝ} (hν : -1 < ν) (hv : 0 ≤ v) : AnalyticAt ℝ (phiHat ν) v :=
  ((analyticAt_scaledBesselIVar ν v).log (scaledBesselIVar_pos hν hv)).congr
    (Eventually.of_forall fun _ ↦ rfl)

private lemma deriv_scaledBesselIVar_eq (ν v : ℝ) (h1 : 1 + ν ≠ 0) :
    deriv (scaledBesselIVar ν) v = (4 * (1 + ν))⁻¹ * scaledBesselIVar (ν + 1) v := by
  rw [(hasDerivAt_scaledBesselIVar ν v).deriv, scaledBesselIVar_apply,
    show 1 + (ν + 1) = (1 + ν) + 1 by ring, Real.Gamma_add_one h1,
    show ((ν + 1 + 1 : ℝ) : ℂ) = ((ν + 2 : ℝ) : ℂ) by push_cast; ring]; field_simp [h1]

/-- Differentiability and derivative formula for `phiHat ν` at `v ≥ 0` when `-1 < ν`. -/
theorem hasDerivAt_phiHat {ν v : ℝ} (hν : -1 < ν) (hv : 0 ≤ v) :
    HasDerivAt (phiHat ν) (deriv (scaledBesselIVar ν) v / scaledBesselIVar ν v) v :=
  ((analyticAt_scaledBesselIVar ν v).differentiableAt.hasDerivAt.log
    (scaledBesselIVar_pos hν hv).ne').congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Origin slope `deriv (phiHat ν) 0 = (4 * (1 + ν))⁻¹` for `-1 < ν`. -/
theorem deriv_phiHat_zero {ν : ℝ} (hν : -1 < ν) : deriv (phiHat ν) 0 = (4 * (1 + ν))⁻¹ := by
  rw [(hasDerivAt_phiHat hν le_rfl).deriv,
    deriv_scaledBesselIVar_eq ν 0 (by linarith : 0 < 1 + ν).ne',
    scaledBesselIVar_zero hν, scaledBesselIVar_zero (by linarith), mul_one, div_one]

/-- Positivity of `deriv (phiHat ν) v` on `[0, ∞)` for `-1 < ν`. -/
theorem deriv_phiHat_pos {ν v : ℝ} (hν : -1 < ν) (hv : 0 ≤ v) : 0 < deriv (phiHat ν) v := by
  have h1 : 0 < 1 + ν := by linarith
  rw [(hasDerivAt_phiHat hν hv).deriv, deriv_scaledBesselIVar_eq ν v h1.ne']
  exact div_pos (mul_pos (inv_pos.mpr (by positivity))
    (scaledBesselIVar_pos (by linarith) hv)) (scaledBesselIVar_pos hν hv)

/-- Strict monotonicity of `phiHat ν` on `[0, ∞)` for `-1 < ν`. -/
theorem strictMonoOn_phiHat_Ici {ν : ℝ} (hν : -1 < ν) : StrictMonoOn (phiHat ν) (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    (fun _ hv ↦ (analyticAt_phiHat hν (mem_Ici.mp hv)).continuousAt.continuousWithinAt)
    fun _ hv ↦ deriv_phiHat_pos hν (by rw [interior_Ici] at hv; exact hv.le)

/-- Growth `phiHat ν v → +∞` as `v → +∞` for `-1 < ν`. -/
theorem tendsto_phiHat_atTop {ν : ℝ} (hν : -1 < ν) : Tendsto (phiHat ν) atTop atTop := by
  have h1 : 0 < 1 + ν := by linarith
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun v (hv : 0 ≤ v) ↦ ?_)
    (Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_left atTop (1 : ℝ)
      (tendsto_id.atTop_div_const (by positivity : 0 < 4 * (1 + ν)))))
  have hterm : (Real.Gamma (1 + ν) / (4 ^ 1 * ((1 : ℕ)! : ℝ) * Real.Gamma (1 + ν + (1 : ℕ)))) *
      v ^ 1 = v / (4 * (1 + ν)) := by
    rw [show (1 : ℝ) + ν + ((1 : ℕ) : ℝ) = (1 + ν) + 1 by push_cast; ring,
      Real.Gamma_add_one h1.ne']; field_simp [h1.ne']; ring
  have hs := sum_le_hasSum (Finset.range 2) (fun j _ ↦ by
    have := Real.Gamma_pos_of_pos h1
    have := Real.Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)] : 0 < 1 + ν + j)
    positivity) (hasSum_scaledBesselIVar ν v)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs
  rw [hterm, show (Real.Gamma (1 + ν) / (4 ^ 0 * ((0 : ℕ)! : ℝ) * Real.Gamma (1 + ν + (0 : ℕ)))) *
    v ^ 0 = 1 by simp [div_self (Real.Gamma_pos_of_pos h1).ne']] at hs
  rw [phiHat_apply]; dsimp only [Function.comp_apply, id_eq]
  exact Real.log_le_log (by positivity) hs

/-- Bijectivity onto `(0, ∞)`: `(phiHat ν) '' Set.Ioi 0 = Set.Ioi 0` for `-1 < ν`. -/
theorem image_phiHat_Ioi_zero {ν : ℝ} (hν : -1 < ν) : (phiHat ν) '' Set.Ioi 0 = Set.Ioi 0 := by
  refine subset_antisymm
    (by rintro _ ⟨v, hv, rfl⟩; rw [mem_Ioi, ← phiHat_zero hν]
        exact strictMonoOn_phiHat_Ici hν le_rfl hv.le hv)
    fun w (hw : 0 < w) ↦ ?_
  obtain ⟨b, hb0, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_phiHat_atTop hν).eventually (Ioi_mem_atTop w))).exists
  have himg := (show ContinuousOn (phiHat ν) (Set.Icc 0 b) from fun v hv ↦
    (analyticAt_phiHat hν hv.1).continuousAt.continuousWithinAt).image_Ioo_of_strictMonoOn hb0.le
    ((strictMonoOn_phiHat_Ici hν).mono (fun v hv ↦ hv.1))
  rw [phiHat_zero hν] at himg
  rcases himg.symm.subset ⟨hw, hb⟩ with ⟨v, hv, rfl⟩; exact ⟨v, hv.1, rfl⟩

private lemma toPolyRF_rHRF_hat_eq {ν : ℝ} (hν : -1 < ν) (w : ℝ) :
    (toPolyRF rHRF ν).eval w + 2 * w * (Polynomial.derivative (toPolyRF rHRF ν)).eval w =
      1 + 3 / (4 * (2 + ν)) * w -
        5 * (1 + 11 * ν) / (96 * (2 + ν) ^ 2 * (3 + ν)) * w ^ 2 -
        7 * (20 + 9 * ν - 17 * ν ^ 2) / (128 * (2 + ν) ^ 3 * (3 + ν) * (4 + ν)) * w ^ 3 +
        (75404 + 262439 * ν + 182205 * ν ^ 2 - 28031 * ν ^ 3 - 19409 * ν ^ 4) /
          (10240 * (2 + ν) ^ 4 * (3 + ν) ^ 2 * (4 + ν) * (5 + ν)) * w ^ 4 +
        11 * (127864 - 364742 * ν - 1417421 * ν ^ 2 - 966731 * ν ^ 3 +
          8605 * ν ^ 4 + 48361 * ν ^ 5) /
          (122880 * (2 + ν) ^ 5 * (3 + ν) ^ 2 * (4 + ν) * (5 + ν) * (6 + ν)) * w ^ 5 := by
  have ⟨h2, h3, h4, h5, h6⟩ :
      2 + ν ≠ 0 ∧ 3 + ν ≠ 0 ∧ 4 + ν ≠ 0 ∧ 5 + ν ≠ 0 ∧ 6 + ν ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  simp only [rHRF, toPolyRF, Polynomial.derivative_add, Polynomial.derivative_C,
    Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_zero,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_zero, Polynomial.eval_one, evalRF, factors, denExps, evalZ, rfone]
  norm_num; field_simp [h2, h3, h4, h5, h6]; ring

/-- Analytic square-root local-inverse series matching (`\hat{A}_0, \dots, \hat{A}_5`,
`main.tex:182–188`) for `phiHat ν` at `0`. -/
theorem phiHat_localInverse_sqrt_series {ν : ℝ} (hν : -1 < ν)
    (hφ : AnalyticAt ℝ (phiHat ν) 0) (hφ' : deriv (phiHat ν) 0 ≠ 0) :
    ∃ S₀ : ℝ → ℝ, AnalyticAt ℝ S₀ 0 ∧ (∀ᶠ w in 𝓝 0, 0 < S₀ w) ∧
      (∀ᶠ w in 𝓝 0, S₀ w ^ 2 = (4 * (1 + ν))⁻¹ * dslope
        (hφ.hasStrictDerivAt.localInverse (phiHat ν) (deriv (phiHat ν) 0) 0 hφ') 0 w) ∧
      (fun w : ℝ ↦ S₀ w + 2 * w * deriv S₀ w -
        (1 + 3 / (4 * (2 + ν)) * w -
          5 * (1 + 11 * ν) / (96 * (2 + ν) ^ 2 * (3 + ν)) * w ^ 2 -
          7 * (20 + 9 * ν - 17 * ν ^ 2) / (128 * (2 + ν) ^ 3 * (3 + ν) * (4 + ν)) * w ^ 3 +
          (75404 + 262439 * ν + 182205 * ν ^ 2 - 28031 * ν ^ 3 - 19409 * ν ^ 4) /
            (10240 * (2 + ν) ^ 4 * (3 + ν) ^ 2 * (4 + ν) * (5 + ν)) * w ^ 4 +
          11 * (127864 - 364742 * ν - 1417421 * ν ^ 2 - 966731 * ν ^ 3 +
            8605 * ν ^ 4 + 48361 * ν ^ 5) /
            (122880 * (2 + ν) ^ 5 * (3 + ν) ^ 2 * (4 + ν) * (5 + ν) * (6 + ν)) * w ^ 5))
        =O[𝓝 0] (fun w ↦ w ^ 6) := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ :
      0 < 1 + ν ∧ 0 < 2 + ν ∧ 0 < 3 + ν ∧ 0 < 4 + ν ∧ 0 < 5 + ν ∧ 0 < 6 + ν :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hφ0 : phiHat ν 0 = 0 := phiHat_zero hν
  have hφ'_pos : 0 < deriv (phiHat ν) 0 := deriv_phiHat_pos hν le_rfl
  let g₀ := hφ.hasStrictDerivAt.localInverse (phiHat ν) (deriv (phiHat ν) 0) 0 hφ'
  have hg₀_sub := localInverse_sub_polynomial_isBigO (K := 6) hφ hφ0 hφ'_pos
    (by simp [vHRF, toPolyRF, evalRF, evalZ, rfzero]) (phiHat_sub_poly_isBigO hν)
    fun j hj ↦ coeff_comp_sub_X_of_check hν check_qH_vH j (Nat.lt_succ_of_le hj)
  have hg₀_an : AnalyticAt ℝ g₀ 0 := by have h := hφ.analyticAt_localInverse hφ'; rwa [hφ0] at h
  have hg₀_0 : g₀ 0 = 0 := by
    have h := (hφ.hasStrictDerivAt.eventually_left_inverse hφ').self_of_nhds; rwa [hφ0] at h
  have hg₀_deriv0 : deriv g₀ 0 = 4 * (1 + ν) := by
    have h := (hφ.hasStrictDerivAt.to_localInverse hφ').hasDerivAt.deriv
    rw [hφ0] at h; rw [h, deriv_phiHat_zero hν, inv_inv]
  let G₀ : ℝ → ℝ := fun w ↦ (4 * (1 + ν))⁻¹ * dslope g₀ 0 w
  have hG₀_an : AnalyticAt ℝ G₀ 0 := analyticAt_const.mul (hg₀_an.dslope 0)
  have hG₀_0 : G₀ 0 = 1 := by
    simp only [G₀, dslope_same, hg₀_deriv0, inv_mul_cancel₀ (by positivity : 4 * (1 + ν) ≠ 0)]
  let S₀ : ℝ → ℝ := fun w ↦ Real.exp ((1 / 2 : ℝ) * Real.log (G₀ w))
  have hS₀_an : AnalyticAt ℝ S₀ 0 := (analyticAt_const.mul (hG₀_an.log (hG₀_0 ▸ zero_lt_one))).rexp
  have hS₀_0 : S₀ 0 = 1 := by simp [S₀, hG₀_0]
  have hv_eq_g : ∀ w : ℝ, (toPolyRF vHRF ν).eval w = 4 * (1 + ν) * w * (toPolyRF gHRF ν).eval w :=
    fun w ↦ by
      simp only [vHRF, gHRF, toPolyRF, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_zero, evalRF, factors, denExps, evalZ, rfzero, rfone]
      norm_num; field_simp [h1.ne', h2.ne', h3.ne', h4.ne', h5.ne', h6.ne']; ring
  have hG₀_sub : (fun w : ℝ ↦ G₀ w - (toPolyRF gHRF ν).eval w) =O[𝓝 0] (fun w ↦ w ^ 6) := by
    rw [Asymptotics.isBigO_iff] at hg₀_sub ⊢; rcases hg₀_sub with ⟨C, hC⟩
    refine ⟨C / (4 * (1 + ν)), hC.mono fun w hw ↦ ?_⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [G₀, dslope_same, hg₀_deriv0, gHRF, toPolyRF, evalRF, factors, denExps, evalZ, rfone]
      field_simp [h1.ne']; ring
    · have hG_val : G₀ w - (toPolyRF gHRF ν).eval w =
          (g₀ w - (toPolyRF vHRF ν).eval w) / (4 * (1 + ν) * w) := by
        simp only [G₀, dslope_of_ne _ hw0, slope_def_field, sub_zero, hg₀_0, hv_eq_g w]
        field_simp [hw0, h1.ne']
      rw [hG_val, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 4 * (1 + ν)),
        div_le_iff₀ (mul_pos (by positivity) (abs_pos.mpr hw0))]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hw
      calc |g₀ w - (toPolyRF vHRF ν).eval w| ≤ C * |w| ^ 7 := hw
        _ = (C / (4 * (1 + ν)) * ‖w ^ 6‖) * (4 * (1 + ν) * |w|) := by
            rw [Real.norm_eq_abs, abs_pow]; field_simp [h1.ne']
  have hS₀_sq_near : ∀ᶠ w in 𝓝 (0 : ℝ), S₀ w ^ 2 = G₀ w :=
    (hG₀_an.continuousAt.eventually (Ioi_mem_nhds (hG₀_0 ▸ zero_lt_one))).mono fun w hw ↦ by
      simp only [S₀, ← Real.exp_nat_mul, show (2 : ℕ) * ((1 / 2 : ℝ) * Real.log (G₀ w)) =
        Real.log (G₀ w) by push_cast; ring, Real.exp_log hw]
  have hS₀_sub : (fun w : ℝ ↦ S₀ w - (toPolyRF rHRF ν).eval w) =O[𝓝 0] (fun w ↦ w ^ 6) := by
    have hr2 : (fun w : ℝ ↦ ((toPolyRF rHRF ν).eval w) ^ 2 - (toPolyRF gHRF ν).eval w) =O[𝓝 0]
        (fun w ↦ w ^ 6) :=
      (coeff_sub_eq_zero_of_all hν
        (fun j hj ↦ (coeff_toPolyRF_polyMulTrunc 6 rHRF rHRF hν hj).symm)
        check_rH_sq_gH).congr_left fun w ↦ by rw [Polynomial.eval_mul, sq]
    have hS₀_sq_diff : (fun w : ℝ ↦ S₀ w ^ 2 - ((toPolyRF rHRF ν).eval w) ^ 2) =O[𝓝 0]
        (fun w ↦ w ^ 6) :=
      (hG₀_sub.sub hr2).congr'
        (hS₀_sq_near.mono fun w hw ↦ by dsimp only; rw [hw]; ring) EventuallyEq.rfl
    have hR0 : (toPolyRF rHRF ν).eval 0 = 1 := by
      simp [rHRF, toPolyRF, evalRF, factors, denExps, evalZ, rfone]
    have hsum_cont : ContinuousAt (fun w : ℝ ↦ S₀ w + (toPolyRF rHRF ν).eval w) 0 :=
      hS₀_an.continuousAt.add (continuous_eval_poly _).continuousAt
    have hsum_inv :
        (fun w : ℝ ↦ (S₀ w + (toPolyRF rHRF ν).eval w)⁻¹) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, (hsum_cont.eventually (Ici_mem_nhds (by linarith [hS₀_0, hR0] :
        (1 : ℝ) < S₀ 0 + (toPolyRF rHRF ν).eval 0))).mono fun w hw ↦ ?_⟩
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hw)), norm_one, mul_one]
      exact inv_le_one_of_one_le₀ hw
    refine (hsum_inv.mul hS₀_sq_diff).congr'
      ((hsum_cont.eventually (Ioi_mem_nhds (by linarith [hS₀_0, hR0] :
        (0 : ℝ) < S₀ 0 + (toPolyRF rHRF ν).eval 0))).mono fun w (hw : 0 < _) ↦ by
          dsimp only; rw [show S₀ w ^ 2 - ((toPolyRF rHRF ν).eval w) ^ 2 =
            (S₀ w + (toPolyRF rHRF ν).eval w) * (S₀ w - (toPolyRF rHRF ν).eval w) by ring,
            inv_mul_cancel_left₀ hw.ne'])
      (Eventually.of_forall fun _ ↦ one_mul _)
  have hhat_sub : (fun w : ℝ ↦ S₀ w + 2 * w * deriv S₀ w -
      ((toPolyRF rHRF ν).eval w + 2 * w * (Polynomial.derivative (toPolyRF rHRF ν)).eval w))
      =O[𝓝 0] (fun w ↦ w ^ 6) :=
    (hS₀_sub.add ((((Asymptotics.isBigO_refl (fun w : ℝ ↦ w) (𝓝 0)).const_mul_left 2).mul
      (analyticAt_deriv_sub_polynomial_isBigO (K := 5) hS₀_an hS₀_sub)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun w ↦ by dsimp only; ring))).congr_left
      fun _ ↦ by ring
  exact ⟨S₀, hS₀_an, Eventually.of_forall fun _ ↦ Real.exp_pos _, hS₀_sq_near,
    hhat_sub.congr_left fun w ↦ by rw [toPolyRF_rHRF_hat_eq hν w]⟩

end Papers.arxiv_2102_02663

end
