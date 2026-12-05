module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Deng, Zhenyun Qin, "Soliton resolution
   for the Harry Dym equation with weighted Sobolev initial data", arXiv:2103.10053 (v1),
   https://arxiv.org/abs/2103.10053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Cauchy-Kernel Interval Integral

Helper lemma evaluating $\int_{-\lambda_0}^{\lambda_0} (s - z)^{-1}\,ds$ for
$\mathrm{Im}(z) \ne 0$ via the complex logarithm antiderivative $\log(z - s)$, used for the
Plemelj jump of $T(\lambda, \lambda_0)$ in `Papers.«arxiv-2103.10053».ConjugationProp4Jump`.
-/

public section

namespace Papers.arxiv_2103_10053

open Complex

private lemma ofReal_sub_ne_zero' (s : ℝ) {z : ℂ} (hz : z.im ≠ 0) : (s : ℂ) - z ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im] at him
  exact hz (neg_eq_zero.mp him)

/-- Explicit evaluation of $\int_{-\lambda_0}^{\lambda_0} (s - z)^{-1}\,ds$ for
$\mathrm{Im}(z) \ne 0$ via $\log(z - \lambda_0) - \log(z + \lambda_0)$. -/
theorem cauchyKernel_intervalIntegral {z : ℂ} (hz_im : z.im ≠ 0) (lam0 : ℝ) :
    ∫ s in (-lam0)..lam0, ((s : ℂ) - z)⁻¹ =
      Complex.log (z - (lam0 : ℂ)) - Complex.log (z + (lam0 : ℂ)) := by
  have hd : ∀ s ∈ Set.uIcc (-lam0) lam0,
      HasDerivAt (fun t : ℝ ↦ Complex.log (z - (t : ℂ))) (((s : ℂ) - z)⁻¹) s := by
    intro s _
    have hslit : z - (s : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hz_im]))
    have hreal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have hinner : HasDerivAt (fun t : ℝ ↦ z - (t : ℂ)) (-1) s :=
      HasDerivAt.const_sub z hreal
    have hcomp := (Complex.hasDerivAt_log hslit).comp s hinner
    refine hcomp.congr_deriv ?_
    calc (z - (s : ℂ))⁻¹ * -1 = -((z - (s : ℂ))⁻¹) := mul_neg_one _
      _ = ((s : ℂ) - z)⁻¹ := by rw [← inv_neg, neg_sub]
  have hcont : Continuous (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) :=
    Continuous.inv₀ (Complex.continuous_ofReal.sub continuous_const) fun s ↦
      ofReal_sub_ne_zero' s hz_im
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  simp only [Complex.ofReal_neg, sub_neg_eq_add]

end Papers.arxiv_2103_10053
