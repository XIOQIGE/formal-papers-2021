module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ofir Lindenbaum and Stefan Steinerberger, "Refined Least Squares for Support Recovery",
arXiv:2103.10949 (v1), https://arxiv.org/abs/2103.10949. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Closed-Form Inverse-Moment Quadrature of the Marchenko–Pastur Density

For aspect ratio `0 < lam < 1`, the Marchenko–Pastur spectral edges
`λ_- = (1 - √lam)²` (`ProbabilityTheory.marchenkoPasturLowerEdge`) and
`λ_+ = (1 + √lam)²` (`ProbabilityTheory.marchenkoPasturUpperEdge`) satisfy `0 < λ_- < λ_+`, and the
factored bulk polynomial `(λ_+ - x)(x - λ_-)` expands as
`-lam² - (x - 1)² + 2 lam (1 + x)` (`marchenkoPasturRadicand`).

On `(λ_-, λ_+)`, the explicit elementary primitive `marchenkoPasturInvAntideriv` has derivative
`√((λ_+ - x)(x - λ_-)) / x²` (`hasDerivAt_marchenkoPasturInvAntideriv`) and one-sided limits
`-lam π / (1 - lam)` as `x → λ_-⁺` and `lam π / (1 - lam)` as `x → λ_+⁻`
(`tendsto_marchenkoPasturInvAntideriv_nhdsGT_lowerEdge`,
`tendsto_marchenkoPasturInvAntideriv_nhdsLT_upperEdge`). Applying the fundamental theorem of
calculus yields `∫_{λ_-}^{λ_+} √((λ_+ - x)(x - λ_-)) / x² dx = 2 lam π / (1 - lam)`
(`integral_sqrt_marchenkoPasturEdges_div_sq`) and hence the inverse-moment identity
`∫_{(0, ∞)} f_{lam}(x) / x dx = 1 / (1 - lam)` (`integral_marchenkoPasturDensity_div_self`),
together with its rectangular dimension-ratio specializations `lam = N / D` for `0 < N < D`
(`integral_marchenkoPasturDensity_natRatio_div_self`,
`integral_marchenkoPasturDensity_natRatio_eq_div_sub`), the corresponding inverse-moment
identities for `ProbabilityTheory.marchenkoPasturMeasure` (`integral_inv_marchenkoPasturMeasure`,
`integral_inv_marchenkoPasturMeasure_natRatio`), and a concrete evaluation witness at `lam = 1 / 2`
(`integral_marchenkoPasturDensity_one_two`).

## Main declarations

- `marchenkoPasturRadicand`, `marchenkoPasturRadicand_def`, `marchenkoPasturRadicand_midpoint`,
  `marchenkoPasturUpperEdge_sub_mul_sub_lowerEdge`, `marchenkoPasturLowerEdge_pos_of_lt_one`,
  `marchenkoPasturRadicand_pos`: expanded Marchenko–Pastur bulk radicand, edge positivity for
  `lam < 1`, and strict positivity on `(λ_-, λ_+)`.
- `marchenkoPasturInvAntideriv`, `marchenkoPasturInvAntideriv_def`,
  `hasDerivAt_marchenkoPasturInvAntideriv`,
  `tendsto_marchenkoPasturInvAntideriv_nhdsGT_lowerEdge`,
  `tendsto_marchenkoPasturInvAntideriv_nhdsLT_upperEdge`: closed-form primitive of
  `√((λ_+ - x)(x - λ_-)) / x²` on `(λ_-, λ_+)` and its boundary limits at `λ_-` and `λ_+`.
- `marchenkoPastur_printedRadicand_neg_at_midpoint`, `marchenkoPasturInvAntiderivPrintedSign`,
  `marchenkoPasturInvAntiderivPrintedSign_def`,
  `hasDerivAt_marchenkoPasturInvAntiderivPrintedSign`,
  `deriv_marchenkoPasturInvAntiderivPrintedSign_quarter_one_ne`: formalization notes and
  counterexamples for the two typographical discrepancies in the displayed antiderivative.
- `integral_sqrt_marchenkoPasturEdges_div_sq`, `integrableOn_marchenkoPasturDensity_div_self_Ioi`,
  `integral_marchenkoPasturDensity_div_self`, `integral_marchenkoPasturDensity_natRatio_div_self`,
  `integral_marchenkoPasturDensity_natRatio_eq_div_sub`, `integral_inv_marchenkoPasturMeasure`,
  `integral_inv_marchenkoPasturMeasure_natRatio`, `integral_marchenkoPasturDensity_one_two`:
  definite integrals over `[λ_-, λ_+]` and `(0, ∞)` and inverse moments of `marchenkoPasturMeasure`.

## Source correspondence

- `Arxiv.tex` (`arXiv:2103.10949v1`, Section 4, lines 267–285):
  - Marchenko–Pastur bulk polynomial and spectral edges (`lines 269–277`):
    `marchenkoPasturRadicand`, `marchenkoPasturUpperEdge_sub_mul_sub_lowerEdge`,
    `marchenkoPasturLowerEdge_pos_of_lt_one`, `marchenkoPasturRadicand_pos`.
  - Closed-form antiderivative and endpoint limits (`lines 274–280`):
    `marchenkoPasturInvAntideriv`, `hasDerivAt_marchenkoPasturInvAntideriv`,
    `tendsto_marchenkoPasturInvAntideriv_nhdsGT_lowerEdge`,
    `tendsto_marchenkoPasturInvAntideriv_nhdsLT_upperEdge`.
  - Definite bulk integral and inverse-moment evaluation (`lines 281–283`):
    `integral_sqrt_marchenkoPasturEdges_div_sq`, `integrableOn_marchenkoPasturDensity_div_self_Ioi`,
    `integral_marchenkoPasturDensity_div_self`, `integral_marchenkoPasturDensity_natRatio_div_self`,
    `integral_marchenkoPasturDensity_natRatio_eq_div_sub`, `integral_inv_marchenkoPasturMeasure`,
    `integral_inv_marchenkoPasturMeasure_natRatio`, `integral_marchenkoPasturDensity_one_two`.

## Formalization notes

- In `Arxiv.tex` (`arXiv:2103.10949v1`, lines 276–278), the
  displayed indefinite integral contains two typographical discrepancies that do not affect the
  definite integral formulas on lines 281 and 283:
  1. On line 278, the radicand inside the second `arctan` term is printed as
     `lam² + 2 lam (1 + x) - (1 + x)²` instead of `-lam² - (x - 1)² + 2 lam (1 + x)`. For every
     `0 < lam < 1`, the bulk midpoint `x = 1 + lam` lies in `(λ_-, λ_+)` while the printed
     polynomial evaluates to `2 lam² - 4 < 0` (`marchenkoPastur_printedRadicand_neg_at_midpoint`).
  2. On line 276, the leading radical term is printed with a `+` sign,
     `+(1 / x) √(-lam² - (x - 1)² + 2 lam (1 + x))`, rather than `-(1 / x) √(...)`. With the `+`
     sign (and the corrected radicand on line 278), the derivative on `(λ_-, λ_+)` equals
     `((1 - lam)² - x²) / (x² √(-lam² - (x - 1)² + 2 lam (1 + x)))`
     (`hasDerivAt_marchenkoPasturInvAntiderivPrintedSign`), which is strictly negative at
     `lam = 1 / 4`, `x = 1 ∈ (λ_-, λ_+)` and hence differs from
     `√((λ_+ - 1)(1 - λ_-)) / 1²`
     (`deriv_marchenkoPasturInvAntiderivPrintedSign_quarter_one_ne`). With `-(1 / x) √(...)`
     (`marchenkoPasturInvAntideriv`), the derivative on `(λ_-, λ_+)` equals
     `√((λ_+ - x)(x - λ_-)) / x²` (`hasDerivAt_marchenkoPasturInvAntideriv`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2103_10949

section Radicand

/-- Expanded quadratic polynomial `-lam ^ 2 - (x - 1) ^ 2 + 2 * lam * (1 + x)` appearing under the
square root in the Marchenko–Pastur bulk density. -/
def marchenkoPasturRadicand (lam x : ℝ) : ℝ :=
  -lam ^ 2 - (x - 1) ^ 2 + 2 * lam * (1 + x)

/-- Definitional formula for `marchenkoPasturRadicand`. -/
theorem marchenkoPasturRadicand_def (lam x : ℝ) :
    marchenkoPasturRadicand lam x = -lam ^ 2 - (x - 1) ^ 2 + 2 * lam * (1 + x) := (rfl)

/-- At the bulk midpoint `x = 1 + lam`, `marchenkoPasturRadicand lam (1 + lam)` equals `4 * lam`. -/
@[simp, grind =]
theorem marchenkoPasturRadicand_midpoint (lam : ℝ) :
    marchenkoPasturRadicand lam (1 + lam) = 4 * lam := by
  rw [marchenkoPasturRadicand_def]
  ring

/-- For `0 ≤ lam`, the factored Marchenko–Pastur edge product
`(marchenkoPasturUpperEdge lam - x) * (x - marchenkoPasturLowerEdge lam)` equals
`marchenkoPasturRadicand lam x`. -/
theorem marchenkoPasturUpperEdge_sub_mul_sub_lowerEdge {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    (marchenkoPasturUpperEdge lam - x) * (x - marchenkoPasturLowerEdge lam) =
      marchenkoPasturRadicand lam x := by
  calc (marchenkoPasturUpperEdge lam - x) * (x - marchenkoPasturLowerEdge lam)
      = -((x - marchenkoPasturLowerEdge lam) * (x - marchenkoPasturUpperEdge lam)) := by ring
    _ = -((x + lam - 1) ^ 2 - 4 * lam * x) := by
        rw [sub_marchenkoPasturLowerEdge_mul_sub_marchenkoPasturUpperEdge hlam]
    _ = marchenkoPasturRadicand lam x := by
        rw [marchenkoPasturRadicand_def]
        ring

/-- For `0 ≤ lam` and `lam < 1`, the lower Marchenko–Pastur spectral edge
`marchenkoPasturLowerEdge lam` is strictly positive. -/
theorem marchenkoPasturLowerEdge_pos_of_lt_one {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    0 < marchenkoPasturLowerEdge lam := by
  rw [marchenkoPasturLowerEdge_def]
  have hsqrt : Real.sqrt lam < 1 := by simpa using Real.sqrt_lt_sqrt hlam0 hlam1
  exact sq_pos_of_pos (sub_pos.mpr hsqrt)

/-- For `0 < lam`, `marchenkoPasturRadicand lam x` is strictly positive on the open bulk interval
`(marchenkoPasturLowerEdge lam, marchenkoPasturUpperEdge lam)`. -/
theorem marchenkoPasturRadicand_pos {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Set.Ioo (marchenkoPasturLowerEdge lam) (marchenkoPasturUpperEdge lam)) :
    0 < marchenkoPasturRadicand lam x := by
  rw [← marchenkoPasturUpperEdge_sub_mul_sub_lowerEdge hlam.le]
  exact mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)

end Radicand

section Antiderivative

/-- Closed-form antiderivative of `√((λ_+ - x)(x - λ_-)) / x²` on the open Marchenko–Pastur bulk
interval `(λ_-, λ_+)` for `0 < lam < 1`. -/
noncomputable def marchenkoPasturInvAntideriv (lam x : ℝ) : ℝ :=
  -(1 / x) * Real.sqrt (marchenkoPasturRadicand lam x) +
    Real.arctan ((1 + lam - x) / Real.sqrt (marchenkoPasturRadicand lam x)) -
    ((1 + lam) / (1 - lam)) *
      Real.arctan ((x + lam * (2 + x) - lam ^ 2 - 1) /
        ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam x)))

/-- Definitional formula for `marchenkoPasturInvAntideriv`. -/
theorem marchenkoPasturInvAntideriv_def (lam x : ℝ) :
    marchenkoPasturInvAntideriv lam x =
      -(1 / x) * Real.sqrt (marchenkoPasturRadicand lam x) +
        Real.arctan ((1 + lam - x) / Real.sqrt (marchenkoPasturRadicand lam x)) -
        ((1 + lam) / (1 - lam)) *
          Real.arctan ((x + lam * (2 + x) - lam ^ 2 - 1) /
            ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam x))) := (rfl)

private theorem hasDerivAt_marchenkoPasturRadicand (lam x : ℝ) :
    HasDerivAt (marchenkoPasturRadicand lam) (2 * (1 + lam - x)) x := by
  have hfun : marchenkoPasturRadicand lam =
      fun y ↦ (-lam ^ 2 - 1 + 2 * lam) + (2 + 2 * lam) * y - y ^ 2 := by
    funext y
    rw [marchenkoPasturRadicand_def]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ ↦ (2 + 2 * lam) * y) (2 + 2 * lam) x := by
    simpa using (hasDerivAt_id' x).const_mul (2 + 2 * lam)
  exact (((hasDerivAt_const x (-lam ^ 2 - 1 + 2 * lam)).add h1).sub
    (hasDerivAt_pow 2 x)).congr_deriv (by ring)

private theorem hasDerivAt_sqrt_marchenkoPasturRadicand {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Set.Ioo (marchenkoPasturLowerEdge lam) (marchenkoPasturUpperEdge lam)) :
    HasDerivAt (fun y ↦ Real.sqrt (marchenkoPasturRadicand lam y))
      ((1 + lam - x) / Real.sqrt (marchenkoPasturRadicand lam x)) x := by
  have hQ := marchenkoPasturRadicand_pos hlam hx
  have hR : Real.sqrt (marchenkoPasturRadicand lam x) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  refine ((hasDerivAt_marchenkoPasturRadicand lam x).sqrt hQ.ne').congr_deriv ?_
  field_simp

private theorem hasDerivAt_one_div_mul_sqrt_radicand {lam x : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1)
    (hx : x ∈ Set.Ioo (marchenkoPasturLowerEdge lam) (marchenkoPasturUpperEdge lam)) :
    HasDerivAt (fun y ↦ (1 / y) * Real.sqrt (marchenkoPasturRadicand lam y))
      (((1 - lam) ^ 2 - (1 + lam) * x) /
        (x ^ 2 * Real.sqrt (marchenkoPasturRadicand lam x))) x := by
  have hx0 : 0 < x := (marchenkoPasturLowerEdge_pos_of_lt_one hlam0.le hlam1).trans hx.1
  have hQ := marchenkoPasturRadicand_pos hlam0 hx
  have hR_pos := Real.sqrt_pos.mpr hQ
  have hR_sq : Real.sqrt (marchenkoPasturRadicand lam x) ^ 2 =
      -lam ^ 2 - (x - 1) ^ 2 + 2 * lam * (1 + x) := by
    rw [Real.sq_sqrt hQ.le, marchenkoPasturRadicand_def]
  have hfun : (fun y ↦ (1 / y) * Real.sqrt (marchenkoPasturRadicand lam y)) =
      fun y ↦ Real.sqrt (marchenkoPasturRadicand lam y) / y :=
    funext fun y ↦ one_div_mul_eq_div y _
  rw [hfun]
  refine ((hasDerivAt_sqrt_marchenkoPasturRadicand hlam0 hx).div
    (hasDerivAt_id x) hx0.ne').congr_deriv ?_
  have hx_ne : x ≠ 0 := hx0.ne'
  have hR_ne : Real.sqrt (marchenkoPasturRadicand lam x) ≠ 0 := hR_pos.ne'
  simp only [id]
  field_simp
  linear_combination -hR_sq

private theorem hasDerivAt_arctan_first {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Set.Ioo (marchenkoPasturLowerEdge lam) (marchenkoPasturUpperEdge lam)) :
    HasDerivAt
      (fun y ↦ Real.arctan ((1 + lam - y) / Real.sqrt (marchenkoPasturRadicand lam y)))
      (-1 / Real.sqrt (marchenkoPasturRadicand lam x)) x := by
  have hQ := marchenkoPasturRadicand_pos hlam hx
  have hR_pos := Real.sqrt_pos.mpr hQ
  have hR_ne : Real.sqrt (marchenkoPasturRadicand lam x) ≠ 0 := hR_pos.ne'
  have hR_sq : Real.sqrt (marchenkoPasturRadicand lam x) ^ 2 =
      -lam ^ 2 - (x - 1) ^ 2 + 2 * lam * (1 + x) := by
    rw [Real.sq_sqrt hQ.le, marchenkoPasturRadicand_def]
  have hnum : HasDerivAt (fun y : ℝ ↦ 1 + lam - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 + lam)
  have hu : HasDerivAt (fun y ↦ (1 + lam - y) / Real.sqrt (marchenkoPasturRadicand lam y))
      (-4 * lam / Real.sqrt (marchenkoPasturRadicand lam x) ^ 3) x := by
    refine (hnum.div (hasDerivAt_sqrt_marchenkoPasturRadicand hlam hx) hR_ne).congr_deriv ?_
    field_simp
    linear_combination -hR_sq
  have h1u : 1 + ((1 + lam - x) / Real.sqrt (marchenkoPasturRadicand lam x)) ^ 2 =
      4 * lam / Real.sqrt (marchenkoPasturRadicand lam x) ^ 2 := by
    field_simp
    linear_combination hR_sq
  refine ((Real.hasDerivAt_arctan _).comp x hu).congr_deriv ?_
  rw [h1u]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp

private theorem hasDerivAt_arctan_second {lam x : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hx : x ∈ Set.Ioo (marchenkoPasturLowerEdge lam) (marchenkoPasturUpperEdge lam)) :
    HasDerivAt
      (fun y ↦ ((1 + lam) / (1 - lam)) *
        Real.arctan ((y + lam * (2 + y) - lam ^ 2 - 1) /
          ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam y))))
      (-(1 + lam) / (x * Real.sqrt (marchenkoPasturRadicand lam x))) x := by
  have hx0 : 0 < x := (marchenkoPasturLowerEdge_pos_of_lt_one hlam0.le hlam1).trans hx.1
  have hx_ne : x ≠ 0 := hx0.ne'
  have hQ := marchenkoPasturRadicand_pos hlam0 hx
  have hR_pos := Real.sqrt_pos.mpr hQ
  have hR_ne : Real.sqrt (marchenkoPasturRadicand lam x) ≠ 0 := hR_pos.ne'
  have hR_sq : Real.sqrt (marchenkoPasturRadicand lam x) ^ 2 =
      -lam ^ 2 - (x - 1) ^ 2 + 2 * lam * (1 + x) := by
    rw [Real.sq_sqrt hQ.le, marchenkoPasturRadicand_def]
  have hlam1_ne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1.ne
  have h1lam_ne : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.ne'
  have hlam_ne : lam ≠ 0 := hlam0.ne'
  have hnum : HasDerivAt (fun y : ℝ ↦ y + lam * (2 + y) - lam ^ 2 - 1) (1 + lam) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ lam * (2 + y)) lam x := by
      simpa using ((hasDerivAt_id x).const_add 2).const_mul lam
    exact ((((hasDerivAt_id x).add hlin).sub_const (lam ^ 2)).sub_const 1).congr_deriv (by ring)
  have hden : HasDerivAt (fun y ↦ (lam - 1) * Real.sqrt (marchenkoPasturRadicand lam y))
      ((lam - 1) * ((1 + lam - x) / Real.sqrt (marchenkoPasturRadicand lam x))) x :=
    (hasDerivAt_sqrt_marchenkoPasturRadicand hlam0 hx).const_mul (lam - 1)
  have hv : HasDerivAt
      (fun y ↦ (y + lam * (2 + y) - lam ^ 2 - 1) /
        ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam y)))
      (4 * lam * x / ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam x) ^ 3)) x := by
    refine (hnum.div hden (mul_ne_zero hlam1_ne hR_ne)).congr_deriv ?_
    field_simp
    linear_combination (1 + lam) * hR_sq
  have h1v : 1 + ((x + lam * (2 + x) - lam ^ 2 - 1) /
      ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam x))) ^ 2 =
      4 * lam * x ^ 2 /
        ((lam - 1) ^ 2 * Real.sqrt (marchenkoPasturRadicand lam x) ^ 2) := by
    field_simp
    linear_combination (lam - 1) ^ 2 * hR_sq
  refine (((Real.hasDerivAt_arctan _).comp x hv).const_mul
    ((1 + lam) / (1 - lam))).congr_deriv ?_
  rw [h1v]
  field_simp
  ring

/-- For `0 < lam < 1`, `marchenkoPasturInvAntideriv lam` has derivative
`√((marchenkoPasturUpperEdge lam - x) * (x - marchenkoPasturLowerEdge lam)) / x ^ 2` at every point
`x` of `(marchenkoPasturLowerEdge lam, marchenkoPasturUpperEdge lam)`. -/
theorem hasDerivAt_marchenkoPasturInvAntideriv {lam x : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hx : x ∈ Set.Ioo (marchenkoPasturLowerEdge lam) (marchenkoPasturUpperEdge lam)) :
    HasDerivAt (marchenkoPasturInvAntideriv lam)
      (Real.sqrt ((marchenkoPasturUpperEdge lam - x) * (x - marchenkoPasturLowerEdge lam)) /
        x ^ 2) x := by
  have hx0 : 0 < x := (marchenkoPasturLowerEdge_pos_of_lt_one hlam0.le hlam1).trans hx.1
  have hQ := marchenkoPasturRadicand_pos hlam0 hx
  have hR_pos := Real.sqrt_pos.mpr hQ
  have hR_sq : Real.sqrt (marchenkoPasturRadicand lam x) ^ 2 =
      -lam ^ 2 - (x - 1) ^ 2 + 2 * lam * (1 + x) := by
    rw [Real.sq_sqrt hQ.le, marchenkoPasturRadicand_def]
  have hfun : marchenkoPasturInvAntideriv lam = fun y ↦
      -((1 / y) * Real.sqrt (marchenkoPasturRadicand lam y)) +
        Real.arctan ((1 + lam - y) / Real.sqrt (marchenkoPasturRadicand lam y)) -
        ((1 + lam) / (1 - lam)) *
          Real.arctan ((y + lam * (2 + y) - lam ^ 2 - 1) /
            ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam y))) := by
    funext y
    rw [marchenkoPasturInvAntideriv_def]
    ring
  rw [hfun, marchenkoPasturUpperEdge_sub_mul_sub_lowerEdge hlam0.le]
  refine (((hasDerivAt_one_div_mul_sqrt_radicand hlam0 hlam1 hx).neg.add
    (hasDerivAt_arctan_first hlam0 hx)).sub
    (hasDerivAt_arctan_second hlam0 hlam1 hx)).congr_deriv ?_
  have hx_ne : x ≠ 0 := hx0.ne'
  have hR_ne : Real.sqrt (marchenkoPasturRadicand lam x) ≠ 0 := hR_pos.ne'
  field_simp
  linear_combination -hR_sq

private theorem continuous_sqrt_marchenkoPasturRadicand (lam : ℝ) :
    Continuous (fun x ↦ Real.sqrt (marchenkoPasturRadicand lam x)) := by
  have hfun : marchenkoPasturRadicand lam =
      fun x ↦ -lam ^ 2 - (x - 1) ^ 2 + 2 * lam * (1 + x) :=
    funext (marchenkoPasturRadicand_def lam)
  rw [hfun]
  fun_prop

private theorem tendsto_inv_sqrt_radicand_nhdsGT_lowerEdge {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x ↦ (Real.sqrt (marchenkoPasturRadicand lam x))⁻¹)
      (nhdsWithin (marchenkoPasturLowerEdge lam) (Set.Ioi (marchenkoPasturLowerEdge lam)))
      atTop := by
  have hab := marchenkoPasturLowerEdge_lt_marchenkoPasturUpperEdge_iff.mpr hlam
  have h0 : marchenkoPasturRadicand lam (marchenkoPasturLowerEdge lam) = 0 := by
    rw [← marchenkoPasturUpperEdge_sub_mul_sub_lowerEdge hlam.le, sub_self, mul_zero]
  have hcont : Tendsto (fun x ↦ Real.sqrt (marchenkoPasturRadicand lam x))
      (nhdsWithin (marchenkoPasturLowerEdge lam) (Set.Ioi (marchenkoPasturLowerEdge lam)))
      (nhds 0) := by
    simpa [h0] using ((continuous_sqrt_marchenkoPasturRadicand lam).tendsto
      (marchenkoPasturLowerEdge lam)).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ x in
      nhdsWithin (marchenkoPasturLowerEdge lam) (Set.Ioi (marchenkoPasturLowerEdge lam)),
      Real.sqrt (marchenkoPasturRadicand lam x) ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx
    exact Real.sqrt_pos.mpr (marchenkoPasturRadicand_pos hlam hx)
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hcont, hpos⟩)

private theorem tendsto_inv_sqrt_radicand_nhdsLT_upperEdge {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x ↦ (Real.sqrt (marchenkoPasturRadicand lam x))⁻¹)
      (nhdsWithin (marchenkoPasturUpperEdge lam) (Set.Iio (marchenkoPasturUpperEdge lam)))
      atTop := by
  have hab := marchenkoPasturLowerEdge_lt_marchenkoPasturUpperEdge_iff.mpr hlam
  have h0 : marchenkoPasturRadicand lam (marchenkoPasturUpperEdge lam) = 0 := by
    rw [← marchenkoPasturUpperEdge_sub_mul_sub_lowerEdge hlam.le, sub_self, zero_mul]
  have hcont : Tendsto (fun x ↦ Real.sqrt (marchenkoPasturRadicand lam x))
      (nhdsWithin (marchenkoPasturUpperEdge lam) (Set.Iio (marchenkoPasturUpperEdge lam)))
      (nhds 0) := by
    simpa [h0] using ((continuous_sqrt_marchenkoPasturRadicand lam).tendsto
      (marchenkoPasturUpperEdge lam)).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ x in
      nhdsWithin (marchenkoPasturUpperEdge lam) (Set.Iio (marchenkoPasturUpperEdge lam)),
      Real.sqrt (marchenkoPasturRadicand lam x) ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    exact Real.sqrt_pos.mpr (marchenkoPasturRadicand_pos hlam hx)
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hcont, hpos⟩)

/-- For `0 < lam < 1`, `marchenkoPasturInvAntideriv lam x` tends to `-lam * π / (1 - lam)` as
`x` approaches `marchenkoPasturLowerEdge lam` from the right. -/
theorem tendsto_marchenkoPasturInvAntideriv_nhdsGT_lowerEdge {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    Filter.Tendsto (marchenkoPasturInvAntideriv lam)
      (nhdsWithin (marchenkoPasturLowerEdge lam) (Set.Ioi (marchenkoPasturLowerEdge lam)))
      (nhds (-lam * Real.pi / (1 - lam))) := by
  set a := marchenkoPasturLowerEdge lam
  have ha_pos : 0 < a := marchenkoPasturLowerEdge_pos_of_lt_one hlam0.le hlam1
  have hs_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hs_lt : Real.sqrt lam < 1 := by simpa using Real.sqrt_lt_sqrt hlam0.le hlam1
  have hs_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam0.le
  have hR_inv := tendsto_inv_sqrt_radicand_nhdsGT_lowerEdge hlam0
  have h0 : marchenkoPasturRadicand lam a = 0 := by
    rw [← marchenkoPasturUpperEdge_sub_mul_sub_lowerEdge hlam0.le, sub_self, mul_zero]
  have hT1 : Tendsto (fun x ↦ -(1 / x) * Real.sqrt (marchenkoPasturRadicand lam x))
      (nhdsWithin a (Set.Ioi a)) (nhds 0) := by
    have hcont : ContinuousAt (fun x ↦ -(1 / x) * Real.sqrt (marchenkoPasturRadicand lam x)) a :=
      ContinuousAt.mul
        ((continuousAt_const.div continuousAt_id ha_pos.ne').neg)
        (continuous_sqrt_marchenkoPasturRadicand lam).continuousAt
    simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hg1_pos : 0 < 1 + lam - a := by
    have heq : 1 + lam - a = 2 * Real.sqrt lam := by
      rw [show a = (1 - Real.sqrt lam) ^ 2 from marchenkoPasturLowerEdge_def lam]
      linear_combination -hs_sq
    linarith
  have hT2 : Tendsto
      (fun x ↦ Real.arctan ((1 + lam - x) / Real.sqrt (marchenkoPasturRadicand lam x)))
      (nhdsWithin a (Set.Ioi a)) (nhds (Real.pi / 2)) := by
    have hcont : Continuous (fun x : ℝ ↦ 1 + lam - x) := by fun_prop
    have hatTop : Tendsto
        (fun x ↦ (1 + lam - x) / Real.sqrt (marchenkoPasturRadicand lam x))
        (nhdsWithin a (Set.Ioi a)) atTop := by
      simpa only [div_eq_mul_inv] using
        Filter.Tendsto.pos_mul_atTop hg1_pos
          (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hR_inv
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hatTop
  have hg2_pos : 0 < (a + lam * (2 + a) - lam ^ 2 - 1) / (lam - 1) := by
    have hnum_eq : a + lam * (2 + a) - lam ^ 2 - 1 =
        -2 * Real.sqrt lam * (1 - Real.sqrt lam) ^ 2 := by
      rw [show a = (1 - Real.sqrt lam) ^ 2 from marchenkoPasturLowerEdge_def lam]
      linear_combination (-3 + 2 * Real.sqrt lam + lam) * hs_sq
    have hnum_neg : a + lam * (2 + a) - lam ^ 2 - 1 < 0 := by
      rw [hnum_eq]
      exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (sub_pos.mpr hs_lt))
    exact div_pos_of_neg_of_neg hnum_neg (sub_neg.mpr hlam1)
  have hT3 : Tendsto
      (fun x ↦ Real.arctan ((x + lam * (2 + x) - lam ^ 2 - 1) /
        ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam x))))
      (nhdsWithin a (Set.Ioi a)) (nhds (Real.pi / 2)) := by
    have hcont : Continuous (fun x : ℝ ↦ (x + lam * (2 + x) - lam ^ 2 - 1) / (lam - 1)) := by
      fun_prop
    have hatTop : Tendsto
        (fun x ↦ (x + lam * (2 + x) - lam ^ 2 - 1) /
          ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam x)))
        (nhdsWithin a (Set.Ioi a)) atTop := by
      have hmul := Filter.Tendsto.pos_mul_atTop hg2_pos
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hR_inv
      refine hmul.congr fun x ↦ ?_
      rw [← div_eq_mul_inv, div_div]
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hatTop
  have hsum := (hT1.add hT2).sub (hT3.const_mul ((1 + lam) / (1 - lam)))
  have hfun : marchenkoPasturInvAntideriv lam = fun x ↦
      -(1 / x) * Real.sqrt (marchenkoPasturRadicand lam x) +
        Real.arctan ((1 + lam - x) / Real.sqrt (marchenkoPasturRadicand lam x)) -
        ((1 + lam) / (1 - lam)) *
          Real.arctan ((x + lam * (2 + x) - lam ^ 2 - 1) /
            ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam x))) :=
    funext (marchenkoPasturInvAntideriv_def lam)
  rw [hfun]
  convert hsum using 2
  have h1lam_ne : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.ne'
  field_simp
  ring

/-- For `0 < lam < 1`, `marchenkoPasturInvAntideriv lam x` tends to `lam * π / (1 - lam)` as
`x` approaches `marchenkoPasturUpperEdge lam` from the left. -/
theorem tendsto_marchenkoPasturInvAntideriv_nhdsLT_upperEdge {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    Filter.Tendsto (marchenkoPasturInvAntideriv lam)
      (nhdsWithin (marchenkoPasturUpperEdge lam) (Set.Iio (marchenkoPasturUpperEdge lam)))
      (nhds (lam * Real.pi / (1 - lam))) := by
  set b := marchenkoPasturUpperEdge lam
  have hb_pos : 0 < b := marchenkoPasturUpperEdge_pos lam
  have hs_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hs_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam0.le
  have hR_inv := tendsto_inv_sqrt_radicand_nhdsLT_upperEdge hlam0
  have h0 : marchenkoPasturRadicand lam b = 0 := by
    rw [← marchenkoPasturUpperEdge_sub_mul_sub_lowerEdge hlam0.le, sub_self, zero_mul]
  have hT1 : Tendsto (fun x ↦ -(1 / x) * Real.sqrt (marchenkoPasturRadicand lam x))
      (nhdsWithin b (Set.Iio b)) (nhds 0) := by
    have hcont : ContinuousAt (fun x ↦ -(1 / x) * Real.sqrt (marchenkoPasturRadicand lam x)) b :=
      ContinuousAt.mul
        ((continuousAt_const.div continuousAt_id hb_pos.ne').neg)
        (continuous_sqrt_marchenkoPasturRadicand lam).continuousAt
    simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hg1_neg : 1 + lam - b < 0 := by
    have heq : 1 + lam - b = -2 * Real.sqrt lam := by
      rw [show b = 1 + 2 * Real.sqrt lam + lam from marchenkoPasturUpperEdge_eq_of_nonneg hlam0.le]
      ring
    linarith
  have hT2 : Tendsto
      (fun x ↦ Real.arctan ((1 + lam - x) / Real.sqrt (marchenkoPasturRadicand lam x)))
      (nhdsWithin b (Set.Iio b)) (nhds (-(Real.pi / 2))) := by
    have hcont : Continuous (fun x : ℝ ↦ 1 + lam - x) := by fun_prop
    have hatBot : Tendsto
        (fun x ↦ (1 + lam - x) / Real.sqrt (marchenkoPasturRadicand lam x))
        (nhdsWithin b (Set.Iio b)) atBot := by
      simpa only [div_eq_mul_inv] using
        Filter.Tendsto.neg_mul_atTop hg1_neg
          (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hR_inv
    exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hatBot
  have hg2_neg : (b + lam * (2 + b) - lam ^ 2 - 1) / (lam - 1) < 0 := by
    have hnum_eq : b + lam * (2 + b) - lam ^ 2 - 1 =
        2 * Real.sqrt lam * (1 + Real.sqrt lam) ^ 2 := by
      rw [show b = (1 + Real.sqrt lam) ^ 2 from marchenkoPasturUpperEdge_def lam]
      linear_combination (-3 - 2 * Real.sqrt lam + lam) * hs_sq
    have hnum_pos : 0 < b + lam * (2 + b) - lam ^ 2 - 1 := by
      rw [hnum_eq]
      positivity
    exact div_neg_of_pos_of_neg hnum_pos (sub_neg.mpr hlam1)
  have hT3 : Tendsto
      (fun x ↦ Real.arctan ((x + lam * (2 + x) - lam ^ 2 - 1) /
        ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam x))))
      (nhdsWithin b (Set.Iio b)) (nhds (-(Real.pi / 2))) := by
    have hcont : Continuous (fun x : ℝ ↦ (x + lam * (2 + x) - lam ^ 2 - 1) / (lam - 1)) := by
      fun_prop
    have hatBot : Tendsto
        (fun x ↦ (x + lam * (2 + x) - lam ^ 2 - 1) /
          ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam x)))
        (nhdsWithin b (Set.Iio b)) atBot := by
      have hmul := Filter.Tendsto.neg_mul_atTop hg2_neg
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hR_inv
      refine hmul.congr fun x ↦ ?_
      rw [← div_eq_mul_inv, div_div]
    exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hatBot
  have hsum := (hT1.add hT2).sub (hT3.const_mul ((1 + lam) / (1 - lam)))
  have hfun : marchenkoPasturInvAntideriv lam = fun x ↦
      -(1 / x) * Real.sqrt (marchenkoPasturRadicand lam x) +
        Real.arctan ((1 + lam - x) / Real.sqrt (marchenkoPasturRadicand lam x)) -
        ((1 + lam) / (1 - lam)) *
          Real.arctan ((x + lam * (2 + x) - lam ^ 2 - 1) /
            ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam x))) :=
    funext (marchenkoPasturInvAntideriv_def lam)
  rw [hfun]
  convert hsum using 2
  have h1lam_ne : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.ne'
  field_simp
  ring

end Antiderivative

section PrintedDiscrepancies

/-- For every `0 < lam < 1`, the bulk midpoint `1 + lam` belongs to
`(marchenkoPasturLowerEdge lam, marchenkoPasturUpperEdge lam)`, whereas the polynomial
`lam ^ 2 + 2 * lam * (1 + x) - (1 + x) ^ 2` evaluated at `x = 1 + lam` is strictly negative. -/
theorem marchenkoPastur_printedRadicand_neg_at_midpoint {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    1 + lam ∈ Set.Ioo (marchenkoPasturLowerEdge lam) (marchenkoPasturUpperEdge lam) ∧
      lam ^ 2 + 2 * lam * (1 + (1 + lam)) - (1 + (1 + lam)) ^ 2 < 0 := by
  have hs_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hs_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam0.le
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [marchenkoPasturLowerEdge_def]
    nlinarith
  · rw [marchenkoPasturUpperEdge_eq_of_nonneg hlam0.le]
    linarith
  · nlinarith

/-- Candidate primitive obtained by retaining the `+` sign on the leading `(1 / x) * √(...)` term
while using the nonnegative bulk radicand `marchenkoPasturRadicand lam x` in both `arctan` terms. -/
noncomputable def marchenkoPasturInvAntiderivPrintedSign (lam x : ℝ) : ℝ :=
  (1 / x) * Real.sqrt (marchenkoPasturRadicand lam x) +
    Real.arctan ((1 + lam - x) / Real.sqrt (marchenkoPasturRadicand lam x)) -
    ((1 + lam) / (1 - lam)) *
      Real.arctan ((x + lam * (2 + x) - lam ^ 2 - 1) /
        ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam x)))

/-- Definitional formula for `marchenkoPasturInvAntiderivPrintedSign`. -/
theorem marchenkoPasturInvAntiderivPrintedSign_def (lam x : ℝ) :
    marchenkoPasturInvAntiderivPrintedSign lam x =
      (1 / x) * Real.sqrt (marchenkoPasturRadicand lam x) +
        Real.arctan ((1 + lam - x) / Real.sqrt (marchenkoPasturRadicand lam x)) -
        ((1 + lam) / (1 - lam)) *
          Real.arctan ((x + lam * (2 + x) - lam ^ 2 - 1) /
            ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam x))) := (rfl)

/-- On `(marchenkoPasturLowerEdge lam, marchenkoPasturUpperEdge lam)` for `0 < lam < 1`,
`marchenkoPasturInvAntiderivPrintedSign lam` has derivative
`((1 - lam) ^ 2 - x ^ 2) / (x ^ 2 * √(marchenkoPasturRadicand lam x))`. -/
theorem hasDerivAt_marchenkoPasturInvAntiderivPrintedSign {lam x : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1)
    (hx : x ∈ Set.Ioo (marchenkoPasturLowerEdge lam) (marchenkoPasturUpperEdge lam)) :
    HasDerivAt (marchenkoPasturInvAntiderivPrintedSign lam)
      (((1 - lam) ^ 2 - x ^ 2) /
        (x ^ 2 * Real.sqrt (marchenkoPasturRadicand lam x))) x := by
  have hx0 : 0 < x := (marchenkoPasturLowerEdge_pos_of_lt_one hlam0.le hlam1).trans hx.1
  have hQ := marchenkoPasturRadicand_pos hlam0 hx
  have hR_pos := Real.sqrt_pos.mpr hQ
  have hfun : marchenkoPasturInvAntiderivPrintedSign lam = fun y ↦
      (1 / y) * Real.sqrt (marchenkoPasturRadicand lam y) +
        Real.arctan ((1 + lam - y) / Real.sqrt (marchenkoPasturRadicand lam y)) -
        ((1 + lam) / (1 - lam)) *
          Real.arctan ((y + lam * (2 + y) - lam ^ 2 - 1) /
            ((lam - 1) * Real.sqrt (marchenkoPasturRadicand lam y))) :=
    funext (marchenkoPasturInvAntiderivPrintedSign_def lam)
  rw [hfun]
  refine (((hasDerivAt_one_div_mul_sqrt_radicand hlam0 hlam1 hx).add
    (hasDerivAt_arctan_first hlam0 hx)).sub
    (hasDerivAt_arctan_second hlam0 hlam1 hx)).congr_deriv ?_
  have hx_ne : x ≠ 0 := hx0.ne'
  have hR_ne : Real.sqrt (marchenkoPasturRadicand lam x) ≠ 0 := hR_pos.ne'
  field_simp
  ring

/-- At `lam = 1 / 4 ∈ (0, 1)` and `x = 1 ∈ (marchenkoPasturLowerEdge (1 / 4),
marchenkoPasturUpperEdge (1 / 4))`, the derivative of `marchenkoPasturInvAntiderivPrintedSign`
does not equal `√((marchenkoPasturUpperEdge (1 / 4) - 1) * (1 - marchenkoPasturLowerEdge (1 / 4)))
/ 1 ^ 2`. -/
theorem deriv_marchenkoPasturInvAntiderivPrintedSign_quarter_one_ne :
    (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1) ∧
      (1 : ℝ) ∈ Set.Ioo (marchenkoPasturLowerEdge (1 / 4)) (marchenkoPasturUpperEdge (1 / 4)) ∧
      deriv (marchenkoPasturInvAntiderivPrintedSign (1 / 4)) 1 ≠
        Real.sqrt ((marchenkoPasturUpperEdge (1 / 4) - 1) *
          (1 - marchenkoPasturLowerEdge (1 / 4))) / 1 ^ 2 := by
  have hlam0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hlam1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmem : (1 : ℝ) ∈
      Set.Ioo (marchenkoPasturLowerEdge (1 / 4)) (marchenkoPasturUpperEdge (1 / 4)) := by
    rw [Set.mem_Ioo, marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def, hsqrt]
    norm_num
  refine ⟨⟨hlam0, hlam1⟩, hmem, ?_⟩
  rw [(hasDerivAt_marchenkoPasturInvAntiderivPrintedSign hlam0 hlam1 hmem).deriv]
  have hR_pos : 0 < Real.sqrt (marchenkoPasturRadicand (1 / 4) 1) :=
    Real.sqrt_pos.mpr (marchenkoPasturRadicand_pos hlam0 hmem)
  have hneg : (((1 - (1 / 4 : ℝ)) ^ 2 - 1 ^ 2) /
      (1 ^ 2 * Real.sqrt (marchenkoPasturRadicand (1 / 4) 1))) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hnonneg : 0 ≤ Real.sqrt ((marchenkoPasturUpperEdge (1 / 4) - 1) *
      (1 - marchenkoPasturLowerEdge (1 / 4))) / 1 ^ 2 := by positivity
  linarith

end PrintedDiscrepancies

section DefiniteIntegrals

/-- For `0 < lam < 1`, the definite integral of
`√((marchenkoPasturUpperEdge lam - x) * (x - marchenkoPasturLowerEdge lam)) / x ^ 2` from
`marchenkoPasturLowerEdge lam` to `marchenkoPasturUpperEdge lam` equals
`2 * lam * π / (1 - lam)`. -/
theorem integral_sqrt_marchenkoPasturEdges_div_sq {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∫ x in marchenkoPasturLowerEdge lam..marchenkoPasturUpperEdge lam,
      Real.sqrt ((marchenkoPasturUpperEdge lam - x) * (x - marchenkoPasturLowerEdge lam)) / x ^ 2 =
      2 * lam * Real.pi / (1 - lam) := by
  set a := marchenkoPasturLowerEdge lam
  set b := marchenkoPasturUpperEdge lam
  have hab : a < b := marchenkoPasturLowerEdge_lt_marchenkoPasturUpperEdge_iff.mpr hlam0
  have ha_pos : 0 < a := marchenkoPasturLowerEdge_pos_of_lt_one hlam0.le hlam1
  have hcont : ContinuousOn
      (fun x ↦ Real.sqrt ((b - x) * (x - a)) / x ^ 2) (Set.Icc a b) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    exact pow_ne_zero 2 (ha_pos.trans_le hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab
    (fun x hx ↦ hasDerivAt_marchenkoPasturInvAntideriv hlam0 hlam1 hx)
    (hcont.intervalIntegrable_of_Icc hab.le)
    (tendsto_marchenkoPasturInvAntideriv_nhdsGT_lowerEdge hlam0 hlam1)
    (tendsto_marchenkoPasturInvAntideriv_nhdsLT_upperEdge hlam0 hlam1)]
  ring

/-- For `lam < 1`, `x ↦ marchenkoPasturDensity lam x / x` is Lebesgue-integrable on `(0, ∞)`. -/
theorem integrableOn_marchenkoPasturDensity_div_self_Ioi {lam : ℝ} (hlam : lam < 1) :
    IntegrableOn (fun x ↦ marchenkoPasturDensity lam x / x) (Set.Ioi 0) volume := by
  rcases le_or_gt lam 0 with hle | hpos
  · have hzero : (fun x ↦ marchenkoPasturDensity lam x / x) = 0 := by
      funext x
      rw [marchenkoPasturDensity_of_nonpos hle, zero_div]
      rfl
    rw [hzero]
    exact integrableOn_zero
  · set a := marchenkoPasturLowerEdge lam
    set b := marchenkoPasturUpperEdge lam
    have hab : a ≤ b := marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge lam
    have ha_pos : 0 < a := marchenkoPasturLowerEdge_pos_of_lt_one hpos.le hlam
    have hcont : ContinuousOn
        (fun x ↦ Real.sqrt ((x - a) * (b - x)) / (2 * Real.pi * lam * x) / x) (Set.Icc a b) := by
      have hc1 : ContinuousOn (fun x ↦ Real.sqrt ((x - a) * (b - x)) / (2 * Real.pi * lam * x))
          (Set.Icc a b) := by
        refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
        have hx_pos : 0 < x := ha_pos.trans_le hx.1
        positivity
      exact hc1.div continuousOn_id fun x hx ↦ (ha_pos.trans_le hx.1).ne'
    have hint_Ioo : IntegrableOn
        (fun x ↦ marchenkoPasturDensity lam x / x) (Set.Ioo a b) volume := by
      refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
      intro x hx
      dsimp only
      rw [marchenkoPasturDensity_of_mem_Ioo hpos hx]
    have hsupp : Function.support (fun x ↦ marchenkoPasturDensity lam x / x) ⊆ Set.Ioo a b := by
      intro x hx
      by_contra hnot
      exact hx (by dsimp only; rw [marchenkoPasturDensity_of_notMem_Ioo hnot, zero_div])
    exact (integrableOn_iff_integrable_of_support_subset hsupp |>.mp hint_Ioo).integrableOn

/-- For `0 < lam < 1`, the inverse moment `∫_{(0, ∞)} marchenkoPasturDensity lam x / x dx` equals
`1 / (1 - lam)`. -/
theorem integral_marchenkoPasturDensity_div_self {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∫ x in Set.Ioi (0 : ℝ), marchenkoPasturDensity lam x / x = 1 / (1 - lam) := by
  set a := marchenkoPasturLowerEdge lam
  set b := marchenkoPasturUpperEdge lam
  have hab : a < b := marchenkoPasturLowerEdge_lt_marchenkoPasturUpperEdge_iff.mpr hlam0
  have ha_pos : 0 < a := marchenkoPasturLowerEdge_pos_of_lt_one hlam0.le hlam1
  have hsub : Set.Ioo a b ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ ha_pos.trans hx.1
  have hred : ∫ x in Set.Ioi (0 : ℝ), marchenkoPasturDensity lam x / x =
      ∫ x in Set.Ioo a b, marchenkoPasturDensity lam x / x := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet hsub ?_
    refine ae_of_all _ fun x hx ↦ ?_
    rw [marchenkoPasturDensity_of_notMem_Ioo hx.2, zero_div]
  have hcongr : ∫ x in Set.Ioo a b, marchenkoPasturDensity lam x / x =
      ∫ x in Set.Ioo a b, (1 / (2 * Real.pi * lam)) *
        (Real.sqrt ((b - x) * (x - a)) / x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [marchenkoPasturDensity_of_mem_Ioo hlam0 hx, mul_comm (x - a) (b - x)]
    ring
  rw [hred, hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_const_mul, integral_sqrt_marchenkoPasturEdges_div_sq hlam0 hlam1]
  have hlam_ne : lam ≠ 0 := hlam0.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1lam_ne : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.ne'
  field_simp

/-- For positive natural dimensions `0 < N < D`, the inverse moment of the Marchenko–Pastur density
with parameter `N / D` over `(0, ∞)` equals `1 / (1 - N / D)`. -/
theorem integral_marchenkoPasturDensity_natRatio_div_self {N D : ℕ} (hN : 0 < N) (hND : N < D) :
    ∫ x in Set.Ioi (0 : ℝ), marchenkoPasturDensity ((N : ℝ) / (D : ℝ)) x / x =
      1 / (1 - (N : ℝ) / (D : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hND_real : (N : ℝ) < D := Nat.cast_lt.mpr hND
  have hD_pos : (0 : ℝ) < D := hN_pos.trans hND_real
  exact integral_marchenkoPasturDensity_div_self (div_pos hN_pos hD_pos)
    ((div_lt_one hD_pos).mpr hND_real)

/-- For positive natural dimensions `0 < N < D`, the inverse moment of the Marchenko–Pastur density
with parameter `N / D` over `(0, ∞)` simplifies to `D / (D - N)`. -/
theorem integral_marchenkoPasturDensity_natRatio_eq_div_sub {N D : ℕ} (hN : 0 < N) (hND : N < D) :
    ∫ x in Set.Ioi (0 : ℝ), marchenkoPasturDensity ((N : ℝ) / (D : ℝ)) x / x =
      (D : ℝ) / ((D : ℝ) - (N : ℝ)) := by
  rw [integral_marchenkoPasturDensity_natRatio_div_self hN hND]
  have hND_real : (N : ℝ) < D := Nat.cast_lt.mpr hND
  have hD_ne : (D : ℝ) ≠ 0 := ((Nat.cast_pos.mpr hN).trans hND_real).ne'
  have hsub_ne : (D : ℝ) - (N : ℝ) ≠ 0 := sub_ne_zero.mpr hND_real.ne'
  field_simp

/-- For `0 < lam < 1`, the inverse moment `∫ x, x⁻¹ ∂marchenkoPasturMeasure lam` equals
`1 / (1 - lam)`. -/
theorem integral_inv_marchenkoPasturMeasure {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∫ x, x⁻¹ ∂ProbabilityTheory.marchenkoPasturMeasure lam = 1 / (1 - lam) := by
  have hle : 1 - lam⁻¹ ≤ 0 := sub_nonpos.mpr ((one_lt_inv₀ hlam0).mpr hlam1).le
  have hmeas : ProbabilityTheory.marchenkoPasturMeasure lam =
      volume.withDensity (fun x ↦ ENNReal.ofReal (marchenkoPasturDensity lam x)) := by
    rw [marchenkoPasturMeasure_of_pos hlam0, max_eq_left hle, ENNReal.ofReal_zero, zero_smul,
      zero_add]
  have ha_pos : 0 < marchenkoPasturLowerEdge lam :=
    marchenkoPasturLowerEdge_pos_of_lt_one hlam0.le hlam1
  have hcompl : ∀ x ∉ Set.Ioi (0 : ℝ), marchenkoPasturDensity lam x / x = 0 := by
    intro x hx
    have hx_le : x ≤ 0 := not_lt.mp hx
    have hnot : x ∉ Set.Ioo (marchenkoPasturLowerEdge lam) (marchenkoPasturUpperEdge lam) := by
      intro hmem
      linarith [hmem.1]
    rw [marchenkoPasturDensity_of_notMem_Ioo hnot, zero_div]
  rw [hmeas, integral_withDensity_eq_integral_toReal_smul
    (measurable_marchenkoPasturDensity lam).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (∫ x, (ENNReal.ofReal (marchenkoPasturDensity lam x)).toReal • x⁻¹) =
      ∫ x, marchenkoPasturDensity lam x / x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (marchenkoPasturDensity_nonneg lam x), smul_eq_mul, div_eq_mul_inv]
  rw [hcongr, ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_marchenkoPasturDensity_div_self hlam0 hlam1]

/-- For positive natural dimensions `0 < N < D`, the inverse moment of
`ProbabilityTheory.marchenkoPasturMeasure (N / D)` equals `D / (D - N)`. -/
theorem integral_inv_marchenkoPasturMeasure_natRatio {N D : ℕ} (hN : 0 < N) (hND : N < D) :
    ∫ x, x⁻¹ ∂ProbabilityTheory.marchenkoPasturMeasure ((N : ℝ) / (D : ℝ)) =
      (D : ℝ) / ((D : ℝ) - (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hND_real : (N : ℝ) < D := Nat.cast_lt.mpr hND
  have hD_pos : (0 : ℝ) < D := hN_pos.trans hND_real
  rw [integral_inv_marchenkoPasturMeasure (div_pos hN_pos hD_pos)
    ((div_lt_one hD_pos).mpr hND_real)]
  have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
  have hsub_ne : (D : ℝ) - (N : ℝ) ≠ 0 := sub_ne_zero.mpr hND_real.ne'
  field_simp

/-- Concrete evaluation witness: for `lam = 1 / 2` (`N = 1`, `D = 2`), the inverse moment
`∫_{(0, ∞)} marchenkoPasturDensity (1 / 2) x / x dx` equals `2`. -/
theorem integral_marchenkoPasturDensity_one_two :
    ∫ x in Set.Ioi (0 : ℝ), ProbabilityTheory.marchenkoPasturDensity (1 / 2 : ℝ) x / x = 2 := by
  have h := integral_marchenkoPasturDensity_natRatio_eq_div_sub (N := 1) (D := 2)
    (by norm_num) (by norm_num)
  norm_num at h
  exact h

end DefiniteIntegrals

end Papers.arxiv_2103_10949
