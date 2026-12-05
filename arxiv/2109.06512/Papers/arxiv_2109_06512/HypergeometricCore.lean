module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. I. Suleimanov, A. M. Shavlukov,
   "Integrable Abel equation and asymptotics of symmetry solutions of Korteweg-de Vries
   equation", arXiv:2109.06512 (v1), https://arxiv.org/abs/2109.06512, DOI:
   https://doi.org/10.13108/2021-13-2-99. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Wronskian
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2109_06512.KudashevAbel

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Hypergeometric Frobenius Basis, Operator Reduction, and Analyticity Domains

This module develops the hypergeometric Frobenius basis, closed-form differential operator
reduction, and complex/real holomorphic domains for the first integral `suleimanovFirstIntegral`
of Kudashev's Abel equation from Section 2 of B. I. Suleimanov and A. M. Shavlukov,
*Integrable Abel equation and asymptotics of symmetry solutions of Korteweg-de Vries equation*
(`arXiv:2109.06512v1`), under standard Lean axioms:

1. **Basis solutions and cleared Gauss ODE**:
   - The Frobenius basis `hgSol1 = ₂F₁(-7/6, -1/6; 2/3; ·)` and
     `hgSol2 = Complex.hypergeometricSecondSol (-7/6) (-1/6) (2/3)` on
     `Complex.slitPlane ∩ Metric.ball 0 1`, their analyticity (`analyticAt_hgSol1`,
     `analyticAt_hgSol2`), explicit derivatives (`hasDerivAt_hgSol1`, `deriv_hgSol1`,
     `hasDerivAt_hgSol2`, `deriv_hgSol2`), nonvanishing Wronskian (`wronskian_hgSol1_hgSol2_eq`,
     `wronskian_hgSol1_hgSol2_ne_zero`), and cleared second-order ODE (`hgSol1_cleared_ode`,
     `hgSol2_cleared_ode`).
2. **Closed-form reduction of the first integral**:
   - In terms of the linear differential operator `abelOp A B y w = A * y w + B * deriv y w`,
     `suleimanovNum_eq_core`, `suleimanovDen_eq_core`, and `suleimanovFirstIntegral_eq_core`
     reduce `suleimanovFirstIntegral R z` to
     `(1 / 2) * abelOp A₀ B₀ hgSol1 c₁ / abelOp A₀ B₀ hgSol2 c₁`.
3. **Open domains and holomorphic analyticity**:
   - The open complex domain `abDomainℂ` (`isOpen_abDomainℂ`) and open real domain `abDomainℝ`
     (`isOpen_abDomainℝ`, `ofReal_mem_abDomainℂ_of_mem_abDomainℝ`), together with joint and
     partial complex analyticity of `suleimanovFirstIntegral` on `abDomainℂ`
     (`analyticAt_suleimanovFirstIntegral_uncurry`, `analyticAt_suleimanovFirstIntegral_fst`,
     `analyticAt_suleimanovFirstIntegral_snd`), branch derivative
     `hasDerivAt_branchSqrt_of_mem_slitPlane`, and nondegeneracy properties
     `core_nondegenerate_of_mem_abDomainℂ`.

## Main declarations

* `hgSol1`, `hgSol2`, `two_thirds_add_nat_ne_zero`, `four_thirds_add_nat_ne_zero`,
  `five_thirds_add_nat_ne_zero`, `seven_thirds_add_nat_ne_zero`, `analyticAt_hgSol1`,
  `analyticAt_hgSol2`, `hasDerivAt_hgSol1`, `deriv_hgSol1`, `hasDerivAt_hgSol2`, `deriv_hgSol2`,
  `wronskian_hgSol1_hgSol2_eq`, `wronskian_hgSol1_hgSol2_ne_zero`, `hgSol1_cleared_ode`,
  `hgSol2_cleared_ode`.
* `abelOp`, `suleimanovNum_eq_core`, `suleimanovDen_eq_core`, `suleimanovFirstIntegral_eq_core`.
* `abDomainℂ`, `abDomainℝ`, `isOpen_abDomainℂ`, `isOpen_abDomainℝ`,
  `ofReal_mem_abDomainℂ_of_mem_abDomainℝ`, `analyticAt_branchSqrt_of_mem_slitPlane`,
  `hasDerivAt_branchSqrt_of_mem_slitPlane`, `core_nondegenerate_of_mem_abDomainℂ`,
  `analyticAt_suleimanovFirstIntegral_uncurry`, `analyticAt_suleimanovFirstIntegral_fst`,
  `analyticAt_suleimanovFirstIntegral_snd`.

## Source correspondence

* `main.tex` (Section 2, `arXiv:2109.06512v1`):
  - Hypergeometric first integral `I(R, z)` and its four `₂F₁` terms around `c₁ = 0`:
    `hgSol1`, `hgSol2`, `suleimanovFirstIntegral_eq_core`, `abDomainℂ`, `abDomainℝ`,
    `analyticAt_suleimanovFirstIntegral_uncurry`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_06512

open scoped Topology

/-! ### 1. Basis Solutions, Derivatives, Wronskian, and Cleared Gauss ODE -/

/-- First canonical hypergeometric basis solution `₂F₁(-7/6, -1/6; 2/3; ·)`. -/
def hgSol1 : ℂ → ℂ := ₂F₁ (-7 / 6 : ℂ) (-1 / 6 : ℂ) (2 / 3 : ℂ)

lemma hgSol1_def : hgSol1 = ₂F₁ (-7 / 6 : ℂ) (-1 / 6 : ℂ) (2 / 3 : ℂ) := rfl

@[simp, grind =]
lemma hgSol1_apply (w : ℂ) : hgSol1 w = ₂F₁ (-7 / 6 : ℂ) (-1 / 6 : ℂ) (2 / 3 : ℂ) w := rfl

/-- Second canonical Frobenius basis solution `hypergeometricSecondSol (-7/6) (-1/6) (2/3)`. -/
def hgSol2 : ℂ → ℂ := Complex.hypergeometricSecondSol (-7 / 6 : ℂ) (-1 / 6 : ℂ) (2 / 3 : ℂ)

lemma hgSol2_def :
    hgSol2 = Complex.hypergeometricSecondSol (-7 / 6 : ℂ) (-1 / 6 : ℂ) (2 / 3 : ℂ) := rfl

@[simp, grind =]
lemma hgSol2_apply (w : ℂ) :
    hgSol2 w = Complex.hypergeometricSecondSol (-7 / 6 : ℂ) (-1 / 6 : ℂ) (2 / 3 : ℂ) w := rfl

private lemma re_pos_add_nat_ne_zero {w : ℂ} (hw : 0 < w.re) (n : ℕ) : w + n ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Non-resonance `2 / 3 + n ≠ 0` for all `n : ℕ`. -/
lemma two_thirds_add_nat_ne_zero (n : ℕ) : (2 / 3 : ℂ) + n ≠ 0 :=
  re_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < (2 / 3 : ℂ).re) n

/-- Non-resonance `4 / 3 + n ≠ 0` for all `n : ℕ`. -/
lemma four_thirds_add_nat_ne_zero (n : ℕ) : (4 / 3 : ℂ) + n ≠ 0 :=
  re_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < (4 / 3 : ℂ).re) n

/-- Non-resonance `5 / 3 + n ≠ 0` for all `n : ℕ`. -/
lemma five_thirds_add_nat_ne_zero (n : ℕ) : (5 / 3 : ℂ) + n ≠ 0 :=
  re_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < (5 / 3 : ℂ).re) n

/-- Non-resonance `7 / 3 + n ≠ 0` for all `n : ℕ`. -/
lemma seven_thirds_add_nat_ne_zero (n : ℕ) : (7 / 3 : ℂ) + n ≠ 0 :=
  re_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < (7 / 3 : ℂ).re) n

private lemma two_sub_two_thirds_add_nat_ne_zero (n : ℕ) :
    (2 - (2 / 3 : ℂ)) + n ≠ 0 := by
  rw [show (2 - (2 / 3 : ℂ)) = (4 / 3 : ℂ) by norm_num]
  exact four_thirds_add_nat_ne_zero n

/-- Analyticity of `hgSol1` on the open unit disk `‖w‖ < 1`. -/
theorem analyticAt_hgSol1 {w : ℂ} (hw : ‖w‖ < 1) : AnalyticAt ℂ hgSol1 w := by
  rw [hgSol1_def]
  exact TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (-7 / 6 : ℂ) (-1 / 6 : ℂ) (2 / 3 : ℂ) w
    (by simpa [Metric.mem_ball, dist_zero_right] using hw)

/-- Analyticity of `hgSol2` on the slit open unit disk `Complex.slitPlane ∩ Metric.ball 0 1`. -/
theorem analyticAt_hgSol2 {w : ℂ} (hw_slit : w ∈ Complex.slitPlane) (hw : ‖w‖ < 1) :
    AnalyticAt ℂ hgSol2 w := by
  rw [hgSol2_def]
  exact Complex.analyticOnNhd_hypergeometricSecondSol (-7 / 6 : ℂ) (-1 / 6 : ℂ) (2 / 3 : ℂ) w
    ⟨hw_slit, by simpa [Metric.mem_ball, dist_zero_right] using hw⟩

/-- First derivative of `hgSol1` on `‖w‖ < 1`. -/
theorem hasDerivAt_hgSol1 {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt hgSol1 ((7 / 24 : ℂ) * ₂F₁ (-1 / 6 : ℂ) (5 / 6 : ℂ) (5 / 3 : ℂ) w) w := by
  rw [hgSol1_def]
  have h := hasDerivAt_ordinaryHypergeometric (-7 / 6 : ℂ) (-1 / 6 : ℂ)
    two_thirds_add_nat_ne_zero hw
  refine h.congr_deriv ?_
  rw [show (-7 / 6 : ℂ) * (-1 / 6 : ℂ) / (2 / 3 : ℂ) = (7 / 24 : ℂ) by norm_num,
    show (-7 / 6 : ℂ) + 1 = (-1 / 6 : ℂ) by norm_num,
    show (-1 / 6 : ℂ) + 1 = (5 / 6 : ℂ) by norm_num,
    show (2 / 3 : ℂ) + 1 = (5 / 3 : ℂ) by norm_num]

/-- Pointwise derivative `deriv hgSol1 w` on `‖w‖ < 1`. -/
theorem deriv_hgSol1 {w : ℂ} (hw : ‖w‖ < 1) :
    deriv hgSol1 w = (7 / 24 : ℂ) * ₂F₁ (-1 / 6 : ℂ) (5 / 6 : ℂ) (5 / 3 : ℂ) w :=
  (hasDerivAt_hgSol1 hw).deriv

/-- First derivative of `hgSol2` on `Complex.slitPlane ∩ Metric.ball 0 1`. -/
theorem hasDerivAt_hgSol2 {w : ℂ} (hw_slit : w ∈ Complex.slitPlane) (hw : ‖w‖ < 1) :
    HasDerivAt hgSol2
      ((1 / 3 : ℂ) * w ^ (-2 / 3 : ℂ) * ₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) w -
        (5 / 48 : ℂ) * w ^ (1 / 3 : ℂ) * ₂F₁ (1 / 6 : ℂ) (7 / 6 : ℂ) (7 / 3 : ℂ) w) w := by
  rw [hgSol2_def]
  have h := Complex.hasDerivAt_hypergeometricSecondSol (-7 / 6 : ℂ) (-1 / 6 : ℂ)
    two_sub_two_thirds_add_nat_ne_zero hw_slit hw
  refine h.congr_deriv ?_
  rw [show (1 : ℂ) - 2 / 3 = 1 / 3 by norm_num,
    show -(2 / 3 : ℂ) = -2 / 3 by norm_num,
    show (-7 / 6 : ℂ) - 2 / 3 + 1 = -5 / 6 by norm_num,
    show (-1 / 6 : ℂ) - 2 / 3 + 1 = 1 / 6 by norm_num,
    show (2 : ℂ) - 2 / 3 = 4 / 3 by norm_num,
    show (-7 / 6 : ℂ) - 2 / 3 + 2 = 1 / 6 by norm_num,
    show (-1 / 6 : ℂ) - 2 / 3 + 2 = 7 / 6 by norm_num,
    show (3 : ℂ) - 2 / 3 = 7 / 3 by norm_num,
    show (-5 / 6 : ℂ) * (1 / 6 : ℂ) / (4 / 3 : ℂ) = -(5 / 48 : ℂ) by norm_num]
  ring

/-- Pointwise derivative `deriv hgSol2 w` on `Complex.slitPlane ∩ Metric.ball 0 1`. -/
theorem deriv_hgSol2 {w : ℂ} (hw_slit : w ∈ Complex.slitPlane) (hw : ‖w‖ < 1) :
    deriv hgSol2 w =
      (1 / 3 : ℂ) * w ^ (-2 / 3 : ℂ) * ₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) w -
        (5 / 48 : ℂ) * w ^ (1 / 3 : ℂ) * ₂F₁ (1 / 6 : ℂ) (7 / 6 : ℂ) (7 / 3 : ℂ) w :=
  (hasDerivAt_hgSol2 hw_slit hw).deriv

/-- Exact Wronskian of `(hgSol1, hgSol2)` on `Complex.slitPlane ∩ Metric.ball 0 1`. -/
theorem wronskian_hgSol1_hgSol2_eq {w : ℂ} (hw_slit : w ∈ Complex.slitPlane) (hw : ‖w‖ < 1) :
    hgSol1 w * deriv hgSol2 w - deriv hgSol1 w * hgSol2 w =
      (1 / 3 : ℂ) * w ^ (-2 / 3 : ℂ) * (1 - w) := by
  rw [hgSol1_def, hgSol2_def]
  have h := Complex.wronskian_ordinaryHypergeometric_hypergeometricSecondSol_eq
    (-7 / 6 : ℂ) (-1 / 6 : ℂ) two_thirds_add_nat_ne_zero two_sub_two_thirds_add_nat_ne_zero
    hw_slit hw
  rw [show (1 : ℂ) - 2 / 3 = 1 / 3 by norm_num,
    show -(2 / 3 : ℂ) = -2 / 3 by norm_num,
    show (2 / 3 : ℂ) - (-7 / 6 : ℂ) - (-1 / 6 : ℂ) - 1 = 1 by norm_num,
    Complex.cpow_one] at h
  exact h

/-- Nonvanishing of the Wronskian of `(hgSol1, hgSol2)` on `Complex.slitPlane ∩ Metric.ball 0 1`. -/
theorem wronskian_hgSol1_hgSol2_ne_zero {w : ℂ} (hw_slit : w ∈ Complex.slitPlane) (hw : ‖w‖ < 1) :
    hgSol1 w * deriv hgSol2 w - deriv hgSol1 w * hgSol2 w ≠ 0 := by
  rw [hgSol1_def, hgSol2_def]
  exact Complex.wronskian_ordinaryHypergeometric_hypergeometricSecondSol_ne_zero
    (-7 / 6 : ℂ) (-1 / 6 : ℂ) two_thirds_add_nat_ne_zero two_sub_two_thirds_add_nat_ne_zero
    (by norm_num) hw_slit hw

private lemma cleared_ode_of_gauss {c₁ cN cD : ℂ} {y : ℂ → ℂ} (hcD : cD ≠ 0)
    (hc₁ : c₁ = cN / cD)
    (hode : c₁ * (1 - c₁) * deriv (deriv y) c₁ +
      ((2 / 3 : ℂ) - ((-7 / 6 : ℂ) + (-1 / 6 : ℂ) + 1) * c₁) * deriv y c₁ -
      (-7 / 6 : ℂ) * (-1 / 6 : ℂ) * y c₁ = 0) :
    36 * cN * (cD - cN) * deriv (deriv y) c₁ =
      7 * cD ^ 2 * y c₁ - 12 * cD * (2 * cD + cN) * deriv y c₁ := by
  have h0 : (36 * cD ^ 2) *
      (c₁ * (1 - c₁) * deriv (deriv y) c₁ +
        ((2 / 3 : ℂ) - ((-7 / 6 : ℂ) + (-1 / 6 : ℂ) + 1) * c₁) * deriv y c₁ -
        (-7 / 6 : ℂ) * (-1 / 6 : ℂ) * y c₁) = 0 := by
    rw [hode, mul_zero]
  rw [hc₁] at h0 ⊢
  field_simp [hcD] at h0
  linear_combination h0 / 108

/-- Cleared second-order Gauss ODE satisfied by `hgSol1` at `c₁ = cN / cD` (`‖c₁‖ < 1`). -/
theorem hgSol1_cleared_ode {c₁ cN cD : ℂ} (hcD : cD ≠ 0) (hc₁ : c₁ = cN / cD)
    (hc₁_norm : ‖c₁‖ < 1) :
    36 * cN * (cD - cN) * deriv (deriv hgSol1) c₁ =
      7 * cD ^ 2 * hgSol1 c₁ - 12 * cD * (2 * cD + cN) * deriv hgSol1 c₁ := by
  rw [hgSol1_def]
  exact cleared_ode_of_gauss hcD hc₁
    (ordinaryHypergeometric_ode (-7 / 6 : ℂ) (-1 / 6 : ℂ) two_thirds_add_nat_ne_zero hc₁_norm)

/-- Cleared second-order Gauss ODE satisfied by `hgSol2` at `c₁ = cN / cD` on
`Complex.slitPlane ∩ Metric.ball 0 1`. -/
theorem hgSol2_cleared_ode {c₁ cN cD : ℂ} (hcD : cD ≠ 0) (hc₁ : c₁ = cN / cD)
    (hc₁_slit : c₁ ∈ Complex.slitPlane) (hc₁_norm : ‖c₁‖ < 1) :
    36 * cN * (cD - cN) * deriv (deriv hgSol2) c₁ =
      7 * cD ^ 2 * hgSol2 c₁ - 12 * cD * (2 * cD + cN) * deriv hgSol2 c₁ := by
  rw [hgSol2_def]
  exact cleared_ode_of_gauss hcD hc₁
    (Complex.hypergeometricSecondSol_ode (-7 / 6 : ℂ) (-1 / 6 : ℂ)
      two_sub_two_thirds_add_nat_ne_zero hc₁_slit hc₁_norm)

/-! ### 2. Closed-Form Reduction of the First Integral -/

/-- First-order linear differential operator `A * y(w) + B * y'(w)`. -/
def abelOp (A B : ℂ) (y : ℂ → ℂ) (w : ℂ) : ℂ := A * y w + B * deriv y w

lemma abelOp_def (A B : ℂ) (y : ℂ → ℂ) (w : ℂ) :
    abelOp A B y w = A * y w + B * deriv y w := rfl

@[simp]
lemma abelOp_apply (A B : ℂ) (y : ℂ → ℂ) (w : ℂ) :
    abelOp A B y w = A * y w + B * deriv y w := rfl

/-- Closed-form reduction of `suleimanovNumWith R z (coeffA3 R z) s` to `abelOp` on `hgSol1`. -/
theorem suleimanovNum_eq_core {R z s : ℂ} (hs : s ^ 2 = 3 * R ^ 4 - R ^ 2)
    (hc1_norm : ‖coeffC1 R z s‖ < 1) (hB0 : coreB0 R ≠ 0) :
    suleimanovNumWith R z (coeffA3 R z) s =
      (suleimanovBNum R s / coreB0 R) *
        abelOp (coreA0 R z s) (coreB0 R) hgSol1 (coeffC1 R z s) := by
  have hd1 := deriv_hgSol1 hc1_norm
  have hF1 : ₂F₁ (-1 / 6 : ℂ) (5 / 6 : ℂ) (5 / 3 : ℂ) (coeffC1 R z s) =
      (24 / 7 : ℂ) * deriv hgSol1 (coeffC1 R z s) := by
    rw [hd1]; ring
  have hNum : suleimanovNumWith R z (coeffA3 R z) s =
      suleimanovANum R z s * hgSol1 (coeffC1 R z s) +
        suleimanovBNum R s * deriv hgSol1 (coeffC1 R z s) := by
    rw [suleimanovNumWith_def, ← coeffB6_def, hF1, ← hgSol1_apply,
      suleimanovANum_def, suleimanovBNum_def]
    ring
  have hA : suleimanovANum R z s = (suleimanovBNum R s / coreB0 R) * coreA0 R z s := by
    rw [div_mul_eq_mul_div, ← suleimanovANum_mul_coreB0_eq hs, mul_div_cancel_right₀ _ hB0]
  rw [hNum, abelOp_apply, hA]
  field_simp [hB0]

/-- Closed-form reduction of `suleimanovDenWith R z (coeffA3 R z) s` to `abelOp` on `hgSol2`. -/
theorem suleimanovDen_eq_core {R z s : ℂ} (hs : s ^ 2 = 3 * R ^ 4 - R ^ 2)
    (hb1 : coeffB1 R z s ≠ 0) (hb2 : coeffB2 R s ≠ 0)
    (hc1_slit : coeffC1 R z s ∈ Complex.slitPlane) (hc1_norm : ‖coeffC1 R z s‖ < 1)
    (hB0 : coreB0 R ≠ 0) :
    suleimanovDenWith R z (coeffA3 R z) s =
      2 * (suleimanovBNum R s / coreB0 R) *
        abelOp (coreA0 R z s) (coreB0 R) hgSol2 (coeffC1 R z s) := by
  set c₁ : ℂ := coeffC1 R z s
  have hc1_ne : c₁ ≠ 0 := Complex.slitPlane_ne_zero hc1_slit
  have hc1_eq : c₁ = coreCNum R s / coreCDen R z s := coeffC1_eq_coreCNum_div_coreCDen hs hb1 hb2
  have hcD_ne : coreCDen R z s ≠ 0 := by rw [coreCDen_def]; exact hb1
  have hcN_ne : coreCNum R s ≠ 0 := fun h0 ↦ hc1_ne (by rw [hc1_eq, h0, zero_div])
  have hpow : c₁ ^ (-2 / 3 : ℂ) = c₁⁻¹ * c₁ ^ (1 / 3 : ℂ) := by
    calc c₁ ^ (-2 / 3 : ℂ) = c₁ ^ ((-1 : ℂ) + (1 / 3 : ℂ)) := by ring_nf
      _ = c₁ ^ (-1 : ℂ) * c₁ ^ (1 / 3 : ℂ) := Complex.cpow_add (-1) (1 / 3) hc1_ne
      _ = c₁⁻¹ * c₁ ^ (1 / 3 : ℂ) := by rw [Complex.cpow_neg_one]
  have hg2_val : hgSol2 c₁ = c₁ ^ (1 / 3 : ℂ) * ₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) c₁ := by
    rw [hgSol2_apply, Complex.hypergeometricSecondSol_apply]
    congr 1
    · rw [show (1 : ℂ) - 2 / 3 = 1 / 3 by norm_num]
    · rw [show (-7 / 6 : ℂ) - 2 / 3 + 1 = -5 / 6 by norm_num,
        show (-1 / 6 : ℂ) - 2 / 3 + 1 = 1 / 6 by norm_num,
        show (2 : ℂ) - 2 / 3 = 4 / 3 by norm_num]
  have hd2 := deriv_hgSol2 hc1_slit hc1_norm
  have hF2 : c₁ ^ (1 / 3 : ℂ) * ₂F₁ (1 / 6 : ℂ) (7 / 6 : ℂ) (7 / 3 : ℂ) c₁ =
      -(48 / 5 : ℂ) * (deriv hgSol2 c₁ - (1 / 3 : ℂ) * c₁⁻¹ * hgSol2 c₁) := by
    rw [hd2, hg2_val, hpow]; ring
  have hDen1 : suleimanovDenWith R z (coeffA3 R z) s =
      (coeffB7 R z s + 248676480 * coreCDen R z s / coreCNum R s * coeffA1 R *
          (coeffB5 R + coeffB9 R s)) * hgSol2 c₁ +
        suleimanovBDen R s * deriv hgSol2 c₁ := by
    rw [suleimanovDenWith_def, ← coeffB7_def]
    change c₁ ^ (1 / 3 : ℂ) *
        (₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) c₁ * coeffB7 R z s +
          77711400 * ₂F₁ (1 / 6 : ℂ) (7 / 6 : ℂ) (7 / 3 : ℂ) c₁ * coeffA1 R *
            (coeffB5 R + coeffB9 R s)) = _
    calc c₁ ^ (1 / 3 : ℂ) *
          (₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) c₁ * coeffB7 R z s +
            77711400 * ₂F₁ (1 / 6 : ℂ) (7 / 6 : ℂ) (7 / 3 : ℂ) c₁ * coeffA1 R *
              (coeffB5 R + coeffB9 R s))
        = hgSol2 c₁ * coeffB7 R z s +
            77711400 * (c₁ ^ (1 / 3 : ℂ) * ₂F₁ (1 / 6 : ℂ) (7 / 6 : ℂ) (7 / 3 : ℂ) c₁) *
              coeffA1 R * (coeffB5 R + coeffB9 R s) := by rw [hg2_val]; ring
      _ = hgSol2 c₁ * coeffB7 R z s +
            77711400 * (-(48 / 5 : ℂ) * (deriv hgSol2 c₁ - (1 / 3 : ℂ) * c₁⁻¹ * hgSol2 c₁)) *
              coeffA1 R * (coeffB5 R + coeffB9 R s) := by rw [hF2]
      _ = (coeffB7 R z s + 248676480 * c₁⁻¹ * coeffA1 R * (coeffB5 R + coeffB9 R s)) *
            hgSol2 c₁ + suleimanovBDen R s * deriv hgSol2 c₁ := by
          rw [suleimanovBDen_def]; ring
      _ = _ := by rw [hc1_eq, inv_div]; ring
  have hcoeffA : coeffB7 R z s + 248676480 * coreCDen R z s / coreCNum R s * coeffA1 R *
      (coeffB5 R + coeffB9 R s) = 2 * suleimanovANum R z s := by
    have hmul := coreCNum_mul_den_eq (z := z) hs
    field_simp [hcN_ne]
    linear_combination hmul
  have hA : suleimanovANum R z s = (suleimanovBNum R s / coreB0 R) * coreA0 R z s := by
    rw [div_mul_eq_mul_div, ← suleimanovANum_mul_coreB0_eq hs, mul_div_cancel_right₀ _ hB0]
  rw [hDen1, hcoeffA, suleimanovBDen_eq_two_mul_suleimanovBNum, hA, abelOp_apply]
  change (2 * ((suleimanovBNum R s / coreB0 R) * coreA0 R z s)) * hgSol2 c₁ +
      (2 * suleimanovBNum R s) * deriv hgSol2 c₁ =
    2 * (suleimanovBNum R s / coreB0 R) * (coreA0 R z s * hgSol2 c₁ + coreB0 R * deriv hgSol2 c₁)
  field_simp [hB0]

/-- Closed-form reduction of `suleimanovFirstIntegral R z` to `(1 / 2) * L₁ / L₂`. -/
theorem suleimanovFirstIntegral_eq_core {R z : ℂ}
    (hb1 : coeffB1 R z (branchSqrt R) ≠ 0) (hb2 : coeffB2 R (branchSqrt R) ≠ 0)
    (hc1_slit : coeffC1 R z (branchSqrt R) ∈ Complex.slitPlane)
    (hc1_norm : ‖coeffC1 R z (branchSqrt R)‖ < 1)
    (hB0 : coreB0 R ≠ 0) (hBnum : suleimanovBNum R (branchSqrt R) ≠ 0) :
    suleimanovFirstIntegral R z =
      (1 / 2 : ℂ) * abelOp (coreA0 R z (branchSqrt R)) (coreB0 R) hgSol1
          (coeffC1 R z (branchSqrt R)) /
        abelOp (coreA0 R z (branchSqrt R)) (coreB0 R) hgSol2
          (coeffC1 R z (branchSqrt R)) := by
  have hs := branchSqrt_sq R
  rw [suleimanovFirstIntegral_def, suleimanovNum_eq_core hs hc1_norm hB0,
    suleimanovDen_eq_core hs hb1 hb2 hc1_slit hc1_norm hB0]
  have hk : suleimanovBNum R (branchSqrt R) / coreB0 R ≠ 0 := div_ne_zero hBnum hB0
  set L₁ := abelOp (coreA0 R z (branchSqrt R)) (coreB0 R) hgSol1 (coeffC1 R z (branchSqrt R))
  set L₂ := abelOp (coreA0 R z (branchSqrt R)) (coreB0 R) hgSol2 (coeffC1 R z (branchSqrt R))
  by_cases hL₂ : L₂ = 0
  · simp [hL₂]
  · field_simp [hk, hL₂]

/-! ### 3. Open Complex and Real Domains & Holomorphic Analyticity -/

/-- Open complex domain on which `branchSqrt`, the series `hgSol1`, `hgSol2`, and
`suleimanovFirstIntegral` are holomorphic and nondegenerate. -/
def abDomainℂ : Set (ℂ × ℂ) :=
  {p | 3 * p.1 ^ 4 - p.1 ^ 2 ∈ Complex.slitPlane ∧
    coeffB1 p.1 p.2 (branchSqrt p.1) ≠ 0 ∧
    coeffB2 p.1 (branchSqrt p.1) ≠ 0 ∧
    coeffC1 p.1 p.2 (branchSqrt p.1) ∈ Complex.slitPlane ∧
    ‖coeffC1 p.1 p.2 (branchSqrt p.1)‖ < 1 ∧
    coreB0 p.1 ≠ 0 ∧
    suleimanovBNum p.1 (branchSqrt p.1) ≠ 0 ∧
    suleimanovDenWith p.1 p.2 (coeffA3 p.1 p.2) (branchSqrt p.1) ≠ 0}

lemma abDomainℂ_def :
    abDomainℂ =
      {p : ℂ × ℂ | 3 * p.1 ^ 4 - p.1 ^ 2 ∈ Complex.slitPlane ∧
        coeffB1 p.1 p.2 (branchSqrt p.1) ≠ 0 ∧
        coeffB2 p.1 (branchSqrt p.1) ≠ 0 ∧
        coeffC1 p.1 p.2 (branchSqrt p.1) ∈ Complex.slitPlane ∧
        ‖coeffC1 p.1 p.2 (branchSqrt p.1)‖ < 1 ∧
        coreB0 p.1 ≠ 0 ∧
        suleimanovBNum p.1 (branchSqrt p.1) ≠ 0 ∧
        suleimanovDenWith p.1 p.2 (coeffA3 p.1 p.2) (branchSqrt p.1) ≠ 0} := rfl

lemma mem_abDomainℂ_iff (p : ℂ × ℂ) :
    p ∈ abDomainℂ ↔
      3 * p.1 ^ 4 - p.1 ^ 2 ∈ Complex.slitPlane ∧
      coeffB1 p.1 p.2 (branchSqrt p.1) ≠ 0 ∧
      coeffB2 p.1 (branchSqrt p.1) ≠ 0 ∧
      coeffC1 p.1 p.2 (branchSqrt p.1) ∈ Complex.slitPlane ∧
      ‖coeffC1 p.1 p.2 (branchSqrt p.1)‖ < 1 ∧
      coreB0 p.1 ≠ 0 ∧
      suleimanovBNum p.1 (branchSqrt p.1) ≠ 0 ∧
      suleimanovDenWith p.1 p.2 (coeffA3 p.1 p.2) (branchSqrt p.1) ≠ 0 := Iff.rfl

/-- Open real domain on which `1 / 3 < R ^ 2`, `‖c₁‖ < 1`, and the denominator of
`suleimanovFirstIntegral` does not vanish. -/
def abDomainℝ : Set (ℝ × ℝ) :=
  {p | 1 / 3 < p.1 ^ 2 ∧
    ‖coeffC1 (p.1 : ℂ) (p.2 : ℂ) (branchSqrt (p.1 : ℂ))‖ < 1 ∧
    suleimanovDenWith (p.1 : ℂ) (p.2 : ℂ) (coeffA3 (p.1 : ℂ) (p.2 : ℂ))
      (branchSqrt (p.1 : ℂ)) ≠ 0}

lemma abDomainℝ_def :
    abDomainℝ =
      {p : ℝ × ℝ | 1 / 3 < p.1 ^ 2 ∧
        ‖coeffC1 (p.1 : ℂ) (p.2 : ℂ) (branchSqrt (p.1 : ℂ))‖ < 1 ∧
        suleimanovDenWith (p.1 : ℂ) (p.2 : ℂ) (coeffA3 (p.1 : ℂ) (p.2 : ℂ))
          (branchSqrt (p.1 : ℂ)) ≠ 0} := rfl

lemma mem_abDomainℝ_iff (p : ℝ × ℝ) :
    p ∈ abDomainℝ ↔
      1 / 3 < p.1 ^ 2 ∧
      ‖coeffC1 (p.1 : ℂ) (p.2 : ℂ) (branchSqrt (p.1 : ℂ))‖ < 1 ∧
      suleimanovDenWith (p.1 : ℂ) (p.2 : ℂ) (coeffA3 (p.1 : ℂ) (p.2 : ℂ))
        (branchSqrt (p.1 : ℂ)) ≠ 0 := Iff.rfl

/-- Embedding `(R, z) ∈ abDomainℝ` into `ℂ × ℂ` lands in `abDomainℂ`. -/
theorem ofReal_mem_abDomainℂ_of_mem_abDomainℝ {p : ℝ × ℝ} (hp : p ∈ abDomainℝ) :
    ((p.1 : ℂ), (p.2 : ℂ)) ∈ abDomainℂ := by
  rw [mem_abDomainℝ_iff] at hp
  rw [mem_abDomainℂ_iff]
  exact ⟨three_mul_pow_four_sub_sq_mem_slitPlane hp.1,
    coeffB1_ne_zero_of_real hp.1,
    coeffB2_ne_zero_of_real hp.1,
    coeffC1_mem_slitPlane_of_real hp.1,
    hp.2.1,
    coreB0_ne_zero_of_real hp.1,
    suleimanovBNum_ne_zero_of_real hp.1,
    hp.2.2⟩

/-- `branchSqrt` is complex-analytic whenever `3 * R ^ 4 - R ^ 2 ∈ Complex.slitPlane`. -/
theorem analyticAt_branchSqrt_of_mem_slitPlane {R : ℂ}
    (hR : 3 * R ^ 4 - R ^ 2 ∈ Complex.slitPlane) : AnalyticAt ℂ branchSqrt R := by
  have hfun : branchSqrt = fun w : ℂ ↦ (3 * w ^ 4 - w ^ 2) ^ (1 / 2 : ℂ) :=
    funext branchSqrt_def
  rw [hfun]
  exact ((analyticAt_const.mul (analyticAt_id.pow 4)).sub (analyticAt_id.pow 2)).cpow
    analyticAt_const hR

/-- Derivative of `branchSqrt` when `3 * R ^ 4 - R ^ 2 ∈ Complex.slitPlane`. -/
theorem hasDerivAt_branchSqrt_of_mem_slitPlane {R : ℂ}
    (hR : 3 * R ^ 4 - R ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt branchSqrt (R * (6 * R ^ 2 - 1) / branchSqrt R) R := by
  have hs_ne : branchSqrt R ≠ 0 := fun h0 ↦
    Complex.slitPlane_ne_zero hR (by rw [← branchSqrt_sq R, h0]; ring)
  have hinv : (3 * R ^ 4 - R ^ 2) ^ (-1 / 2 : ℂ) = (branchSqrt R)⁻¹ := by
    have hmul : branchSqrt R * (3 * R ^ 4 - R ^ 2) ^ (-1 / 2 : ℂ) = 1 := by
      rw [branchSqrt_def, ← Complex.cpow_add (1 / 2 : ℂ) (-1 / 2 : ℂ)
        (Complex.slitPlane_ne_zero hR), show (1 / 2 : ℂ) + (-1 / 2 : ℂ) = 0 by ring,
        Complex.cpow_zero]
    exact eq_inv_of_mul_eq_one_right hmul
  have hpoly : HasDerivAt (fun w : ℂ ↦ 3 * w ^ 4 - w ^ 2) (2 * R * (6 * R ^ 2 - 1)) R := by
    have h1 := ((hasDerivAt_pow 4 R).const_mul (3 : ℂ)).sub (hasDerivAt_pow 2 R)
    refine h1.congr_deriv ?_
    ring
  have hcpow := (Complex.hasStrictDerivAt_cpow_const (x := 3 * R ^ 4 - R ^ 2)
    (c := (1 / 2 : ℂ)) hR).hasDerivAt
  have hd : HasDerivAt (fun w : ℂ ↦ (3 * w ^ 4 - w ^ 2) ^ (1 / 2 : ℂ))
      (R * (6 * R ^ 2 - 1) / branchSqrt R) R := by
    refine (hcpow.comp R hpoly).congr_deriv ?_
    rw [show (1 / 2 : ℂ) - 1 = -1 / 2 by norm_num, hinv]
    ring
  have hfun : branchSqrt = fun w : ℂ ↦ (3 * w ^ 4 - w ^ 2) ^ (1 / 2 : ℂ) :=
    funext branchSqrt_def
  exact hfun ▸ hd

/-- Basic algebraic nondegeneracy consequences on `abDomainℂ`. -/
theorem core_nondegenerate_of_mem_abDomainℂ {p : ℂ × ℂ} (hp : p ∈ abDomainℂ) :
    branchSqrt p.1 ≠ 0 ∧ p.1 ≠ 0 ∧ 3 * p.1 ^ 2 - 1 ≠ 0 ∧
    coreCDen p.1 p.2 (branchSqrt p.1) ≠ 0 ∧
    coreCNum p.1 (branchSqrt p.1) ≠ 0 ∧
    coreCDen p.1 p.2 (branchSqrt p.1) - coreCNum p.1 (branchSqrt p.1) ≠ 0 ∧
    coeffC1 p.1 p.2 (branchSqrt p.1) =
      coreCNum p.1 (branchSqrt p.1) / coreCDen p.1 p.2 (branchSqrt p.1) := by
  rw [mem_abDomainℂ_iff] at hp
  have hs_ne : branchSqrt p.1 ≠ 0 := fun h0 ↦
    Complex.slitPlane_ne_zero hp.1 (by rw [← branchSqrt_sq p.1, h0]; ring)
  have hp1_ne : p.1 ≠ 0 := fun h0 ↦ hp.2.2.2.2.2.1 (by rw [coreB0_def, h0]; ring)
  have h3p1_ne : 3 * p.1 ^ 2 - 1 ≠ 0 := fun h0 ↦ hp.2.2.2.2.2.1 <| by
    rw [coreB0_def, show 54 * p.1 ^ 4 - 21 * p.1 ^ 2 + 1 =
      (3 * p.1 ^ 2 - 1) * (18 * p.1 ^ 2 - 1) by ring, h0]; ring
  have hcD_ne : coreCDen p.1 p.2 (branchSqrt p.1) ≠ 0 := by
    rw [coreCDen_def]; exact hp.2.1
  have hc1_eq : coeffC1 p.1 p.2 (branchSqrt p.1) =
      coreCNum p.1 (branchSqrt p.1) / coreCDen p.1 p.2 (branchSqrt p.1) :=
    coeffC1_eq_coreCNum_div_coreCDen (branchSqrt_sq p.1) hp.2.1 hp.2.2.1
  have hc1_ne : coeffC1 p.1 p.2 (branchSqrt p.1) ≠ 0 := Complex.slitPlane_ne_zero hp.2.2.2.1
  have hcN_ne : coreCNum p.1 (branchSqrt p.1) ≠ 0 := fun h0 ↦
    hc1_ne (by rw [hc1_eq, h0, zero_div])
  have hsub_ne : coreCDen p.1 p.2 (branchSqrt p.1) - coreCNum p.1 (branchSqrt p.1) ≠ 0 := by
    intro h0
    have h1 : coeffC1 p.1 p.2 (branchSqrt p.1) = 1 := by
      rw [hc1_eq, div_eq_one_iff_eq hcD_ne]
      exact (sub_eq_zero.mp h0).symm
    have hnorm := hp.2.2.2.2.1
    rw [h1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  exact ⟨hs_ne, hp1_ne, h3p1_ne, hcD_ne, hcN_ne, hsub_ne, hc1_eq⟩

private lemma abDomainℂ_analytic_components {p : ℂ × ℂ} (hp : p ∈ abDomainℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ branchSqrt q.1) p ∧
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffB1 q.1 q.2 (branchSqrt q.1)) p ∧
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffB2 q.1 (branchSqrt q.1)) p ∧
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffC1 q.1 q.2 (branchSqrt q.1)) p ∧
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coreB0 q.1) p ∧
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ suleimanovBNum q.1 (branchSqrt q.1)) p ∧
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ suleimanovNumWith q.1 q.2 (coeffA3 q.1 q.2)
      (branchSqrt q.1)) p ∧
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ suleimanovDenWith q.1 q.2 (coeffA3 q.1 q.2)
      (branchSqrt q.1)) p := by
  rw [mem_abDomainℂ_iff] at hp
  have hq1 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ q.1) p := analyticAt_fst
  have hq2 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ q.2) p := analyticAt_snd
  have hs : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ branchSqrt q.1) p :=
    (analyticAt_branchSqrt_of_mem_slitPlane hp.1).comp hq1
  have ha1 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffA1 q.1) p := by
    simp only [coeffA1_def]; fun_prop
  have ha2 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffA2 q.1) p := by
    simp only [coeffA2_def]; fun_prop
  have ha3 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffA3 q.1 q.2) p := by
    simp only [coeffA3_def]; fun_prop
  have ha4 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffA4 q.1) p := by
    simp only [coeffA4_def]; fun_prop
  have ha5 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffA5 q.1) p := by
    simp only [coeffA5_def]; fun_prop
  have ha7 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffA7 q.1) p := by
    simp only [coeffA7_def]; fun_prop
  have ha9 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffA9 q.1) p := by
    simp only [coeffA9_def]; fun_prop
  have ha10 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffA10 q.1) p := by
    simp only [coeffA10_def]; fun_prop
  have ha11 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffA11 q.1) p := by
    simp only [coeffA11_def]; fun_prop
  have hb1 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffB1 q.1 q.2 (branchSqrt q.1)) p := by
    simp only [coeffB1_def]; fun_prop
  have hb2 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffB2 q.1 (branchSqrt q.1)) p := by
    simp only [coeffB2_def]; fun_prop
  have hb3 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffB3 q.1 (branchSqrt q.1)) p := by
    simp only [coeffB3_def]; fun_prop
  have hb4 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffB4 q.1) p := by
    simp only [coeffB4_def]; fun_prop
  have hb5 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffB5 q.1) p := by
    simp only [coeffB5_def]; fun_prop
  have hb6 :
      AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffB6With q.1 (coeffA3 q.1 q.2) (branchSqrt q.1)) p := by
    simp only [coeffB6With_def]; fun_prop
  have hb7 :
      AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffB7With q.1 q.2 (coeffA3 q.1 q.2) (branchSqrt q.1)) p := by
    simp only [coeffB7With_def]; fun_prop
  have hb8 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffB8 q.1 q.2 (branchSqrt q.1)) p := by
    simp only [coeffB8_def]; fun_prop
  have hb9 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffB9 q.1 (branchSqrt q.1)) p := by
    simp only [coeffB9_def]; fun_prop
  have hc2 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffC2 q.1 (branchSqrt q.1)) p := by
    simp only [coeffC2_def]; fun_prop
  have hB0 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coreB0 q.1) p := by
    simp only [coreB0_def]; fun_prop
  have hBnum : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ suleimanovBNum q.1 (branchSqrt q.1)) p := by
    simp only [suleimanovBNum_def]; fun_prop
  have hc1 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ coeffC1 q.1 q.2 (branchSqrt q.1)) p := by
    simp only [coeffC1_def]
    exact (by fun_prop : AnalyticAt ℂ (fun q : ℂ × ℂ ↦
      -2993760 * Complex.I * (Real.sqrt 15 : ℂ) * coeffA1 q.1 * coeffB3 q.1 (branchSqrt q.1)) p).div
      (hb1.mul hb2) (mul_ne_zero hp.2.1 hp.2.2.1)
  have hc1_ball : coeffC1 p.1 p.2 (branchSqrt p.1) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hp.2.2.2.2.1
  have hF1 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦
      ₂F₁ (-7 / 6 : ℂ) (-1 / 6 : ℂ) (2 / 3 : ℂ) (coeffC1 q.1 q.2 (branchSqrt q.1))) p :=
    AnalyticAt.comp (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (-7 / 6 : ℂ) (-1 / 6 : ℂ)
      (2 / 3 : ℂ) _ hc1_ball) hc1
  have hF2 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦
      ₂F₁ (-1 / 6 : ℂ) (5 / 6 : ℂ) (5 / 3 : ℂ) (coeffC1 q.1 q.2 (branchSqrt q.1))) p :=
    AnalyticAt.comp (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (-1 / 6 : ℂ) (5 / 6 : ℂ)
      (5 / 3 : ℂ) _ hc1_ball) hc1
  have hF3 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦
      ₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) (coeffC1 q.1 q.2 (branchSqrt q.1))) p :=
    AnalyticAt.comp (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (-5 / 6 : ℂ) (1 / 6 : ℂ)
      (4 / 3 : ℂ) _ hc1_ball) hc1
  have hF4 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦
      ₂F₁ (1 / 6 : ℂ) (7 / 6 : ℂ) (7 / 3 : ℂ) (coeffC1 q.1 q.2 (branchSqrt q.1))) p :=
    AnalyticAt.comp (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 6 : ℂ) (7 / 6 : ℂ)
      (7 / 3 : ℂ) _ hc1_ball) hc1
  have hc1_pow : AnalyticAt ℂ (fun q : ℂ × ℂ ↦
      coeffC1 q.1 q.2 (branchSqrt q.1) ^ (1 / 3 : ℂ)) p :=
    hc1.cpow analyticAt_const hp.2.2.2.1
  have hNum : AnalyticAt ℂ (fun q : ℂ × ℂ ↦
      suleimanovNumWith q.1 q.2 (coeffA3 q.1 q.2) (branchSqrt q.1)) p := by
    simp only [suleimanovNumWith_def]; fun_prop
  have hDen : AnalyticAt ℂ (fun q : ℂ × ℂ ↦
      suleimanovDenWith q.1 q.2 (coeffA3 q.1 q.2) (branchSqrt q.1)) p := by
    simp only [suleimanovDenWith_def]; fun_prop
  exact ⟨hs, hb1, hb2, hc1, hB0, hBnum, hNum, hDen⟩

/-- `abDomainℂ` is open in `ℂ × ℂ`. -/
theorem isOpen_abDomainℂ : IsOpen abDomainℂ := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨_, hb1, hb2, hc1, hB0, hBnum, _, hDen⟩ := abDomainℂ_analytic_components hp
  rw [mem_abDomainℂ_iff] at hp
  have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, 3 * q.1 ^ 4 - q.1 ^ 2 ∈ Complex.slitPlane :=
    ((continuous_const.mul (continuous_fst.pow 4)).sub (continuous_fst.pow 2)).continuousAt
      (Complex.isOpen_slitPlane.mem_nhds hp.1)
  have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, coeffB1 q.1 q.2 (branchSqrt q.1) ≠ 0 :=
    hb1.continuousAt.eventually_ne hp.2.1
  have h3 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, coeffB2 q.1 (branchSqrt q.1) ≠ 0 :=
    hb2.continuousAt.eventually_ne hp.2.2.1
  have h4 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, coeffC1 q.1 q.2 (branchSqrt q.1) ∈ Complex.slitPlane :=
    hc1.continuousAt (Complex.isOpen_slitPlane.mem_nhds hp.2.2.2.1)
  have h5 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, ‖coeffC1 q.1 q.2 (branchSqrt q.1)‖ < 1 :=
    hc1.continuousAt.norm.eventually_lt continuousAt_const hp.2.2.2.2.1
  have h6 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, coreB0 q.1 ≠ 0 :=
    hB0.continuousAt.eventually_ne hp.2.2.2.2.2.1
  have h7 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, suleimanovBNum q.1 (branchSqrt q.1) ≠ 0 :=
    hBnum.continuousAt.eventually_ne hp.2.2.2.2.2.2.1
  have h8 : ∀ᶠ q : ℂ × ℂ in 𝓝 p,
      suleimanovDenWith q.1 q.2 (coeffA3 q.1 q.2) (branchSqrt q.1) ≠ 0 :=
    hDen.continuousAt.eventually_ne hp.2.2.2.2.2.2.2
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with q hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq8
  exact ⟨hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8⟩

/-- `abDomainℝ` is open in `ℝ × ℝ`. -/
theorem isOpen_abDomainℝ : IsOpen abDomainℝ := by
  have heq : abDomainℝ =
      {p : ℝ × ℝ | 1 / 3 < p.1 ^ 2} ∩
        (fun p : ℝ × ℝ ↦ ((p.1 : ℂ), (p.2 : ℂ))) ⁻¹' abDomainℂ := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.1, ofReal_mem_abDomainℂ_of_mem_abDomainℝ hp⟩
    · rintro ⟨hp1, hpC⟩
      rw [Set.mem_preimage, mem_abDomainℂ_iff] at hpC
      exact ⟨hp1, hpC.2.2.2.2.1, hpC.2.2.2.2.2.2.2⟩
  rw [heq]
  exact (isOpen_lt continuous_const (continuous_fst.pow 2)).inter
    (isOpen_abDomainℂ.preimage
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk
        (Complex.continuous_ofReal.comp continuous_snd)))

/-- Joint complex analyticity of `(R, z) ↦ suleimanovFirstIntegral R z` on `abDomainℂ`. -/
theorem analyticAt_suleimanovFirstIntegral_uncurry {p : ℂ × ℂ} (hp : p ∈ abDomainℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ suleimanovFirstIntegral q.1 q.2) p := by
  obtain ⟨_, _, _, _, _, _, hNum, hDen⟩ := abDomainℂ_analytic_components hp
  have hfun : (fun q : ℂ × ℂ ↦ suleimanovFirstIntegral q.1 q.2) =
      fun q : ℂ × ℂ ↦ suleimanovNumWith q.1 q.2 (coeffA3 q.1 q.2) (branchSqrt q.1) /
        suleimanovDenWith q.1 q.2 (coeffA3 q.1 q.2) (branchSqrt q.1) :=
    funext fun q ↦ suleimanovFirstIntegral_def q.1 q.2
  rw [hfun]
  exact hNum.div hDen hp.2.2.2.2.2.2.2

/-- Partial analyticity of `R ↦ suleimanovFirstIntegral R p.2` at `p.1` for `p ∈ abDomainℂ`. -/
theorem analyticAt_suleimanovFirstIntegral_fst {p : ℂ × ℂ} (hp : p ∈ abDomainℂ) :
    AnalyticAt ℂ (fun R ↦ suleimanovFirstIntegral R p.2) p.1 :=
  AnalyticAt.comp (g := fun q : ℂ × ℂ ↦ suleimanovFirstIntegral q.1 q.2)
    (f := fun R ↦ (R, p.2)) (analyticAt_suleimanovFirstIntegral_uncurry hp) (by fun_prop)

/-- Partial analyticity of `z ↦ suleimanovFirstIntegral p.1 z` at `p.2` for `p ∈ abDomainℂ`. -/
theorem analyticAt_suleimanovFirstIntegral_snd {p : ℂ × ℂ} (hp : p ∈ abDomainℂ) :
    AnalyticAt ℂ (fun z ↦ suleimanovFirstIntegral p.1 z) p.2 :=
  AnalyticAt.comp (g := fun q : ℂ × ℂ ↦ suleimanovFirstIntegral q.1 q.2)
    (f := fun z ↦ (p.1, z)) (analyticAt_suleimanovFirstIntegral_uncurry hp) (by fun_prop)

end Papers.arxiv_2109_06512
