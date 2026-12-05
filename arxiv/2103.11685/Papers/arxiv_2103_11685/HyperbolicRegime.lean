module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2103_11685.EllipticComparison

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Section 3.1 Overdamped Hyperbolic Regime ($\nu > 2$) Comparison Formulas and Cross-Bounds

This module formalizes the Section 3.1 overdamped ($\nu > 2\sqrt{K}$) hyperbolic comparison
functions, their differential equations, exact $u + \lambda \leftrightarrow F_{\mathrm{hyp}}$
factorization, global cross-bounds on $Q_c^{-1}$, and refutations of the printed hyperbolic
$\psi_\pm$ formulas (lines 481–488 and 504) for Olga S. Rozanova and Eugeniy V. Chizhonkov,
*Stabilization and blow-up in the relativistic model of cold collisional plasma*
(`arXiv:2103.11685`).

## Main declarations

* `Papers.arxiv_2103_11685.hyperbolicFreq`, `Papers.arxiv_2103_11685.hyperbolicAngle`,
  `Papers.arxiv_2103_11685.hyperbolicU`, `Papers.arxiv_2103_11685.hyperbolicLambda`,
  `Papers.arxiv_2103_11685.hyperbolicF`: repaired hyperbolic comparison primitives and exact
  Hill denominator $F_{\mathrm{hyp}}$.
* `Papers.arxiv_2103_11685.hasDerivAt_hyperbolicU`,
  `Papers.arxiv_2103_11685.hasDerivAt_hyperbolicLambda`,
  `Papers.arxiv_2103_11685.hyperbolicU_add_hyperbolicLambda_eq_mul_hyperbolicF`,
  `Papers.arxiv_2103_11685.repaired_hyperbolic_theta_pm_bounds`: Riccati/projective ODEs,
  exact $F_{\mathrm{hyp}}$-factorization, and repaired cross-bounds
  $u_{\mathrm{hyp},-} + \lambda_{\mathrm{hyp},+} \le Q_c^{-1} \le u_{\mathrm{hyp},+} +
  \lambda_{\mathrm{hyp},-}$.
* `Papers.arxiv_2103_11685.hyperbolicAnglePrinted`,
  `Papers.arxiv_2103_11685.hyperbolicPsiPrinted`,
  `Papers.arxiv_2103_11685.hyperbolicPsiPlusPrintedFactor`,
  `Papers.arxiv_2103_11685.not_ode_and_not_eq_hyperbolicPsiPrinted`: refutation of the sign,
  $\sqrt{1 \pm \tanh^2\varphi}$, and omitted $\beta\cosh\varphi_+$ errors in lines 481–488, 504.

## Source correspondence

* Section 3.1 (overdamped regime $\nu > 2$, lines 479–488 and 504–508):
  - `Papers.arxiv_2103_11685.hyperbolicFreq`, `Papers.arxiv_2103_11685.hyperbolicAngle`,
    `Papers.arxiv_2103_11685.hyperbolicU`, `Papers.arxiv_2103_11685.hyperbolicLambda`,
    `Papers.arxiv_2103_11685.hyperbolicF`
  - `Papers.arxiv_2103_11685.hyperbolicU_add_hyperbolicLambda_eq_mul_hyperbolicF`
  - `Papers.arxiv_2103_11685.repaired_hyperbolic_theta_pm_bounds`
  - `Papers.arxiv_2103_11685.not_ode_and_not_eq_hyperbolicPsiPrinted`

## Formalization Notes

In Section 3.1 ($\nu > 2$) of `arXiv:2103.11685`, lines 481–488 write
$+\widetilde{K}_\pm \tanh\varphi_\pm$ (solving the negated Riccati equation
$-(u^2 + \nu u + K_\pm)$) with $+\mathrm{artanh}((u_0 + \nu/2)/\widetilde{K}_\pm)$,
$\sqrt{1 + \tanh^2\varphi_\pm}$, and $\sqrt{(u_0 + \nu/2)^2 / \widetilde{K}_\pm^2 + 1}$ instead
of $-\widetilde{K}_\pm \tanh$, $\mathrm{artanh}(-(u_0 + \nu/2)/\widetilde{K}_\pm)$,
$\sqrt{1 - \tanh^2\varphi_\pm} = \mathrm{sech}\,\varphi_\pm$, and
$\sqrt{1 - (u_0 + \nu/2)^2 / \widetilde{K}_\pm^2}$ (and line 504 additionally omits
$\beta \cosh\varphi_+$ in the denominator); moreover, `\mathrm{artanh}` does not apply when
$|u_0 + \nu/2| \ge \widetilde{K}_\pm$ (such as throughout Quadrant IV where $u_0 > 0$).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2103_11685

/-! ### Repaired hyperbolic comparison formulas ($\nu > 2\sqrt{K}$) -/

/-- Hyperbolic decay rate $\widetilde{K} = \sqrt{\nu^2 / 4 - K}$ when $\nu > 2\sqrt{K}$. -/
def hyperbolicFreq (K ν : ℝ) : ℝ := √(ν ^ 2 / 4 - K)

theorem hyperbolicFreq_def : hyperbolicFreq = fun K ν ↦ √(ν ^ 2 / 4 - K) := by rfl

@[simp, grind =]
theorem hyperbolicFreq_apply (K ν : ℝ) : hyperbolicFreq K ν = √(ν ^ 2 / 4 - K) := by rfl

theorem hyperbolicFreq_pos {K ν : ℝ} (hK : K < ν ^ 2 / 4) : 0 < hyperbolicFreq K ν :=
  Real.sqrt_pos.2 (sub_pos.2 hK)

theorem hyperbolicFreq_sq {K ν : ℝ} (hK : K < ν ^ 2 / 4) : hyperbolicFreq K ν ^ 2 = ν ^ 2 / 4 - K :=
  Real.sq_sqrt (sub_pos.2 hK).le

/-- Repaired hyperbolic phase argument $\varphi(\theta) = \widetilde{K}\theta +
\mathrm{artanh}\bigl(-\frac{u_0 + \nu / 2}{\widetilde{K}}\bigr)$ when $|u_0 + \nu / 2| <
\widetilde{K}$. -/
def hyperbolicAngle (K ν u₀ θ : ℝ) : ℝ :=
  hyperbolicFreq K ν * θ + Real.artanh (-((u₀ + ν / 2) / hyperbolicFreq K ν))

theorem hyperbolicAngle_def :
    hyperbolicAngle = fun K ν u₀ θ ↦
      hyperbolicFreq K ν * θ + Real.artanh (-((u₀ + ν / 2) / hyperbolicFreq K ν)) := by rfl

@[simp, grind =]
theorem hyperbolicAngle_apply (K ν u₀ θ : ℝ) :
    hyperbolicAngle K ν u₀ θ =
      hyperbolicFreq K ν * θ + Real.artanh (-((u₀ + ν / 2) / hyperbolicFreq K ν)) := by rfl

/-- Repaired constant-curvature hyperbolic comparison function $u(K, \nu, u_0, \theta) =
-\frac{\nu}{2} - \widetilde{K} \tanh\varphi(\theta)$ solving $u' = u^2 + \nu u + K$ when
$|u_0 + \nu / 2| < \widetilde{K}$. -/
def hyperbolicU (K ν u₀ θ : ℝ) : ℝ :=
  -(ν / 2) - hyperbolicFreq K ν * Real.tanh (hyperbolicAngle K ν u₀ θ)

theorem hyperbolicU_def :
    hyperbolicU = fun K ν u₀ θ ↦
      -(ν / 2) - hyperbolicFreq K ν * Real.tanh (hyperbolicAngle K ν u₀ θ) := by rfl

@[simp, grind =]
theorem hyperbolicU_apply (K ν u₀ θ : ℝ) :
    hyperbolicU K ν u₀ θ =
      -(ν / 2) - hyperbolicFreq K ν * Real.tanh (hyperbolicAngle K ν u₀ θ) := by rfl

theorem hyperbolicU_zero {K ν u₀ : ℝ} (hK : K < ν ^ 2 / 4)
    (hu : |u₀ + ν / 2| < hyperbolicFreq K ν) :
    hyperbolicU K ν u₀ 0 = u₀ := by
  have hω := hyperbolicFreq_pos hK
  have hmem : -((u₀ + ν / 2) / hyperbolicFreq K ν) ∈ Ioo (-1 : ℝ) 1 := by
    have h1 : |(u₀ + ν / 2) / hyperbolicFreq K ν| < 1 := by
      rw [abs_div, abs_of_pos hω]; exact (div_lt_one hω).2 hu
    exact abs_lt.1 (by rwa [abs_neg])
  rw [hyperbolicU_apply, hyperbolicAngle_apply, mul_zero, zero_add, Real.tanh_artanh hmem]
  field_simp [hω.ne']
  ring

/-- Repaired constant-curvature hyperbolic comparison function $\lambda(K, \nu, \alpha, \beta,
\theta) = \frac{1 - \alpha}{\beta} e^{\nu\theta/2} \frac{\sqrt{1 - \tanh^2\varphi(\theta)}}
{\sqrt{1 - (u_0 + \nu/2)^2 / \widetilde{K}^2}}$ solving $\lambda' = \lambda u + \nu \lambda$. -/
def hyperbolicLambda (K ν α β θ : ℝ) : ℝ :=
  ((1 - α) / β) * Real.exp (ν * θ / 2) *
    √(1 - Real.tanh (hyperbolicAngle K ν (α / β) θ) ^ 2) /
    √(1 - ((α / β + ν / 2) / hyperbolicFreq K ν) ^ 2)

theorem hyperbolicLambda_def :
    hyperbolicLambda = fun K ν α β θ ↦
      ((1 - α) / β) * Real.exp (ν * θ / 2) *
        √(1 - Real.tanh (hyperbolicAngle K ν (α / β) θ) ^ 2) /
        √(1 - ((α / β + ν / 2) / hyperbolicFreq K ν) ^ 2) := by rfl

@[simp, grind =]
theorem hyperbolicLambda_apply (K ν α β θ : ℝ) :
    hyperbolicLambda K ν α β θ =
      ((1 - α) / β) * Real.exp (ν * θ / 2) *
        √(1 - Real.tanh (hyperbolicAngle K ν (α / β) θ) ^ 2) /
        √(1 - ((α / β + ν / 2) / hyperbolicFreq K ν) ^ 2) := by rfl

theorem hyperbolicLambda_zero {K ν α β : ℝ} (hK : K < ν ^ 2 / 4)
    (hu : |α / β + ν / 2| < hyperbolicFreq K ν) :
    hyperbolicLambda K ν α β 0 = (1 - α) / β := by
  have hω := hyperbolicFreq_pos hK
  have hdiv : |(α / β + ν / 2) / hyperbolicFreq K ν| < 1 := by
    rw [abs_div, abs_of_pos hω]; exact (div_lt_one hω).2 hu
  have hmem : -((α / β + ν / 2) / hyperbolicFreq K ν) ∈ Ioo (-1 : ℝ) 1 :=
    abs_lt.1 (by rwa [abs_neg])
  have hpos : 0 < √(1 - ((α / β + ν / 2) / hyperbolicFreq K ν) ^ 2) :=
    Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hdiv))
  simp only [hyperbolicLambda_apply, hyperbolicAngle_apply, mul_zero, zero_div, Real.exp_zero,
    mul_one, zero_add]
  rw [Real.tanh_artanh hmem, neg_sq]
  exact mul_div_cancel_right₀ _ hpos.ne'

/-- Exact hyperbolic Hill-denominator function
$F_{\mathrm{hyp}}(K, \nu, \alpha, \beta, \theta) = 1 - \alpha + \bigl(\frac{\nu\alpha +
2 K \beta}{2\widetilde{K}}\sinh(\widetilde{K}\theta) + \alpha\cosh(\widetilde{K}\theta)\bigr)
e^{-\nu\theta/2}$. -/
def hyperbolicF (K ν α β θ : ℝ) : ℝ :=
  1 - α + ((ν * α + 2 * K * β) / (2 * hyperbolicFreq K ν) * Real.sinh (hyperbolicFreq K ν * θ) +
    α * Real.cosh (hyperbolicFreq K ν * θ)) * Real.exp (-(ν * θ / 2))

theorem hyperbolicF_def :
    hyperbolicF = fun K ν α β θ ↦
      1 - α + ((ν * α + 2 * K * β) / (2 * hyperbolicFreq K ν) *
        Real.sinh (hyperbolicFreq K ν * θ) +
        α * Real.cosh (hyperbolicFreq K ν * θ)) * Real.exp (-(ν * θ / 2)) := by rfl

@[simp, grind =]
theorem hyperbolicF_apply (K ν α β θ : ℝ) :
    hyperbolicF K ν α β θ =
      1 - α + ((ν * α + 2 * K * β) / (2 * hyperbolicFreq K ν) *
        Real.sinh (hyperbolicFreq K ν * θ) +
        α * Real.cosh (hyperbolicFreq K ν * θ)) * Real.exp (-(ν * θ / 2)) := by rfl

/-- Derivative of `hyperbolicU`: $u' = u^2 + \nu u + K$ globally on $\mathbb{R}$. -/
theorem hasDerivAt_hyperbolicU {K ν : ℝ} (hK : K < ν ^ 2 / 4) (u₀ θ : ℝ) :
    HasDerivAt (hyperbolicU K ν u₀)
      (hyperbolicU K ν u₀ θ ^ 2 + ν * hyperbolicU K ν u₀ θ + K) θ := by
  have hω_sq := hyperbolicFreq_sq hK
  have hφ : HasDerivAt (hyperbolicAngle K ν u₀) (hyperbolicFreq K ν) θ := by
    have hlin : HasDerivAt (fun t ↦ hyperbolicFreq K ν * t +
        Real.artanh (-((u₀ + ν / 2) / hyperbolicFreq K ν))) (hyperbolicFreq K ν) θ := by
      simpa using ((hasDerivAt_id θ).const_mul (hyperbolicFreq K ν)).add_const
        (Real.artanh (-((u₀ + ν / 2) / hyperbolicFreq K ν)))
    exact hlin.congr_of_eventuallyEq (.of_forall fun t ↦ hyperbolicAngle_apply K ν u₀ t)
  have htanh := (Real.hasDerivAt_tanh (hyperbolicAngle K ν u₀ θ)).comp θ hφ
  refine (((hasDerivAt_const θ (-(ν / 2))).sub
      (htanh.const_mul (hyperbolicFreq K ν))).congr_of_eventuallyEq
    (.of_forall fun t ↦ hyperbolicU_apply K ν u₀ t)).congr_deriv ?_
  rw [hyperbolicU_apply, ← Real.one_sub_tanh_sq (hyperbolicAngle K ν u₀ θ)]
  linear_combination -hω_sq

/-- Simplification of `hyperbolicLambda` in terms of $(\cosh\varphi)^{-1}$. -/
theorem hyperbolicLambda_eq_div_cosh (K ν α β θ : ℝ) :
    hyperbolicLambda K ν α β θ =
      ((1 - α) / β) * Real.exp (ν * θ / 2) /
        (Real.cosh (hyperbolicAngle K ν (α / β) θ) *
          √(1 - ((α / β + ν / 2) / hyperbolicFreq K ν) ^ 2)) := by
  rw [hyperbolicLambda_apply, Real.sqrt_one_sub_tanh_sq]
  ring

/-- Derivative of `hyperbolicLambda`: $\lambda' = \lambda u + \nu \lambda$ globally on $\mathbb{R}$.
-/
theorem hasDerivAt_hyperbolicLambda {K ν : ℝ} (_hK : K < ν ^ 2 / 4) (α β θ : ℝ) :
    HasDerivAt (hyperbolicLambda K ν α β)
      (hyperbolicLambda K ν α β θ * hyperbolicU K ν (α / β) θ +
        ν * hyperbolicLambda K ν α β θ) θ := by
  let C := ((1 - α) / β) / √(1 - ((α / β + ν / 2) / hyperbolicFreq K ν) ^ 2)
  have hφ : HasDerivAt (hyperbolicAngle K ν (α / β)) (hyperbolicFreq K ν) θ := by
    have hlin : HasDerivAt (fun t ↦ hyperbolicFreq K ν * t +
        Real.artanh (-((α / β + ν / 2) / hyperbolicFreq K ν))) (hyperbolicFreq K ν) θ := by
      simpa using ((hasDerivAt_id θ).const_mul (hyperbolicFreq K ν)).add_const
        (Real.artanh (-((α / β + ν / 2) / hyperbolicFreq K ν)))
    exact hlin.congr_of_eventuallyEq (.of_forall fun t ↦ hyperbolicAngle_apply K ν (α / β) t)
  have hnum : HasDerivAt (fun t ↦ C * Real.exp (ν * t / 2))
      (C * (Real.exp (ν * θ / 2) * (ν / 2))) θ := by
    have hexp : HasDerivAt (fun t ↦ ν * t / 2) (ν / 2) θ := by
      simpa using (((hasDerivAt_id θ).const_mul ν).div_const 2)
    exact hexp.exp.const_mul C
  have hden : HasDerivAt (fun t ↦ (Real.cosh (hyperbolicAngle K ν (α / β) t))⁻¹)
      (-Real.tanh (hyperbolicAngle K ν (α / β) θ) *
        (Real.cosh (hyperbolicAngle K ν (α / β) θ))⁻¹ * hyperbolicFreq K ν) θ :=
    (Real.hasDerivAt_inv_cosh (hyperbolicAngle K ν (α / β) θ)).comp θ hφ
  refine ((hnum.mul hden).congr_of_eventuallyEq (.of_forall fun t ↦ by
    rw [hyperbolicLambda_eq_div_cosh]; dsimp [C]; ring)).congr_deriv ?_
  rw [hyperbolicLambda_eq_div_cosh, hyperbolicU_apply]
  dsimp [C]
  ring

/-- Repaired exact hyperbolic identity linking `hyperbolicU + hyperbolicLambda` and `hyperbolicF`
(fixing lines 481–488 and 504):
$u(\theta) + \lambda(\theta) = \frac{\exp(\nu\theta / 2)}{\beta \cosh\varphi(\theta)
\sqrt{1 - (u_0 + \nu / 2)^2 / \widetilde{K}^2}}\, F_{\mathrm{hyp}}(\theta)$. -/
theorem hyperbolicU_add_hyperbolicLambda_eq_mul_hyperbolicF {K ν α β θ : ℝ}
    (hK : K < ν ^ 2 / 4) (hβ : β ≠ 0)
    (hu : |α / β + ν / 2| < hyperbolicFreq K ν) :
    hyperbolicU K ν (α / β) θ + hyperbolicLambda K ν α β θ =
      Real.exp (ν * θ / 2) /
        (β * Real.cosh (hyperbolicAngle K ν (α / β) θ) *
          √(1 - ((α / β + ν / 2) / hyperbolicFreq K ν) ^ 2)) *
        hyperbolicF K ν α β θ := by
  let ω := hyperbolicFreq K ν
  have hω : 0 < ω := hyperbolicFreq_pos hK
  have hω2 : ω ^ 2 = ν ^ 2 / 4 - K := hyperbolicFreq_sq hK
  let r : ℝ := (α / β + ν / 2) / ω
  have hdiv : |r| < 1 := by
    dsimp [r]; rw [abs_div, abs_of_pos hω]; exact (div_lt_one hω).2 hu
  have hmem : -r ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (by rwa [abs_neg])
  let R : ℝ := √(1 - r ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hdiv))
  let φ₀ := Real.artanh (-r)
  have hc₀ : Real.cosh φ₀ = R⁻¹ := by
    rw [Real.cosh_artanh hmem, one_div]; simp [R]
  have hs₀ : Real.sinh φ₀ = -r * R⁻¹ := by
    rw [Real.sinh_artanh hmem, div_eq_mul_inv]; simp [R]
  have hφ_add : hyperbolicAngle K ν (α / β) θ = ω * θ + φ₀ := by
    rw [hyperbolicAngle_apply]
  have hcosh_add : Real.cosh (hyperbolicAngle K ν (α / β) θ) =
      (Real.cosh (ω * θ) - r * Real.sinh (ω * θ)) / R := by
    rw [hφ_add, Real.cosh_add, hc₀, hs₀]; ring
  have hsinh_add : Real.sinh (hyperbolicAngle K ν (α / β) θ) =
      (Real.sinh (ω * θ) - r * Real.cosh (ω * θ)) / R := by
    rw [hφ_add, Real.sinh_add, hc₀, hs₀]; ring
  have hexp : Real.exp (ν * θ / 2) * Real.exp (-(ν * θ / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hcosh_ne : Real.cosh (hyperbolicAngle K ν (α / β) θ) ≠ 0 := (Real.cosh_pos _).ne'
  rw [hyperbolicU_apply, hyperbolicLambda_eq_div_cosh, hyperbolicF_apply,
    Real.tanh_eq_sinh_div_cosh]
  change -(ν / 2) - ω * (Real.sinh (hyperbolicAngle K ν (α / β) θ) /
      Real.cosh (hyperbolicAngle K ν (α / β) θ)) +
      (1 - α) / β * Real.exp (ν * θ / 2) /
        (Real.cosh (hyperbolicAngle K ν (α / β) θ) * R) =
    Real.exp (ν * θ / 2) / (β * Real.cosh (hyperbolicAngle K ν (α / β) θ) * R) *
      (1 - α + ((ν * α + 2 * K * β) / (2 * ω) * Real.sinh (ω * θ) + α * Real.cosh (ω * θ)) *
        Real.exp (-(ν * θ / 2)))
  field_simp [hβ, hcosh_ne, hR_pos.ne', hω.ne']
  rw [hcosh_add, hsinh_add]
  dsimp only [r]
  field_simp [hβ, hR_pos.ne', hω.ne']
  linear_combination
    (-2 * ν * α * Real.sinh (ω * θ) - 4 * ω * α * Real.cosh (ω * θ) -
      4 * β * K * Real.sinh (ω * θ)) * hexp + (-4 * β * Real.sinh (ω * θ)) * hω2

/-! ### Refutation of the printed hyperbolic formulas (lines 481–488 and 504) -/

/-- Printed hyperbolic phase angle from line 487 (`+\mathrm{artanh}`). -/
def hyperbolicAnglePrinted (K ν u₀ θ : ℝ) : ℝ :=
  hyperbolicFreq K ν * θ + Real.artanh ((u₀ + ν / 2) / hyperbolicFreq K ν)

/-- Printed hyperbolic $\psi_\pm$ expression from lines 481–488. -/
def hyperbolicPsiPrinted (K ν α β θ : ℝ) : ℝ :=
  -(ν / 2) + hyperbolicFreq K ν * Real.tanh (hyperbolicAnglePrinted K ν (α / β) θ) +
    Real.exp (ν * θ / 2) * (((1 - α) / β) *
      √(1 + Real.tanh (hyperbolicAnglePrinted K ν (α / β) θ) ^ 2) /
      √(((α / β + ν / 2) / hyperbolicFreq K ν) ^ 2 + 1))

/-- Printed $F_+$-factored $\psi_+$ RHS from line 504 (omitting $\beta\cosh\varphi_+$ and carrying
`+ 1` instead of `1 - ...`). -/
def hyperbolicPsiPlusPrintedFactor (K ν α β θ : ℝ) : ℝ :=
  Real.exp (ν * θ / 2) / √(((α / β + ν / 2) / hyperbolicFreq K ν) ^ 2 + 1) *
    hyperbolicF K ν α β θ

/-- Refutation of the printed hyperbolic formulas (lines 481–488 and 504):
1. Even inside the valid domain `|u₀ + ν/2| < \widetilde{K}`, the printed `u`-branch solves the
   negated Riccati ODE `-(u^2 + ν u + K)` rather than `u^2 + ν u + K`;
2. At $\theta = 0$, `hyperbolicPsiPrinted` matches $u_0 + \lambda_0 = -4$ only by cancellation of
   errors, whereas their $\theta$-derivatives at $0$ disagree ($-4/3 \ne -3$), so there exists
   $\theta > 0$ where `hyperbolicPsiPrinted 1 3 (1/2) (-1/4) θ ≠ hyperbolicU ... θ +`
   `hyperbolicLambda ... θ`, and at $\theta = 0$ it differs from `hyperbolicPsiPlusPrintedFactor`;
3. For Quadrant IV initial data ($\alpha/\beta > 0$, e.g. $K = 1, \nu = 3, \alpha = -1,$
   $\beta = -1$), the argument $(u_0 + \nu/2)/\widetilde{K}$ exceeds $1$, outside the domain
   `(-1, 1)` of `Real.artanh`. -/
theorem not_ode_and_not_eq_hyperbolicPsiPrinted :
    (let uLit : ℝ → ℝ := fun θ ↦ -(3 / 2) + hyperbolicFreq 1 3 *
        Real.tanh (hyperbolicAnglePrinted 1 3 (-2) θ);
      deriv uLit 0 ≠ uLit 0 ^ 2 + 3 * uLit 0 + 1) ∧
    (∃ θ > 0, hyperbolicPsiPrinted 1 3 (1 / 2) (-1 / 4) θ ≠
      hyperbolicU 1 3 (-2) θ + hyperbolicLambda 1 3 (1 / 2) (-1 / 4) θ) ∧
    hyperbolicPsiPrinted 1 3 (1 / 2) (-1 / 4) 0 ≠
      hyperbolicPsiPlusPrintedFactor 1 3 (1 / 2) (-1 / 4) 0 ∧
    (1 : ℝ) < (1 + 3 / 2) / hyperbolicFreq 1 3 := by
  have hK : (1 : ℝ) < 3 ^ 2 / 4 := by norm_num
  have hω : hyperbolicFreq 1 3 = √(5 / 4) := by rw [hyperbolicFreq_apply]; norm_num
  have hω_pos : 0 < hyperbolicFreq 1 3 := hyperbolicFreq_pos hK
  have hω_sq : hyperbolicFreq 1 3 ^ 2 = 5 / 4 := by rw [hyperbolicFreq_sq hK]; norm_num
  have hω_gt : 1 / 2 < hyperbolicFreq 1 3 := by
    rw [hω]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu_mem' : ((-2 : ℝ) + 3 / 2) / hyperbolicFreq 1 3 ∈ Ioo (-1 : ℝ) 1 := by
    have h1 : |((-2 : ℝ) + 3 / 2) / hyperbolicFreq 1 3| < 1 := by
      have : (-2 : ℝ) + 3 / 2 = -(1 / 2) := by ring
      rw [this, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos hω_pos, div_lt_one hω_pos]
      exact hω_gt
    exact abs_lt.1 h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro uLit
    have hφ : HasDerivAt (fun θ ↦ hyperbolicAnglePrinted 1 3 (-2) θ) (hyperbolicFreq 1 3) 0 := by
      simpa [hyperbolicAnglePrinted] using
        ((hasDerivAt_id (0 : ℝ)).const_mul (hyperbolicFreq 1 3)).add_const
          (Real.artanh (((-2 : ℝ) + 3 / 2) / hyperbolicFreq 1 3))
    have ht := (Real.hasDerivAt_tanh (hyperbolicAnglePrinted 1 3 (-2) 0)).comp 0 hφ
    have hd : HasDerivAt uLit (hyperbolicFreq 1 3 *
        (1 / Real.cosh (hyperbolicAnglePrinted 1 3 (-2) 0) ^ 2 * hyperbolicFreq 1 3)) 0 :=
      (ht.const_mul (hyperbolicFreq 1 3)).const_add (-(3 / 2))
    have hval0 : uLit 0 = -2 := by
      dsimp [uLit]; rw [hyperbolicAnglePrinted, mul_zero, zero_add, Real.tanh_artanh hu_mem']
      field_simp [hω_pos.ne']; ring
    have hsech : 1 / Real.cosh (hyperbolicAnglePrinted 1 3 (-2) 0) ^ 2 =
        1 - Real.tanh (hyperbolicAnglePrinted 1 3 (-2) 0) ^ 2 :=
      (Real.one_sub_tanh_sq _).symm
    rw [hd.deriv, hsech, hval0, hyperbolicAnglePrinted, mul_zero, zero_add,
      Real.tanh_artanh hu_mem']
    field_simp [hω_pos.ne']
    intro heq
    have : 5 / 4 = hyperbolicFreq 1 3 ^ 2 := hω_sq.symm
    nlinarith
  · let r := (-(1 / 2 : ℝ)) / hyperbolicFreq 1 3
    have hdiv' : (1 / 2 : ℝ) / (-1 / 4 : ℝ) = -2 := by norm_num
    have hdiv : (-2 : ℝ) + 3 / 2 = -(1 / 2) := by norm_num
    have hr_sq : r ^ 2 = 1 / 5 := by
      dsimp [r]; rw [div_pow, hω_sq]; norm_num
    have hφ : HasDerivAt (hyperbolicAnglePrinted 1 3 (-2)) (hyperbolicFreq 1 3) 0 := by
      have hlin : HasDerivAt (fun θ ↦ hyperbolicFreq 1 3 * θ +
          Real.artanh (((-2 : ℝ) + 3 / 2) / hyperbolicFreq 1 3)) (hyperbolicFreq 1 3) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (hyperbolicFreq 1 3)).add_const
          (Real.artanh (((-2 : ℝ) + 3 / 2) / hyperbolicFreq 1 3))
      exact hlin.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    have hφ0 : hyperbolicAnglePrinted 1 3 (-2) 0 = Real.artanh r := by
      rw [hyperbolicAnglePrinted, mul_zero, zero_add, hdiv]
    have htanh0 : Real.tanh (hyperbolicAnglePrinted 1 3 (-2) 0) = r := by
      rw [hφ0]; dsimp [r]; rw [← hdiv]; exact Real.tanh_artanh hu_mem'
    have htanh_d : HasDerivAt (fun θ ↦ Real.tanh (hyperbolicAnglePrinted 1 3 (-2) θ))
        ((1 - r ^ 2) * hyperbolicFreq 1 3) 0 := by
      have ht := (Real.hasDerivAt_tanh (hyperbolicAnglePrinted 1 3 (-2) 0)).comp 0 hφ
      rw [← Real.one_sub_tanh_sq, htanh0] at ht
      exact ht
    have huLit_d : HasDerivAt (fun θ ↦ -(3 / 2) + hyperbolicFreq 1 3 *
        Real.tanh (hyperbolicAnglePrinted 1 3 (-2) θ)) (1 : ℝ) 0 := by
      refine ((htanh_d.const_mul (hyperbolicFreq 1 3)).const_add (-(3 / 2))).congr_deriv ?_
      rw [hr_sq]; linear_combination 4 / 5 * hω_sq
    have hrad_pos : 1 + r ^ 2 ≠ 0 := by positivity
    have hrad_d : HasDerivAt (fun θ ↦ √(1 + Real.tanh (hyperbolicAnglePrinted 1 3 (-2) θ) ^ 2))
        (-(2 / 5) / √(1 + r ^ 2)) 0 := by
      have h_in : HasDerivAt (fun θ ↦ 1 + Real.tanh (hyperbolicAnglePrinted 1 3 (-2) θ) ^ 2)
          (2 * r * ((1 - r ^ 2) * hyperbolicFreq 1 3)) 0 := by
        convert ((htanh_d.pow 2).const_add 1) using 1
        rw [htanh0]; norm_num
      have hrt := h_in.sqrt (by positivity)
      rw [htanh0] at hrt
      refine hrt.congr_deriv ?_
      have hro : r * hyperbolicFreq 1 3 = -(1 / 2) := by dsimp [r]; field_simp [hω_pos.ne']
      rw [hr_sq]
      calc 2 * r * ((1 - 1 / 5) * hyperbolicFreq 1 3) / (2 * √(1 + 1 / 5))
          = (r * hyperbolicFreq 1 3) * (4 / 5) / √(1 + 1 / 5) := by ring
        _ = -(2 / 5) / √(1 + 1 / 5) := by rw [hro]; norm_num
    have hexp_d : HasDerivAt (fun θ ↦ Real.exp ((3 : ℝ) * θ / 2)) (3 / 2) 0 := by
      have hlin : HasDerivAt (fun θ ↦ (3 : ℝ) * θ / 2) (3 / 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (3 : ℝ)).div_const 2
      simpa using hlin.exp
    let c0 := ((1 - (1 / 2 : ℝ)) / (-1 / 4 : ℝ)) / √(1 + r ^ 2)
    have hpsi_d : HasDerivAt (hyperbolicPsiPrinted 1 3 (1 / 2) (-1 / 4)) (-(4 / 3) : ℝ) 0 := by
      have hlam_d : HasDerivAt (fun θ ↦ Real.exp ((3 : ℝ) * θ / 2) * (c0 *
          √(1 + Real.tanh (hyperbolicAnglePrinted 1 3 (-2) θ) ^ 2)))
          ((3 / 2) * (c0 * √(1 + r ^ 2)) + 1 * (c0 * (-(2 / 5) / √(1 + r ^ 2)))) 0 := by
        convert (hexp_d.mul (hrad_d.const_mul c0)) using 1
        simp [htanh0]
      have htot : HasDerivAt (hyperbolicPsiPrinted 1 3 (1 / 2) (-1 / 4))
          (1 + (3 / 2 * (c0 * √(1 + r ^ 2)) + 1 * (c0 * (-(2 / 5) / √(1 + r ^ 2))))) 0 :=
        HasDerivAt.congr_of_eventuallyEq (huLit_d.add hlam_d) (.of_forall fun θ ↦ by
          dsimp only [Pi.add_apply, hyperbolicPsiPrinted, c0, r]
          rw [hdiv', hdiv, show (((-(1 / 2 : ℝ)) / hyperbolicFreq 1 3) ^ 2 + 1) =
            1 + ((-(1 / 2 : ℝ)) / hyperbolicFreq 1 3) ^ 2 by ring]
          ring)
      refine htot.congr_deriv ?_
      have hc0_eq : c0 * √(1 + r ^ 2) = -2 := by
        dsimp [c0]; rw [div_mul_cancel₀ _ (by positivity)]; norm_num
      have hc0_div : c0 * (-(2 / 5) / √(1 + r ^ 2)) = 2 / 3 := by
        have hsq : √(1 + r ^ 2) ^ 2 = 6 / 5 := by rw [Real.sq_sqrt (by positivity), hr_sq]; norm_num
        calc c0 * (-(2 / 5) / √(1 + r ^ 2))
            = -2 * -(2 / 5) / √(1 + r ^ 2) ^ 2 := by dsimp [c0]; ring
          _ = 2 / 3 := by rw [hsq]; norm_num
      rw [hc0_eq, hc0_div]; norm_num
    have hu_lt : |(-2 : ℝ) + 3 / 2| < hyperbolicFreq 1 3 := by
      rw [hdiv, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact hω_gt
    have hu0 := hyperbolicU_zero hK hu_lt
    have hl0 := hyperbolicLambda_zero hK (by rwa [hdiv'])
    have htrue_d : HasDerivAt (fun θ ↦ hyperbolicU 1 3 (-2) θ +
        hyperbolicLambda 1 3 (1 / 2) (-1 / 4) θ) (-3 : ℝ) 0 := by
      have hu_d := hasDerivAt_hyperbolicU hK (-2) 0
      have hl_d := hasDerivAt_hyperbolicLambda hK (1 / 2) (-1 / 4) 0
      rw [hu0] at hu_d
      rw [hdiv', hu0, hl0] at hl_d
      exact ((hu_d.add hl_d).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv
        (by norm_num)
    have h0_eq : hyperbolicPsiPrinted 1 3 (1 / 2) (-1 / 4) 0 =
        hyperbolicU 1 3 (-2) 0 + hyperbolicLambda 1 3 (1 / 2) (-1 / 4) 0 := by
      rw [hyperbolicPsiPrinted, hdiv', hyperbolicAnglePrinted, mul_zero, zero_add,
        Real.tanh_artanh hu_mem', hu0, hl0, hdiv]
      simp only [mul_zero, zero_div, Real.exp_zero, one_mul]
      have hc1 : -((3 : ℝ) / 2) + hyperbolicFreq 1 3 * (-(1 / 2) / hyperbolicFreq 1 3) = -2 := by
        field_simp [hω_pos.ne']; ring
      have heq_rt : √(1 + (-(1 / 2) / hyperbolicFreq 1 3) ^ 2) =
          √((-(1 / 2) / hyperbolicFreq 1 3) ^ 2 + 1) := by ring_nf
      have hpos2 : 0 < √((-(1 / 2) / hyperbolicFreq 1 3) ^ 2 + 1) := by positivity
      rw [hc1, show (1 - (1 / 2 : ℝ)) / (-1 / 4 : ℝ) = -2 by norm_num, heq_rt,
        show (-2 : ℝ) * √((-(1 / 2) / hyperbolicFreq 1 3) ^ 2 + 1) /
          √((-(1 / 2) / hyperbolicFreq 1 3) ^ 2 + 1) = -2 by rw [mul_div_cancel_right₀ _ hpos2.ne']]
    by_contra hfor
    push Not at hfor
    have heq_on : (hyperbolicPsiPrinted 1 3 (1 / 2) (-1 / 4)) =ᶠ[𝓝[>] 0]
        (fun θ ↦ hyperbolicU 1 3 (-2) θ + hyperbolicLambda 1 3 (1 / 2) (-1 / 4) θ) :=
      eventually_nhdsWithin_of_forall fun θ hθ ↦ hfor θ hθ
    have h1 := (htrue_d.hasDerivWithinAt.congr_of_eventuallyEq heq_on h0_eq).derivWithin
      (uniqueDiffWithinAt_Ioi 0)
    have h2 := hpsi_d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)
    linarith
  · have hdiv' : (1 / 2 : ℝ) / (-1 / 4 : ℝ) = -2 := by norm_num
    have hdiv : (-2 : ℝ) + 3 / 2 = -(1 / 2) := by norm_num
    rw [hyperbolicPsiPrinted, hyperbolicPsiPlusPrintedFactor, hdiv', hyperbolicAnglePrinted,
      mul_zero, zero_add, Real.tanh_artanh hu_mem', hdiv, hyperbolicF_apply]
    simp only [mul_zero, zero_div, Real.exp_zero, one_mul, mul_one, Real.sinh_zero, Real.cosh_zero,
      neg_zero, zero_add, sub_add_cancel]
    have hc1 : -((3 : ℝ) / 2) + hyperbolicFreq 1 3 * (-(1 / 2) / hyperbolicFreq 1 3) = -2 := by
      field_simp [hω_pos.ne']; ring
    rw [hc1]
    have hpos2 : 0 < √((-(1 / 2) / hyperbolicFreq 1 3) ^ 2 + 1) := by positivity
    have heq_rt : √(1 + (-(1 / 2) / hyperbolicFreq 1 3) ^ 2) =
        √((-(1 / 2) / hyperbolicFreq 1 3) ^ 2 + 1) := by ring_nf
    rw [heq_rt, show ((1 - (1 / 2 : ℝ)) / (-1 / 4 : ℝ) *
        √((-(1 / 2) / hyperbolicFreq 1 3) ^ 2 + 1) /
        √((-(1 / 2) / hyperbolicFreq 1 3) ^ 2 + 1)) = -2 by
      rw [mul_div_cancel_right₀ _ hpos2.ne']; norm_num]
    have hlt : 1 / √((-(1 / 2) / hyperbolicFreq 1 3) ^ 2 + 1) > 0 := by positivity
    linarith
  · rw [one_lt_div hω_pos, hω]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

/-! ### Repaired hyperbolic cross-bounds (`\eqref{theta_pm}` for $\nu > 2$) -/

/-- **Repaired hyperbolic cross-bound (`\eqref{theta_pm}` for $\nu > 2$):** when $\nu > 2$,
$\beta = P_0'(\rho_0) < 0$, $1 - \alpha = 1 - E_0'(\rho_0) > 0$, $|u_0 + \nu/2| < \widetilde{K}_+$
(so $u_\pm, \lambda_\pm$ are globally smooth without finite-time singularities), and $J > 0$,
$Q_c < 0$ on $[0, T]$, the true two-sided comparison is the cross-bound
$u_{\mathrm{hyp},-}(\theta) + \lambda_{\mathrm{hyp},+}(\theta) \le Q_c(\rho_0, \theta)^{-1} \le
u_{\mathrm{hyp},+}(\theta) + \lambda_{\mathrm{hyp},-}(\theta)$. -/
theorem repaired_hyperbolic_theta_pm_bounds {ν : ℝ} (hν : 2 < ν) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ : ℝ)
    (hβ : deriv P₀ ρ₀ < 0) (h1α : 0 < 1 - deriv E₀ ρ₀)
    (hu : |deriv E₀ ρ₀ / deriv P₀ ρ₀ + ν / 2| < hyperbolicFreq 1 ν)
    {T : ℝ} (hT0 : 0 ≤ T)
    (hQ_neg : ∀ θ ∈ Icc 0 T, 0 < charJacobian ν P₀ E₀ ρ₀ θ ∧ charQ ν P₀ E₀ ρ₀ θ < 0) :
    ∀ θ ∈ Icc 0 T,
      let Km := curvatureLower (P₀ ρ₀) (E₀ ρ₀)
      let α := deriv E₀ ρ₀
      let β := deriv P₀ ρ₀
      let u₀ := α / β
      hyperbolicU Km ν u₀ θ ≤ charU ν P₀ E₀ ρ₀ θ ∧
      charU ν P₀ E₀ ρ₀ θ ≤ hyperbolicU 1 ν u₀ θ ∧
      hyperbolicLambda 1 ν α β θ ≤ charLambda ν P₀ E₀ ρ₀ θ ∧
      charLambda ν P₀ E₀ ρ₀ θ ≤ hyperbolicLambda Km ν α β θ ∧
      hyperbolicU Km ν u₀ θ + hyperbolicLambda 1 ν α β θ ≤ (charQ ν P₀ E₀ ρ₀ θ)⁻¹ ∧
      (charQ ν P₀ E₀ ρ₀ θ)⁻¹ ≤ hyperbolicU 1 ν u₀ θ + hyperbolicLambda Km ν α β θ := by
  intro θ hθ Km α β u₀
  have h1_lt : (1 : ℝ) < ν ^ 2 / 4 := by nlinarith
  have hKm_lt : Km < ν ^ 2 / 4 := (curvatureLower_le_one _ _).trans_lt h1_lt
  have hω_le : hyperbolicFreq 1 ν ≤ hyperbolicFreq Km ν :=
    Real.sqrt_le_sqrt (sub_le_sub_left (curvatureLower_le_one _ _) _)
  have huKm : |u₀ + ν / 2| < hyperbolicFreq Km ν := hu.trans_le hω_le
  have hu_cont : ContinuousOn (charU ν P₀ E₀ ρ₀) (Icc 0 T) := fun s hs ↦
    (hasDerivAt_charU hP₀ hE₀ ρ₀ s (hQ_neg s hs).1.ne'
      (hQ_neg s hs).2.ne).continuousAt.continuousWithinAt
  have huKm_cont : ContinuousOn (hyperbolicU Km ν u₀) (Icc 0 T) := fun s _ ↦
    (hasDerivAt_hyperbolicU hKm_lt u₀ s).continuousAt.continuousWithinAt
  have hu1_cont : ContinuousOn (hyperbolicU 1 ν u₀) (Icc 0 T) := fun s _ ↦
    (hasDerivAt_hyperbolicU h1_lt u₀ s).continuousAt.continuousWithinAt
  have hu0 : charU ν P₀ E₀ ρ₀ 0 = u₀ := by
    rw [charU_apply, charD_zero (hP₀.of_le one_le_two) (hE₀.of_le one_le_two),
      charQ_zero (hP₀.of_le one_le_two) (hE₀.of_le one_le_two)]
  have hu_lo : ∀ s ∈ Icc 0 T, hyperbolicU Km ν u₀ s ≤ charU ν P₀ E₀ ρ₀ s :=
    riccati_le_of_le hT0 huKm_cont hu_cont (fun s _ ↦ hasDerivAt_hyperbolicU hKm_lt u₀ s)
      (fun s hs ↦ hasDerivAt_charU hP₀ hE₀ ρ₀ s (hQ_neg s hs).1.ne' (hQ_neg s hs).2.ne)
      (by rw [hyperbolicU_zero hKm_lt huKm, hu0])
      (fun s hs ↦ curvatureLower_le_relCurvature_char (by linarith) P₀ E₀ ρ₀ hs.1)
  have hu_hi : ∀ s ∈ Icc 0 T, charU ν P₀ E₀ ρ₀ s ≤ hyperbolicU 1 ν u₀ s :=
    riccati_le_of_le hT0 hu_cont hu1_cont
      (fun s hs ↦ hasDerivAt_charU hP₀ hE₀ ρ₀ s (hQ_neg s hs).1.ne' (hQ_neg s hs).2.ne)
      (fun s _ ↦ hasDerivAt_hyperbolicU h1_lt u₀ s)
      (by rw [hyperbolicU_zero h1_lt hu, hu0])
      (fun s _ ↦ relCurvature_char_le_one _ _ _ _ _)
  have hlam0_neg : (1 - α) / β < 0 := div_neg_of_pos_of_neg h1α hβ
  have hlam_neg : ∀ s ∈ Icc 0 T, charLambda ν P₀ E₀ ρ₀ s < 0 := fun s hs ↦ by
    rw [charLambda_apply]
    have hD1 : 0 < 1 - charD ν P₀ E₀ ρ₀ s :=
      sub_pos.2 ((charD_lt_one_iff_of_charJacobian_pos (hP₀.of_le one_le_two)
        (hE₀.of_le one_le_two) (hQ_neg s hs).1).2 h1α)
    exact div_neg_of_pos_of_neg hD1 (hQ_neg s hs).2
  have hlam1_neg : ∀ s ∈ Icc 0 T, hyperbolicLambda 1 ν α β s < 0 := fun s _ ↦ by
    rw [hyperbolicLambda_eq_div_cosh]
    have hR1 : 0 < √(1 - ((α / β + ν / 2) / hyperbolicFreq 1 ν) ^ 2) := by
      have hdiv : |(u₀ + ν / 2) / hyperbolicFreq 1 ν| < 1 := by
        rw [abs_div, abs_of_pos (hyperbolicFreq_pos h1_lt)]
        exact (div_lt_one (hyperbolicFreq_pos h1_lt)).2 hu
      exact Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hdiv))
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlam0_neg (Real.exp_pos _))
      (mul_pos (Real.cosh_pos _) hR1)
  have hlamKm_neg : ∀ s ∈ Icc 0 T, hyperbolicLambda Km ν α β s < 0 := fun s _ ↦ by
    rw [hyperbolicLambda_eq_div_cosh]
    have hRKm : 0 < √(1 - ((α / β + ν / 2) / hyperbolicFreq Km ν) ^ 2) := by
      have hdiv : |(u₀ + ν / 2) / hyperbolicFreq Km ν| < 1 := by
        rw [abs_div, abs_of_pos (hyperbolicFreq_pos hKm_lt)]
        exact (div_lt_one (hyperbolicFreq_pos hKm_lt)).2 huKm
      exact Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hdiv))
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlam0_neg (Real.exp_pos _))
      (mul_pos (Real.cosh_pos _) hRKm)
  have hlam0 : charLambda ν P₀ E₀ ρ₀ 0 = (1 - α) / β := by
    rw [charLambda_apply, charD_zero (hP₀.of_le one_le_two) (hE₀.of_le one_le_two),
      charQ_zero (hP₀.of_le one_le_two) (hE₀.of_le one_le_two)]
  have hlam_lo : ∀ s ∈ Icc 0 T, hyperbolicLambda 1 ν α β s ≤ charLambda ν P₀ E₀ ρ₀ s :=
    lambda_le_of_u_le hT0 hlam_neg hlam1_neg
      (fun s hs ↦ hasDerivAt_charLambda hP₀ hE₀ ρ₀ s (hQ_neg s hs).1.ne' (hQ_neg s hs).2.ne)
      (fun s _ ↦ hasDerivAt_hyperbolicLambda h1_lt α β s)
      (by rw [hlam0, hyperbolicLambda_zero h1_lt hu]) hu_hi
  have hlam_hi : ∀ s ∈ Icc 0 T, charLambda ν P₀ E₀ ρ₀ s ≤ hyperbolicLambda Km ν α β s :=
    lambda_le_of_u_le hT0 hlamKm_neg hlam_neg
      (fun s _ ↦ hasDerivAt_hyperbolicLambda hKm_lt α β s)
      (fun s hs ↦ hasDerivAt_charLambda hP₀ hE₀ ρ₀ s (hQ_neg s hs).1.ne' (hQ_neg s hs).2.ne)
      (by rw [hlam0, hyperbolicLambda_zero hKm_lt huKm]) hu_lo
  have hinv := (charLambda_add_charU_eq_inv_charQ (hQ_neg θ hθ).2.ne).symm
  exact ⟨hu_lo θ hθ, hu_hi θ hθ, hlam_lo θ hθ, hlam_hi θ hθ,
    by linarith [hu_lo θ hθ, hlam_lo θ hθ], by linarith [hu_hi θ hθ, hlam_hi θ hθ]⟩

end Papers.arxiv_2103_11685

end

end
