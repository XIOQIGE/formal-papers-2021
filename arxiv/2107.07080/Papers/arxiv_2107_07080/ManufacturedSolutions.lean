module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Leng, Xiaochuan Tian, Leszek Demkowicz,
   Hector Gomez, John T. Foster, "A Petrov-Galerkin method for nonlocal convection-dominated
   diffusion problems", arXiv:2107.07080v1, https://arxiv.org/abs/2107.07080v1, DOI:
   https://doi.org/10.1016/j.jcp.2021.110919. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalEnergy.Kernels
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Nonlocal Operators and Manufactured Benchmark Solutions

This module formalizes the one-dimensional horizon-scaled constant diffusion and convection
kernels, the corresponding one-dimensional nonlocal diffusion and gradient operators, and the
exact manufactured solutions used to study nonlocal convergence, local-limit consistency, and
boundary-layer resolution for nonlocal convection-dominated diffusion equations under standard
Lean axioms:

* Explicit horizon-scaled formulas for `NonlocalPDE.constDiffKernel1D` and
  `NonlocalPDE.constConvKernel1D` on `ℝ` (including exterior vanishing
  `nonlocalDiffKernelScaled_constDiffKernel1D_of_gt` and
  `nonlocalConvKernelScaled_constConvKernel1D_of_gt`), together with interval-integral
  representations of the one-dimensional nonlocal diffusion and convection operators
  `nonlocalDiffOp1D` and `nonlocalConvOp1D`.
* Exact evaluation of the nonlocal diffusion and convection operators on the smooth quintic
  polynomial solution `smoothPolySol` ($u(x) = x^5$), yielding the closed-form nonlocal forcing
  `smoothPolyForcing`.
* Exact classical differential equation identity for the local-limit forcing `localProblemForcing`
  ($f_0(x) = -20\varepsilon x^3 + 5x^4$), exact quadratic residual factorization in the horizon
  $\delta$, and convergence of the nonlocal operator to the local limit as $\delta \to 0^+$.
* Exact boundary values, homogeneous classical convection-diffusion equation, and closed-form
  nonlocal diffusion, convection, and combined forcing identities for the exponential sharp
  gradient transition solution `sharpGradSol`.
-/

public section

namespace Papers.arxiv_2107_07080

open MeasureTheory Set Filter Topology

/-! ### Horizon-scaled constant nonlocal kernels in one dimension -/

/-- For positive horizon `δ` and `|s| ≤ δ`, the one-dimensional scaled constant diffusion kernel
evaluates to `3 / (2 * δ ^ 3)`. -/
theorem nonlocalDiffKernelScaled_constDiffKernel1D_of_le {δ s : ℝ} (hδ : 0 < δ) (hs : |s| ≤ δ) :
    NonlocalPDE.nonlocalDiffKernelScaled ℝ NonlocalPDE.constDiffKernel1D δ |s| =
      3 / (2 * δ ^ 3) := by
  rw [NonlocalPDE.nonlocalDiffKernelScaled_apply_of_le ℝ NonlocalPDE.constDiffKernel1D hδ hs,
    CommSemiring.finrank_self ℝ]
  have hdiv_nonneg : 0 ≤ |s| / δ := div_nonneg (abs_nonneg s) hδ.le
  have hdiv_le : |(|s| / δ)| ≤ 1 := by
    rw [abs_of_nonneg hdiv_nonneg]
    exact (div_le_one hδ).mpr hs
  rw [NonlocalPDE.constDiffKernel1D_apply_of_le hdiv_le]
  ring

/-- Outside the closed ball `|s| ≤ δ`, the one-dimensional scaled constant diffusion kernel
vanishes. -/
theorem nonlocalDiffKernelScaled_constDiffKernel1D_of_gt {δ s : ℝ} (hs : δ < |s|) :
    NonlocalPDE.nonlocalDiffKernelScaled ℝ NonlocalPDE.constDiffKernel1D δ |s| = 0 :=
  NonlocalPDE.nonlocalDiffKernelScaled_apply_of_gt ℝ NonlocalPDE.constDiffKernel1D hs

/-- Explicit piecewise formula for the one-dimensional horizon-scaled constant diffusion kernel
when `0 < δ`. -/
theorem nonlocalDiffKernelScaled_constDiffKernel1D {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    NonlocalPDE.nonlocalDiffKernelScaled ℝ NonlocalPDE.constDiffKernel1D δ |s| =
      if |s| ≤ δ then 3 / (2 * δ ^ 3) else 0 := by
  split_ifs with hs
  · exact nonlocalDiffKernelScaled_constDiffKernel1D_of_le hδ hs
  · exact nonlocalDiffKernelScaled_constDiffKernel1D_of_gt (lt_of_not_ge hs)

/-- For positive horizon `δ` and `|s| ≤ δ`, the one-dimensional scaled constant convection kernel
evaluates to `(3 / (2 * δ ^ 3)) * |s|`. -/
theorem nonlocalConvKernelScaled_constConvKernel1D_of_le {δ s : ℝ} (hδ : 0 < δ) (hs : |s| ≤ δ) :
    NonlocalPDE.nonlocalConvKernelScaled ℝ NonlocalPDE.constConvKernel1D δ |s| =
      (3 / (2 * δ ^ 3)) * |s| := by
  rw [NonlocalPDE.nonlocalConvKernelScaled_apply_of_le ℝ NonlocalPDE.constConvKernel1D hδ hs,
    CommSemiring.finrank_self ℝ]
  have hdiv_nonneg : 0 ≤ |s| / δ := div_nonneg (abs_nonneg s) hδ.le
  have hdiv_le : |(|s| / δ)| ≤ 1 := by
    rw [abs_of_nonneg hdiv_nonneg]
    exact (div_le_one hδ).mpr hs
  rw [NonlocalPDE.constConvKernel1D_apply_of_le hdiv_le, abs_of_nonneg hdiv_nonneg]
  ring

/-- Outside the closed ball `|s| ≤ δ`, the one-dimensional scaled constant convection kernel
vanishes. -/
theorem nonlocalConvKernelScaled_constConvKernel1D_of_gt {δ s : ℝ} (hs : δ < |s|) :
    NonlocalPDE.nonlocalConvKernelScaled ℝ NonlocalPDE.constConvKernel1D δ |s| = 0 :=
  NonlocalPDE.nonlocalConvKernelScaled_apply_of_gt ℝ NonlocalPDE.constConvKernel1D hs

/-- Explicit piecewise formula for the one-dimensional horizon-scaled constant convection kernel
when `0 < δ`. -/
theorem nonlocalConvKernelScaled_constConvKernel1D {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    NonlocalPDE.nonlocalConvKernelScaled ℝ NonlocalPDE.constConvKernel1D δ |s| =
      if |s| ≤ δ then (3 / (2 * δ ^ 3)) * |s| else 0 := by
  split_ifs with hs
  · exact nonlocalConvKernelScaled_constConvKernel1D_of_le hδ hs
  · exact nonlocalConvKernelScaled_constConvKernel1D_of_gt (lt_of_not_ge hs)

/-- Unscaled compatibility relation between `constConvKernel1D` and `constDiffKernel1D` with
full-ball influence ratio `η = 1`. -/
theorem constConvKernel1D_eq_mul_constDiffKernel1D (s : ℝ) :
    NonlocalPDE.constConvKernel1D |s| = |s| * NonlocalPDE.constDiffKernel1D |s| := by
  by_cases hs : |s| ≤ 1
  · have h_abs : |(|s|)| ≤ 1 := by simpa only [abs_abs] using hs
    rw [NonlocalPDE.constConvKernel1D_apply_of_le h_abs,
      NonlocalPDE.constDiffKernel1D_apply_of_le h_abs, abs_abs]
    ring
  · have h_gt : 1 < |(|s|)| := by simpa only [abs_abs] using lt_of_not_ge hs
    rw [NonlocalPDE.constConvKernel1D_apply_of_gt h_gt,
      NonlocalPDE.constDiffKernel1D_apply_of_gt h_gt, mul_zero]

/-- Compatibility relation between the one-dimensional scaled constant convection and diffusion
kernels with full-ball influence ratio `η = 1`. -/
theorem nonlocalConvKernelScaled_constConvKernel1D_eq_mul_diff {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    NonlocalPDE.nonlocalConvKernelScaled ℝ NonlocalPDE.constConvKernel1D δ |s| =
      |s| * NonlocalPDE.nonlocalDiffKernelScaled ℝ NonlocalPDE.constDiffKernel1D δ |s| := by
  rw [nonlocalConvKernelScaled_constConvKernel1D hδ,
    nonlocalDiffKernelScaled_constDiffKernel1D hδ]
  split_ifs <;> ring

/-! ### One-dimensional nonlocal diffusion and gradient operators -/

/-- One-dimensional nonlocal diffusion operator associated with the scaled constant diffusion
kernel over the Euclidean ball `Metric.ball x δ`. -/
noncomputable def nonlocalDiffOp1D (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * ∫ y in Metric.ball x δ,
    NonlocalPDE.nonlocalDiffKernelScaled ℝ NonlocalPDE.constDiffKernel1D δ ‖y - x‖ * (u y - u x)

/-- Unapplied definitional equation for `nonlocalDiffOp1D`. -/
theorem nonlocalDiffOp1D_def (δ : ℝ) (u : ℝ → ℝ) :
    nonlocalDiffOp1D δ u = fun x ↦
      2 * ∫ y in Metric.ball x δ,
        NonlocalPDE.nonlocalDiffKernelScaled ℝ NonlocalPDE.constDiffKernel1D δ ‖y - x‖ *
          (u y - u x) := by
  rfl

/-- Pointwise evaluation formula for `nonlocalDiffOp1D`. -/
@[simp, grind =]
theorem nonlocalDiffOp1D_apply (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalDiffOp1D δ u x =
      2 * ∫ y in Metric.ball x δ,
        NonlocalPDE.nonlocalDiffKernelScaled ℝ NonlocalPDE.constDiffKernel1D δ ‖y - x‖ *
          (u y - u x) := by
  rfl

/-- One-dimensional nonlocal convection (gradient) operator associated with unit advection and the
scaled constant convection kernel over the full Euclidean ball `Metric.ball x δ`. -/
noncomputable def nonlocalConvOp1D (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Metric.ball x δ,
    (NonlocalPDE.nonlocalConvKernelScaled ℝ NonlocalPDE.constConvKernel1D δ ‖y - x‖ *
      (u y - u x)) * (‖y - x‖⁻¹ * (y - x))

/-- Unapplied definitional equation for `nonlocalConvOp1D`. -/
theorem nonlocalConvOp1D_def (δ : ℝ) (u : ℝ → ℝ) :
    nonlocalConvOp1D δ u = fun x ↦
      ∫ y in Metric.ball x δ,
        (NonlocalPDE.nonlocalConvKernelScaled ℝ NonlocalPDE.constConvKernel1D δ ‖y - x‖ *
          (u y - u x)) * (‖y - x‖⁻¹ * (y - x)) := by
  rfl

/-- Pointwise evaluation formula for `nonlocalConvOp1D`. -/
@[simp, grind =]
theorem nonlocalConvOp1D_apply (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalConvOp1D δ u x =
      ∫ y in Metric.ball x δ,
        (NonlocalPDE.nonlocalConvKernelScaled ℝ NonlocalPDE.constConvKernel1D δ ‖y - x‖ *
          (u y - u x)) * (‖y - x‖⁻¹ * (y - x)) := by
  rfl

/-- Centered interval-integral representation of `nonlocalDiffOp1D` for positive horizon `δ`. -/
theorem nonlocalDiffOp1D_eq_intervalIntegral {δ : ℝ} (hδ : 0 < δ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalDiffOp1D δ u x = (3 / δ ^ 3) * ∫ s in (-δ)..δ, (u (x + s) - u x) := by
  rw [nonlocalDiffOp1D_apply]
  have hcongr :
      ∫ y in Metric.ball x δ,
          NonlocalPDE.nonlocalDiffKernelScaled ℝ NonlocalPDE.constDiffKernel1D δ ‖y - x‖ *
            (u y - u x) =
        ∫ y in Metric.ball x δ, (3 / (2 * δ ^ 3)) * (u y - u x) := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    have hy_le : |y - x| ≤ δ := by
      have hy_lt : dist y x < δ := Metric.mem_ball.mp hy
      rw [Real.dist_eq] at hy_lt
      exact hy_lt.le
    rw [Real.norm_eq_abs, nonlocalDiffKernelScaled_constDiffKernel1D_of_le hδ hy_le]
  rw [hcongr, integral_const_mul, Real.ball_eq_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : x - δ ≤ x + δ)]
  have hshift :
      (∫ s in (-δ)..δ, (u (x + s) - u x)) = ∫ y in (x - δ)..(x + δ), (u y - u x) := by
    have hcomp :=
      intervalIntegral.integral_comp_add_right (fun y ↦ u y - u x) x (a := -δ) (b := δ)
    have ha : -δ + x = x - δ := by ring
    have hb : δ + x = x + δ := by ring
    rw [ha, hb] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [add_comm x s]
  rw [← hshift]
  ring

/-- Centered interval-integral representation of `nonlocalConvOp1D` for positive horizon `δ`. -/
theorem nonlocalConvOp1D_eq_intervalIntegral {δ : ℝ} (hδ : 0 < δ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalConvOp1D δ u x = (3 / (2 * δ ^ 3)) * ∫ s in (-δ)..δ, s * (u (x + s) - u x) := by
  rw [nonlocalConvOp1D_apply]
  have hcongr :
      ∫ y in Metric.ball x δ,
          (NonlocalPDE.nonlocalConvKernelScaled ℝ NonlocalPDE.constConvKernel1D δ ‖y - x‖ *
            (u y - u x)) * (‖y - x‖⁻¹ * (y - x)) =
        ∫ y in Metric.ball x δ, (3 / (2 * δ ^ 3)) * ((y - x) * (u y - u x)) := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    have hy_le : |y - x| ≤ δ := by
      have hy_lt : dist y x < δ := Metric.mem_ball.mp hy
      rw [Real.dist_eq] at hy_lt
      exact hy_lt.le
    rw [Real.norm_eq_abs, nonlocalConvKernelScaled_constConvKernel1D_of_le hδ hy_le]
    by_cases hyx : y - x = 0
    · simp [hyx]
    · have habs_ne : |y - x| ≠ 0 := abs_ne_zero.mpr hyx
      calc
        ((3 / (2 * δ ^ 3)) * |y - x| * (u y - u x)) * (|y - x|⁻¹ * (y - x))
            = (3 / (2 * δ ^ 3)) * (|y - x| * |y - x|⁻¹) * ((y - x) * (u y - u x)) := by ring
        _ = (3 / (2 * δ ^ 3)) * ((y - x) * (u y - u x)) := by
            rw [mul_inv_cancel₀ habs_ne, mul_one]
  rw [hcongr, integral_const_mul, Real.ball_eq_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : x - δ ≤ x + δ)]
  have hshift :
      (∫ s in (-δ)..δ, s * (u (x + s) - u x)) =
        ∫ y in (x - δ)..(x + δ), ((y - x) * (u y - u x)) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun y ↦ (y - x) * (u y - u x)) x (a := -δ) (b := δ)
    have ha : -δ + x = x - δ := by ring
    have hb : δ + x = x + δ := by ring
    rw [ha, hb] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [add_comm x s]
  rw [← hshift]

/-! ### Manufactured smooth quintic polynomial solution -/

/-- Manufactured smooth quintic polynomial solution `u(x) = x ^ 5`. -/
def smoothPolySol (x : ℝ) : ℝ := x ^ 5

/-- Unapplied definitional equation for `smoothPolySol`. -/
theorem smoothPolySol_def : smoothPolySol = fun x ↦ x ^ 5 := by rfl

/-- Pointwise evaluation formula for `smoothPolySol`. -/
@[simp, grind =]
theorem smoothPolySol_apply (x : ℝ) : smoothPolySol x = x ^ 5 := by rfl

/-- Exact nonlocal forcing function corresponding to `smoothPolySol` for diffusion coefficient `ε`
and horizon `δ`. -/
noncomputable def smoothPolyForcing (ε δ x : ℝ) : ℝ :=
  -ε * (20 * x ^ 3 + 6 * δ ^ 2 * x) + 5 * x ^ 4 + 6 * δ ^ 2 * x ^ 2 + (3 / 7 : ℝ) * δ ^ 4

/-- Unapplied definitional equation for `smoothPolyForcing`. -/
theorem smoothPolyForcing_def (ε δ : ℝ) :
    smoothPolyForcing ε δ = fun x ↦
      -ε * (20 * x ^ 3 + 6 * δ ^ 2 * x) + 5 * x ^ 4 + 6 * δ ^ 2 * x ^ 2 +
        (3 / 7 : ℝ) * δ ^ 4 := by
  rfl

/-- Pointwise evaluation formula for `smoothPolyForcing`. -/
@[simp, grind =]
theorem smoothPolyForcing_apply (ε δ x : ℝ) :
    smoothPolyForcing ε δ x =
      -ε * (20 * x ^ 3 + 6 * δ ^ 2 * x) + 5 * x ^ 4 + 6 * δ ^ 2 * x ^ 2 +
        (3 / 7 : ℝ) * δ ^ 4 := by
  rfl

/-- Exact evaluation of the one-dimensional nonlocal diffusion operator on `smoothPolySol`. -/
theorem nonlocalDiffOp1D_smoothPolySol {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    nonlocalDiffOp1D δ smoothPolySol x = 20 * x ^ 3 + 6 * δ ^ 2 * x := by
  rw [nonlocalDiffOp1D_eq_intervalIntegral hδ]
  let F : ℝ → ℝ := fun s ↦ (x + s) ^ 6 / 6 - x ^ 5 * s
  have hderiv : ∀ s ∈ uIcc (-δ) δ, HasDerivAt F ((x + s) ^ 5 - x ^ 5) s := by
    intro s _
    have h1 : HasDerivAt (fun t ↦ x + t) 1 s := (hasDerivAt_id s).const_add x
    have h2 : HasDerivAt (fun t ↦ (x + t) ^ 6 / 6) ((6 : ℝ) * (x + s) ^ 5 * 1 / 6) s :=
      (h1.pow 6).div_const 6
    have h3 : HasDerivAt (fun t ↦ x ^ 5 * t) (x ^ 5 * 1) s := (hasDerivAt_id s).const_mul (x ^ 5)
    convert h2.sub h3 using 1
    ring
  have hint : IntervalIntegrable (fun s ↦ (x + s) ^ 5 - x ^ 5) volume (-δ) δ :=
    ( Continuous.sub ((continuous_const.add continuous_id).pow 5) continuous_const
      ).intervalIntegrable (-δ) δ
  have heq :
      (∫ s in (-δ)..δ, (smoothPolySol (x + s) - smoothPolySol x)) = F δ - F (-δ) := by
    simp only [smoothPolySol_apply]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [heq]
  have hδ_ne : δ ≠ 0 := hδ.ne'
  dsimp only [F]
  field_simp [hδ_ne]
  ring

/-- Exact evaluation of the one-dimensional nonlocal convection operator on `smoothPolySol`. -/
theorem nonlocalConvOp1D_smoothPolySol {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    nonlocalConvOp1D δ smoothPolySol x =
      5 * x ^ 4 + 6 * δ ^ 2 * x ^ 2 + (3 / 7 : ℝ) * δ ^ 4 := by
  rw [nonlocalConvOp1D_eq_intervalIntegral hδ]
  let G : ℝ → ℝ := fun s ↦ (x + s) ^ 7 / 7 - x * (x + s) ^ 6 / 6 - x ^ 5 * s ^ 2 / 2
  have hderiv : ∀ s ∈ uIcc (-δ) δ, HasDerivAt G (s * ((x + s) ^ 5 - x ^ 5)) s := by
    intro s _
    have h1 : HasDerivAt (fun t ↦ x + t) 1 s := (hasDerivAt_id s).const_add x
    have h2 : HasDerivAt (fun t ↦ (x + t) ^ 7 / 7) ((7 : ℝ) * (x + s) ^ 6 * 1 / 7) s :=
      (h1.pow 7).div_const 7
    have h3 : HasDerivAt (fun t ↦ x * (x + t) ^ 6 / 6)
        (x * ((6 : ℝ) * (x + s) ^ 5 * 1) / 6) s :=
      ((h1.pow 6).const_mul x).div_const 6
    have h4 : HasDerivAt (fun t ↦ x ^ 5 * t ^ 2 / 2)
        (x ^ 5 * ((2 : ℝ) * s ^ 1 * 1) / 2) s :=
      (((hasDerivAt_id s).pow 2).const_mul (x ^ 5)).div_const 2
    convert (h2.sub h3).sub h4 using 1
    ring
  have hint : IntervalIntegrable (fun s ↦ s * ((x + s) ^ 5 - x ^ 5)) volume (-δ) δ :=
    (continuous_id.mul
      (((continuous_const.add continuous_id).pow 5).sub continuous_const)
      ).intervalIntegrable (-δ) δ
  have heq :
      (∫ s in (-δ)..δ, s * (smoothPolySol (x + s) - smoothPolySol x)) = G δ - G (-δ) := by
    simp only [smoothPolySol_apply]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [heq]
  have hδ_ne : δ ≠ 0 := hδ.ne'
  dsimp only [G]
  field_simp [hδ_ne]
  ring

/-- The manufactured polynomial `smoothPolySol` satisfies the one-dimensional nonlocal
convection-diffusion equation with right-hand side `smoothPolyForcing`. -/
theorem smoothPolySol_solves_nonlocal {δ : ℝ} (hδ : 0 < δ) (ε x : ℝ) :
    -ε * nonlocalDiffOp1D δ smoothPolySol x + nonlocalConvOp1D δ smoothPolySol x =
      smoothPolyForcing ε δ x := by
  rw [nonlocalDiffOp1D_smoothPolySol hδ, nonlocalConvOp1D_smoothPolySol hδ,
    smoothPolyForcing_apply]
  ring

/-- Volumetric collar agreement `smoothPolySol x = x ^ 5` on the nonlocal interaction domain of
`(0, 1)`. -/
theorem smoothPolySol_eq_on_interactionDomain (δ : ℝ) :
    ∀ x ∈ NonlocalPDE.interactionDomain (Ioo (0 : ℝ) 1) δ, smoothPolySol x = x ^ 5 :=
  fun _ _ ↦ by simp

/-- Volumetric collar condition for `smoothPolySol` on the nonlocal interaction domain of
`(0, 1)`, together with the interior nonlocal convection-diffusion equation. -/
theorem smoothPolySol_nonlocalBVP {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) :
    (∀ x ∈ Ioo (0 : ℝ) 1,
      -ε * nonlocalDiffOp1D δ smoothPolySol x + nonlocalConvOp1D δ smoothPolySol x =
        smoothPolyForcing ε δ x) ∧
    (∀ x ∈ NonlocalPDE.interactionDomain (Ioo (0 : ℝ) 1) δ, smoothPolySol x = x ^ 5) :=
  ⟨fun x _ ↦ smoothPolySol_solves_nonlocal hδ ε x, smoothPolySol_eq_on_interactionDomain δ⟩

/-! ### Local limit problem and quadratic horizon consistency -/

/-- Forcing function `f_0(x) = -20 * ε * x ^ 3 + 5 * x ^ 4` for the classical local-limit
convection-diffusion problem associated with `smoothPolySol`. -/
def localProblemForcing (ε x : ℝ) : ℝ := -20 * ε * x ^ 3 + 5 * x ^ 4

/-- Unapplied definitional equation for `localProblemForcing`. -/
theorem localProblemForcing_def (ε : ℝ) :
    localProblemForcing ε = fun x ↦ -20 * ε * x ^ 3 + 5 * x ^ 4 := by rfl

/-- Pointwise evaluation formula for `localProblemForcing`. -/
@[simp, grind =]
theorem localProblemForcing_apply (ε x : ℝ) :
    localProblemForcing ε x = -20 * ε * x ^ 3 + 5 * x ^ 4 := by rfl

/-- Left Dirichlet boundary value `smoothPolySol 0 = 0`. -/
theorem smoothPolySol_zero : smoothPolySol 0 = 0 := by
  simp [smoothPolySol_apply]

/-- Right Dirichlet boundary value `smoothPolySol 1 = 1`. -/
theorem smoothPolySol_one : smoothPolySol 1 = 1 := by
  simp [smoothPolySol_apply]

/-- First derivative of `smoothPolySol`. -/
theorem deriv_smoothPolySol (x : ℝ) : deriv smoothPolySol x = 5 * x ^ 4 := by
  have hd : HasDerivAt smoothPolySol ((5 : ℝ) * x ^ 4 * 1) x := by
    rw [smoothPolySol_def]
    exact (hasDerivAt_id x).pow 5
  rw [hd.deriv]
  ring

/-- Second derivative of `smoothPolySol`. -/
theorem deriv_deriv_smoothPolySol (x : ℝ) : deriv (deriv smoothPolySol) x = 20 * x ^ 3 := by
  have hfun : deriv smoothPolySol = fun y ↦ 5 * y ^ 4 := funext deriv_smoothPolySol
  rw [hfun]
  have hd : HasDerivAt (fun y : ℝ ↦ 5 * y ^ 4) (5 * ((4 : ℝ) * x ^ 3 * 1)) x :=
    ((hasDerivAt_id x).pow 4).const_mul 5
  rw [hd.deriv]
  ring

/-- The manufactured polynomial `smoothPolySol` satisfies the classical local convection-diffusion
equation `-ε u''(x) + u'(x) = localProblemForcing ε x`. -/
theorem smoothPolySol_solves_local (ε x : ℝ) :
    -ε * deriv (deriv smoothPolySol) x + deriv smoothPolySol x = localProblemForcing ε x := by
  rw [deriv_deriv_smoothPolySol, deriv_smoothPolySol, localProblemForcing_apply]
  ring

/-- At zero horizon `δ = 0`, `smoothPolyForcing` coincides with `localProblemForcing`. -/
theorem smoothPolyForcing_zero_horizon (ε x : ℝ) :
    smoothPolyForcing ε 0 x = localProblemForcing ε x := by
  rw [smoothPolyForcing_apply, localProblemForcing_apply]
  ring

/-- Exact quadratic-in-`δ` factorization of the difference between the nonlocal forcing
`smoothPolyForcing` and the local-limit forcing `localProblemForcing`. -/
theorem smoothPolyForcing_sub_localProblemForcing (ε δ x : ℝ) :
    smoothPolyForcing ε δ x - localProblemForcing ε x =
      δ ^ 2 * (-6 * ε * x + 6 * x ^ 2 + (3 / 7 : ℝ) * δ ^ 2) := by
  rw [smoothPolyForcing_apply, localProblemForcing_apply]
  ring

/-- Exact quadratic-in-`δ` consistency identity between the nonlocal convection-diffusion operator
on `smoothPolySol` and `localProblemForcing` for `0 < δ`. -/
theorem nonlocalOp_smoothPolySol_sub_localProblemForcing {δ : ℝ} (hδ : 0 < δ) (ε x : ℝ) :
    (-ε * nonlocalDiffOp1D δ smoothPolySol x + nonlocalConvOp1D δ smoothPolySol x) -
        localProblemForcing ε x =
      δ ^ 2 * (-6 * ε * x + 6 * x ^ 2 + (3 / 7 : ℝ) * δ ^ 2) := by
  rw [smoothPolySol_solves_nonlocal hδ, smoothPolyForcing_sub_localProblemForcing]

/-- Quantitative quadratic consistency bound in `δ` for the nonlocal operator evaluated on
`smoothPolySol` when `0 < δ ≤ 1`. -/
theorem abs_nonlocalOp_smoothPolySol_sub_localProblemForcing_le {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (ε x : ℝ) :
    |(-ε * nonlocalDiffOp1D δ smoothPolySol x + nonlocalConvOp1D δ smoothPolySol x) -
        localProblemForcing ε x| ≤
      (6 * |ε| * |x| + 6 * x ^ 2 + 3 / 7) * δ ^ 2 := by
  rw [nonlocalOp_smoothPolySol_sub_localProblemForcing hδ₀, abs_mul, abs_of_nonneg (sq_nonneg δ)]
  have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith
  have htri : |-6 * ε * x + 6 * x ^ 2 + (3 / 7 : ℝ) * δ ^ 2| ≤
      |-6 * ε * x| + |6 * x ^ 2 + (3 / 7 : ℝ) * δ ^ 2| := by
    have h := abs_add_le (-6 * ε * x) (6 * x ^ 2 + (3 / 7 : ℝ) * δ ^ 2)
    ring_nf at h ⊢
    exact h
  have hterm1 : |-6 * ε * x| = 6 * |ε| * |x| := by
    rw [show -6 * ε * x = (-6 : ℝ) * (ε * x) by ring, abs_mul, abs_mul]
    norm_num
    ring
  have hnonneg : 0 ≤ 6 * x ^ 2 + (3 / 7 : ℝ) * δ ^ 2 := by positivity
  rw [hterm1, abs_of_nonneg hnonneg] at htri
  have hbound : |-6 * ε * x + 6 * x ^ 2 + (3 / 7 : ℝ) * δ ^ 2| ≤
      6 * |ε| * |x| + 6 * x ^ 2 + 3 / 7 := by linarith
  nlinarith [sq_nonneg δ]

/-- Convergence of `smoothPolyForcing ε δ x` to `localProblemForcing ε x` as `δ → 0`. -/
theorem smoothPolyForcing_tendsto_localProblemForcing (ε x : ℝ) :
    Tendsto (fun δ ↦ smoothPolyForcing ε δ x) (𝓝 0) (𝓝 (localProblemForcing ε x)) := by
  rw [← smoothPolyForcing_zero_horizon ε x]
  have hcont : Continuous (fun δ : ℝ ↦ smoothPolyForcing ε δ x) := by
    simp only [smoothPolyForcing_apply]
    fun_prop
  exact hcont.continuousAt

/-- Convergence of the one-dimensional nonlocal convection-diffusion operator evaluated on
`smoothPolySol` to the classical local operator value `localProblemForcing ε x` as `δ → 0⁺`. -/
theorem tendsto_nonlocalOp_smoothPolySol_localLimit (ε x : ℝ) :
    Tendsto
      (fun δ ↦ -ε * nonlocalDiffOp1D δ smoothPolySol x + nonlocalConvOp1D δ smoothPolySol x)
      (𝓝[>] 0) (𝓝 (localProblemForcing ε x)) := by
  have hlim : Tendsto (fun δ ↦ smoothPolyForcing ε δ x) (𝓝[>] 0)
      (𝓝 (localProblemForcing ε x)) :=
    (smoothPolyForcing_tendsto_localProblemForcing ε x).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (smoothPolySol_solves_nonlocal hδ ε x).symm

/-! ### Manufactured solution with a sharp gradient transition -/

/-- Manufactured boundary-layer solution `(exp ((x - 1) / ε) - 1) / (exp (-1 / ε) - 1)` exhibiting
a sharp gradient transition near `x = 1` for small `ε > 0`. -/
noncomputable def sharpGradSol (ε x : ℝ) : ℝ :=
  (Real.exp ((x - 1) / ε) - 1) / (Real.exp (-1 / ε) - 1)

/-- Unapplied definitional equation for `sharpGradSol`. -/
theorem sharpGradSol_def (ε : ℝ) :
    sharpGradSol ε = fun x ↦ (Real.exp ((x - 1) / ε) - 1) / (Real.exp (-1 / ε) - 1) := by
  rfl

/-- Pointwise evaluation formula for `sharpGradSol`. -/
@[simp, grind =]
theorem sharpGradSol_apply (ε x : ℝ) :
    sharpGradSol ε x = (Real.exp ((x - 1) / ε) - 1) / (Real.exp (-1 / ε) - 1) := by
  rfl

/-- Closed-form nonlocal forcing function associated with `sharpGradSol` for diffusion coefficient
`ε` and horizon `δ`. -/
noncomputable def sharpGradForcing (ε δ x : ℝ) : ℝ :=
  ((3 * ε / (2 * δ ^ 2)) * (4 + Real.exp (δ / ε) + Real.exp (-δ / ε)) -
      (9 * ε ^ 2 / (2 * δ ^ 3)) * (Real.exp (δ / ε) - Real.exp (-δ / ε))) *
    (Real.exp ((x - 1) / ε) / (Real.exp (-1 / ε) - 1))

/-- Unapplied definitional equation for `sharpGradForcing`. -/
theorem sharpGradForcing_def (ε δ : ℝ) :
    sharpGradForcing ε δ = fun x ↦
      ((3 * ε / (2 * δ ^ 2)) * (4 + Real.exp (δ / ε) + Real.exp (-δ / ε)) -
          (9 * ε ^ 2 / (2 * δ ^ 3)) * (Real.exp (δ / ε) - Real.exp (-δ / ε))) *
        (Real.exp ((x - 1) / ε) / (Real.exp (-1 / ε) - 1)) := by
  rfl

/-- Pointwise evaluation formula for `sharpGradForcing`. -/
@[simp, grind =]
theorem sharpGradForcing_apply (ε δ x : ℝ) :
    sharpGradForcing ε δ x =
      ((3 * ε / (2 * δ ^ 2)) * (4 + Real.exp (δ / ε) + Real.exp (-δ / ε)) -
          (9 * ε ^ 2 / (2 * δ ^ 3)) * (Real.exp (δ / ε) - Real.exp (-δ / ε))) *
        (Real.exp ((x - 1) / ε) / (Real.exp (-1 / ε) - 1)) := by
  rfl

private lemma exp_neg_inv_sub_one_ne_zero {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-1 / ε) - 1 ≠ 0 := by
  have hneg : -1 / ε < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hε
  have hlt : Real.exp (-1 / ε) < 1 := Real.exp_lt_one_iff.mpr hneg
  exact sub_ne_zero.mpr hlt.ne

/-- Left boundary value `sharpGradSol ε 0 = 1` for `0 < ε`. -/
theorem sharpGradSol_zero {ε : ℝ} (hε : 0 < ε) : sharpGradSol ε 0 = 1 := by
  rw [sharpGradSol_apply]
  have h0 : (0 - 1 : ℝ) / ε = -1 / ε := by ring
  rw [h0]
  exact div_self (exp_neg_inv_sub_one_ne_zero hε)

/-- Right boundary value `sharpGradSol ε 1 = 0`. -/
theorem sharpGradSol_one (ε : ℝ) : sharpGradSol ε 1 = 0 := by
  simp [sharpGradSol_apply]

/-- For `0 < ε`, `sharpGradSol ε` is strictly decreasing on `ℝ`. -/
theorem sharpGradSol_strictAnti {ε : ℝ} (hε : 0 < ε) : StrictAnti (sharpGradSol ε) := by
  intro x y hxy
  rw [sharpGradSol_apply, sharpGradSol_apply]
  have hd_neg : Real.exp (-1 / ε) - 1 < 0 :=
    sub_neg.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos neg_one_lt_zero hε))
  have hnum : Real.exp ((x - 1) / ε) - 1 < Real.exp ((y - 1) / ε) - 1 :=
    sub_lt_sub_right
      (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (sub_lt_sub_right hxy 1) hε)) 1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_neg_right hnum (inv_lt_zero.mpr hd_neg)

/-- On the open unit interval `(0, 1)`, `sharpGradSol ε` transitions strictly between `0` and `1`
for `0 < ε`. -/
theorem sharpGradSol_mem_Ioo {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (0 : ℝ) 1) :
    sharpGradSol ε x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← sharpGradSol_one ε]
    exact sharpGradSol_strictAnti hε hx.2
  · rw [← sharpGradSol_zero hε]
    exact sharpGradSol_strictAnti hε hx.1

private lemma hasDerivAt_sharpGradSol {ε : ℝ} (x : ℝ) :
    HasDerivAt (sharpGradSol ε)
      ((1 / ε) * (Real.exp ((x - 1) / ε) / (Real.exp (-1 / ε) - 1))) x := by
  rw [sharpGradSol_def]
  have hlin : HasDerivAt (fun y : ℝ ↦ (y - 1) / ε) (1 / ε) x :=
    ((hasDerivAt_id x).sub_const 1).div_const ε
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp ((y - 1) / ε) - 1)
      (Real.exp ((x - 1) / ε) * (1 / ε)) x :=
    (hlin.exp).sub_const 1
  convert hexp.div_const (Real.exp (-1 / ε) - 1) using 1
  ring

/-- First derivative of `sharpGradSol ε`. -/
theorem deriv_sharpGradSol (ε x : ℝ) :
    deriv (sharpGradSol ε) x =
      (1 / ε) * (Real.exp ((x - 1) / ε) / (Real.exp (-1 / ε) - 1)) :=
  (hasDerivAt_sharpGradSol x).deriv

/-- Second derivative of `sharpGradSol ε`. -/
theorem deriv_deriv_sharpGradSol (ε x : ℝ) :
    deriv (deriv (sharpGradSol ε)) x =
      (1 / ε ^ 2) * (Real.exp ((x - 1) / ε) / (Real.exp (-1 / ε) - 1)) := by
  have hfun : deriv (sharpGradSol ε) =
      fun y ↦ (1 / ε) * (Real.exp ((y - 1) / ε) / (Real.exp (-1 / ε) - 1)) :=
    funext (deriv_sharpGradSol ε)
  rw [hfun]
  have hlin : HasDerivAt (fun y : ℝ ↦ (y - 1) / ε) (1 / ε) x :=
    ((hasDerivAt_id x).sub_const 1).div_const ε
  have hd : HasDerivAt
      (fun y : ℝ ↦ (1 / ε) * (Real.exp ((y - 1) / ε) / (Real.exp (-1 / ε) - 1)))
      ((1 / ε) * ((Real.exp ((x - 1) / ε) * (1 / ε)) / (Real.exp (-1 / ε) - 1))) x :=
    ((hlin.exp).div_const (Real.exp (-1 / ε) - 1)).const_mul (1 / ε)
  rw [hd.deriv]
  ring

/-- The boundary-layer function `sharpGradSol ε` satisfies the homogeneous classical
convection-diffusion equation `-ε u''(x) + u'(x) = 0` for `0 < ε`. -/
theorem sharpGradSol_solves_local_homog {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    -ε * deriv (deriv (sharpGradSol ε)) x + deriv (sharpGradSol ε) x = 0 := by
  rw [deriv_deriv_sharpGradSol, deriv_sharpGradSol]
  have hε_ne : ε ≠ 0 := hε.ne'
  field_simp [hε_ne]
  ring

private lemma sharpGradSol_shift_sub (ε x s : ℝ) :
    sharpGradSol ε (x + s) - sharpGradSol ε x =
      (Real.exp (s / ε) - 1) * (Real.exp ((x - 1) / ε) / (Real.exp (-1 / ε) - 1)) := by
  rw [sharpGradSol_apply, sharpGradSol_apply]
  have hsplit : (x + s - 1) / ε = (x - 1) / ε + s / ε := by ring
  rw [hsplit, Real.exp_add]
  ring

/-- Closed-form evaluation of `nonlocalDiffOp1D` on `sharpGradSol ε` for `0 < ε` and `0 < δ`. -/
theorem nonlocalDiffOp1D_sharpGradSol {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (x : ℝ) :
    nonlocalDiffOp1D δ (sharpGradSol ε) x =
      (3 / δ ^ 3) * (ε * (Real.exp (δ / ε) - Real.exp (-δ / ε)) - 2 * δ) *
        (Real.exp ((x - 1) / ε) / (Real.exp (-1 / ε) - 1)) := by
  rw [nonlocalDiffOp1D_eq_intervalIntegral hδ]
  have hε_ne : ε ≠ 0 := hε.ne'
  have hcongr :
      (∫ s in (-δ)..δ, (sharpGradSol ε (x + s) - sharpGradSol ε x)) =
        (∫ s in (-δ)..δ, (Real.exp (s / ε) - 1)) *
          (Real.exp ((x - 1) / ε) / (Real.exp (-1 / ε) - 1)) := by
    simp_rw [sharpGradSol_shift_sub, intervalIntegral.integral_mul_const]
  rw [hcongr]
  let H₁ : ℝ → ℝ := fun s ↦ ε * Real.exp (s / ε) - s
  have hderiv : ∀ s ∈ uIcc (-δ) δ, HasDerivAt H₁ (Real.exp (s / ε) - 1) s := by
    intro s _
    have hlin : HasDerivAt (fun t : ℝ ↦ t / ε) (1 / ε) s := (hasDerivAt_id s).div_const ε
    have hexp : HasDerivAt (fun t : ℝ ↦ ε * Real.exp (t / ε))
        (ε * (Real.exp (s / ε) * (1 / ε))) s :=
      hlin.exp.const_mul ε
    convert hexp.sub (hasDerivAt_id' s) using 1
    field_simp [hε_ne]
  have hint : IntervalIntegrable (fun s ↦ Real.exp (s / ε) - 1) volume (-δ) δ :=
    (((continuous_id.div_const ε).rexp).sub continuous_const).intervalIntegrable (-δ) δ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [H₁]
  have hneg : (-δ) / ε = -δ / ε := by ring
  rw [hneg]
  ring

/-- Closed-form evaluation of `nonlocalConvOp1D` on `sharpGradSol ε` for `0 < ε` and `0 < δ`. -/
theorem nonlocalConvOp1D_sharpGradSol {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (x : ℝ) :
    nonlocalConvOp1D δ (sharpGradSol ε) x =
      (3 * ε / (2 * δ ^ 3)) *
        ((δ - ε) * Real.exp (δ / ε) + (δ + ε) * Real.exp (-δ / ε)) *
        (Real.exp ((x - 1) / ε) / (Real.exp (-1 / ε) - 1)) := by
  rw [nonlocalConvOp1D_eq_intervalIntegral hδ]
  have hε_ne : ε ≠ 0 := hε.ne'
  have hcongr :
      (∫ s in (-δ)..δ, s * (sharpGradSol ε (x + s) - sharpGradSol ε x)) =
        (∫ s in (-δ)..δ, (s * Real.exp (s / ε) - s)) *
          (Real.exp ((x - 1) / ε) / (Real.exp (-1 / ε) - 1)) := by
    have hpt : ∀ s : ℝ, s * (sharpGradSol ε (x + s) - sharpGradSol ε x) =
        (s * Real.exp (s / ε) - s) * (Real.exp ((x - 1) / ε) / (Real.exp (-1 / ε) - 1)) := by
      intro s
      rw [sharpGradSol_shift_sub]
      ring
    simp_rw [hpt, intervalIntegral.integral_mul_const]
  rw [hcongr]
  let H₂ : ℝ → ℝ := fun s ↦ ε * (s - ε) * Real.exp (s / ε) - s ^ 2 / 2
  have hderiv : ∀ s ∈ uIcc (-δ) δ, HasDerivAt H₂ (s * Real.exp (s / ε) - s) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ ε * (t - ε)) (ε * 1) s :=
      ((hasDerivAt_id s).sub_const ε).const_mul ε
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t / ε)) (Real.exp (s / ε) * (1 / ε)) s :=
      ((hasDerivAt_id s).div_const ε).exp
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (((2 : ℝ) * s ^ 1 * 1) / 2) s :=
      ((hasDerivAt_id s).pow 2).div_const 2
    convert (h1.mul h2).sub h3 using 1
    field_simp [hε_ne]
    ring
  have hint : IntervalIntegrable (fun s ↦ s * Real.exp (s / ε) - s) volume (-δ) δ :=
    ((continuous_id.mul ((continuous_id.div_const ε).rexp)).sub continuous_id
      ).intervalIntegrable (-δ) δ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [H₂]
  have hneg : (-δ) / ε = -δ / ε := by ring
  rw [hneg]
  ring

/-- The boundary-layer function `sharpGradSol ε` satisfies the one-dimensional nonlocal
convection-diffusion equation with right-hand side `sharpGradForcing ε δ x` for `0 < ε` and
`0 < δ`. -/
theorem sharpGradSol_solves_nonlocal {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (x : ℝ) :
    -ε * nonlocalDiffOp1D δ (sharpGradSol ε) x + nonlocalConvOp1D δ (sharpGradSol ε) x =
      sharpGradForcing ε δ x := by
  rw [nonlocalDiffOp1D_sharpGradSol hε hδ, nonlocalConvOp1D_sharpGradSol hε hδ,
    sharpGradForcing_apply]
  have hδ_ne : δ ≠ 0 := hδ.ne'
  field_simp [hδ_ne]
  ring

end Papers.arxiv_2107_07080
