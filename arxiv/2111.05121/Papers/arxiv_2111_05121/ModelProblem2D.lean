module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petr N. Vabishchevich (P.N. Vabishchevich), "Approximate solution of the Cauchy problem for a
first-order integrodifferential equation with solution derivative memory", arXiv:2111.05121
(2021-11-09), https://arxiv.org/abs/2111.05121. Original paper copyright (c) 2021 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import Papers.arxiv_2111_05121.ContinuousStability
public import Papers.arxiv_2111_05121.LocalTransformation
public import Papers.arxiv_2111_05121.DifferenceSchemes

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Model Two-Dimensional Problem and Rational Kernel Approximations

Formalization of the two-dimensional unit-square initial-boundary value problem, five-point
finite-difference spatial semi-discretization, exponentially-tempered fractional power-law memory
kernel, rational Laplace-transform approximations, parameter tables for $m = 10$, initial
relaxation data, discrete $L^2$ / $L^\infty$ error norms, and joint non-vacuous instantiations of
the continuous and discrete stability theory.

## Main declarations

* `Papers.arxiv_2111_05121.unitSquare2D`,
  `Papers.arxiv_2111_05121.mem_frontier_unitSquare2D_iff`,
  `Papers.arxiv_2111_05121.IsModel2DIBVPSol`,
  `Papers.arxiv_2111_05121.exists_model2DIBVP_witness`:
  open unit square $\Omega = (0, 1)^2$, its topological boundary, the continuous 2D
  derivative-memory IBVP predicate, and a non-constant damped Fourier-mode witness.
* `Papers.arxiv_2111_05121.ModelGridSpace`,
  `Papers.arxiv_2111_05121.modelGridSpace_inner_eq_sum`,
  `Papers.arxiv_2111_05121.modelGridLaplacian`,
  `Papers.arxiv_2111_05121.modelGridLaplacian_consistency`,
  `Papers.arxiv_2111_05121.isCoerciveSelfAdjoint_dirichletLaplacian2DCLM`,
  `Papers.arxiv_2111_05121.isCoerciveSelfAdjoint_modelGridOps`:
  weighted discrete $L^2$ Hilbert space on uniform rectangular interior grids, five-point
  Dirichlet Laplacian stencil operator, $O(h_1^2 + h_2^2)$ truncation consistency, explicit DST-I
  coercivity constant, and coercivity of $A$, $B = I$, and $C = c I$.
* `Papers.arxiv_2111_05121.fractionalKernel`,
  `Papers.arxiv_2111_05121.fractionalKernel_halanay`,
  `Papers.arxiv_2111_05121.isPositiveTypeKernel_fractionalKernel`,
  `Papers.arxiv_2111_05121.laplaceTransformKernel`,
  `Papers.arxiv_2111_05121.laplaceTransformKernel_fractionalKernel`,
  `Papers.arxiv_2111_05121.rationalLaplaceApprox`,
  `Papers.arxiv_2111_05121.generalizedRationalLaplaceApprox`,
  `Papers.arxiv_2111_05121.laplaceTransformKernel_expSumKernel`,
  `Papers.arxiv_2111_05121.laplaceApproxError`,
  `Papers.arxiv_2111_05121.kernelApproxError`,
  `Papers.arxiv_2111_05121.laplaceApproxError_le_integral_kernelApproxError`:
  fractional tempered kernel $(5.1)$, Halanay criterion, exact Laplace transform
  $(s+\delta)^{\alpha-1}$, rational Laplace approximations $(5.2)$–$(5.3)$, exact exponential-sum
  correspondence, and Laplace-vs-kernel error bound.
* `Papers.arxiv_2111_05121.table1Gamma2Quarter`,
  `Papers.arxiv_2111_05121.table1AQuarter`,
  `Papers.arxiv_2111_05121.table1BQuarter`,
  `Papers.arxiv_2111_05121.table1Gamma2Half`,
  `Papers.arxiv_2111_05121.table1AHalf`,
  `Papers.arxiv_2111_05121.table1BHalf`,
  `Papers.arxiv_2111_05121.table1Gamma2ThreeQuarters`,
  `Papers.arxiv_2111_05121.table1AThreeQuarters`,
  `Papers.arxiv_2111_05121.table1BThreeQuarters`,
  `Papers.arxiv_2111_05121.table1_kernels_isPositiveType_and_shifted_coercive`:
  exact 10-mode rational-approximation parameters for $\alpha \in \{0.25, 0.5, 0.75\}$, strict
  positivity, positive-type kernel verification, and shifted-operator coercivity.
* `Papers.arxiv_2111_05121.modelInitialFunc`,
  `Papers.arxiv_2111_05121.modelInitialGrid`,
  `Papers.arxiv_2111_05121.gridErrorL2`,
  `Papers.arxiv_2111_05121.gridErrorLinf`,
  `Papers.arxiv_2111_05121.gridErrorLinf_sq_le_gridErrorL2_sq`,
  `Papers.arxiv_2111_05121.gridErrorL2_le_sqrt_mul_gridErrorLinf`,
  `Papers.arxiv_2111_05121.gridErrorL2_le_gridErrorLinf_unitSquare`:
  initial relaxation function $x_1(1-x_1^6)x_2(1-x_2^6)$, grid sampling, discrete $L^2$ and
  $L^\infty$ discrepancy norms, and unit-square norm comparisons.
* `Papers.arxiv_2111_05121.sec5MeshStep`,
  `Papers.arxiv_2111_05121.Sec5GridSpace`,
  `Papers.arxiv_2111_05121.section5_model_problem_instantiation`,
  `Papers.arxiv_2111_05121.section5_grid_trajectory_witness`:
  joint intended-domain instantiation of Theorems 1, 2, and 3 on the $N_1 = N_2 = 64$ model
  problem ($3969$ interior nodes) and explicit continuous-time trajectory witness.

## Source correspondence

Corresponds to Section 5 (lines 459–680) of `arXiv:2111.05121v1`
(`atxiv.tex`):
* Model 2D IBVP and spatial semi-discretization (lines 461–514): `unitSquare2D`,
  `IsModel2DIBVPSol`, `ModelGridSpace`, `modelGridLaplacian`, `modelGridLaplacian_consistency`,
  `isCoerciveSelfAdjoint_dirichletLaplacian2DCLM`, `isCoerciveSelfAdjoint_modelGridOps`.
* Fractional kernel `(5.1)` and rational Laplace approximations `(5.2)`–`(5.3)` (lines 515–565):
  `fractionalKernel`, `fractionalKernel_halanay`, `isPositiveTypeKernel_fractionalKernel`,
  `laplaceTransformKernel`, `laplaceTransformKernel_fractionalKernel`, `rationalLaplaceApprox`,
  `generalizedRationalLaplaceApprox`, `laplaceTransformKernel_expSumKernel`, `laplaceApproxError`,
  `kernelApproxError`, `laplaceApproxError_le_integral_kernelApproxError`.
* Table 1 (lines 573–598): `table1Gamma2*`, `table1A*`, `table1B*`,
  `table1_kernels_isPositiveType_and_shifted_coercive`.
* Initial relaxation data and discrepancy norms (lines 617–643): `modelInitialFunc`,
  `modelInitialGrid`, `gridErrorL2`, `gridErrorLinf`, `gridErrorLinf_sq_le_gridErrorL2_sq`,
  `gridErrorL2_le_sqrt_mul_gridErrorLinf`, `gridErrorL2_le_gridErrorLinf_unitSquare`.
* Numerical experiment benchmark (lines 558, 617–679): `sec5MeshStep`, `Sec5GridSpace`,
  `section5_model_problem_instantiation`, `section5_grid_trajectory_witness`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped InnerProductSpace Interval Topology

namespace Papers.arxiv_2111_05121

/-! ### 1. 2D Unit-Square Model IBVP and Spatial Semi-Discretization -/

section UnitSquareAndIBVP

/-- Open unit square `(0, 1) × (0, 1)` in `ℝ × ℝ`. -/
def unitSquare2D : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

theorem unitSquare2D_def :
    unitSquare2D = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := rfl

@[simp, grind =]
theorem mem_unitSquare2D_iff {x : ℝ × ℝ} :
    x ∈ unitSquare2D ↔ 0 < x.1 ∧ x.1 < 1 ∧ 0 < x.2 ∧ x.2 < 1 := by
  rw [unitSquare2D_def, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo, and_assoc]

/-- Topological boundary characterization of `unitSquare2D`: points in `[0, 1] × [0, 1]` lying on
at least one of the four edges `x₁ = 0`, `x₁ = 1`, `x₂ = 0`, or `x₂ = 1`. -/
theorem mem_frontier_unitSquare2D_iff {x : ℝ × ℝ} :
    x ∈ frontier unitSquare2D ↔
      (0 ≤ x.1 ∧ x.1 ≤ 1) ∧ (0 ≤ x.2 ∧ x.2 ≤ 1) ∧
        (x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1) := by
  rw [unitSquare2D_def, frontier_prod_eq, frontier_Ioo zero_lt_one, closure_Ioo zero_ne_one]
  simp only [Set.mem_union, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1 | h1, h2⟩)
    · exact ⟨h1, ⟨by linarith, by linarith⟩, Or.inr (Or.inr (Or.inl h2))⟩
    · exact ⟨h1, ⟨by linarith, by linarith⟩, Or.inr (Or.inr (Or.inr h2))⟩
    · exact ⟨⟨by linarith, by linarith⟩, h2, Or.inl h1⟩
    · exact ⟨⟨by linarith, by linarith⟩, h2, Or.inr (Or.inl h1)⟩
  · rintro ⟨⟨hx10, hx11⟩, ⟨hx20, hx21⟩, h | h | h | h⟩
    · exact Or.inr ⟨Or.inl h, hx20, hx21⟩
    · exact Or.inr ⟨Or.inr h, hx20, hx21⟩
    · exact Or.inl ⟨⟨hx10, hx11⟩, Or.inl h⟩
    · exact Or.inl ⟨⟨hx10, hx11⟩, Or.inr h⟩

/-- Classical solution predicate on `(0, 1)² × [0, T]` for the homogeneous Dirichlet 2D
derivative-memory parabolic equation
`∂_t w(t, x) + c ∫_0^t k(t - s) ∂_s w(s, x) ds - Δ w(t, x) = 0` with initial value `u₀`. -/
def IsModel2DIBVPSol (c : ℝ) (k : ℝ → ℝ) (u₀ : ℝ × ℝ → ℝ) (T : ℝ)
    (w : ℝ → ℝ × ℝ → ℝ) : Prop :=
  (∀ x ∈ unitSquare2D,
    ContinuousOn (fun t ↦ w t x) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ (fun r ↦ w r x) t) ∧
      ContinuousOn (fun t ↦ deriv (fun r ↦ w r x) t) (Set.Icc 0 T)) ∧
    (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ unitSquare2D,
      ContDiffAt ℝ 2 (fun ξ ↦ w t (ξ, x.2)) x.1 ∧
        ContDiffAt ℝ 2 (fun η ↦ w t (x.1, η)) x.2) ∧
    (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ frontier unitSquare2D, w t x = 0) ∧
    (∀ x ∈ unitSquare2D, w 0 x = u₀ x) ∧
    ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ unitSquare2D,
      deriv (fun r ↦ w r x) t +
        c * (∫ s in (0 : ℝ)..t, k (t - s) * deriv (fun r ↦ w r x) s) -
        (iteratedDeriv 2 (fun ξ ↦ w t (ξ, x.2)) x.1 +
          iteratedDeriv 2 (fun η ↦ w t (x.1, η)) x.2) = 0

theorem isModel2DIBVPSol_def (c : ℝ) (k : ℝ → ℝ) (u₀ : ℝ × ℝ → ℝ) (T : ℝ)
    (w : ℝ → ℝ × ℝ → ℝ) :
    IsModel2DIBVPSol c k u₀ T w =
      ((∀ x ∈ unitSquare2D,
        ContinuousOn (fun t ↦ w t x) (Set.Icc 0 T) ∧
          (∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ (fun r ↦ w r x) t) ∧
          ContinuousOn (fun t ↦ deriv (fun r ↦ w r x) t) (Set.Icc 0 T)) ∧
        (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ unitSquare2D,
          ContDiffAt ℝ 2 (fun ξ ↦ w t (ξ, x.2)) x.1 ∧
            ContDiffAt ℝ 2 (fun η ↦ w t (x.1, η)) x.2) ∧
        (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ frontier unitSquare2D, w t x = 0) ∧
        (∀ x ∈ unitSquare2D, w 0 x = u₀ x) ∧
        ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ unitSquare2D,
          deriv (fun r ↦ w r x) t +
            c * (∫ s in (0 : ℝ)..t, k (t - s) * deriv (fun r ↦ w r x) s) -
            (iteratedDeriv 2 (fun ξ ↦ w t (ξ, x.2)) x.1 +
              iteratedDeriv 2 (fun η ↦ w t (x.1, η)) x.2) = 0) := rfl

@[simp, grind =]
theorem isModel2DIBVPSol_iff {c : ℝ} {k : ℝ → ℝ} {u₀ : ℝ × ℝ → ℝ} {T : ℝ}
    {w : ℝ → ℝ × ℝ → ℝ} :
    IsModel2DIBVPSol c k u₀ T w ↔
      (∀ x ∈ unitSquare2D,
        ContinuousOn (fun t ↦ w t x) (Set.Icc 0 T) ∧
          (∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ (fun r ↦ w r x) t) ∧
          ContinuousOn (fun t ↦ deriv (fun r ↦ w r x) t) (Set.Icc 0 T)) ∧
        (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ unitSquare2D,
          ContDiffAt ℝ 2 (fun ξ ↦ w t (ξ, x.2)) x.1 ∧
            ContDiffAt ℝ 2 (fun η ↦ w t (x.1, η)) x.2) ∧
        (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ frontier unitSquare2D, w t x = 0) ∧
        (∀ x ∈ unitSquare2D, w 0 x = u₀ x) ∧
        ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ unitSquare2D,
          deriv (fun r ↦ w r x) t +
            c * (∫ s in (0 : ℝ)..t, k (t - s) * deriv (fun r ↦ w r x) s) -
            (iteratedDeriv 2 (fun ξ ↦ w t (ξ, x.2)) x.1 +
              iteratedDeriv 2 (fun η ↦ w t (x.1, η)) x.2) = 0 := Iff.rfl

private lemma hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (-c * Real.exp (-c * t)) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  convert hl.exp using 1; ring

private lemma iteratedDeriv_two_sin_pi_mul (y : ℝ) :
    iteratedDeriv 2 (fun z : ℝ ↦ Real.sin (Real.pi * z)) y =
      -(Real.pi ^ 2) * Real.sin (Real.pi * y) := by
  have hd1 : deriv (fun z : ℝ ↦ Real.sin (Real.pi * z)) =
      fun z ↦ Real.pi * Real.cos (Real.pi * z) := by
    ext z
    have hl : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi z := by
      simpa using (hasDerivAt_id z).const_mul Real.pi
    convert (hl.sin).deriv using 1; ring
  have hd2 : HasDerivAt (fun z : ℝ ↦ Real.pi * Real.cos (Real.pi * z))
      (-(Real.pi ^ 2) * Real.sin (Real.pi * y)) y := by
    have hl : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi y := by
      simpa using (hasDerivAt_id y).const_mul Real.pi
    convert (hl.cos.const_mul Real.pi) using 1; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]

private lemma integral_exp_mul_sub_neg (a b t : ℝ) (hab : a ≠ b) :
    ∫ s in (0 : ℝ)..t, Real.exp (-b * (t - s)) * Real.exp (-a * s) =
      (Real.exp (-a * t) - Real.exp (-b * t)) / (b - a) := by
  have heq : ∀ s : ℝ, Real.exp (-b * (t - s)) * Real.exp (-a * s) =
      Real.exp (-b * t) * Real.exp ((b - a) * s) := fun s ↦ by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp_rw [heq, intervalIntegral.integral_const_mul]
  have hd : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun r : ℝ ↦ Real.exp ((b - a) * r) / (b - a))
        (Real.exp ((b - a) * s)) s := fun s _ ↦ by
    have hl : HasDerivAt (fun r : ℝ ↦ (b - a) * r) (b - a) s := by
      simpa using (hasDerivAt_id s).const_mul (b - a)
    convert (hl.exp).div_const (b - a) using 1
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    field_simp [hne]
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp ((b - a) * s)) volume 0 t :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp ((b - a) * s)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, mul_zero, Real.exp_zero]
  have hsub : Real.exp (-b * t) * Real.exp ((b - a) * t) = Real.exp (-a * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_sub_left_distrib, mul_div_assoc', mul_div_assoc', hsub, mul_one]
  ring

/-- Non-vacuity witness for `IsModel2DIBVPSol` with strictly positive parameters `c = π² > 0`,
positive-type exponential kernel `k(t) = exp (-2π² t)`, and nonzero damped spatial eigenmode
`w(t, x) = ((2/3) exp(-π² t) + (1/3) exp(-4π² t)) sin(π x₁) sin(π x₂)`. -/
theorem exists_model2DIBVP_witness :
    ∃ (c : ℝ) (k : ℝ → ℝ) (u₀ : ℝ × ℝ → ℝ) (w : ℝ → ℝ × ℝ → ℝ),
      0 < c ∧ MeasureTheory.IsPositiveTypeKernel k ∧ u₀ (1 / 2, 1 / 2) ≠ 0 ∧
        ∀ T > 0, IsModel2DIBVPSol c k u₀ T w := by
  let p2 : ℝ := Real.pi ^ 2
  let c : ℝ := p2
  let k : ℝ → ℝ := fun t ↦ Real.exp (-(2 * p2) * t)
  let u₀ : ℝ × ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x.1) * Real.sin (Real.pi * x.2)
  let amp : ℝ → ℝ :=
    fun t ↦ (2 / 3 : ℝ) * Real.exp (-p2 * t) + (1 / 3 : ℝ) * Real.exp (-(4 * p2) * t)
  let w : ℝ → ℝ × ℝ → ℝ := fun t x ↦ amp t * u₀ x
  have hp2_pos : 0 < p2 := sq_pos_of_pos Real.pi_pos
  have hc_pos : 0 < c := hp2_pos
  have hk_pt : MeasureTheory.IsPositiveTypeKernel k := by
    simpa [k] using MeasureTheory.isPositiveTypeKernel_exp (a := 1) (b := 2 * p2)
      zero_le_one (by positivity)
  have hu0_ne : u₀ (1 / 2, 1 / 2) ≠ 0 := by
    simp only [u₀, mul_one_div, Real.sin_pi_div_two, mul_one]
    exact one_ne_zero
  refine ⟨c, k, u₀, w, hc_pos, hk_pt, hu0_ne, fun T _ ↦ ?_⟩
  rw [isModel2DIBVPSol_iff]
  have hamp_deriv : ∀ t : ℝ,
      HasDerivAt amp
        (-((2 / 3 : ℝ) * p2) * Real.exp (-p2 * t) -
          ((4 / 3 : ℝ) * p2) * Real.exp (-(4 * p2) * t)) t := fun t ↦ by
    have h1 := (hasDerivAt_exp_neg_mul p2 t).const_mul (2 / 3 : ℝ)
    have h2 := (hasDerivAt_exp_neg_mul (4 * p2) t).const_mul (1 / 3 : ℝ)
    convert h1.add h2 using 1; ring
  refine ⟨fun x _ ↦ ⟨(by dsimp [w, amp]; fun_prop : Continuous fun t ↦ w t x).continuousOn,
      fun t _ ↦ ((hamp_deriv t).mul_const (u₀ x)).differentiableAt, ?_⟩,
    fun t _ x _ ↦ ⟨(by dsimp [w, u₀]; fun_prop : ContDiff ℝ 2 fun ξ ↦ w t (ξ, x.2)).contDiffAt,
      (by dsimp [w, u₀]; fun_prop : ContDiff ℝ 2 fun η ↦ w t (x.1, η)).contDiffAt⟩,
    fun t _ x hx ↦ ?_, fun x _ ↦ ?_, fun t _ x _ ↦ ?_⟩
  · have hde : (fun t ↦ deriv (fun r ↦ w r x) t) = fun t ↦
        (-((2 / 3 : ℝ) * p2) * Real.exp (-p2 * t) -
          ((4 / 3 : ℝ) * p2) * Real.exp (-(4 * p2) * t)) * u₀ x :=
      funext fun t ↦ ((hamp_deriv t).mul_const (u₀ x)).deriv
    rw [hde]
    exact (by fun_prop : Continuous fun t ↦
      (-((2 / 3 : ℝ) * p2) * Real.exp (-p2 * t) -
        ((4 / 3 : ℝ) * p2) * Real.exp (-(4 * p2) * t)) * u₀ x).continuousOn
  · rw [mem_frontier_unitSquare2D_iff] at hx
    rcases hx with ⟨_, _, h | h | h | h⟩ <;> simp [w, u₀, h, Real.sin_zero, Real.sin_pi]
  · simp only [w, amp, mul_zero, Real.exp_zero, mul_one]; ring
  · have hds : ∀ s : ℝ, deriv (fun r ↦ w r x) s =
        (-((2 / 3 : ℝ) * p2) * Real.exp (-p2 * s) -
          ((4 / 3 : ℝ) * p2) * Real.exp (-(4 * p2) * s)) * u₀ x := fun s ↦
      ((hamp_deriv s).mul_const (u₀ x)).deriv
    have hi1 : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (-(2 * p2) * (t - s)) * Real.exp (-p2 * s)) volume 0 t :=
      (by fun_prop : Continuous fun s : ℝ ↦
        Real.exp (-(2 * p2) * (t - s)) * Real.exp (-p2 * s)).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (-(2 * p2) * (t - s)) * Real.exp (-(4 * p2) * s)) volume 0 t :=
      (by fun_prop : Continuous fun s : ℝ ↦
        Real.exp (-(2 * p2) * (t - s)) * Real.exp (-(4 * p2) * s)).intervalIntegrable 0 t
    have hcongr : ∫ s in (0 : ℝ)..t, k (t - s) * deriv (fun r ↦ w r x) s =
        ∫ s in (0 : ℝ)..t, ((-((2 / 3 : ℝ) * p2) * u₀ x) *
            (Real.exp (-(2 * p2) * (t - s)) * Real.exp (-p2 * s)) -
          (((4 / 3 : ℝ) * p2) * u₀ x) *
            (Real.exp (-(2 * p2) * (t - s)) * Real.exp (-(4 * p2) * s))) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [hds s]; dsimp [k]; ring
    have hint_eq : ∫ s in (0 : ℝ)..t, k (t - s) * deriv (fun r ↦ w r x) s =
        (((-((2 / 3 : ℝ) * p2) * ((Real.exp (-p2 * t) - Real.exp (-(2 * p2) * t)) /
            (2 * p2 - p2))) -
          ((4 / 3 : ℝ) * p2) * ((Real.exp (-(4 * p2) * t) - Real.exp (-(2 * p2) * t)) /
            (2 * p2 - 4 * p2))) * u₀ x) := by
      rw [hcongr, intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_exp_mul_sub_neg p2 (2 * p2) t (by linarith),
        integral_exp_mul_sub_neg (4 * p2) (2 * p2) t (by linarith)]
      ring
    have hxx : iteratedDeriv 2 (fun ξ ↦ w t (ξ, x.2)) x.1 = -p2 * w t x := by
      have hfun : (fun ξ : ℝ ↦ w t (ξ, x.2)) =
          fun ξ ↦ (amp t * Real.sin (Real.pi * x.2)) * Real.sin (Real.pi * ξ) := by
        ext ξ; dsimp [w, u₀]; ring
      rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_two_sin_pi_mul]
      dsimp [w, u₀, p2]; ring
    have hyy : iteratedDeriv 2 (fun η ↦ w t (x.1, η)) x.2 = -p2 * w t x := by
      have hfun : (fun η : ℝ ↦ w t (x.1, η)) =
          fun η ↦ (amp t * Real.sin (Real.pi * x.1)) * Real.sin (Real.pi * η) := by
        ext η; dsimp [w, u₀]; ring
      rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_two_sin_pi_mul]
      dsimp [w, u₀, p2]; ring
    rw [hds t, hint_eq, hxx, hyy]
    have hp2_ne : p2 ≠ 0 := hp2_pos.ne'
    dsimp [c, w, amp]; field_simp [hp2_ne]; ring

end UnitSquareAndIBVP

section SpatialSemiDiscretization

/-- Weighted discrete $L^2$ Hilbert space on the rectangular `m₁ × m₂` interior grid with spacings
`h₁` and `h₂`. -/
abbrev ModelGridSpace (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) :=
  NumericalAnalysis.DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)

/-- Positivity instance for the mesh cell area `(1 / (m₁ + 1)) * (1 / (m₂ + 1))` on unit-square
uniform grids. -/
instance instFactUnitSquareMeshArea (m₁ m₂ : ℕ) :
    Fact (0 < (1 / ((m₁ : ℝ) + 1)) * (1 / ((m₂ : ℝ) + 1))) :=
  ⟨by positivity⟩

/-- Explicit inner product formula `(w, u) = ∑ p, w p * u p * h₁ * h₂` in
`ModelGridSpace m₁ m₂ h₁ h₂`. -/
theorem modelGridSpace_inner_eq_sum {m₁ m₂ : ℕ} {h₁ h₂ : ℝ} [Fact (0 < h₁ * h₂)]
    (w u : ModelGridSpace m₁ m₂ h₁ h₂) :
    ⟪w, u⟫_ℝ = ∑ p : Fin m₁ × Fin m₂, w p * u p * h₁ * h₂ := by
  rw [NumericalAnalysis.DiscreteL2Space.inner_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Explicit squared-norm formula `‖w‖ ^ 2 = ∑ p, w p ^ 2 * h₁ * h₂` in
`ModelGridSpace m₁ m₂ h₁ h₂`. -/
theorem modelGridSpace_norm_sq_eq_sum {m₁ m₂ : ℕ} {h₁ h₂ : ℝ} [Fact (0 < h₁ * h₂)]
    (w : ModelGridSpace m₁ m₂ h₁ h₂) :
    ‖w‖ ^ 2 = ∑ p : Fin m₁ × Fin m₂, w p ^ 2 * h₁ * h₂ := by
  rw [NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Five-point finite-difference negative-Laplacian operator on `ModelGridSpace m₁ m₂ h₁ h₂`. -/
def modelGridLaplacian (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    ModelGridSpace m₁ m₂ h₁ h₂ →L[ℝ] ModelGridSpace m₁ m₂ h₁ h₂ :=
  NumericalAnalysis.dirichletLaplacian2DCLM m₁ m₂ h₁ h₂

theorem modelGridLaplacian_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    modelGridLaplacian m₁ m₂ h₁ h₂ =
      NumericalAnalysis.dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ := rfl

@[simp, grind =]
theorem modelGridLaplacian_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : ModelGridSpace m₁ m₂ h₁ h₂) (p : Fin m₁ × Fin m₂) :
    modelGridLaplacian m₁ m₂ h₁ h₂ u p =
      NumericalAnalysis.dirichletLaplacian2DApply m₁ m₂ h₁ h₂ u p := by
  rw [modelGridLaplacian_def, NumericalAnalysis.dirichletLaplacian2DCLM_apply_eq_stencil]

/-- Second-order `O(h₁^2 + h₂^2)` spatial consistency of `modelGridLaplacian` against `-(∂ₓ² + ∂ᵧ²)`
for `C⁴` functions vanishing on `frontier unitSquare2D`. -/
theorem modelGridLaplacian_consistency (m₁ m₂ : ℕ) (u : ℝ × ℝ → ℝ) (M₄ : ℝ)
    (hbc : ∀ x ∈ frontier unitSquare2D, u x = 0)
    (hux : ∀ y ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 4 (fun x ↦ u (x, y)) (Set.Icc 0 1))
    (huy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 4 (fun y ↦ u (x, y)) (Set.Icc 0 1))
    (hM_x : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv 4 (fun t ↦ u (t, y)) x| ≤ M₄)
    (hM_y : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv 4 (fun t ↦ u (x, t)) y| ≤ M₄)
    (i₁ : Fin m₁) (i₂ : Fin m₂) :
    let h₁ : ℝ := 1 / ((m₁ : ℝ) + 1)
    let h₂ : ℝ := 1 / ((m₂ : ℝ) + 1)
    let x₁ : ℝ := ((i₁ : ℝ) + 1) * h₁
    let x₂ : ℝ := ((i₂ : ℝ) + 1) * h₂
    let uGrid : ModelGridSpace m₁ m₂ h₁ h₂ :=
      ⟨fun p ↦ u (((p.1 : ℝ) + 1) * h₁, ((p.2 : ℝ) + 1) * h₂)⟩
    |modelGridLaplacian m₁ m₂ h₁ h₂ uGrid (i₁, i₂) -
        (-(iteratedDeriv 2 (fun x ↦ u (x, x₂)) x₁ +
          iteratedDeriv 2 (fun y ↦ u (x₁, y)) x₂))| ≤
      (M₄ / 12) * (h₁ ^ 2 + h₂ ^ 2) := by
  intro h₁ h₂ x₁ x₂ uGrid
  rw [modelGridLaplacian_apply]
  exact NumericalAnalysis.dirichletLaplacian2DApply_consistency m₁ m₂ u M₄
    (fun y hy ↦ hbc (0, y) (mem_frontier_unitSquare2D_iff.mpr
      ⟨⟨le_rfl, zero_le_one⟩, hy, Or.inl rfl⟩))
    (fun y hy ↦ hbc (1, y) (mem_frontier_unitSquare2D_iff.mpr
      ⟨⟨zero_le_one, le_rfl⟩, hy, Or.inr (Or.inl rfl)⟩))
    (fun x hx ↦ hbc (x, 0) (mem_frontier_unitSquare2D_iff.mpr
      ⟨hx, ⟨le_rfl, zero_le_one⟩, Or.inr (Or.inr (Or.inl rfl))⟩))
    (fun x hx ↦ hbc (x, 1) (mem_frontier_unitSquare2D_iff.mpr
      ⟨hx, ⟨zero_le_one, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩))
    hux huy hM_x hM_y i₁ i₂

/-- Explicit DST-I spectral coercivity lower bound for the 2D Dirichlet Laplacian:
`(4 / h₁^2) sin(π / (2(m₁ + 1)))^2 + (4 / h₂^2) sin(π / (2(m₂ + 1)))^2`. -/
def dirichletLaplacian2DCoerciveConst (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) : ℝ :=
  (4 / h₁ ^ 2) * Real.sin (Real.pi / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
    (4 / h₂ ^ 2) * Real.sin (Real.pi / (2 * ((m₂ : ℝ) + 1))) ^ 2

theorem dirichletLaplacian2DCoerciveConst_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) :
    dirichletLaplacian2DCoerciveConst m₁ m₂ h₁ h₂ =
      (4 / h₁ ^ 2) * Real.sin (Real.pi / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
        (4 / h₂ ^ 2) * Real.sin (Real.pi / (2 * ((m₂ : ℝ) + 1))) ^ 2 := rfl

@[simp, grind =]
theorem dirichletLaplacian2DCoerciveConst_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) :
    dirichletLaplacian2DCoerciveConst m₁ m₂ h₁ h₂ =
      (4 / h₁ ^ 2) * Real.sin (Real.pi / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
        (4 / h₂ ^ 2) * Real.sin (Real.pi / (2 * ((m₂ : ℝ) + 1))) ^ 2 := rfl

private lemma sin_pi_div_two_succ_pos (m : ℕ) :
    0 < Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) := by
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  nlinarith [Real.pi_pos]

/-- Positivity of `dirichletLaplacian2DCoerciveConst m₁ m₂ h₁ h₂` when `0 < h₁` and `0 < h₂`. -/
theorem dirichletLaplacian2DCoerciveConst_pos (m₁ m₂ : ℕ) {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    0 < dirichletLaplacian2DCoerciveConst m₁ m₂ h₁ h₂ := by
  rw [dirichletLaplacian2DCoerciveConst_apply]
  have hs₁ := sin_pi_div_two_succ_pos m₁
  have hs₂ := sin_pi_div_two_succ_pos m₂
  positivity

/-- Coercivity and self-adjointness of `NumericalAnalysis.dirichletLaplacian2DCLM m₁ m₂ h₁ h₂`
with explicit DST-I spectral coercivity constant. -/
theorem isCoerciveSelfAdjoint_dirichletLaplacian2DCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) [Fact (0 < h₁ * h₂)] :
    IsCoerciveSelfAdjoint (NumericalAnalysis.dirichletLaplacian2DCLM m₁ m₂ h₁ h₂)
      ((4 / h₁ ^ 2) * Real.sin (Real.pi / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
        (4 / h₂ ^ 2) * Real.sin (Real.pi / (2 * ((m₂ : ℝ) + 1))) ^ 2) := by
  refine ⟨NumericalAnalysis.isSelfAdjoint_dirichletLaplacian2DCLM m₁ m₂ h₁ h₂,
    dirichletLaplacian2DCoerciveConst_pos m₁ m₂ hh₁ hh₂, fun u ↦ ?_⟩
  exact NumericalAnalysis.inner_dirichletLaplacian2DCLM_ge m₁ m₂ h₁ h₂ hh₁ hh₂ u

/-- Coercivity and self-adjointness of `modelGridLaplacian m₁ m₂ h₁ h₂` with explicit DST-I
spectral coercivity constant. -/
theorem isCoerciveSelfAdjoint_modelGridLaplacian (m₁ m₂ : ℕ) (h₁ h₂ : ℝ)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) [Fact (0 < h₁ * h₂)] :
    IsCoerciveSelfAdjoint (modelGridLaplacian m₁ m₂ h₁ h₂)
      (dirichletLaplacian2DCoerciveConst m₁ m₂ h₁ h₂) := by
  rw [modelGridLaplacian_def, dirichletLaplacian2DCoerciveConst_apply]
  exact isCoerciveSelfAdjoint_dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ hh₁ hh₂

/-- Simultaneous coercivity and self-adjointness of the spatial semi-discretization operators
`A = modelGridLaplacian (N₁ - 1) (N₂ - 1) (1 / N₁) (1 / N₂)`, `B = 1`, and `C = c • 1` on a
uniform rectangular grid with `N₁, N₂ ≥ 2` and `0 < c`. -/
theorem isCoerciveSelfAdjoint_modelGridOps {N₁ N₂ : ℕ} (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂)
    {c : ℝ} (hc : 0 < c) :
    let m₁ : ℕ := N₁ - 1
    let m₂ : ℕ := N₂ - 1
    let h₁ : ℝ := 1 / (N₁ : ℝ)
    let h₂ : ℝ := 1 / (N₂ : ℝ)
    have hfact : Fact (0 < h₁ * h₂) := ⟨by
      have _ : (0 : ℝ) < N₁ := by exact_mod_cast (by omega : 0 < N₁)
      have _ : (0 : ℝ) < N₂ := by exact_mod_cast (by omega : 0 < N₂)
      dsimp [h₁, h₂]; positivity⟩
    IsCoerciveSelfAdjoint (modelGridLaplacian m₁ m₂ h₁ h₂)
      (dirichletLaplacian2DCoerciveConst m₁ m₂ h₁ h₂) ∧
      IsCoerciveSelfAdjoint (1 : ModelGridSpace m₁ m₂ h₁ h₂ →L[ℝ] ModelGridSpace m₁ m₂ h₁ h₂) 1 ∧
      IsCoerciveSelfAdjoint
        (c • (1 : ModelGridSpace m₁ m₂ h₁ h₂ →L[ℝ] ModelGridSpace m₁ m₂ h₁ h₂)) c := by
  intro m₁ m₂ h₁ h₂ hfact
  have h1_pos : 0 < h₁ := by
    have : (0 : ℝ) < N₁ := by exact_mod_cast (by omega : 0 < N₁)
    dsimp [h₁]; positivity
  have h2_pos : 0 < h₂ := by
    have : (0 : ℝ) < N₂ := by exact_mod_cast (by omega : 0 < N₂)
    dsimp [h₂]; positivity
  exact ⟨isCoerciveSelfAdjoint_modelGridLaplacian m₁ m₂ h₁ h₂ h1_pos h2_pos,
    isCoerciveSelfAdjoint_id, isCoerciveSelfAdjoint_smul_id hc⟩

end SpatialSemiDiscretization

/-! ### 2. Fractional Tempered Kernel and Rational Laplace Approximation -/

section FractionalAndLaplace

/-- Exponentially-tempered fractional power-law kernel
`k(t) = Γ(1 - α)⁻¹ * t ^ (-α) * exp (-δ * t)`. -/
def fractionalKernel (α δ t : ℝ) : ℝ :=
  (Real.Gamma (1 - α))⁻¹ * t ^ (-α) * Real.exp (-δ * t)

theorem fractionalKernel_def (α δ t : ℝ) :
    fractionalKernel α δ t = (Real.Gamma (1 - α))⁻¹ * t ^ (-α) * Real.exp (-δ * t) := rfl

@[simp, grind =]
theorem fractionalKernel_apply (α δ t : ℝ) :
    fractionalKernel α δ t = (Real.Gamma (1 - α))⁻¹ * t ^ (-α) * Real.exp (-δ * t) := rfl

/-- Caputo fractional kernel specialization `δ = 0`:
`fractionalKernel α 0 t = (Real.Gamma (1 - α))⁻¹ * t ^ (-α)`. -/
theorem fractionalKernel_zero_decay (α t : ℝ) :
    fractionalKernel α 0 t = (Real.Gamma (1 - α))⁻¹ * t ^ (-α) := by
  simp [fractionalKernel_apply]

/-- Verification of Halanay's conditions for `fractionalKernel α δ` when `0 < α < 1` and
`0 ≤ δ`: local `L¹` integrability on `(0, T]`, `C²` smoothness on `(0, ∞)`, and `k ≥ 0`,
`k' ≤ 0`, `k'' ≥ 0` on `(0, ∞)`. -/
theorem fractionalKernel_halanay {α δ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hδ : 0 ≤ δ) :
    (∀ T > 0, MeasureTheory.IntegrableOn (fractionalKernel α δ) (Set.Ioc 0 T)) ∧
      ContDiffOn ℝ 2 (fractionalKernel α δ) (Set.Ioi 0) ∧
      ∀ t > 0, 0 ≤ fractionalKernel α δ t ∧
        deriv (fractionalKernel α δ) t ≤ 0 ∧
        0 ≤ iteratedDeriv 2 (fractionalKernel α δ) t := by
  let C : ℝ := (Real.Gamma (1 - α))⁻¹
  have hC_pos : 0 < C := inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  have hfun : fractionalKernel α δ = fun t ↦ C * t ^ (-α) * Real.exp (-δ * t) :=
    funext fun t ↦ fractionalKernel_apply α δ t
  have hderiv_at : ∀ t > 0, HasDerivAt (fractionalKernel α δ)
      (-C * (α * t ^ (-α - 1) + δ * t ^ (-α)) * Real.exp (-δ * t)) t := by
    intro t ht
    rw [hfun]
    have hdr := Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht.ne')
    have hde := hasDerivAt_exp_neg_mul δ t
    convert (hdr.const_mul C).mul hde using 1; ring
  have hderiv_eq : ∀ t > 0, deriv (fractionalKernel α δ) t =
      -C * (α * t ^ (-α - 1) + δ * t ^ (-α)) * Real.exp (-δ * t) :=
    fun t ht ↦ (hderiv_at t ht).deriv
  have hderiv2_at : ∀ t > 0, HasDerivAt (deriv (fractionalKernel α δ))
      (C * (α * (α + 1) * t ^ (-α - 2) + 2 * δ * α * t ^ (-α - 1) + δ ^ 2 * t ^ (-α)) *
        Real.exp (-δ * t)) t := by
    intro t ht
    have heqOn : Set.EqOn (deriv (fractionalKernel α δ))
        (fun x ↦ -C * (α * x ^ (-α - 1) + δ * x ^ (-α)) * Real.exp (-δ * x)) (Set.Ioi 0) :=
      fun x hx ↦ hderiv_eq x hx
    have h1 : HasDerivAt (fun x ↦ x ^ (-α - 1)) ((-α - 1) * t ^ (-α - 2)) t := by
      rw [show (-α - 2 : ℝ) = (-α - 1) - 1 by ring]
      exact Real.hasDerivAt_rpow_const (p := -α - 1) (Or.inl ht.ne')
    have h2 := Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht.ne')
    have hde := hasDerivAt_exp_neg_mul δ t
    have hpref : HasDerivAt (fun x ↦ -C * (α * x ^ (-α - 1) + δ * x ^ (-α)))
        (-C * (α * ((-α - 1) * t ^ (-α - 2)) + δ * ((-α) * t ^ (-α - 1)))) t :=
      ((h1.const_mul α).add (h2.const_mul δ)).const_mul (-C)
    have hprod : HasDerivAt (fun x ↦ -C * (α * x ^ (-α - 1) + δ * x ^ (-α)) * Real.exp (-δ * x))
        (C * (α * (α + 1) * t ^ (-α - 2) + 2 * δ * α * t ^ (-α - 1) + δ ^ 2 * t ^ (-α)) *
          Real.exp (-δ * t)) t := by
      convert hpref.mul hde using 1; ring
    exact hprod.congr_of_eventuallyEq (heqOn.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht))
  refine ⟨fun T _ ↦ ?_, ?_, fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · have hrpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hcont : ContinuousOn (fun t : ℝ ↦ C * Real.exp (-δ * t)) [[(0 : ℝ), T]] := by fun_prop
    exact (hrpow.continuousOn_mul hcont).1.congr_fun
      (fun t _ ↦ by rw [fractionalKernel_apply]; dsimp [C]; ring) measurableSet_Ioc
  · rw [hfun]
    have hrpow_cd : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ (-α)) (Set.Ioi 0) :=
      contDiffOn_fun_id.rpow_const_of_ne fun t ht ↦ (Set.mem_Ioi.mp ht).ne'
    have hexp_cd : ContDiffOn ℝ 2 (fun t : ℝ ↦ Real.exp (-δ * t)) (Set.Ioi 0) :=
      (by fun_prop : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (-δ * t))).contDiffOn
    exact (contDiffOn_const.mul hrpow_cd).mul hexp_cd
  · rw [fractionalKernel_apply]
    have hr0 : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht.le _
    have hexp : 0 ≤ Real.exp (-δ * t) := (Real.exp_pos _).le
    positivity
  · rw [hderiv_eq t ht]
    have hr0 : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht.le _
    have hr1 : 0 ≤ t ^ (-α - 1) := Real.rpow_nonneg ht.le _
    have hexp : 0 ≤ Real.exp (-δ * t) := (Real.exp_pos _).le
    have hsum : 0 ≤ α * t ^ (-α - 1) + δ * t ^ (-α) := by positivity
    nlinarith [mul_nonneg hC_pos.le hsum]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, (hderiv2_at t ht).deriv]
    have hr0 : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht.le _
    have hr1 : 0 ≤ t ^ (-α - 1) := Real.rpow_nonneg ht.le _
    have hr2 : 0 ≤ t ^ (-α - 2) := Real.rpow_nonneg ht.le _
    have hexp : 0 ≤ Real.exp (-δ * t) := (Real.exp_pos _).le
    positivity

/-- For `0 < α < 1` and `0 ≤ δ`, `fractionalKernel α δ` is a positive-type Volterra convolution
kernel on `(0, ∞)`. -/
theorem isPositiveTypeKernel_fractionalKernel {α δ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hδ : 0 ≤ δ) : MeasureTheory.IsPositiveTypeKernel (fractionalKernel α δ) := by
  have heq : fractionalKernel α δ =
      fun t ↦ (Real.Gamma (1 - α))⁻¹ * t ^ (-α) * Real.exp (-δ * t) :=
    funext fun t ↦ fractionalKernel_apply α δ t
  rw [heq]
  exact MeasureTheory.isPositiveTypeKernel_rpow_exp hα₀ hα₁ hδ

/-- Real Laplace transform `K(s) = ∫_{0}^{∞} k(t) exp (-s * t) dt` of a scalar kernel `k`. -/
def laplaceTransformKernel (k : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), k t * Real.exp (-s * t)

theorem laplaceTransformKernel_def (k : ℝ → ℝ) (s : ℝ) :
    laplaceTransformKernel k s = ∫ t in Set.Ioi (0 : ℝ), k t * Real.exp (-s * t) := rfl

@[simp, grind =]
theorem laplaceTransformKernel_apply (k : ℝ → ℝ) (s : ℝ) :
    laplaceTransformKernel k s = ∫ t in Set.Ioi (0 : ℝ), k t * Real.exp (-s * t) := rfl

/-- Integrability of `t ↦ fractionalKernel α δ t * exp (-s * t)` on `(0, ∞)` whenever `α < 1` and
`0 < s + δ`. -/
theorem integrableOn_fractionalKernel_mul_exp {α δ s : ℝ} (hα : α < 1) (hs : 0 < s + δ) :
    IntegrableOn (fun t ↦ fractionalKernel α δ t * Real.exp (-s * t)) (Set.Ioi 0) := by
  have hgam := Real.GammaIntegral_convergent (by linarith : 0 < 1 - α)
  have hscaled : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-((s + δ) * t)) * ((s + δ) * t) ^ ((1 - α) - 1)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ ((1 - α) - 1)) 0 hs).mpr (by simpa using hgam)
  let c₀ : ℝ := (Real.Gamma (1 - α))⁻¹ * ((s + δ) ^ ((1 - α) - 1))⁻¹
  have hmul : IntegrableOn
      (fun t : ℝ ↦ c₀ * (Real.exp (-((s + δ) * t)) * ((s + δ) * t) ^ ((1 - α) - 1)))
      (Set.Ioi 0) := hscaled.const_mul c₀
  refine hmul.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have hpow : ((s + δ) * t) ^ ((1 - α) - 1) = (s + δ) ^ ((1 - α) - 1) * t ^ ((1 - α) - 1) :=
    Real.mul_rpow hs.le (Set.mem_Ioi.mp ht).le
  have hne : (s + δ) ^ ((1 - α) - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have hexp : Real.exp (-((s + δ) * t)) = Real.exp (-δ * t) * Real.exp (-s * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have htp : t ^ ((1 - α) - 1) = t ^ (-α) := by congr 1; ring
  dsimp only [c₀]
  rw [fractionalKernel_apply, hpow, hexp, htp]
  calc (Real.Gamma (1 - α))⁻¹ * ((s + δ) ^ ((1 - α) - 1))⁻¹ *
        (Real.exp (-δ * t) * Real.exp (-s * t) * ((s + δ) ^ ((1 - α) - 1) * t ^ (-α)))
      = ((s + δ) ^ ((1 - α) - 1) * ((s + δ) ^ ((1 - α) - 1))⁻¹) *
          ((Real.Gamma (1 - α))⁻¹ * t ^ (-α) * Real.exp (-δ * t) * Real.exp (-s * t)) := by
        ring
    _ = (Real.Gamma (1 - α))⁻¹ * t ^ (-α) * Real.exp (-δ * t) * Real.exp (-s * t) := by
        rw [mul_inv_cancel₀ hne, one_mul]

/-- Exact Laplace transform of `fractionalKernel α δ`: for `α < 1` and `0 < s + δ`,
`laplaceTransformKernel (fractionalKernel α δ) s = (s + δ) ^ (α - 1)`. -/
theorem laplaceTransformKernel_fractionalKernel {α δ s : ℝ} (hα : α < 1) (hs : 0 < s + δ) :
    laplaceTransformKernel (fractionalKernel α δ) s = (s + δ) ^ (α - 1) := by
  rw [laplaceTransformKernel_apply]
  simp_rw [fractionalKernel_apply]
  exact MeasureTheory.integral_Ioi_rpow_exp_mul_exp hα hs

/-- Rational Laplace approximation `∑ i : Fin m, a i / (b i + s)`. -/
def rationalLaplaceApprox (m : ℕ) (a b : Fin m → ℝ) (s : ℝ) : ℝ :=
  ∑ i : Fin m, a i / (b i + s)

theorem rationalLaplaceApprox_def (m : ℕ) (a b : Fin m → ℝ) (s : ℝ) :
    rationalLaplaceApprox m a b s = ∑ i : Fin m, a i / (b i + s) := rfl

@[simp, grind =]
theorem rationalLaplaceApprox_apply (m : ℕ) (a b : Fin m → ℝ) (s : ℝ) :
    rationalLaplaceApprox m a b s = ∑ i : Fin m, a i / (b i + s) := rfl

/-- Generalized rational Laplace approximation `γ₁ / s + γ₂ + ∑ i : Fin m, a i / (b i + s)`. -/
def generalizedRationalLaplaceApprox (γ₁ γ₂ : ℝ) (m : ℕ) (a b : Fin m → ℝ) (s : ℝ) : ℝ :=
  γ₁ / s + γ₂ + ∑ i : Fin m, a i / (b i + s)

theorem generalizedRationalLaplaceApprox_def (γ₁ γ₂ : ℝ) (m : ℕ) (a b : Fin m → ℝ) (s : ℝ) :
    generalizedRationalLaplaceApprox γ₁ γ₂ m a b s =
      γ₁ / s + γ₂ + ∑ i : Fin m, a i / (b i + s) := rfl

@[simp, grind =]
theorem generalizedRationalLaplaceApprox_apply (γ₁ γ₂ : ℝ) (m : ℕ) (a b : Fin m → ℝ) (s : ℝ) :
    generalizedRationalLaplaceApprox γ₁ γ₂ m a b s =
      γ₁ / s + γ₂ + ∑ i : Fin m, a i / (b i + s) := rfl

/-- Zero-defect (`γ₁ = 0`) specialization of `generalizedRationalLaplaceApprox`. -/
theorem generalizedRationalLaplaceApprox_zero_left (γ₂ : ℝ) (m : ℕ) (a b : Fin m → ℝ) (s : ℝ) :
    generalizedRationalLaplaceApprox 0 γ₂ m a b s = γ₂ + rationalLaplaceApprox m a b s := by
  rw [generalizedRationalLaplaceApprox_apply, rationalLaplaceApprox_apply, zero_div, zero_add]

/-- Integrability of `t ↦ expSumKernel m a b t * exp (-s * t)` on `(0, ∞)` when
`∀ i, 0 < b i + s`. -/
theorem integrableOn_expSumKernel_mul_exp {m : ℕ} {a b : Fin m → ℝ} {s : ℝ}
    (hbs : ∀ i : Fin m, 0 < b i + s) :
    IntegrableOn (fun t ↦ expSumKernel m a b t * Real.exp (-s * t)) (Set.Ioi 0) := by
  have heq : (fun t : ℝ ↦ expSumKernel m a b t * Real.exp (-s * t)) =
      fun t ↦ ∑ i : Fin m, a i * Real.exp (-(b i + s) * t) := by
    ext t
    rw [expSumKernel_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [heq]
  exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
    (integrableOn_exp_mul_Ioi (a := -(b i + s)) (by linarith [hbs i]) 0).const_mul (a i)

/-- Exact Laplace correspondence between `expSumKernel m a b` and `rationalLaplaceApprox m a b`
under `∀ i, 0 < b i + s`. -/
theorem laplaceTransformKernel_expSumKernel {m : ℕ} {a b : Fin m → ℝ} {s : ℝ}
    (hbs : ∀ i : Fin m, 0 < b i + s) :
    laplaceTransformKernel (expSumKernel m a b) s = rationalLaplaceApprox m a b s := by
  rw [laplaceTransformKernel_apply, rationalLaplaceApprox_apply]
  have heq : (fun t : ℝ ↦ expSumKernel m a b t * Real.exp (-s * t)) =
      fun t ↦ ∑ i : Fin m, a i * Real.exp (-(b i + s) * t) := by
    ext t
    rw [expSumKernel_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      IntegrableOn (fun t : ℝ ↦ a i * Real.exp (-(b i + s) * t)) (Set.Ioi 0) :=
    fun i _ ↦
      (integrableOn_exp_mul_Ioi (a := -(b i + s)) (by linarith [hbs i]) 0).const_mul (a i)
  rw [heq, MeasureTheory.integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (a := -(b i + s)) (by linarith [hbs i]) 0]
  have hne : b i + s ≠ 0 := (hbs i).ne'
  simp only [mul_zero, Real.exp_zero]
  field_simp [hne]

/-- Laplace correspondence between `expSumKernel m a b` and `rationalLaplaceApprox m a b` when
`∀ i, 0 < b i` and `0 ≤ s`. -/
theorem laplaceTransformKernel_expSumKernel_of_pos {m : ℕ} {a b : Fin m → ℝ}
    (hb : ∀ i : Fin m, 0 < b i) {s : ℝ} (hs : 0 ≤ s) :
    laplaceTransformKernel (expSumKernel m a b) s = rationalLaplaceApprox m a b s :=
  laplaceTransformKernel_expSumKernel fun i ↦ by linarith [hb i]

/-- Pointwise Laplace-domain approximation error `|Ktilde s - K s|`. -/
def laplaceApproxError (Ktilde K : ℝ → ℝ) (s : ℝ) : ℝ := |Ktilde s - K s|

theorem laplaceApproxError_def (Ktilde K : ℝ → ℝ) (s : ℝ) :
    laplaceApproxError Ktilde K s = |Ktilde s - K s| := rfl

@[simp, grind =]
theorem laplaceApproxError_apply (Ktilde K : ℝ → ℝ) (s : ℝ) :
    laplaceApproxError Ktilde K s = |Ktilde s - K s| := rfl

/-- Pointwise time-domain kernel approximation error `|ktilde t - k t|`. -/
def kernelApproxError (ktilde k : ℝ → ℝ) (t : ℝ) : ℝ := |ktilde t - k t|

theorem kernelApproxError_def (ktilde k : ℝ → ℝ) (t : ℝ) :
    kernelApproxError ktilde k t = |ktilde t - k t| := rfl

@[simp, grind =]
theorem kernelApproxError_apply (ktilde k : ℝ → ℝ) (t : ℝ) :
    kernelApproxError ktilde k t = |ktilde t - k t| := rfl

/-- Integral triangle bound between Laplace-domain and time-domain kernel approximation errors:
`|L{ktilde}(s) - L{k}(s)| ≤ ∫_0^∞ |ktilde(t) - k(t)| exp (-s * t) dt`. -/
theorem laplaceApproxError_le_integral_kernelApproxError {ktilde k : ℝ → ℝ} {s : ℝ}
    (hktilde : IntegrableOn (fun t ↦ ktilde t * Real.exp (-s * t)) (Set.Ioi 0))
    (hk : IntegrableOn (fun t ↦ k t * Real.exp (-s * t)) (Set.Ioi 0)) :
    laplaceApproxError (laplaceTransformKernel ktilde) (laplaceTransformKernel k) s ≤
      ∫ t in Set.Ioi (0 : ℝ), kernelApproxError ktilde k t * Real.exp (-s * t) := by
  rw [laplaceApproxError_apply, laplaceTransformKernel_apply, laplaceTransformKernel_apply,
    ← integral_sub hktilde hk, ← Real.norm_eq_abs]
  have hnorm : ‖∫ t in Set.Ioi (0 : ℝ), (ktilde t * Real.exp (-s * t) - k t * Real.exp (-s * t))‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), ‖ktilde t * Real.exp (-s * t) - k t * Real.exp (-s * t)‖ :=
    norm_integral_le_integral_norm _
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), ‖ktilde t * Real.exp (-s * t) - k t * Real.exp (-s * t)‖) =
      ∫ t in Set.Ioi (0 : ℝ), kernelApproxError ktilde k t * Real.exp (-s * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s * t)),
      kernelApproxError_apply]
  exact hnorm.trans_eq hcongr

/-- Concrete Laplace-vs-time error bound comparing `rationalLaplaceApprox m a b` and
`(s + δ) ^ (α - 1)` against `expSumKernel m a b` and `fractionalKernel α δ`. -/
theorem laplaceApproxError_expSumKernel_fractionalKernel_le {m : ℕ} {a b : Fin m → ℝ}
    {α δ s : ℝ} (hα : α < 1) (hbs : ∀ i : Fin m, 0 < b i + s) (hsδ : 0 < s + δ) :
    laplaceApproxError (rationalLaplaceApprox m a b) (fun r ↦ (r + δ) ^ (α - 1)) s ≤
      ∫ t in Set.Ioi (0 : ℝ),
        kernelApproxError (expSumKernel m a b) (fractionalKernel α δ) t * Real.exp (-s * t) := by
  have h1 := laplaceTransformKernel_expSumKernel (a := a) hbs
  have h2 := laplaceTransformKernel_fractionalKernel (α := α) (δ := δ) (s := s) hα hsδ
  rw [laplaceApproxError_apply, ← h1, ← h2]
  exact laplaceApproxError_le_integral_kernelApproxError
    (integrableOn_expSumKernel_mul_exp hbs)
    (integrableOn_fractionalKernel_mul_exp hα hsδ)

end FractionalAndLaplace

/-! ### 3. Rational-Approximation Parameters for m = 10 -/

section RationalTableParameters

/-- Zero-frequency constant shift `γ₂` for `α = 0.25`, `δ = 1`, `m = 10`. -/
def table1Gamma2Quarter : ℝ := 0.0002652102

theorem table1Gamma2Quarter_def : table1Gamma2Quarter = 0.0002652102 := rfl

/-- Exponential-sum weights `a : Fin 10 → ℝ` for `α = 0.25`, `δ = 1`, `m = 10`. -/
def table1AQuarter : Fin 10 → ℝ :=
  ![0.5521381, 0.2880242, 0.2752413, 0.3105713, 0.3787098,
    0.4824220, 0.6372698, 0.8891043, 1.408493, 3.276183]

theorem table1AQuarter_def :
    table1AQuarter = ![0.5521381, 0.2880242, 0.2752413, 0.3105713, 0.3787098,
      0.4824220, 0.6372698, 0.8891043, 1.408493, 3.276183] := rfl

/-- Exponential-sum decay rates `b : Fin 10 → ℝ` for `α = 0.25`, `δ = 1`, `m = 10`. -/
def table1BQuarter : Fin 10 → ℝ :=
  ![1.020117, 1.366452, 2.383162, 4.913933, 11.18313,
    27.12735, 69.47911, 190.7182, 598.8445, 2794.376]

theorem table1BQuarter_def :
    table1BQuarter = ![1.020117, 1.366452, 2.383162, 4.913933, 11.18313,
      27.12735, 69.47911, 190.7182, 598.8445, 2794.376] := rfl

/-- Zero-frequency constant shift `γ₂` for `α = 0.5`, `δ = 1`, `m = 10`. -/
def table1Gamma2Half : ℝ := 0.004969023

theorem table1Gamma2Half_def : table1Gamma2Half = 0.004969023 := rfl

/-- Exponential-sum weights `a : Fin 10 → ℝ` for `α = 0.5`, `δ = 1`, `m = 10`. -/
def table1AHalf : Fin 10 → ℝ :=
  ![0.2819331, 0.3375860, 0.4623698, 0.6873945, 1.072155,
    1.730473, 2.904397, 5.242115, 11.31457, 42.24693]

theorem table1AHalf_def :
    table1AHalf = ![0.2819331, 0.3375860, 0.4623698, 0.6873945, 1.072155,
      1.730473, 2.904397, 5.242115, 11.31457, 42.24693] := rfl

/-- Exponential-sum decay rates `b : Fin 10 → ℝ` for `α = 0.5`, `δ = 1`, `m = 10`. -/
def table1BHalf : Fin 10 → ℝ :=
  ![1.047498, 1.485379, 2.727644, 5.845661, 13.64996,
    33.61376, 86.70029, 238.8307, 759.1537, 3797.078]

theorem table1BHalf_def :
    table1BHalf = ![1.047498, 1.485379, 2.727644, 5.845661, 13.64996,
      33.61376, 86.70029, 238.8307, 759.1537, 3797.078] := rfl

/-- Zero-frequency constant shift `γ₂` for `α = 0.75`, `δ = 1`, `m = 10`. -/
def table1Gamma2ThreeQuarters : ℝ := 0.07245547

theorem table1Gamma2ThreeQuarters_def : table1Gamma2ThreeQuarters = 0.07245547 := rfl

/-- Exponential-sum weights `a : Fin 10 → ℝ` for `α = 0.75`, `δ = 1`, `m = 10`. -/
def table1AThreeQuarters : Fin 10 → ℝ :=
  ![0.1104072, 0.2289235, 0.4363529, 0.8492928, 1.692847,
    3.462139, 7.385665, 17.29807, 51.60519, 330.6752]

theorem table1AThreeQuarters_def :
    table1AThreeQuarters = ![0.1104072, 0.2289235, 0.4363529, 0.8492928, 1.692847,
      3.462139, 7.385665, 17.29807, 51.60519, 330.6752] := rfl

/-- Exponential-sum decay rates `b : Fin 10 → ℝ` for `α = 0.75`, `δ = 1`, `m = 10`. -/
def table1BThreeQuarters : Fin 10 → ℝ :=
  ![1.083461, 1.631796, 3.155924, 7.015601, 16.75636,
    41.74784, 108.1333, 298.6573, 964.9405, 5301.624]

theorem table1BThreeQuarters_def :
    table1BThreeQuarters = ![1.083461, 1.631796, 3.155924, 7.015601, 16.75636,
      41.74784, 108.1333, 298.6573, 964.9405, 5301.624] := rfl

/-- Strict positivity of `table1Gamma2Quarter`. -/
theorem table1Gamma2Quarter_pos : 0 < table1Gamma2Quarter := by
  rw [table1Gamma2Quarter_def]; norm_num
/-- Strict positivity of `table1Gamma2Half`. -/
theorem table1Gamma2Half_pos : 0 < table1Gamma2Half := by rw [table1Gamma2Half_def]; norm_num
/-- Strict positivity of `table1Gamma2ThreeQuarters`. -/
theorem table1Gamma2ThreeQuarters_pos : 0 < table1Gamma2ThreeQuarters := by
  rw [table1Gamma2ThreeQuarters_def]; norm_num

/-- Strict positivity of every entry of `table1AQuarter`. -/
theorem table1AQuarter_pos (i : Fin 10) : 0 < table1AQuarter i := by
  rw [table1AQuarter_def]; fin_cases i <;> norm_num
/-- Strict positivity of every entry of `table1BQuarter`. -/
theorem table1BQuarter_pos (i : Fin 10) : 0 < table1BQuarter i := by
  rw [table1BQuarter_def]; fin_cases i <;> norm_num
/-- Strict positivity of every entry of `table1AHalf`. -/
theorem table1AHalf_pos (i : Fin 10) : 0 < table1AHalf i := by
  rw [table1AHalf_def]; fin_cases i <;> norm_num
/-- Strict positivity of every entry of `table1BHalf`. -/
theorem table1BHalf_pos (i : Fin 10) : 0 < table1BHalf i := by
  rw [table1BHalf_def]; fin_cases i <;> norm_num
/-- Every decay rate `table1BHalf i` exceeds `1`. -/
theorem one_lt_table1BHalf (i : Fin 10) : 1 < table1BHalf i := by
  rw [table1BHalf_def]; fin_cases i <;> norm_num
/-- Strict positivity of every entry of `table1AThreeQuarters`. -/
theorem table1AThreeQuarters_pos (i : Fin 10) : 0 < table1AThreeQuarters i := by
  rw [table1AThreeQuarters_def]; fin_cases i <;> norm_num
/-- Strict positivity of every entry of `table1BThreeQuarters`. -/
theorem table1BThreeQuarters_pos (i : Fin 10) : 0 < table1BThreeQuarters i := by
  rw [table1BThreeQuarters_def]; fin_cases i <;> norm_num

/-- Positive-type property of all three 10-mode exponential-sum kernels (`α ∈ {0.25, 0.5, 0.75}`)
together with coercivity and self-adjointness of the shifted operators
`1 + γ₂ • (c • 1) = (1 + γ₂ * c) • 1` under the zero-defect (`γ₁ = 0`) setting. -/
theorem table1_kernels_isPositiveType_and_shifted_coercive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {c : ℝ} (hc : 0 < c) :
    MeasureTheory.IsPositiveTypeKernel (expSumKernel 10 table1AQuarter table1BQuarter) ∧
      MeasureTheory.IsPositiveTypeKernel (expSumKernel 10 table1AHalf table1BHalf) ∧
      MeasureTheory.IsPositiveTypeKernel
        (expSumKernel 10 table1AThreeQuarters table1BThreeQuarters) ∧
      ((1 : H →L[ℝ] H) + table1Gamma2Quarter • (c • (1 : H →L[ℝ] H)) =
        (1 + table1Gamma2Quarter * c) • (1 : H →L[ℝ] H)) ∧
      ((1 : H →L[ℝ] H) + table1Gamma2Half • (c • (1 : H →L[ℝ] H)) =
        (1 + table1Gamma2Half * c) • (1 : H →L[ℝ] H)) ∧
      ((1 : H →L[ℝ] H) + table1Gamma2ThreeQuarters • (c • (1 : H →L[ℝ] H)) =
        (1 + table1Gamma2ThreeQuarters * c) • (1 : H →L[ℝ] H)) ∧
      IsCoerciveSelfAdjoint ((1 : H →L[ℝ] H) + table1Gamma2Quarter • (c • (1 : H →L[ℝ] H)))
        (1 + table1Gamma2Quarter * c) ∧
      IsCoerciveSelfAdjoint ((1 : H →L[ℝ] H) + table1Gamma2Half • (c • (1 : H →L[ℝ] H)))
        (1 + table1Gamma2Half * c) ∧
      IsCoerciveSelfAdjoint ((1 : H →L[ℝ] H) + table1Gamma2ThreeQuarters • (c • (1 : H →L[ℝ] H)))
        (1 + table1Gamma2ThreeQuarters * c) := by
  have hsh : ∀ γ₂ : ℝ, 0 < γ₂ →
      ((1 : H →L[ℝ] H) + γ₂ • (c • (1 : H →L[ℝ] H)) = (1 + γ₂ * c) • (1 : H →L[ℝ] H)) ∧
        IsCoerciveSelfAdjoint ((1 : H →L[ℝ] H) + γ₂ • (c • (1 : H →L[ℝ] H))) (1 + γ₂ * c) := by
    intro γ₂ hγ₂
    refine ⟨?_, isCoerciveSelfAdjoint_id.add_smul_of_nonneg (isCoerciveSelfAdjoint_smul_id hc)
      hγ₂.le⟩
    rw [smul_smul, add_smul, one_smul]
  have h1 := hsh table1Gamma2Quarter table1Gamma2Quarter_pos
  have h2 := hsh table1Gamma2Half table1Gamma2Half_pos
  have h3 := hsh table1Gamma2ThreeQuarters table1Gamma2ThreeQuarters_pos
  exact ⟨isPositiveTypeKernel_expSumKernel_of_pos table1AQuarter_pos table1BQuarter_pos,
    isPositiveTypeKernel_expSumKernel_of_pos table1AHalf_pos table1BHalf_pos,
    isPositiveTypeKernel_expSumKernel_of_pos table1AThreeQuarters_pos table1BThreeQuarters_pos,
    h1.1, h2.1, h3.1, h1.2, h2.2, h3.2⟩

end RationalTableParameters

/-! ### 4. Initial Relaxation Data and Discrete Discrepancy Norms -/

section InitialDataAndErrorNorms

/-- Initial spatial profile `u₀(x₁, x₂) = x₁ (1 - x₁ ^ 6) x₂ (1 - x₂ ^ 6)`. -/
def modelInitialFunc (x : ℝ × ℝ) : ℝ :=
  x.1 * (1 - x.1 ^ 6) * x.2 * (1 - x.2 ^ 6)

theorem modelInitialFunc_def (x : ℝ × ℝ) :
    modelInitialFunc x = x.1 * (1 - x.1 ^ 6) * x.2 * (1 - x.2 ^ 6) := rfl

@[simp, grind =]
theorem modelInitialFunc_apply (x : ℝ × ℝ) :
    modelInitialFunc x = x.1 * (1 - x.1 ^ 6) * x.2 * (1 - x.2 ^ 6) := rfl

/-- `modelInitialFunc` vanishes identically on `frontier unitSquare2D`. -/
theorem modelInitialFunc_eq_zero_of_mem_frontier {x : ℝ × ℝ} (hx : x ∈ frontier unitSquare2D) :
    modelInitialFunc x = 0 := by
  rw [mem_frontier_unitSquare2D_iff] at hx
  rw [modelInitialFunc_apply]
  rcases hx with ⟨_, _, h | h | h | h⟩ <;> rw [h] <;> norm_num

/-- `modelInitialFunc` is strictly positive everywhere on the open unit square `unitSquare2D`. -/
theorem modelInitialFunc_pos_of_mem_unitSquare2D {x : ℝ × ℝ} (hx : x ∈ unitSquare2D) :
    0 < modelInitialFunc x := by
  rw [mem_unitSquare2D_iff] at hx
  rcases hx with ⟨hx10, hx11, hx20, hx21⟩
  have hp1 : x.1 ^ 6 < 1 := pow_lt_one₀ hx10.le hx11 (by norm_num)
  have hp2 : x.2 ^ 6 < 1 := pow_lt_one₀ hx20.le hx21 (by norm_num)
  rw [modelInitialFunc_apply]
  have h1 : 0 < 1 - x.1 ^ 6 := sub_pos.mpr hp1
  have h2 : 0 < 1 - x.2 ^ 6 := sub_pos.mpr hp2
  positivity

/-- Uniform-grid sampling of `modelInitialFunc` at the `m₁ × m₂` interior nodes of `(0, 1)²`. -/
def modelInitialGrid (m₁ m₂ : ℕ) :
    ModelGridSpace m₁ m₂ (1 / ((m₁ : ℝ) + 1)) (1 / ((m₂ : ℝ) + 1)) :=
  ⟨fun p ↦ modelInitialFunc
    (((p.1 : ℝ) + 1) / ((m₁ : ℝ) + 1), ((p.2 : ℝ) + 1) / ((m₂ : ℝ) + 1))⟩

theorem modelInitialGrid_def (m₁ m₂ : ℕ) :
    modelInitialGrid m₁ m₂ =
      ⟨fun p ↦ modelInitialFunc
        (((p.1 : ℝ) + 1) / ((m₁ : ℝ) + 1), ((p.2 : ℝ) + 1) / ((m₂ : ℝ) + 1))⟩ := rfl

@[simp, grind =]
theorem modelInitialGrid_apply (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) :
    modelInitialGrid m₁ m₂ p =
      modelInitialFunc
        (((p.1 : ℝ) + 1) / ((m₁ : ℝ) + 1), ((p.2 : ℝ) + 1) / ((m₂ : ℝ) + 1)) := rfl

/-- Every interior grid value of `modelInitialGrid m₁ m₂` is strictly positive. -/
theorem modelInitialGrid_pos (m₁ m₂ : ℕ) (p : Fin m₁ × Fin m₂) :
    0 < modelInitialGrid m₁ m₂ p := by
  rw [modelInitialGrid_apply]
  refine modelInitialFunc_pos_of_mem_unitSquare2D (mem_unitSquare2D_iff.mpr ?_)
  have h1 : (p.1 : ℝ) + 1 < (m₁ : ℝ) + 1 := by
    exact_mod_cast Nat.succ_lt_succ p.1.isLt
  have h2 : (p.2 : ℝ) + 1 < (m₂ : ℝ) + 1 := by
    exact_mod_cast Nat.succ_lt_succ p.2.isLt
  have hd1 : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
  have hd2 : (0 : ℝ) < (m₂ : ℝ) + 1 := by positivity
  exact ⟨by positivity, (div_lt_one hd1).mpr h1, by positivity, (div_lt_one hd2).mpr h2⟩

/-- For nonempty grids (`[NeZero m₁] [NeZero m₂]`), `modelInitialGrid m₁ m₂` is nonzero. -/
theorem modelInitialGrid_ne_zero (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] :
    modelInitialGrid m₁ m₂ ≠ 0 := by
  intro h
  let p₀ : Fin m₁ × Fin m₂ := (⟨0, NeZero.pos m₁⟩, ⟨0, NeZero.pos m₂⟩)
  have hpos := modelInitialGrid_pos m₁ m₂ p₀
  have h0 : modelInitialGrid m₁ m₂ p₀ = 0 := by
    rw [h, NumericalAnalysis.DiscreteL2Space.zero_apply]
  linarith

/-- Discrete $L^2$ grid discrepancy norm `‖y - yRef‖` on `DiscreteL2Space ι w`. -/
def gridErrorL2 {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    (y yRef : NumericalAnalysis.DiscreteL2Space ι w) : ℝ :=
  ‖y - yRef‖

theorem gridErrorL2_def {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    (y yRef : NumericalAnalysis.DiscreteL2Space ι w) :
    gridErrorL2 y yRef = ‖y - yRef‖ := rfl

@[simp, grind =]
theorem gridErrorL2_self {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    (y : NumericalAnalysis.DiscreteL2Space ι w) : gridErrorL2 y y = 0 := by
  rw [gridErrorL2_def, sub_self, norm_zero]

/-- Squared discrete $L^2$ discrepancy formula
`gridErrorL2 y yRef ^ 2 = w * ∑ p, (y p - yRef p) ^ 2`. -/
theorem gridErrorL2_sq_eq_sum {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    (y yRef : NumericalAnalysis.DiscreteL2Space ι w) :
    gridErrorL2 y yRef ^ 2 = w * ∑ p : ι, (y p - yRef p) ^ 2 := by
  rw [gridErrorL2_def, NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum]
  rfl

/-- Discrete $L^\infty$ grid discrepancy norm `max_p |y p - yRef p|` on a nonempty finite grid. -/
def gridErrorLinf {ι : Type*} [Fintype ι] [Nonempty ι] {w : ℝ}
    (y yRef : NumericalAnalysis.DiscreteL2Space ι w) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p ↦ |y p - yRef p|

theorem gridErrorLinf_def {ι : Type*} [Fintype ι] [Nonempty ι] {w : ℝ}
    (y yRef : NumericalAnalysis.DiscreteL2Space ι w) :
    gridErrorLinf y yRef = Finset.univ.sup' Finset.univ_nonempty fun p ↦ |y p - yRef p| := rfl

@[simp, grind =]
theorem gridErrorLinf_self {ι : Type*} [Fintype ι] [Nonempty ι] {w : ℝ}
    (y : NumericalAnalysis.DiscreteL2Space ι w) : gridErrorLinf y y = 0 := by
  rw [gridErrorLinf_def]
  simp

/-- Nonnegativity of `gridErrorLinf y yRef`. -/
theorem gridErrorLinf_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {w : ℝ}
    (y yRef : NumericalAnalysis.DiscreteL2Space ι w) : 0 ≤ gridErrorLinf y yRef := by
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  rw [gridErrorLinf_def]
  exact (abs_nonneg _).trans (Finset.le_sup' (fun p ↦ |y p - yRef p|) (Finset.mem_univ p₀))

/-- Pointwise bound `|y p - yRef p| ≤ gridErrorLinf y yRef`. -/
theorem abs_sub_le_gridErrorLinf {ι : Type*} [Fintype ι] [Nonempty ι] {w : ℝ}
    (y yRef : NumericalAnalysis.DiscreteL2Space ι w) (p : ι) :
    |y p - yRef p| ≤ gridErrorLinf y yRef := by
  rw [gridErrorLinf_def]
  exact Finset.le_sup' (fun q ↦ |y q - yRef q|) (Finset.mem_univ p)

/-- Lower bound comparing weighted $L^2$ and $L^\infty$ grid discrepancies:
`w * gridErrorLinf y yRef ^ 2 ≤ gridErrorL2 y yRef ^ 2`. -/
theorem gridErrorLinf_sq_le_gridErrorL2_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ℝ} [Fact (0 < w)] (y yRef : NumericalAnalysis.DiscreteL2Space ι w) :
    w * gridErrorLinf y yRef ^ 2 ≤ gridErrorL2 y yRef ^ 2 := by
  obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : ι ↦ |y p - yRef p|)
  have hlinf : gridErrorLinf y yRef ^ 2 = (y p₀ - yRef p₀) ^ 2 := by
    rw [gridErrorLinf_def, hp₀, sq_abs]
  have hsingle : (y p₀ - yRef p₀) ^ 2 ≤ ∑ p : ι, (y p - yRef p) ^ 2 :=
    Finset.single_le_sum (fun p _ ↦ sq_nonneg (y p - yRef p)) (Finset.mem_univ p₀)
  rw [gridErrorL2_sq_eq_sum, hlinf]
  exact mul_le_mul_of_nonneg_left hsingle (Fact.out : 0 < w).le

/-- Upper bound comparing weighted $L^2$ and $L^\infty$ grid discrepancies:
`gridErrorL2 y yRef ≤ √(card ι * w) * gridErrorLinf y yRef`. -/
theorem gridErrorL2_le_sqrt_mul_gridErrorLinf {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ℝ} [Fact (0 < w)] (y yRef : NumericalAnalysis.DiscreteL2Space ι w) :
    gridErrorL2 y yRef ≤ Real.sqrt ((Fintype.card ι : ℝ) * w) * gridErrorLinf y yRef := by
  have hw_pos : 0 < w := Fact.out
  have hsum : ∑ p : ι, (y p - yRef p) ^ 2 ≤ (Fintype.card ι : ℝ) * gridErrorLinf y yRef ^ 2 := by
    calc ∑ p : ι, (y p - yRef p) ^ 2
        = ∑ p : ι, |y p - yRef p| ^ 2 := by
          refine Finset.sum_congr rfl fun p _ ↦ (sq_abs _).symm
      _ ≤ ∑ _p : ι, gridErrorLinf y yRef ^ 2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_gridErrorLinf y yRef p) 2
      _ = (Fintype.card ι : ℝ) * gridErrorLinf y yRef ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : gridErrorL2 y yRef ^ 2 ≤
      (Real.sqrt ((Fintype.card ι : ℝ) * w) * gridErrorLinf y yRef) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), gridErrorL2_sq_eq_sum]
    calc w * ∑ p : ι, (y p - yRef p) ^ 2
        ≤ w * ((Fintype.card ι : ℝ) * gridErrorLinf y yRef ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hw_pos.le
      _ = (Fintype.card ι : ℝ) * w * gridErrorLinf y yRef ^ 2 := by ring
  have hlhs_nn : 0 ≤ gridErrorL2 y yRef := by rw [gridErrorL2_def]; exact norm_nonneg _
  have hrhs_nn : 0 ≤ Real.sqrt ((Fintype.card ι : ℝ) * w) * gridErrorLinf y yRef :=
    mul_nonneg (Real.sqrt_nonneg _) (gridErrorLinf_nonneg y yRef)
  nlinarith

/-- On uniform rectangular interior grids of `(0, 1)²` (`m₁ * h₁ < 1` and `m₂ * h₂ < 1`), the
weighted $L^2$ grid error never exceeds the $L^\infty$ grid error:
`gridErrorL2 y yRef ≤ gridErrorLinf y yRef`. -/
theorem gridErrorL2_le_gridErrorLinf_unitSquare (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂]
    (y yRef : ModelGridSpace m₁ m₂ (1 / ((m₁ : ℝ) + 1)) (1 / ((m₂ : ℝ) + 1))) :
    gridErrorL2 y yRef ≤ gridErrorLinf y yRef := by
  have h1 : (m₁ : ℝ) * (1 / ((m₁ : ℝ) + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  have h2 : (m₂ : ℝ) * (1 / ((m₂ : ℝ) + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hprod : (Fintype.card (Fin m₁ × Fin m₂) : ℝ) *
      ((1 / ((m₁ : ℝ) + 1)) * (1 / ((m₂ : ℝ) + 1))) ≤ 1 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    calc ((m₁ : ℝ) * m₂) * ((1 / ((m₁ : ℝ) + 1)) * (1 / ((m₂ : ℝ) + 1)))
        = ((m₁ : ℝ) * (1 / ((m₁ : ℝ) + 1))) * ((m₂ : ℝ) * (1 / ((m₂ : ℝ) + 1))) := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hsqrt : Real.sqrt ((Fintype.card (Fin m₁ × Fin m₂) : ℝ) *
      ((1 / ((m₁ : ℝ) + 1)) * (1 / ((m₂ : ℝ) + 1)))) ≤ 1 :=
    (Real.sqrt_le_sqrt hprod).trans_eq Real.sqrt_one
  exact (gridErrorL2_le_sqrt_mul_gridErrorLinf y yRef).trans
    (mul_le_of_le_one_left (gridErrorLinf_nonneg y yRef) hsqrt)

end InitialDataAndErrorNorms

/-! ### 5. Joint Intended-Domain Instantiation and Continuous-Time Trajectory Witness -/

section BenchmarkInstantiation

/-- Uniform step size `1 / 64` for the 64-interval benchmark discretization (`m = 63` interior
nodes per coordinate). -/
abbrev sec5MeshStep : ℝ := 1 / ((63 : ℝ) + 1)

/-- Weighted discrete $L^2$ space on the `63 × 63` (`3969`-node) uniform benchmark grid. -/
abbrev Sec5GridSpace := ModelGridSpace 63 63 sec5MeshStep sec5MeshStep

/-- Mesh-area positivity instance for the 64-interval uniform grid `sec5MeshStep`. -/
instance instFactSec5MeshArea : Fact (0 < sec5MeshStep * sec5MeshStep) := by
  have h : 0 < sec5MeshStep := by dsimp [sec5MeshStep]; positivity
  exact ⟨mul_pos h h⟩

/-- Joint intended-domain non-vacuity instantiation of the continuous stability theory, local
exponential-sum and vector-Cauchy transformations, and unconditionally stable componentwise and
vector two-level difference schemes on the `N₁ = N₂ = 64` (`m₁ = m₂ = 63`, `3969`-node) 2D
Dirichlet Laplacian benchmark
(`c = 1`, `α = 1/2`, `δ = 1`, `m = 10`, `u₀ = modelInitialGrid 63 63`). -/
theorem section5_model_problem_instantiation :
    let A := modelGridLaplacian 63 63 sec5MeshStep sec5MeshStep
    let B : Sec5GridSpace →L[ℝ] Sec5GridSpace := 1
    let C : Sec5GridSpace →L[ℝ] Sec5GridSpace := (1 : ℝ) • 1
    let B_shift := B + table1Gamma2Half • C
    let νA := dirichletLaplacian2DCoerciveConst 63 63 sec5MeshStep sec5MeshStep
    let u₀ := modelInitialGrid 63 63
    sec5MeshStep = 1 / 64 ∧ Fintype.card (Fin 63 × Fin 63) = 3969 ∧
      u₀ ≠ 0 ∧ A u₀ ≠ 0 ∧
      IsCoerciveSelfAdjoint A νA ∧ 0 < νA ∧
      IsCoerciveSelfAdjoint B 1 ∧ IsCoerciveSelfAdjoint C 1 ∧
      IsCoerciveSelfAdjoint B_shift (1 + table1Gamma2Half * 1) ∧
      MeasureTheory.IsPositiveTypeKernel (fractionalKernel (1 / 2) 1) ∧
      (∀ u : ℝ → Sec5GridSpace,
        IsDerivativeMemorySol B C A (fractionalKernel (1 / 2) 1) (fun _ ↦ 0) u₀ u →
        ∀ t > 0, A.deformedNorm (u t) ^ 2 ≤ A.deformedNorm u₀ ^ 2) ∧
      (∀ i : Fin 10, 0 < table1AHalf i) ∧ (∀ i : Fin 10, 0 < table1BHalf i) ∧
      MeasureTheory.IsPositiveTypeKernel (expSumKernel 10 table1AHalf table1BHalf) ∧
      (∀ f : ℝ → Sec5GridSpace, ∀ v : ℝ → Sec5GridSpace, ∀ vAux : Fin 10 → ℝ → Sec5GridSpace,
        (IsDerivativeMemorySol B_shift C A (expSumKernel 10 table1AHalf table1BHalf) f u₀ v ↔
          ∃ wAux, IsLocalAuxSystem B_shift C A 10 table1AHalf table1BHalf f u₀ v wAux) ∧
        (IsLocalAuxSystem B_shift C A 10 table1AHalf table1BHalf f u₀ v vAux ↔
          IsLocalTransformedSystem B_shift C A 10 table1AHalf table1BHalf f u₀ v vAux) ∧
        (IsVectorCauchySol B_shift C A 10 table1AHalf table1BHalf f u₀
            (fun t ↦ blockVec 10 (v t) (fun i ↦ vAux i t)) ↔
          IsLocalTransformedSystem B_shift C A 10 table1AHalf table1BHalf f u₀ v vAux)) ∧
      (∀ v : ℝ → Sec5GridSpace, ∀ vAux : Fin 10 → ℝ → Sec5GridSpace,
        IsLocalTransformedSystem B_shift C A 10 table1AHalf table1BHalf (fun _ ↦ 0) u₀ v vAux →
        ∀ t > 0,
          A.deformedNorm (v t) ^ 2 + ∑ i : Fin 10, table1AHalf i * C.deformedNorm (vAux i t) ^ 2 ≤
            A.deformedNorm u₀ ^ 2) ∧
      (∀ v : ℝ → Sec5GridSpace,
        (DifferentiableOn ℝ v (Set.Ici 0) ∧ ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0) ∧
          v 0 = u₀ ∧ ∀ t > 0, B (derivWithin v (Set.Ici 0) t) +
            table1Gamma2Half • C (derivWithin v (Set.Ici 0) t) +
            (∫ s in (0 : ℝ)..t, (0 + expSumKernel 10 table1AHalf table1BHalf (t - s)) •
              C (derivWithin v (Set.Ici 0) s)) + A (v t) = 0) →
        ∀ t > 0,
          A.deformedNorm (v t) ^ 2 +
            ∑ i : Fin 10,
              table1AHalf i * C.deformedNorm (auxMemoryFunc (table1BHalf i) v (Set.Ici 0) t) ^ 2 ≤
            A.deformedNorm u₀ ^ 2) ∧
      (∀ σ : ℝ, 1 / 2 ≤ σ → ∀ τ > 0,
        (∃! sol : (ℕ → Sec5GridSpace) × (Fin 10 → ℕ → Sec5GridSpace),
          IsComponentTwoLevelScheme B_shift C A 10 table1AHalf table1BHalf
            σ τ (fun _ ↦ 0) u₀ sol.1 sol.2) ∧
        (∃! Y : ℕ → DirectSumSpace Sec5GridSpace 10,
          IsVectorTwoLevelScheme B_shift C A 10 table1AHalf table1BHalf
            σ τ (fun _ ↦ 0) u₀ Y) ∧
        (∀ y : ℕ → Sec5GridSpace, ∀ yAux : Fin 10 → ℕ → Sec5GridSpace,
          IsComponentTwoLevelScheme B_shift C A 10 table1AHalf table1BHalf
            σ τ (fun _ ↦ 0) u₀ y yAux →
          ∀ n : ℕ,
            A.deformedNorm (y (n + 1)) ^ 2 +
              ∑ i : Fin 10, table1AHalf i * C.deformedNorm (yAux i (n + 1)) ^ 2 ≤
              A.deformedNorm u₀ ^ 2) ∧
        (∀ Y : ℕ → DirectSumSpace Sec5GridSpace 10,
          IsVectorTwoLevelScheme B_shift C A 10 table1AHalf table1BHalf
            σ τ (fun _ ↦ 0) u₀ Y →
          ∀ n : ℕ,
            (blockOpA A C 10 table1AHalf).deformedNorm (Y (n + 1)) ^ 2 ≤
              A.deformedNorm u₀ ^ 2)) := by
  intro A B C B_shift νA u₀
  have hh_eq : sec5MeshStep = 1 / 64 := by dsimp [sec5MeshStep]; norm_num
  have hh_pos : 0 < sec5MeshStep := by rw [hh_eq]; norm_num
  have hcard : Fintype.card (Fin 63 × Fin 63) = 3969 := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hu₀_ne : u₀ ≠ 0 := modelInitialGrid_ne_zero 63 63
  have hA : IsCoerciveSelfAdjoint A νA :=
    isCoerciveSelfAdjoint_modelGridLaplacian 63 63 sec5MeshStep sec5MeshStep hh_pos hh_pos
  have hνA_pos : 0 < νA := hA.pos
  have hAu₀_ne : A u₀ ≠ 0 := by
    intro h0
    have hn_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hu₀_ne)
    have hcoer := hA.coercive u₀
    rw [h0, inner_zero_left] at hcoer
    exact not_le_of_gt (mul_pos hνA_pos hn_pos) hcoer
  have hB : IsCoerciveSelfAdjoint B 1 := isCoerciveSelfAdjoint_id
  have hC : IsCoerciveSelfAdjoint C 1 := isCoerciveSelfAdjoint_smul_id one_pos
  have hB_shift : IsCoerciveSelfAdjoint B_shift (1 + table1Gamma2Half * 1) :=
    hB.add_smul_of_nonneg hC table1Gamma2Half_pos.le
  have hk_frac : MeasureTheory.IsPositiveTypeKernel (fractionalKernel (1 / 2) 1) :=
    isPositiveTypeKernel_fractionalKernel (by norm_num) (by norm_num) zero_le_one
  have hk_exp : MeasureTheory.IsPositiveTypeKernel (expSumKernel 10 table1AHalf table1BHalf) :=
    isPositiveTypeKernel_expSumKernel_of_pos table1AHalf_pos table1BHalf_pos
  refine ⟨hh_eq, hcard, hu₀_ne, hAu₀_ne, hA, hνA_pos, hB, hC, hB_shift, hk_frac, ?_,
    table1AHalf_pos, table1BHalf_pos, hk_exp, ?_, ?_, ?_, ?_⟩
  · intro u hsol t ht
    have he := deformedNorm_sq_le_of_isDerivativeMemorySol hA hB hC hk_frac hsol ht
    rw [ContinuousLinearMap.deformedNorm_zero, zero_pow (by norm_num : 2 ≠ 0),
      intervalIntegral.integral_zero, mul_zero, add_zero] at he
    exact he
  · intro f v vAux
    exact ⟨isDerivativeMemorySol_iff_exists_isLocalAuxSystem,
      isLocalAuxSystem_iff_isLocalTransformedSystem (fun i ↦ (table1BHalf_pos i).ne'),
      isVectorCauchySol_blockVec_iff hC table1AHalf_pos table1BHalf_pos⟩
  · intro v vAux hsol t ht
    have he := localTransformedSystem_energy_le hA hB_shift hC table1AHalf_pos table1BHalf_pos
      hsol ht
    rw [ContinuousLinearMap.deformedNorm_zero, zero_pow (by norm_num : 2 ≠ 0),
      intervalIntegral.integral_zero, mul_zero, add_zero] at he
    exact he
  · intro v hsol t ht
    have hsol' : DifferentiableOn ℝ v (Set.Ici 0) ∧
        ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0) ∧ v 0 = u₀ ∧
        ∀ s > 0, B (derivWithin v (Set.Ici 0) s) +
          table1Gamma2Half • C (derivWithin v (Set.Ici 0) s) +
          (∫ r in (0 : ℝ)..s,
            ((0 : ℝ) + expSumKernel 10 table1AHalf table1BHalf (s - r)) •
              C (derivWithin v (Set.Ici 0) r)) + A (v s) = (fun _ ↦ (0 : Sec5GridSpace)) s :=
      ⟨hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2⟩
    have he := generalizedExpSumSol_energy_le hA hB hC table1AHalf_pos table1BHalf_pos
      le_rfl table1Gamma2Half_pos.le hsol' ht
    have hA0 : A + (0 : ℝ) • C = A := by rw [zero_smul ℝ C, add_zero]
    have hf0 : (0 : Sec5GridSpace) + (0 : ℝ) • C u₀ = 0 := by rw [zero_smul ℝ (C u₀), add_zero]
    rw [hA0, hf0, ContinuousLinearMap.deformedNorm_zero, zero_pow (by norm_num : 2 ≠ 0),
      intervalIntegral.integral_zero, mul_zero, add_zero] at he
    exact he
  · intro σ hσ τ hτ
    have hσ_nn : 0 ≤ σ := by linarith
    refine ⟨existsUnique_isComponentTwoLevelScheme (fun _ ↦ 0) u₀ hA hB_shift hC hσ_nn hτ
        table1AHalf_pos table1BHalf_pos,
      existsUnique_isVectorTwoLevelScheme (fun _ ↦ 0) u₀ hA hB_shift hC hσ_nn hτ
        table1AHalf_pos table1BHalf_pos, ?_, ?_⟩
    · intro y yAux hsch n
      have he := deformedNorm_sq_add_sum_le_of_isComponentTwoLevelScheme hsch hσ hτ hA hB_shift hC
        table1AHalf_pos table1BHalf_pos n
      rw [ContinuousLinearMap.deformedNorm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
        Finset.sum_const_zero, mul_zero, add_zero] at he
      exact he
    · intro Y hsch n
      have he := blockOpA_deformedNorm_sq_le_of_isVectorTwoLevelScheme hsch hσ hτ hA hB_shift hC
        table1AHalf_pos table1BHalf_pos n
      rw [ContinuousLinearMap.deformedNorm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
        Finset.sum_const_zero, mul_zero, add_zero] at he
      exact he

private lemma integral_fractional_half_exp_neg {H₀ : Type*} [NormedAddCommGroup H₀]
    [NormedSpace ℝ H₀] [CompleteSpace H₀] (u₀ : H₀) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, fractionalKernel (1 / 2) 1 (t - s) • (-Real.exp (-s) • u₀) =
      (-((Real.Gamma (1 / 2))⁻¹ * 2 * Real.sqrt t * Real.exp (-t))) • u₀ := by
  have heq : (fun s : ℝ ↦ fractionalKernel (1 / 2) 1 (t - s) • (-Real.exp (-s) • u₀)) =
      fun s ↦ (-((Real.Gamma (1 / 2))⁻¹ * Real.exp (-t)) * (t - s) ^ (-(1 / 2 : ℝ))) • u₀ := by
    ext s; rw [smul_smul, fractionalKernel_apply]
    have hgam : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hexp : Real.exp (-(1 : ℝ) * (t - s)) * Real.exp (-s) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hgam]; congr 1
    calc (Real.Gamma (1 / 2))⁻¹ * (t - s) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(1 : ℝ) * (t - s)) * -Real.exp (-s)
        = -((Real.Gamma (1 / 2))⁻¹ * (t - s) ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-(1 : ℝ) * (t - s)) * Real.exp (-s))) := by ring
      _ = -((Real.Gamma (1 / 2))⁻¹ * Real.exp (-t)) * (t - s) ^ (-(1 / 2 : ℝ)) := by
          rw [hexp]; ring
  have hcomp : ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) =
      ∫ r in (0 : ℝ)..t, r ^ (-(1 / 2 : ℝ)) := by
    have h := intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) t
      (a := (0 : ℝ)) (b := t)
    simpa only [sub_zero, sub_self] using h
  have hrpow : ∫ r in (0 : ℝ)..t, r ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt t := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
      ← Real.sqrt_eq_rpow]
    ring
  rw [heq, intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, hcomp, hrpow]
  congr 1; ring

/-- Explicit continuous-time non-constant 3969-dimensional trajectory witness on the `63 × 63`
interior Dirichlet Laplacian grid (`h = 1/64`, `u₀ = modelInitialGrid 63 63 ≠ 0`):
`v(t) = exp (-t) • u₀` with closed-form forcing functions `fExp` and `fFrac` simultaneously
inhabits `IsDerivativeMemorySol`, `IsLocalAuxSystem`, `IsLocalTransformedSystem`, and
`IsVectorCauchySol`, satisfying the continuous-time stability estimates. -/
theorem section5_grid_trajectory_witness :
    let A := modelGridLaplacian 63 63 sec5MeshStep sec5MeshStep
    let B : Sec5GridSpace →L[ℝ] Sec5GridSpace := 1
    let C : Sec5GridSpace →L[ℝ] Sec5GridSpace := (1 : ℝ) • 1
    let B_shift := B + table1Gamma2Half • C
    let u₀ := modelInitialGrid 63 63
    let v : ℝ → Sec5GridSpace := fun t ↦ Real.exp (-t) • u₀
    let vAux : Fin 10 → ℝ → Sec5GridSpace := fun i t ↦
      ((Real.exp (-table1BHalf i * t) - Real.exp (-t)) / (table1BHalf i - 1)) • u₀
    let fExp : ℝ → Sec5GridSpace := fun t ↦
      (-(1 + table1Gamma2Half) * Real.exp (-t) +
        ∑ i : Fin 10, table1AHalf i *
          ((Real.exp (-table1BHalf i * t) - Real.exp (-t)) / (table1BHalf i - 1))) • u₀ +
        Real.exp (-t) • A u₀
    let fFrac : ℝ → Sec5GridSpace := fun t ↦
      (-Real.exp (-t) - (Real.Gamma (1 / 2))⁻¹ * 2 * Real.sqrt t * Real.exp (-t)) • u₀ +
        Real.exp (-t) • A u₀
    u₀ ≠ 0 ∧ v 0 ≠ v 1 ∧
      IsDerivativeMemorySol B_shift C A (expSumKernel 10 table1AHalf table1BHalf) fExp u₀ v ∧
      IsLocalAuxSystem B_shift C A 10 table1AHalf table1BHalf fExp u₀ v vAux ∧
      IsLocalTransformedSystem B_shift C A 10 table1AHalf table1BHalf fExp u₀ v vAux ∧
      IsVectorCauchySol B_shift C A 10 table1AHalf table1BHalf fExp u₀
        (fun t ↦ blockVec 10 (v t) (fun i ↦ vAux i t)) ∧
      IsDerivativeMemorySol B C A (fractionalKernel (1 / 2) 1) fFrac u₀ v ∧
      (∀ t > 0, A.deformedNorm (v t) ^ 2 ≤ A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (fFrac s) ^ 2) ∧
      (∀ t > 0, A.deformedNorm (v t) ^ 2 +
        ∑ i : Fin 10, table1AHalf i * C.deformedNorm (vAux i t) ^ 2 ≤
        A.deformedNorm u₀ ^ 2 +
          (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B_shift).deformedNorm (fExp s) ^ 2) := by
  intro A B C B_shift u₀ v vAux fExp fFrac
  have hh_pos : 0 < sec5MeshStep := by dsimp [sec5MeshStep]; norm_num
  have hA :
      IsCoerciveSelfAdjoint A (dirichletLaplacian2DCoerciveConst 63 63 sec5MeshStep sec5MeshStep) :=
    isCoerciveSelfAdjoint_modelGridLaplacian 63 63 sec5MeshStep sec5MeshStep hh_pos hh_pos
  have hB : IsCoerciveSelfAdjoint B 1 := isCoerciveSelfAdjoint_id
  have hC : IsCoerciveSelfAdjoint C 1 := isCoerciveSelfAdjoint_smul_id one_pos
  have hB_shift : IsCoerciveSelfAdjoint B_shift (1 + table1Gamma2Half * 1) :=
    hB.add_smul_of_nonneg hC table1Gamma2Half_pos.le
  have hu₀_ne : u₀ ≠ 0 := modelInitialGrid_ne_zero 63 63
  have hv_ne : v 0 ≠ v 1 := by
    intro heq
    have h1 : (1 - Real.exp (-1)) • u₀ = 0 := by
      have hv0 : v 0 = u₀ := by simp [v]
      have hv1 : v 1 = Real.exp (-1) • u₀ := rfl
      rw [sub_smul, one_smul, ← hv1, ← hv0, heq, sub_self]
    rcases smul_eq_zero.mp h1 with hcoef | hu0
    · linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    · exact hu₀_ne hu0
  have hv_hasDeriv : ∀ t : ℝ, HasDerivAt v (-Real.exp (-t) • u₀) t := fun t ↦ by
    simpa [v, one_mul] using (hasDerivAt_exp_neg_mul 1 t).smul_const u₀
  have hv_diff : DifferentiableOn ℝ v (Set.Ici 0) :=
    fun t _ ↦ (hv_hasDeriv t).differentiableAt.differentiableWithinAt
  have hv'_eq : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin v (Set.Ici 0) t = -Real.exp (-t) • u₀ :=
    fun t ht ↦ (hv_hasDeriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hv'_cont : ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ -Real.exp (-t) • u₀).continuousOn).congr
      (fun t ht ↦ hv'_eq t ht)
  have hvAux_hasDeriv : ∀ (i : Fin 10) (t : ℝ), HasDerivAt (vAux i)
      (((-table1BHalf i * Real.exp (-table1BHalf i * t) + Real.exp (-t)) /
        (table1BHalf i - 1)) • u₀) t := fun i t ↦ by
    have h1 := hasDerivAt_exp_neg_mul (table1BHalf i) t
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [one_mul] using hasDerivAt_exp_neg_mul 1 t
    convert ((h1.sub h2).div_const (table1BHalf i - 1)).smul_const u₀ using 2; ring
  have hvAux_diff : ∀ i : Fin 10, DifferentiableOn ℝ (vAux i) (Set.Ici 0) :=
    fun i t _ ↦ (hvAux_hasDeriv i t).differentiableAt.differentiableWithinAt
  have hvAux'_eq : ∀ (i : Fin 10), ∀ t ∈ Set.Ici (0 : ℝ),
      derivWithin (vAux i) (Set.Ici 0) t =
        ((-table1BHalf i * Real.exp (-table1BHalf i * t) + Real.exp (-t)) /
          (table1BHalf i - 1)) • u₀ :=
    fun i t ht ↦ (hvAux_hasDeriv i t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hvAux'_cont : ∀ i : Fin 10, ContinuousOn (derivWithin (vAux i) (Set.Ici 0)) (Set.Ici 0) :=
    fun i ↦ ((by fun_prop : Continuous fun t : ℝ ↦
      ((-table1BHalf i * Real.exp (-table1BHalf i * t) + Real.exp (-t)) /
        (table1BHalf i - 1)) • u₀).continuousOn).congr (fun t ht ↦ hvAux'_eq i t ht)
  have hB_act : ∀ t : ℝ, B_shift (-Real.exp (-t) • u₀) =
      (-(1 + table1Gamma2Half) * Real.exp (-t)) • u₀ := fun t ↦ by
    dsimp [B_shift, B, C]
    rw [add_apply, smul_apply, smul_apply, one_apply_eq_self, one_smul]; module
  have hsum_act : ∀ t : ℝ, (∑ i : Fin 10, table1AHalf i • C (vAux i t)) =
      (∑ i : Fin 10, table1AHalf i *
        ((Real.exp (-table1BHalf i * t) - Real.exp (-t)) / (table1BHalf i - 1))) • u₀ := fun t ↦ by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [C, vAux]; rw [smul_apply, one_apply_eq_self, one_smul, smul_smul]
  have hA_act : ∀ t : ℝ, A (v t) = Real.exp (-t) • A u₀ := fun t ↦ by dsimp [v]; rw [map_smul]
  have haux_exp : IsLocalAuxSystem B_shift C A 10 table1AHalf table1BHalf fExp u₀ v vAux := by
    rw [isLocalAuxSystem_iff]
    refine ⟨hv_diff, hv'_cont, hvAux_diff, hvAux'_cont, by simp [v], fun i ↦ by simp [vAux],
      fun t ht ↦ ?_, fun i t ht ↦ ?_⟩
    · rw [hv'_eq t ht.le, hB_act t, hsum_act t, hA_act t, ← add_smul]
    · rw [hvAux'_eq i t ht.le, hv'_eq t ht.le]
      dsimp only [vAux]; rw [smul_smul, ← add_smul, ← sub_smul]
      have hne : table1BHalf i - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_table1BHalf i).ne'
      have hcoef : (-table1BHalf i * Real.exp (-table1BHalf i * t) + Real.exp (-t)) /
            (table1BHalf i - 1) +
          table1BHalf i * ((Real.exp (-table1BHalf i * t) - Real.exp (-t)) /
            (table1BHalf i - 1)) - (-Real.exp (-t)) = 0 := by field_simp [hne]; ring
      rw [hcoef, zero_smul]
  have hsol_exp : IsDerivativeMemorySol B_shift C A (expSumKernel 10 table1AHalf table1BHalf)
      fExp u₀ v := haux_exp.isDerivativeMemorySol
  have htrans_exp : IsLocalTransformedSystem B_shift C A 10 table1AHalf table1BHalf
      fExp u₀ v vAux :=
    (isLocalAuxSystem_iff_isLocalTransformedSystem (fun i ↦ (table1BHalf_pos i).ne')).mp haux_exp
  have hvec_exp : IsVectorCauchySol B_shift C A 10 table1AHalf table1BHalf fExp u₀
      (fun t ↦ blockVec 10 (v t) (fun i ↦ vAux i t)) :=
    htrans_exp.isVectorCauchySol (fun i ↦ (table1BHalf_pos i).ne')
  have hsol_frac : IsDerivativeMemorySol B C A (fractionalKernel (1 / 2) 1) fFrac u₀ v := by
    rw [isDerivativeMemorySol_iff]
    refine ⟨hv_diff, hv'_cont, by simp [v], fun t ht ↦ ?_⟩
    have hcongr : (∫ s in (0 : ℝ)..t, fractionalKernel (1 / 2) 1 (t - s) •
        C (derivWithin v (Set.Ici 0) s)) =
        ∫ s in (0 : ℝ)..t, fractionalKernel (1 / 2) 1 (t - s) • (-Real.exp (-s) • u₀) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht.le] at hs; rw [hv'_eq s hs.1]
        dsimp [C]; rw [smul_apply, one_apply_eq_self, one_smul]
    rw [hv'_eq t ht.le, hcongr, integral_fractional_half_exp_neg u₀ t, hA_act t]
    dsimp [B, C, fFrac]; rw [one_apply_eq_self, ← add_smul]; congr 2
  have hk_frac : MeasureTheory.IsPositiveTypeKernel (fractionalKernel (1 / 2) 1) :=
    isPositiveTypeKernel_fractionalKernel (by norm_num) (by norm_num) zero_le_one
  refine ⟨hu₀_ne, hv_ne, hsol_exp, haux_exp, htrans_exp, hvec_exp, hsol_frac,
    fun t ht ↦ deformedNorm_sq_le_of_isDerivativeMemorySol hA hB hC hk_frac hsol_frac ht,
    fun t ht ↦ localTransformedSystem_energy_le hA hB_shift hC table1AHalf_pos table1BHalf_pos
      htrans_exp ht⟩

end BenchmarkInstantiation

end Papers.arxiv_2111_05121
