module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre M. Tartakovsky, "Time-dependent stochastic basis adaptation for uncertainty
   quantification", arXiv:2103.03316 (v1, 2021-03-04), https://arxiv.org/abs/2103.03316.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Process.LaplaceMixtureCovariance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2103_03316.LinearDiffusionDD

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Diffusion Energy Dissipation and Benchmark Specification (`arXiv:2103.03316`, §5.1)

Formalization of the global $L^2$ energy dissipation contraction and Section 5.1 benchmark
specification from Tipireddy, Stinis, and Tartakovsky (*Time-dependent stochastic basis adaptation
for uncertainty quantification*, `arXiv:2103.03316`, 2021-03-04):
- Spatial Dirichlet integration by parts (`integral_mul_deriv_flux_eq_neg_dirichletEnergy`,
  `integral_mul_deriv_flux_nonpos`) and dynamic $L^2$ energy decay
  (`hasDerivAt_l2_energy_linearDiffusion_diff`, §5.1 line 320).
- Section 5.1 Dirichlet BCs (`linearBenchmarkLeftBC`, `linearBenchmarkRightBC`), piecewise
  initial condition (`linearBenchmarkInit`), Figure 1 four-subdomain partition of `(0, 1]`
  (`linearBenchmarkFourSubdomains`, `linearBenchmarkNodes`), log-normal diffusivity moments and
  exponential covariance kernel (`linearBenchmarkMeanA`, `linearBenchmarkStdA`,
  `linearBenchmarkCorrLen`, `linearBenchmarkExpCorr`, `isCovarianceKernel_linearBenchmarkExpCorr`,
  `linearBenchmark_lognormal_moments`, `exists_linearBenchmark_lognormal_process`).
- Exact harmonic-resistance steady state (`linearDiffusionSteadyStateOn`,
  `linearDiffusionSteadyState`, `isLinearDiffusionSol_steadyStateOn`,
  `isLinearDiffusionSol_steadyState`).

## Source correspondence

- `main.tex`, Section 5.1 (lines 276–321):
  Eq. (26), Eq. (27), Figure 1 four-subdomain partition, lognormal parameters, steady-state
  contraction.

## Formalization Notes

- **Section 5.1 (`main.tex` line 296) — Exponential correlation kernel on the Gaussian log-field**:
  Section 5.1 specifies $a(x, \omega) = \exp[g(x, \omega)]$ with mean $a_0 = 0.5$, standard
  deviation $\sigma_a = 0.25$, and correlation length $0.2$ without naming the kernel family or
  whether $0.2$ parametrizes $C_g$ or $C_a$. Matching Section 5.2 (`main.tex` line 403), we model
  the Gaussian log-field $g$ with the exponential covariance kernel
  $C_g(x_1, x_2) = \log(5/4) \exp(-|x_1 - x_2| / 0.2)$ (`linearBenchmarkExpCorr`), which yields
  exact marginal mean $a_0 = 0.5$ and standard deviation $\sigma_a = 0.25$
  (`exists_linearBenchmark_lognormal_process`) and induces the exact log-normal covariance
  $\mathrm{Cov}[a(x_1), a(x_2)] = 0.25 (\exp(C_g(x_1, x_2)) - 1)$
  (`linearBenchmark_lognormal_cov`).
- **Section 5.1 (`main.tex` lines 277, 293) — Four-subdomain partition of $(0, 1)$ vs. $(0, 1]$**:
  `linearBenchmarkFourSubdomains` uses uniform half-open intervals $(s/4, (s+1)/4]$ for exact
  pairwise disjointness over $(0, 1]$, while `linearBenchmarkFourSubdomainsOpen` replaces the last
  piece by $(3/4, 1)$ for an exact pairwise-disjoint partition of the open domain $(0, 1)$
  (`iUnion_linearBenchmarkFourSubdomainsOpen`), agreeing with `linearBenchmarkFourSubdomains` under
  restricted Lebesgue measure (`volume_restrict_linearBenchmarkFourSubdomainsOpen_eq`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2103_03316

/-! ### Energy dissipation for linear 1D diffusion (contraction toward steady state, §5.1) -/

section EnergyDissipation

/-- Spatial integration-by-parts energy identity for a homogeneous-Dirichlet solution difference
`w(x) = u₁(t, x) - u₂(t, x)` on `[xL, xR]`:
`\int_{xL}^{xR} w(x) (∂_x (a(x) w'(x))) dx = - \int_{xL}^{xR} a(x) (w'(x))^2 dx`. -/
theorem integral_mul_deriv_flux_eq_neg_dirichletEnergy
    (xL xR : ℝ) (a w : ℝ → ℝ)
    (hw : ∀ x ∈ uIcc xL xR, DifferentiableAt ℝ w x)
    (hq : ∀ x ∈ uIcc xL xR, DifferentiableAt ℝ (fun y ↦ a y * deriv w y) x)
    (hInt1 : IntervalIntegrable (fun x ↦ deriv w x * (a x * deriv w x)) volume xL xR)
    (hInt2 : IntervalIntegrable (fun x ↦ w x * deriv (fun y ↦ a y * deriv w y) x) volume xL xR)
    (hBC_L : w xL = 0) (hBC_R : w xR = 0) :
    ∫ x in xL..xR, w x * deriv (fun y ↦ a y * deriv w y) x =
      -(∫ x in xL..xR, a x * (deriv w x) ^ 2) := by
  have hprod : ∀ x ∈ uIcc xL xR,
      HasDerivAt (fun y ↦ w y * (a y * deriv w y))
        (deriv w x * (a x * deriv w x) + w x * deriv (fun y ↦ a y * deriv w y) x) x :=
    fun x hx ↦ (hw x hx).hasDerivAt.mul (hq x hx).hasDerivAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hInt1.add hInt2)
  rw [hBC_R, hBC_L, zero_mul, zero_mul, sub_self] at hftc
  rw [intervalIntegral.integral_add hInt1 hInt2] at hftc
  have hrew : ∫ x in xL..xR, deriv w x * (a x * deriv w x) =
      ∫ x in xL..xR, a x * (deriv w x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hrew] at hftc
  linarith

/-- Nonpositivity of the spatial energy dissipation rate for `a(x) ≥ 0` and `xL ≤ xR`:
`\int_{xL}^{xR} w(x) ∂_x(a(x) w'(x)) dx ≤ 0`. -/
theorem integral_mul_deriv_flux_nonpos
    (xL xR : ℝ) (hLR : xL ≤ xR) (a w : ℝ → ℝ)
    (ha : ∀ x ∈ Icc xL xR, 0 ≤ a x)
    (hw : ∀ x ∈ uIcc xL xR, DifferentiableAt ℝ w x)
    (hq : ∀ x ∈ uIcc xL xR, DifferentiableAt ℝ (fun y ↦ a y * deriv w y) x)
    (hInt1 : IntervalIntegrable (fun x ↦ deriv w x * (a x * deriv w x)) volume xL xR)
    (hInt2 : IntervalIntegrable (fun x ↦ w x * deriv (fun y ↦ a y * deriv w y) x) volume xL xR)
    (hBC_L : w xL = 0) (hBC_R : w xR = 0) :
    ∫ x in xL..xR, w x * deriv (fun y ↦ a y * deriv w y) x ≤ 0 := by
  rw [integral_mul_deriv_flux_eq_neg_dirichletEnergy xL xR a w hw hq hInt1 hInt2 hBC_L hBC_R]
  have hnonneg : 0 ≤ ∫ x in xL..xR, a x * (deriv w x) ^ 2 := by
    refine intervalIntegral.integral_nonneg hLR fun x hx ↦ ?_
    exact mul_nonneg (ha x hx) (sq_nonneg _)
  linarith

/-- **Dynamic $L^2$ Energy Dissipation Contraction** (Section 5.1, line 320):
for two classical solutions `u₁, u₂` of `IsLinearDiffusionSol` on `I × (xL, xR)` sharing the
same diffusivity `a(x) ≥ 0`, forcing `f(t, x)`, and Dirichlet boundary values `(gL, gR)`, let
`w(t, x) = u₁(t, x) - u₂(t, x)`. At any time `t₀` whose neighborhood `s` lies in `I` (with
standard spatial endpoint differentiability and dominated time-derivative integrability on `s`),
the $L^2$ energy `E(t) = (1 / 2) * ∫ x in xL..xR, (w t x)^2` satisfies
`dE/dt(t₀) = - ∫ x in xL..xR, a(x) * (∂_x w(t₀, x))^2 ≤ 0`. -/
theorem hasDerivAt_l2_energy_linearDiffusion_diff
    {I s : Set ℝ} {t₀ xL xR : ℝ} (hLR : xL ≤ xR) (hs : s ∈ 𝓝 t₀) (hsI : s ⊆ I)
    {a : ℝ → ℝ} (ha : ∀ x ∈ Icc xL xR, 0 ≤ a x)
    {f : ℝ → ℝ → ℝ} {gL gR uInit₁ uInit₂ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsLinearDiffusionSol I xL xR a f gL gR uInit₁ u₁)
    (hu₂ : IsLinearDiffusionSol I xL xR a f gL gR uInit₂ u₂)
    (hwBdyDiff : ∀ x ∈ ({xL, xR} : Set ℝ),
      DifferentiableAt ℝ (fun y ↦ u₁ t₀ y - u₂ t₀ y) x ∧
      DifferentiableAt ℝ (fun y ↦ a y * deriv (fun z ↦ u₁ t₀ z - u₂ t₀ z) y) x)
    (hInt1 : IntervalIntegrable
      (fun x ↦ deriv (fun y ↦ u₁ t₀ y - u₂ t₀ y) x *
        (a x * deriv (fun y ↦ u₁ t₀ y - u₂ t₀ y) x)) volume xL xR)
    (hInt2 : IntervalIntegrable
      (fun x ↦ (u₁ t₀ x - u₂ t₀ x) *
        deriv (fun y ↦ a y * deriv (fun z ↦ u₁ t₀ z - u₂ t₀ z) y) x) volume xL xR)
    {bound : ℝ → ℝ} (hBoundInt : IntervalIntegrable bound volume xL xR)
    (hBound : ∀ᵐ x ∂volume, x ∈ uIoc xL xR → ∀ t ∈ s,
      ‖(u₁ t x - u₂ t x) * deriv (fun τ ↦ u₁ τ x - u₂ τ x) t‖ ≤ bound x)
    (hDerivMeas : AEStronglyMeasurable
      (fun x ↦ (u₁ t₀ x - u₂ t₀ x) * deriv (fun τ ↦ u₁ τ x - u₂ τ x) t₀)
      (volume.restrict (uIoc xL xR))) :
    HasDerivAt
      (fun t ↦ (1 / 2 : ℝ) * ∫ x in xL..xR, (u₁ t x - u₂ t x) ^ 2)
      (-(∫ x in xL..xR, a x * (deriv (fun y ↦ u₁ t₀ y - u₂ t₀ y) x) ^ 2)) t₀ ∧
    -(∫ x in xL..xR, a x * (deriv (fun y ↦ u₁ t₀ y - u₂ t₀ y) x) ^ 2) ≤ 0 := by
  let w : ℝ → ℝ → ℝ := fun t x ↦ u₁ t x - u₂ t x
  let F : ℝ → ℝ → ℝ := fun t x ↦ (1 / 2 : ℝ) * (w t x) ^ 2
  let F' : ℝ → ℝ → ℝ := fun t x ↦ w t x * deriv (fun τ ↦ w τ x) t
  have ht₀ : t₀ ∈ I := hsI (mem_of_mem_nhds hs)
  have hSol1 := (isLinearDiffusionSol_iff I xL xR a f gL gR uInit₁ u₁).mp hu₁
  have hSol2 := (isLinearDiffusionSol_iff I xL xR a f gL gR uInit₂ u₂).mp hu₂
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict (uIoc xL xR)) := by
    filter_upwards [hs] with t ht
    have hcont : ContinuousOn (F t) (Icc xL xR) :=
      continuousOn_const.mul (((hSol1.1 t (hsI ht)).sub (hSol2.1 t (hsI ht))).pow 2)
    exact (hcont.mono (uIoc_subset_uIcc.trans (uIcc_of_le hLR).subset)).aestronglyMeasurable
      measurableSet_uIoc
  have hF_int : IntervalIntegrable (F t₀) volume xL xR := by
    have hcont : ContinuousOn (F t₀) (Icc xL xR) :=
      continuousOn_const.mul (((hSol1.1 t₀ ht₀).sub (hSol2.1 t₀ ht₀)).pow 2)
    exact hcont.intervalIntegrable_of_Icc hLR
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (uIoc xL xR)) := hDerivMeas
  have hDiff_F : ∀ᵐ x ∂volume, x ∈ uIoc xL xR → ∀ t ∈ s,
      HasDerivAt (fun τ ↦ F τ x) (F' t x) t := by
    have hae : ∀ᵐ x ∂volume, x ∉ ({xL, xR} : Set ℝ) := by
      simp only [ae_iff, not_not]
      exact (Set.toFinite ({xL, xR} : Set ℝ)).measure_zero volume
    filter_upwards [hae] with x hxne hxIoc t ht
    rw [uIoc_of_le hLR] at hxIoc
    have hxIoo : x ∈ Ioo xL xR :=
      ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 (fun h ↦ hxne (by simp [h]))⟩
    have hdw : HasDerivAt (fun τ ↦ w τ x) (deriv (fun τ ↦ w τ x) t) t :=
      ((hSol1.2.2.1 t (hsI ht) x hxIoo).1.sub (hSol2.2.2.1 t (hsI ht) x hxIoo).1).hasDerivAt
    have hhalf : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (w τ x) ^ 2)
        ((1 / 2 : ℝ) * (2 * w t x * deriv (fun τ ↦ w τ x) t)) t :=
      (by convert hdw.pow 2 using 1; ring :
        HasDerivAt (fun τ ↦ (w τ x) ^ 2) (2 * w t x * deriv (fun τ ↦ w τ x) t) t).const_mul _
    convert hhalf using 1
    simp only [F']
    ring
  have hParam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas hBound hBoundInt hDiff_F
  have hMul : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∫ x in xL..xR, (w t x) ^ 2)
      (∫ x in xL..xR, F' t₀ x) t₀ := by
    have hfn : (fun t ↦ (1 / 2 : ℝ) * ∫ x in xL..xR, (w t x) ^ 2) =
        fun t ↦ ∫ x in xL..xR, F t x := by
      ext t
      exact (intervalIntegral.integral_const_mul (1 / 2 : ℝ) (fun x ↦ (w t x) ^ 2)).symm
    rw [hfn]
    exact hParam.2
  have hwDiff : ∀ x ∈ uIcc xL xR, DifferentiableAt ℝ (w t₀) x := by
    intro x hx
    rw [uIcc_of_le hLR] at hx
    by_cases hxL : x = xL
    · exact hxL ▸ (hwBdyDiff xL (by simp)).1
    · by_cases hxR : x = xR
      · exact hxR ▸ (hwBdyDiff xR (by simp)).1
      · exact (hSol1.2.2.1 t₀ ht₀ x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxL),
          lt_of_le_of_ne hx.2 hxR⟩).2.1.sub
          (hSol2.2.2.1 t₀ ht₀ x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxL),
          lt_of_le_of_ne hx.2 hxR⟩).2.1
  have hfluxSub : ∀ x ∈ Ioo xL xR,
      (fun y ↦ linearDiffusionFlux a u₁ t₀ y - linearDiffusionFlux a u₂ t₀ y) =ᶠ[𝓝 x]
        fun y ↦ a y * deriv (w t₀) y := by
    intro x hxIoo
    filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with y hy
    have h1 := (hSol1.2.2.1 t₀ ht₀ y hy).2.1
    have h2 := (hSol2.2.2.1 t₀ ht₀ y hy).2.1
    have hdw : deriv (w t₀) y = deriv (u₁ t₀) y - deriv (u₂ t₀) y :=
      (h1.hasDerivAt.sub h2.hasDerivAt).deriv
    simp only [linearDiffusionFlux_def, hdw]
    ring
  have hqDiff : ∀ x ∈ uIcc xL xR, DifferentiableAt ℝ (fun y ↦ a y * deriv (w t₀) y) x := by
    intro x hx
    rw [uIcc_of_le hLR] at hx
    by_cases hxL : x = xL
    · exact hxL ▸ (hwBdyDiff xL (by simp)).2
    · by_cases hxR : x = xR
      · exact hxR ▸ (hwBdyDiff xR (by simp)).2
      · have hxIoo : x ∈ Ioo xL xR := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxL), lt_of_le_of_ne hx.2 hxR⟩
        exact (hfluxSub x hxIoo).differentiableAt_iff.mp
          ((hSol1.2.2.1 t₀ ht₀ x hxIoo).2.2.1.sub (hSol2.2.2.1 t₀ ht₀ x hxIoo).2.2.1)
  have hBC_L : w t₀ xL = 0 := by
    simp [w, (hSol1.2.2.2.1 t₀ ht₀).1, (hSol2.2.2.2.1 t₀ ht₀).1]
  have hBC_R : w t₀ xR = 0 := by
    simp [w, (hSol1.2.2.2.1 t₀ ht₀).2, (hSol2.2.2.2.1 t₀ ht₀).2]
  have hIntEq : ∫ x in xL..xR, F' t₀ x =
      ∫ x in xL..xR, w t₀ x * deriv (fun y ↦ a y * deriv (w t₀) y) x := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ x ∂volume, x ∉ ({xL, xR} : Set ℝ) := by
      simp only [ae_iff, not_not]
      exact (Set.toFinite ({xL, xR} : Set ℝ)).measure_zero volume
    filter_upwards [hae] with x hxne hxIoc
    rw [uIoc_of_le hLR] at hxIoc
    have hxIoo : x ∈ Ioo xL xR :=
      ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 (fun h ↦ hxne (by simp [h]))⟩
    rcases hSol1.2.2.1 t₀ ht₀ x hxIoo with ⟨hdt1, _, hfq1, hpde1⟩
    rcases hSol2.2.2.1 t₀ ht₀ x hxIoo with ⟨hdt2, _, hfq2, hpde2⟩
    have hdt : deriv (fun τ ↦ w τ x) t₀ =
        deriv (fun τ ↦ u₁ τ x) t₀ - deriv (fun τ ↦ u₂ τ x) t₀ :=
      (hdt1.hasDerivAt.sub hdt2.hasDerivAt).deriv
    have hfq : deriv (fun y ↦ a y * deriv (w t₀) y) x =
        deriv (fun y ↦ linearDiffusionFlux a u₁ t₀ y) x -
          deriv (fun y ↦ linearDiffusionFlux a u₂ t₀ y) x := by
      rw [← (hfluxSub x hxIoo).deriv_eq]
      exact (hfq1.hasDerivAt.sub hfq2.hasDerivAt).deriv
    have hpde_w : deriv (fun τ ↦ w τ x) t₀ = deriv (fun y ↦ a y * deriv (w t₀) y) x := by
      rw [hdt, hfq]
      linarith [hpde1, hpde2]
    simp only [F', hpde_w]
  rw [hIntEq] at hMul
  have hIBP := integral_mul_deriv_flux_eq_neg_dirichletEnergy xL xR a (w t₀)
    hwDiff hqDiff hInt1 hInt2 hBC_L hBC_R
  have hNonpos := integral_mul_deriv_flux_nonpos xL xR hLR a (w t₀)
    ha hwDiff hqDiff hInt1 hInt2 hBC_L hBC_R
  rw [hIBP] at hMul hNonpos
  exact ⟨hMul, hNonpos⟩

end EnergyDissipation

/-! ### Section 5.1 numerical test-problem specification and steady state -/

section LinearBenchmark

/-- Left Dirichlet boundary value `u(t, 0) = 2` for the Section 5.1 linear diffusion test
(equation `(26)`). -/
def linearBenchmarkLeftBC : ℝ := 2

theorem linearBenchmarkLeftBC_def : linearBenchmarkLeftBC = 2 := by
  rfl

/-- Right Dirichlet boundary value `u(t, 1) = 1` for the Section 5.1 linear diffusion test
(equation `(26)`). -/
def linearBenchmarkRightBC : ℝ := 1

theorem linearBenchmarkRightBC_def : linearBenchmarkRightBC = 1 := by
  rfl

/-- Piecewise-constant initial condition for the Section 5.1 linear diffusion test
(equation `(27)`): `2` if `0.375 ≤ x ≤ 0.625`, and `1` otherwise. -/
noncomputable def linearBenchmarkInit (x : ℝ) : ℝ :=
  if (3 / 8 : ℝ) ≤ x ∧ x ≤ (5 / 8 : ℝ) then 2 else 1

theorem linearBenchmarkInit_def (x : ℝ) :
    linearBenchmarkInit x = if (3 / 8 : ℝ) ≤ x ∧ x ≤ (5 / 8 : ℝ) then 2 else 1 := by
  rfl

/-- Mean `a_0 = 0.5` of the Section 5.1 lognormal diffusivity field (line 296). -/
def linearBenchmarkMeanA : ℝ := 0.5

theorem linearBenchmarkMeanA_def : linearBenchmarkMeanA = 0.5 := by
  rfl

/-- Standard deviation `σ_a = 0.25` of the Section 5.1 lognormal diffusivity field (line 296). -/
def linearBenchmarkStdA : ℝ := 0.25

theorem linearBenchmarkStdA_def : linearBenchmarkStdA = 0.25 := by
  rfl

/-- Correlation length `0.2` of the Section 5.1 lognormal diffusivity field (line 296). -/
def linearBenchmarkCorrLen : ℝ := 0.2

theorem linearBenchmarkCorrLen_def : linearBenchmarkCorrLen = 0.2 := by
  rfl

/-- Exponential correlation kernel `C_g(x_1, x_2) = σ_g^2 exp(-|x_1 - x_2| / ℓ)` on `ℝ` with
correlation length `ℓ = 0.2` (`linearBenchmarkCorrLen`). -/
noncomputable def linearBenchmarkExpCorr (σg corrLen x₁ x₂ : ℝ) : ℝ :=
  σg ^ 2 * Real.exp (-|x₁ - x₂| / corrLen)

theorem linearBenchmarkExpCorr_def (σg corrLen x₁ x₂ : ℝ) :
    linearBenchmarkExpCorr σg corrLen x₁ x₂ = σg ^ 2 * Real.exp (-|x₁ - x₂| / corrLen) := by
  rfl

/-- Positive semidefiniteness (`IsCovarianceKernel`) of the Section 5.1 exponential covariance
kernel for every `corrLen > 0`. -/
theorem isCovarianceKernel_linearBenchmarkExpCorr (σg : ℝ) {corrLen : ℝ} (hcorr : 0 < corrLen) :
    IsCovarianceKernel (linearBenchmarkExpCorr σg corrLen) := by
  have h1 : IsCovarianceKernel (fun x₁ x₂ : ℝ ↦ Real.exp (-corrLen⁻¹ * |x₁ - x₂|)) :=
    isCovarianceKernel_exp_neg_mul_abs_sub (inv_nonneg.mpr hcorr.le)
  have h2 : (fun x₁ x₂ : ℝ ↦ σg ^ 2 * Real.exp (-corrLen⁻¹ * |x₁ - x₂|)) =
      linearBenchmarkExpCorr σg corrLen := by
    ext x₁ x₂
    simp only [linearBenchmarkExpCorr, neg_mul, div_eq_mul_inv, mul_comm |x₁ - x₂|]
  rw [← h2]
  exact h1.smul (sq_nonneg σg)

/-- Section 5.1 lognormal moment matching (line 296): when `g x` has Gaussian marginal
`N(log(1/2) - log(5/4)/2, log(5/4))`, the lognormal diffusivity `a(x) = exp(g(x))` has mean
`a_0 = 0.5`, variance `σ_a^2 = 0.25^2`, and standard deviation `σ_a = 0.25`. -/
theorem linearBenchmark_lognormal_moments {X Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : X → Ω → ℝ} {x : X}
    (hg : HasLaw (fun ω ↦ g x ω)
      (gaussianReal (Real.log (1 / 2) - Real.log (5 / 4) / 2)
        ⟨Real.log (5 / 4), Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4)⟩) P) :
    ∫ ω, lognormalField g x ω ∂P = linearBenchmarkMeanA ∧
    Var[lognormalField g x; P] = linearBenchmarkStdA ^ 2 ∧
    √(Var[lognormalField g x; P]) = linearBenchmarkStdA := by
  have hmean : ∫ ω, lognormalField g x ω ∂P = linearBenchmarkMeanA := by
    rw [integral_lognormalField hg]
    change Real.exp (Real.log (1 / 2) - Real.log (5 / 4) / 2 + Real.log (5 / 4) / 2) =
      linearBenchmarkMeanA
    rw [show Real.log (1 / 2) - Real.log (5 / 4) / 2 + Real.log (5 / 4) / 2 = Real.log (1 / 2) by
      ring, Real.exp_log (by norm_num)]
    norm_num [linearBenchmarkMeanA]
  have hvar : Var[lognormalField g x; P] = linearBenchmarkStdA ^ 2 := by
    rw [variance_lognormalField hg]
    change (Real.exp (Real.log (5 / 4)) - 1) *
        Real.exp (2 * (Real.log (1 / 2) - Real.log (5 / 4) / 2) + Real.log (5 / 4)) =
      linearBenchmarkStdA ^ 2
    rw [show 2 * (Real.log (1 / 2) - Real.log (5 / 4) / 2) + Real.log (5 / 4) =
      Real.log (1 / 2) + Real.log (1 / 2) by ring, Real.exp_add,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num [linearBenchmarkStdA]
  exact ⟨hmean, hvar, hvar ▸ Real.sqrt_sq (by norm_num [linearBenchmarkStdA])⟩

/-- Existence of the Section 5.1 Gaussian log-diffusivity field `g` (with correlation length
`linearBenchmarkCorrLen = 0.2`) and log-normal diffusivity field `a(x, ω) = exp(g(x, ω))` on a
genuine probability space `(Ω, P)`, realizing `a_0 = 0.5` and `σ_a = 0.25`. -/
theorem exists_linearBenchmark_lognormal_process :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (g : ℝ → Ω → ℝ),
      IsGaussianProcess g P ∧
      (∀ x₁ x₂, cov[g x₁, g x₂; P] =
        linearBenchmarkExpCorr (√(Real.log (5 / 4))) linearBenchmarkCorrLen x₁ x₂) ∧
      (∀ x,
        ∫ ω, lognormalField g x ω ∂P = linearBenchmarkMeanA ∧
        Var[lognormalField g x; P] = linearBenchmarkStdA ^ 2 ∧
        √(Var[lognormalField g x; P]) = linearBenchmarkStdA) := by
  have hcorr : 0 < linearBenchmarkCorrLen := by norm_num [linearBenchmarkCorrLen]
  let σg : ℝ := √(Real.log (5 / 4))
  let mg : ℝ := Real.log (1 / 2) - Real.log (5 / 4) / 2
  let hCov := isCovarianceKernel_linearBenchmarkExpCorr σg hcorr
  let P : Measure (ℝ → ℝ) :=
    gaussianProcessLaw (fun _ ↦ mg) (linearBenchmarkExpCorr σg linearBenchmarkCorrLen) hCov
  let g : ℝ → (ℝ → ℝ) → ℝ := fun x ω ↦ ω x
  have hlog : 0 ≤ Real.log (5 / 4) := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have hv : ∀ x,
      (linearBenchmarkExpCorr σg linearBenchmarkCorrLen x x).toNNReal =
        ⟨Real.log (5 / 4), hlog⟩ := fun x ↦ by
    ext
    simp only [linearBenchmarkExpCorr, sub_self, abs_zero, neg_zero, zero_div, Real.exp_zero,
      mul_one]
    rw [Real.coe_toNNReal _ (sq_nonneg σg)]
    exact Real.sq_sqrt hlog
  refine ⟨ℝ → ℝ, inferInstance, P, inferInstance, g,
    isGaussianProcess_eval_gaussianProcessLaw _ _ hCov,
    fun x₁ x₂ ↦ covariance_eval_gaussianProcessLaw _ _ hCov x₁ x₂, fun x ↦ ?_⟩
  have hg := hasLaw_eval_gaussianProcessLaw (fun _ ↦ mg)
    (linearBenchmarkExpCorr σg linearBenchmarkCorrLen) hCov x
  rw [hv x] at hg
  exact linearBenchmark_lognormal_moments hg

/-- Exact induced two-point covariance of the Section 5.1 log-normal diffusivity field
`a(x, ω) = exp(g(x, ω))` when `g` is a Gaussian process with `E[a(x)] = linearBenchmarkMeanA = 0.5`
and exponential covariance kernel `linearBenchmarkExpCorr (√(log (5/4))) 0.2`:
`cov[a(x₁), a(x₂); P] = 0.25 * (exp(log(5/4) * exp(-|x₁ - x₂| / 0.2)) - 1)`. -/
theorem linearBenchmark_lognormal_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ℝ → Ω → ℝ} (hg : IsGaussianProcess g P)
    (hMean : ∀ x, ∫ ω, lognormalField g x ω ∂P = linearBenchmarkMeanA)
    (hCov : ∀ x₁ x₂, cov[g x₁, g x₂; P] =
      linearBenchmarkExpCorr (√(Real.log (5 / 4))) linearBenchmarkCorrLen x₁ x₂)
    (x₁ x₂ : ℝ) :
    cov[lognormalField g x₁, lognormalField g x₂; P] =
      0.25 * (Real.exp (linearBenchmarkExpCorr (√(Real.log (5 / 4))) linearBenchmarkCorrLen
        x₁ x₂) - 1) := by
  rw [covariance_lognormalField_of_isGaussianProcess hg x₁ x₂, hMean x₁, hMean x₂, hCov x₁ x₂]
  norm_num [linearBenchmarkMeanA]

/-- Uniform four-subdomain partition of `(0, 1]` corresponding to Figure 1 of Section 5.1:
`D_s = (s/4, (s+1)/4]` for `s ∈ {0, 1, 2, 3}`. -/
noncomputable def linearBenchmarkFourSubdomains (s : Fin 4) : Set ℝ :=
  Ioc ((s.val : ℝ) / 4) (((s.val : ℝ) + 1) / 4)

theorem linearBenchmarkFourSubdomains_def (s : Fin 4) :
    linearBenchmarkFourSubdomains s = Ioc ((s.val : ℝ) / 4) (((s.val : ℝ) + 1) / 4) := by
  rfl

/-- The union of the four Figure 1 subdomains equals `(0, 1]`. -/
theorem iUnion_linearBenchmarkFourSubdomains :
    (⋃ s : Fin 4, linearBenchmarkFourSubdomains s) = Ioc (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_iUnion, linearBenchmarkFourSubdomains, Set.mem_Ioc]
  constructor
  · rintro ⟨s, hlo, hhi⟩
    fin_cases s <;> norm_num at hlo hhi <;> constructor <;> linarith
  · rintro ⟨h0, h1⟩
    by_cases h14 : x ≤ (1 / 4 : ℝ)
    · exact ⟨0, by norm_num; linarith, by norm_num; linarith⟩
    · by_cases h24 : x ≤ (2 / 4 : ℝ)
      · exact ⟨1, by norm_num; linarith, by norm_num; linarith⟩
      · by_cases h34 : x ≤ (3 / 4 : ℝ)
        · exact ⟨2, by norm_num; linarith, by norm_num; linarith⟩
        · exact ⟨3, by norm_num; linarith, by norm_num; linarith⟩

/-- Pairwise disjointness of the four Figure 1 subdomains `(s/4, (s+1)/4]`. -/
theorem pairwise_disjoint_linearBenchmarkFourSubdomains :
    Pairwise fun s₁ s₂ : Fin 4 ↦
      Disjoint (linearBenchmarkFourSubdomains s₁) (linearBenchmarkFourSubdomains s₂) := by
  intro s₁ s₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [linearBenchmarkFourSubdomains, Set.mem_Ioc] at hx₁ hx₂
  fin_cases s₁ <;> fin_cases s₂ <;> simp_all <;> linarith

/-- Exact pairwise-disjoint four-subdomain partition of the open domain `(0, 1)` (`main.tex`
line 277): `(0, 1/4]`, `(1/4, 1/2]`, `(1/2, 3/4]`, and `(3/4, 1)`. -/
noncomputable def linearBenchmarkFourSubdomainsOpen (s : Fin 4) : Set ℝ :=
  if s.val < 3 then Ioc ((s.val : ℝ) / 4) (((s.val : ℝ) + 1) / 4) else Ioo (3 / 4 : ℝ) 1

theorem linearBenchmarkFourSubdomainsOpen_def (s : Fin 4) :
    linearBenchmarkFourSubdomainsOpen s =
      if s.val < 3 then Ioc ((s.val : ℝ) / 4) (((s.val : ℝ) + 1) / 4) else Ioo (3 / 4 : ℝ) 1 := by
  rfl

/-- The union of `linearBenchmarkFourSubdomainsOpen` equals the open spatial domain `(0, 1)`. -/
theorem iUnion_linearBenchmarkFourSubdomainsOpen :
    (⋃ s : Fin 4, linearBenchmarkFourSubdomainsOpen s) = Ioo (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨s, hs⟩
    dsimp only [linearBenchmarkFourSubdomainsOpen] at hs
    split_ifs at hs with hlt
    · rcases hs with ⟨ha, hb⟩
      have hs0 : (0 : ℝ) ≤ (s.val : ℝ) / 4 := by positivity
      have hs3 : (s.val : ℝ) + 1 ≤ 3 := by exact_mod_cast (hlt : s.val + 1 ≤ 3)
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith [hs.1], hs.2⟩
  · rintro ⟨h0, h1⟩
    by_cases h14 : x ≤ (1 / 4 : ℝ)
    · refine ⟨0, ?_⟩
      dsimp only [linearBenchmarkFourSubdomainsOpen]
      split_ifs with hlt
      · norm_num; exact ⟨h0, h14⟩
      · exfalso; exact hlt (by decide)
    · by_cases h24 : x ≤ (1 / 2 : ℝ)
      · refine ⟨1, ?_⟩
        dsimp only [linearBenchmarkFourSubdomainsOpen]
        split_ifs with hlt
        · norm_num; exact ⟨by linarith, h24⟩
        · exfalso; exact hlt (by decide)
      · by_cases h34 : x ≤ (3 / 4 : ℝ)
        · refine ⟨2, ?_⟩
          dsimp only [linearBenchmarkFourSubdomainsOpen]
          split_ifs with hlt
          · norm_num; exact ⟨by linarith, h34⟩
          · exfalso; exact hlt (by decide)
        · refine ⟨3, ?_⟩
          dsimp only [linearBenchmarkFourSubdomainsOpen]
          split_ifs with hlt
          · exfalso; exact Nat.not_lt_of_ge le_rfl hlt
          · exact ⟨by linarith, h1⟩

/-- Pairwise disjointness of `linearBenchmarkFourSubdomainsOpen`. -/
theorem pairwise_disjoint_linearBenchmarkFourSubdomainsOpen :
    Pairwise fun s₁ s₂ : Fin 4 ↦
      Disjoint (linearBenchmarkFourSubdomainsOpen s₁) (linearBenchmarkFourSubdomainsOpen s₂) := by
  have hsub : ∀ s : Fin 4,
      linearBenchmarkFourSubdomainsOpen s ⊆ linearBenchmarkFourSubdomains s := by
    intro s x hx
    dsimp only [linearBenchmarkFourSubdomainsOpen] at hx
    dsimp only [linearBenchmarkFourSubdomains]
    split_ifs at hx with hlt
    · exact hx
    · have hs3 : s.val = 3 := by omega
      rw [show (s.val : ℝ) / 4 = 3 / 4 by rw [hs3]; norm_num,
        show ((s.val : ℝ) + 1) / 4 = 1 by rw [hs3]; norm_num]
      exact Ioo_subset_Ioc_self hx
  exact fun s₁ s₂ hne ↦
    (pairwise_disjoint_linearBenchmarkFourSubdomains hne).mono (hsub s₁) (hsub s₂)

/-- Restricted Lebesgue measure on each piece of `linearBenchmarkFourSubdomainsOpen` coincides
with `volume.restrict (linearBenchmarkFourSubdomains s)`. -/
theorem volume_restrict_linearBenchmarkFourSubdomainsOpen_eq (s : Fin 4) :
    volume.restrict (linearBenchmarkFourSubdomainsOpen s) =
      volume.restrict (linearBenchmarkFourSubdomains s) := by
  dsimp only [linearBenchmarkFourSubdomainsOpen, linearBenchmarkFourSubdomains]
  split_ifs with hlt
  · rfl
  · have hs3 : s.val = 3 := by omega
    rw [show (s.val : ℝ) / 4 = 3 / 4 by rw [hs3]; norm_num,
      show ((s.val : ℝ) + 1) / 4 = 1 by rw [hs3]; norm_num]
    exact Measure.restrict_congr_set Ioo_ae_eq_Ioc

/-- Uniform Figure 1 interface nodes `x_k = k / 4` (`k ∈ {0, 1, 2, 3, 4}`) on `[0, 1]`. -/
noncomputable def linearBenchmarkNodes (k : Fin 5) : ℝ :=
  (k.val : ℝ) / 4

theorem linearBenchmarkNodes_def (k : Fin 5) :
    linearBenchmarkNodes k = (k.val : ℝ) / 4 := by
  rfl

/-- Strict monotonicity, open-interior pairwise disjointness inside `(0, 1)`, and topological
frontier characterization for the Figure 1 four-subdomain partition `linearBenchmarkNodes`. -/
theorem linearBenchmarkNodes_partition_properties :
    StrictMono linearBenchmarkNodes ∧
    linearBenchmarkNodes 0 = 0 ∧
    linearBenchmarkNodes (Fin.last 4) = 1 ∧
    (Pairwise fun s₁ s₂ : Fin 4 ↦
      Disjoint
        (Ioo (linearBenchmarkNodes s₁.castSucc) (linearBenchmarkNodes s₁.succ))
        (Ioo (linearBenchmarkNodes s₂.castSucc) (linearBenchmarkNodes s₂.succ))) ∧
    (∀ s : Fin 4,
      Ioo (linearBenchmarkNodes s.castSucc) (linearBenchmarkNodes s.succ) ⊆ Ioo (0 : ℝ) 1 ∧
      frontier (Ioo (linearBenchmarkNodes s.castSucc) (linearBenchmarkNodes s.succ)) =
        {linearBenchmarkNodes s.castSucc, linearBenchmarkNodes s.succ}) := by
  have hMono : StrictMono linearBenchmarkNodes := by
    intro a b hab
    simp only [linearBenchmarkNodes]
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num)
  refine ⟨hMono, by simp [linearBenchmarkNodes], by norm_num [linearBenchmarkNodes],
    fun s₁ s₂ hne ↦ ?_, fun s ↦ ⟨?_, frontier_Ioo (hMono s.castSucc_lt_succ)⟩⟩
  · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [linearBenchmarkNodes, Set.mem_Ioo] at hx₁ hx₂
    fin_cases s₁ <;> fin_cases s₂ <;> simp_all <;> linarith
  · exact Ioo_subset_Ioo
      (by simpa [linearBenchmarkNodes] using hMono.monotone (Fin.zero_le s.castSucc))
      (by simpa [linearBenchmarkNodes] using hMono.monotone (Fin.le_last s.succ))

/-- Exact steady-state solution of the 1D homogeneous linear diffusion equation
`-∂_x (a(x) ∂_x u) = 0` on `[xL, xR]` with Dirichlet values `u(xL) = uL`, `u(xR) = uR` and
positive continuous diffusivity `a(x) > 0`:
`u_∞(x) = uL + (uR - uL) * (\int_{xL}^x a(y)^{-1} dy) / (\int_{xL}^{xR} a(y)^{-1} dy)`. -/
noncomputable def linearDiffusionSteadyStateOn (xL xR uL uR : ℝ) (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  uL + (uR - uL) * ((∫ y in xL..x, (a y)⁻¹) / (∫ y in xL..xR, (a y)⁻¹))

theorem linearDiffusionSteadyStateOn_def (xL xR uL uR : ℝ) (a : ℝ → ℝ) (x : ℝ) :
    linearDiffusionSteadyStateOn xL xR uL uR a x =
      uL + (uR - uL) * ((∫ y in xL..x, (a y)⁻¹) / (∫ y in xL..xR, (a y)⁻¹)) := by
  rfl

/-- Exact steady-state solution on `[0, L]`. -/
noncomputable def linearDiffusionSteadyState (L u₀ uL : ℝ) (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  linearDiffusionSteadyStateOn 0 L u₀ uL a x

theorem linearDiffusionSteadyState_def (L u₀ uL : ℝ) (a : ℝ → ℝ) (x : ℝ) :
    linearDiffusionSteadyState L u₀ uL a x =
      u₀ + (uL - u₀) * ((∫ y in (0 : ℝ)..x, (a y)⁻¹) / (∫ y in (0 : ℝ)..L, (a y)⁻¹)) := by
  rfl

/-- The harmonic-resistance steady state `linearDiffusionSteadyStateOn` satisfies
`IsLinearDiffusionSol` (including spatial continuity on `[xL, xR]` and temporal continuity at
`t = 0`) on `[xL, xR]` for every continuous strictly positive diffusivity `a`. -/
theorem isLinearDiffusionSol_steadyStateOn (I : Set ℝ) (xL xR uL uR : ℝ) (hLR : xL < xR)
    (a : ℝ → ℝ) (hCont : ContinuousOn a (Icc xL xR))
    (hPos : ∀ x ∈ Icc xL xR, 0 < a x) :
    IsLinearDiffusionSol I xL xR a (fun _ _ ↦ 0) (fun _ ↦ uL) (fun _ ↦ uR)
      (linearDiffusionSteadyStateOn xL xR uL uR a)
      (fun _ x ↦ linearDiffusionSteadyStateOn xL xR uL uR a x) := by
  have hContInv : ContinuousOn (fun y ↦ (a y)⁻¹) (Icc xL xR) :=
    hCont.inv₀ fun x hx ↦ (hPos x hx).ne'
  have hIntPos : 0 < ∫ y in xL..xR, (a y)⁻¹ := by
    refine intervalIntegral.integral_pos hLR hContInv
      (fun x hx ↦ (inv_pos.mpr (hPos x (Set.Ioc_subset_Icc_self hx))).le) ?_
    exact ⟨xL, left_mem_Icc.mpr hLR.le, inv_pos.mpr (hPos xL (left_mem_Icc.mpr hLR.le))⟩
  have hIntNe : (∫ y in xL..xR, (a y)⁻¹) ≠ 0 := hIntPos.ne'
  set R := ∫ y in xL..xR, (a y)⁻¹
  have hContU : ContinuousOn (linearDiffusionSteadyStateOn xL xR uL uR a) (Icc xL xR) := by
    have hPrim : ContinuousOn (fun x ↦ ∫ y in xL..x, (a y)⁻¹) (Icc xL xR) := by
      have hU : uIcc xL xR = Icc xL xR := Set.uIcc_of_le hLR.le
      have hII : IntervalIntegrable (fun y ↦ (a y)⁻¹) volume xL xR :=
        hContInv.intervalIntegrable_of_Icc hLR.le
      have hcont_prim := intervalIntegral.continuousOn_primitive_interval' hII
        (left_mem_uIcc)
      simpa [hU] using hcont_prim
    exact continuousOn_const.add (continuousOn_const.mul (hPrim.div_const R))
  have hDerivAt : ∀ x ∈ Ioo xL xR,
      HasDerivAt (linearDiffusionSteadyStateOn xL xR uL uR a) ((uR - uL) / R * (a x)⁻¹) x := by
    intro x hx
    have hIcc : Icc xL xR ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    have hInt : IntervalIntegrable (fun y ↦ (a y)⁻¹) volume xL x :=
      (hContInv.mono (by
        rw [Set.uIcc_of_le hx.1.le]
        exact Set.Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable
    have hContAt : ContinuousAt (fun y ↦ (a y)⁻¹) x := hContInv.continuousAt hIcc
    have hSM : StronglyMeasurableAtFilter (fun y ↦ (a y)⁻¹) (nhds x) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hContInv.mono Set.Ioo_subset_Icc_self) x hx
    have hF := intervalIntegral.integral_hasDerivAt_right hInt hSM hContAt
    have hdiv : HasDerivAt (fun z ↦ (∫ y in xL..z, (a y)⁻¹) / R) ((a x)⁻¹ / R) x :=
      hF.div_const R
    have hfull : HasDerivAt
        (fun z ↦ uL + (uR - uL) * ((∫ y in xL..z, (a y)⁻¹) / R))
        ((uR - uL) * ((a x)⁻¹ / R)) x :=
      (hdiv.const_mul (uR - uL)).const_add uL
    have hfn : linearDiffusionSteadyStateOn xL xR uL uR a =
        fun z ↦ uL + (uR - uL) * ((∫ y in xL..z, (a y)⁻¹) / R) := rfl
    rw [hfn]
    convert hfull using 1
    ring
  rw [isLinearDiffusionSol_iff]
  refine ⟨fun _ _ ↦ hContU, fun _ _ ↦ continuousWithinAt_const, fun t _ x hx ↦ ?_,
    fun _ _ ↦ ?_, fun _ _ ↦ rfl⟩
  · have hdx := (hDerivAt x hx).differentiableAt
    have hflux_const : ∀ᶠ y in nhds x,
        linearDiffusionFlux a (fun _ z ↦ linearDiffusionSteadyStateOn xL xR uL uR a z) t y =
          (uR - uL) / R := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [linearDiffusionFlux_def, (hDerivAt y hy).deriv]
      have hay : a y ≠ 0 := (hPos y (Set.Ioo_subset_Icc_self hy)).ne'
      field_simp [hay]
    have hflux_deriv : HasDerivAt
        (fun y ↦ linearDiffusionFlux a
          (fun _ z ↦ linearDiffusionSteadyStateOn xL xR uL uR a z) t y)
        0 x :=
      (hasDerivAt_const x ((uR - uL) / R)).congr_of_eventuallyEq hflux_const
    refine ⟨differentiableAt_const _, hdx, hflux_deriv.differentiableAt, ?_⟩
    rw [deriv_const, hflux_deriv.deriv, sub_self]
  · constructor
    · simp [linearDiffusionSteadyStateOn]
    · simp [linearDiffusionSteadyStateOn, R, div_self hIntNe]

/-- The harmonic-resistance steady state `linearDiffusionSteadyState` satisfies the 1D linear
diffusion PDE on `[0, L]` with `f = 0` and Dirichlet boundary values `(u₀, uL)` for every
continuous strictly positive diffusivity `a` on `[0, L]`. -/
theorem isLinearDiffusionSol_steadyState (I : Set ℝ) (L u₀ uL : ℝ) (hL : 0 < L)
    (a : ℝ → ℝ) (hCont : ContinuousOn a (Icc 0 L))
    (hPos : ∀ x ∈ Icc 0 L, 0 < a x) :
    IsLinearDiffusionSol I 0 L a (fun _ _ ↦ 0) (fun _ ↦ u₀) (fun _ ↦ uL)
      (linearDiffusionSteadyState L u₀ uL a)
      (fun _ x ↦ linearDiffusionSteadyState L u₀ uL a x) :=
  isLinearDiffusionSol_steadyStateOn I 0 L u₀ uL hL a hCont hPos

end LinearBenchmark

end Papers.arxiv_2103_03316
