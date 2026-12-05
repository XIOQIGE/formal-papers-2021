module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Rozanova, Ilnar Manapov, "Mean field
   game equations with underlying jump-diffusion process", arXiv:2108.00244 (v1),
   https://arxiv.org/abs/2108.00244, DOI: https://doi.org/10.1063/5.0100745. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2108_00244.ExpectationODE
public import Papers.arxiv_2108_00244.HjbRiccati
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Merton Portfolio Problem and Behavioral Mean Field Games

This module formalizes under standard Lean axioms the individual Merton optimal portfolio
problem with hyperbolic absolute risk aversion (HARA) utility, its closed-form HJB value function
and geometric Brownian motion verification, the collective investor-opinion mean field game (MFG)
Riccati reduction, sharp global existence and subcritical turnpike convergence, and the
consensus-penalty affine expectation degeneracy.

## Main declarations

* `Papers.arxiv_2108_00244.haraUtility`: HARA utility `log v` (`q = 0`) and `v ^ q / q`
  (`q ≠ 0`).
* `Papers.arxiv_2108_00244.mertonGenerator`,
  `Papers.arxiv_2108_00244.mertonOptimalShare`,
  `Papers.arxiv_2108_00244.mertonGrowthExponent`: Merton infinitesimal generator, optimal
  risky portfolio share `(μ - r) / (σ ^ 2 * (1 - q))`, and logarithmic capital growth rate.
* `Papers.arxiv_2108_00244.merton_pointwise_hjb_optimal`: strict pointwise maximization of
  the Merton generator and reduced nonlinear HJB PDE.
* `Papers.arxiv_2108_00244.mertonExplicitValue`,
  `Papers.arxiv_2108_00244.merton_explicit_hjb_solution`: explicit closed-form Merton HJB
  solution for all `q < 1`.
* `Papers.arxiv_2108_00244.merton_gbm_expected_utility_and_log_growth`,
  `Papers.arxiv_2108_00244.merton_gbm_log_utility_optimal`: geometric Brownian motion expected
  HARA utility maximization and exact logarithmic capital growth rate.
* `Papers.arxiv_2108_00244.CollectiveMfgParams`,
  `Papers.arxiv_2108_00244.instCollectiveMfgParamsSample`: collective investor-opinion MFG
  parameters, induced Riccati coefficients, consensus target `Q_*`, and non-degenerate sample
  instance.
* `Papers.arxiv_2108_00244.mfgRiccatiB`, `Papers.arxiv_2108_00244.mfgRiccatiC`,
  `Papers.arxiv_2108_00244.collectiveMfg_riccati_reduction`: reduction of the collective
  investor-opinion MFG to `SatisfiesRiccatiSystem` and `SatisfiesHjbPde`.
* `Papers.arxiv_2108_00244.riccati_global_existence_iff`,
  `Papers.arxiv_2108_00244.satisfiesKffpPde_gaussian_pure_diffusion`,
  `Papers.arxiv_2108_00244.collectiveMfg_global_existence_iff`,
  `Papers.arxiv_2108_00244.collectiveMfg_subcritical_convergence`,
  `Papers.arxiv_2108_00244.collectiveMfg_supercritical_oscillation`: Gaussian pure-diffusion
  spatial KFFP witness, sharp global-existence criterion for the HJB–Riccati ODE across all
  horizons `T > 0`, large-horizon turnpike convergence to `Q_*`, and supercritical periodic
  oscillation regime.
* `Papers.arxiv_2108_00244.section4_consensus_penalty_linear_expectation`: consensus-penalty
  degeneracy `g(t, x) = -γ * (x - E(t)) ^ 2` yielding `E'' = 0` and affine-linear expectation
  trajectories independent of `γ`.

## Source correspondence

Formalization of Section 3 and Section 4.2 of Olga Rozanova and Ilnar Manapov, *"Mean field game
equations with underlying jump-diffusion process"*, `arXiv:2108.00244v1`
(`Rozanova_Manapov_corr.tex`):
* Section 3, Eqs. `(19)`–`(23)` (`\label{(77)}`, `\label{(V)}`, `\label{HJB0}`, `\label{HJB1}`,
  `\label{OS}`, plus unnumbered `(\ref{(22)})`, `(\ref{(24)})`): `haraUtility`, `mertonGenerator`,
  `mertonOptimalShare`, `mertonGrowthExponent`, `merton_pointwise_hjb_optimal`,
  `mertonExplicitValue`, `merton_explicit_hjb_solution`,
  `merton_gbm_expected_utility_and_log_growth`, `merton_gbm_log_utility_optimal`.
* Section 3, Eqs. `(24)`–`(25)` (`\label{(33)}`, `\label{(33.1)}`) and unnumbered parameter
  equations: `CollectiveMfgParams`, `instCollectiveMfgParamsSample`, `mfgRiccatiB`,
  `mfgRiccatiC`, `collectiveMfg_riccati_reduction`, `satisfiesKffpPde_gaussian_pure_diffusion`,
  `collectiveMfg_global_existence_iff`, `collectiveMfg_subcritical_convergence`,
  `collectiveMfg_supercritical_oscillation`.
* Section 4.2: `section4_consensus_penalty_linear_expectation`.

## Formalization notes (`arXiv:2108.00244v1`)

1. In Section 3 (`\label{HJB1}`, Eq. `(22)`), the feedback optimal share display omits the minus
   sign, printing `h(t, v) = ((μ - r) ∂ᵥΦ) / (v σ² ∂²ᵥᵥΦ)` instead of
   `-((μ - r) ∂ᵥΦ) / (v σ² ∂²ᵥᵥΦ)`, and Eq. `(22)` omits the squares on `(μ - r)` and `∂ᵥΦ`.
2. In Section 3, the global existence condition for `(24)`–`(25)` states strict inequalities
   `β R - γ < 0` and `R < √((γ - β R) / 2)`, omitting the boundary cases `β R - γ = 0` with
   `R ≤ 0` and `β R - γ < 0` with `R = √((γ - β R) / 2)` (constant equilibrium `A ≡ R`);
   global existence for all `T > 0` holds if and only if `β R - γ ≤ 0` and
   `R ≤ √((γ - β R) / 2)`.
3. In Section 4.2, the expanded display of `g = -γ (x - E(t))²` omits the factor `x` in the
   linear term `2 γ E(t) x`, though the immediately following coefficients `a = -γ, b₁ = 2 γ,
   b₂ = b₀ = 0` are exact.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Papers.arxiv_2108_00244

/-! ### 1. Individual Merton Portfolio Problem with HARA Utility -/

/-- Hyperbolic absolute risk aversion (HARA) utility `log v` for `q = 0` and `v ^ q / q` for
`q ≠ 0`. -/
noncomputable def haraUtility (q v : ℝ) : ℝ :=
  if q = 0 then Real.log v else v ^ q / q

/-- Explicit defining formula for `haraUtility`. -/
theorem haraUtility_def (q v : ℝ) :
    haraUtility q v = if q = 0 then Real.log v else v ^ q / q := rfl

/-- At `q = 0`, `haraUtility 0 v` evaluates to `Real.log v`. -/
@[simp, grind =]
theorem haraUtility_zero (v : ℝ) : haraUtility 0 v = Real.log v := by
  simp [haraUtility]

/-- For `q ≠ 0`, `haraUtility q v` evaluates to `v ^ q / q`. -/
@[simp, grind =]
theorem haraUtility_ne_zero {q : ℝ} (hq : q ≠ 0) (v : ℝ) :
    haraUtility q v = v ^ q / q := by
  simp [haraUtility, hq]

/-- Infinitesimal generator of the Merton portfolio value process
`dV = (r + (mu - r) * h) * V dt + sigma * h * V dW_t` applied to `Φ` at `(t, v)`. -/
noncomputable def mertonGenerator (r mu sigma h : ℝ) (Φ : ℝ → ℝ → ℝ) (t v : ℝ) : ℝ :=
  deriv (fun s ↦ Φ s v) t + (mu * h + r * (1 - h)) * v * deriv (fun y ↦ Φ t y) v +
    (1 / 2) * sigma ^ 2 * h ^ 2 * v ^ 2 * deriv (deriv (fun y ↦ Φ t y)) v

/-- Explicit defining formula for `mertonGenerator`. -/
theorem mertonGenerator_def (r mu sigma h : ℝ) (Φ : ℝ → ℝ → ℝ) (t v : ℝ) :
    mertonGenerator r mu sigma h Φ t v =
      deriv (fun s ↦ Φ s v) t + (mu * h + r * (1 - h)) * v * deriv (fun y ↦ Φ t y) v +
        (1 / 2) * sigma ^ 2 * h ^ 2 * v ^ 2 * deriv (deriv (fun y ↦ Φ t y)) v := rfl

/-- Merton optimal risky portfolio share `(mu - r) / (sigma ^ 2 * (1 - q))`. -/
noncomputable def mertonOptimalShare (r mu sigma q : ℝ) : ℝ :=
  (mu - r) / (sigma ^ 2 * (1 - q))

/-- Explicit defining formula for `mertonOptimalShare`. -/
theorem mertonOptimalShare_def (r mu sigma q : ℝ) :
    mertonOptimalShare r mu sigma q = (mu - r) / (sigma ^ 2 * (1 - q)) := rfl

/-- Expected logarithmic capital growth rate `r + (1 - 2 * q) * (mu - r) ^ 2 /
(2 * sigma ^ 2 * (q - 1) ^ 2)` under the Merton optimal portfolio share. -/
noncomputable def mertonGrowthExponent (r mu sigma q : ℝ) : ℝ :=
  r + (1 - 2 * q) * (mu - r) ^ 2 / (2 * sigma ^ 2 * (q - 1) ^ 2)

/-- Explicit defining formula for `mertonGrowthExponent`. -/
theorem mertonGrowthExponent_def (r mu sigma q : ℝ) :
    mertonGrowthExponent r mu sigma q =
      r + (1 - 2 * q) * (mu - r) ^ 2 / (2 * sigma ^ 2 * (q - 1) ^ 2) := rfl

private theorem mertonGenerator_quad_identity {r mu sigma : ℝ} (hsigma : 0 < sigma)
    {Φ : ℝ → ℝ → ℝ} {t v : ℝ} (hv : 0 < v)
    (hΦvv : deriv (deriv (fun y ↦ Φ t y)) v < 0) (h : ℝ) :
    let Φt := deriv (fun s ↦ Φ s v) t
    let Φv := deriv (fun y ↦ Φ t y) v
    let Φvv := deriv (deriv (fun y ↦ Φ t y)) v
    let hStar := -((mu - r) * Φv) / (v * sigma ^ 2 * Φvv)
    mertonGenerator r mu sigma h Φ t v =
      (Φt + r * v * Φv - ((mu - r) ^ 2 * Φv ^ 2) / (2 * sigma ^ 2 * Φvv)) +
        (1 / 2) * sigma ^ 2 * v ^ 2 * Φvv * (h - hStar) ^ 2 := by
  intro Φt Φv Φvv hStar
  have hv_ne : v ≠ 0 := hv.ne'
  have hs_ne : sigma ≠ 0 := hsigma.ne'
  have hvv_ne : Φvv ≠ 0 := hΦvv.ne
  rw [mertonGenerator_def]
  change Φt + (mu * h + r * (1 - h)) * v * Φv + (1 / 2) * sigma ^ 2 * h ^ 2 * v ^ 2 * Φvv = _
  dsimp only [hStar]
  field_simp
  ring

/-- Pointwise HJB optimality for the Merton portfolio generator: for `0 < sigma`, `0 < v`,
`0 < ∂ᵥΦ(t, v)`, and `∂²ᵥᵥΦ(t, v) < 0`, the generator `mertonGenerator r mu sigma h Φ t v` is
uniquely maximized over `h : ℝ` at `hStar = -((mu - r) * ∂ᵥΦ(t, v)) / (v * sigma ^ 2 *
∂²ᵥᵥΦ(t, v))`, where it equals the reduced nonlinear Merton PDE expression. -/
theorem merton_pointwise_hjb_optimal {r mu sigma : ℝ} (hsigma : 0 < sigma)
    {Φ : ℝ → ℝ → ℝ} {t v : ℝ} (hv : 0 < v)
    (hΦv : 0 < deriv (fun y ↦ Φ t y) v)
    (hΦvv : deriv (deriv (fun y ↦ Φ t y)) v < 0) :
    let hStar := -((mu - r) * deriv (fun y ↦ Φ t y) v) /
      (v * sigma ^ 2 * deriv (deriv (fun y ↦ Φ t y)) v)
    (∀ h : ℝ, mertonGenerator r mu sigma h Φ t v ≤ mertonGenerator r mu sigma hStar Φ t v) ∧
    (∀ h : ℝ, h ≠ hStar →
      mertonGenerator r mu sigma h Φ t v < mertonGenerator r mu sigma hStar Φ t v) ∧
    mertonGenerator r mu sigma hStar Φ t v =
      deriv (fun s ↦ Φ s v) t + r * v * deriv (fun y ↦ Φ t y) v -
        ((mu - r) ^ 2 * (deriv (fun y ↦ Φ t y) v) ^ 2) /
          (2 * sigma ^ 2 * deriv (deriv (fun y ↦ Φ t y)) v) := by
  intro hStar
  have hΦv_ne : deriv (fun y ↦ Φ t y) v ≠ 0 := hΦv.ne'
  have hred : mertonGenerator r mu sigma hStar Φ t v =
      deriv (fun s ↦ Φ s v) t + r * v * deriv (fun y ↦ Φ t y) v -
        ((mu - r) ^ 2 * (deriv (fun y ↦ Φ t y) v) ^ 2) /
          (2 * sigma ^ 2 * deriv (deriv (fun y ↦ Φ t y)) v) := by
    rw [mertonGenerator_quad_identity hsigma hv hΦvv hStar]
    ring
  refine ⟨fun h ↦ ?_, fun h hne ↦ ?_, hred⟩
  · rw [mertonGenerator_quad_identity hsigma hv hΦvv h, hred]
    have hquad : (1 / 2) * sigma ^ 2 * v ^ 2 * deriv (deriv (fun y ↦ Φ t y)) v *
        (h - hStar) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hΦvv.le) (sq_nonneg _)
    linarith
  · rw [mertonGenerator_quad_identity hsigma hv hΦvv h, hred]
    have hcoeff : (1 / 2) * sigma ^ 2 * v ^ 2 * deriv (deriv (fun y ↦ Φ t y)) v < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hΦvv
    have hquad : (1 / 2) * sigma ^ 2 * v ^ 2 * deriv (deriv (fun y ↦ Φ t y)) v *
        (h - hStar) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hcoeff (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith [hΦv_ne]

/-- Closed-form value function `Φ(t, v)` solving the Merton HJB equation for HARA utility
parameter `q`, horizon `T`, risk-free rate `r`, drift `mu`, and volatility `sigma`. -/
noncomputable def mertonExplicitValue (r mu sigma q T t v : ℝ) : ℝ :=
  if q = 0 then
    Real.log v + (r + (mu - r) ^ 2 / (2 * sigma ^ 2)) * (T - t)
  else
    Real.exp (q * (r + (mu - r) ^ 2 / (2 * sigma ^ 2 * (1 - q))) * (T - t)) * (v ^ q / q)

/-- Explicit defining formula for `mertonExplicitValue`. -/
theorem mertonExplicitValue_def (r mu sigma q T t v : ℝ) :
    mertonExplicitValue r mu sigma q T t v =
      if q = 0 then
        Real.log v + (r + (mu - r) ^ 2 / (2 * sigma ^ 2)) * (T - t)
      else
        Real.exp (q * (r + (mu - r) ^ 2 / (2 * sigma ^ 2 * (1 - q))) * (T - t)) *
          (v ^ q / q) := rfl

/-- At `q = 0`, `mertonExplicitValue` reduces to the logarithmic value function. -/
@[simp, grind =]
theorem mertonExplicitValue_zero (r mu sigma T t v : ℝ) :
    mertonExplicitValue r mu sigma 0 T t v =
      Real.log v + (r + (mu - r) ^ 2 / (2 * sigma ^ 2)) * (T - t) := by
  simp [mertonExplicitValue]

/-- For `q ≠ 0`, `mertonExplicitValue` reduces to the power value function. -/
@[simp, grind =]
theorem mertonExplicitValue_ne_zero (r mu sigma : ℝ) {q : ℝ} (hq : q ≠ 0) (T t v : ℝ) :
    mertonExplicitValue r mu sigma q T t v =
      Real.exp (q * (r + (mu - r) ^ 2 / (2 * sigma ^ 2 * (1 - q))) * (T - t)) *
        (v ^ q / q) := by
  simp [mertonExplicitValue, hq]

/-- Verification of the closed-form Merton HJB solution: for `0 < sigma`, `q < 1`, `0 < v`,
and `t : ℝ`, `Φ := mertonExplicitValue r mu sigma q T` is strictly increasing and strictly
concave in `v`, induces the feedback share `mertonOptimalShare r mu sigma q`, annihilates the
Merton generator at that share, and matches `haraUtility q v` at `t = T`. -/
theorem merton_explicit_hjb_solution {r mu sigma q : ℝ} (hsigma : 0 < sigma) (hq : q < 1)
    (T t : ℝ) {v : ℝ} (hv : 0 < v) :
    let Φ := mertonExplicitValue r mu sigma q T
    0 < deriv (fun y ↦ Φ t y) v ∧
    deriv (deriv (fun y ↦ Φ t y)) v < 0 ∧
    -((mu - r) * deriv (fun y ↦ Φ t y) v) /
        (v * sigma ^ 2 * deriv (deriv (fun y ↦ Φ t y)) v) =
      mertonOptimalShare r mu sigma q ∧
    mertonGenerator r mu sigma (mertonOptimalShare r mu sigma q) Φ t v = 0 ∧
    Φ T v = haraUtility q v := by
  intro Φ
  by_cases hq0 : q = 0
  · subst hq0
    set c₀ := r + (mu - r) ^ 2 / (2 * sigma ^ 2)
    have hΦ_eq : ∀ s y, Φ s y = Real.log y + c₀ * (T - s) := fun s y ↦
      mertonExplicitValue_zero r mu sigma T s y
    have hdt : HasDerivAt (fun s ↦ Φ s v) (-c₀) t := by
      simp_rw [hΦ_eq]
      refine ((hasDerivAt_const t (Real.log v)).add
        (((hasDerivAt_id t).const_sub T).const_mul c₀)).congr_deriv ?_
      simp only [mul_neg, mul_one, zero_add]
    have hdy : ∀ {y : ℝ}, 0 < y → HasDerivAt (fun u ↦ Φ t u) y⁻¹ y := by
      intro y hy
      simp_rw [hΦ_eq]
      exact (Real.hasDerivAt_log hy.ne').add_const _
    have hdy_eq : deriv (fun u ↦ Φ t u) =ᶠ[nhds v] fun y : ℝ ↦ y⁻¹ :=
      eventually_of_mem (Ioi_mem_nhds hv) fun y hy ↦ (hdy hy).deriv
    have hd2y : HasDerivAt (deriv (fun u ↦ Φ t u)) (-(v ^ 2)⁻¹) v :=
      (hasDerivAt_inv hv.ne').congr_of_eventuallyEq hdy_eq
    have h1 : deriv (fun u ↦ Φ t u) v = v⁻¹ := (hdy hv).deriv
    have h2 : deriv (deriv (fun u ↦ Φ t u)) v = -(v ^ 2)⁻¹ := hd2y.deriv
    refine ⟨by rw [h1]; exact inv_pos.mpr hv,
      by rw [h2]; exact neg_lt_zero.mpr (inv_pos.mpr (sq_pos_of_pos hv)), ?_, ?_, ?_⟩
    · rw [h1, h2, mertonOptimalShare_def]
      field_simp [hv.ne', hsigma.ne']
      ring
    · rw [mertonGenerator_def, hdt.deriv, h1, h2, mertonOptimalShare_def]
      dsimp only [c₀]
      field_simp [hv.ne', hsigma.ne']
      ring
    · simp [Φ]
  · set c₁ := r + (mu - r) ^ 2 / (2 * sigma ^ 2 * (1 - q))
    set ρ := q * c₁
    have hΦ_eq : ∀ s y, Φ s y = Real.exp (ρ * (T - s)) * (y ^ q / q) := fun s y ↦
      mertonExplicitValue_ne_zero r mu sigma hq0 T s y
    have hdt : HasDerivAt (fun s ↦ Φ s v) (-c₁ * Real.exp (ρ * (T - t)) * v ^ q) t := by
      simp_rw [hΦ_eq]
      have hexp : HasDerivAt (fun s ↦ Real.exp (ρ * (T - s)))
          (Real.exp (ρ * (T - t)) * (-ρ)) t :=
        (((hasDerivAt_id t).const_sub T).const_mul ρ).exp.congr_deriv (by simp)
      refine (hexp.mul_const (v ^ q / q)).congr_deriv ?_
      dsimp only [ρ]
      field_simp [hq0]
    have hdy : ∀ {y : ℝ}, 0 < y →
        HasDerivAt (fun u ↦ Φ t u) (Real.exp (ρ * (T - t)) * y ^ (q - 1)) y := by
      intro y hy
      simp_rw [hΦ_eq]
      refine (((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).div_const q).const_mul
        (Real.exp (ρ * (T - t)))).congr_deriv ?_
      field_simp [hq0]
    have hdy_eq : deriv (fun u ↦ Φ t u) =ᶠ[nhds v]
        fun y : ℝ ↦ Real.exp (ρ * (T - t)) * y ^ (q - 1) :=
      eventually_of_mem (Ioi_mem_nhds hv) fun y hy ↦ (hdy hy).deriv
    have hd2y : HasDerivAt (deriv (fun u ↦ Φ t u))
        (Real.exp (ρ * (T - t)) * ((q - 1) * v ^ (q - 2))) v := by
      have hpow := (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hv.ne')).const_mul
        (Real.exp (ρ * (T - t)))
      refine hpow.congr_of_eventuallyEq hdy_eq |>.congr_deriv ?_
      ring_nf
    have h1 : deriv (fun u ↦ Φ t u) v = Real.exp (ρ * (T - t)) * v ^ (q - 1) := (hdy hv).deriv
    have h2 : deriv (deriv (fun u ↦ Φ t u)) v =
        Real.exp (ρ * (T - t)) * ((q - 1) * v ^ (q - 2)) := hd2y.deriv
    have hqm1 : q - 1 < 0 := sub_neg.mpr hq
    have h1mq : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
    have hv1 : v * v ^ (q - 2) = v ^ (q - 1) := by
      nth_rw 1 [← Real.rpow_one v]
      rw [← Real.rpow_add hv]
      ring_nf
    have hv2 : v * v ^ (q - 1) = v ^ q := by
      nth_rw 1 [← Real.rpow_one v]
      rw [← Real.rpow_add hv]
      ring_nf
    have hv3 : v ^ 2 * v ^ (q - 2) = v ^ q := by
      rw [← Real.rpow_two v, ← Real.rpow_add hv]
      ring_nf
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h1]
      exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hv _)
    · rw [h2]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _)
        (mul_neg_of_neg_of_pos hqm1 (Real.rpow_pos_of_pos hv _))
    · rw [h1, h2, mertonOptimalShare_def]
      have hden_eq : v * sigma ^ 2 * (Real.exp (ρ * (T - t)) * ((q - 1) * v ^ (q - 2))) =
          sigma ^ 2 * (q - 1) * Real.exp (ρ * (T - t)) * (v * v ^ (q - 2)) := by ring
      rw [hden_eq, hv1]
      have hexp_ne : Real.exp (ρ * (T - t)) ≠ 0 := (Real.exp_pos _).ne'
      have hvp_ne : v ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hv _).ne'
      field_simp [hsigma.ne', h1mq, hqm1.ne, hexp_ne, hvp_ne]
      ring
    · rw [mertonGenerator_def, hdt.deriv, h1, h2, mertonOptimalShare_def]
      have hterm1 : (mu * ((mu - r) / (sigma ^ 2 * (1 - q))) +
          r * (1 - (mu - r) / (sigma ^ 2 * (1 - q)))) *
          v * (Real.exp (ρ * (T - t)) * v ^ (q - 1)) =
          (mu * ((mu - r) / (sigma ^ 2 * (1 - q))) +
            r * (1 - (mu - r) / (sigma ^ 2 * (1 - q)))) *
            Real.exp (ρ * (T - t)) * (v * v ^ (q - 1)) := by ring
      have hterm2 : (1 / 2) * sigma ^ 2 * ((mu - r) / (sigma ^ 2 * (1 - q))) ^ 2 *
          v ^ 2 * (Real.exp (ρ * (T - t)) * ((q - 1) * v ^ (q - 2))) =
          (1 / 2) * sigma ^ 2 * ((mu - r) / (sigma ^ 2 * (1 - q))) ^ 2 *
            (q - 1) * Real.exp (ρ * (T - t)) * (v ^ 2 * v ^ (q - 2)) := by ring
      rw [hterm1, hterm2, hv2, hv3]
      dsimp only [c₁]
      field_simp [hsigma.ne', h1mq]
      ring
    · simp [Φ, hq0]

/-- Expected HARA utility and logarithmic capital growth rate under geometric Brownian motion:
for any pre-Brownian motion `W`, positive initial wealth `v`, `0 < sigma`, `q < 1`, and `0 < t`,
the expected power utility (`q ≠ 0`) has closed form `(v ^ q / q) * exp ((q * (r + (mu - r) * h) +
q * (q - 1) * (sigma * h) ^ 2 / 2) * t)` maximized over `h : ℝ` at `mertonOptimalShare r mu
sigma q`, and for all `q < 1` the expected log-growth rate at `mertonOptimalShare r mu sigma q`
equals `mertonGrowthExponent r mu sigma q`. -/
theorem merton_gbm_expected_utility_and_log_growth
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : ProbabilityTheory.IsPreBrownianReal W P)
    {v r mu sigma q : ℝ} (hv : 0 < v) (hsigma : 0 < sigma) (hq : q < 1)
    {t : ℝ≥0} (ht : 0 < t) :
    let V : ℝ → ℝ≥0 → Ω → ℝ := fun h s ω ↦
      TauCeti.Probability.geometricBrownianMotion v (r + (mu - r) * h) (sigma * h) W s ω
    (q ≠ 0 → ∀ h : ℝ,
      ∫ ω, haraUtility q (V h t ω) ∂P =
        (v ^ q / q) * Real.exp
          ((q * (r + (mu - r) * h) + q * (q - 1) * (sigma * h) ^ 2 / 2) * (t : ℝ))) ∧
    (q ≠ 0 → ∀ h : ℝ,
      ∫ ω, haraUtility q (V h t ω) ∂P ≤
        ∫ ω, haraUtility q (V (mertonOptimalShare r mu sigma q) t ω) ∂P) ∧
    ((1 / (t : ℝ)) *
      ∫ ω, Real.log (V (mertonOptimalShare r mu sigma q) t ω / v) ∂P =
      mertonGrowthExponent r mu sigma q) := by
  intro V
  have hutil : q ≠ 0 → ∀ h : ℝ,
      ∫ ω, haraUtility q (V h t ω) ∂P =
        (v ^ q / q) * Real.exp
          ((q * (r + (mu - r) * h) + q * (q - 1) * (sigma * h) ^ 2 / 2) * (t : ℝ)) := by
    intro hq0 h
    have hfun : (fun ω ↦ haraUtility q (V h t ω)) = fun ω ↦ V h t ω ^ q / q :=
      funext fun ω ↦ haraUtility_ne_zero hq0 (V h t ω)
    rw [hfun, integral_div,
      hW.integral_rpow_geometricBrownianMotion v (r + (mu - r) * h) (sigma * h) q t]
    ring
  refine ⟨hutil, fun hq0 h ↦ ?_, ?_⟩
  · rw [hutil hq0 h, hutil hq0 (mertonOptimalShare r mu sigma q)]
    set hStar := mertonOptimalShare r mu sigma q
    set φ : ℝ → ℝ := fun u ↦ q * (r + (mu - r) * u) + q * (q - 1) * (sigma * u) ^ 2 / 2
    have hdiff : φ h - φ hStar = (1 / 2) * (q * (q - 1)) * sigma ^ 2 * (h - hStar) ^ 2 := by
      dsimp only [φ, hStar, mertonOptimalShare]
      field_simp [hsigma.ne', sub_ne_zero.mpr hq.ne']
      ring
    rcases lt_or_gt_of_ne hq0.symm with hq_pos | hq_neg
    · have hφ_le : φ h * (t : ℝ) ≤ φ hStar * (t : ℝ) := by
        have hle : φ h - φ hStar ≤ 0 := by
          rw [hdiff]
          have hqq : q * (q - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq_pos.le (sub_neg.mpr hq).le
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hqq)
              (sq_nonneg _))
            (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (sub_nonpos.mp hle) t.coe_nonneg
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hφ_le)
        (div_nonneg (Real.rpow_pos_of_pos hv q).le hq_pos.le)
    · have hφ_le : φ hStar * (t : ℝ) ≤ φ h * (t : ℝ) := by
        have hle : 0 ≤ φ h - φ hStar := by
          rw [hdiff]
          have hqq : 0 < q * (q - 1) := mul_pos_of_neg_of_neg hq_neg (sub_neg.mpr hq)
          positivity
        exact mul_le_mul_of_nonneg_right (sub_nonneg.mp hle) t.coe_nonneg
      exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr hφ_le)
        (div_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hv q).le hq_neg.le)
  · set hStar := mertonOptimalShare r mu sigma q
    set μp := r + (mu - r) * hStar
    set σp := sigma * hStar
    have hlog_eq : (fun ω ↦ Real.log (V hStar t ω / v)) =
        fun ω ↦ (μp - σp ^ 2 / 2) * (t : ℝ) + σp * W t ω := by
      ext ω
      dsimp only [V]
      rw [TauCeti.Probability.geometricBrownianMotion_def, mul_div_cancel_left₀ _ hv.ne',
        Real.log_exp]
    have hint1 : Integrable (fun _ : Ω ↦ (μp - σp ^ 2 / 2) * (t : ℝ)) P := integrable_const _
    have hint2 : Integrable (fun ω ↦ σp * W t ω) P := (hW.integrable_eval t).const_mul σp
    rw [hlog_eq, integral_add hint1 hint2, integral_const, integral_const_mul,
      hW.integral_eval, mul_zero, add_zero, probReal_univ, one_smul]
    have h1mq : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
    have hexp_eq : μp - σp ^ 2 / 2 = mertonGrowthExponent r mu sigma q := by
      dsimp only [μp, σp, hStar, mertonOptimalShare, mertonGrowthExponent]
      rw [show (q - 1) ^ 2 = (1 - q) ^ 2 by ring]
      field_simp [hsigma.ne', h1mq]
      ring
    have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
    rw [hexp_eq]
    field_simp [ht_pos.ne']

/-- Expected logarithmic utility maximization for `q = 0`: under geometric Brownian motion with
`0 < v`, `0 < sigma`, and `0 < t`, `∫ ω, haraUtility 0 (V h t ω) ∂P` is maximized over all
`h : ℝ` at `h = mertonOptimalShare r mu sigma 0`. -/
theorem merton_gbm_log_utility_optimal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : ProbabilityTheory.IsPreBrownianReal W P)
    {v r mu sigma : ℝ} (hv : 0 < v) (hsigma : 0 < sigma) {t : ℝ≥0} (ht : 0 < t) :
    let V : ℝ → ℝ≥0 → Ω → ℝ := fun h s ω ↦
      TauCeti.Probability.geometricBrownianMotion v (r + (mu - r) * h) (sigma * h) W s ω
    ∀ h : ℝ,
      ∫ ω, haraUtility 0 (V h t ω) ∂P ≤
        ∫ ω, haraUtility 0 (V (mertonOptimalShare r mu sigma 0) t ω) ∂P := by
  intro V h
  have eval_log : ∀ u : ℝ, ∫ ω, haraUtility 0 (V u t ω) ∂P =
      Real.log v + ((r + (mu - r) * u) - (sigma * u) ^ 2 / 2) * (t : ℝ) := by
    intro u
    have hfun : (fun ω ↦ haraUtility 0 (V u t ω)) =
        fun ω ↦ Real.log v + ((r + (mu - r) * u) - (sigma * u) ^ 2 / 2) * (t : ℝ) +
          (sigma * u) * W t ω := by
      ext ω
      dsimp only [V]
      rw [haraUtility_zero, TauCeti.Probability.geometricBrownianMotion_def,
        Real.log_mul hv.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hfun, integral_add (integrable_const _) ((hW.integrable_eval t).const_mul _),
      integral_const, integral_const_mul, hW.integral_eval, mul_zero, add_zero, probReal_univ,
      one_smul]
  rw [eval_log h, eval_log (mertonOptimalShare r mu sigma 0)]
  set hStar := mertonOptimalShare r mu sigma 0
  have hdiff : ((r + (mu - r) * h) - (sigma * h) ^ 2 / 2) -
      ((r + (mu - r) * hStar) - (sigma * hStar) ^ 2 / 2) =
      -(1 / 2) * sigma ^ 2 * (h - hStar) ^ 2 := by
    dsimp only [hStar, mertonOptimalShare]
    field_simp [hsigma.ne']
    ring
  have hle : ((r + (mu - r) * h) - (sigma * h) ^ 2 / 2) ≤
      ((r + (mu - r) * hStar) - (sigma * hStar) ^ 2 / 2) := by
    have hnonpos : -(1 / 2) * sigma ^ 2 * (h - hStar) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (h - hStar)]
    linarith
  linarith [mul_le_mul_of_nonneg_right hle (NNReal.coe_pos.mpr ht).le]

/-! ### 2. Collective Investor-Opinion MFG and Global Riccati Criterion -/

/-- Parameters for the collective investor-opinion mean field game: risk-free rate `r`,
volatility `sigma > 0`, HARA utility exponent `q < 1`, growth-rate weight `beta ≥ 0`,
consensus-penalty weight `gamma ≥ 0`, and true asset drift `muBar`. -/
structure CollectiveMfgParams where
  /-- Risk-free interest rate. -/
  r : ℝ
  /-- Risky asset volatility (`0 < sigma`). -/
  sigma : ℝ
  /-- HARA utility exponent (`q < 1`). -/
  q : ℝ
  /-- Capital growth weight (`0 ≤ beta`). -/
  beta : ℝ
  /-- Drift consensus-penalty weight (`0 ≤ gamma`). -/
  gamma : ℝ
  /-- True unknown drift of the risky asset. -/
  muBar : ℝ
  /-- Positivity of volatility. -/
  hsigma : 0 < sigma
  /-- Risk-aversion / concavity upper bound `q < 1`. -/
  hq : q < 1
  /-- Nonnegativity of capital growth weight. -/
  hbeta : 0 ≤ beta
  /-- Nonnegativity of consensus-penalty weight. -/
  hgamma : 0 ≤ gamma

/-- Canonical non-degenerate subcritical sample instance of `CollectiveMfgParams`. -/
noncomputable instance instCollectiveMfgParamsSample : Inhabited CollectiveMfgParams where
  default :=
    { r := 1 / 20
      sigma := 1
      q := 1 / 4
      beta := 1
      gamma := 2
      muBar := 1 / 10
      hsigma := by norm_num
      hq := by norm_num
      hbeta := by norm_num
      hgamma := by norm_num }

namespace CollectiveMfgParams

/-- Growth-rate curvature coefficient `R = (1 - 2 * q) / (2 * sigma ^ 2 * (q - 1) ^ 2)`. -/
noncomputable def R (p : CollectiveMfgParams) : ℝ :=
  (1 - 2 * p.q) / (2 * p.sigma ^ 2 * (p.q - 1) ^ 2)

/-- Explicit defining formula for `CollectiveMfgParams.R`. -/
theorem R_def (p : CollectiveMfgParams) :
    p.R = (1 - 2 * p.q) / (2 * p.sigma ^ 2 * (p.q - 1) ^ 2) := rfl

/-- Quadratic running-cost coefficient `a = beta * R - gamma`. -/
noncomputable def a (p : CollectiveMfgParams) : ℝ := p.beta * p.R - p.gamma

/-- Explicit defining formula for `CollectiveMfgParams.a`. -/
theorem a_def (p : CollectiveMfgParams) : p.a = p.beta * p.R - p.gamma := rfl

/-- Linear running-cost coefficient `b = 2 * (gamma * muBar - beta * R * r)`. -/
noncomputable def b (p : CollectiveMfgParams) : ℝ :=
  2 * (p.gamma * p.muBar - p.beta * p.R * p.r)

/-- Explicit defining formula for `CollectiveMfgParams.b`. -/
theorem b_def (p : CollectiveMfgParams) :
    p.b = 2 * (p.gamma * p.muBar - p.beta * p.R * p.r) := rfl

/-- Constant running-cost coefficient `c = beta * r + beta * R * r ^ 2 - gamma * muBar ^ 2`. -/
noncomputable def c (p : CollectiveMfgParams) : ℝ :=
  p.beta * p.r + p.beta * p.R * p.r ^ 2 - p.gamma * p.muBar ^ 2

/-- Explicit defining formula for `CollectiveMfgParams.c`. -/
theorem c_def (p : CollectiveMfgParams) :
    p.c = p.beta * p.r + p.beta * p.R * p.r ^ 2 - p.gamma * p.muBar ^ 2 := rfl

/-- Terminal quadratic coefficient `AT = R`. -/
noncomputable def AT (p : CollectiveMfgParams) : ℝ := p.R

/-- Explicit defining formula for `CollectiveMfgParams.AT`. -/
theorem AT_def (p : CollectiveMfgParams) : p.AT = p.R := rfl

/-- Terminal linear coefficient `BT = -2 * R * r`. -/
noncomputable def BT (p : CollectiveMfgParams) : ℝ := -2 * p.R * p.r

/-- Explicit defining formula for `CollectiveMfgParams.BT`. -/
theorem BT_def (p : CollectiveMfgParams) : p.BT = -2 * p.R * p.r := rfl

/-- Terminal constant coefficient `CT = r + R * r ^ 2`. -/
noncomputable def CT (p : CollectiveMfgParams) : ℝ := p.r + p.R * p.r ^ 2

/-- Explicit defining formula for `CollectiveMfgParams.CT`. -/
theorem CT_def (p : CollectiveMfgParams) : p.CT = p.r + p.R * p.r ^ 2 := rfl

/-- Consensus equilibrium drift `Q_* = (r * beta * R - gamma * muBar) / (beta * R - gamma)`. -/
noncomputable def consensusTarget (p : CollectiveMfgParams) : ℝ :=
  (p.r * p.beta * p.R - p.gamma * p.muBar) / (p.beta * p.R - p.gamma)

/-- Explicit defining formula for `CollectiveMfgParams.consensusTarget`. -/
theorem consensusTarget_def (p : CollectiveMfgParams) :
    p.consensusTarget = (p.r * p.beta * p.R - p.gamma * p.muBar) / (p.beta * p.R - p.gamma) := rfl

/-- Collective MFG running payoff `beta * mertonGrowthExponent r mu sigma q -
gamma * (mu - muBar) ^ 2`. -/
noncomputable def runningCost (p : CollectiveMfgParams) (mu : ℝ) : ℝ :=
  p.beta * mertonGrowthExponent p.r mu p.sigma p.q - p.gamma * (mu - p.muBar) ^ 2

/-- Explicit defining formula for `CollectiveMfgParams.runningCost`. -/
theorem runningCost_def (p : CollectiveMfgParams) (mu : ℝ) :
    p.runningCost mu =
      p.beta * mertonGrowthExponent p.r mu p.sigma p.q - p.gamma * (mu - p.muBar) ^ 2 := rfl

/-- Collective MFG terminal payoff `r + R * (mu - r) ^ 2`. -/
noncomputable def terminalPayoff (p : CollectiveMfgParams) (mu : ℝ) : ℝ :=
  p.r + p.R * (mu - p.r) ^ 2

/-- Explicit defining formula for `CollectiveMfgParams.terminalPayoff`. -/
theorem terminalPayoff_def (p : CollectiveMfgParams) (mu : ℝ) :
    p.terminalPayoff mu = p.r + p.R * (mu - p.r) ^ 2 := rfl

/-- Quadratic polynomial identity `runningCost mu = a * mu ^ 2 + b * mu + c`. -/
theorem runningCost_eq_quadratic (p : CollectiveMfgParams) (mu : ℝ) :
    p.runningCost mu = p.a * mu ^ 2 + p.b * mu + p.c := by
  rw [runningCost_def, mertonGrowthExponent_def, a_def, b_def, c_def, R_def]; ring

/-- Quadratic polynomial identity `terminalPayoff mu = AT * mu ^ 2 + BT * mu + CT`. -/
theorem terminalPayoff_eq_quadratic (p : CollectiveMfgParams) (mu : ℝ) :
    p.terminalPayoff mu = p.AT * mu ^ 2 + p.BT * mu + p.CT := by
  rw [terminalPayoff_def, AT_def, BT_def, CT_def]; ring

/-- Equilibrium identity `consensusTarget = -b / (2 * a)`. -/
theorem consensusTarget_eq_neg_b_div_two_a (p : CollectiveMfgParams) :
    p.consensusTarget = -p.b / (2 * p.a) := by
  rw [consensusTarget_def, a_def, b_def]
  have hnum : -(2 * (p.gamma * p.muBar - p.beta * p.R * p.r)) =
      2 * (p.r * p.beta * p.R - p.gamma * p.muBar) := by ring
  rw [hnum, mul_div_mul_left _ _ two_ne_zero]

end CollectiveMfgParams

/-- Integrating-factor linear coefficient `B(t)` on `[0, T]` (`0 ≤ T`) for the collective
investor-opinion MFG (`lam = 0`) given Riccati coefficient `A`. -/
noncomputable def mfgRiccatiB (p : CollectiveMfgParams) {T : ℝ} (hT : 0 ≤ T)
    (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  let AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
  let I : ℝ → ℝ := fun s ↦ ∫ u in T..s, 2 * AExt u
  Real.exp (-I t) * (p.BT - ∫ u in T..t, Real.exp (I u) * p.b)

/-- Explicit defining formula for `mfgRiccatiB`. -/
theorem mfgRiccatiB_def (p : CollectiveMfgParams) {T : ℝ} (hT : 0 ≤ T)
    (A : ℝ → ℝ) (t : ℝ) :
    mfgRiccatiB p hT A t =
      let AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
      let I : ℝ → ℝ := fun s ↦ ∫ u in T..s, 2 * AExt u
      Real.exp (-I t) * (p.BT - ∫ u in T..t, Real.exp (I u) * p.b) := rfl

/-- Antiderivative constant-term coefficient `C(t)` on `[0, T]` (`0 ≤ T`) for the collective
investor-opinion MFG (`lam = 0`) given `(A, B)`. -/
noncomputable def mfgRiccatiC (p : CollectiveMfgParams) (delta : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (A B : ℝ → ℝ) (t : ℝ) : ℝ :=
  let AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
  p.CT + ∫ u in T..t, (-(1 / 2) * B u ^ 2 - delta ^ 2 * AExt u - p.c)

/-- Explicit defining formula for `mfgRiccatiC`. -/
theorem mfgRiccatiC_def (p : CollectiveMfgParams) (delta : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (A B : ℝ → ℝ) (t : ℝ) :
    mfgRiccatiC p delta hT A B t =
      let AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
      p.CT + ∫ u in T..t, (-(1 / 2) * B u ^ 2 - delta ^ 2 * AExt u - p.c) := rfl

private theorem continuous_projIcc_comp' {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    Continuous (fun u : ℝ ↦ f (Set.projIcc 0 T hT u)) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _

private theorem mfgRiccatiB_spec (p : CollectiveMfgParams) {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → ℝ} (hA : ContinuousOn A (Set.Icc 0 T)) :
    let B := mfgRiccatiB p hT A
    Differentiable ℝ B ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivAt B (-2 * A t * B t - p.b) t) ∧
    B T = p.BT := by
  intro B
  set AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
  set I : ℝ → ℝ := fun s ↦ ∫ u in T..s, 2 * AExt u
  set J : ℝ → ℝ := fun s ↦ ∫ u in T..s, Real.exp (I u) * p.b
  have hAExt : Continuous AExt := continuous_projIcc_comp' hT hA
  have hI_d : ∀ t : ℝ, HasDerivAt I (2 * AExt t) t := fun t ↦
    ((continuous_const.mul hAExt).integral_hasStrictDerivAt T t).hasDerivAt
  have hI_c : Continuous I := continuous_iff_continuousAt.mpr fun t ↦ (hI_d t).continuousAt
  have hJ_d : ∀ t : ℝ, HasDerivAt J (Real.exp (I t) * p.b) t := fun t ↦
    ((hI_c.rexp.mul continuous_const).integral_hasStrictDerivAt T t).hasDerivAt
  have hB_d : ∀ t : ℝ, HasDerivAt B (-2 * AExt t * B t - p.b) t := fun t ↦ by
    refine ((hI_d t).neg.exp.mul ((hasDerivAt_const t p.BT).sub (hJ_d t))).congr_deriv ?_
    have hexp : Real.exp (-I t) * Real.exp (I t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    change Real.exp (-I t) * -(2 * AExt t) * (p.BT - J t) +
        Real.exp (-I t) * (0 - Real.exp (I t) * p.b) =
      -2 * AExt t * (Real.exp (-I t) * (p.BT - J t)) - p.b
    linear_combination -p.b * hexp
  refine ⟨fun t ↦ (hB_d t).differentiableAt, fun t ht ↦ ?_, ?_⟩
  · refine (hB_d t).congr_deriv ?_
    simp only [AExt, Set.projIcc_of_mem hT ht]
  · simp [B, mfgRiccatiB]

private theorem mfgRiccatiC_spec (p : CollectiveMfgParams) (delta : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {A B : ℝ → ℝ} (hA : ContinuousOn A (Set.Icc 0 T)) (hB : Continuous B) :
    let C := mfgRiccatiC p delta hT A B
    Differentiable ℝ C ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivAt C (-(1 / 2) * B t ^ 2 - delta ^ 2 * A t - p.c) t) ∧
    C T = p.CT := by
  intro C
  set AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
  set integrand : ℝ → ℝ := fun u ↦ -(1 / 2) * B u ^ 2 - delta ^ 2 * AExt u - p.c
  have hAExt : Continuous AExt := continuous_projIcc_comp' hT hA
  have hint_c : Continuous integrand :=
    ((continuous_const.mul (hB.pow 2)).sub (continuous_const.mul hAExt)).sub continuous_const
  have hC_d : ∀ t : ℝ, HasDerivAt C (integrand t) t := fun t ↦
    ((hint_c.integral_hasStrictDerivAt T t).const_add p.CT).hasDerivAt
  refine ⟨fun t ↦ (hC_d t).differentiableAt, fun t ht ↦ ?_, ?_⟩
  · refine (hC_d t).congr_deriv ?_
    simp only [integrand, AExt, Set.projIcc_of_mem hT ht]
  · simp [C, mfgRiccatiC]

private theorem exists_smooth_Icc_extension {A A' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt A (A' t) (Set.Icc 0 T) t) :
    ∃ AExt : ℝ → ℝ, Set.EqOn AExt A (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivAt AExt (A' t) t := by
  let AExt : ℝ → ℝ := fun s ↦
    if s < 0 then A 0 + A' 0 * s else if s ≤ T then A s else A T + A' T * (s - T)
  have hEq : Set.EqOn AExt A (Set.Icc 0 T) := fun s hs ↦ by
    simp only [AExt, not_lt.mpr hs.1, ↓reduceIte, hs.2]
  refine ⟨AExt, hEq, fun t ht ↦ ?_⟩
  have hleft : HasDerivWithinAt AExt (A' t) (Set.Iic t) t := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hlin : HasDerivAt (fun s : ℝ ↦ A 0 + A' 0 * s) (A' 0) 0 :=
        ((hasDerivAt_const (0 : ℝ) (A 0)).add
          ((hasDerivAt_id (0 : ℝ)).const_mul (A' 0))).congr_deriv (by ring)
      refine hlin.hasDerivWithinAt.congr (fun s (hs : s ≤ 0) ↦ ?_) (by simp [AExt, hT])
      rcases eq_or_lt_of_le hs with rfl | hs_neg
      · simp [AExt, hT]
      · simp [AExt, hs_neg]
    · have hsub : HasDerivWithinAt AExt (A' t) (Set.Icc 0 t) t :=
        ((hA t ht).mono (Set.Icc_subset_Icc_right ht.2)).congr
          (fun s hs ↦ hEq (Set.Icc_subset_Icc_right ht.2 hs)) (hEq ht)
      exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE ht_pos)
  have hright : HasDerivWithinAt AExt (A' t) (Set.Ici t) t := by
    rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
    · have hlin : HasDerivAt (fun s : ℝ ↦ A T + A' T * (s - T)) (A' T) T :=
        ((hasDerivAt_const T (A T)).add
          (((hasDerivAt_id T).sub_const T).const_mul (A' T))).congr_deriv (by ring)
      rw [ht_eq]
      refine hlin.hasDerivWithinAt.congr (fun s (hs : T ≤ s) ↦ ?_) ?_
      · rcases eq_or_lt_of_le hs with rfl | hs_gt
        · simp [AExt, not_lt.mpr hT]
        · simp [AExt, not_lt.mpr (hT.trans hs_gt.le), not_le.mpr hs_gt]
      · simp [AExt, not_lt.mpr hT]
    · have hsub : HasDerivWithinAt AExt (A' t) (Set.Icc t T) t :=
        ((hA t ht).mono (Set.Icc_subset_Icc_left ht.1)).congr
          (fun s hs ↦ hEq (Set.Icc_subset_Icc_left ht.1 hs)) (hEq ht)
      exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht_lt)
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
  exact hleft.union hright

private theorem satisfiesHjbPde_of_quadratic_hasDerivAt {delta T : ℝ} {p : ℝ → ℝ}
    {a b c AT BT CT : ℝ} {AExt B C : ℝ → ℝ}
    (hp : ∀ t x : ℝ, Integrable (fun z ↦ ((AExt t * (x + z) ^ 2 + B t * (x + z) + C t) -
      (AExt t * x ^ 2 + B t * x + C t)) * p z))
    (hA : ∀ t ∈ Set.Icc 0 T, HasDerivAt AExt (-a - 2 * AExt t ^ 2) t)
    (hB : ∀ t ∈ Set.Icc 0 T, HasDerivAt B (-2 * AExt t * B t - b) t)
    (hC : ∀ t ∈ Set.Icc 0 T, HasDerivAt C (-(1 / 2) * B t ^ 2 - delta ^ 2 * AExt t - c) t)
    (hAT : AExt T = AT) (hBT : B T = BT) (hCT : C T = CT)
    {g : ℝ → ℝ → ℝ} (hg : ∀ t x : ℝ, g t x = a * x ^ 2 + b * x + c)
    {K : ℝ → ℝ} (hK : ∀ x : ℝ, K x = AT * x ^ 2 + BT * x + CT) :
    SatisfiesHjbPde delta 0 T p g K (fun t x ↦ AExt t * x ^ 2 + B t * x + C t) := by
  set Φ : ℝ → ℝ → ℝ := fun t x ↦ AExt t * x ^ 2 + B t * x + C t
  rw [satisfiesHjbPde_iff]
  refine ⟨fun t ht x ↦ ?_, fun x ↦ by simp [Φ, hAT, hBT, hCT, hK x]⟩
  have hdt : HasDerivAt (fun s ↦ Φ s x)
      ((-a - 2 * AExt t ^ 2) * x ^ 2 + (-2 * AExt t * B t - b) * x +
        (-(1 / 2) * B t ^ 2 - delta ^ 2 * AExt t - c)) t :=
    (((hA t ht).mul_const (x ^ 2)).add ((hB t ht).mul_const x)).add (hC t ht)
  have hdy : ∀ y : ℝ, HasDerivAt (fun u ↦ Φ t u) (2 * AExt t * y + B t) y := fun y ↦ by
    refine (((hasDerivAt_pow 2 y).const_mul (AExt t)).add
      ((hasDerivAt_id y).const_mul (B t))).add (hasDerivAt_const y (C t)) |>.congr_deriv ?_
    ring
  have hdy_eq : deriv (fun u ↦ Φ t u) = fun y ↦ 2 * AExt t * y + B t :=
    funext fun y ↦ (hdy y).deriv
  have hd2y : ∀ y : ℝ, HasDerivAt (deriv (fun u ↦ Φ t u)) (2 * AExt t) y := fun y ↦ by
    rw [hdy_eq]
    exact (((hasDerivAt_id y).const_mul (2 * AExt t)).add
      (hasDerivAt_const y (B t))).congr_deriv (by ring)
  refine ⟨hdt.deriv ▸ hdt.hasDerivWithinAt, fun y ↦ (hdy y).differentiableAt,
    fun y ↦ (hd2y y).differentiableAt, hp t x, ?_⟩
  rw [hjbOperator_def, hdt.deriv, (hdy x).deriv, (hd2y x).deriv, hg t x]
  ring

/-- Collective investor-opinion MFG Riccati reduction: for `0 ≤ T`, any solution `A` to
`A' = -p.a - 2 * A ^ 2` on `[0, T]` with `A T = p.AT` induces `B := mfgRiccatiB p hT A` and
`C := mfgRiccatiC p delta hT A B` solving `SatisfiesRiccatiSystem` uniquely on `[0, T]`, and
yields a quadratic solution to `SatisfiesHjbPde` (both for zero jump kernel and for any jump
probability density `IsJumpDensity`). -/
theorem collectiveMfg_riccati_reduction (p : CollectiveMfgParams) (delta : ℝ) {T : ℝ}
    (hT : 0 ≤ T) {A : ℝ → ℝ}
    (hA : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt A (-p.a - 2 * A t ^ 2) (Set.Icc 0 T) t)
    (hAT : A T = p.AT) :
    let B := mfgRiccatiB p hT A
    let C := mfgRiccatiC p delta hT A B
    SatisfiesRiccatiSystem 0 0 0 delta T
      (fun _ ↦ p.a) (fun _ ↦ p.b) (fun _ ↦ p.c) p.AT p.BT p.CT A B C ∧
    (∀ B' C' : ℝ → ℝ,
      SatisfiesRiccatiSystem 0 0 0 delta T
        (fun _ ↦ p.a) (fun _ ↦ p.b) (fun _ ↦ p.c) p.AT p.BT p.CT A B' C' →
      Set.EqOn B' B (Set.Icc 0 T) ∧ Set.EqOn C' C (Set.Icc 0 T)) ∧
    (∃ AExt : ℝ → ℝ, Set.EqOn AExt A (Set.Icc 0 T) ∧
      let Φ : ℝ → ℝ → ℝ := fun t mu ↦ AExt t * mu ^ 2 + B t * mu + C t
      SatisfiesHjbPde delta 0 T (fun _ ↦ 0) (fun _ ↦ p.runningCost) p.terminalPayoff Φ ∧
      (∀ jumpDens : ℝ → ℝ, IsJumpDensity jumpDens →
        SatisfiesHjbPde delta 0 T jumpDens (fun _ ↦ p.runningCost) p.terminalPayoff Φ)) ∧
    (0 < T → (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ A t) →
      let Φ : ℝ → ℝ → ℝ := fun t mu ↦ A t * mu ^ 2 + B t * mu + C t
      ∀ jumpDens : ℝ → ℝ, IsJumpDensity jumpDens →
        SatisfiesHjbPde delta 0 T jumpDens (fun _ ↦ p.runningCost) p.terminalPayoff Φ) := by
  intro B C
  have hA_cont : ContinuousOn A (Set.Icc 0 T) := fun t ht ↦ (hA t ht).continuousWithinAt
  obtain ⟨hB_diff, hB_ode, hBT⟩ := mfgRiccatiB_spec p hT hA_cont
  obtain ⟨hC_diff, hC_ode, hCT⟩ := mfgRiccatiC_spec p delta hT hA_cont hB_diff.continuous
  have hsys : SatisfiesRiccatiSystem 0 0 0 delta T
      (fun _ ↦ p.a) (fun _ ↦ p.b) (fun _ ↦ p.c) p.AT p.BT p.CT A B C := by
    rw [satisfiesRiccatiSystem_iff]
    refine ⟨fun t ht ↦ ⟨hA t ht, ?_, ?_⟩, hAT, hBT, hCT⟩
    · refine (hB_ode t ht).hasDerivWithinAt.congr_deriv ?_
      ring
    · refine (hC_ode t ht).hasDerivWithinAt.congr_deriv ?_
      ring
  refine ⟨hsys, fun B' C' hsys' ↦ ?_, ?_, fun hT_pos hA_diff jumpDens hjd ↦ ?_⟩
  · have h := lemma1_unique_riccatiSystem 0 0 0 delta hT hsys' hsys
    exact ⟨h.2.1, h.2.2⟩
  · obtain ⟨AExt, hEq, hAExt_d⟩ := exists_smooth_Icc_extension hT hA
    have hT_mem : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
    have hAExt_ode : ∀ t ∈ Set.Icc 0 T, HasDerivAt AExt (-p.a - 2 * AExt t ^ 2) t :=
      fun t ht ↦ by rw [hEq ht]; exact hAExt_d t ht
    have hB_ode' : ∀ t ∈ Set.Icc 0 T, HasDerivAt B (-2 * AExt t * B t - p.b) t :=
      fun t ht ↦ by rw [hEq ht]; exact hB_ode t ht
    have hC_ode' : ∀ t ∈ Set.Icc 0 T,
        HasDerivAt C (-(1 / 2) * B t ^ 2 - delta ^ 2 * AExt t - p.c) t :=
      fun t ht ↦ by rw [hEq ht]; exact hC_ode t ht
    have hAT' : AExt T = p.AT := (hEq hT_mem).trans hAT
    refine ⟨AExt, hEq, ?_, fun jumpDens hjd ↦ ?_⟩
    · refine satisfiesHjbPde_of_quadratic_hasDerivAt (fun t x ↦ by simp) hAExt_ode hB_ode'
        hC_ode' hAT' hBT hCT (fun _ mu ↦ p.runningCost_eq_quadratic mu)
        p.terminalPayoff_eq_quadratic
    · have hint : ∀ t x : ℝ, Integrable (fun z ↦
          ((AExt t * (x + z) ^ 2 + B t * (x + z) + C t) -
            (AExt t * x ^ 2 + B t * x + C t)) * jumpDens z) := by
        intro t x
        have hrew : (fun z : ℝ ↦
            ((AExt t * (x + z) ^ 2 + B t * (x + z) + C t) -
              (AExt t * x ^ 2 + B t * x + C t)) * jumpDens z) =
            fun z : ℝ ↦ (2 * AExt t * x + B t) * (z * jumpDens z) +
              AExt t * (z ^ 2 * jumpDens z) := by
          ext z
          ring
        rw [hrew]
        exact (hjd.integrable_mul_id.const_mul _).add
          ((isJumpDensity_iff.mp hjd).2.2.2.const_mul _)
      exact satisfiesHjbPde_of_quadratic_hasDerivAt hint hAExt_ode hB_ode' hC_ode'
        hAT' hBT hCT (fun _ mu ↦ p.runningCost_eq_quadratic mu) p.terminalPayoff_eq_quadratic
  · rw [lemma1_hjb_quadratic_reduction hT_pos hjd hA_diff (fun t _ ↦ hB_diff t)
      (fun t _ ↦ hC_diff t) (fun _ mu ↦ p.runningCost_eq_quadratic mu)
      p.terminalPayoff_eq_quadratic (fun _ _ ↦ rfl)]
    simpa [satisfiesRiccatiSystem_iff] using hsys

private theorem hasDerivAt_linear_sub (c T t : ℝ) :
    HasDerivAt (fun s ↦ c * (T - s)) (-c) t :=
  (((hasDerivAt_id t).const_sub T).const_mul c).congr_deriv (by ring)

private theorem riccati_oscillator_blowup {a AT T : ℝ} (hT : 0 < T)
    (hglob : ∃ A : ℝ → ℝ,
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt A (-a - 2 * A t ^ 2) (Set.Icc 0 T) t) ∧ A T = AT)
    {u u' : ℝ → ℝ} (hu : ∀ t : ℝ, HasDerivAt u (u' t) t)
    (hu' : ∀ t : ℝ, HasDerivAt u' (-2 * a * u t) t)
    (huT : u T = 1) (hu'T : u' T = 2 * AT) (hu0 : u 0 = 0) (hu'0 : 0 < u' 0) : False := by
  obtain ⟨A, hA, hAT⟩ := hglob
  set Q : ℝ → ℝ := fun t ↦ u' t - 2 * A t * u t
  have hA_cont : ContinuousOn A (Set.Icc 0 T) := fun t ht ↦ (hA t ht).continuousWithinAt
  have hQ_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt Q ((-2 * A t) • Q t) (Set.Icc 0 T) t := fun t ht ↦ by
    refine (((hu' t).hasDerivWithinAt).sub
      (((hA t ht).const_mul 2).mul (hu t).hasDerivWithinAt)).congr_deriv ?_
    simp only [Q, smul_eq_mul]
    ring
  have hQT : Q T = 0 := by simp [Q, hAT, huT, hu'T]
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    Set.ordConnected_Icc (continuousOn_const.mul hA_cont) hQ_deriv ⟨hT.le, le_rfl⟩
    ⟨le_rfl, hT.le⟩
  rw [hQT, smul_zero] at hsol
  have h0 : u' 0 = 2 * A 0 * u 0 := sub_eq_zero.mp hsol
  rw [hu0, mul_zero] at h0
  linarith

private theorem artanh_pos_of_mem_Ioo {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    0 < Real.artanh v := by
  by_contra hle
  rw [not_lt] at hle
  have htanh : Real.tanh (Real.artanh v) = v := Real.tanh_artanh ⟨by linarith, hv1⟩
  have hnonpos : Real.tanh (Real.artanh v) ≤ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr hle) (Real.cosh_pos _).le
  linarith

/-- Sharp global-existence characterization for the constant-coefficient terminal-value scalar
Riccati ODE `A' = -a - 2 * A ^ 2`, `A(T) = AT`: a solution exists on `[0, T]` for every
horizon `T > 0` if and only if `a ≤ 0` and `AT ≤ √(-a / 2)`. -/
theorem riccati_global_existence_iff (a AT : ℝ) :
    (∀ T : ℝ, 0 < T → ∃ A : ℝ → ℝ,
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt A (-a - 2 * A t ^ 2) (Set.Icc 0 T) t) ∧
      A T = AT) ↔
    (a ≤ 0 ∧ AT ≤ Real.sqrt (-a / 2)) := by
  constructor
  · intro hglob
    by_contra hnot
    rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
    · have hAT_gt : Real.sqrt (-a / 2) < AT := by
        by_contra hle; exact hnot ⟨ha_neg.le, not_lt.mp hle⟩
      set κ := Real.sqrt (-2 * a)
      have hκ : 0 < κ := Real.sqrt_pos.mpr (by linarith)
      have hκ_sq : κ ^ 2 = -2 * a := Real.sq_sqrt (by linarith)
      have hhalf : Real.sqrt (-a / 2) = κ / 2 := by
        rw [show κ = Real.sqrt (-2 * a) from rfl, show -2 * a = 4 * (-a / 2) by ring,
          Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two]
        ring
      have hAT_pos : 0 < AT := by linarith
      have hκ_lt : κ < 2 * AT := by linarith
      set v := κ / (2 * AT)
      have hv_pos : 0 < v := by positivity
      have hv_lt : v < 1 := (div_lt_one (by positivity)).mpr hκ_lt
      set α := Real.artanh v
      have hα_pos : 0 < α := artanh_pos_of_mem_Ioo hv_pos hv_lt
      have htanh : Real.tanh α = v := Real.tanh_artanh ⟨by linarith, hv_lt⟩
      set T := α / κ
      have hT : 0 < T := div_pos hα_pos hκ
      set u : ℝ → ℝ := fun t ↦ Real.cosh (κ * (T - t)) - (2 * AT / κ) * Real.sinh (κ * (T - t))
      set u' : ℝ → ℝ := fun t ↦ -κ * Real.sinh (κ * (T - t)) + 2 * AT * Real.cosh (κ * (T - t))
      have harg0 : κ * (T - 0) = α := by dsimp only [T]; rw [sub_zero, mul_div_cancel₀ _ hκ.ne']
      have hsinh_eq : Real.sinh α = Real.cosh α * (κ / (2 * AT)) := by
        rw [Real.tanh_eq_sinh_div_cosh] at htanh
        rw [mul_comm]
        exact (div_eq_iff (Real.cosh_pos α).ne').mp htanh
      refine riccati_oscillator_blowup hT (hglob T hT) (u := u) (u' := u') (fun t ↦ ?_)
        (fun t ↦ ?_) (by simp [u]) (by simp [u']) ?_ ?_
      · refine ((hasDerivAt_linear_sub κ T t).cosh.sub
          ((hasDerivAt_linear_sub κ T t).sinh.const_mul (2 * AT / κ))).congr_deriv ?_
        dsimp only [u']; field_simp [hκ.ne']; ring
      · refine (((hasDerivAt_linear_sub κ T t).sinh.const_mul (-κ)).add
          ((hasDerivAt_linear_sub κ T t).cosh.const_mul (2 * AT))).congr_deriv ?_
        dsimp only [u]
        rw [← hκ_sq]
        field_simp [hκ.ne']
        ring
      · dsimp only [u]; rw [harg0, hsinh_eq]; field_simp [hκ.ne', hAT_pos.ne']; ring
      · dsimp only [u']; rw [harg0, hsinh_eq]
        have hrew : -κ * (Real.cosh α * (κ / (2 * AT))) + 2 * AT * Real.cosh α =
            Real.cosh α * ((2 * AT) ^ 2 - κ ^ 2) / (2 * AT) := by
          field_simp [hAT_pos.ne']; ring
        rw [hrew]
        exact div_pos (mul_pos (Real.cosh_pos α)
          (sub_pos.mpr (sq_lt_sq' (by linarith) hκ_lt))) (by positivity)
    · simp only [neg_zero, zero_div, Real.sqrt_zero, le_refl, true_and, not_le] at hnot
      set T := 1 / (2 * AT)
      have hT : 0 < T := by positivity
      refine riccati_oscillator_blowup hT (hglob T hT)
        (u := fun t ↦ 1 - 2 * AT * (T - t)) (u' := fun _ ↦ 2 * AT)
        (fun t ↦ ((hasDerivAt_const t (1 : ℝ)).sub
          (hasDerivAt_linear_sub (2 * AT) T t)).congr_deriv (by ring))
        (fun t ↦ (hasDerivAt_const t (2 * AT)).congr_deriv (by ring))
        (by simp) (by simp) (by dsimp only [T]; field_simp [hnot.ne']; ring) (by linarith)
    · set ω := Real.sqrt (2 * a)
      have hω : 0 < ω := Real.sqrt_pos.mpr (by positivity)
      have hω_sq : ω ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
      set α := Real.arctan (2 * AT / ω)
      set T := (Real.pi / 2 - α) / ω
      have hT : 0 < T := div_pos (sub_pos.mpr (Real.arctan_lt_pi_div_two _)) hω
      set u : ℝ → ℝ := fun t ↦ Real.cos (ω * (T - t)) - (2 * AT / ω) * Real.sin (ω * (T - t))
      set u' : ℝ → ℝ := fun t ↦ ω * Real.sin (ω * (T - t)) + 2 * AT * Real.cos (ω * (T - t))
      have harg0 : ω * (T - 0) = Real.pi / 2 - α := by
        dsimp only [T]; rw [sub_zero, mul_div_cancel₀ _ hω.ne']
      refine riccati_oscillator_blowup hT (hglob T hT) (u := u) (u' := u') (fun t ↦ ?_)
        (fun t ↦ ?_) (by simp [u]) (by simp [u']) ?_ ?_
      · refine ((hasDerivAt_linear_sub ω T t).cos.sub
          ((hasDerivAt_linear_sub ω T t).sin.const_mul (2 * AT / ω))).congr_deriv ?_
        dsimp only [u']; field_simp [hω.ne']; ring
      · refine (((hasDerivAt_linear_sub ω T t).sin.const_mul ω).add
          ((hasDerivAt_linear_sub ω T t).cos.const_mul (2 * AT))).congr_deriv ?_
        dsimp only [u]
        have h2a : -2 * a = -(ω ^ 2) := by linarith [hω_sq]
        rw [h2a]
        field_simp [hω.ne']
        ring
      · dsimp only [u]
        rw [harg0, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
          Real.sin_arctan, Real.cos_arctan]
        ring
      · dsimp only [u']
        rw [harg0, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
          Real.sin_arctan, Real.cos_arctan]
        set s := Real.sqrt (1 + (2 * AT / ω) ^ 2)
        have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
        have hrew : ω * (1 / s) + 2 * AT * ((2 * AT / ω) / s) =
            (ω ^ 2 + (2 * AT) ^ 2) / (ω * s) := by field_simp [hω.ne', hs.ne']
        rw [hrew]; positivity
  · rintro ⟨ha, hAT⟩ T hT
    rcases eq_or_lt_of_le ha with rfl | ha_neg
    · simp only [neg_zero, zero_div, Real.sqrt_zero] at hAT
      exact ⟨zeroCaseRiccatiA AT T, zeroCase_solves_riccati
        ((zeroCase_nonvanishing_iff_all_nonneg AT).mpr hAT T hT.le)⟩
    · set m := Real.sqrt (-a / 2)
      have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
      have hm_sq : m ^ 2 = -a / 2 := Real.sq_sqrt (by linarith)
      have h2m : 2 * m ^ 2 = -a := by linarith
      rcases lt_trichotomy AT (-m) with hAT_lt | rfl | hAT_gt
      · set u := -m / AT
        have hu_pos : 0 < u := div_pos_of_neg_of_neg (neg_lt_zero.mpr hm) (by linarith)
        have hu_lt : u < 1 := by
          rw [show u = m / (-AT) from by ring, div_lt_one (by linarith)]; linarith
        set α := Real.artanh u
        have htanh : Real.tanh α = u := Real.tanh_artanh ⟨by linarith, hu_lt⟩
        set κ := Real.sqrt (-2 * a)
        have hκ : 0 < κ := Real.sqrt_pos.mpr (by linarith)
        have hmκ : m * κ = -a := by
          rw [← Real.sqrt_mul (by linarith : 0 ≤ -a / 2),
            show (-a / 2) * (-2 * a) = (-a) ^ 2 by ring, Real.sqrt_sq (by linarith)]
        set θ : ℝ → ℝ := fun t ↦ α + κ * (T - t)
        set A : ℝ → ℝ := fun t ↦ -m * (Real.cosh (θ t) / Real.sinh (θ t))
        refine ⟨A, fun t ht ↦ ?_, ?_⟩
        · have hθ_pos : 0 < θ t := by
            have hα : 0 < α := artanh_pos_of_mem_Ioo hu_pos hu_lt
            dsimp only [θ]; nlinarith [ht.2]
          have hsinh_ne : Real.sinh (θ t) ≠ 0 := (Real.sinh_pos_iff.mpr hθ_pos).ne'
          have hθ_d : HasDerivAt θ (-κ) t :=
            ((hasDerivAt_const t α).add (hasDerivAt_linear_sub κ T t)).congr_deriv (by ring)
          refine ((hθ_d.cosh.div hθ_d.sinh hsinh_ne).const_mul (-m)).hasDerivWithinAt.congr_deriv
            ?_
          dsimp only [A]
          field_simp [hsinh_ne]
          calc -(m * κ * (-Real.sinh (θ t) ^ 2 - -Real.cosh (θ t) ^ 2))
              = -(m * κ) * (Real.cosh (θ t) ^ 2 - Real.sinh (θ t) ^ 2) := by ring
            _ = a * (Real.cosh (θ t) ^ 2 - Real.sinh (θ t) ^ 2) := by rw [hmκ]; ring
            _ = -(Real.sinh (θ t) ^ 2 * a) - (2 * m ^ 2) * Real.cosh (θ t) ^ 2 := by
                rw [h2m]; ring
            _ = -(Real.sinh (θ t) ^ 2 * a) - m ^ 2 * Real.cosh (θ t) ^ 2 * 2 := by ring
        · have hθT : θ T = α := by simp [θ]
          have hAT_ne : AT ≠ 0 := by linarith
          dsimp only [A]
          rw [hθT]
          rw [Real.tanh_eq_sinh_div_cosh] at htanh
          rw [← inv_div, htanh]
          dsimp only [u]; field_simp [hm.ne', hAT_ne]
      · exact ⟨fun _ ↦ -m, fun t _ ↦ (hasDerivWithinAt_const t (Set.Icc 0 T) (-m)).congr_deriv
          (by linarith), rfl⟩
      · rcases eq_or_lt_of_le hAT with rfl | hAT_lt_m
        · exact ⟨fun _ ↦ m, fun t _ ↦ (hasDerivWithinAt_const t (Set.Icc 0 T) m).congr_deriv
            (by linarith), rfl⟩
        · have hsol := negCase_solves_riccati_and_B (b := 0) (lam := 0) (M := 0) (BT := 0)
            (T := T) ha_neg (abs_lt.mpr ⟨hAT_gt, hAT_lt_m⟩)
          exact ⟨negCaseRiccatiA a AT T, hsol.1, hsol.2.2.1⟩

/-- Non-degenerate spatial KFFP density witness for pure-diffusion (`lam = 0`, Section 3 Eq. `(25)`
and Section 4.1): for `0 < δ`, `0 < σ₀`, and `A ≡ 0, B ≡ 0`, the evolving Gaussian probability
density `m(t, x) = (2 * π * (σ₀ ^ 2 + δ ^ 2 * t)) ^ (-1 / 2 : ℝ) * exp (-x ^ 2 / (2 * (σ₀ ^ 2 +
δ ^ 2 * t)))` satisfies both `SatisfiesLinearizedKffpPde` and `SatisfiesKffpPde` on `[0, T] × ℝ`
for every `T : ℝ`. -/
theorem satisfiesKffpPde_gaussian_pure_diffusion {δ σ₀ : ℝ} (hδ : 0 < δ) (hσ₀ : 0 < σ₀)
    (T : ℝ) (C : ℝ → ℝ) :
    let v : ℝ → ℝ := fun t ↦ σ₀ ^ 2 + δ ^ 2 * t
    let m : ℝ → ℝ → ℝ := fun t x ↦
      if 0 < v t then (Real.sqrt (2 * Real.pi * v t))⁻¹ * Real.exp (-(x ^ 2) / (2 * v t)) else 0
    let m₀ : ℝ → ℝ := fun x ↦
      (Real.sqrt (2 * Real.pi * σ₀ ^ 2))⁻¹ * Real.exp (-(x ^ 2) / (2 * σ₀ ^ 2))
    (∀ x : ℝ, 0 < m₀ x) ∧
    SatisfiesLinearizedKffpPde δ 0 T (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) m₀ m ∧
    SatisfiesKffpPde δ 0 T (fun _ ↦ 0) (fun t _ ↦ C t) m₀ m := by
  intro v m m₀
  have hv_pos_Icc : ∀ t ∈ Set.Icc 0 T, 0 < v t := fun t ht ↦ by
    dsimp only [v]
    nlinarith [sq_pos_of_pos hσ₀, sq_pos_of_pos hδ, ht.1]
  have hm₀_pos : ∀ x : ℝ, 0 < m₀ x := fun x ↦ by
    dsimp only [m₀]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have hlin : SatisfiesLinearizedKffpPde δ 0 T (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) m₀ m := by
    rw [satisfiesLinearizedKffpPde_iff]
    refine ⟨fun t ht x ↦ ?_, fun x ↦ ?_⟩
    · have hvt : 0 < v t := hv_pos_Icc t ht
      have h2pi_vt : 0 < 2 * Real.pi * v t := by positivity
      have hv_nhds : ∀ᶠ s in nhds t, 0 < v s :=
        ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually
          (Ioi_mem_nhds hvt))
      have hm_ev : (fun s ↦ m s x) =ᶠ[nhds t]
          fun s ↦ (Real.sqrt (2 * Real.pi * v s))⁻¹ * Real.exp (-(x ^ 2) / (2 * v s)) :=
        hv_nhds.mono fun s hs ↦ by simp [m, hs]
      have hv_d : HasDerivAt v (δ ^ 2) t :=
        ((hasDerivAt_const t (σ₀ ^ 2)).add
          ((hasDerivAt_id t).const_mul (δ ^ 2))).congr_deriv (by ring)
      have h2pv_d : HasDerivAt (fun s ↦ 2 * Real.pi * v s) (2 * Real.pi * δ ^ 2) t :=
        hv_d.const_mul (2 * Real.pi)
      have hsqrt_d : HasDerivAt (fun s ↦ (Real.sqrt (2 * Real.pi * v s))⁻¹)
          (-(Real.sqrt (2 * Real.pi * v t))⁻¹ * (δ ^ 2 / (2 * v t))) t := by
        have hs := (h2pv_d.sqrt h2pi_vt.ne').inv (Real.sqrt_pos.mpr h2pi_vt).ne'
        refine hs.congr_deriv ?_
        rw [Real.sq_sqrt h2pi_vt.le]
        field_simp [Real.pi_ne_zero, hvt.ne', (Real.sqrt_pos.mpr h2pi_vt).ne']
      have hexp_t_d : HasDerivAt (fun s ↦ Real.exp (-(x ^ 2) / (2 * v s)))
          (Real.exp (-(x ^ 2) / (2 * v t)) * (x ^ 2 * δ ^ 2 / (2 * v t ^ 2))) t := by
        have h2v : HasDerivAt (fun s ↦ 2 * v s) (2 * δ ^ 2) t := hv_d.const_mul 2
        have hquot : HasDerivAt (fun s ↦ -(x ^ 2) / (2 * v s))
            (x ^ 2 * δ ^ 2 / (2 * v t ^ 2)) t := by
          refine ((hasDerivAt_const t (-(x ^ 2))).div h2v (by positivity)).congr_deriv ?_
          field_simp [hvt.ne']
          ring
        exact hquot.exp
      have hdt_core : HasDerivAt (fun s ↦ m s x)
          ((-(Real.sqrt (2 * Real.pi * v t))⁻¹ * (δ ^ 2 / (2 * v t))) *
              Real.exp (-(x ^ 2) / (2 * v t)) +
            (Real.sqrt (2 * Real.pi * v t))⁻¹ *
              (Real.exp (-(x ^ 2) / (2 * v t)) * (x ^ 2 * δ ^ 2 / (2 * v t ^ 2)))) t :=
        (hsqrt_d.mul hexp_t_d).congr_of_eventuallyEq hm_ev
      have hdt : HasDerivAt (fun s ↦ m s x)
          ((Real.sqrt (2 * Real.pi * v t))⁻¹ * Real.exp (-(x ^ 2) / (2 * v t)) *
            (δ ^ 2 * (x ^ 2 - v t) / (2 * v t ^ 2))) t := by
        refine hdt_core.congr_deriv ?_
        field_simp [hvt.ne']
        ring
      have hm_t_eq : m t = fun y ↦
          (Real.sqrt (2 * Real.pi * v t))⁻¹ * Real.exp (-(y ^ 2) / (2 * v t)) := by
        ext y
        simp [m, hvt]
      have hdy : ∀ y : ℝ, HasDerivAt (m t)
          ((Real.sqrt (2 * Real.pi * v t))⁻¹ * Real.exp (-(y ^ 2) / (2 * v t)) *
            (-y / v t)) y := fun y ↦ by
        rw [hm_t_eq]
        have harg : HasDerivAt (fun u : ℝ ↦ -(u ^ 2) / (2 * v t)) (-y / v t) y := by
          refine (((hasDerivAt_pow 2 y).neg).div_const (2 * v t)).congr_deriv ?_
          field_simp [hvt.ne']
          ring
        exact (harg.exp.const_mul _).congr_deriv (by ring)
      have hdy_eq : deriv (m t) = fun y ↦
          (Real.sqrt (2 * Real.pi * v t))⁻¹ * Real.exp (-(y ^ 2) / (2 * v t)) * (-y / v t) :=
        funext fun y ↦ (hdy y).deriv
      have hd2y : ∀ y : ℝ, HasDerivAt (deriv (m t))
          ((Real.sqrt (2 * Real.pi * v t))⁻¹ * Real.exp (-(y ^ 2) / (2 * v t)) *
            ((y ^ 2 - v t) / v t ^ 2)) y := fun y ↦ by
        rw [hdy_eq]
        have harg : HasDerivAt (fun u : ℝ ↦ -(u ^ 2) / (2 * v t)) (-y / v t) y := by
          refine (((hasDerivAt_pow 2 y).neg).div_const (2 * v t)).congr_deriv ?_
          field_simp [hvt.ne']
          ring
        have hlin_y : HasDerivAt (fun u : ℝ ↦ -u / v t) (-(1 / v t)) y := by
          refine (((hasDerivAt_id y).neg).div_const (v t)).congr_deriv ?_
          ring
        refine (((harg.exp.const_mul (Real.sqrt (2 * Real.pi * v t))⁻¹).mul hlin_y).congr_deriv ?_)
        field_simp [hvt.ne']
        ring
      refine ⟨hdt.deriv ▸ hdt.hasDerivWithinAt, fun y ↦ (hdy y).differentiableAt,
        fun y ↦ (hd2y y).differentiableAt, by simp, ?_⟩
      have h2m : deriv (deriv (m t)) x =
          (Real.sqrt (2 * Real.pi * v t))⁻¹ * Real.exp (-(x ^ 2) / (2 * v t)) *
            ((x ^ 2 - v t) / v t ^ 2) := (hd2y x).deriv
      have h2m' : deriv (deriv (fun y ↦ m t y)) x = deriv (deriv (m t)) x := rfl
      rw [hdt.deriv, h2m', h2m]
      field_simp [hvt.ne']
      ring
    · have hv0 : v 0 = σ₀ ^ 2 := by simp [v]
      have hv0_pos : 0 < v 0 := by rw [hv0]; exact sq_pos_of_pos hσ₀
      dsimp only [m, m₀]
      split_ifs
      rw [hv0]
  refine ⟨hm₀_pos, hlin, ?_⟩
  exact (satisfiesKffpPde_quadratic_iff (A := fun _ ↦ 0) (B := fun _ ↦ 0) (C := C)
    (fun t x ↦ by ring)).mpr hlin

/-- Sharp global-existence equivalence for the collective investor-opinion Riccati ODE
`A' = -p.a - 2 * A ^ 2`, `A(T) = p.AT` (governing the quadratic HJB ansatz for Eq. `(24)`): a
solution exists on `[0, T]` for every horizon `T > 0` if and only if `p.a ≤ 0` and
`p.AT ≤ √(-p.a / 2)`. -/
theorem collectiveMfg_global_existence_iff (p : CollectiveMfgParams) :
    (∀ T : ℝ, 0 < T → ∃ A : ℝ → ℝ,
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt A (-p.a - 2 * A t ^ 2) (Set.Icc 0 T) t) ∧
      A T = p.AT) ↔
    (p.a ≤ 0 ∧ p.AT ≤ Real.sqrt (-p.a / 2)) :=
  riccati_global_existence_iff p.a p.AT

/-- Strict subcritical turnpike convergence for the collective investor-opinion MFG: when
`p.a < 0` and `|p.AT| < √(-p.a / 2)`, `negCaseRiccatiA` and `negCaseRiccatiB` yield global
solutions on `[0, T]` for all `T > 0`, the terminal expectation converges as `T → ∞` (to
`p.consensusTarget` when `p.AT = 0`), and the interior expectation converges to
`p.consensusTarget = -p.b / (2 * p.a)`. -/
theorem collectiveMfg_subcritical_convergence (p : CollectiveMfgParams)
    (ha : p.a < 0) (hAT : |p.AT| < Real.sqrt (-p.a / 2)) (x₀ : ℝ) :
    p.consensusTarget = -p.b / (2 * p.a) ∧
    (∀ T : ℝ, 0 < T →
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (negCaseRiccatiA p.a p.AT T)
          (-p.a - 2 * (negCaseRiccatiA p.a p.AT T t) ^ 2) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (negCaseRiccatiB p.a p.b 0 0 p.AT p.BT T)
          (-2 * negCaseRiccatiA p.a p.AT T t * negCaseRiccatiB p.a p.b 0 0 p.AT p.BT T t - p.b)
          (Set.Icc 0 T) t) ∧
      negCaseRiccatiA p.a p.AT T T = p.AT ∧
      negCaseRiccatiB p.a p.b 0 0 p.AT p.BT T T = p.BT) ∧
    (let E_inf := (p.b + Real.sqrt (-2 * p.a) * p.BT) /
      (2 * Real.sqrt (-p.a) * (Real.sqrt (-p.a) - Real.sqrt 2 * p.AT))
    Filter.Tendsto (fun T : ℝ ↦ negCaseTerminalExpectation p.a p.b 0 0 p.AT p.BT x₀ T)
      Filter.atTop (nhds E_inf) ∧
    (p.AT = 0 → E_inf = p.consensusTarget)) ∧
    (∀ t : ℝ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop →
      Filter.Tendsto (fun T ↦ T - t T) Filter.atTop Filter.atTop →
      Filter.Tendsto (fun T ↦ negCaseExpectation p.a p.b 0 0 p.AT p.BT x₀ T (t T))
        Filter.atTop (nhds p.consensusTarget)) ∧
    (∀ t₀ : ℝ,
      Filter.Tendsto (fun T ↦ negCaseExpectation p.a p.b 0 0 p.AT p.BT x₀ T t₀)
        Filter.atTop (nhds (p.consensusTarget +
          (x₀ - p.consensusTarget) * Real.exp (-Real.sqrt (-2 * p.a) * t₀)))) ∧
    Filter.Tendsto
      (fun t₀ : ℝ ↦ p.consensusTarget +
        (x₀ - p.consensusTarget) * Real.exp (-Real.sqrt (-2 * p.a) * t₀))
      Filter.atTop (nhds p.consensusTarget) := by
  have hcons : p.consensusTarget = -p.b / (2 * p.a) := p.consensusTarget_eq_neg_b_div_two_a
  refine ⟨hcons, fun T _ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hsol := negCase_solves_riccati_and_B (b := p.b) (lam := 0) (M := 0) (BT := p.BT)
      (T := T) ha hAT
    refine ⟨hsol.1, fun t ht ↦ ?_, hsol.2.2.1, hsol.2.2.2⟩
    refine (hsol.2.1 t ht).congr_deriv ?_
    ring
  · obtain ⟨ht1, ht2⟩ := negCaseTerminalExpectation_tendsto (a := p.a) (b := p.b) (lam := 0)
      (M := 0) (AT := p.AT) (BT := p.BT) (x₀ := x₀) ha hAT
    simp only [mul_zero, add_zero] at ht1 ht2
    refine ⟨ht1, fun hAT0 ↦ ?_⟩
    have hBT0 : p.BT = 0 := by
      rw [p.BT_def, ← p.AT_def, hAT0]
      ring
    exact (ht2 hAT0 hBT0).trans hcons.symm
  · intro t ht1 ht2
    rw [hcons]
    exact (negCase_interior_convergence (a := p.a) (b := p.b) (lam := 0) (M := 0)
      (AT := p.AT) (BT := p.BT) (x₀ := x₀) ha hAT).1 t ht1 ht2
  · intro t₀
    have hinter := (negCase_interior_convergence (a := p.a) (b := p.b) (lam := 0) (M := 0)
      (AT := p.AT) (BT := p.BT) (x₀ := x₀) ha hAT).2 t₀
    have heq : -p.b / (2 * p.a) + (x₀ + p.b / (2 * p.a)) * Real.exp (-Real.sqrt (-2 * p.a) * t₀) =
        p.consensusTarget + (x₀ - p.consensusTarget) * Real.exp (-Real.sqrt (-2 * p.a) * t₀) := by
      rw [hcons]
      ring
    rwa [← heq]
  · have hκ : 0 < Real.sqrt (-2 * p.a) := Real.sqrt_pos.mpr (by linarith)
    have hexp : Filter.Tendsto (fun t₀ : ℝ ↦ Real.exp (-Real.sqrt (-2 * p.a) * t₀))
        Filter.atTop (nhds 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop hκ Filter.tendsto_id)).congr
        fun t₀ ↦ by dsimp only [Function.comp_apply, id_eq]; congr 1; ring
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)

/-- Supercritical oscillatory expectation regime for the collective investor-opinion MFG: when
`0 < p.a`, `0 ≤ T`, and `Real.cos (posCaseAngle p.a p.AT T 0) ≠ 0`, any expectation trajectory
`(F, F')` solving the Robin boundary value problem on `[0, T]` agrees with `posCaseExpectation
p.a p.b 0 0 p.AT p.BT x₀ T`, which oscillates periodically with angular frequency `√(2 * p.a)`
(strictly increasing in `p.a`) and period `2 * π / √(2 * p.a)`. -/
theorem collectiveMfg_supercritical_oscillation (p : CollectiveMfgParams) (ha : 0 < p.a)
    {T : ℝ} (hT : 0 ≤ T) (hcos0 : Real.cos (posCaseAngle p.a p.AT T 0) ≠ 0) (x₀ : ℝ) :
    let ω := Real.sqrt (2 * p.a)
    let E := posCaseExpectation p.a p.b 0 0 p.AT p.BT x₀ T
    (0 < ω ∧ ∀ a₁ a₂ : ℝ, 0 < a₁ → a₁ < a₂ → Real.sqrt (2 * a₁) < Real.sqrt (2 * a₂)) ∧
    (∀ t : ℝ, E (t + 2 * Real.pi / ω) = E t) ∧
    (∀ F F' : ℝ → ℝ,
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt F (F' t) (Set.Icc 0 T) t) →
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt F' (-2 * p.a * F t - p.b) (Set.Icc 0 T) t) →
      F 0 = x₀ → F' T = 2 * p.AT * F T + p.BT →
      (∀ t ∈ Set.Icc 0 T, F t = E t) ∧
      F T = posCaseTerminalExpectation p.a p.b 0 0 p.AT p.BT x₀ T) := by
  intro ω E
  have hω : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  refine ⟨⟨hω, fun a₁ a₂ _ hlt ↦ Real.sqrt_lt_sqrt (by positivity) (by linarith)⟩, fun t ↦ ?_,
    fun F F' hF hF' hF0 hFT ↦ ?_⟩
  · have harg : ω * (T - (t + 2 * Real.pi / ω)) = ω * (T - t) - 2 * Real.pi := by
      field_simp [hω.ne']; ring
    dsimp only [E]
    rw [posCaseExpectation_def, posCaseExpectation_def]
    simp only [mul_zero, add_zero]
    rw [harg, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  · have h := posCase_terminalExpectation_eq (b := p.b) (lam := 0) (M := 0) (BT := p.BT)
      (x₀ := x₀) ha hT hcos0 hF hF' hF0 (by simpa using hFT)
    exact ⟨h.1, h.2.1⟩

/-! ### 3. Consensus-Penalty Degeneracy -/

/-- Consensus-penalty expectation degeneracy: for quadratic running cost `g(t, x) =
-gamma * (x - E(t)) ^ 2`, the coefficients satisfy `a = -gamma`, `b₀ = 0`, `b₁ = 2 * gamma`,
`b₂ = 0`, and `2 * a + b₁ = 0`. Consequently, by `corollary1_feedback_linear_ode`, any
expectation trajectory `(E, E')` on `[0, T]` (`0 ≤ T`) satisfies `HasDerivWithinAt E' 0
(Set.Icc 0 T) t` and `E(t) = E(0) + E'(0) * t` on `[0, T]` (and `E(t) = E(0) +
((E(T) - E(0)) / T) * t` when `0 < T`), completely independent of `gamma`. -/
theorem section4_consensus_penalty_linear_expectation {gamma T : ℝ} (hT : 0 ≤ T)
    {E E' : ℝ → ℝ}
    (hE : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt E (E' t) (Set.Icc 0 T) t)
    (hE' : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt E' (-2 * (-gamma) * E t - (2 * gamma * E t)) (Set.Icc 0 T) t) :
    let a : ℝ := -gamma
    let b₀ : ℝ := 0
    let b₁ : ℝ := 2 * gamma
    let b₂ : ℝ := 0
    (∀ t x : ℝ,
      -gamma * (x - E t) ^ 2 =
        a * x ^ 2 + (b₀ + b₁ * E t + b₂ * E' t) * x + (-gamma * E t ^ 2)) ∧
    2 * a + b₁ = 0 ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt E' 0 (Set.Icc 0 T) t) ∧
    (∀ t ∈ Set.Icc 0 T, E t = E 0 + E' 0 * t) ∧
    (0 < T → ∀ t ∈ Set.Icc 0 T, E t = E 0 + ((E T - E 0) / T) * t) := by
  intro a b₀ b₁ b₂
  obtain ⟨hode, hzero, _⟩ := corollary1_feedback_linear_ode
    (a := a) (b₀ := b₀) (b₁ := b₁) (b₂ := b₂) hT hE
    (fun t ht ↦ (hE' t ht).congr_deriv (by dsimp only [a, b₀, b₁, b₂]; ring))
  have hstiff : 2 * a + b₁ = 0 := by
    dsimp only [a, b₁]
    ring
  have hlin : ∀ t ∈ Set.Icc 0 T, E t = E 0 + E' 0 * t := fun t ht ↦ by
    have hz := hzero hstiff t ht
    rw [feedbackZeroStiffnessSol_def] at hz
    simpa [b₀, b₂] using hz
  refine ⟨fun t x ↦ by dsimp only [a, b₀, b₁, b₂]; ring, hstiff, fun t ht ↦ ?_, hlin,
    fun hT_pos t ht ↦ ?_⟩
  · refine (hode t ht).congr_deriv ?_
    dsimp only [a, b₀, b₁, b₂]
    ring
  · have hET : E T = E 0 + E' 0 * T := hlin T ⟨hT, le_rfl⟩
    have hslope : E' 0 = (E T - E 0) / T := eq_div_of_mul_eq hT_pos.ne' (by linarith)
    rw [hlin t ht, hslope]

end Papers.arxiv_2108_00244

end
