module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11718.DiscreteRings
public import Papers.arxiv_2107_11718.Existence
public import Papers.arxiv_2107_11718.LopesConvexity
public import Papers.arxiv_2107_11718.RadialPotential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Classification of Spherical Shell Minimizers and Stationary Radial Measures

This module classifies spherically symmetric critical measures, `$d_\infty$`-local minimizers, and
global minimizers of `interactionEnergy (interactionKernel α β)` along the centrifugal line
`β = 2`, reconciles the optimal shell radius with the Euler Gamma steady-state formula, proves
genuine-carrier counterexamples for the misprinted shell radius formula in the source text, and
establishes the unconditional existence of non-minimizing steady-state discrete rings arbitrarily
`$d_p$`-close to the optimal planar spherical shell. All declarations rely only on standard Lean
axioms.

## Main declarations

* Optimal shell radius, explicit formulas, and `paperShellRadius`:
  `Papers.«arxiv-2107.11718».optimalShellRadius`,
  `Papers.«arxiv-2107.11718».optimalShellRadius_def`,
  `Papers.«arxiv-2107.11718».optimalShellRadius_eq_of_unit`,
  `Papers.«arxiv-2107.11718».deriv_radialProfile_sphericalShell_one_add_one_eq`,
  `Papers.«arxiv-2107.11718».one_lt_deriv_radialProfile_sphericalShell_one_add_one`,
  `Papers.«arxiv-2107.11718».optimalShellRadius_pos`,
  `Papers.«arxiv-2107.11718».deriv_radialProfile_sphericalShell_self`,
  `Papers.«arxiv-2107.11718».deriv_radialProfile_sphericalShell_eq_zero_iff`,
  `Papers.«arxiv-2107.11718».optimalShellRadius_one`,
  `Papers.«arxiv-2107.11718».optimalShellRadius_eq_steadyStateShellRadius`,
  `Papers.«arxiv-2107.11718».paperShellRadius`,
  `Papers.«arxiv-2107.11718».paperShellRadius_def`,
  `Papers.«arxiv-2107.11718».paperShellRadius_pos`,
  `Papers.«arxiv-2107.11718».optimalShellRadius_lt_paperShellRadius`,
  `Papers.«arxiv-2107.11718».sphericalShell_map_add_eq_iff`,
  `Papers.«arxiv-2107.11718».sphericalShell_inj`.
* Classification of radial critical measures, `$d_\infty$`-local minimizers, and global minimizers:
  `Papers.«arxiv-2107.11718».exists_shell_dirac_of_ae_fderiv_eq_zero`,
  `eq_sphericalShell_optimalShellRadius_of_isLocalMin_of_ae_fderiv_eq_zero`,
  `Papers.«arxiv-2107.11718».eq_sphericalShell_of_isWInftyLocalMinimizer_isSphericallySymmetric`,
  `eq_sphericalShell_one_of_isWInftyLocalMinimizer_isSphericallySymmetric`,
  `Papers.«arxiv-2107.11718».isGlobalMinimizer_prob_sphericalShell_optimalShellRadius`,
  `Papers.«arxiv-2107.11718».isGlobalMinimizer_prob_iff_exists_translate_sphericalShell`,
  `Papers.«arxiv-2107.11718».isGlobalMinimizer_centered_iff_eq_sphericalShell`,
  `Papers.«arxiv-2107.11718».isGlobalMinimizer_centered_iff_eq_sphericalShell_of_two_le`,
  `isWInftyLocalMinimizer_compactSupport_iff_exists_translate_sphericalShell`.
* Counterexamples for `paperShellRadius` and unconditional nearby discrete-ring steady states:
  `Papers.«arxiv-2107.11718».not_isWInftyLocalMinimizer_map_add_paperShellRadius`,
  `Papers.«arxiv-2107.11718».not_isGlobalMinimizer_prob_map_add_paperShellRadius`,
  `Papers.«arxiv-2107.11718».not_isGlobalMinimizer_prob_map_add_paperShellRadius_of_two_le`,
  `Papers.«arxiv-2107.11718».not_isWInftyLocalMinimizer_ss_paperShellRadius`,
  `Papers.«arxiv-2107.11718».paperShellRadius_counterexample_three_two_fin_two`,
  `Papers.«arxiv-2107.11718».exists_discreteRing_isSteadyState_near_optimalShell_fin_two`.

## Source correspondence

* `main.tex` (`arXiv:2107.11718`):
  - Equation `\eqref{Rab}` (lines 551–553): `optimalShellRadius_eq_steadyStateShellRadius`.
  - Corollary 2.3(a), (b), (c for `2 < α < 4`), (e) (`\label{C:abc}`, lines 625–640, 902–929).
  - Theorem 2.4(i) (`\label{b=2}`, lines 672–676):
    `isGlobalMinimizer_centered_iff_eq_sphericalShell`,
    `isGlobalMinimizer_centered_iff_eq_sphericalShell_of_two_le`.
  - Remark 4.2 (lines 998–1006):
    `exists_discreteRing_isSteadyState_near_optimalShell_fin_two`.

## Formalization notes

* In `main.tex` (`arXiv:2107.11718`, lines 634, 918, 922, 925),
  the scaling relation for `f_{\sigma_R}` omits the factor `1 / 2` from the quadratic attraction
  `-‖x‖^2 / 2`, leading to the formula `R = (2 / (f'_{\sigma_1}(1) + 2))^{1 / (\alpha - 2)}`
  (`paperShellRadius`) instead of the true critical radius
  `r_* = (1 / (f'_{\sigma_1}(1) + 1))^{1 / (\alpha - 2)}` (`optimalShellRadius`, which agrees with
  `\eqref{Rab}`). Because `f'_{\sigma_1}(1) > 0` for all `n ≥ 1` and `α > 2`,
  `optimalShellRadius n α < paperShellRadius n α`, and no translate of
  `sphericalShell n (paperShellRadius n α)` is a `$d_\infty$`-local or global minimizer.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11718

/-! ### Section 1: Optimal shell radius, Gamma equivalence, and `paperShellRadius` -/

section OptimalShellRadius

private lemma norm_single_zero_unit (n : ℕ) [NeZero n] :
    ‖(EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ) :
      EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [PiLp.norm_single]

/-- Critical radius `r_* = (1 / (f'_{\sigma_1}(1) + 1))^{1 / (α - 2)}` of the energy-minimizing
spherical shell along the quadratic attraction line `β = 2`. -/
def optimalShellRadius (n : ℕ) [NeZero n] (α : ℝ) : ℝ :=
  (1 / (deriv (radialProfile α 2 (sphericalShell n 1)
    (EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1)) 1 + 1)) ^ (1 / (α - 2))

/-- Definitional unfolding of `optimalShellRadius`. -/
theorem optimalShellRadius_def (n : ℕ) [NeZero n] (α : ℝ) :
    optimalShellRadius n α =
      (1 / (deriv (radialProfile α 2 (sphericalShell n 1)
        (EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1)) 1 + 1)) ^
        (1 / (α - 2)) := by
  rw [optimalShellRadius]

/-- Orthogonal frame invariance of `optimalShellRadius` for any unit vector `e`. -/
theorem optimalShellRadius_eq_of_unit {n : ℕ} [NeZero n] (α : ℝ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    optimalShellRadius n α =
      (1 / (deriv (radialProfile α 2 (sphericalShell n 1) e) 1 + 1)) ^ (1 / (α - 2)) := by
  rw [optimalShellRadius_def]
  have hprof : radialProfile α 2 (sphericalShell n 1)
      (EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1) =
      radialProfile α 2 (sphericalShell n 1) e :=
    funext (radialProfile_eq_of_isSphericallySymmetric α 2
      (isSphericallySymmetric_sphericalShell n 1)
      ((norm_single_zero_unit n).trans he.symm))
  rw [hprof]

private lemma ae_mem_unitSphere (n : ℕ) [NeZero n] :
    ∀ᵐ y ∂sphericalShell n 1, y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  have hc := hasCompactSupportMeasure_sphericalShell n 1
  simpa only [support_sphericalShell n (zero_le_one : (0 : ℝ) ≤ 1)] using hc.ae_mem_support

private lemma norm_sub_unit_sq {n : ℕ} {e y : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (hy : ‖y‖ = 1) :
    ‖e - y‖ ^ 2 = 2 * (1 - ⟪y, e⟫) := by
  rw [norm_sub_sq_real, he, hy, real_inner_comm]
  ring

private lemma integral_norm_sub_sq_sphericalShell_one {n : ℕ} [NeZero n]
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∫ y, ‖e - y‖ ^ 2 ∂sphericalShell n 1 = 2 := by
  have hc := hasCompactSupportMeasure_sphericalShell n 1
  have hcent := isCentered_sphericalShell n 1
  have := hc.isProbabilityMeasure
  have hae : ∀ᵐ y ∂sphericalShell n 1, ‖e - y‖ ^ 2 = 2 - 2 * ⟪y, e⟫ := by
    filter_upwards [ae_mem_unitSphere n] with y hy
    rw [norm_sub_unit_sq he (mem_sphere_zero_iff_norm.mp hy)]
    ring
  have hint_in : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, e⟫) (sphericalShell n 1) :=
    hc.integrable_continuous (continuous_id.inner continuous_const)
  rw [integral_congr_ae hae, integral_sub (integrable_const 2) (hint_in.const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have hin0 : ∫ y, ⟪y, e⟫ ∂sphericalShell n 1 = 0 := by
    have hid : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) (sphericalShell n 1) :=
      hcent.integrable_id
    have hclm := (innerSL ℝ e).integral_comp_comm hid
    simp only [innerSL_apply_apply] at hclm
    have hcomm : (∫ y, ⟪y, e⟫ ∂sphericalShell n 1) = ∫ y, ⟪e, y⟫ ∂sphericalShell n 1 :=
      integral_congr_ae (.of_forall fun y ↦ real_inner_comm e y)
    rw [hcomm, hclm, hcent.integral_eq_zero, inner_zero_right]
  rw [hin0, mul_zero, sub_zero]

/-- Unit-sphere chord identity `f'_{\sigma_1}(1) + 1 = (1 / 2) * ∫ ‖e - y‖^α dσ_1(y)` for `α > 2`
and `‖e‖ = 1`. -/
theorem deriv_radialProfile_sphericalShell_one_add_one_eq {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 2 < α) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    deriv (radialProfile α 2 (sphericalShell n 1) e) 1 + 1 =
      (1 / 2 : ℝ) * ∫ y, ‖e - y‖ ^ α ∂sphericalShell n 1 := by
  have hcent := isCentered_sphericalShell n 1
  have hc := hasCompactSupportMeasure_sphericalShell n 1
  rw [deriv_radialProfile_eq hα hcent hc he 1, sub_add_cancel, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_unitSphere n] with y hy
  rw [one_smul]
  have h1 : 1 - ⟪y, e⟫ = (1 / 2 : ℝ) * ‖e - y‖ ^ 2 := by
    linarith [norm_sub_unit_sq he (mem_sphere_zero_iff_norm.mp hy)]
  rw [h1]
  rcases (norm_nonneg (e - y)).eq_or_lt with hd0 | hd_pos
  · rw [← hd0, zero_pow two_ne_zero, mul_zero, zero_mul,
      Real.zero_rpow (by linarith : α ≠ 0), mul_zero]
  · calc (1 / 2 : ℝ) * ‖e - y‖ ^ 2 * ‖e - y‖ ^ (α - 2)
        = (1 / 2 : ℝ) * (‖e - y‖ ^ (2 : ℝ) * ‖e - y‖ ^ (α - 2)) := by
            rw [Real.rpow_two]; ring
      _ = (1 / 2 : ℝ) * ‖e - y‖ ^ α := by
            rw [← Real.rpow_add hd_pos, show (2 : ℝ) + (α - 2) = α by ring]

/-- Strict lower bound `1 < f'_{\sigma_1}(1) + 1` for `[NeZero n]`, `2 < α`, and `‖e‖ = 1`. -/
theorem one_lt_deriv_radialProfile_sphericalShell_one_add_one {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 2 < α) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    1 < deriv (radialProfile α 2 (sphericalShell n 1) e) 1 + 1 := by
  have hc := hasCompactSupportMeasure_sphericalShell n 1
  have := hc.isProbabilityMeasure
  let p : ℝ := α / 2
  have hp1 : 1 < p := by dsimp [p]; linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    dsimp [q]
    have hp_sub : p - 1 ≠ 0 := by linarith
    field_simp [hp_pos.ne', hp_sub]
    ring
  have h1q : 1 / q = 1 - 1 / p := by linarith [hpq.inv_add_inv_eq_one, one_div p, one_div q]
  have hint_sq : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖e - y‖ ^ 2 / 2)
      (sphericalShell n 1) :=
    hc.integrable_continuous (((continuous_const.sub continuous_id).norm.pow 2).div_const 2)
  have hint_rpow : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖e - y‖ ^ α)
      (sphericalShell n 1) :=
    hc.integrable_continuous
      ((continuous_const.sub continuous_id).norm.rpow_const fun _ ↦ Or.inr (by linarith))
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖e - y‖ ^ 2 / 2 ≤ (‖e - y‖ ^ α) / ((2 : ℝ) ^ p * p) + (1 - 1 / p) := fun y ↦ by
    have hyoung := Real.young_inequality_of_nonneg
      (div_nonneg (sq_nonneg ‖e - y‖) zero_le_two) zero_le_one hpq
    rw [mul_one, Real.one_rpow, h1q, Real.div_rpow (sq_nonneg ‖e - y‖) zero_le_two,
      ← Real.rpow_two ‖e - y‖, ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℝ) * p = α by dsimp [p]; ring, div_div] at hyoung
    rwa [Real.rpow_two] at hyoung
  have hint_rhs : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (‖e - y‖ ^ α) / ((2 : ℝ) ^ p * p) + (1 - 1 / p)) (sphericalShell n 1) :=
    (hint_rpow.div_const _).add (integrable_const _)
  have hle_int := integral_mono hint_sq hint_rhs hpt
  rw [integral_div, integral_norm_sub_sq_sphericalShell_one he, div_self two_ne_zero,
    integral_add (hint_rpow.div_const _) (integrable_const _), integral_div, integral_const,
    probReal_univ, one_smul] at hle_int
  have h1p_le : 1 / p ≤ (∫ y, ‖e - y‖ ^ α ∂sphericalShell n 1) / ((2 : ℝ) ^ p * p) := by
    linarith
  have hdenom_pos : 0 < (2 : ℝ) ^ p * p := mul_pos (Real.rpow_pos_of_pos two_pos p) hp_pos
  have hpow_le : (2 : ℝ) ^ p ≤ ∫ y, ‖e - y‖ ^ α ∂sphericalShell n 1 := by
    have hmul := (le_div_iff₀ hdenom_pos).mp h1p_le
    calc (2 : ℝ) ^ p = (1 / p) * ((2 : ℝ) ^ p * p) := by field_simp [hp_pos.ne']
      _ ≤ ∫ y, ‖e - y‖ ^ α ∂sphericalShell n 1 := hmul
  rw [deriv_radialProfile_sphericalShell_one_add_one_eq hα he]
  have hgt : (1 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ p := by
    have hrew : (1 / 2 : ℝ) * (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one]
      ring
    rw [hrew]
    exact Real.one_lt_rpow one_lt_two (by linarith)
  linarith

/-- Strict positivity `0 < optimalShellRadius n α` for `[NeZero n]` and `2 < α`. -/
theorem optimalShellRadius_pos {n : ℕ} [NeZero n] {α : ℝ} (hα : 2 < α) :
    0 < optimalShellRadius n α := by
  rw [optimalShellRadius_def]
  have hgt := one_lt_deriv_radialProfile_sphericalShell_one_add_one (n := n) hα
    (norm_single_zero_unit n)
  exact Real.rpow_pos_of_pos (div_pos one_pos (zero_lt_one.trans hgt)) _

/-- Explicit derivative of `radialProfile α 2 (sphericalShell n R) e` at `r = R > 0`. -/
theorem deriv_radialProfile_sphericalShell_self {n : ℕ} [NeZero n] {α R : ℝ}
    (hα : 2 < α) (hR : 0 < R) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    deriv (radialProfile α 2 (sphericalShell n R) e) R =
      R ^ (α - 1) * (deriv (radialProfile α 2 (sphericalShell n 1) e) 1 + 1) - R := by
  let f₁ := radialProfile α 2 (sphericalShell n 1) e
  have hf₁_cd : ContDiff ℝ 2 f₁ :=
    contDiff_two_radialProfile_of_hasCompactSupportMeasure rfl hα
      (hasCompactSupportMeasure_sphericalShell n 1) he
  have hf₁_diff : HasDerivAt f₁ (deriv f₁ 1) (R / R) := by
    rw [div_self hR.ne']
    exact (hf₁_cd.differentiable (by decide)).differentiableAt.hasDerivAt
  have hdiv : HasDerivAt (fun r : ℝ ↦ r / R) (1 / R) R := by
    simpa [one_div] using (hasDerivAt_id R).div_const R
  have hterm1 : HasDerivAt (fun r : ℝ ↦ R ^ α * f₁ (r / R))
      (R ^ α * (deriv f₁ 1 * (1 / R))) R :=
    (HasDerivAt.comp (h := fun r : ℝ ↦ r / R) R hf₁_diff hdiv).const_mul (R ^ α)
  have hsq : HasDerivAt (fun r : ℝ ↦ (r / R) ^ 2 + 1) (2 * (R / R) * (1 / R)) R := by
    simpa using (hdiv.pow 2).add_const (1 : ℝ)
  have hterm2 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (R ^ α - R ^ 2) * ((r / R) ^ 2 + 1))
      ((1 / 2 : ℝ) * (R ^ α - R ^ 2) * (2 * (R / R) * (1 / R))) R :=
    hsq.const_mul ((1 / 2 : ℝ) * (R ^ α - R ^ 2))
  have hsum : HasDerivAt (radialProfile α 2 (sphericalShell n R) e)
      (R ^ α * (deriv f₁ 1 * (1 / R)) +
        (1 / 2 : ℝ) * (R ^ α - R ^ 2) * (2 * (R / R) * (1 / R))) R :=
    (hterm1.add hterm2).congr_of_eventuallyEq
      (.of_forall fun r ↦ radialProfile_sphericalShell_eq hα hR he r)
  rw [hsum.deriv, div_self hR.ne']
  have hRα : R ^ α = R ^ (α - 1) * R := by
    rw [← Real.rpow_add_one hR.ne', show (α - 1) + 1 = α by ring]
  rw [hRα]
  field_simp [hR.ne']
  ring

/-- Critical-radius characterization: for `2 < α`, `0 < R`, and `‖e‖ = 1`,
`deriv (radialProfile α 2 (sphericalShell n R) e) R = 0 ↔ R = optimalShellRadius n α`. -/
theorem deriv_radialProfile_sphericalShell_eq_zero_iff {n : ℕ} [NeZero n] {α R : ℝ}
    (hα : 2 < α) (hR : 0 < R) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    deriv (radialProfile α 2 (sphericalShell n R) e) R = 0 ↔ R = optimalShellRadius n α := by
  let c : ℝ := deriv (radialProfile α 2 (sphericalShell n 1) e) 1 + 1
  have hc_pos : 0 < c := zero_lt_one.trans
    (one_lt_deriv_radialProfile_sphericalShell_one_add_one hα he)
  have hα2 : α - 2 ≠ 0 := by linarith
  rw [deriv_radialProfile_sphericalShell_self hα hR he, optimalShellRadius_eq_of_unit α he]
  have hfact : R ^ (α - 1) * c - R = R * (R ^ (α - 2) * c - 1) := by
    have hsplit : R ^ (α - 1) = R * R ^ (α - 2) := by
      rw [mul_comm, ← Real.rpow_add_one hR.ne', show (α - 2) + 1 = α - 1 by ring]
    rw [hsplit]
    ring
  rw [hfact, mul_eq_zero, or_iff_right hR.ne', sub_eq_zero]
  constructor
  · intro hRc
    have hRpow : R ^ (α - 2) = 1 / c := eq_one_div_of_mul_eq_one_left hRc
    calc R = (R ^ (α - 2)) ^ (1 / (α - 2)) := by
          rw [← Real.rpow_mul hR.le, mul_one_div_cancel hα2, Real.rpow_one]
      _ = (1 / c) ^ (1 / (α - 2)) := by rw [hRpow]
  · intro hReq
    rw [hReq, ← Real.rpow_mul (div_nonneg zero_le_one hc_pos.le),
      one_div_mul_cancel hα2, Real.rpow_one, one_div_mul_cancel hc_pos.ne']

/-- In dimension `n = 1` and for `2 < α`, `optimalShellRadius 1 α = 1 / 2`. -/
theorem optimalShellRadius_one {α : ℝ} (hα : 2 < α) :
    optimalShellRadius 1 α = 1 / 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hα0 : 0 < α := by linarith
  have hc := hasCompactSupportMeasure_sphericalShell 1 1
  have := hc.isProbabilityMeasure
  have hss := isSphericallySymmetric_sphericalShell 1 1
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖e₀ - y‖ ^ α
  have hg_cont : Continuous g :=
    (continuous_const.sub continuous_id).norm.rpow_const fun _ ↦ Or.inr hα0.le
  have hneg_int : ∫ y, g (-y) ∂sphericalShell 1 1 = ∫ y, g y ∂sphericalShell 1 1 := by
    have hm := integral_map (LinearIsometryEquiv.neg ℝ).continuous.measurable.aemeasurable
      hg_cont.aestronglyMeasurable (μ := sphericalShell 1 1)
    rw [hss.map_eq (LinearIsometryEquiv.neg ℝ)] at hm
    exact hm.symm
  have hsum_ae : ∀ᵐ y ∂sphericalShell 1 1, g y + g (-y) = (2 : ℝ) ^ α := by
    filter_upwards [ae_mem_unitSphere 1] with y hy
    have hy_norm : |y 0| = 1 := by
      have hsq : ‖y‖ ^ 2 = (y 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      have h1 : (y 0) ^ 2 = 1 := by rw [← hsq, mem_sphere_zero_iff_norm.mp hy, one_pow]
      rwa [← sq_abs, sq_eq_one_iff, or_iff_left (by linarith [abs_nonneg (y 0)])] at h1
    rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp hy_norm with hy0 | hy0
    · have hyeq : y = e₀ := by ext i; fin_cases i; simp [e₀, hy0]
      rw [hyeq]
      dsimp only [g]
      rw [sub_self, norm_zero, Real.zero_rpow hα0.ne', zero_add, sub_neg_eq_add, ← two_smul ℝ e₀,
        norm_smul, Real.norm_of_nonneg zero_le_two, he₀, mul_one]
    · have hyeq : y = -e₀ := by ext i; fin_cases i; simp [e₀, hy0]
      rw [hyeq]
      dsimp only [g]
      rw [neg_neg, sub_self, norm_zero, Real.zero_rpow hα0.ne', add_zero, sub_neg_eq_add,
        ← two_smul ℝ e₀, norm_smul, Real.norm_of_nonneg zero_le_two, he₀, mul_one]
  have hsum_int : ∫ y, (g y + g (-y)) ∂sphericalShell 1 1 = (2 : ℝ) ^ α := by
    rw [integral_congr_ae hsum_ae, integral_const, probReal_univ, one_smul]
  have hadd := integral_add (f := g) (g := fun y ↦ g (-y)) (hc.integrable_continuous hg_cont)
    (hc.integrable_continuous (hg_cont.comp continuous_neg))
  rw [hadd, hneg_int] at hsum_int
  have hint_val : ∫ y, ‖e₀ - y‖ ^ α ∂sphericalShell 1 1 = (1 / 2 : ℝ) * (2 : ℝ) ^ α := by
    dsimp only [g] at hsum_int
    linarith
  have hd_val : deriv (radialProfile α 2 (sphericalShell 1 1) e₀) 1 + 1 = (2 : ℝ) ^ (α - 2) := by
    rw [deriv_radialProfile_sphericalShell_one_add_one_eq hα he₀, hint_val]
    calc (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ α)
        = (2 : ℝ) ^ α / (2 : ℝ) ^ (2 : ℝ) := by norm_num; ring
      _ = (2 : ℝ) ^ (α - 2) := (Real.rpow_sub two_pos α 2).symm
  rw [optimalShellRadius_eq_of_unit α he₀, hd_val,
    show (1 : ℝ) / (2 : ℝ) ^ (α - 2) = (1 / 2 : ℝ) ^ (α - 2) by
      rw [Real.div_rpow zero_le_one zero_le_two, Real.one_rpow],
    ← Real.rpow_mul (by norm_num), mul_one_div_cancel (by linarith : α - 2 ≠ 0), Real.rpow_one]

/-- Equivalence of `optimalShellRadius n α` and the Euler Gamma formula
`steadyStateShellRadius n α 2` for all `[NeZero n]` and `2 < α`. -/
theorem optimalShellRadius_eq_steadyStateShellRadius {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 2 < α) :
    optimalShellRadius n α = steadyStateShellRadius n α 2 := by
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases eq_or_lt_of_le hn_pos with rfl | hn2'
  · rw [optimalShellRadius_one hα, steadyStateShellRadius_one_two hα]
  have hn2 : 2 ≤ n := hn2'
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let a : ℝ := ((n : ℝ) - 1) / 2
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have ha : 0 < a := by dsimp [a]; linarith
  have hα0 : 0 < α := by linarith
  have hsph_int : ∫ y, ‖e₀ - y‖ ^ α ∂sphericalShell n 1 =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (2 * (1 - (u : EuclideanSpace ℝ (Fin n)) 0)) ^ (α / 2)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    have hm : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖e₀ - y‖ ^ α) :=
      ((continuous_const.sub continuous_id).norm.rpow_const fun _ ↦ Or.inr hα0.le).measurable
    rw [integral_sphericalShell 1 hm.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [one_smul]
    have hsq : ‖e₀ - (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        2 * (1 - (u : EuclideanSpace ℝ (Fin n)) 0) := by
      rw [norm_sub_unit_sq he₀ (norm_eq_of_mem_sphere u)]
      simp [e₀, EuclideanSpace.inner_single_right]
    conv_lhs => rw [show α = (2 : ℝ) * (α / 2) by ring]
    rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two, hsq]
  have hmap_u := TauCeti.Probability.map_eval_uniformSphereMeasure (ι := Fin n) 0
  simp only [Fintype.card_fin] at hmap_u
  have hcoord_int : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (2 * (1 - (u : EuclideanSpace ℝ (Fin n)) 0)) ^ (α / 2)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (2 : ℝ) ^ α * (ProbabilityTheory.beta a (a + α / 2) / ProbabilityTheory.beta a a) := by
    let φ : ℝ → ℝ := fun x ↦ (2 * (1 - x)) ^ (α / 2)
    have hφ_meas : Measurable φ :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).rpow_const
        fun _ ↦ Or.inr (by positivity)).measurable
    have hm1 := integral_map (by fun_prop : Measurable fun u :
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u : EuclideanSpace ℝ (Fin n)) 0).aemeasurable
      hφ_meas.aestronglyMeasurable
      (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    rw [← hm1, hmap_u,
      integral_map (by fun_prop : Measurable fun t : ℝ ↦ -1 + 2 * t).aemeasurable
        hφ_meas.aestronglyMeasurable]
    have hae_beta : ∀ᵐ t ∂ProbabilityTheory.betaMeasure a a,
        φ (-1 + 2 * t) = (2 : ℝ) ^ α * (t ^ (0 : ℝ) * (1 - t) ^ (α / 2)) := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a a] with t ht
      dsimp only [φ]
      have hlin : 2 * (1 - (-1 + 2 * t)) = 4 * (1 - t) := by ring
      have h4 : (4 : ℝ) ^ (α / 2) = (2 : ℝ) ^ α := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      rw [hlin, Real.mul_rpow (by norm_num) (sub_nonneg.mpr ht.2.le), h4, Real.rpow_zero, one_mul]
    rw [integral_congr_ae hae_beta, integral_const_mul,
      TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure ha ha
        (by linarith) (by positivity), add_zero]
  have hc_eq : deriv (radialProfile α 2 (sphericalShell n 1) e₀) 1 + 1 =
      (2 : ℝ) ^ (α - 1) * (ProbabilityTheory.beta a (a + α / 2) / ProbabilityTheory.beta a a) := by
    rw [deriv_radialProfile_sphericalShell_one_add_one_eq hα he₀, hsph_int, hcoord_int,
      ← mul_assoc]
    congr 1
    rw [Real.rpow_sub two_pos, Real.rpow_one]
    ring
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have ha_α_pos : 0 < (α + (n : ℝ) - 1) / 2 := by linarith
  have hsum_pos : 0 < α / 2 + (n : ℝ) - 1 := by linarith
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGn1 : Real.Gamma ((n : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos hn1_pos).ne'
  have hGaα : Real.Gamma ((α + (n : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha_α_pos).ne'
  have hGsum : Real.Gamma (α / 2 + (n : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos hsum_pos).ne'
  have hinv_eq : 1 / (deriv (radialProfile α 2 (sphericalShell n 1) e₀) 1 + 1) =
      (1 / 2 : ℝ) ^ (α - 2) *
        ((Real.Gamma ((2 + (n : ℝ) - 1) / 2) * Real.Gamma (α / 2 + (n : ℝ) - 1)) /
          (Real.Gamma ((2 : ℝ) / 2 + (n : ℝ) - 1) * Real.Gamma ((α + (n : ℝ) - 1) / 2))) := by
    rw [hc_eq]
    dsimp only [ProbabilityTheory.beta]
    have ha_add : a + a = (n : ℝ) - 1 := by dsimp [a]; ring
    have ha_α : a + α / 2 = (α + (n : ℝ) - 1) / 2 := by dsimp [a]; ring
    have ha_2α : a + (a + α / 2) = α / 2 + (n : ℝ) - 1 := by dsimp [a]; ring
    have harg1 : (2 + (n : ℝ) - 1) / 2 = a + 1 := by dsimp [a]; ring
    have harg2 : (2 : ℝ) / 2 + (n : ℝ) - 1 = ((n : ℝ) - 1) + 1 := by ring
    rw [ha_2α, ha_α, ha_add, harg1, harg2, Real.Gamma_add_one ha.ne',
      Real.Gamma_add_one hn1_pos.ne']
    have hpow2 : (1 / 2 : ℝ) ^ (α - 2) = 2 / (2 : ℝ) ^ (α - 1) := by
      rw [Real.div_rpow zero_le_one zero_le_two, Real.one_rpow,
        show (2 : ℝ) ^ (α - 1) = (2 : ℝ) ^ (α - 2) * 2 by
          rw [← Real.rpow_add_one two_ne_zero, show (α - 2) + 1 = α - 1 by ring]]
      have h2ne : (2 : ℝ) ^ (α - 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      field_simp [h2ne]
    rw [hpow2]
    have h2ne' : (2 : ℝ) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have ha_eq : a = ((n : ℝ) - 1) / 2 := rfl
    rw [ha_eq] at hGa ⊢
    field_simp [hGa, hGn1, hGaα, hGsum, h2ne', hn1_pos.ne']
  have hratio_pos : 0 < (Real.Gamma ((2 + (n : ℝ) - 1) / 2) * Real.Gamma (α / 2 + (n : ℝ) - 1)) /
      (Real.Gamma ((2 : ℝ) / 2 + (n : ℝ) - 1) * Real.Gamma ((α + (n : ℝ) - 1) / 2)) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hsum_pos))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos ha_α_pos))
  rw [optimalShellRadius_eq_of_unit α he₀, hinv_eq, steadyStateShellRadius_def,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hratio_pos.le,
    ← Real.rpow_mul (by norm_num), mul_one_div_cancel (by linarith : α - 2 ≠ 0), Real.rpow_one]

/-- Misprinted shell radius `R = (2 / (f'_{\sigma_1}(1) + 2))^{1 / (α - 2)}` appearing in the
source text when omitting the factor `1 / 2` in the quadratic term of `radialProfile`. -/
def paperShellRadius (n : ℕ) [NeZero n] (α : ℝ) : ℝ :=
  (2 / (deriv (radialProfile α 2 (sphericalShell n 1)
    (EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1)) 1 + 2)) ^ (1 / (α - 2))

/-- Definitional unfolding of `paperShellRadius`. -/
theorem paperShellRadius_def (n : ℕ) [NeZero n] (α : ℝ) :
    paperShellRadius n α =
      (2 / (deriv (radialProfile α 2 (sphericalShell n 1)
        (EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1)) 1 + 2)) ^
        (1 / (α - 2)) := by
  rw [paperShellRadius]

/-- Strict positivity `0 < paperShellRadius n α` for `[NeZero n]` and `2 < α`. -/
theorem paperShellRadius_pos {n : ℕ} [NeZero n] {α : ℝ} (hα : 2 < α) :
    0 < paperShellRadius n α := by
  rw [paperShellRadius_def]
  have hgt := one_lt_deriv_radialProfile_sphericalShell_one_add_one (n := n) hα
    (norm_single_zero_unit n)
  exact Real.rpow_pos_of_pos (div_pos two_pos (by linarith)) _

/-- Strict discrepancy `optimalShellRadius n α < paperShellRadius n α` for every `[NeZero n]` and
`2 < α`. -/
theorem optimalShellRadius_lt_paperShellRadius {n : ℕ} [NeZero n] {α : ℝ} (hα : 2 < α) :
    optimalShellRadius n α < paperShellRadius n α := by
  rw [optimalShellRadius_def, paperShellRadius_def]
  set d := deriv (radialProfile α 2 (sphericalShell n 1)
    (EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1)) 1
  have hd_pos : 0 < d := by
    linarith [one_lt_deriv_radialProfile_sphericalShell_one_add_one (n := n) hα
      (norm_single_zero_unit n)]
  have hd1 : 0 < d + 1 := by linarith
  have hd2 : 0 < d + 2 := by linarith
  have hbase_lt : 1 / (d + 1) < 2 / (d + 2) := by
    rw [div_lt_div_iff₀ hd1 hd2]
    linarith
  exact Real.rpow_lt_rpow (div_nonneg zero_le_one hd1.le) hbase_lt (one_div_pos.mpr (by linarith))

/-- Two translated spherical shells `(sphericalShell n R₁).map (· + a)` and
`(sphericalShell n R₂).map (· + b)` (`0 ≤ R₁, R₂`) coincide if and only if `R₁ = R₂` and `a = b`. -/
theorem sphericalShell_map_add_eq_iff {n : ℕ} [NeZero n] {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR₂ : 0 ≤ R₂) {a b : EuclideanSpace ℝ (Fin n)} :
    (sphericalShell n R₁).map (· + a) = (sphericalShell n R₂).map (· + b) ↔
      R₁ = R₂ ∧ a = b := by
  refine ⟨fun heq ↦ ?_, fun ⟨hR, hab⟩ ↦ by rw [hR, hab]⟩
  have hmean : ∀ (R : ℝ) (v : EuclideanSpace ℝ (Fin n)),
      ∫ x, x ∂((sphericalShell n R).map (· + v)) = v := fun R v ↦ by
    have hc := hasCompactSupportMeasure_sphericalShell n R
    have hcent := isCentered_sphericalShell n R
    have := hc.isProbabilityMeasure
    have hid : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) (sphericalShell n R) :=
      hcent.integrable_id
    rw [integral_map (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x)
        (measurable_add_const v).aemeasurable aestronglyMeasurable_id,
      integral_add hid (integrable_const v), hcent.integral_eq_zero,
      integral_const, probReal_univ, one_smul, zero_add]
  have hab : a = b := by
    have hm := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) ↦ ∫ x, x ∂ν) heq
    rwa [hmean R₁ a, hmean R₂ b] at hm
  subst hab
  have hsh_eq : sphericalShell n R₁ = sphericalShell n R₂ := by
    have hsub := congrArg (Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ x - a)) heq
    rw [Measure.map_map (measurable_sub_const a) (measurable_add_const a),
      Measure.map_map (measurable_sub_const a) (measurable_add_const a)] at hsub
    have hid : ((fun x : EuclideanSpace ℝ (Fin n) ↦ x - a) ∘ fun x ↦ x + a) = id := by
      ext x; simp [Function.comp_apply]
    simpa only [hid, Measure.map_id] using hsub
  have hsupp_eq : sphere (0 : EuclideanSpace ℝ (Fin n)) R₁ =
      sphere (0 : EuclideanSpace ℝ (Fin n)) R₂ := by
    rw [← support_sphericalShell n hR₁, hsh_eq, support_sphericalShell n hR₂]
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hmem : R₁ • e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) R₂ := by
    rw [← hsupp_eq, mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR₁, he₀, mul_one]
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR₁, he₀, mul_one] at hmem
  exact ⟨hmem, rfl⟩

/-- Injectivity of `sphericalShell n` on `[0, ∞)` when `[NeZero n]`. -/
theorem sphericalShell_inj {n : ℕ} [NeZero n] {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    sphericalShell n R₁ = sphericalShell n R₂ ↔ R₁ = R₂ := by
  have h := sphericalShell_map_add_eq_iff (n := n) hR₁ hR₂ (a := 0) (b := 0)
  have h0 (R : ℝ) : (sphericalShell n R).map (· + (0 : EuclideanSpace ℝ (Fin n))) =
      sphericalShell n R := by simp
  simpa only [h0, and_true] using h

end OptimalShellRadius

/-! ### Section 2: Classification of spherically symmetric stationary measures -/

section RadialStationaryClassification

private lemma deriv_radialProfile_norm_eq_zero_of_fderiv_eq_zero {n : ℕ} {α β : ℝ}
    (hrange : InMainRange n α β) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hss : IsSphericallySymmetric μ) (hc : HasCompactSupportMeasure μ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {x : EuclideanSpace ℝ (Fin n)}
    (hfx : fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0) :
    deriv (radialProfile α β μ e) ‖x‖ = 0 := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [norm_zero]
    exact deriv_radialProfile_zero_at_zero hrange hss hc he
  · have := hc.isProbabilityMeasure
    let r : ℝ := ‖x‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hx0
    let u : EuclideanSpace ℝ (Fin n) := r⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    have hru : r • u = x := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hprof : radialProfile α β μ e = radialProfile α β μ u :=
      funext (radialProfile_eq_of_isSphericallySymmetric α β hss (he.trans hu.symm))
    have hV_diff : DifferentiableAt ℝ (potentialConv (interactionKernel α β) μ) (r • u) :=
      (differentiable_potentialConv_interactionKernel hrange.one_lt_beta hrange.beta_lt_alpha
        (hc.integrable_norm_rpow (zero_lt_two.trans hrange.two_lt_alpha).le)) (r • u)
    have hlin : HasDerivAt (fun t : ℝ ↦ t • u) u r := by
      simpa [one_smul] using (hasDerivAt_id r).smul_const u
    have hcomp : HasDerivAt (radialProfile α β μ u)
        ((fderiv ℝ (potentialConv (interactionKernel α β) μ) (r • u)) u) r := by
      have hc' := hV_diff.hasFDerivAt.comp_hasDerivAt r hlin
      exact hc'.congr_of_eventuallyEq (.of_forall fun t ↦ radialProfile_apply α β μ u t)
    rw [hprof, show ‖x‖ = r from rfl, hcomp.deriv, hru, hfx, zero_apply]

private lemma eq_dirac_zero_of_compl_null {E : Type*} [MeasurableSpace E] [Zero E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hnull : μ ({0} : Set E)ᶜ = 0) :
    μ = Measure.dirac 0 := by
  ext s hs
  by_cases h0 : (0 : E) ∈ s
  · have hsub : sᶜ ⊆ ({0} : Set E)ᶜ := fun y hy hys ↦ by
      rw [mem_singleton_iff.mp hys] at hy; exact hy h0
    have hsc : μ sᶜ = 0 := measure_mono_null hsub hnull
    have hsum := measure_add_measure_compl hs (μ := μ)
    rw [hsc, add_zero, measure_univ] at hsum
    rw [hsum, Measure.dirac_apply' _ hs, Set.indicator_of_mem h0, Pi.one_apply]
  · have hsub : s ⊆ ({0} : Set E)ᶜ := fun y hy hys ↦ by
      rw [mem_singleton_iff.mp hys] at hy; exact h0 hy
    have hs0 : μ s = 0 := measure_mono_null hsub hnull
    rw [hs0, Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0]

private lemma iteratedDeriv_two_radialProfile_zero_neg_of_ae_fderiv_eq_zero {n : ℕ} {α β : ℝ}
    (hrange : InMainRange n α β) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hss : IsSphericallySymmetric μ) (hc : HasCompactSupportMeasure μ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hae : ∀ᵐ x ∂μ, fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0) :
    iteratedDeriv 2 (radialProfile α β μ e) 0 < 0 := by
  have := hc.isProbabilityMeasure
  by_contra hnot_lt
  have hnonneg : 0 ≤ iteratedDeriv 2 (radialProfile α β μ e) 0 := le_of_not_gt hnot_lt
  have hsc := strictConvexOn_univ_radialProfile_of_deriv2_nonneg hrange hss hc he hnonneg
  have hcd2 : ContDiff ℝ 2 (radialProfile α β μ e) :=
    contDiff_two_radialProfile_of_hasCompactSupportMeasure hrange.beta_eq hrange.two_lt_alpha hc he
  have hmono := hsc.strictMonoOn_deriv
    (fun x _ ↦ (hcd2.differentiable (by decide)).differentiableAt)
  have hd0 := deriv_radialProfile_zero_at_zero hrange hss hc he
  have hpos_deriv : ∀ r : ℝ, 0 < r → 0 < deriv (radialProfile α β μ e) r := fun r hr ↦ by
    rw [← hd0]
    exact hmono (mem_univ 0) (mem_univ r) hr
  have hae_zero : ∀ᵐ x ∂μ, x ∈ ({0} : Set (EuclideanSpace ℝ (Fin n))) := by
    filter_upwards [hae] with x hx
    have hd := deriv_radialProfile_norm_eq_zero_of_fderiv_eq_zero hrange hss hc he hx
    by_contra hne
    exact (hpos_deriv ‖x‖ (norm_pos_iff.mpr (mem_singleton_iff.not.mp hne))).ne' hd
  have hμ_dirac : μ = Measure.dirac 0 := eq_dirac_zero_of_compl_null (ae_iff.mp hae_zero)
  subst hμ_dirac
  rw [hrange.beta_eq, iteratedDeriv_two_radialProfile_eq hrange.two_lt_alpha hc he 0,
    integral_dirac] at hnonneg
  simp only [zero_smul, sub_self, inner_zero_left, zero_pow two_ne_zero, mul_zero, zero_mul,
    zero_add, norm_zero, Real.zero_rpow (by linarith [hrange.two_lt_alpha] : α - 2 ≠ 0),
    zero_sub] at hnonneg
  linarith

/-- Any spherically symmetric compactly supported probability measure whose convolution potential
has vanishing gradient almost everywhere decomposes as `(1 - s) σ_r + s δ_0` for some `s ∈ [0, 1]`
and `r > 0`. -/
theorem exists_shell_dirac_of_ae_fderiv_eq_zero {n : ℕ} {α β : ℝ}
    (hrange : InMainRange n α β) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hss : IsSphericallySymmetric μ) (hc : HasCompactSupportMeasure μ)
    (hae : ∀ᵐ x ∂μ, fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      μ = ENNReal.ofReal (1 - s) • sphericalShell n r + ENNReal.ofReal s • Measure.dirac 0 := by
  have : NeZero n := hrange.ne_zero_dim
  have := hc.isProbabilityMeasure
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have h0_neg := iteratedDeriv_two_radialProfile_zero_neg_of_ae_fderiv_eq_zero hrange hss hc he₀ hae
  obtain ⟨r, ⟨hr_pos, _⟩, hr_uniq⟩ :=
    exists_unique_pos_deriv_radialProfile_eq_zero_of_deriv2_neg hrange hss hc he₀ h0_neg
  let ν : Measure ℝ := μ.map norm
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [Measure.map_apply continuous_norm.measurable MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have hae_two : ∀ᵐ x ∂μ, ‖x‖ ∈ ({0, r} : Set ℝ) := by
    filter_upwards [hae] with x hx
    have hd := deriv_radialProfile_norm_eq_zero_of_fderiv_eq_zero hrange hss hc he₀ hx
    rcases (norm_nonneg x).eq_or_lt with h0 | hpos
    · exact Or.inl h0.symm
    · exact Or.inr (hr_uniq ‖x‖ ⟨hpos, hd⟩)
  have hν_compl : ν ({0, r} : Set ℝ)ᶜ = 0 := by
    rw [Measure.map_apply continuous_norm.measurable
      (({0, r} : Set ℝ).toFinite.isClosed.isOpen_compl.measurableSet)]
    exact ae_iff.mp hae_two
  let s : ℝ := (ν {0}).toReal
  have hs_nonneg : 0 ≤ s := ENNReal.toReal_nonneg
  have hs_le_one : s ≤ 1 := by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν))
  have hν0 : ν {0} = ENNReal.ofReal s :=
    (ENNReal.ofReal_toReal (measure_ne_top ν {0})).symm
  have hpair_eq : ({0, r} : Set ℝ) = {0} ∪ {r} := rfl
  have hdisj : Disjoint ({0} : Set ℝ) {r} :=
    Set.disjoint_singleton.mpr hr_pos.ne
  have hν_union : ν ({0} ∪ {r}) = 1 := by
    have hsum := measure_add_measure_compl (s := ({0, r} : Set ℝ))
      (({0, r} : Set ℝ).toFinite.isClosed.measurableSet) (μ := ν)
    rw [hν_compl, add_zero, measure_univ, hpair_eq] at hsum
    exact hsum
  have hνr : ν {r} = ENNReal.ofReal (1 - s) := by
    rw [measure_union hdisj (measurableSet_singleton r), hν0] at hν_union
    have h1 : ENNReal.ofReal s + ENNReal.ofReal (1 - s) = 1 := by
      rw [← ENNReal.ofReal_add hs_nonneg (sub_nonneg.mpr hs_le_one), add_sub_cancel,
        ENNReal.ofReal_one]
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hν_union.trans h1.symm)
  have hν_decomp : ν = ENNReal.ofReal (1 - s) • Measure.dirac r +
      ENNReal.ofReal s • Measure.dirac 0 := by
    ext B hB
    have hsplit : ν B = ν (B ∩ ({0} ∪ {r})) := by
      have hdiff : ν (B \ ({0, r} : Set ℝ)) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hν_compl
      have hunion : (B ∩ ({0, r} : Set ℝ)) ∪ (B \ ({0, r} : Set ℝ)) = B :=
        Set.inter_union_sdiff B _
      have hdisj_sd : Disjoint (B ∩ ({0, r} : Set ℝ)) (B \ ({0, r} : Set ℝ)) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.2
      conv_lhs => rw [← hunion]
      rw [measure_union hdisj_sd
        (hB.diff (({0, r} : Set ℝ).toFinite.isClosed.measurableSet)), hdiff, add_zero, hpair_eq]
    have hinter_disj : Disjoint (B ∩ {0}) (B ∩ {r}) :=
      hdisj.mono Set.inter_subset_right Set.inter_subset_right
    rw [hsplit, Set.inter_union_distrib_left,
      measure_union hinter_disj (hB.inter (measurableSet_singleton r))]
    have hsing : ∀ a : ℝ, ν (B ∩ {a}) = ν {a} * Measure.dirac a B := fun a ↦ by
      by_cases ha : a ∈ B
      · have heq : B ∩ {a} = {a} :=
          Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr ha)
        rw [heq, Measure.dirac_apply' _ hB, Set.indicator_of_mem ha, Pi.one_apply, mul_one]
      · have heq : B ∩ {a} = ∅ := Set.disjoint_iff_inter_eq_empty.mp
          (Set.disjoint_singleton_right.mpr ha)
        rw [heq, measure_empty, Measure.dirac_apply' _ hB, Set.indicator_of_notMem ha, mul_zero]
    rw [hsing 0, hsing r, hν0, hνr]
    simp only [add_apply, smul_apply, smul_eq_mul, add_comm]
  refine ⟨s, ⟨hs_nonneg, hs_le_one⟩, r, hr_pos, ?_⟩
  ext A hA
  rw [measure_eq_lintegral_sphericalShell_of_isSphericallySymmetric hss hA]
  change ∫⁻ t, sphericalShell n t A ∂ν = _
  rw [hν_decomp, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, sphericalShell_zero]
  simp only [add_apply, smul_apply, smul_eq_mul]

end RadialStationaryClassification

/-! ### Section 3: Minimizer classification and `paperShellRadius` counterexamples -/

section MinimizerClassification

private lemma not_isLocalMin_zero_of_iteratedDeriv_two_neg {f : ℝ → ℝ} (hcd : ContDiff ℝ 2 f)
    (hd0 : deriv f 0 = 0) (hneg : iteratedDeriv 2 f 0 < 0) :
    ¬ IsLocalMin f 0 := by
  intro hloc
  have hd2_cont : Continuous (deriv (deriv f)) := by
    have heq : deriv (deriv f) = iteratedDeriv 2 f := by
      ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq]
    exact hcd.continuous_iteratedDeriv 2 le_rfl
  have hd2_0 : deriv (deriv f) 0 < 0 := by
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at hneg
  obtain ⟨δ, hδ_pos, hδ_neg⟩ := Metric.mem_nhds_iff.mp (hd2_cont.continuousAt.eventually
    (Iio_mem_nhds hd2_0))
  have hd_cont : Continuous (deriv f) :=
    (hcd.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv le_rfl
  have hd_anti : StrictAntiOn (deriv f) (Icc 0 (δ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2)) hd_cont.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx
      exact hδ_neg (mem_ball_zero_iff.mpr (by rw [Real.norm_of_nonneg hx.1.le]; linarith [hx.2]))
  have hf_anti : StrictAntiOn f (Icc 0 (δ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2)) hcd.continuous.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [← hd0]
      exact hd_anti (left_mem_Icc.mpr (half_pos hδ_pos).le) ⟨hx.1.le, hx.2.le⟩ hx.1
  obtain ⟨ε, hε_pos, hε_le⟩ := Metric.mem_nhds_iff.mp hloc
  let t : ℝ := min (δ / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (half_pos hε_pos)
  have ht_mem_ball : t ∈ ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg ht_pos.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hε_pos)
  have hle : f 0 ≤ f t := hε_le ht_mem_ball
  have hlt : f t < f 0 :=
    hf_anti (left_mem_Icc.mpr (half_pos hδ_pos).le) ⟨ht_pos.le, min_le_left _ _⟩ ht_pos
  exact hlt.not_ge hle

/-- Shared identification theorem: any spherically symmetric compactly supported measure whose
potential attains a local minimum at every support point and has vanishing gradient almost
everywhere equals `sphericalShell n (optimalShellRadius n α)`. -/
theorem eq_sphericalShell_optimalShellRadius_of_isLocalMin_of_ae_fderiv_eq_zero
    {n : ℕ} [NeZero n] {α β : ℝ} (hrange : InMainRange n α β)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hss : IsSphericallySymmetric μ) (hc : HasCompactSupportMeasure μ)
    (hloc : ∀ x ∈ μ.support, IsLocalMin (potentialConv (interactionKernel α β) μ) x)
    (hae : ∀ᵐ x ∂μ, fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0) :
    μ = sphericalShell n (optimalShellRadius n α) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have h0_neg := iteratedDeriv_two_radialProfile_zero_neg_of_ae_fderiv_eq_zero hrange hss hc he₀ hae
  obtain ⟨s, ⟨hs0, _⟩, r, hr_pos, hdecomp⟩ :=
    exists_shell_dirac_of_ae_fderiv_eq_zero hrange hss hc hae
  have hs_eq_zero : s = 0 := by
    rcases hs0.eq_or_lt with h0 | hs_pos
    · exact h0.symm
    exfalso
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ μ.support := by
      rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨V, hVU, hVo, hV0⟩ := _root_.mem_nhds_iff.mp hU
      refine lt_of_lt_of_le ?_ (measure_mono hVU)
      rw [hdecomp, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hVo.measurableSet,
        Set.indicator_of_mem hV0, Pi.one_apply]
      simp only [smul_eq_mul, mul_one]
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hs_pos) le_add_self
    have hloc0 : IsLocalMin (radialProfile α β μ e₀) 0 := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t • e₀) 0 :=
        (continuous_id.smul continuous_const).continuousAt
      have h0_ev : ∀ᶠ y in 𝓝 ((0 : ℝ) • e₀),
          potentialConv (interactionKernel α β) μ 0 ≤
            potentialConv (interactionKernel α β) μ y := by
        rw [zero_smul]
        exact hloc 0 h0_mem
      have hev := hcont.eventually h0_ev
      exact hev.mono fun t ht ↦ by simpa only [radialProfile_apply, zero_smul] using ht
    exact not_isLocalMin_zero_of_iteratedDeriv_two_neg
      (contDiff_two_radialProfile_of_hasCompactSupportMeasure hrange.beta_eq hrange.two_lt_alpha
        hc he₀)
      (deriv_radialProfile_zero_at_zero hrange hss hc he₀) h0_neg hloc0
  have hμ_eq : μ = sphericalShell n r := by
    rw [hdecomp, hs_eq_zero, sub_zero, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero,
      zero_smul, add_zero]
  have hr_supp : r • e₀ ∈ μ.support := by
    rw [hμ_eq, support_sphericalShell n hr_pos.le, mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg hr_pos.le, he₀, mul_one]
  have hloc_r : IsLocalMin (radialProfile α β (sphericalShell n r) e₀) r := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t • e₀) r :=
      (continuous_id.smul continuous_const).continuousAt
    have hev := hcont.eventually (hμ_eq ▸ hloc (r • e₀) hr_supp)
    exact hev.mono fun t ht ↦ by simpa only [radialProfile_apply] using ht
  have hderiv_r : deriv (radialProfile α 2 (sphericalShell n r) e₀) r = 0 := by
    rw [← hrange.beta_eq]
    exact hloc_r.deriv_eq_zero
  rw [hμ_eq, (deriv_radialProfile_sphericalShell_eq_zero_iff hrange.two_lt_alpha hr_pos he₀).mp
    hderiv_r]

/-- Every `$d_\infty$`-local minimizer among spherically symmetric compactly supported probability
measures in `InMainRange n α β` equals `sphericalShell n (optimalShellRadius n α)`. -/
theorem eq_sphericalShell_of_isWInftyLocalMinimizer_isSphericallySymmetric
    {n : ℕ} [NeZero n] {α β : ℝ} (hrange : InMainRange n α β)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsWInftyLocalMinimizer (interactionKernel α β)
      {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν} μ) :
    μ = sphericalShell n (optimalShellRadius n α) :=
  eq_sphericalShell_optimalShellRadius_of_isLocalMin_of_ae_fderiv_eq_zero hrange
    hmin.mem.1 hmin.mem.2
    (hmin.isLocalMin_potentialConv_of_isSphericallySymmetric hrange.beta_pos hrange.beta_lt_alpha)
    (hmin.ae_fderiv_potentialConv_eq_zero_of_isSphericallySymmetric hrange.one_lt_beta
      hrange.beta_lt_alpha)

/-- In dimension `n = 1` with `InMainRange 1 α β` (`β = 2, 3 < α`), every `$d_\infty$`-local
minimizer among even compactly supported probability measures equals
`sphericalShell 1 (optimalShellRadius 1 α) = sphericalShell 1 (1 / 2)`. -/
theorem eq_sphericalShell_one_of_isWInftyLocalMinimizer_isSphericallySymmetric
    {α β : ℝ} (hrange : InMainRange 1 α β) {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hmin : IsWInftyLocalMinimizer (interactionKernel α β)
      {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν} μ) :
    μ = sphericalShell 1 (optimalShellRadius 1 α) ∧ μ = sphericalShell 1 (1 / 2) := by
  have heq := eq_sphericalShell_of_isWInftyLocalMinimizer_isSphericallySymmetric hrange hmin
  exact ⟨heq, heq.trans (by rw [optimalShellRadius_one hrange.two_lt_alpha])⟩

private lemma isWInftyLocalMinimizer_compactSupport_map_add {n : ℕ} {α β : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsWInftyLocalMinimizer (interactionKernel α β) {ν | HasCompactSupportMeasure ν} μ)
    (a : EuclideanSpace ℝ (Fin n)) :
    IsWInftyLocalMinimizer (interactionKernel α β) {ν | HasCompactSupportMeasure ν}
      (μ.map (· + a)) := by
  obtain ⟨hμs, r, hr, hloc⟩ := isWInftyLocalMinimizer_iff_exists_pos_real.mp hmin
  have hμ_supp : HasCompactSupportMeasure μ := hμs
  have := hμ_supp.isProbabilityMeasure
  refine isWInftyLocalMinimizer_iff_exists_pos_real.mpr
    ⟨hμ_supp.map_add a, r, hr, fun ν hνs hd ↦ ?_⟩
  have hν_supp : HasCompactSupportMeasure ν := hνs
  let ν' : Measure (EuclideanSpace ℝ (Fin n)) := ν.map (fun x ↦ x - a)
  have hν's : HasCompactSupportMeasure ν' := by
    simpa only [ν', sub_eq_add_neg] using hν_supp.map_add (-a)
  have := hν's.isProbabilityMeasure
  have hmap_back : ν'.map (· + a) = ν := by
    rw [Measure.map_map (measurable_add_const a) (measurable_sub_const a)]
    have hid : ((fun x : EuclideanSpace ℝ (Fin n) ↦ x + a) ∘ fun x ↦ x - a) = id := by
      ext x; simp [Function.comp_apply]
    rw [hid, Measure.map_id]
  have hiso : Isometry (fun x : EuclideanSpace ℝ (Fin n) ↦ x + a) :=
    Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm]
  have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin n) ↦ x + a) :=
    (Homeomorph.addRight a).measurableEmbedding
  have hd' : TauCeti.wassersteinEDist ⊤ μ ν' < ENNReal.ofReal r := by
    rwa [← TauCeti.wassersteinEDist_map_eq (p := ⊤) hemb hiso μ ν', hmap_back]
  rw [interactionEnergy_map_add_right (measurable_interactionKernel α β) μ a,
    ← hmap_back, interactionEnergy_map_add_right (measurable_interactionKernel α β) ν' a]
  exact hloc ν' hν's hd'

/-- For `2 ≤ n` and `InMainRange n α β`, every `$d_\infty$`-local minimizer over compactly
supported probability measures is a translate of `sphericalShell n (optimalShellRadius n α)`. -/
theorem exists_translate_sphericalShell_of_isWInftyLocalMinimizer {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α β : ℝ} (hrange : InMainRange n α β) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsWInftyLocalMinimizer (interactionKernel α β) {ν | HasCompactSupportMeasure ν} μ) :
    ∃ a : EuclideanSpace ℝ (Fin n),
      μ = (sphericalShell n (optimalShellRadius n α)).map (· + a) := by
  have hα2 : 2 < α := hrange.two_lt_alpha
  have hα4 : α < 4 := hrange.alpha_lt_four_of_two_le hn
  have hβ_eq : β = 2 := hrange.beta_eq
  have hne42 : (α, β) ≠ (4, 2) := fun h ↦ hα4.ne (Prod.mk.inj h).1
  have hne22 : (α, β) ≠ (2, 2) := fun h ↦ hα2.ne' (Prod.mk.inj h).1
  let a : EuclideanSpace ℝ (Fin n) := ∫ y, y ∂μ
  let μ₀ : Measure (EuclideanSpace ℝ (Fin n)) := μ.map (fun x ↦ x - a)
  have hss₀ : IsSphericallySymmetric μ₀ :=
    isSphericallySymmetric_centered_of_isWInftyLocalMinimizer hn hα2.le hα4.le
      hrange.beta_pos (hβ_eq ▸ le_rfl) hne42 hne22 hmin
  have hmin₀ : IsWInftyLocalMinimizer (interactionKernel α β)
      {ν | HasCompactSupportMeasure ν} μ₀ := by
    have heq : μ₀ = μ.map (· + -a) := by simp [μ₀, sub_eq_add_neg]
    rw [heq]
    exact isWInftyLocalMinimizer_compactSupport_map_add hmin (-a)
  have hμ₀_eq : μ₀ = sphericalShell n (optimalShellRadius n α) :=
    eq_sphericalShell_optimalShellRadius_of_isLocalMin_of_ae_fderiv_eq_zero hrange
      hss₀ hmin₀.mem
      (hmin₀.isLocalMin_potentialConv hrange.beta_pos hrange.beta_lt_alpha)
      (hmin₀.ae_fderiv_potentialConv_eq_zero hrange.one_lt_beta hrange.beta_lt_alpha)
  refine ⟨a, ?_⟩
  rw [← hμ₀_eq, Measure.map_map (measurable_add_const a) (measurable_sub_const a)]
  have hid : ((fun x : EuclideanSpace ℝ (Fin n) ↦ x + a) ∘ fun x ↦ x - a) = id := by
    ext x; simp [Function.comp_apply]
  rw [hid, Measure.map_id]

/-- For `InMainRange n α β` with `α < 4`, `sphericalShell n (optimalShellRadius n α)` is a global
minimizer of `interactionEnergy (interactionKernel α β)` over all probability measures. -/
theorem isGlobalMinimizer_prob_sphericalShell_optimalShellRadius {n : ℕ} [NeZero n]
    {α β : ℝ} (hrange : InMainRange n α β) (hα4 : α < 4) :
    IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν}
      (sphericalShell n (optimalShellRadius n α)) := by
  have hα2 : 2 < α := hrange.two_lt_alpha
  have hβ_eq : β = 2 := hrange.beta_eq
  have hne42 : (α, β) ≠ (4, 2) := fun h ↦ hα4.ne (Prod.mk.inj h).1
  have hne22 : (α, β) ≠ (2, 2) := fun h ↦ hα2.ne' (Prod.mk.inj h).1
  obtain ⟨μ, hmin, hc_cent, hc_supp, -, -⟩ :=
    exists_centered_isGlobalMinimizer_interactionKernel (n := n) hrange.beta_pos
      hrange.beta_lt_alpha
  have := hc_supp.isProbabilityMeasure
  have hss : IsSphericallySymmetric μ := by
    rw [isSphericallySymmetric_iff]
    intro U
    by_contra hne
    let ν : Measure (EuclideanSpace ℝ (Fin n)) := μ.map U
    have hνc : IsCentered ν := hc_cent.map_linearIsometryEquiv U
    have hνs : HasCompactSupportMeasure ν := hc_supp.map_linearIsometryEquiv U
    have := hνs.isProbabilityMeasure
    let mix : Measure (EuclideanSpace ℝ (Fin n)) :=
      ENNReal.ofReal (1 - (1 / 2 : ℝ)) • μ + ENNReal.ofReal (1 / 2 : ℝ) • ν
    have hmix_prob : IsProbabilityMeasure mix := ⟨by
      simp only [mix, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩
    have hlt := interactionEnergy_interactionKernel_strictConvex hα2.le hα4.le
      hrange.beta_pos (hβ_eq ▸ le_rfl) hne42 hne22 hc_cent hc_supp hνc hνs (Ne.symm hne)
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hEν : interactionEnergy (interactionKernel α β) ν =
        interactionEnergy (interactionKernel α β) μ :=
      interactionEnergy_interactionKernel_map_linearIsometryEquiv α β U μ
    have h0 : interactionEnergy (interactionKernel α β) μ =
        (((∫ z, interactionKernel α β (z.1 - z.2) ∂(μ.prod μ)) / 2 : ℝ) : EReal) :=
      interactionEnergy_of_integrable
        (hc_supp.hasFiniteAlphaMomentCentered α hc_cent
          |>.integrable_interactionKernel hrange.beta_pos hrange.beta_lt_alpha.le)
    rw [hEν, h0] at hlt
    have hlt' : interactionEnergy (interactionKernel α β) mix <
        interactionEnergy (interactionKernel α β) μ := by
      refine hlt.trans_eq ?_
      rw [h0]; norm_cast; ring
    exact hlt'.not_ge (hmin.le hmix_prob)
  have hloc : ∀ x ∈ μ.support, IsLocalMin (potentialConv (interactionKernel α β) μ) x :=
    fun x hx ↦ Filter.Eventually.of_forall fun y ↦
      hmin.isMinOn_potentialConv hrange.beta_pos hrange.beta_lt_alpha x hx (mem_univ y)
  have hae : ∀ᵐ x ∂μ, fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0 :=
    hc_supp.ae_mem_support.mono fun x hx ↦ (hloc x hx).fderiv_eq_zero
  have hμ_eq := eq_sphericalShell_optimalShellRadius_of_isLocalMin_of_ae_fderiv_eq_zero
    hrange hss hc_supp hloc hae
  rwa [← hμ_eq]

/-- Global minimizer classification over probability measures: for `InMainRange n α β` with
`α < 4`, `μ` globally minimizes `interactionEnergy (interactionKernel α β)` over probability
measures if and only if `μ` is a translate of `sphericalShell n (optimalShellRadius n α)`. -/
theorem isGlobalMinimizer_prob_iff_exists_translate_sphericalShell {n : ℕ} [NeZero n]
    {α β : ℝ} (hrange : InMainRange n α β) (hα4 : α < 4)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν} μ ↔
      ∃ a : EuclideanSpace ℝ (Fin n),
        μ = (sphericalShell n (optimalShellRadius n α)).map (· + a) := by
  have hshell := isGlobalMinimizer_prob_sphericalShell_optimalShellRadius (n := n) hrange hα4
  have hα2 : 2 < α := hrange.two_lt_alpha
  have hβ_eq : β = 2 := hrange.beta_eq
  have hne42 : (α, β) ≠ (4, 2) := fun h ↦ hα4.ne (Prod.mk.inj h).1
  have hne22 : (α, β) ≠ (2, 2) := fun h ↦ hα2.ne' (Prod.mk.inj h).1
  constructor
  · intro hμ
    exact exists_eq_map_add_of_isGlobalMinimizer_prob_interactionKernel
      hα2.le hα4.le hrange.beta_pos (hβ_eq ▸ le_rfl) hne42 hne22 hshell hμ
  · rintro ⟨a, rfl⟩
    have := isProbabilityMeasure_sphericalShell n (optimalShellRadius n α)
    have hprob_map : IsProbabilityMeasure
        ((sphericalShell n (optimalShellRadius n α)).map (· + a)) := ⟨by
      rw [Measure.map_apply (measurable_add_const a) MeasurableSet.univ, preimage_univ,
        measure_univ]⟩
    refine isGlobalMinimizer_iff.mpr ⟨hprob_map, fun ν hν ↦ ?_⟩
    rw [interactionEnergy_map_add_right (measurable_interactionKernel α β) _ a]
    exact hshell.le hν

/-- Centered global minimizer classification: for `InMainRange n α 2` with `α < 4` (covering both
`2 ≤ n, 2 < α < 4` and `n = 1, 3 < α < 4`), `sphericalShell n (optimalShellRadius n α)` is the
unique global minimizer of `interactionEnergy (interactionKernel α 2)` over centered probability
measures. -/
theorem isGlobalMinimizer_centered_iff_eq_sphericalShell {n : ℕ} [NeZero n] {α : ℝ}
    (hrange : InMainRange n α 2) (hα4 : α < 4) {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsGlobalMinimizer (interactionKernel α 2) {ν | IsCentered ν} μ ↔
      μ = sphericalShell n (optimalShellRadius n α) := by
  have hshell_prob := isGlobalMinimizer_prob_sphericalShell_optimalShellRadius (n := n) hrange hα4
  have hshell_cent : IsCentered (sphericalShell n (optimalShellRadius n α)) :=
    isCentered_sphericalShell n (optimalShellRadius n α)
  constructor
  · intro hμ
    have hμ_prob : IsGlobalMinimizer (interactionKernel α 2) {ν | IsProbabilityMeasure ν} μ :=
      isGlobalMinimizer_iff.mpr ⟨hμ.mem.isProbabilityMeasure, fun ν hν ↦
        (hμ.le hshell_cent).trans (hshell_prob.le hν)⟩
    obtain ⟨a, ha⟩ := (isGlobalMinimizer_prob_iff_exists_translate_sphericalShell
      hrange hα4).mp hμ_prob
    have ha_zero : a = 0 := by
      have := hshell_cent.isProbabilityMeasure
      have hid : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x)
          (sphericalShell n (optimalShellRadius n α)) := hshell_cent.integrable_id
      have hm := hμ.mem.integral_eq_zero
      rw [ha, integral_map (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x)
          (measurable_add_const a).aemeasurable aestronglyMeasurable_id,
        integral_add hid (integrable_const a),
        hshell_cent.integral_eq_zero, integral_const, probReal_univ, one_smul, zero_add] at hm
      exact hm
    rw [ha, ha_zero]
    simp
  · rintro rfl
    exact hshell_prob.mono (fun _ hc ↦ IsCentered.isProbabilityMeasure hc) hshell_cent

/-- Centered global minimizer classification in dimensions `n ≥ 2` for `2 < α < 4`. -/
theorem isGlobalMinimizer_centered_iff_eq_sphericalShell_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α : ℝ} (hα2 : 2 < α) (hα4 : α < 4) {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsGlobalMinimizer (interactionKernel α 2) {ν | IsCentered ν} μ ↔
      μ = sphericalShell n (optimalShellRadius n α) :=
  isGlobalMinimizer_centered_iff_eq_sphericalShell
    (inMainRange_iff.mpr ⟨rfl, Or.inl ⟨hn, hα2, hα4⟩⟩) hα4

/-- Full `$d_\infty$`-local minimizer equivalence in dimensions `n ≥ 2`: for `InMainRange n α β`,
`μ` is a `$d_\infty$`-local minimizer on `{ν | HasCompactSupportMeasure ν}` if and only if `μ` is a
translate of `sphericalShell n (optimalShellRadius n α)`. -/
theorem isWInftyLocalMinimizer_compactSupport_iff_exists_translate_sphericalShell
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α β : ℝ} (hrange : InMainRange n α β)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsWInftyLocalMinimizer (interactionKernel α β) {ν | HasCompactSupportMeasure ν} μ ↔
      ∃ a : EuclideanSpace ℝ (Fin n),
        μ = (sphericalShell n (optimalShellRadius n α)).map (· + a) := by
  have hα4 : α < 4 := hrange.alpha_lt_four_of_two_le hn
  constructor
  · exact exists_translate_sphericalShell_of_isWInftyLocalMinimizer hn hrange
  · rintro ⟨a, rfl⟩
    have hglob : IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν}
        ((sphericalShell n (optimalShellRadius n α)).map (· + a)) :=
      (isGlobalMinimizer_prob_iff_exists_translate_sphericalShell hrange hα4).mpr ⟨a, rfl⟩
    exact (hglob.mono (fun _ hc ↦ HasCompactSupportMeasure.isProbabilityMeasure hc)
      ((hasCompactSupportMeasure_sphericalShell n _).map_add a)).isWInftyLocalMinimizer

/-- Counterexample for `paperShellRadius`: for `2 ≤ n`, `InMainRange n α β`, and every translation
vector `a`, `(sphericalShell n (paperShellRadius n α)).map (· + a)` is not a `$d_\infty$`-local
minimizer over `{ν | HasCompactSupportMeasure ν}`. -/
theorem not_isWInftyLocalMinimizer_map_add_paperShellRadius {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α β : ℝ} (hrange : InMainRange n α β) (a : EuclideanSpace ℝ (Fin n)) :
    ¬ IsWInftyLocalMinimizer (interactionKernel α β) {ν | HasCompactSupportMeasure ν}
      ((sphericalShell n (paperShellRadius n α)).map (· + a)) := by
  have hα2 : 2 < α := hrange.two_lt_alpha
  intro hmin
  obtain ⟨b, hb⟩ :=
    (isWInftyLocalMinimizer_compactSupport_iff_exists_translate_sphericalShell hn hrange).mp hmin
  have hR_eq := ((sphericalShell_map_add_eq_iff (paperShellRadius_pos hα2).le
    (optimalShellRadius_pos hα2).le).mp hb).1
  exact (optimalShellRadius_lt_paperShellRadius (n := n) hα2).ne' hR_eq

/-- Counterexample for `paperShellRadius`: for `InMainRange n α β` with `α < 4` and every
translation vector `a`, `(sphericalShell n (paperShellRadius n α)).map (· + a)` is not a global
minimizer over `{ν | IsProbabilityMeasure ν}`. -/
theorem not_isGlobalMinimizer_prob_map_add_paperShellRadius {n : ℕ} [NeZero n] {α β : ℝ}
    (hrange : InMainRange n α β) (hα4 : α < 4) (a : EuclideanSpace ℝ (Fin n)) :
    ¬ IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν}
      ((sphericalShell n (paperShellRadius n α)).map (· + a)) := by
  have hα2 : 2 < α := hrange.two_lt_alpha
  intro hmin
  obtain ⟨b, hb⟩ :=
    (isGlobalMinimizer_prob_iff_exists_translate_sphericalShell hrange hα4).mp hmin
  have hR_eq := ((sphericalShell_map_add_eq_iff (paperShellRadius_pos hα2).le
    (optimalShellRadius_pos hα2).le).mp hb).1
  exact (optimalShellRadius_lt_paperShellRadius (n := n) hα2).ne' hR_eq

/-- Counterexample for `paperShellRadius` in dimensions `2 ≤ n` and `InMainRange n α β`: no
translate of `sphericalShell n (paperShellRadius n α)` is a global minimizer over probability
measures. -/
theorem not_isGlobalMinimizer_prob_map_add_paperShellRadius_of_two_le {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) {α β : ℝ} (hrange : InMainRange n α β) (a : EuclideanSpace ℝ (Fin n)) :
    ¬ IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν}
      ((sphericalShell n (paperShellRadius n α)).map (· + a)) :=
  not_isGlobalMinimizer_prob_map_add_paperShellRadius hrange
    (hrange.alpha_lt_four_of_two_le hn) a

/-- Counterexample for `paperShellRadius` among spherically symmetric compactly supported measures:
for any `InMainRange n α β`, `sphericalShell n (paperShellRadius n α)` is not a `$d_\infty$`-local
minimizer on `{ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν}`. -/
theorem not_isWInftyLocalMinimizer_ss_paperShellRadius {n : ℕ} [NeZero n] {α β : ℝ}
    (hrange : InMainRange n α β) :
    ¬ IsWInftyLocalMinimizer (interactionKernel α β)
      {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν}
      (sphericalShell n (paperShellRadius n α)) := by
  have hα2 : 2 < α := hrange.two_lt_alpha
  intro hmin
  have heq := eq_sphericalShell_of_isWInftyLocalMinimizer_isSphericallySymmetric hrange hmin
  have hR_eq := (sphericalShell_inj (paperShellRadius_pos hα2).le
    (optimalShellRadius_pos hα2).le).mp heq
  exact (optimalShellRadius_lt_paperShellRadius (n := n) hα2).ne' hR_eq

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` at `(n, α, β) = (2, 3, 2)` contrasting the
minimizing shell `sphericalShell 2 (optimalShellRadius 2 3)` with the non-minimizing family of
translates of `sphericalShell 2 (paperShellRadius 2 3)`. -/
theorem paperShellRadius_counterexample_three_two_fin_two :
    optimalShellRadius 2 3 < paperShellRadius 2 3 ∧
      IsGlobalMinimizer (interactionKernel (n := 2) 3 2) {ν | IsProbabilityMeasure ν}
        (sphericalShell 2 (optimalShellRadius 2 3)) ∧
      IsWInftyLocalMinimizer (interactionKernel (n := 2) 3 2) {ν | HasCompactSupportMeasure ν}
        (sphericalShell 2 (optimalShellRadius 2 3)) ∧
      (∀ a : EuclideanSpace ℝ (Fin 2),
        ¬ IsWInftyLocalMinimizer (interactionKernel 3 2) {ν | HasCompactSupportMeasure ν}
          ((sphericalShell 2 (paperShellRadius 2 3)).map (· + a))) ∧
      (∀ a : EuclideanSpace ℝ (Fin 2),
        ¬ IsGlobalMinimizer (interactionKernel 3 2) {ν | IsProbabilityMeasure ν}
          ((sphericalShell 2 (paperShellRadius 2 3)).map (· + a))) := by
  have hrange : InMainRange 2 3 2 :=
    inMainRange_iff.mpr ⟨rfl, Or.inl ⟨le_rfl, by norm_num, by norm_num⟩⟩
  have hglob := isGlobalMinimizer_prob_sphericalShell_optimalShellRadius (n := 2) hrange
    (by norm_num)
  refine ⟨optimalShellRadius_lt_paperShellRadius (n := 2) (by norm_num), hglob,
    (hglob.mono (fun _ hc ↦ HasCompactSupportMeasure.isProbabilityMeasure hc)
      (hasCompactSupportMeasure_sphericalShell 2 _)).isWInftyLocalMinimizer,
    not_isWInftyLocalMinimizer_map_add_paperShellRadius le_rfl hrange,
    not_isGlobalMinimizer_prob_map_add_paperShellRadius_of_two_le le_rfl hrange⟩

/-- Unconditional existence of non-minimizing steady-state discrete rings arbitrarily `$d_p$`-close
(`1 ≤ p ≤ ∞`) to the unique centered energy-minimizing planar spherical shell
`sphericalShell 2 (optimalShellRadius 2 α)` for all `2 < α < 4`. -/
theorem exists_discreteRing_isSteadyState_near_optimalShell_fin_two {α ε : ℝ}
    (hα2 : 2 < α) (hα4 : α < 4) (hε : 0 < ε) :
    IsGlobalMinimizer (interactionKernel α 2) {ν | IsCentered ν}
        (sphericalShell 2 (optimalShellRadius 2 α)) ∧
      IsGlobalMinimizer (interactionKernel α 2) {ν | IsProbabilityMeasure ν}
        (sphericalShell 2 (optimalShellRadius 2 α)) ∧
      ∃ k : ℕ, 2 ≤ k ∧ ∃ R_star : ℝ, 0 < R_star ∧
        |R_star - optimalShellRadius 2 α| < ε / 2 ∧
        IsSteadyState 2 α 2 (discreteRing k R_star) ∧
        ¬ IsWInftyLocalMinimizer (interactionKernel α 2) {ν | HasCompactSupportMeasure ν}
            (discreteRing k R_star) ∧
        ¬ IsGlobalMinimizer (interactionKernel α 2) {ν | IsProbabilityMeasure ν}
            (discreteRing k R_star) ∧
        ∀ p : ℝ≥0∞, 1 ≤ p →
          TauCeti.wassersteinEDist p (discreteRing k R_star)
            (sphericalShell 2 (optimalShellRadius 2 α)) < ENNReal.ofReal ε := by
  have hrange : InMainRange 2 α 2 :=
    inMainRange_iff.mpr ⟨rfl, Or.inl ⟨le_rfl, hα2, hα4⟩⟩
  have hcent_min :=
    (isGlobalMinimizer_centered_iff_eq_sphericalShell_of_two_le le_rfl hα2 hα4).mpr rfl
  have hprob_min := isGlobalMinimizer_prob_sphericalShell_optimalShellRadius (n := 2) hrange hα4
  have hloc_min : IsWInftyLocalMinimizer (interactionKernel α 2) {ν | HasCompactSupportMeasure ν}
      (sphericalShell 2 (optimalShellRadius 2 α)) :=
    (hprob_min.mono (fun _ hc ↦ HasCompactSupportMeasure.isProbabilityMeasure hc)
      (hasCompactSupportMeasure_sphericalShell 2 _)).isWInftyLocalMinimizer
  have hne42 : (α, (2 : ℝ)) ≠ (4, 2) := fun h ↦ hα4.ne (Prod.mk.inj h).1
  have hne22 : (α, (2 : ℝ)) ≠ (2, 2) := fun h ↦ hα2.ne' (Prod.mk.inj h).1
  exact ⟨hcent_min, hprob_min,
    exists_discreteRing_isSteadyState_near_wInftyLocalMinimizer_shell hα2.le hα4.le one_lt_two
      le_rfl hne42 hne22 (optimalShellRadius_pos hα2) hloc_min hε⟩

end MinimizerClassification

end Papers.arxiv_2107_11718
