module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Figen Oztoprak, Richard Byrd, Jorge
   Nocedal, "Constrained Optimization in the Presence of Noise", arXiv:2110.04355,
   https://arxiv.org/abs/2110.04355, DOI: https://doi.org/10.1137/21m1450999. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2110_04355.Algorithm

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Critical Regions, Exact Merit Decrease, and Global Convergence of Noisy SQP

Uniform backtracking steplength lower bound, exact KKT stationarity characterization of $\psi_\pi$,
critical stationarity region $C_1$, critical merit level set $C_2$, one-step exact merit decrease
outside $C_1$, global convergence to $C_1$ with level-set invariance in $C_2$ and infinitely many
revisits to $C_1$ (Theorem 3.11 of Oztoprak, Byrd, and Nocedal, `arXiv:2110.04355`), and a concrete
nonlinear genuinely noisy intended-domain witness verifying joint satisfiability of all main-theorem
hypotheses.

## Main declarations

- **Uniform steplength lower bound**: `alphaBar`, `alphaBar_pos`, `alphaBar_le_one`,
  `alphaBar_le_half_alphaHat`, `alphaBar_le_backtrackingStep`.
- **Stationarity characterization and critical regions $C_1, C_2$**:
  `stationarityMeasure_eq_zero_iff`, `criticalThreshold`, `criticalRegion`, `criticalMeritSup`,
  `criticalLevelSet`, `criticalRegion_subset_criticalLevelSet`,
  `mem_criticalLevelSet_iff_of_bddAbove`.
- **Exact merit decrease outside $C_1$**: `theta_mul_stationarity_mul_sqpStep_sq_le`,
  `exactMerit_decrease_of_not_mem_criticalRegion`,
  `exactMerit_sub_le_paper_lsdecrease_of_third_le_nu`.
- **Main global convergence theorem**: `next_mem_criticalLevelSet_of_mem_criticalRegion`,
  `next_mem_criticalLevelSet_of_exactMerit_le`, `global_convergence_of_stabilized_penalty`,
  `noisySQP_global_convergence`.
- **Intended-domain non-vacuity witness**: `convergenceWitnessNLP`, `convergenceWitnessIter`,
  `convergenceWitnessNLP_nonlinear_constraint`, `convergenceWitnessNLP_oracles_ne_exact`,
  `convergenceWitnessNLP_satisfies_mainth_hypotheses`.

## Source correspondence

Anchored to `ConDFO.tex` (`arXiv:2110.04355`):
- Section 3.2 (`\eqref{psi}`, line 596): `stationarityMeasure_eq_zero_iff`.
- Section 3.3 (`\eqref{lowalpha}`, lines 737--740): `alphaBar`, `alphaBar_pos`,
  `alphaBar_le_backtrackingStep`.
- Section 3.4 (Definition 3.9, ``, `\eqref{kind}`, lines 768--778):
  `criticalThreshold`, `criticalRegion`.
- Section 3.4 (Definition 3.10, ``, lines 783--790, 833): `criticalMeritSup`,
  `criticalLevelSet`, `criticalRegion_subset_criticalLevelSet`,
  `mem_criticalLevelSet_iff_of_bddAbove`.
- Section 3.4 (Theorem 3.11, ``, `\eqref{lsdecrease}`, `\eqref{bikn}`,
  lines 792--831): `exactMerit_decrease_of_not_mem_criticalRegion`,
  `exactMerit_sub_le_paper_lsdecrease_of_third_le_nu`,
  `global_convergence_of_stabilized_penalty`, `noisySQP_global_convergence`.

## Formalization Notes

None for the statements in this file: the exact merit decrease `\eqref{bikn}` and Theorem 3.11
(``) hold unconditionally for all $\nu \in (0, 1)$ and $0 < \theta_2 < \theta_1 < 1$
via `theta_mul_stationarity_mul_sqpStep_sq_le`, and the supremum $w$ in Definition 3.10 is
represented in `EReal` so that both finite $w$ and $w = +\infty$ (Section 3.4, line 833) are
handled without extra assumptions.
-/

public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2110_04355

/-! ### 1. Uniform Steplength Lower Bound (`\eqref{lowalpha}`) -/

section UniformStepBound

/-- Uniform positive backtracking steplength lower bound $\bar\alpha \in (0, 1]$ valid outside the
critical thresholds: equals `min 1 (alphaHatLowerBound ... / 2)` when `0 < totalLipschitz P piBar`,
and `1` when `totalLipschitz P piBar = 0`. -/
noncomputable def alphaBar {m n : ℕ} (P : NoisyNLP m n)
    (γ τ bl piBar θ₁ θ₂ ν Cg Cc : ℝ) : ℝ :=
  let ψMin :=
    max (globalErrorBound P γ τ bl piBar Cg Cc / (1 - θ₁))
      ((2 * ν * globalModelError P γ bl piBar Cg Cc) / ((1 - ν) * (θ₁ - θ₂)))
  if 0 < totalLipschitz P piBar then
    min 1 (alphaHatLowerBound P γ bl piBar θ₂ ν ψMin Cg Cc / 2)
  else 1

theorem alphaBar_def {m n : ℕ} (P : NoisyNLP m n) (γ τ bl piBar θ₁ θ₂ ν Cg Cc : ℝ) :
    alphaBar P γ τ bl piBar θ₁ θ₂ ν Cg Cc =
      if 0 < totalLipschitz P piBar then
        min 1 (alphaHatLowerBound P γ bl piBar θ₂ ν
          (max (globalErrorBound P γ τ bl piBar Cg Cc / (1 - θ₁))
            ((2 * ν * globalModelError P γ bl piBar Cg Cc) / ((1 - ν) * (θ₁ - θ₂)))) Cg Cc / 2)
      else 1 := by
  rw [alphaBar]

private lemma globalErrorBound_pos {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {γ τ bl piBar Cg Cc : ℝ} (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ1 : τ < 1) (hbl : 0 < bl)
    (hπ : 0 ≤ piBar) (hCg : 0 ≤ Cg) (hCc : 0 ≤ Cc) :
    0 < globalErrorBound P γ τ bl piBar Cg Cc := by
  rw [globalErrorBound_def]
  have hδ : 0 < 1 / (γ - P.εJ) := one_div_pos.mpr (sub_pos.mpr hεJ_lt)
  have h2τ : 0 ≤ 2 - τ := by linarith
  have hεc := hNoise.εc_pos; have hεg := hNoise.εg_pos; have hεJ := hNoise.εJ_pos.le
  positivity

/-- Positivity of `alphaBar`. -/
theorem alphaBar_pos {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {γ τ bl piBar θ₁ θ₂ ν Cg Cc : ℝ} (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ1 : τ < 1)
    (hbl : 0 < bl) (hπ : 0 ≤ piBar) (hθ₂ : 0 < θ₂) (hθ₁1 : θ₁ < 1) (hν1 : ν < 1)
    (hCg : 0 ≤ Cg) (hCc : 0 ≤ Cc) :
    0 < alphaBar P γ τ bl piBar θ₁ θ₂ ν Cg Cc := by
  rw [alphaBar_def]
  split_ifs with hL
  · refine lt_min zero_lt_one (half_pos ?_)
    have hE : 0 < globalErrorBound P γ τ bl piBar Cg Cc / (1 - θ₁) :=
      div_pos (globalErrorBound_pos hNoise hγ hεJ_lt hτ1 hbl hπ hCg hCc) (sub_pos.mpr hθ₁1)
    exact alphaHatLowerBound_pos hNoise hγ hεJ_lt hbl hL hθ₂ hν1
      (lt_of_lt_of_le hE (le_max_left _ _)) hCg hCc
  · exact zero_lt_one

/-- `alphaBar` never exceeds the unit initial trial steplength `1`. -/
theorem alphaBar_le_one {m n : ℕ} (P : NoisyNLP m n) (γ τ bl piBar θ₁ θ₂ ν Cg Cc : ℝ) :
    alphaBar P γ τ bl piBar θ₁ θ₂ ν Cg Cc ≤ 1 := by
  rw [alphaBar_def]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- When `0 < totalLipschitz P piBar`, `alphaBar` is at most half of `alphaHat`. -/
theorem alphaBar_le_half_alphaHat {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {γ τ bl β bu piBar θ₁ θ₂ ν Cg Cc : ℝ} (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ1 : τ < 1)
    (hbl0 : 0 < bl) (hbl : bl ≤ β) (hbu : β ≤ bu) (hπ : 0 ≤ piBar)
    (hL : 0 < totalLipschitz P piBar) (hθ₂ : 0 < θ₂) (hθ₁1 : θ₁ < 1) (hν1 : ν < 1)
    {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hCg : l2Norm (exactGrad P.f x) ≤ Cg) (hCc : l1Norm (P.c x) ≤ Cc)
    (hcrit1 : globalErrorBound P γ τ bl piBar Cg Cc / (1 - θ₁) ≤
      stationarityMeasure P bu piBar τ x)
    (hcrit2 : (2 * ν * globalModelError P γ bl piBar Cg Cc) / ((1 - ν) * (θ₁ - θ₂)) ≤
      stationarityMeasure P bu piBar τ x) :
    alphaBar P γ τ bl piBar θ₁ θ₂ ν Cg Cc ≤ alphaHat P γ τ β piBar θ₂ ν x / 2 := by
  have hCg0 : 0 ≤ Cg := (l2Norm_nonneg _).trans hCg
  have hCc0 : 0 ≤ Cc := (l1Norm_nonneg _).trans hCc
  have hE : 0 < globalErrorBound P γ τ bl piBar Cg Cc / (1 - θ₁) :=
    div_pos (globalErrorBound_pos hNoise hγ hεJ_lt hτ1 hbl0 hπ hCg0 hCc0) (sub_pos.mpr hθ₁1)
  have hψ0 : 0 < max (globalErrorBound P γ τ bl piBar Cg Cc / (1 - θ₁))
      ((2 * ν * globalModelError P γ bl piBar Cg Cc) / ((1 - ν) * (θ₁ - θ₂))) :=
    lt_of_lt_of_le hE (le_max_left _ _)
  have hle := alphaHatLowerBound_le_alphaHat hNoise hγ hεJ_lt hbl0 hbl hbu hL hθ₂ hν1 hσ hCg hCc
    hψ0 (max_le hcrit1 hcrit2)
  rw [alphaBar_def]
  simp only [hL, ↓reduceIte]
  exact (min_le_right _ _).trans (by linarith)

/-- **Uniform backtracking steplength lower bound**: outside the first two criticality thresholds,
every backtracking halving step satisfies `alphaBar ≤ α`. -/
theorem alphaBar_le_backtrackingStep {m n : ℕ} {P : NoisyNLP m n}
    (hLip : HasLipschitzSmoothness P) (hNoise : HasBoundedNoise P)
    {γ τ bl β bu piBar θ₁ θ₂ ν εR Cg Cc α : ℝ}
    (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hbl0 : 0 < bl) (hbl : bl ≤ β) (hbu : β ≤ bu)
    (hθ₂ : 0 < θ₂) (hθ : θ₂ < θ₁) (hθ₁1 : θ₁ < 1)
    (hν0 : 0 < ν) (hν1 : ν < 1) (hεR : 2 * meritError P piBar ≤ εR)
    {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hπ : (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x)) ≤ piBar)
    (hCg : l2Norm (exactGrad P.f x) ≤ Cg) (hCc : l1Norm (P.c x) ≤ Cc)
    (hcrit1 : globalErrorBound P γ τ bl piBar Cg Cc / (1 - θ₁) ≤
      stationarityMeasure P bu piBar τ x)
    (hcrit2 : (2 * ν * globalModelError P γ bl piBar Cg Cc) / ((1 - ν) * (θ₁ - θ₂)) <
      stationarityMeasure P bu piBar τ x)
    (hbt : IsBacktrackingStep P piBar ν εR x
      (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)) α) :
    alphaBar P γ τ bl piBar θ₁ θ₂ ν Cg Cc ≤ α := by
  have hβ0 : 0 < β := lt_of_lt_of_le hbl0 hbl
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
  have hπ0 : 0 ≤ piBar := (mul_nonneg (one_div_nonneg.mpr h1τ.le) (linfNorm_nonneg _)).trans hπ
  have h1θ₁ : 0 < 1 - θ₁ := sub_pos.mpr hθ₁1
  have hpw : pointwiseError P γ τ β piBar x / (1 - θ₁) ≤ stationarityMeasure P bu piBar τ x :=
    (div_le_div_of_nonneg_right
      (pointwiseError_le_globalErrorBound hNoise hγ hεJ_lt hbl0 hbl hπ0 hσ hCg hCc) h1θ₁.le).trans
      hcrit1
  have hfac : 0 < (1 - ν) * (θ₁ - θ₂) := mul_pos (sub_pos.mpr hν1) (sub_pos.mpr hθ)
  have hcrit22 : 2 * ν * globalModelError P γ bl piBar Cg Cc <
      (1 - ν) * (θ₁ - θ₂) * stationarityMeasure P bu piBar τ x := by
    have hmul := (div_lt_iff₀ hfac).mp hcrit2
    linarith
  have hcrit2' := critical2_of_critical22 hβ0 hbu hθ hν1 hcrit22
  by_cases hL : 0 < totalLipschitz P piBar
  · have hge := hbt.ge_of_forall_lt (α₀ := alphaHat P γ τ β piBar θ₂ ν x) fun t ht0 ht1 hlt ↦ by
      rw [relaxedArmijo_def]
      exact relaxedArmijo_of_lt_alphaHat hLip hNoise hbl0 hbl hbu hγ hεJ_lt hτ1 hθ₁1 hν0 hν1 hL
        hεR hσ hπ hCg hCc hpw hcrit2' ht0.le ht1 hlt
    have hhalf := alphaBar_le_half_alphaHat hNoise hγ hεJ_lt hτ1 hbl0 hbl hbu hπ0 hL hθ₂ hθ₁1 hν1
      hσ hCg hCc hcrit1 hcrit2.le
    exact (le_min (alphaBar_le_one P γ τ bl piBar θ₁ θ₂ ν Cg Cc) hhalf).trans hge
  · have hL0 : totalLipschitz P piBar = 0 :=
      le_antisymm (not_lt.mp hL) (totalLipschitz_nonneg hLip hπ0)
    have h1 : RelaxedArmijo P piBar ν εR x
        (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)) 1 := by
      rw [relaxedArmijo_def]
      have hquad : (totalLipschitz P piBar / 2) * (1 : ℝ) *
            ((1 / (γ - P.εJ)) ^ 2 * (l1Norm (P.c x) + P.εc) ^ 2 +
              (1 / β) ^ 2 * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
                l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) ^ 2) ≤
          (1 - ν) * θ₂ *
            ((1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
              piBar * τ * l1Norm (P.c x)) := by
        rw [hL0]
        have h1ν : 0 ≤ 1 - ν := (sub_pos.mpr hν1).le
        have hc0 : 0 ≤ l1Norm (P.c x) := l1Norm_nonneg _
        simp only [zero_div, zero_mul]
        positivity
      exact relaxedArmijo_of_quad_bound hLip hNoise hbl0 hbl hbu hγ hεJ_lt hτ1 hθ₁1 hν0.le hν1.le
        hεR hσ hπ hCg hCc hpw hcrit2'.le zero_le_one le_rfl hquad
    rw [alphaBar_def, hbt.eq_one_of_relaxedArmijo_one h1]
    simp only [hL, ↓reduceIte]
    exact le_rfl

end UniformStepBound

/-! ### 2. Stationarity Characterization, Critical Region $C_1$, and Level Set $C_2$ -/

section CriticalRegions

/-- **Exact KKT stationarity characterization**: for `0 < bu`, `0 < π`, `0 < τ`, and full-row-rank
exact Jacobian `0 < γ ≤ sigmaMin (exactJac P.c x)`, the non-stationarity measure
`stationarityMeasure P bu π τ x` vanishes if and only if `x` is a first-order stationary (KKT)
point of the equality-constrained problem (`∃ y, ∇f(x) + J(x)ᵀ y = 0` and `c(x) = 0`). -/
theorem stationarityMeasure_eq_zero_iff {m n : ℕ} {P : NoisyNLP m n}
    {bu π τ γ : ℝ} (hbu : 0 < bu) (hπ : 0 < π) (hτ : 0 < τ) (hγ : 0 < γ)
    {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x)) :
    stationarityMeasure P bu π τ x = 0 ↔
      (∃ y : Fin m → ℝ, exactGrad P.f x + (exactJac P.c x)ᵀ *ᵥ y = 0) ∧ P.c x = 0 := by
  let g := exactGrad P.f x
  let J := exactJac P.c x
  have hinj := injective_transpose_mulVec_of_sigmaMin_ge hγ hσ
  have h1 : 0 < 1 / bu := one_div_pos.mpr hbu
  have h2 : 0 < π * τ := mul_pos hπ hτ
  constructor
  · intro h0
    rw [stationarityMeasure_def] at h0
    have ht1 : 0 ≤ (1 / bu) * l2Norm (tangentialProj J *ᵥ g) ^ 2 := by positivity
    have ht2 : 0 ≤ π * τ * l1Norm (P.c x) := mul_nonneg h2.le (l1Norm_nonneg _)
    have hPg_sq : l2Norm (tangentialProj J *ᵥ g) ^ 2 = 0 := by
      have hm : (1 / bu) * l2Norm (tangentialProj J *ᵥ g) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hm).resolve_left h1.ne'
    have hc_norm : l1Norm (P.c x) = 0 := by
      have hm : π * τ * l1Norm (P.c x) = 0 := by linarith
      exact (mul_eq_zero.mp hm).resolve_left h2.ne'
    have hPg : tangentialProj J *ᵥ g = 0 :=
      (l2Norm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hPg_sq)
    refine ⟨⟨-leastSquaresMultiplier J g, ?_⟩, (l1Norm_eq_zero_iff _).mp hc_norm⟩
    have hdecomp : tangentialProj J *ᵥ g = g - Jᵀ *ᵥ leastSquaresMultiplier J g := by
      rw [tangentialProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, leastSquaresMultiplier_def]
    rw [Matrix.mulVec_neg, ← sub_eq_add_neg, ← hdecomp, hPg]
  · rintro ⟨⟨y, hy⟩, hc⟩
    have hg_eq : g = -(Jᵀ *ᵥ y) := eq_neg_of_add_eq_zero_left hy
    have hPg : tangentialProj J *ᵥ g = 0 := by
      rw [hg_eq, Matrix.mulVec_neg, Matrix.mulVec_mulVec, tangentialProj_mul_transpose_eq_zero hinj,
        Matrix.zero_mulVec, neg_zero]
    rw [stationarityMeasure_def, hPg, hc, l2Norm_zero, l1Norm_zero]
    ring

/-- Threshold value defining the critical region $C_1$:
$\max\{\mathcal{E}/(1-\theta_1),\; 2\nu\epsilon_\ell/((1-\nu)(\theta_1-\theta_2)),\;
(2\epsilon_R + 4\epsilon_\phi)/(\nu\bar\alpha\theta_2)\}$. -/
noncomputable def criticalThreshold {m n : ℕ} (P : NoisyNLP m n)
    (γ τ bl piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ) : ℝ :=
  max (max (globalErrorBound P γ τ bl piBar Cg Cc / (1 - θ₁))
      ((2 * ν * globalModelError P γ bl piBar Cg Cc) / ((1 - ν) * (θ₁ - θ₂))))
    ((2 * εR + 4 * meritError P piBar) / (ν * αBar * θ₂))

/-- Critical stationarity region $C_1$: the set of $x \in \mathbb{R}^n$ whose stationarity
measure $\psi_{\bar\pi}(x)$ does not exceed `criticalThreshold`. -/
def criticalRegion {m n : ℕ} (P : NoisyNLP m n)
    (γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ) : Set (Fin n → ℝ) :=
  {x | stationarityMeasure P bu piBar τ x ≤
    criticalThreshold P γ τ bl piBar θ₁ θ₂ ν εR αBar Cg Cc}

/-- Extended-real supremum $w = \sup\{\phi_{\bar\pi}(x) : x \in C_1\} \in \mathrm{EReal}$,
handling both finite $w$ and $w = +\infty$. -/
noncomputable def criticalMeritSup {m n : ℕ} (P : NoisyNLP m n)
    (γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ) : EReal :=
  ⨆ x ∈ criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc,
    (exactMerit P.f P.c piBar x : EReal)

/-- Critical level set $C_2 = \{x : \phi_{\bar\pi}(x) \le w + 2\epsilon_\phi + \epsilon_R\}$,
evaluated in `EReal` so $C_2 = \mathbb{R}^n$ when $w = +\infty$. -/
def criticalLevelSet {m n : ℕ} (P : NoisyNLP m n)
    (γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ) : Set (Fin n → ℝ) :=
  {x | (exactMerit P.f P.c piBar x : EReal) ≤
    criticalMeritSup P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc +
      ((2 * meritError P piBar + εR : ℝ) : EReal)}

theorem criticalThreshold_def {m n : ℕ} (P : NoisyNLP m n)
    (γ τ bl piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ) :
    criticalThreshold P γ τ bl piBar θ₁ θ₂ ν εR αBar Cg Cc =
      max (max (globalErrorBound P γ τ bl piBar Cg Cc / (1 - θ₁))
          ((2 * ν * globalModelError P γ bl piBar Cg Cc) / ((1 - ν) * (θ₁ - θ₂))))
        ((2 * εR + 4 * meritError P piBar) / (ν * αBar * θ₂)) := by
  rw [criticalThreshold]

theorem criticalRegion_def {m n : ℕ} (P : NoisyNLP m n)
    (γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ) :
    criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc =
      {x | stationarityMeasure P bu piBar τ x ≤
        criticalThreshold P γ τ bl piBar θ₁ θ₂ ν εR αBar Cg Cc} := by
  rw [criticalRegion]

@[simp, grind =] theorem mem_criticalRegion_iff {m n : ℕ} (P : NoisyNLP m n)
    (γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ) (x : Fin n → ℝ) :
    x ∈ criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc ↔
      stationarityMeasure P bu piBar τ x ≤
        criticalThreshold P γ τ bl piBar θ₁ θ₂ ν εR αBar Cg Cc := by
  rw [criticalRegion_def]; rfl

theorem criticalMeritSup_def {m n : ℕ} (P : NoisyNLP m n)
    (γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ) :
    criticalMeritSup P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc =
      ⨆ x ∈ criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc,
        (exactMerit P.f P.c piBar x : EReal) := by
  rw [criticalMeritSup]

theorem criticalLevelSet_def {m n : ℕ} (P : NoisyNLP m n)
    (γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ) :
    criticalLevelSet P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc =
      {x | (exactMerit P.f P.c piBar x : EReal) ≤
        criticalMeritSup P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc +
          ((2 * meritError P piBar + εR : ℝ) : EReal)} := by
  rw [criticalLevelSet]

@[simp, grind =] theorem mem_criticalLevelSet_iff {m n : ℕ} (P : NoisyNLP m n)
    (γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ) (x : Fin n → ℝ) :
    x ∈ criticalLevelSet P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc ↔
      (exactMerit P.f P.c piBar x : EReal) ≤
        criticalMeritSup P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc +
          ((2 * meritError P piBar + εR : ℝ) : EReal) := by
  rw [criticalLevelSet_def]; rfl

/-- Positivity of `criticalThreshold`. -/
theorem criticalThreshold_pos {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {γ τ bl piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ} (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ1 : τ < 1)
    (hbl : 0 < bl) (hπ : 0 ≤ piBar) (hθ₁1 : θ₁ < 1) (hCg : 0 ≤ Cg) (hCc : 0 ≤ Cc) :
    0 < criticalThreshold P γ τ bl piBar θ₁ θ₂ ν εR αBar Cg Cc := by
  rw [criticalThreshold_def]
  have hE : 0 < globalErrorBound P γ τ bl piBar Cg Cc / (1 - θ₁) :=
    div_pos (globalErrorBound_pos hNoise hγ hεJ_lt hτ1 hbl hπ hCg hCc) (sub_pos.mpr hθ₁1)
  exact lt_of_lt_of_le hE ((le_max_left _ _).trans (le_max_left _ _))

/-- Inclusion $C_1 \subseteq C_2$ whenever the relaxation margin $2\epsilon_\phi + \epsilon_R$ is
nonnegative. -/
theorem criticalRegion_subset_criticalLevelSet {m n : ℕ} {P : NoisyNLP m n}
    {γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ} (hmargin : 0 ≤ 2 * meritError P piBar + εR) :
    criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc ⊆
      criticalLevelSet P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc := by
  intro x hx
  rw [mem_criticalLevelSet_iff]
  have hle_w : (exactMerit P.f P.c piBar x : EReal) ≤
      criticalMeritSup P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc := by
    rw [criticalMeritSup_def]
    exact le_iSup₂_of_le x hx le_rfl
  have h0 : (0 : EReal) ≤ ((2 * meritError P piBar + εR : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr hmargin
  calc (exactMerit P.f P.c piBar x : EReal)
      ≤ criticalMeritSup P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc := hle_w
    _ = criticalMeritSup P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc + 0 := (add_zero _).symm
    _ ≤ criticalMeritSup P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc +
          ((2 * meritError P piBar + εR : ℝ) : EReal) := add_le_add le_rfl h0

/-- Real-valued identification of `criticalLevelSet` when $C_1$ is nonempty and $\phi_{\bar\pi}$ is
bounded above on $C_1$. -/
theorem mem_criticalLevelSet_iff_of_bddAbove {m n : ℕ} {P : NoisyNLP m n}
    {γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ}
    (hne : (criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc).Nonempty)
    (hbdd : BddAbove (exactMerit P.f P.c piBar ''
      criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc)) (x : Fin n → ℝ) :
    x ∈ criticalLevelSet P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc ↔
      exactMerit P.f P.c piBar x ≤
        sSup (exactMerit P.f P.c piBar ''
          criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc) +
          2 * meritError P piBar + εR := by
  let C₁ := criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc
  have hw_eq : criticalMeritSup P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc =
      ((sSup (exactMerit P.f P.c piBar '' C₁) : ℝ) : EReal) := by
    apply le_antisymm
    · rw [criticalMeritSup_def]
      exact iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨y, hy, rfl⟩)
    · cases hw : criticalMeritSup P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc with
      | top => exact le_top
      | bot =>
          exfalso
          obtain ⟨y, hy⟩ := hne
          have hle : (exactMerit P.f P.c piBar y : EReal) ≤ ⊥ := by
            rw [← hw, criticalMeritSup_def]
            exact le_iSup₂_of_le y hy le_rfl
          exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
      | coe r =>
          rw [EReal.coe_le_coe_iff]
          refine csSup_le (hne.image (exactMerit P.f P.c piBar)) ?_
          rintro _ ⟨y, hy, rfl⟩
          have hle : (exactMerit P.f P.c piBar y : EReal) ≤ (r : EReal) := by
            rw [← hw, criticalMeritSup_def]
            exact le_iSup₂_of_le y hy le_rfl
          exact EReal.coe_le_coe_iff.mp hle
  rw [mem_criticalLevelSet_iff, hw_eq, ← EReal.coe_add, EReal.coe_le_coe_iff, add_assoc]

/-- Non-membership in $C_1$ implies the strict first criticality inequality. -/
theorem globalErrorBound_div_lt_of_not_mem_criticalRegion {m n : ℕ} {P : NoisyNLP m n}
    {γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ} {x : Fin n → ℝ}
    (hx : x ∉ criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc) :
    globalErrorBound P γ τ bl piBar Cg Cc / (1 - θ₁) < stationarityMeasure P bu piBar τ x := by
  rw [mem_criticalRegion_iff, criticalThreshold_def, not_le] at hx
  exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hx

/-- Non-membership in $C_1$ implies the strict second criticality inequality. -/
theorem globalModelError_bound_lt_of_not_mem_criticalRegion {m n : ℕ} {P : NoisyNLP m n}
    {γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ} {x : Fin n → ℝ}
    (hx : x ∉ criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc) :
    (2 * ν * globalModelError P γ bl piBar Cg Cc) / ((1 - ν) * (θ₁ - θ₂)) <
      stationarityMeasure P bu piBar τ x := by
  rw [mem_criticalRegion_iff, criticalThreshold_def, not_le] at hx
  exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hx

/-- Non-membership in $C_1$ implies the strict third criticality inequality. -/
theorem critical3_lt_of_not_mem_criticalRegion {m n : ℕ} {P : NoisyNLP m n}
    {γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ} {x : Fin n → ℝ}
    (hx : x ∉ criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc) :
    (2 * εR + 4 * meritError P piBar) / (ν * αBar * θ₂) <
      stationarityMeasure P bu piBar τ x := by
  rw [mem_criticalRegion_iff, criticalThreshold_def, not_le] at hx
  exact lt_of_le_of_lt (le_max_right _ _) hx

end CriticalRegions

/-! ### 3. Exact Merit Decrease Outside $C_1$ (`\eqref{bikn}`) -/

section ExactMeritDecrease

/-- **Key algebraic bridge relating exact and noisy stationarity**: under the pointwise criticality
bound `(1 - θ₁) * S ≥ E(x, β, piBar)`, the squared SQP step satisfies
`θ₁ * S * ‖d‖₂² ≤ D * Stilde`. -/
theorem theta_mul_stationarity_mul_sqpStep_sq_le {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {β γ τ piBar θ₁ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hθ₁0 : 0 ≤ θ₁) {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hπ : (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x)) ≤ piBar)
    (hcrit : pointwiseError P γ τ β piBar x ≤
      (1 - θ₁) * ((1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
        piBar * τ * l1Norm (P.c x))) :
    let S := (1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
      piBar * τ * l1Norm (P.c x)
    let Stilde := (1 / β) * l2Norm (tangentialProj (P.JTilde x) *ᵥ P.gTilde x) ^ 2 +
      piBar * τ * l1Norm (P.cTilde x)
    let D := (1 / (γ - P.εJ)) ^ 2 * (l1Norm (P.c x) + P.εc) ^ 2 +
      (1 / β) ^ 2 * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
        l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) ^ 2
    θ₁ * S * l2Norm (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)) ^ 2 ≤ D * Stilde := by
  dsimp only
  let g := exactGrad P.f x
  let J := exactJac P.c x
  let a := l2Norm (tangentialProj J *ᵥ g)
  let b := l2Norm (tangentialProj (P.JTilde x) *ᵥ P.gTilde x)
  let c := l1Norm (P.c x)
  let ct := l1Norm (P.cTilde x)
  let r := P.εg + (1 - τ) * piBar * P.εJ
  let y1 := (1 / (γ - P.εJ)) * (c + P.εc)
  let y2 := (1 / β) * (a + l2Norm g * (1 / γ) * P.εJ + P.εg)
  let S := (1 / β) * a ^ 2 + piBar * τ * c
  let Stilde := (1 / β) * b ^ 2 + piBar * τ * ct
  let d := sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)
  have hinj := injective_transpose_mulVec_of_sigmaMin_ge hγ hσ
  have hinj' := injective_perturbed_transpose_mulVec hγ hεJ_lt hσ (hNoise.J_bound x)
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
  have hπ0 : 0 ≤ piBar := (mul_nonneg (one_div_nonneg.mpr h1τ.le) (linfNorm_nonneg _)).trans hπ
  have hδ : 0 < 1 / (γ - P.εJ) := one_div_pos.mpr (sub_pos.mpr hεJ_lt)
  have hεc := hNoise.εc_pos.le; have hεg := hNoise.εg_pos.le; have hεJ := hNoise.εJ_pos.le
  have ha0 : 0 ≤ a := l2Norm_nonneg _; have hb0 : 0 ≤ b := l2Norm_nonneg _
  have hc0 : 0 ≤ c := l1Norm_nonneg _; have hct0 : 0 ≤ ct := l1Norm_nonneg _
  have hg0 : 0 ≤ l2Norm g := l2Norm_nonneg _
  have hy10 : 0 ≤ y1 := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hS0 : 0 ≤ S := by positivity
  have ha_le_g : a ≤ l2Norm g := l2Norm_tangentialProj_mulVec_le hinj g
  have ha_le_y2 : a / β ≤ y2 := by
    have hnonneg : 0 ≤ l2Norm g * (1 / γ) * P.εJ + P.εg := by positivity
    dsimp only [y2]; rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith) hβ.le
  have hb_le_y2 : b / β ≤ y2 := by
    have htu := tangentialStep_l2Norm_le hNoise hβ hγ hεJ_lt hσ
    rw [tangentialStep_def, l2Norm_smul, abs_neg, abs_of_nonneg (one_div_nonneg.mpr hβ.le)] at htu
    simpa only [y2, b, a, g, J, one_div, inv_mul_eq_div] using htu
  have hd_sq : l2Norm d ^ 2 ≤ y1 ^ 2 + (b / β) ^ 2 := by
    have hv_sq : l2Norm (normalStep (P.JTilde x) (P.cTilde x)) ^ 2 ≤ y1 ^ 2 :=
      pow_le_pow_left₀ (l2Norm_nonneg _) (normalStep_l2Norm_le hNoise hγ hεJ_lt hσ) 2
    have hu_eq : l2Norm (tangentialStep β (P.JTilde x) (P.gTilde x)) = b / β := by
      rw [tangentialStep_def, l2Norm_smul, abs_neg, abs_of_nonneg (one_div_nonneg.mpr hβ.le),
        one_div, inv_mul_eq_div]
    rw [l2Norm_sqpStep_sq hinj', hu_eq]
    exact add_le_add hv_sq le_rfl
  have hlam_le : linfNorm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x)) ≤ (1 - τ) * piBar := by
    have h1 := mul_le_mul_of_nonneg_left hπ h1τ.le
    rwa [one_div, mul_inv_cancel_left₀ h1τ.ne'] at h1
  have ha_le_br : a ≤ b + r := by
    have hpert := l2Norm_tangentialProj_le_perturbed_add hγ hεJ hσ (hNoise.J_bound x)
      (hNoise.g_bound x) (mul_nonneg h1τ.le hπ0) hlam_le
    dsimp only [a, b, r, J, g]
    linarith
  have hc_sub_le : c - P.εc ≤ ct := by
    have hdiff : |c - ct| ≤ P.εc :=
      (abs_l1Norm_sub_le (P.c x) (P.cTilde x)).trans
        (by simpa only [← neg_sub (P.cTilde x), l1Norm_neg] using hNoise.c_bound x)
    linarith [(abs_le.mp hdiff).2]
  have hE_low : r * (a / β + y1) + piBar * τ * P.εc ≤ pointwiseError P γ τ β piBar x := by
    rw [pointwiseError_def]
    have h1 : (1 / β) * (P.εg * a) ≤
        (1 / β) * (l2Norm g ^ 2 * (1 / γ) * P.εJ + P.εg * l2Norm g) := by
      refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hβ.le)
      have hterm0 : 0 ≤ l2Norm g ^ 2 * (1 / γ) * P.εJ := by positivity
      have hga : P.εg * a ≤ P.εg * l2Norm g := mul_le_mul_of_nonneg_left ha_le_g hεg
      linarith only [hterm0, hga]
    have h2 : piBar * τ * P.εc ≤ piBar * ((2 - τ) * P.εc) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hτ1]) hεc) hπ0
    have h3 : (1 - τ) * piBar * P.εJ * (y1 + a / β) ≤
        piBar * (P.εJ * (y1 + (1 / β) * (a + l2Norm g * (1 / γ) * P.εJ + P.εg))) := by
      have hterm1 : (1 - τ) * (piBar * P.εJ) ≤ piBar * P.εJ := by
        have hle := mul_le_mul_of_nonneg_right (show 1 - τ ≤ 1 by linarith only [hτ0])
          (mul_nonneg hπ0 hεJ)
        linarith only [hle]
      have hterm2 : y1 + a / β ≤ y1 + (1 / β) * (a + l2Norm g * (1 / γ) * P.εJ + P.εg) := by
        have hnonneg : 0 ≤ l2Norm g * (1 / γ) * P.εJ + P.εg := by positivity
        rw [one_div, inv_mul_eq_div]
        have hdiv : a / β ≤ (a + l2Norm g * (1 / γ) * P.εJ + P.εg) / β :=
          div_le_div_of_nonneg_right (by linarith only [hnonneg]) hβ.le
        linarith only [hdiv]
      have hpos1 : 0 ≤ y1 + a / β := by positivity
      have hpos2 : 0 ≤ piBar * P.εJ := by positivity
      calc (1 - τ) * piBar * P.εJ * (y1 + a / β)
          = ((1 - τ) * (piBar * P.εJ)) * (y1 + a / β) := by ring
        _ ≤ (piBar * P.εJ) * (y1 + (1 / β) * (a + l2Norm g * (1 / γ) * P.εJ + P.εg)) :=
            mul_le_mul hterm1 hterm2 hpos1 hpos2
        _ = piBar * (P.εJ * (y1 + (1 / β) * (a + l2Norm g * (1 / γ) * P.εJ + P.εg))) := by ring
    have hsplit : r * (a / β + y1) =
        (1 / β) * (P.εg * a) + P.εg * y1 + (1 - τ) * piBar * P.εJ * (y1 + a / β) := by
      dsimp only [r]; ring
    linarith only [h1, h2, h3, hsplit]
  have hθS_le : θ₁ * S ≤ (1 / β) * a * b - r * y1 + piBar * τ * ct := by
    have ha_ab : a * (a - r) ≤ a * b := mul_le_mul_of_nonneg_left (by linarith only [ha_le_br]) ha0
    have h1 : (1 / β) * (a * (a - r)) ≤ (1 / β) * (a * b) :=
      mul_le_mul_of_nonneg_left ha_ab (one_div_nonneg.mpr hβ.le)
    have h2 : piBar * τ * (c - P.εc) ≤ piBar * τ * ct :=
      mul_le_mul_of_nonneg_left hc_sub_le (mul_nonneg hπ0 hτ0.le)
    have hid : S - (r * (a / β + y1) + piBar * τ * P.εc) =
        (1 / β) * (a * (a - r)) - r * y1 + piBar * τ * (c - P.εc) := by
      dsimp only [S]; ring
    have hcrit' : pointwiseError P γ τ β piBar x ≤ (1 - θ₁) * S := hcrit
    linarith only [hcrit', hE_low, h1, h2, hid]
  have hstep1 : θ₁ * S * l2Norm d ^ 2 ≤
      ((1 / β) * a * b - r * y1 + piBar * τ * ct) * (y1 ^ 2 + (b / β) ^ 2) :=
    mul_le_mul hθS_le hd_sq (sq_nonneg _) (mul_nonneg hθ₁0 hS0 |>.trans hθS_le)
  have hdiff :
      (y1 ^ 2 + y2 ^ 2) * Stilde -
        ((1 / β) * a * b - r * y1 + piBar * τ * ct) * (y1 ^ 2 + (b / β) ^ 2) =
      (y2 ^ 2 - (b / β) ^ 2) * (piBar * τ * ct) +
      ((1 / β) * b ^ 2) * (y2 ^ 2 - (a / β) * (b / β)) +
      y1 ^ 2 * (b / β) * (r - (a - b)) +
      r * y1 * ((y1 - b / (2 * β)) ^ 2 + (3 / 4 : ℝ) * (b / β) ^ 2) := by
    dsimp only [Stilde]
    have hβne : β ≠ 0 := hβ.ne'
    field_simp
    ring
  have ht1 : 0 ≤ (y2 ^ 2 - (b / β) ^ 2) * (piBar * τ * ct) := by
    have hsq : (b / β) ^ 2 ≤ y2 ^ 2 := pow_le_pow_left₀ (div_nonneg hb0 hβ.le) hb_le_y2 2
    exact mul_nonneg (sub_nonneg.mpr hsq) (by positivity)
  have ht2 : 0 ≤ ((1 / β) * b ^ 2) * (y2 ^ 2 - (a / β) * (b / β)) := by
    have hprod : (a / β) * (b / β) ≤ y2 ^ 2 := by
      rw [sq]
      exact mul_le_mul ha_le_y2 hb_le_y2 (div_nonneg hb0 hβ.le)
        ((div_nonneg ha0 hβ.le).trans ha_le_y2)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hprod)
  have ht3 : 0 ≤ y1 ^ 2 * (b / β) * (r - (a - b)) := by
    have hgap : 0 ≤ r - (a - b) := by linarith only [ha_le_br]
    positivity
  have ht4 : 0 ≤ r * y1 * ((y1 - b / (2 * β)) ^ 2 + (3 / 4 : ℝ) * (b / β) ^ 2) := by positivity
  have hD_eq : y1 ^ 2 + y2 ^ 2 =
      (1 / (γ - P.εJ)) ^ 2 * (c + P.εc) ^ 2 +
        (1 / β) ^ 2 * (a + l2Norm g * (1 / γ) * P.εJ + P.εg) ^ 2 := by
    dsimp only [y1, y2]; ring
  rw [← hD_eq]
  linarith only [hstep1, hdiff, ht1, ht2, ht3, ht4]

/-- **One-step exact merit decrease outside $C_1$**: valid for all `ν ∈ (0, 1)`,
`0 < θ₂ < θ₁ < 1`, and `0 ≤ totalLipschitz P piBar`. -/
theorem exactMerit_decrease_of_not_mem_criticalRegion {m n : ℕ} {P : NoisyNLP m n}
    (hLip : HasLipschitzSmoothness P) (hNoise : HasBoundedNoise P)
    {bl β bu γ τ piBar θ₁ θ₂ ν εR αBar Cg Cc α : ℝ}
    (hbl0 : 0 < bl) (hbl : bl ≤ β) (hbu : β ≤ bu) (hγ : 0 < γ) (hεJ_lt : P.εJ < γ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hθ₂ : 0 < θ₂) (hθ : θ₂ < θ₁) (hθ₁1 : θ₁ < 1)
    (hν0 : 0 < ν) (hν1 : ν < 1) (hαBar0 : 0 < αBar)
    {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hπ : (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x)) ≤ piBar)
    (hCg : l2Norm (exactGrad P.f x) ≤ Cg) (hCc : l1Norm (P.c x) ≤ Cc)
    (hx : x ∉ criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc)
    (hα_ge : αBar ≤ α) (hα1 : α ≤ 1)
    (hαBar_hat : 0 < totalLipschitz P piBar → αBar ≤ alphaHat P γ τ β piBar θ₂ ν x / 2)
    (harm : RelaxedArmijo P piBar ν εR x
      (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)) α) :
    let d := sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)
    exactMerit P.f P.c piBar (x + α • d) - exactMerit P.f P.c piBar x ≤
      -((ν * αBar * θ₂) / 2) * stationarityMeasure P bu piBar τ x := by
  dsimp only
  let d := sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)
  let S := (1 / β) * l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) ^ 2 +
    piBar * τ * l1Norm (P.c x)
  let Stilde := (1 / β) * l2Norm (tangentialProj (P.JTilde x) *ᵥ P.gTilde x) ^ 2 +
    piBar * τ * l1Norm (P.cTilde x)
  let D := (1 / (γ - P.εJ)) ^ 2 * (l1Norm (P.c x) + P.εc) ^ 2 +
    (1 / β) ^ 2 * (l2Norm (tangentialProj (exactJac P.c x) *ᵥ exactGrad P.f x) +
      l2Norm (exactGrad P.f x) * (1 / γ) * P.εJ + P.εg) ^ 2
  have hβ0 : 0 < β := lt_of_lt_of_le hbl0 hbl
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
  have hπ0 : 0 ≤ piBar := (mul_nonneg (one_div_nonneg.mpr h1τ.le) (linfNorm_nonneg _)).trans hπ
  have hθ₁0 : 0 < θ₁ := lt_trans hθ₂ hθ
  have h1θ₁ : 0 < 1 - θ₁ := sub_pos.mpr hθ₁1
  have hα0 : 0 < α := lt_of_lt_of_le hαBar0 hα_ge
  have hpsi_le_S : stationarityMeasure P bu piBar τ x ≤ S := by
    have hs := stationarityMeasure_le_beta_form P piBar τ hβ0 hbu x
    rwa [mul_comm τ piBar] at hs
  have hcrit1_g := globalErrorBound_div_lt_of_not_mem_criticalRegion hx
  have hpw : pointwiseError P γ τ β piBar x / (1 - θ₁) ≤ stationarityMeasure P bu piBar τ x :=
    (div_le_div_of_nonneg_right
      (pointwiseError_le_globalErrorBound hNoise hγ hεJ_lt hbl0 hbl hπ0 hσ hCg hCc) h1θ₁.le).trans
      hcrit1_g.le
  have hcrit1_S : pointwiseError P γ τ β piBar x ≤ (1 - θ₁) * S :=
    ((div_le_iff₀' h1θ₁).mp hpw).trans (mul_le_mul_of_nonneg_left hpsi_le_S h1θ₁.le)
  have hpsi_pos : 0 < stationarityMeasure P bu piBar τ x := by
    have hCg0 : 0 ≤ Cg := (l2Norm_nonneg _).trans hCg
    have hCc0 : 0 ≤ Cc := (l1Norm_nonneg _).trans hCc
    exact lt_trans (div_pos (globalErrorBound_pos hNoise hγ hεJ_lt hτ1 hbl0 hπ0 hCg0 hCc0) h1θ₁)
      hcrit1_g
  have hS_pos : 0 < S := lt_of_lt_of_le hpsi_pos hpsi_le_S
  by_cases hcase : (totalLipschitz P piBar / 2) * α * l2Norm d ^ 2 ≤ (θ₁ / 2) * S
  · have hdesc := exactMerit_descent_lemma_unit hLip hπ0 hα0.le hα1 x d
    rw [← totalLipschitz_def] at hdesc
    have hmod : exactModel P.f P.c piBar x d ≤ -θ₁ * S := by
      simpa only [S, mul_comm τ piBar] using
        exactModel_sqpStep_le_of_critical11 hNoise hβ0 hbu hγ hεJ_lt hτ1 hθ₁1 hσ hπ hpw
    have hstep1 : exactMerit P.f P.c piBar (x + α • d) - exactMerit P.f P.c piBar x ≤
        -(θ₁ / 2) * α * S := by
      have h1 : α * exactModel P.f P.c piBar x d ≤ -θ₁ * α * S := by
        have hm := mul_le_mul_of_nonneg_left hmod hα0.le
        linarith only [hm]
      have h2 : (1 / 2 : ℝ) * totalLipschitz P piBar * α ^ 2 * l2Norm d ^ 2 ≤
          (θ₁ / 2) * α * S := by
        have hm := mul_le_mul_of_nonneg_left hcase hα0.le
        linarith only [hm]
      linarith only [hdesc, h1, h2]
    have hcoeff : (ν * αBar * θ₂) / 2 ≤ (θ₁ / 2) * α := by
      have hνθ₂ : ν * θ₂ ≤ θ₁ :=
        (mul_le_mul_of_nonneg_right hν1.le hθ₂.le).trans (by linarith only [hθ])
      have hprod : (ν * θ₂) * αBar ≤ θ₁ * α :=
        mul_le_mul hνθ₂ hα_ge hαBar0.le hθ₁0.le
      linarith only [hprod]
    have hfinal : -((θ₁ / 2) * α) * S ≤
        -((ν * αBar * θ₂) / 2) * stationarityMeasure P bu piBar τ x := by
      have h1 : ((ν * αBar * θ₂) / 2) * stationarityMeasure P bu piBar τ x ≤
          ((θ₁ / 2) * α) * S :=
        mul_le_mul hcoeff hpsi_le_S hpsi_pos.le (by positivity)
      linarith only [h1]
    linarith only [hstep1, hfinal]
  · push Not at hcase
    have hL_nonneg : 0 ≤ totalLipschitz P piBar := totalLipschitz_nonneg hLip hπ0
    have hL_pos : 0 < totalLipschitz P piBar := by
      by_contra hL0
      have hLeq : totalLipschitz P piBar = 0 := le_antisymm (not_lt.mp hL0) hL_nonneg
      rw [hLeq] at hcase
      simp only [zero_div, zero_mul] at hcase
      linarith only [hcase, mul_pos (half_pos hθ₁0) hS_pos]
    have hd_sq_pos : 0 < l2Norm d ^ 2 := by
      by_contra hd0
      have hdeq : l2Norm d ^ 2 = 0 := le_antisymm (not_lt.mp hd0) (sq_nonneg _)
      rw [hdeq, mul_zero] at hcase
      linarith only [hcase, mul_pos (half_pos hθ₁0) hS_pos]
    have hD_pos : 0 < D := lt_of_lt_of_le hd_sq_pos (sqpStep_l2Norm_sq_le hNoise hβ0 hγ hεJ_lt hσ)
    have hbridge := theta_mul_stationarity_mul_sqpStep_sq_le hNoise hβ0 hγ hεJ_lt hτ0 hτ1 hθ₁0.le
      hσ hπ hcrit1_S
    have hLD_pos : 0 < totalLipschitz P piBar * D := mul_pos hL_pos hD_pos
    have hαLD_le : αBar * (totalLipschitz P piBar * D) ≤ (1 - ν) * θ₂ * S := by
      have hhalf := hαBar_hat hL_pos
      rw [alphaHat_def] at hhalf
      have hdenom_pos : 0 < (totalLipschitz P piBar / 2) * D := mul_pos (half_pos hL_pos) hD_pos
      have h1 : 2 * αBar ≤ ((1 - ν) * θ₂ * S) / ((totalLipschitz P piBar / 2) * D) := by
        linarith only [hhalf]
      have h2 := (le_div_iff₀ hdenom_pos).mp h1
      linarith only [h2]
    have hαLD_le' : αBar * (totalLipschitz P piBar * D) ≤ θ₂ * S := by
      have h1 : (1 - ν) * (θ₂ * S) ≤ 1 * (θ₂ * S) :=
        mul_le_mul_of_nonneg_right (by linarith only [hν0]) (mul_pos hθ₂ hS_pos).le
      linarith only [hαLD_le, h1]
    have hαStilde_LD : θ₁ ^ 2 * S ^ 2 ≤ α * Stilde * (totalLipschitz P piBar * D) := by
      have h1 : θ₁ * S < α * totalLipschitz P piBar * l2Norm d ^ 2 := by linarith only [hcase]
      have hStilde0 : 0 ≤ Stilde := by
        have hct0 : 0 ≤ l1Norm (P.cTilde x) := l1Norm_nonneg _
        positivity
      have h2 : θ₁ * S * (D * Stilde) ≤
          (α * totalLipschitz P piBar * l2Norm d ^ 2) * (D * Stilde) :=
        mul_le_mul_of_nonneg_right h1.le (mul_nonneg hD_pos.le hStilde0)
      have h3 : θ₁ ^ 2 * S ^ 2 * l2Norm d ^ 2 ≤ θ₁ * S * (D * Stilde) := by
        have hm := mul_le_mul_of_nonneg_left hbridge (mul_nonneg hθ₁0.le hS_pos.le)
        linarith only [hm]
      have h4 : (θ₁ ^ 2 * S ^ 2) * l2Norm d ^ 2 ≤
          (α * Stilde * (totalLipschitz P piBar * D)) * l2Norm d ^ 2 := by linarith only [h2, h3]
      exact le_of_mul_le_mul_right h4 hd_sq_pos
    have hαStilde_ge : αBar * θ₂ * S ≤ α * Stilde := by
      have h1 : αBar * θ₂ ^ 2 * S ^ 2 ≤ α * Stilde * (αBar * (totalLipschitz P piBar * D)) := by
        have hsq : θ₂ ^ 2 ≤ θ₁ ^ 2 := pow_le_pow_left₀ hθ₂.le hθ.le 2
        have h1a : αBar * (θ₂ ^ 2 * S ^ 2) ≤ αBar * (θ₁ ^ 2 * S ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg S)) hαBar0.le
        have h1b := mul_le_mul_of_nonneg_left hαStilde_LD hαBar0.le
        linarith only [h1a, h1b]
      have h2 : (αBar * θ₂ * S) * (αBar * (totalLipschitz P piBar * D)) ≤
          (αBar * θ₂ * S) * (θ₂ * S) :=
        mul_le_mul_of_nonneg_left hαLD_le' (by positivity)
      have h3 : (αBar * θ₂ * S) * (αBar * (totalLipschitz P piBar * D)) ≤
          (α * Stilde) * (αBar * (totalLipschitz P piBar * D)) := by linarith only [h1, h2]
      exact le_of_mul_le_mul_right h3 (mul_pos hαBar0 hLD_pos)
    have hinj' := injective_perturbed_transpose_mulVec hγ hεJ_lt hσ (hNoise.J_bound x)
    have hmod_noisy : noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) piBar d ≤ -Stilde :=
      noisyModel_sqpStep_le_neg_noisyStationarity (β := β) hinj' hτ1 (P.gTilde x) (P.cTilde x) hπ
    have hmerit := exactMerit_sub_le_noisyMerit_sub_add hNoise hπ0 (x + α • d) x
    rw [relaxedArmijo_def] at harm
    have hcrit3 := critical3_lt_of_not_mem_criticalRegion hx
    have hdenom3 : 0 < ν * αBar * θ₂ := by positivity
    have herr_lt : 2 * meritError P piBar + εR <
        ((ν * αBar * θ₂) / 2) * stationarityMeasure P bu piBar τ x := by
      have hmul := (div_lt_iff₀ hdenom3).mp hcrit3
      linarith only [hmul]
    have h1 : ν * α * noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) piBar d ≤
        -(ν * α * Stilde) := by
      have hm := mul_le_mul_of_nonneg_left hmod_noisy (mul_nonneg hν0.le hα0.le)
      linarith only [hm]
    have h2 : ν * αBar * θ₂ * stationarityMeasure P bu piBar τ x ≤ ν * α * Stilde := by
      have h2a : ν * (αBar * θ₂ * stationarityMeasure P bu piBar τ x) ≤ ν * (αBar * θ₂ * S) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpsi_le_S (by positivity)) hν0.le
      have h2b := mul_le_mul_of_nonneg_left hαStilde_ge hν0.le
      linarith only [h2a, h2b]
    linarith only [hmerit, harm, herr_lt, h1, h2]

/-- Direct noisy-to-exact model line-search decrease, valid whenever `1 / 3 ≤ ν < 1`. -/
theorem exactMerit_sub_le_paper_lsdecrease_of_third_le_nu {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {bl β bu γ τ piBar θ₁ θ₂ ν εR αBar Cg Cc α : ℝ}
    (hbl0 : 0 < bl) (hbl : bl ≤ β) (hbu : β ≤ bu) (hγ : 0 < γ) (hεJ_lt : P.εJ < γ)
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hθ₁0 : 0 ≤ θ₁) (hθ : θ₂ < θ₁) (hθ₁1 : θ₁ < 1)
    (hν_third : (1 / 3 : ℝ) ≤ ν) (hν1 : ν < 1) (hαBar0 : 0 < αBar)
    {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hπ : (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x)) ≤ piBar)
    (hCg : l2Norm (exactGrad P.f x) ≤ Cg) (hCc : l1Norm (P.c x) ≤ Cc)
    (hx : x ∉ criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc)
    (hα_ge : αBar ≤ α)
    (harm : RelaxedArmijo P piBar ν εR x
      (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)) α) :
    let d := sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)
    exactMerit P.f P.c piBar (x + α • d) - exactMerit P.f P.c piBar x ≤
      -ν * αBar * θ₂ * stationarityMeasure P bu piBar τ x + 2 * meritError P piBar + εR := by
  dsimp only
  let d := sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)
  have hβ0 : 0 < β := lt_of_lt_of_le hbl0 hbl
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
  have hπ0 : 0 ≤ piBar := (mul_nonneg (one_div_nonneg.mpr h1τ.le) (linfNorm_nonneg _)).trans hπ
  have h1θ₁ : 0 < 1 - θ₁ := sub_pos.mpr hθ₁1
  have hν0 : 0 < ν := by linarith
  have hinj' := injective_perturbed_transpose_mulVec hγ hεJ_lt hσ (hNoise.J_bound x)
  have hnoisy_nonpos : noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) piBar d ≤ 0 :=
    noisyModel_sqpStep_nonpos hβ0 hinj' hτ0 hτ1 (P.gTilde x) (P.cTilde x) hπ
  have hmerit := exactMerit_sub_le_noisyMerit_sub_add hNoise hπ0 (x + α • d) x
  rw [relaxedArmijo_def] at harm
  have hstep1 : exactMerit P.f P.c piBar (x + α • d) - exactMerit P.f P.c piBar x ≤
      ν * αBar * noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) piBar d +
        2 * meritError P piBar + εR := by
    have hα_mul : ν * α * noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) piBar d ≤
        ν * αBar * noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) piBar d := by
      have h1 := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hα_ge hν0.le) hnoisy_nonpos
      linarith
    linarith
  have hdiff := (abs_le.mp
    (abs_noisyModel_sub_exactModel_le hNoise hbl0 hbl hγ hεJ_lt hπ0 hσ hCg hCc)).2
  have hcrit1_g := globalErrorBound_div_lt_of_not_mem_criticalRegion hx
  have hpw : pointwiseError P γ τ β piBar x / (1 - θ₁) ≤ stationarityMeasure P bu piBar τ x :=
    (div_le_div_of_nonneg_right
      (pointwiseError_le_globalErrorBound hNoise hγ hεJ_lt hbl0 hbl hπ0 hσ hCg hCc) h1θ₁.le).trans
      hcrit1_g.le
  have hmod := exactModel_sqpStep_le_neg_mul_stationarityMeasure hNoise hβ0 hbu hγ hεJ_lt hτ1
    hθ₁0 hθ₁1 hσ hπ hpw
  have hcrit2_g := globalModelError_bound_lt_of_not_mem_criticalRegion hx
  have hfac : 0 < (1 - ν) * (θ₁ - θ₂) := mul_pos (sub_pos.mpr hν1) (sub_pos.mpr hθ)
  have hcrit2_mul : 2 * ν * globalModelError P γ bl piBar Cg Cc <
      (1 - ν) * (θ₁ - θ₂) * stationarityMeasure P bu piBar τ x := by
    have h1 := (div_lt_iff₀ hfac).mp hcrit2_g
    linarith
  have hCg0 : 0 ≤ Cg := (l2Norm_nonneg _).trans hCg
  have hCc0 : 0 ≤ Cc := (l1Norm_nonneg _).trans hCc
  have hεl0 : 0 ≤ globalModelError P γ bl piBar Cg Cc :=
    globalModelError_nonneg hNoise hγ hεJ_lt hbl0 hπ0 hCg0 hCc0
  have hεl_le : globalModelError P γ bl piBar Cg Cc ≤
      (θ₁ - θ₂) * stationarityMeasure P bu piBar τ x := by
    have h1 : (1 - ν) * globalModelError P γ bl piBar Cg Cc ≤
        2 * ν * globalModelError P γ bl piBar Cg Cc := by nlinarith
    have h2 : (1 - ν) * globalModelError P γ bl piBar Cg Cc ≤
        (1 - ν) * ((θ₁ - θ₂) * stationarityMeasure P bu piBar τ x) := by linarith
    exact le_of_mul_le_mul_left h2 (sub_pos.mpr hν1)
  have hcomb : noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) piBar d ≤
      -θ₂ * stationarityMeasure P bu piBar τ x := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (mul_nonneg hν0.le hαBar0.le)
  linarith

end ExactMeritDecrease

/-! ### 4. Level-Set Invariance and Main Global Convergence Theorem (Theorem 3.11) -/

section MainConvergence

/-- **Step from $C_1$ lands in $C_2$**: if `x ∈ C₁` and the relaxed Armijo condition holds with
`π ≥ (1 / (1 - τ)) * ‖λ̂‖_∞`, then `x + α • d ∈ C₂`. -/
theorem next_mem_criticalLevelSet_of_mem_criticalRegion {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {bl bu β γ τ piBar θ₁ θ₂ ν εR αBar Cg Cc α : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hν0 : 0 ≤ ν) (hα0 : 0 ≤ α) {x : Fin n → ℝ} (hσ : γ ≤ sigmaMin (exactJac P.c x))
    (hπ : (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x)) ≤ piBar)
    (hx : x ∈ criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc)
    (harm : RelaxedArmijo P piBar ν εR x
      (sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)) α) :
    x + α • sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x) ∈
      criticalLevelSet P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc := by
  let d := sqpStep β (P.JTilde x) (P.gTilde x) (P.cTilde x)
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
  have hπ0 : 0 ≤ piBar := (mul_nonneg (one_div_nonneg.mpr h1τ.le) (linfNorm_nonneg _)).trans hπ
  have hinj' := injective_perturbed_transpose_mulVec hγ hεJ_lt hσ (hNoise.J_bound x)
  have hnoisy_nonpos : noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) piBar d ≤ 0 :=
    noisyModel_sqpStep_nonpos hβ hinj' hτ0 hτ1 (P.gTilde x) (P.cTilde x) hπ
  have hmerit := exactMerit_sub_le_noisyMerit_sub_add hNoise hπ0 (x + α • d) x
  rw [relaxedArmijo_def] at harm
  have hstep : exactMerit P.f P.c piBar (x + α • d) ≤
      exactMerit P.f P.c piBar x + (2 * meritError P piBar + εR) := by
    have hmul : ν * α * noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) piBar d ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hν0 hα0) hnoisy_nonpos
    linarith
  rw [mem_criticalLevelSet_iff]
  have hle_w : (exactMerit P.f P.c piBar x : EReal) ≤
      criticalMeritSup P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc := by
    rw [criticalMeritSup_def]
    exact le_iSup₂_of_le x hx le_rfl
  calc (exactMerit P.f P.c piBar (x + α • d) : EReal)
      ≤ ((exactMerit P.f P.c piBar x + (2 * meritError P piBar + εR) : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr hstep
    _ = (exactMerit P.f P.c piBar x : EReal) + ((2 * meritError P piBar + εR : ℝ) : EReal) :=
          EReal.coe_add _ _
    _ ≤ criticalMeritSup P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc +
          ((2 * meritError P piBar + εR : ℝ) : EReal) := add_le_add hle_w le_rfl

/-- **Step from $C_2 \setminus C_1$ stays in $C_2$** whenever the exact merit does not increase. -/
theorem next_mem_criticalLevelSet_of_exactMerit_le {m n : ℕ} {P : NoisyNLP m n}
    {bl bu γ τ piBar θ₁ θ₂ ν εR αBar Cg Cc : ℝ} {x y : Fin n → ℝ}
    (hx : x ∈ criticalLevelSet P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc)
    (hdec : exactMerit P.f P.c piBar y ≤ exactMerit P.f P.c piBar x) :
    y ∈ criticalLevelSet P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc := by
  rw [mem_criticalLevelSet_iff] at hx ⊢
  exact (EReal.coe_le_coe_iff.mpr hdec).trans hx

/-- **Global convergence after penalty stabilization** (generalized relaxation `εR ≥ 2 * ε_φ`):
once the penalty parameter stabilizes at `piBar` for all `k ≥ k₀`, the iterates enter $C_1$ at
some `k₁ ≥ k₀`, remain in $C_2$ for all `k ≥ k₁`, and visit $C_1$ infinitely many times. -/
theorem global_convergence_of_stabilized_penalty {m n : ℕ} {P : NoisyNLP m n}
    (hLip : HasLipschitzSmoothness P) (hNoise : HasBoundedNoise P)
    {bl bu γ τ ν θ₁ θ₂ piBar εR Cg Cc : ℝ} {k₀ : ℕ}
    {x : ℕ → Fin n → ℝ} {β α : ℕ → ℝ}
    (hReg : HasTrajectoryRegularity P bl bu γ x β)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hθ₂ : 0 < θ₂) (hθ : θ₂ < θ₁) (hθ₁1 : θ₁ < 1)
    (hπ0 : 0 < piBar) (hεR : 2 * meritError P piBar ≤ εR)
    (hCg : ∀ k, k₀ ≤ k → l2Norm (exactGrad P.f (x k)) ≤ Cg)
    (hCc : ∀ k, k₀ ≤ k → l1Norm (P.c (x k)) ≤ Cc)
    (hmult : ∀ k, k₀ ≤ k →
      (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde (x k)) (P.gTilde (x k))) ≤ piBar)
    (hbt : ∀ k, k₀ ≤ k → IsBacktrackingStep P piBar ν εR (x k)
      (sqpStep (β k) (P.JTilde (x k)) (P.gTilde (x k)) (P.cTilde (x k))) (α k))
    (hsucc : ∀ k, k₀ ≤ k → x (k + 1) =
      x k + α k • sqpStep (β k) (P.JTilde (x k)) (P.gTilde (x k)) (P.cTilde (x k))) :
    let αBar := alphaBar P γ τ bl piBar θ₁ θ₂ ν Cg Cc
    let C₁ := criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc
    let C₂ := criticalLevelSet P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc
    (∀ k, k₀ ≤ k → x k ∉ C₁ → αBar ≤ α k) ∧
    ∃ k₁, k₀ ≤ k₁ ∧ x k₁ ∈ C₁ ∧ (∀ k, k₁ ≤ k → x k ∈ C₂) ∧ Set.Infinite {k | x k ∈ C₁} := by
  dsimp only
  let αBar := alphaBar P γ τ bl piBar θ₁ θ₂ ν Cg Cc
  let C₁ := criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc
  let C₂ := criticalLevelSet P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc
  have hCg0 : 0 ≤ Cg := (l2Norm_nonneg _).trans (hCg k₀ le_rfl)
  have hCc0 : 0 ≤ Cc := (l1Norm_nonneg _).trans (hCc k₀ le_rfl)
  have hαBar0 : 0 < αBar :=
    alphaBar_pos hNoise hReg.gamma_pos hReg.εJ_lt_gamma hτ1 hReg.bl_pos hπ0.le hθ₂ hθ₁1 hν1 hCg0
      hCc0
  have hlow : ∀ k, k₀ ≤ k → x k ∉ C₁ → αBar ≤ α k := fun k hk hx ↦
    alphaBar_le_backtrackingStep hLip hNoise hReg.gamma_pos hReg.εJ_lt_gamma hτ0.le hτ1
      hReg.bl_pos (hReg.bl_le_beta k) (hReg.beta_le_bu k) hθ₂ hθ hθ₁1 hν0 hν1 hεR
      (hReg.sigmaMin_ge k) (hmult k hk) (hCg k hk) (hCc k hk)
      (globalErrorBound_div_lt_of_not_mem_criticalRegion hx).le
      (globalModelError_bound_lt_of_not_mem_criticalRegion hx) (hbt k hk)
  have hdec : ∀ k, k₀ ≤ k → x k ∉ C₁ →
      exactMerit P.f P.c piBar (x (k + 1)) - exactMerit P.f P.c piBar (x k) ≤
        -((ν * αBar * θ₂) / 2) * stationarityMeasure P bu piBar τ (x k) := fun k hk hx ↦ by
    rw [hsucc k hk]
    exact exactMerit_decrease_of_not_mem_criticalRegion hLip hNoise hReg.bl_pos (hReg.bl_le_beta k)
      (hReg.beta_le_bu k) hReg.gamma_pos hReg.εJ_lt_gamma hτ0 hτ1 hθ₂ hθ hθ₁1 hν0 hν1 hαBar0
      (hReg.sigmaMin_ge k) (hmult k hk) (hCg k hk) (hCc k hk) hx (hlow k hk hx) (hbt k hk).le_one
      (fun hL ↦ alphaBar_le_half_alphaHat hNoise hReg.gamma_pos hReg.εJ_lt_gamma hτ1 hReg.bl_pos
        (hReg.bl_le_beta k) (hReg.beta_le_bu k) hπ0.le hL hθ₂ hθ₁1 hν1 (hReg.sigmaMin_ge k)
        (hCg k hk) (hCc k hk) (globalErrorBound_div_lt_of_not_mem_criticalRegion hx).le
        (globalModelError_bound_lt_of_not_mem_criticalRegion hx).le)
      (hbt k hk).relaxedArmijo
  have hrevisit : ∀ N : ℕ, ∃ k, N ≤ k ∧ x k ∈ C₁ := by
    intro N
    by_contra hnone
    push Not at hnone
    let N₀ := max N k₀
    let M := criticalThreshold P γ τ bl piBar θ₁ θ₂ ν εR αBar Cg Cc
    have hM0 : 0 < M :=
      criticalThreshold_pos hNoise hReg.gamma_pos hReg.εJ_lt_gamma hτ1 hReg.bl_pos hπ0.le hθ₁1
        hCg0 hCc0
    have hstep_pos : 0 < ((ν * αBar * θ₂) / 2) * M := by positivity
    have hdrop : ∀ t : ℕ,
        exactMerit P.f P.c piBar (x (N₀ + t)) ≤
          exactMerit P.f P.c piBar (x N₀) - (t : ℝ) * (((ν * αBar * θ₂) / 2) * M) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
          have hk_ge_N : N ≤ N₀ + t := (le_max_left N k₀).trans (Nat.le_add_right N₀ t)
          have hk_ge_k0 : k₀ ≤ N₀ + t := (le_max_right N k₀).trans (Nat.le_add_right N₀ t)
          have hx_out : x (N₀ + t) ∉ C₁ := hnone (N₀ + t) hk_ge_N
          have hpsi_gt : M < stationarityMeasure P bu piBar τ (x (N₀ + t)) := by
            simpa only [C₁, M, mem_criticalRegion_iff, not_le] using hx_out
          have hd := hdec (N₀ + t) hk_ge_k0 hx_out
          have hstep_le : exactMerit P.f P.c piBar (x (N₀ + t + 1)) -
              exactMerit P.f P.c piBar (x (N₀ + t)) ≤ -(((ν * αBar * θ₂) / 2) * M) := by
            have hm := mul_le_mul_of_nonneg_left hpsi_gt.le
              (by positivity : 0 ≤ (ν * αBar * θ₂) / 2)
            linarith
          have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := Nat.cast_succ t
          rw [← Nat.add_assoc, hcast]
          linarith
    obtain ⟨B, hB⟩ := hReg.bddBelow_exactMerit hπ0.le
    obtain ⟨t, ht⟩ := exists_nat_gt ((exactMerit P.f P.c piBar (x N₀) - B) /
      (((ν * αBar * θ₂) / 2) * M))
    have hlt : exactMerit P.f P.c piBar (x N₀) - B < (t : ℝ) * (((ν * αBar * θ₂) / 2) * M) :=
      (div_lt_iff₀ hstep_pos).mp ht
    have hmem : B ≤ exactMerit P.f P.c piBar (x (N₀ + t)) := hB ⟨N₀ + t, rfl⟩
    linarith [hdrop t]
  obtain ⟨k₁, hk₀k₁, hk₁_mem⟩ := hrevisit k₀
  have hmargin : 0 ≤ 2 * meritError P piBar + εR := by
    have hme := meritError_nonneg hNoise hπ0.le
    linarith
  have hstay : ∀ k, k₁ ≤ k → x k ∈ C₂ := by
    intro k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction t with
    | zero =>
        simpa only [Nat.add_zero] using criticalRegion_subset_criticalLevelSet hmargin hk₁_mem
    | succ t ih =>
        have hk_ge_k0 : k₀ ≤ k₁ + t := hk₀k₁.trans (Nat.le_add_right k₁ t)
        rw [← Nat.add_assoc]
        by_cases hx_in : x (k₁ + t) ∈ C₁
        · rw [hsucc (k₁ + t) hk_ge_k0]
          exact next_mem_criticalLevelSet_of_mem_criticalRegion hNoise
            (lt_of_lt_of_le hReg.bl_pos (hReg.bl_le_beta (k₁ + t)))
            hReg.gamma_pos hReg.εJ_lt_gamma hτ0.le hτ1 hν0.le (hbt (k₁ + t) hk_ge_k0).pos.le
            (hReg.sigmaMin_ge (k₁ + t)) (hmult (k₁ + t) hk_ge_k0) hx_in
            (hbt (k₁ + t) hk_ge_k0).relaxedArmijo
        · have hd := hdec (k₁ + t) hk_ge_k0 hx_in
          have hbu0 : 0 ≤ bu := (hReg.bl_pos.le.trans (hReg.bl_le_beta 0)).trans (hReg.beta_le_bu 0)
          have hpsi0 : 0 ≤ stationarityMeasure P bu piBar τ (x (k₁ + t)) :=
            stationarityMeasure_nonneg P hbu0 hπ0.le hτ0.le (x (k₁ + t))
          have hle : exactMerit P.f P.c piBar (x (k₁ + t + 1)) ≤
              exactMerit P.f P.c piBar (x (k₁ + t)) := by
            have hneg : -((ν * αBar * θ₂) / 2) *
                stationarityMeasure P bu piBar τ (x (k₁ + t)) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_pos hν0 hαBar0]) hpsi0
            linarith
          exact next_mem_criticalLevelSet_of_exactMerit_le (ih (Nat.le_add_right k₁ t)) hle
  refine ⟨hlow, k₁, hk₀k₁, hk₁_mem, hstay, Set.infinite_of_forall_exists_gt fun N ↦ ?_⟩
  obtain ⟨k, hk_ge, hk_mem⟩ := hrevisit (N + 1)
  exact ⟨k, hk_mem, Nat.lt_of_succ_le hk_ge⟩

/-- **Main Global Convergence Theorem**: under Lipschitz gradient smoothness, uniformly bounded
evaluation noise, and trajectory regularity, any sequence generated by the noise-tolerant SQP
iteration (`IsAlgorithmTrajectory`) has an eventually fixed penalty parameter $\bar\pi > 0$ and
finite trajectory bounds $C_g, C_c \ge 0$; moreover, for **every** pair of upper bounds
$C_g, C_c$ on $\{\|g(x_k)\|_2\}_{k \ge k_0}$ and $\{\|c(x_k)\|_1\}_{k \ge k_0}$ and the explicit
steplength lower bound
$\bar\alpha = \mathrm{alphaBar}(P, \gamma, \tau, b_l, \bar\pi, \theta_1, \theta_2, \nu, C_g, C_c)$,
the iterates satisfy $\bar\alpha \le \alpha_k$ outside $C_1$, enter $C_1$ at some $k_1 \ge k_0$,
remain in the critical level set $C_2$ for all $k \ge k_1$, and revisit $C_1$ infinitely many
times. -/
theorem noisySQP_global_convergence {m n : ℕ} {P : NoisyNLP m n}
    (hLip : HasLipschitzSmoothness P) (hNoise : HasBoundedNoise P)
    {πInit τ ν bl bu γ θ₁ θ₂ : ℝ} {x : ℕ → Fin n → ℝ} {β π α : ℕ → ℝ}
    (hAlg : IsAlgorithmTrajectory P πInit τ ν x β π α)
    (hReg : HasTrajectoryRegularity P bl bu γ x β)
    (hθ₂ : 0 < θ₂) (hθ : θ₂ < θ₁) (hθ₁1 : θ₁ < 1) :
    ∃ (k₀ : ℕ) (piBar : ℝ),
      0 < piBar ∧
      (∀ k, k₀ ≤ k → π k = piBar) ∧
      (∀ k, k₀ ≤ k →
        (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde (x k)) (P.gTilde (x k))) ≤
          piBar) ∧
      (∃ Cg, 0 ≤ Cg ∧ ∀ k, l2Norm (exactGrad P.f (x k)) ≤ Cg) ∧
      (∃ Cc, 0 ≤ Cc ∧ ∀ k, l1Norm (P.c (x k)) ≤ Cc) ∧
      ∀ Cg Cc : ℝ,
        (∀ k, k₀ ≤ k → l2Norm (exactGrad P.f (x k)) ≤ Cg) →
        (∀ k, k₀ ≤ k → l1Norm (P.c (x k)) ≤ Cc) →
        let αBar := alphaBar P γ τ bl piBar θ₁ θ₂ ν Cg Cc
        let εR := 2 * meritError P piBar
        let C₁ := criticalRegion P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc
        let C₂ := criticalLevelSet P γ τ bl bu piBar θ₁ θ₂ ν εR αBar Cg Cc
        0 < αBar ∧ αBar ≤ 1 ∧
        (∀ k, k₀ ≤ k → x k ∉ C₁ → αBar ≤ α k) ∧
        ∃ k₁, k₀ ≤ k₁ ∧ x k₁ ∈ C₁ ∧ (∀ k, k₁ ≤ k → x k ∈ C₂) ∧ Set.Infinite {k | x k ∈ C₁} := by
  obtain ⟨k₀, piBar, hπ0, hπ_eq, hmult⟩ :=
    hAlg.penaltySequence.exists_stabilizes hNoise hReg hAlg.tau_lt_one
  have hbt : ∀ k, k₀ ≤ k → IsBacktrackingStep P piBar ν (2 * meritError P piBar) (x k)
      (sqpStep (β k) (P.JTilde (x k)) (P.gTilde (x k)) (P.cTilde (x k))) (α k) := fun k hk ↦ by
    have hb := hAlg.backtrackingStep k
    rwa [hπ_eq k hk] at hb
  refine ⟨k₀, piBar, hπ0, hπ_eq, hmult, hReg.exists_g_l2_bound, hReg.exists_c_l1_bound,
    fun Cg Cc hCg hCc ↦ ?_⟩
  have hCg0 : 0 ≤ Cg := (l2Norm_nonneg _).trans (hCg k₀ le_rfl)
  have hCc0 : 0 ≤ Cc := (l1Norm_nonneg _).trans (hCc k₀ le_rfl)
  exact ⟨alphaBar_pos hNoise hReg.gamma_pos hReg.εJ_lt_gamma hAlg.tau_lt_one hReg.bl_pos hπ0.le
      hθ₂ hθ₁1 hAlg.nu_lt_one hCg0 hCc0,
    alphaBar_le_one P γ τ bl piBar θ₁ θ₂ ν Cg Cc,
    global_convergence_of_stabilized_penalty hLip hNoise hReg hAlg.tau_pos hAlg.tau_lt_one
      hAlg.nu_pos hAlg.nu_lt_one hθ₂ hθ hθ₁1 hπ0 le_rfl hCg hCc hmult hbt
      (fun k _ ↦ hAlg.iter_succ k)⟩

end MainConvergence

/-! ### 5. Intended-Domain Joint Non-Vacuity Witness for Theorem 3.11 -/

section NonVacuityWitness

/-- Concrete non-degenerate nonlinear equality-constrained problem on `Fin 2 → ℝ` (`1 = m < n = 2`)
with strictly convex quadratic objective `f(x) = (1/2)(x₀² + x₁²)`, genuinely nonlinear equality
constraint `c(x)₀ = x₀ + (1/4) sin(x₀)` (`Lc = ![1/4] > 0`), and noisy function/derivative oracles
all strictly distinct from their exact counterparts, witnessing joint satisfiability of all
hypotheses of `noisySQP_global_convergence`. -/
noncomputable def convergenceWitnessNLP : NoisyNLP 1 2 where
  f := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)
  c := fun x _ ↦ x 0 + (1 / 4 : ℝ) * Real.sin (x 0)
  fTilde := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) + (1 / 10 : ℝ) * Real.sin (x 0)
  cTilde := fun x _ ↦ x 0 + (1 / 10 : ℝ)
  gTilde := fun x ↦ ![x 0 + (1 / 10 : ℝ), x 1 - (1 / 10 : ℝ)]
  JTilde := fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  Lf := 1
  Lc := ![1 / 4]
  εf := 2
  εc := 1
  εg := 1 / 5
  εJ := 1 / 4

/-- Non-constant SQP iterate trajectory starting at the infeasible point `![1, 2]` and converging
geometrically to the noise-perturbed neighborhood point `![-1/10, 1/10]` near the true constrained
minimizer `![0, 0]`. -/
noncomputable def convergenceWitnessIter : ℕ → Fin 2 → ℝ
  | 0 => ![1, 2]
  | k + 1 => ![-1 / 10, 1 / 10 + (19 / 10 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)]

private lemma witness_hasFDerivAt_f (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (w.ofLp 0 * w.ofLp 0 + w.ofLp 1 * w.ofLp 1))
      ((1 / 2 : ℝ) •
        (((z.ofLp 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
            (z.ofLp 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
          ((z.ofLp 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
            (z.ofLp 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)))) z := by
  have h0 := (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := z)
  have h1 := (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := z)
  exact ((h0.mul h0).add (h1.mul h1)).const_mul (1 / 2 : ℝ)

private lemma witness_hasFDerivAt_c (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
        w.ofLp 0 + (1 / 4 : ℝ) * Real.sin (w.ofLp 0))
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (1 / 4 : ℝ) • Real.cos (z.ofLp 0) •
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z := by
  have h0 := (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := z)
  have hsin := (Real.hasDerivAt_sin (z.ofLp 0)).comp_hasFDerivAt z h0
  exact h0.add (hsin.const_mul (1 / 4 : ℝ))

private lemma witness_exactGrad (x : Fin 2 → ℝ) :
    exactGrad convergenceWitnessNLP.f x = ![x 0, x 1] := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ convergenceWitnessNLP.f w.ofLp) =
      fun w ↦ (1 / 2 : ℝ) * (w.ofLp 0 * w.ofLp 0 + w.ofLp 1 * w.ofLp 1) := by
    ext w; simp [convergenceWitnessNLP]; ring
  ext j
  rw [exactGrad_apply, hfun, (witness_hasFDerivAt_f (WithLp.toLp 2 x)).fderiv]
  fin_cases j <;> simp [EuclideanSpace.single] <;> ring

private lemma witness_exactJac (x : Fin 2 → ℝ) :
    exactJac convergenceWitnessNLP.c x =
      Matrix.of fun _ j ↦ if j = 0 then 1 + (1 / 4 : ℝ) * Real.cos (x 0) else 0 := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ convergenceWitnessNLP.c w.ofLp 0) =
      fun w ↦ w.ofLp 0 + (1 / 4 : ℝ) * Real.sin (w.ofLp 0) := rfl
  ext i j
  rw [Subsingleton.elim i 0, exactJac_apply, hfun, (witness_hasFDerivAt_c (WithLp.toLp 2 x)).fderiv]
  fin_cases j <;> simp [EuclideanSpace.single]

/-- `convergenceWitnessNLP` has a genuinely nonlinear equality constraint with positive curvature
constant `0 < Lc 0` and non-constant exact Jacobian. -/
theorem convergenceWitnessNLP_nonlinear_constraint :
    0 < convergenceWitnessNLP.Lc 0 ∧
      exactJac convergenceWitnessNLP.c 0 ≠ exactJac convergenceWitnessNLP.c ![Real.pi, 0] := by
  refine ⟨by norm_num [convergenceWitnessNLP], fun h ↦ ?_⟩
  rw [witness_exactJac, witness_exactJac] at h
  have h00 := congrArg (fun M ↦ M 0 0) h
  simp only [Matrix.of_apply, ↓reduceIte, Pi.zero_apply, Real.cos_zero, mul_one,
    Matrix.cons_val_zero, Real.cos_pi, mul_neg_one] at h00
  linarith

/-- All four noisy evaluation oracles of `convergenceWitnessNLP` are strictly distinct from the
corresponding exact functions and derivatives. -/
theorem convergenceWitnessNLP_oracles_ne_exact :
    convergenceWitnessNLP.fTilde ≠ convergenceWitnessNLP.f ∧
      convergenceWitnessNLP.cTilde ≠ convergenceWitnessNLP.c ∧
      convergenceWitnessNLP.gTilde ≠ exactGrad convergenceWitnessNLP.f ∧
      convergenceWitnessNLP.JTilde ≠ exactJac convergenceWitnessNLP.c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hval := congrFun h ![Real.pi / 2, 0]
    simp [convergenceWitnessNLP] at hval
  · have hval := congrFun (congrFun h 0) 0
    simp [convergenceWitnessNLP] at hval
  · have hval := congrFun (congrFun h 0) 0
    rw [witness_exactGrad] at hval
    simp [convergenceWitnessNLP] at hval
  · have h0 := congrFun h 0
    rw [witness_exactJac] at h0
    have hval := congrArg (fun M ↦ M 0 0) h0
    simp [convergenceWitnessNLP] at hval

private lemma witness_l2_fin2_sq (v : Fin 2 → ℝ) : l2Norm v ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [l2Norm_sq_eq_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, sq]

private lemma witness_first_row_opNorm12_le (a : ℝ) :
    opNorm12 (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then a else 0) ≤ |a| := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then a else 0
  rw [opNorm12_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg a) fun v ↦ ?_
  let T := (WithLp.linearEquiv 1 ℝ (Fin 1 → ℝ)).symm.toLinearMap.comp
    (A.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap)
  have hT : (T v).ofLp 0 = a * v.ofLp 0 := by
    change (A *ᵥ v.ofLp) 0 = a * v.ofLp 0
    simp [A, Matrix.mulVec, dotProduct]
  rw [LinearMap.coe_toContinuousLinearMap', PiLp.norm_eq_of_L1, Fin.sum_univ_one, Real.norm_eq_abs,
    hT, abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0)
    (abs_nonneg a)

private lemma witness_J_mul_JT :
    convergenceWitnessNLP.JTilde 0 * (convergenceWitnessNLP.JTilde 0)ᵀ = 1 := by
  ext i k
  rw [Subsingleton.elim i 0, Subsingleton.elim k 0, Matrix.mul_apply, Fin.sum_univ_two]
  simp [convergenceWitnessNLP]

private lemma witness_sqpStep (x : Fin 2 → ℝ) :
    sqpStep 2 (convergenceWitnessNLP.JTilde x) (convergenceWitnessNLP.gTilde x)
      (convergenceWitnessNLP.cTilde x) =
      ![-(x 0 + 1 / 10), -(1 / 2 : ℝ) * (x 1 - 1 / 10)] := by
  have hJ : convergenceWitnessNLP.JTilde x = convergenceWitnessNLP.JTilde 0 := rfl
  rw [sqpStep_def, normalStep_def, tangentialStep_def, rightInverse_def, tangentialProj_def,
    hJ, witness_J_mul_JT, inv_one, Matrix.mul_one]
  ext j
  fin_cases j <;>
    simp [convergenceWitnessNLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

private lemma witness_JTilde_mulVec (x v : Fin 2 → ℝ) :
    convergenceWitnessNLP.JTilde x *ᵥ v = fun _ ↦ v 0 := by
  ext i
  simp [convergenceWitnessNLP, Matrix.mulVec, dotProduct]

private lemma witness_lam (x : Fin 2 → ℝ) :
    leastSquaresMultiplier (convergenceWitnessNLP.JTilde x) (convergenceWitnessNLP.gTilde x) =
      ![x 0 + 1 / 10] := by
  have hJ : convergenceWitnessNLP.JTilde x = convergenceWitnessNLP.JTilde 0 := rfl
  rw [leastSquaresMultiplier_def, hJ, witness_J_mul_JT, inv_one, Matrix.one_mulVec]
  ext i
  rw [Subsingleton.elim i 0]
  simp [convergenceWitnessNLP, Matrix.mulVec, dotProduct]

private lemma witness_iter_zero_coord_le (k : ℕ) : |convergenceWitnessIter k 0| ≤ 1 := by
  cases k
  · simp [convergenceWitnessIter]
  · simp only [convergenceWitnessIter, Matrix.cons_val_zero]; norm_num

private lemma witness_iter_one_coord_le (k : ℕ) : |convergenceWitnessIter k 1| ≤ 2 := by
  cases k with
  | zero => simp [convergenceWitnessIter]
  | succ k =>
      simp only [convergenceWitnessIter, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hp0 : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have hp1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- **Joint intended-domain non-vacuity**: `convergenceWitnessNLP` and `convergenceWitnessIter`
jointly satisfy all hypotheses of `noisySQP_global_convergence` with nonlinear equality
constraint, strictly noisy evaluations across all four oracles, nontrivial penalty update
`1 → 22 / 5`, and geometric convergence to the noise-perturbed neighborhood. -/
theorem convergenceWitnessNLP_satisfies_mainth_hypotheses :
    HasLipschitzSmoothness convergenceWitnessNLP ∧
    HasBoundedNoise convergenceWitnessNLP ∧
    IsAlgorithmTrajectory convergenceWitnessNLP 1 (1 / 2) (1 / 2)
      convergenceWitnessIter (fun _ ↦ 2) (fun _ ↦ 22 / 5) (fun _ ↦ 1) ∧
    HasTrajectoryRegularity convergenceWitnessNLP 2 2 (3 / 4)
      convergenceWitnessIter (fun _ ↦ 2) := by
  have hLip : HasLipschitzSmoothness convergenceWitnessNLP := by
    rw [hasLipschitzSmoothness_def]
    refine ⟨zero_le_one, fun i ↦ ?_, fun x ↦ ?_, fun i x ↦ ?_, fun x y ↦ ?_, fun i x y ↦ ?_⟩
    · rw [Subsingleton.elim i 0]; norm_num [convergenceWitnessNLP]
    · have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ convergenceWitnessNLP.f w.ofLp) =
          fun w ↦ (1 / 2 : ℝ) * (w.ofLp 0 * w.ofLp 0 + w.ofLp 1 * w.ofLp 1) := by
        ext w; simp [convergenceWitnessNLP]; ring
      rw [hfun]; exact (witness_hasFDerivAt_f (WithLp.toLp 2 x)).differentiableAt
    · rw [Subsingleton.elim i 0]
      exact (witness_hasFDerivAt_c (WithLp.toLp 2 x)).differentiableAt
    · rw [witness_exactGrad, witness_exactGrad]
      have hsq : l2Norm (![x 0, x 1] - ![y 0, y 1]) ^ 2 ≤
          (convergenceWitnessNLP.Lf * l2Norm (x - y)) ^ 2 := by
        rw [witness_l2_fin2_sq, mul_pow, witness_l2_fin2_sq]
        simp [convergenceWitnessNLP]
      exact (sq_le_sq₀ (l2Norm_nonneg _) (mul_nonneg zero_le_one (l2Norm_nonneg _))).mp hsq
    · rw [Subsingleton.elim i 0]
      have hg : ∀ z, exactGrad (fun w ↦ convergenceWitnessNLP.c w 0) z =
          ![1 + (1 / 4 : ℝ) * Real.cos (z 0), 0] := fun z ↦ by
        rw [← exactJac_row, witness_exactJac]
        ext j; fin_cases j <;> simp
      rw [hg x, hg y]
      have hcos : |Real.cos (x 0) - Real.cos (y 0)| ≤ |x 0 - y 0| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0)
      have hcos_sq : (Real.cos (x 0) - Real.cos (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
        rw [← sq_abs (Real.cos (x 0) - Real.cos (y 0)), ← sq_abs (x 0 - y 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
      have hsq : l2Norm (![1 + (1 / 4 : ℝ) * Real.cos (x 0), 0] -
            ![1 + (1 / 4 : ℝ) * Real.cos (y 0), 0]) ^ 2 ≤
          (convergenceWitnessNLP.Lc 0 * l2Norm (x - y)) ^ 2 := by
        rw [witness_l2_fin2_sq, mul_pow, witness_l2_fin2_sq]
        simp only [convergenceWitnessNLP, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        have hdiff : (1 + (1 / 4 : ℝ) * Real.cos (x 0) - (1 + (1 / 4 : ℝ) * Real.cos (y 0))) ^ 2 =
            (1 / 4 : ℝ) ^ 2 * (Real.cos (x 0) - Real.cos (y 0)) ^ 2 := by ring
        rw [hdiff]
        nlinarith [sq_nonneg (x 1 - y 1)]
      exact (sq_le_sq₀ (l2Norm_nonneg _)
        (mul_nonneg (by norm_num [convergenceWitnessNLP]) (l2Norm_nonneg _))).mp hsq
  have hNoise : HasBoundedNoise convergenceWitnessNLP := by
    rw [hasBoundedNoise_def]
    refine ⟨by norm_num [convergenceWitnessNLP], by norm_num [convergenceWitnessNLP],
      by norm_num [convergenceWitnessNLP], by norm_num [convergenceWitnessNLP],
      fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · have hsub : convergenceWitnessNLP.fTilde x - convergenceWitnessNLP.f x =
          (1 / 10 : ℝ) * Real.sin (x 0) := by simp [convergenceWitnessNLP]
      rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      have hs := Real.abs_sin_le_one (x 0)
      simp only [convergenceWitnessNLP]; linarith
    · rw [l1Norm_def, Fin.sum_univ_one]
      have hsub : (convergenceWitnessNLP.cTilde x - convergenceWitnessNLP.c x) 0 =
          (1 / 10 : ℝ) - (1 / 4 : ℝ) * Real.sin (x 0) := by
        dsimp only [convergenceWitnessNLP, Pi.sub_apply]; ring
      rw [hsub]
      have hs := abs_le.mp (Real.abs_sin_le_one (x 0))
      have habs : |(1 / 10 : ℝ) - (1 / 4 : ℝ) * Real.sin (x 0)| ≤ 7 / 20 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      exact habs.trans (by norm_num [convergenceWitnessNLP])
    · rw [witness_exactGrad]
      have hsq : l2Norm (convergenceWitnessNLP.gTilde x - ![x 0, x 1]) ^ 2 ≤
          convergenceWitnessNLP.εg ^ 2 := by
        rw [witness_l2_fin2_sq]
        simp [convergenceWitnessNLP]
        norm_num
      exact (sq_le_sq₀ (l2Norm_nonneg _) (by norm_num [convergenceWitnessNLP])).mp hsq
    · rw [witness_exactJac]
      have hmat : convergenceWitnessNLP.JTilde x -
          (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
            if j = 0 then 1 + (1 / 4 : ℝ) * Real.cos (x 0) else 0) =
          Matrix.of fun _ j ↦ if j = 0 then -((1 / 4 : ℝ) * Real.cos (x 0)) else 0 := by
        ext i j; fin_cases j <;> simp [convergenceWitnessNLP]
      rw [hmat]
      refine (witness_first_row_opNorm12_le _).trans ?_
      rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have hc := Real.abs_cos_le_one (x 0)
      simp only [convergenceWitnessNLP]; linarith
  have hPen : IsPenaltySequence convergenceWitnessNLP (1 / 2) 1 convergenceWitnessIter
      (fun _ ↦ 22 / 5) := by
    rw [isPenaltySequence_def]
    refine ⟨zero_lt_one, ?_, fun k ↦ ?_⟩
    · rw [witness_lam, penaltyUpdate_def]
      have hlinf : linfNorm (![convergenceWitnessIter 0 0 + 1 / 10] : Fin 1 → ℝ) = 11 / 10 := by
        rw [linfNorm_def, Pi.norm_def]
        simp only [convergenceWitnessIter, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sup_singleton, Matrix.cons_val_zero,
          Real.nnNorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1 / 10), NNReal.coe_mk]
        norm_num
      rw [hlinf]; norm_num
    · rw [witness_lam, penaltyUpdate_def]
      have hc0 : convergenceWitnessIter (k + 1) 0 + 1 / 10 = 0 := by
        dsimp only [convergenceWitnessIter, Matrix.cons_val_zero]; norm_num
      have hvec : (![convergenceWitnessIter (k + 1) 0 + 1 / 10] : Fin 1 → ℝ) = 0 := by
        ext i; rw [Subsingleton.elim i 0, Matrix.cons_val_zero, Pi.zero_apply]; exact hc0
      rw [hvec, linfNorm_zero]; norm_num
  have hAlg : IsAlgorithmTrajectory convergenceWitnessNLP 1 (1 / 2) (1 / 2)
      convergenceWitnessIter (fun _ ↦ 2) (fun _ ↦ 22 / 5) (fun _ ↦ 1) := by
    rw [isAlgorithmTrajectory_def]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hPen, fun _ ↦ zero_lt_two,
      fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [isBacktrackingStep_def]
      refine ⟨0, by simp, ?_, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
      rw [relaxedArmijo_def, witness_sqpStep, noisyMerit_def, noisyMerit_def, noisyModel_def,
        meritError_def, witness_JTilde_mulVec, l1Norm_def, l1Norm_def, l1Norm_def]
      have hx0 := abs_le.mp (witness_iter_zero_coord_le k)
      have hx1 := abs_le.mp (witness_iter_one_coord_le k)
      have hs1 := abs_le.mp (Real.abs_sin_le_one (-1 / 10 : ℝ))
      have hs2 := abs_le.mp (Real.abs_sin_le_one (convergenceWitnessIter k 0))
      simp only [convergenceWitnessNLP, Fin.sum_univ_one, dotProduct, Fin.sum_univ_two,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, add_neg_cancel, abs_zero, mul_zero]
      have hnext0 : convergenceWitnessIter k 0 + -(convergenceWitnessIter k 0 + 1 / 10) =
          -1 / 10 := by ring
      have hcnext : convergenceWitnessIter k 0 + -(convergenceWitnessIter k 0 + 1 / 10) +
          1 / 10 = 0 := by ring
      rw [hcnext, hnext0, abs_zero]
      nlinarith [sq_nonneg (convergenceWitnessIter k 0), sq_nonneg (convergenceWitnessIter k 1),
        abs_nonneg (convergenceWitnessIter k 0 + 1 / 10)]
    · rw [witness_sqpStep]
      cases k with
      | zero =>
          ext j
          fin_cases j <;> simp only [convergenceWitnessIter, Pi.add_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] <;> norm_num
      | succ k =>
          ext j
          fin_cases j
          · simp only [convergenceWitnessIter, Pi.add_apply, Matrix.cons_val_zero, Pi.smul_apply,
              smul_eq_mul]
            norm_num
          · simp [convergenceWitnessIter, pow_succ]
            ring
  have hReg : HasTrajectoryRegularity convergenceWitnessNLP 2 2 (3 / 4)
      convergenceWitnessIter (fun _ ↦ 2) := by
    rw [hasTrajectoryRegularity_def]
    refine ⟨zero_lt_two, fun _ ↦ ⟨le_rfl, le_rfl⟩, by norm_num,
      by norm_num [convergenceWitnessNLP], fun k ↦ ?_, ⟨3, fun k ↦ ?_⟩, ⟨2, fun k ↦ ?_⟩,
      ⟨3, fun k ↦ ?_⟩, ⟨5 / 4, fun k ↦ ?_⟩⟩
    · rw [witness_exactJac]
      refine sigmaMin_ge_of_forall_l2Norm_transpose_ge Nat.one_pos (by norm_num) fun u ↦ ?_
      have hu1 : l2Norm u = |u 0| := by
        have hsq : l2Norm u ^ 2 = |u 0| ^ 2 := by
          rw [l2Norm_sq_eq_dotProduct]; simp [dotProduct, sq]
        exact (sq_eq_sq₀ (l2Norm_nonneg u) (abs_nonneg _)).mp hsq
      let a := 1 + (1 / 4 : ℝ) * Real.cos (convergenceWitnessIter k 0)
      have ha_ge : (3 / 4 : ℝ) ≤ a := by
        have hc := (abs_le.mp (Real.abs_cos_le_one (convergenceWitnessIter k 0))).1
        dsimp only [a]; linarith
      have htr : l2Norm ((Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
          if j = 0 then a else 0)ᵀ *ᵥ u) = a * |u 0| := by
        have hsq : l2Norm ((Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
            if j = 0 then a else 0)ᵀ *ᵥ u) ^ 2 = (a * |u 0|) ^ 2 := by
          rw [witness_l2_fin2_sq]
          simp [Matrix.mulVec, dotProduct, mul_pow, sq_abs]
        exact (sq_eq_sq₀ (l2Norm_nonneg _) (mul_nonneg (by linarith) (abs_nonneg _))).mp hsq
      rw [hu1, htr]
      exact mul_le_mul_of_nonneg_right ha_ge (abs_nonneg _)
    · have h0 := witness_iter_zero_coord_le k
      have h1 := witness_iter_one_coord_le k
      have h0sq : convergenceWitnessIter k 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp h0]
      have h1sq : convergenceWitnessIter k 1 ^ 2 ≤ 4 := by nlinarith [abs_le.mp h1]
      dsimp only [convergenceWitnessNLP]
      rw [abs_of_nonneg (by positivity)]
      linarith
    · have h0 := abs_le.mp (witness_iter_zero_coord_le k)
      have hs := abs_le.mp (Real.abs_sin_le_one (convergenceWitnessIter k 0))
      have hsq : l2Norm (convergenceWitnessNLP.c (convergenceWitnessIter k)) ^ 2 ≤ 2 ^ 2 := by
        rw [l2Norm_sq_eq_dotProduct]
        simp only [convergenceWitnessNLP, dotProduct, Fin.sum_univ_one]
        nlinarith
      exact (sq_le_sq₀ (l2Norm_nonneg _) zero_le_two).mp hsq
    · rw [witness_exactGrad]
      have hsq : l2Norm ![convergenceWitnessIter k 0, convergenceWitnessIter k 1] ^ 2 ≤ 3 ^ 2 := by
        rw [witness_l2_fin2_sq]
        have h0 := witness_iter_zero_coord_le k
        have h1 := witness_iter_one_coord_le k
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [abs_le.mp h0, abs_le.mp h1]
      exact (sq_le_sq₀ (l2Norm_nonneg _) (by norm_num)).mp hsq
    · rw [witness_exactJac]
      refine (l2_opNorm_le_opNorm12 _).trans ((witness_first_row_opNorm12_le _).trans ?_)
      have hc := abs_le.mp (Real.abs_cos_le_one (convergenceWitnessIter k 0))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨hLip, hNoise, hAlg, hReg⟩

end NonVacuityWitness

end Papers.arxiv_2110_04355
