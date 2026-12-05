module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Hoi-To Wai, "State Dependent
   Performative Prediction with Stochastic Approximation", arXiv:2110.00800,
   https://arxiv.org/abs/2110.00800. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2110_00800.Defs
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Gaussian Mean Estimation under Autoregressive Performative Feedback

Complete formalization of the Gaussian mean estimation performative prediction example and its
autoregressive (`AR(1)`) controlled Markov chain analysis from Section 5 and Appendix A.1 of
Qiang Li and Hoi-To Wai, *"State Dependent Performative Prediction with
Stochastic Approximation"* (`arXiv:2110.00800v1`):

1. **Gaussian performative problem**:
   - Quadratic sample loss `gaussLoss θ z = (z - θ) ^ 2 / 2` and sample gradient
     `gaussGrad θ z = θ - z` satisfying `1`-strong convexity (`isStronglyConvexLoss_gaussLoss`)
     and `1`-joint gradient Lipschitzness (`isJointLipschitzGrad_gaussGrad`).
   - Shifted Gaussian distribution `gaussDist z_bar ε v θ = gaussianReal (z_bar + ε * θ) v`,
     exact closed-form `decoupledRisk`, `performativeRisk`, and `decoupledGrad`, unique
     performative stable point `gaussStablePoint z_bar ε = z_bar / (1 - ε)` for `ε ≠ 1`, and
     `|ε|`-sensitivity (`isEpsilonSensitive_gaussDist_abs`, `isEpsilonSensitive_gaussDist`).
2. **Autoregressive controlled Markov chain**:
   - Controlled Markov kernel `gaussARKernel z_bar ε ρ v` transitioning `(θ, z)` to
     `gaussianReal ((1 - ρ) * z + ρ * (z_bar + ε * θ)) (⟨ρ ^ 2, _⟩ * v)`, one-step SA recursion
     `saStep_gaussGrad`, and canonical Ionescu–Tulcea path-space realization
     `exists_gaussAR_isControlledMarkovSA`.
   - Exact `n`-step transition law `sliceKernel_gaussARKernel_pow_apply`, stationary Gaussian
     distribution `gaussStatDist` with variance `(ρ / (2 - ρ)) * v`, stationarity
     (`invariant_gaussStatDist`), weak and `1`-Wasserstein asymptotic convergence as `n → ∞`,
     non-coincidence `gaussStatDist ≠ gaussDist` when `0 < ρ < 1` and `v ≠ 0`, reduction to
     `gaussDist` at `ρ = 1`, strict variance reduction, asymptotic gradient unbiasedness, and
     explicit centered Poisson equation solution `gaussPoissonSol` satisfying `IsPoissonSolution`
     and `IsSmoothPoissonKernel`.

All results rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_00800.gaussLoss`, `Papers.arxiv_2110_00800.gaussGrad`,
  `Papers.arxiv_2110_00800.gaussDist`, `Papers.arxiv_2110_00800.gaussStablePoint`,
  `Papers.arxiv_2110_00800.isStronglyConvexLoss_gaussLoss`,
  `Papers.arxiv_2110_00800.isJointLipschitzGrad_gaussGrad`,
  `Papers.arxiv_2110_00800.decoupledRisk_gaussDist`,
  `Papers.arxiv_2110_00800.decoupledGrad_gaussDist`,
  `Papers.arxiv_2110_00800.isPerformativeStable_gaussDist_iff`,
  `Papers.arxiv_2110_00800.isEpsilonSensitive_gaussDist_abs`,
  `Papers.arxiv_2110_00800.isEpsilonSensitive_gaussDist`.
- `Papers.arxiv_2110_00800.gaussARKernel`, `Papers.arxiv_2110_00800.saStep_gaussGrad`,
  `Papers.arxiv_2110_00800.exists_gaussAR_isControlledMarkovSA`,
  `Papers.arxiv_2110_00800.sliceKernel_gaussARKernel_pow_apply`,
  `Papers.arxiv_2110_00800.gaussStatDist`,
  `Papers.arxiv_2110_00800.comp_gaussStatDist`,
  `Papers.arxiv_2110_00800.tendsto_sliceKernel_gaussARKernel_pow_toProbabilityMeasure`,
  `Papers.arxiv_2110_00800.tendsto_wassersteinEDist_sliceKernel_gaussARKernel_pow`,
  `Papers.arxiv_2110_00800.gaussStatDist_ne_gaussDist`,
  `Papers.arxiv_2110_00800.gaussStatDist_one_eq_gaussDist`,
  `Papers.arxiv_2110_00800.variance_gaussStatDist_lt_variance_gaussDist`,
  `Papers.arxiv_2110_00800.integral_gaussGrad_gaussStatDist`,
  `Papers.arxiv_2110_00800.gaussPoissonSol`,
  `Papers.arxiv_2110_00800.isPoissonSolution_gaussPoissonSol`,
  `Papers.arxiv_2110_00800.isSmoothPoissonKernel_gaussPoissonSol`.

## Source correspondence

- `main.tex`:
  - Lines 583–588, 648–656: `gaussLoss`, `gaussGrad`,
    `gaussDist`, `gaussStablePoint`, `isStronglyConvexLoss_gaussLoss`,
    `isJointLipschitzGrad_gaussGrad`, `decoupledRisk_gaussDist`, `decoupledGrad_gaussDist`,
    `isPerformativeStable_gaussDist_iff`, `isEpsilonSensitive_gaussDist_abs`,
    `saStep_gaussGrad`.
  - Lines 657–674: `gaussARKernel`,
    `exists_gaussAR_isControlledMarkovSA`, `sliceKernel_gaussARKernel_pow_apply`,
    `gaussStatDist`, `comp_gaussStatDist`,
    `tendsto_sliceKernel_gaussARKernel_pow_toProbabilityMeasure`,
    `tendsto_wassersteinEDist_sliceKernel_gaussARKernel_pow`, `gaussStatDist_ne_gaussDist`,
    `gaussStatDist_one_eq_gaussDist`, `variance_gaussStatDist_lt_variance_gaussDist`,
    `integral_gaussGrad_gaussStatDist`, `gaussPoissonSol`,
    `isPoissonSolution_gaussPoissonSol`, `isSmoothPoissonKernel_gaussPoissonSol`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00800

open Filter MeasureTheory ProbabilityTheory Performative Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Quadratic Gaussian Performative Prediction Problem -/

/-- Quadratic mean-estimation sample loss `(z - θ) ^ 2 / 2`. -/
def gaussLoss (θ z : ℝ) : ℝ := (z - θ) ^ 2 / 2

theorem gaussLoss_def : gaussLoss = fun θ z ↦ (z - θ) ^ 2 / 2 := by rfl

@[simp, grind =]
theorem gaussLoss_apply (θ z : ℝ) : gaussLoss θ z = (z - θ) ^ 2 / 2 := by rfl

/-- Sample parameter gradient `θ - z` of `gaussLoss`. -/
def gaussGrad (θ z : ℝ) : ℝ := θ - z

theorem gaussGrad_def : gaussGrad = fun θ z ↦ θ - z := by rfl

@[simp, grind =]
theorem gaussGrad_apply (θ z : ℝ) : gaussGrad θ z = θ - z := by rfl

/-- Explicit stochastic approximation step `θ - γ * (θ - z')` for `gaussGrad`. -/
theorem saStep_gaussGrad (γ θ z' : ℝ) :
    saStep gaussGrad γ θ z' = θ - γ * (θ - z') := by
  rw [saStep_apply, gaussGrad_apply, smul_eq_mul]

/-- Joint strong measurability of the uncurried Gaussian gradient `(θ, z) ↦ θ - z`. -/
theorem stronglyMeasurable_uncurry_gaussGrad :
    StronglyMeasurable (Function.uncurry gaussGrad) := by
  have heq : Function.uncurry gaussGrad = fun p : ℝ × ℝ ↦ p.1 - p.2 :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (continuous_fst.sub continuous_snd).stronglyMeasurable

/-- The quadratic loss `gaussLoss` is `1`-strongly convex in `θ` with gradient `gaussGrad`. -/
theorem isStronglyConvexLoss_gaussLoss : IsStronglyConvexLoss 1 gaussLoss gaussGrad := by
  rw [isStronglyConvexLoss_iff]
  refine ⟨zero_lt_one, fun θ z ↦ ?_, fun z ↦ ?_⟩
  · have hd : HasDerivAt (fun θ' : ℝ ↦ (z - θ') ^ 2 / 2) (θ - z) θ := by
      have hsub : HasDerivAt (fun θ' : ℝ ↦ z - θ') (0 - 1) θ :=
        (hasDerivAt_const θ z).sub (hasDerivAt_id θ)
      have hpow : HasDerivAt (fun θ' : ℝ ↦ (z - θ') ^ 2 / 2)
          ((2 * (z - θ) ^ (2 - 1) * (0 - 1)) / 2) θ := (hsub.pow 2).div_const 2
      convert hpow using 1
      ring
    simpa only [gaussLoss_apply, gaussGrad_apply] using
      (hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by
        have hl : (ContinuousLinearMap.toSpanSingleton ℝ (θ - z)) h = h * (θ - z) := by simp
        have hr : (innerSL ℝ (θ - z)) h = h * θ - h * z := by simp [innerSL_apply_apply]
        rw [hl, hr]
        ring))
  · rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [gaussLoss_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul]
    have hlin : ∀ t : ℝ, (z - t) ^ 2 / 2 - 1 / (2 : ℝ) * t ^ 2 = z ^ 2 / 2 - z * t := fun t ↦ by
      ring
    rw [hlin, hlin, hlin]
    linarith [show a * (z ^ 2 / 2) + b * (z ^ 2 / 2) = (a + b) * (z ^ 2 / 2) by ring,
      congrArg (· * (z ^ 2 / 2)) hab]

/-- The sample gradient `gaussGrad` is `1`-jointly Lipschitz in `(θ, z)`. -/
theorem isJointLipschitzGrad_gaussGrad : IsJointLipschitzGrad 1 gaussGrad := by
  rw [isJointLipschitzGrad_iff]
  refine ⟨zero_le_one, fun θ θ' z z' ↦ ?_⟩
  simp only [gaussGrad_apply, Real.norm_eq_abs, Real.dist_eq, one_mul]
  calc
    |(θ - z) - (θ' - z')| = |(θ - θ') - (z - z')| := by ring_nf
    _ ≤ |θ - θ'| + |z - z'| := abs_sub _ _

/-- Parameter-shifted real Gaussian distribution `𝒩(z_bar + ε θ, v)` with variance `v : ℝ≥0`. -/
def gaussDist (z_bar ε : ℝ) (v : ℝ≥0) (θ : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (z_bar + ε * θ) v

theorem gaussDist_def (z_bar ε : ℝ) (v : ℝ≥0) :
    gaussDist z_bar ε v = fun θ ↦ ProbabilityTheory.gaussianReal (z_bar + ε * θ) v := by rfl

@[simp, grind =]
theorem gaussDist_apply (z_bar ε : ℝ) (v : ℝ≥0) (θ : ℝ) :
    gaussDist z_bar ε v θ = ProbabilityTheory.gaussianReal (z_bar + ε * θ) v := by rfl

/-- Each parameter slice `gaussDist z_bar ε v θ` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureGaussDist (z_bar ε : ℝ) (v : ℝ≥0) (θ : ℝ) :
    IsProbabilityMeasure (gaussDist z_bar ε v θ) := by
  rw [gaussDist_apply]
  infer_instance

private lemma integrable_gaussLoss_gaussianReal (θ m : ℝ) (v : ℝ≥0) :
    Integrable (gaussLoss θ) (gaussianReal m v) := by
  have hmem : MemLp (fun z : ℝ ↦ z - θ) (2 : ℝ≥0) (gaussianReal m v) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const θ)).ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsq : Integrable (fun z : ℝ ↦ (z - θ) ^ 2) (gaussianReal m v) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hmem.integrable_sq
  exact (hsq.div_const 2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma integrable_gaussGrad_gaussianReal (θ m : ℝ) (v : ℝ≥0) :
    Integrable (gaussGrad θ) (gaussianReal m v) := by
  have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  exact ((integrable_const θ).sub hid).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma integral_gaussLoss_gaussianReal (θ m : ℝ) (v : ℝ≥0) :
    ∫ z, gaussLoss θ z ∂(gaussianReal m v) = ((m - θ) ^ 2 + (v : ℝ)) / 2 := by
  have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hmem_sub : MemLp (fun z : ℝ ↦ z - m) (2 : ℝ≥0) (gaussianReal m v) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const m)).ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsub_m : Integrable (fun z : ℝ ↦ (z - m) ^ 2) (gaussianReal m v) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hmem_sub.integrable_sq
  have hlin : Integrable (fun z : ℝ ↦ 2 * (m - θ) * (z - m)) (gaussianReal m v) :=
    ((hid.sub (integrable_const m)).const_mul (2 * (m - θ))).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hvar : ∫ z, (z - m) ^ 2 ∂(gaussianReal m v) = (v : ℝ) := by
    have hv := variance_fun_id_gaussianReal (μ := m) (v := v)
    rw [variance_eq_integral hid.aemeasurable, integral_id_gaussianReal] at hv
    exact hv
  have hmean0 : ∫ z, (z - m) ∂(gaussianReal m v) = 0 := by
    change ∫ z, ((fun y : ℝ ↦ y) z - (fun _ : ℝ ↦ m) z) ∂(gaussianReal m v) = 0
    rw [integral_sub hid (integrable_const m), integral_id_gaussianReal, integral_const,
      probReal_univ, one_smul, sub_self]
  let f1 : ℝ → ℝ := fun z ↦ (z - m) ^ 2
  let f2 : ℝ → ℝ := fun z ↦ 2 * (m - θ) * (z - m)
  let f3 : ℝ → ℝ := fun _ ↦ (m - θ) ^ 2
  have hf23 : Integrable (fun z ↦ f2 z + f3 z) (gaussianReal m v) :=
    (hlin.add (integrable_const _)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hdecomp : (fun z : ℝ ↦ gaussLoss θ z) = fun z ↦ (f1 z + (f2 z + f3 z)) / 2 := by
    ext z
    simp only [gaussLoss_apply, f1, f2, f3]
    ring
  rw [hdecomp, integral_div, integral_add hsub_m hf23, integral_add hlin (integrable_const _)]
  rw [integral_const_mul, hvar, hmean0, integral_const, probReal_univ, one_smul]
  ring

private lemma integral_gaussGrad_gaussianReal (θ m : ℝ) (v : ℝ≥0) :
    ∫ z, gaussGrad θ z ∂(gaussianReal m v) = θ - m := by
  have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  change ∫ z, ((fun _ : ℝ ↦ θ) z - (fun y : ℝ ↦ y) z) ∂(gaussianReal m v) = θ - m
  rw [integral_sub (integrable_const θ) hid, integral_const, probReal_univ, one_smul,
    integral_id_gaussianReal]

/-- Closed-form decoupled performative risk
`f(θ₁; θ₂) = ((z_bar + ε * θ₂ - θ₁) ^ 2 + v) / 2` under `gaussDist`. -/
theorem decoupledRisk_gaussDist (z_bar ε : ℝ) (v : ℝ≥0) (θ₁ θ₂ : ℝ) :
    Performative.decoupledRisk (gaussDist z_bar ε v) gaussLoss θ₁ θ₂ =
      ((z_bar + ε * θ₂ - θ₁) ^ 2 + (v : ℝ)) / 2 := by
  rw [Performative.decoupledRisk_apply, gaussDist_apply]
  exact integral_gaussLoss_gaussianReal θ₁ (z_bar + ε * θ₂) v

/-- Closed-form performative risk `((z_bar + (ε - 1) * θ) ^ 2 + v) / 2` under `gaussDist`. -/
theorem performativeRisk_gaussDist (z_bar ε : ℝ) (v : ℝ≥0) (θ : ℝ) :
    Performative.performativeRisk (gaussDist z_bar ε v) gaussLoss θ =
      ((z_bar + (ε - 1) * θ) ^ 2 + (v : ℝ)) / 2 := by
  rw [Performative.performativeRisk_eq_decoupledRisk, decoupledRisk_gaussDist]
  ring

/-- Closed-form decoupled gradient `∇f(θ₁; θ₂) = θ₁ - (z_bar + ε * θ₂)` under `gaussDist`. -/
theorem decoupledGrad_gaussDist (z_bar ε : ℝ) (v : ℝ≥0) (θ₁ θ₂ : ℝ) :
    Performative.decoupledGrad (gaussDist z_bar ε v) gaussGrad θ₁ θ₂ =
      θ₁ - (z_bar + ε * θ₂) := by
  rw [Performative.decoupledGrad_apply, gaussDist_apply]
  exact integral_gaussGrad_gaussianReal θ₁ (z_bar + ε * θ₂) v

/-- Closed-form performative stable point `θ_PS = z_bar / (1 - ε)` for Gaussian mean estimation. -/
def gaussStablePoint (z_bar ε : ℝ) : ℝ := z_bar / (1 - ε)

theorem gaussStablePoint_def (z_bar ε : ℝ) :
    gaussStablePoint z_bar ε = z_bar / (1 - ε) := by rfl

@[simp, grind =]
theorem gaussStablePoint_apply (z_bar ε : ℝ) :
    gaussStablePoint z_bar ε = z_bar / (1 - ε) := by rfl

/-- Exact characterization and uniqueness of the performative stable solution for `gaussDist`:
whenever `ε ≠ 1`, `θ_ps` is performatively stable if and only if `θ_ps = z_bar / (1 - ε)`. -/
theorem isPerformativeStable_gaussDist_iff (z_bar : ℝ) {ε : ℝ} (hε : ε ≠ 1) (v : ℝ≥0)
    (θ_ps : ℝ) :
    Performative.IsPerformativeStable (gaussDist z_bar ε v) gaussLoss θ_ps ↔
      θ_ps = gaussStablePoint z_bar ε := by
  have h1 : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  rw [Performative.isPerformativeStable_iff, IsMinOn, IsMinFilter]
  simp only [eventually_principal, mem_univ, true_implies, decoupledRisk_gaussDist,
    gaussStablePoint_apply]
  constructor
  · intro hmin
    have h0 := hmin (z_bar + ε * θ_ps)
    have hsq : (z_bar + ε * θ_ps - θ_ps) ^ 2 ≤ 0 := by linarith
    have heq : z_bar + ε * θ_ps - θ_ps = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hmul : θ_ps * (1 - ε) = z_bar := by linarith
    exact (eq_div_iff h1).mpr hmul
  · rintro rfl θ
    have hcancel : z_bar + ε * (z_bar / (1 - ε)) - z_bar / (1 - ε) = 0 := by
      field_simp [h1]
      ring
    rw [hcancel]
    nlinarith [sq_nonneg (z_bar + ε * (z_bar / (1 - ε)) - θ)]

/-- In particular, for `ε ≠ 1`, `gaussStablePoint z_bar ε = z_bar / (1 - ε)` is performatively
stable for `gaussDist z_bar ε v` and `gaussLoss`. -/
theorem isPerformativeStable_gaussStablePoint (z_bar : ℝ) {ε : ℝ} (hε : ε ≠ 1) (v : ℝ≥0) :
    Performative.IsPerformativeStable (gaussDist z_bar ε v) gaussLoss
      (gaussStablePoint z_bar ε) :=
  (isPerformativeStable_gaussDist_iff z_bar hε v _).mpr rfl

/-- Explicit `1`-Wasserstein upper bound between two real Gaussians via synchronous coupling of a
standard normal variable: `W_1(𝒩(m₁, v₁), 𝒩(m₂, v₂)) ≤ |m₁ - m₂| + |√v₁ - √v₂|`. -/
private lemma wassersteinEDist_one_gaussianReal_le (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    TauCeti.wassersteinEDist 1 (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ≤
      ENNReal.ofReal (|m₁ - m₂| + |Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)|) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let f₁ : ℝ → ℝ := (· + m₁) ∘ (Real.sqrt (v₁ : ℝ) * ·)
  let f₂ : ℝ → ℝ := (· + m₂) ∘ (Real.sqrt (v₂ : ℝ) * ·)
  have hf₁_m : Measurable f₁ := (measurable_add_const m₁).comp (measurable_const_mul _)
  have hf₂_m : Measurable f₂ := (measurable_add_const m₂).comp (measurable_const_mul _)
  have hmap₁ : γ.map f₁ = gaussianReal m₁ v₁ := by
    rw [← Measure.map_map (measurable_add_const m₁) (measurable_const_mul _),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt v₁.coe_nonneg]
  have hmap₂ : γ.map f₂ = gaussianReal m₂ v₂ := by
    rw [← Measure.map_map (measurable_add_const m₂) (measurable_const_mul _),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt v₂.coe_nonneg]
  have hπ : TauCeti.IsCoupling (γ.map fun x ↦ (f₁ x, f₂ x))
      (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hf₁_m.aemeasurable hf₂_m.aemeasurable hmap₁ hmap₂
  have hd : Measurable fun p : ℝ × ℝ ↦ edist p.1 p.2 := continuous_edist.measurable
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral hd one_ne_zero ENNReal.one_ne_top hπ
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  rw [lintegral_map hd (hf₁_m.prodMk hf₂_m)] at hle
  refine hle.trans ?_
  let a : ℝ := |m₁ - m₂|
  let b : ℝ := |Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)|
  have hpt : ∀ x : ℝ, edist (f₁ x) (f₂ x) ≤ ENNReal.ofReal (a + b * ((x ^ 2 + 1) / 2)) := by
    intro x
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : f₁ x - f₂ x =
        (m₁ - m₂) + (Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)) * x := by
      simp [f₁, f₂]; ring
    have hx_le : |x| ≤ (x ^ 2 + 1) / 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    calc
      |f₁ x - f₂ x| ≤ |m₁ - m₂| + |(Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)) * x| := by
        rw [hdiff]; exact abs_add_le _ _
      _ = a + b * |x| := by simp [a, b, abs_mul]
      _ ≤ a + b * ((x ^ 2 + 1) / 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hx_le (abs_nonneg _)) a
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) γ := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hhalf_int : Integrable (fun x : ℝ ↦ (x ^ 2 + 1) / 2) γ :=
    (hsq_int.add (integrable_const 1)).div_const 2
  have hg_int : Integrable (fun x : ℝ ↦ a + b * ((x ^ 2 + 1) / 2)) γ :=
    (integrable_const a).add (hhalf_int.const_mul b)
  have hsq_val : ∫ x, x ^ 2 ∂γ = 1 := by
    have hid : Integrable (fun x : ℝ ↦ x) γ :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral hid.aemeasurable, integral_id_gaussianReal] at hv
    simpa [γ] using hv
  have hhalf_val : ∫ x, (x ^ 2 + 1) / 2 ∂γ = 1 := by
    change ∫ x, ((fun y : ℝ ↦ y ^ 2) x + (fun _ : ℝ ↦ (1 : ℝ)) x) / 2 ∂γ = 1
    rw [integral_div, integral_add hsq_int (integrable_const 1), hsq_val, integral_const,
      probReal_univ, one_smul]
    norm_num
  have hg_val : ∫ x, (a + b * ((x ^ 2 + 1) / 2)) ∂γ = a + b := by
    change ∫ x, ((fun _ : ℝ ↦ a) x + (fun y : ℝ ↦ b * ((y ^ 2 + 1) / 2)) x) ∂γ = a + b
    rw [integral_add (integrable_const a) (hhalf_int.const_mul b), integral_const, probReal_univ,
      one_smul, integral_const_mul, hhalf_val, mul_one]
  calc
    ∫⁻ x, edist (f₁ x) (f₂ x) ∂γ
        ≤ ∫⁻ x, ENNReal.ofReal (a + b * ((x ^ 2 + 1) / 2)) ∂γ := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ x, (a + b * ((x ^ 2 + 1) / 2)) ∂γ) :=
        (ofReal_integral_eq_lintegral_ofReal hg_int
          (Filter.Eventually.of_forall fun x ↦ by positivity [a, b, sq_nonneg x])).symm
    _ = ENNReal.ofReal (a + b) := by rw [hg_val]

/-- The Gaussian distribution map `gaussDist z_bar ε v` is `|ε|`-sensitive in the `1`-Wasserstein
distance for every `z_bar, ε : ℝ` and `v : ℝ≥0`. -/
theorem isEpsilonSensitive_gaussDist_abs (z_bar ε : ℝ) (v : ℝ≥0) :
    Performative.IsEpsilonSensitive (gaussDist z_bar ε v) |ε| := by
  rw [Performative.isEpsilonSensitive_iff]
  refine ⟨abs_nonneg ε, fun θ θ' ↦ ?_⟩
  rw [gaussDist_apply, gaussDist_apply]
  refine (wassersteinEDist_one_gaussianReal_le _ _ v v).trans ?_
  have hdiff : |(z_bar + ε * θ) - (z_bar + ε * θ')| +
      |Real.sqrt (v : ℝ) - Real.sqrt (v : ℝ)| = |ε| * dist θ θ' := by
    rw [sub_self, abs_zero, add_zero, Real.dist_eq]
    have hlin : (z_bar + ε * θ) - (z_bar + ε * θ') = ε * (θ - θ') := by ring
    rw [hlin, abs_mul]
  rw [hdiff]

/-- When `0 ≤ ε`, `gaussDist z_bar ε v` is `ε`-sensitive. -/
theorem isEpsilonSensitive_gaussDist (z_bar : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (v : ℝ≥0) :
    Performative.IsEpsilonSensitive (gaussDist z_bar ε v) ε := by
  simpa only [abs_of_nonneg hε] using isEpsilonSensitive_gaussDist_abs z_bar ε v

/-! ### 2. Autoregressive Controlled Markov Chain and Stationary Law -/

/-- Controlled autoregressive (`AR(1)`) Markov transition kernel mapping `(θ, z)` to
`𝒩((1 - ρ) * z + ρ * (z_bar + ε * θ), ρ ^ 2 * v)`. -/
def gaussARKernel (z_bar ε ρ : ℝ) (v : ℝ≥0) : Kernel (ℝ × ℝ) ℝ where
  toFun p :=
    ProbabilityTheory.gaussianReal ((1 - ρ) * p.2 + ρ * (z_bar + ε * p.1))
      (⟨ρ ^ 2, sq_nonneg ρ⟩ * v)
  measurable' := by
    have hparam : Measurable fun p : ℝ × ℝ ↦
        ((1 - ρ) * p.2 + ρ * (z_bar + ε * p.1), ⟨ρ ^ 2, sq_nonneg ρ⟩ * v) := by fun_prop
    exact ProbabilityTheory.measurable_gaussianReal.comp hparam

theorem gaussARKernel_def (z_bar ε ρ : ℝ) (v : ℝ≥0) :
    ⇑(gaussARKernel z_bar ε ρ v) = fun p : ℝ × ℝ ↦
      ProbabilityTheory.gaussianReal ((1 - ρ) * p.2 + ρ * (z_bar + ε * p.1))
        (⟨ρ ^ 2, sq_nonneg ρ⟩ * v) := by rfl

@[simp, grind =]
theorem gaussARKernel_apply (z_bar ε ρ : ℝ) (v : ℝ≥0) (p : ℝ × ℝ) :
    gaussARKernel z_bar ε ρ v p =
      ProbabilityTheory.gaussianReal ((1 - ρ) * p.2 + ρ * (z_bar + ε * p.1))
        (⟨ρ ^ 2, sq_nonneg ρ⟩ * v) := by rfl

/-- `gaussARKernel` is a Markov transition kernel for all parameters `z_bar, ε, ρ` and `v`. -/
instance instIsMarkovKernelGaussARKernel (z_bar ε ρ : ℝ) (v : ℝ≥0) :
    IsMarkovKernel (gaussARKernel z_bar ε ρ v) :=
  ⟨fun p ↦ by rw [gaussARKernel_apply]; infer_instance⟩

/-- At `ρ = 1`, the frozen-parameter `AR(1)` kernel reduces to independent draws from
`gaussDist z_bar ε v θ`. -/
theorem sliceKernel_gaussARKernel_one_apply (z_bar ε : ℝ) (v : ℝ≥0) (θ z : ℝ) :
    sliceKernel (gaussARKernel z_bar ε 1 v) θ z = gaussDist z_bar ε v θ := by
  rw [sliceKernel_apply, gaussARKernel_apply, gaussDist_apply]
  congr 1
  · ring
  · apply NNReal.eq
    change (1 : ℝ) ^ 2 * (v : ℝ) = (v : ℝ)
    ring

/-- Unconditional Ionescu–Tulcea path-space realization of the coupled Gaussian `AR(1)`
state-dependent stochastic approximation process. -/
theorem exists_gaussAR_isControlledMarkovSA (z_bar ε ρ : ℝ) (v : ℝ≥0) (γ : ℕ → ℝ) (θ₀ z₀ : ℝ) :
    ∃ (P_Ω : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P_Ω)
      (θ z : ℕ → (ℕ → ℝ) → ℝ),
      (∀ ω, θ 0 ω = θ₀) ∧ (∀ ω, z 0 ω = z₀) ∧
        IsControlledMarkovSA P_Ω Filtration.piLE (gaussARKernel z_bar ε ρ v) gaussGrad γ θ z :=
  exists_isControlledMarkovSA (gaussARKernel z_bar ε ρ v) stronglyMeasurable_uncurry_gaussGrad
    γ θ₀ z₀

/-- One-step affine Gaussian kernel propagation: pushing `𝒩(m, u)` through a Markov kernel sending
`z ↦ 𝒩(a * z + b, w)` yields `𝒩(a * m + b, a ^ 2 * u + w)`. -/
private lemma comp_gaussianReal_of_affine {κ : Kernel ℝ ℝ} (a b m : ℝ) (u w : ℝ≥0)
    (hκ : ∀ z : ℝ, κ z = gaussianReal (a * z + b) w) :
    κ ∘ₘ gaussianReal m u = gaussianReal (a * m + b) (.mk (a ^ 2) (sq_nonneg a) * u + w) := by
  have hconv : κ ∘ₘ gaussianReal m u =
      ((gaussianReal m u).map (a * ·)) ∗ gaussianReal b w := by
    ext s hs
    have hmeas_shift : Measurable fun x : ℝ ↦ gaussianReal b w ((x + ·) ⁻¹' s) := by
      have heq : (fun x : ℝ ↦ gaussianReal b w ((x + ·) ⁻¹' s)) =
          fun x ↦ gaussianReal (b + x) w s := by
        ext x
        rw [← Measure.map_apply (measurable_const_add x) hs, gaussianReal_map_const_add]
      rw [heq]
      exact (Measure.measurable_coe hs).comp
        (ProbabilityTheory.measurable_gaussianReal.comp
          ((measurable_const_add b).prodMk measurable_const))
    rw [Measure.bind_apply hs κ.aemeasurable, Measure.conv,
      Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs)]
    have hprod : ∀ x : ℝ,
        Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) = (x + ·) ⁻¹' s := fun _ ↦ rfl
    simp_rw [hprod]
    rw [lintegral_map hmeas_shift (measurable_const_mul a)]
    refine lintegral_congr fun z ↦ ?_
    rw [hκ z, add_comm (a * z) b, ← gaussianReal_map_const_add (a * z),
      Measure.map_apply (measurable_const_add _) hs]
  rw [hconv, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]

/-- Variance scale `(ρ / (2 - ρ)) * (1 - (1 - ρ) ^ (2 * n))` of the `n`-step `AR(1)` transition
law for `0 < ρ ≤ 1`. -/
def gaussARStepVarScale (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (n : ℕ) : ℝ≥0 :=
  ⟨(ρ / (2 - ρ)) * (1 - (1 - ρ) ^ (2 * n)),
    mul_nonneg (div_nonneg hρ.le (by linarith))
      (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))⟩

theorem gaussARStepVarScale_def (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (n : ℕ) :
    (gaussARStepVarScale ρ hρ hρ1 n : ℝ) =
      (ρ / (2 - ρ)) * (1 - (1 - ρ) ^ (2 * n)) := by rfl

@[simp, grind =]
theorem coe_gaussARStepVarScale (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (n : ℕ) :
    (gaussARStepVarScale ρ hρ hρ1 n : ℝ) =
      (ρ / (2 - ρ)) * (1 - (1 - ρ) ^ (2 * n)) := by rfl

/-- Exact `n`-step transition kernel law of the frozen-parameter Gaussian `AR(1)` chain for
`0 < ρ ≤ 1`: starting at `z`, the `n`-step distribution is Gaussian with mean
`(1 - ρ) ^ n * z + (1 - (1 - ρ) ^ n) * (z_bar + ε * θ)` and variance
`gaussARStepVarScale ρ hρ hρ1 n * v`. -/
theorem sliceKernel_gaussARKernel_pow_apply (z_bar ε : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (v : ℝ≥0) (θ z : ℝ) (n : ℕ) :
    ((sliceKernel (gaussARKernel z_bar ε ρ v) θ) ^ n) z =
      ProbabilityTheory.gaussianReal
        ((1 - ρ) ^ n * z + (1 - (1 - ρ) ^ n) * (z_bar + ε * θ))
        (gaussARStepVarScale ρ hρ hρ1 n * v) := by
  induction n with
  | zero =>
    have hv0 : gaussARStepVarScale ρ hρ hρ1 0 * v = 0 := by
      ext; simp [coe_gaussARStepVarScale]
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, hv0, gaussianReal_zero_var]
    congr 1
    ring
  | succ n ih =>
    have hpow : (sliceKernel (gaussARKernel z_bar ε ρ v) θ) ^ (n + 1) =
        sliceKernel (gaussARKernel z_bar ε ρ v) θ ∘ₖ
          (sliceKernel (gaussARKernel z_bar ε ρ v) θ ^ n) := by
      rw [Nat.add_comm n 1, Kernel.pow_add, pow_one]
    rw [hpow, Kernel.comp_apply]
    change sliceKernel (gaussARKernel z_bar ε ρ v) θ ∘ₘ
        ((sliceKernel (gaussARKernel z_bar ε ρ v) θ ^ n) z) = _
    rw [ih, comp_gaussianReal_of_affine (1 - ρ) (ρ * (z_bar + ε * θ)) _ _
      (⟨ρ ^ 2, sq_nonneg ρ⟩ * v) (fun y ↦ by simp)]
    congr 1
    · ring
    · ext
      change (1 - ρ) ^ 2 * ((gaussARStepVarScale ρ hρ hρ1 n : ℝ) * v) + ρ ^ 2 * v =
        (gaussARStepVarScale ρ hρ hρ1 (n + 1) : ℝ) * v
      rw [coe_gaussARStepVarScale, coe_gaussARStepVarScale]
      have h2ρ : 2 - ρ ≠ 0 := by linarith
      field_simp [h2ρ]
      ring

/-- Stationary variance scale `ρ / (2 - ρ)` of the Gaussian `AR(1)` kernel for `0 < ρ ≤ 1`. -/
def gaussStatVarScale (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : ℝ≥0 :=
  ⟨ρ / (2 - ρ), div_nonneg hρ.le (by linarith)⟩

theorem gaussStatVarScale_def (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (gaussStatVarScale ρ hρ hρ1 : ℝ) = ρ / (2 - ρ) := by rfl

@[simp, grind =]
theorem coe_gaussStatVarScale (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (gaussStatVarScale ρ hρ hρ1 : ℝ) = ρ / (2 - ρ) := by rfl

/-- Stationary Gaussian distribution `π_θ = 𝒩(z_bar + ε * θ, (ρ / (2 - ρ)) * v)` of the `AR(1)`
chain. -/
def gaussStatDist (z_bar ε ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (v : ℝ≥0) (θ : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (z_bar + ε * θ) (gaussStatVarScale ρ hρ hρ1 * v)

theorem gaussStatDist_def (z_bar ε ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (v : ℝ≥0) :
    gaussStatDist z_bar ε ρ hρ hρ1 v = fun θ ↦
      ProbabilityTheory.gaussianReal (z_bar + ε * θ) (gaussStatVarScale ρ hρ hρ1 * v) := by rfl

@[simp, grind =]
theorem gaussStatDist_apply (z_bar ε ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (v : ℝ≥0) (θ : ℝ) :
    gaussStatDist z_bar ε ρ hρ hρ1 v θ =
      ProbabilityTheory.gaussianReal (z_bar + ε * θ) (gaussStatVarScale ρ hρ hρ1 * v) := by rfl

/-- `gaussStatDist z_bar ε ρ hρ hρ1 v θ` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureGaussStatDist (z_bar ε ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (v : ℝ≥0) (θ : ℝ) :
    IsProbabilityMeasure (gaussStatDist z_bar ε ρ hρ hρ1 v θ) := by
  rw [gaussStatDist_apply]
  infer_instance

/-- **Stationarity of `gaussStatDist`**: `gaussStatDist` is invariant under the frozen-parameter
`AR(1)` kernel `sliceKernel (gaussARKernel z_bar ε ρ v) θ`. -/
theorem comp_gaussStatDist (z_bar ε : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (v : ℝ≥0) (θ : ℝ) :
    sliceKernel (gaussARKernel z_bar ε ρ v) θ ∘ₘ gaussStatDist z_bar ε ρ hρ hρ1 v θ =
      gaussStatDist z_bar ε ρ hρ hρ1 v θ := by
  rw [gaussStatDist_apply, comp_gaussianReal_of_affine (1 - ρ) (ρ * (z_bar + ε * θ)) _ _
    (⟨ρ ^ 2, sq_nonneg ρ⟩ * v) (fun y ↦ by simp)]
  congr 1
  · ring
  · ext
    change (1 - ρ) ^ 2 * ((gaussStatVarScale ρ hρ hρ1 : ℝ) * v) + ρ ^ 2 * v =
      (gaussStatVarScale ρ hρ hρ1 : ℝ) * v
    rw [coe_gaussStatVarScale]
    have h2ρ : 2 - ρ ≠ 0 := by linarith
    field_simp [h2ρ]
    ring

/-- Packaging of `comp_gaussStatDist` as `Kernel.Invariant`. -/
theorem invariant_gaussStatDist (z_bar ε : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (v : ℝ≥0) (θ : ℝ) :
    (sliceKernel (gaussARKernel z_bar ε ρ v) θ).Invariant
      (gaussStatDist z_bar ε ρ hρ hρ1 v θ) :=
  comp_gaussStatDist z_bar ε hρ hρ1 v θ

private lemma tendsto_gaussARMean (z_bar ε : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (θ z : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - ρ) ^ n * z + (1 - (1 - ρ) ^ n) * (z_bar + ε * θ))
      atTop (𝓝 (z_bar + ε * θ)) := by
  have hpow : Tendsto (fun n : ℕ ↦ (1 - ρ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  simpa using (hpow.mul_const z).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul_const (z_bar + ε * θ))

private lemma tendsto_gaussARVar_coe {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (v : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ((gaussARStepVarScale ρ hρ hρ1 n * v : ℝ≥0) : ℝ))
      atTop (𝓝 ((gaussStatVarScale ρ hρ hρ1 * v : ℝ≥0) : ℝ)) := by
  have hpow2 : Tendsto (fun n : ℕ ↦ (1 - ρ) ^ (2 * n)) atTop (𝓝 0) := by
    simpa only [pow_mul] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (1 - ρ)) (by nlinarith)
  simp only [NNReal.coe_mul, coe_gaussARStepVarScale, coe_gaussStatVarScale]
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow2).const_mul
    (ρ / (2 - ρ))).mul_const (v : ℝ)

/-- **Weak convergence to `gaussStatDist`**: for every `0 < ρ ≤ 1`, `θ, z : ℝ`, and `v : ℝ≥0`,
the `n`-step `AR(1)` transition law converges weakly in `ProbabilityMeasure ℝ` to
`gaussStatDist`. -/
theorem tendsto_sliceKernel_gaussARKernel_pow_toProbabilityMeasure (z_bar ε : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (v : ℝ≥0) (θ z : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (((sliceKernel (gaussARKernel z_bar ε ρ v) θ) ^ n) z).toProbabilityMeasure)
      atTop (𝓝 (gaussStatDist z_bar ε ρ hρ hρ1 v θ).toProbabilityMeasure) := by
  have hm := tendsto_gaussARMean z_bar ε hρ hρ1 θ z
  have hv := NNReal.tendsto_coe.mp (tendsto_gaussARVar_coe hρ hρ1 v)
  have hlim := (TauCeti.Probability.continuous_gaussianReal.tendsto
    (z_bar + ε * θ, gaussStatVarScale ρ hρ hρ1 * v)).comp (hm.prodMk_nhds hv)
  refine hlim.congr fun n ↦ ?_
  ext1
  simp [Function.comp_apply, sliceKernel_gaussARKernel_pow_apply z_bar ε hρ hρ1 v θ z n]

/-- **`1`-Wasserstein convergence to `gaussStatDist`**: for every `0 < ρ ≤ 1`, `v : ℝ≥0`, and
`θ, z : ℝ`,
`wassersteinEDist 1 (((sliceKernel (gaussARKernel z_bar ε ρ v) θ) ^ n) z) (gaussStatDist ... θ)`
converges to `0` as `n → ∞`. -/
theorem tendsto_wassersteinEDist_sliceKernel_gaussARKernel_pow (z_bar ε : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (v : ℝ≥0) (θ z : ℝ) :
    Tendsto
      (fun n : ℕ ↦ TauCeti.wassersteinEDist 1
        (((sliceKernel (gaussARKernel z_bar ε ρ v) θ) ^ n) z)
        (gaussStatDist z_bar ε ρ hρ hρ1 v θ))
      atTop (𝓝 0) := by
  let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (|p.1 - (z_bar + ε * θ)| +
      |Real.sqrt p.2 - Real.sqrt ((gaussStatVarScale ρ hρ hρ1 * v : ℝ≥0) : ℝ)|)
  have hg_cont : Continuous g := ENNReal.continuous_ofReal.comp (by fun_prop)
  have hg_zero : g (z_bar + ε * θ, ((gaussStatVarScale ρ hρ hρ1 * v : ℝ≥0) : ℝ)) = 0 := by
    simp [g]
  have hlim : Tendsto
      (fun n : ℕ ↦ g ((1 - ρ) ^ n * z + (1 - (1 - ρ) ^ n) * (z_bar + ε * θ),
        ((gaussARStepVarScale ρ hρ hρ1 n * v : ℝ≥0) : ℝ)))
      atTop (𝓝 0) := by
    rw [← hg_zero]
    exact (hg_cont.continuousAt.tendsto.comp
      ((tendsto_gaussARMean z_bar ε hρ hρ1 θ z).prodMk_nhds
        (tendsto_gaussARVar_coe hρ hρ1 v))).congr fun _ ↦ rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) (fun n ↦ ?_)
  rw [sliceKernel_gaussARKernel_pow_apply z_bar ε hρ hρ1 v θ z n, gaussStatDist_apply]
  exact wassersteinEDist_one_gaussianReal_le _ _ _ _

/-- **Strict variance reduction**: for `0 < ρ < 1` and `v ≠ 0`, the stationary distribution
`gaussStatDist` has strictly smaller variance than `gaussDist`. -/
theorem variance_gaussStatDist_lt_variance_gaussDist (z_bar ε : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) {v : ℝ≥0} (hv : v ≠ 0) (θ : ℝ) :
    Var[id; gaussStatDist z_bar ε ρ hρ hρ1.le v θ] < Var[id; gaussDist z_bar ε v θ] := by
  rw [gaussStatDist_apply, gaussDist_apply, variance_id_gaussianReal, variance_id_gaussianReal,
    NNReal.coe_mul, coe_gaussStatVarScale]
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hscale_lt : ρ / (2 - ρ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  nlinarith

/-- Whenever `0 < ρ < 1` and `v ≠ 0`, the stationary distribution `π_θ = gaussStatDist` is
strictly distinct from the target performative distribution `𝒟(θ) = gaussDist`. -/
theorem gaussStatDist_ne_gaussDist (z_bar ε : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    {v : ℝ≥0} (hv : v ≠ 0) (θ : ℝ) :
    gaussStatDist z_bar ε ρ hρ hρ1.le v θ ≠ gaussDist z_bar ε v θ := by
  intro heq
  have hlt := variance_gaussStatDist_lt_variance_gaussDist z_bar ε hρ hρ1 hv θ
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- At `ρ = 1`, the stationary distribution `gaussStatDist` coincides with `gaussDist`. -/
theorem gaussStatDist_one_eq_gaussDist (z_bar ε : ℝ) (v : ℝ≥0) (θ : ℝ) :
    gaussStatDist z_bar ε 1 zero_lt_one le_rfl v θ = gaussDist z_bar ε v θ := by
  rw [gaussStatDist_apply, gaussDist_apply]
  congr 1
  ext
  simp [coe_gaussStatVarScale]
  norm_num

/-- **Asymptotic gradient unbiasedness**: although `gaussStatDist ≠ gaussDist` for `0 < ρ < 1`,
linearity of `gaussGrad` in `z` ensures that the stationary expectation of `gaussGrad` equals
`decoupledGrad (gaussDist z_bar ε v) gaussGrad`. -/
theorem decoupledGrad_gaussStatDist_eq (z_bar ε : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (v : ℝ≥0) (θ₁ θ₂ : ℝ) :
    Performative.decoupledGrad (gaussStatDist z_bar ε ρ hρ hρ1 v) gaussGrad θ₁ θ₂ =
      Performative.decoupledGrad (gaussDist z_bar ε v) gaussGrad θ₁ θ₂ := by
  rw [Performative.decoupledGrad_apply, gaussStatDist_apply, integral_gaussGrad_gaussianReal,
    decoupledGrad_gaussDist]

/-- Diagonal specialization of asymptotic gradient unbiasedness:
`∫ z, gaussGrad θ z ∂(gaussStatDist z_bar ε ρ hρ hρ1 v θ) = decoupledGrad (gaussDist ...) θ θ`. -/
theorem integral_gaussGrad_gaussStatDist (z_bar ε : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (v : ℝ≥0) (θ : ℝ) :
    ∫ z, gaussGrad θ z ∂(gaussStatDist z_bar ε ρ hρ hρ1 v θ) =
      Performative.decoupledGrad (gaussDist z_bar ε v) gaussGrad θ θ := by
  rw [← Performative.decoupledGrad_apply, decoupledGrad_gaussStatDist_eq]

/-! ### 3. Explicit Solution of the Controlled Markov Chain Poisson Equation -/

/-- Centered closed-form solution `-(z - (z_bar + ε * θ)) / ρ` of the controlled Markov chain
Poisson equation for `gaussARKernel`. -/
def gaussPoissonSol (z_bar ε ρ : ℝ) (θ z : ℝ) : ℝ :=
  -(z - (z_bar + ε * θ)) / ρ

theorem gaussPoissonSol_def (z_bar ε ρ : ℝ) :
    gaussPoissonSol z_bar ε ρ = fun θ z ↦ -(z - (z_bar + ε * θ)) / ρ := by rfl

@[simp, grind =]
theorem gaussPoissonSol_apply (z_bar ε ρ θ z : ℝ) :
    gaussPoissonSol z_bar ε ρ θ z = -(z - (z_bar + ε * θ)) / ρ := by rfl

/-- Explicit transition expectation `(P_θ hatGradL(θ))(z) = -(1 - ρ) * (z - (z_bar + ε * θ)) / ρ`
for `gaussPoissonSol` under `gaussARKernel` whenever `ρ ≠ 0`. -/
theorem kernelExpect_gaussPoissonSol (z_bar ε : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v : ℝ≥0) (θ z : ℝ) :
    kernelExpect (sliceKernel (gaussARKernel z_bar ε ρ v) θ) (gaussPoissonSol z_bar ε ρ θ) z =
      -(1 - ρ) * (z - (z_bar + ε * θ)) / ρ := by
  rw [kernelExpect_apply, sliceKernel_apply, gaussARKernel_apply]
  let m : ℝ := (1 - ρ) * z + ρ * (z_bar + ε * θ)
  let w : ℝ≥0 := ⟨ρ ^ 2, sq_nonneg ρ⟩ * v
  have hid : Integrable (fun z' : ℝ ↦ z') (gaussianReal m w) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  change ∫ z', (-(z' - (z_bar + ε * θ))) / ρ ∂(gaussianReal m w) =
    -(1 - ρ) * (z - (z_bar + ε * θ)) / ρ
  rw [integral_div, integral_neg]
  change (-(∫ z', ((fun y : ℝ ↦ y) z' - (fun _ : ℝ ↦ z_bar + ε * θ) z') ∂(gaussianReal m w))) / ρ =
    -(1 - ρ) * (z - (z_bar + ε * θ)) / ρ
  rw [integral_sub hid (integrable_const _), integral_id_gaussianReal, integral_const,
    probReal_univ, one_smul]
  dsimp [m]
  field_simp [hρ]
  ring

/-- Whenever `ρ ≠ 0`, `gaussPoissonSol z_bar ε ρ` solves the Poisson equation (`IsPoissonSolution`)
for `(gaussDist z_bar ε v, gaussARKernel z_bar ε ρ v, gaussGrad)`. -/
theorem isPoissonSolution_gaussPoissonSol (z_bar ε : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v : ℝ≥0) :
    IsPoissonSolution (gaussDist z_bar ε v) (gaussARKernel z_bar ε ρ v) gaussGrad
      (gaussPoissonSol z_bar ε ρ) := by
  rw [isPoissonSolution_iff]
  refine ⟨?_, fun θ z ↦ ?_⟩
  · have heq : Function.uncurry (gaussPoissonSol z_bar ε ρ) =
        fun p : ℝ × ℝ ↦ -(p.2 - (z_bar + ε * p.1)) / ρ := funext fun _ ↦ rfl
    rw [heq]
    have hcont : Continuous fun p : ℝ × ℝ ↦ -(p.2 - (z_bar + ε * p.1)) / ρ := by fun_prop
    exact hcont.stronglyMeasurable
  · rw [gaussGrad_apply, decoupledGrad_gaussDist, gaussPoissonSol_apply,
      kernelExpect_gaussPoissonSol (hρ := hρ)]
    field_simp [hρ]
    ring

/-- Moreover, whenever `ρ ≠ 0`, `gaussPoissonSol z_bar ε ρ` satisfies Assumption 5
(`IsSmoothPoissonKernel`) with smoothness constant `|(1 - ρ) * ε / ρ|`. -/
theorem isSmoothPoissonKernel_gaussPoissonSol (z_bar ε : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v : ℝ≥0) :
    IsSmoothPoissonKernel |(1 - ρ) * ε / ρ| (gaussARKernel z_bar ε ρ v)
      (gaussPoissonSol z_bar ε ρ) := by
  rw [isSmoothPoissonKernel_iff]
  refine ⟨abs_nonneg _, fun θ θ' z ↦ ?_⟩
  rw [kernelExpect_gaussPoissonSol (hρ := hρ), kernelExpect_gaussPoissonSol (hρ := hρ)]
  simp only [Real.norm_eq_abs]
  have hdiff : -(1 - ρ) * (z - (z_bar + ε * θ)) / ρ - (-(1 - ρ) * (z - (z_bar + ε * θ')) / ρ) =
      ((1 - ρ) * ε / ρ) * (θ - θ') := by field_simp [hρ]; ring
  rw [hdiff, abs_mul]

end Papers.arxiv_2110_00800
end
