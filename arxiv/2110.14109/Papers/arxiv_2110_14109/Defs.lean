module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Haishan Ye, Tong Zhang,
   "Eigencurve: Optimal Learning Rate Schedule for SGD on Quadratic Objectives with Skewed
   Hessian Spectrums", arXiv:2110.14109 (v1), https://arxiv.org/abs/2110.14109. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Eigencurve SGD Scheduling

This module defines the stochastic quadratic optimization setup, SGD iterates (joint and
coordinate-wise), EMA iterates, Hessian spectral extremes and dyadic eigenvalue bins, and learning
rate schedule definitions (inverse time decay, Eigencurve piecewise inverse time decay, step
decay, elastic step decay, cosine-power decay), along with their definitional API lemmas.
Schedule partition, monotonicity, and upper-bound properties live in `ScheduleProps.lean`.

All declarations reside in `namespace Papers.arxiv_2110_14109` and require only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `sampleQuadraticObj`, `expectedQuadraticObj`, `expectedQuadraticObj_eq_integral`,
  `hasGradientAt_sampleQuadraticObj`: sample and expected quadratic objectives and gradient.
* `noiseVec`, `noiseCov`, `noiseCov_isHermitian`: stochastic gradient noise vector and covariance.
* `sgdIterate`, `sgdCoordIterate`, `sgdIterate_eq_sgdCoordIterate`, `emaIterate`: SGD and EMA
  update sequences.
* `hessianMinEig`, `hessianMaxEig`, `hessianCondNum`: spectral minimum, maximum, and condition
  number of a Hermitian Hessian matrix.
* `eigencurveIntervalCount`, `eigencurveBin`, `eigencurveBinCount`: dyadic spectral bins with
  closed top bin covering `[μ, L]`.
* `inverseTimeSchedule`, `inverseTimeSchedule₁`, `eigencurveAlpha`, `eigencurveIntervalIndex`,
  `eigencurveSchedule`, `eigencurveIdealDelta`, `geStepDecaySchedule`,
  `elasticStepDecaySchedule`, `cosinePowerSchedule`: learning rate schedules.

## Source correspondence

* Section 1 (`main.tex:254-283`): problem setup (`eq:prob`, `eq:optima`, `eq:proc`, `eq:nt_labmda`,
  `eq:var_ass`).
* Section 2 (`main.tex:430-465`): coordinate-wise and inverse time schedules.
* Section 3 (`main.tex:544-573`): dyadic bins `s_i` (`eq:def_si`), `eigencurveSchedule`
  (`eq:eta_t`, `eq:delta_and_t`), `eigencurveIdealDelta` (`eq:delta`).
* Section 4.3 (`main.tex:902-914`): `elasticStepDecaySchedule`, `cosinePowerSchedule`.
* Appendix A.4 (`main.tex:1230-1235`): `emaIterate`.
* Appendix E (`main.tex:2250-2254`): `eigencurveAlpha` (`eq:alpha_def`).

## Formalization Notes

* In `main.tex:544-565`, the half-open bin definition `[μ * 2^i, μ * 2^{i+1})` with `I_max =
  log_2 κ` omits the top eigenvalue `L = μ * 2^m` whenever `κ = 2^m` (`m ≥ 1`), and collapses to
  `I_max = 0` when `κ = 1`. We define `eigencurveIntervalCount κ := max 1 ⌈log_2 κ⌉₊` and make the
  final bin `[μ * 2^{I_max - 1}, μ * 2^{I_max}]` closed on the right so that the bins always
  partition `[μ, L]`.
-/

public section

namespace Papers.arxiv_2110_14109

open scoped Matrix InnerProductSpace

/-! ### Quadratic objectives, gradient, and stochastic noise -/

section ObjectiveAndNoise

private lemma integrable_finset_sum' {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (P : MeasureTheory.Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (P : MeasureTheory.Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' P s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Sample quadratic objective `f(w, ξ) = (1/2) wᵀ H(ξ) w - b(ξ)ᵀ w`. -/
noncomputable def sampleQuadraticObj {d : ℕ} (H_s : Matrix (Fin d) (Fin d) ℝ)
    (b_s w : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (w ⬝ᵥ (H_s *ᵥ w)) - b_s ⬝ᵥ w

theorem sampleQuadraticObj_def {d : ℕ} (H_s : Matrix (Fin d) (Fin d) ℝ)
    (b_s : Fin d → ℝ) :
    sampleQuadraticObj H_s b_s = fun w ↦ (1 / 2 : ℝ) * (w ⬝ᵥ (H_s *ᵥ w)) - b_s ⬝ᵥ w := by
  rfl

@[simp]
theorem sampleQuadraticObj_apply {d : ℕ} (H_s : Matrix (Fin d) (Fin d) ℝ)
    (b_s w : Fin d → ℝ) :
    sampleQuadraticObj H_s b_s w = (1 / 2 : ℝ) * (w ⬝ᵥ (H_s *ᵥ w)) - b_s ⬝ᵥ w := by
  rfl

/-- Expected quadratic objective `f(w) = (1/2) wᵀ H w - bᵀ w`. -/
noncomputable def expectedQuadraticObj {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (b w : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (w ⬝ᵥ (H *ᵥ w)) - b ⬝ᵥ w

theorem expectedQuadraticObj_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    expectedQuadraticObj H b = fun w ↦ (1 / 2 : ℝ) * (w ⬝ᵥ (H *ᵥ w)) - b ⬝ᵥ w := by
  rfl

@[simp]
theorem expectedQuadraticObj_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (b w : Fin d → ℝ) :
    expectedQuadraticObj H b w = (1 / 2 : ℝ) * (w ⬝ᵥ (H *ᵥ w)) - b ⬝ᵥ w := by
  rfl

private lemma dot_mulVec_eq_sum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    w ⬝ᵥ (M *ᵥ w) = ∑ i : Fin d, ∑ j : Fin d, w i * (M i j * w j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Linearity of expectation relates `∫ ω, sampleQuadraticObj (H_samp ω) (b_samp ω) w ∂P`
to `expectedQuadraticObj H b w` when `H = 𝔼[H_samp]` and `b = 𝔼[b_samp]` entrywise. -/
theorem expectedQuadraticObj_eq_integral {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : MeasureTheory.Measure Ω) (H_samp : Ω → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (hH_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ H_samp ω i j) P)
    (hb_int : ∀ i, MeasureTheory.Integrable (fun ω ↦ b_samp ω i) P)
    (hH_mean : ∀ i j, ∫ ω, H_samp ω i j ∂P = H i j)
    (hb_mean : ∀ i, ∫ ω, b_samp ω i ∂P = b i) (w : Fin d → ℝ) :
    ∫ ω, sampleQuadraticObj (H_samp ω) (b_samp ω) w ∂P = expectedQuadraticObj H b w := by
  have hint0 : MeasureTheory.Integrable (fun ω ↦ w ⬝ᵥ (H_samp ω *ᵥ w)) P := by
    simp_rw [dot_mulVec_eq_sum]
    refine integrable_finset_sum' P _ _ fun i _ ↦ ?_
    refine integrable_finset_sum' P _ _ fun j _ ↦ ?_
    exact ((hH_int i j).mul_const (w j)).const_mul (w i)
  have hint1 : MeasureTheory.Integrable (fun ω ↦ (1 / 2 : ℝ) * (w ⬝ᵥ (H_samp ω *ᵥ w))) P :=
    hint0.const_mul (1 / 2 : ℝ)
  have hint2 : MeasureTheory.Integrable (fun ω ↦ b_samp ω ⬝ᵥ w) P := by
    simp_rw [dotProduct]
    exact integrable_finset_sum' P _ _ fun i _ ↦ (hb_int i).mul_const (w i)
  simp_rw [sampleQuadraticObj_apply]
  rw [MeasureTheory.integral_sub hint1 hint2, MeasureTheory.integral_const_mul]
  have hquad : ∫ ω, w ⬝ᵥ (H_samp ω *ᵥ w) ∂P = w ⬝ᵥ (H *ᵥ w) := by
    simp_rw [dot_mulVec_eq_sum]
    rw [integral_finset_sum' P _ _ fun i _ ↦ integrable_finset_sum' P _ _
      fun j _ ↦ ((hH_int i j).mul_const (w j)).const_mul (w i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum' P _ _ fun j _ ↦
      ((hH_int i j).mul_const (w j)).const_mul (w i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const, hH_mean i j]
  have hlin : ∫ ω, b_samp ω ⬝ᵥ w ∂P = b ⬝ᵥ w := by
    simp_rw [dotProduct]
    rw [integral_finset_sum' P _ _ fun i _ ↦ (hb_int i).mul_const (w i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_mul_const, hb_mean i]
  rw [hquad, hlin, expectedQuadraticObj_apply]

/-- When `H_s` is symmetric, the Euclidean gradient of `w ↦ sampleQuadraticObj H_s b_s w` on
`EuclideanSpace ℝ (Fin d)` is `H_s *ᵥ w - b_s`. -/
theorem hasGradientAt_sampleQuadraticObj {d : ℕ} {H_s : Matrix (Fin d) (Fin d) ℝ}
    (hHs : H_s.IsHermitian) (b_s : Fin d → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin d) ↦ sampleQuadraticObj H_s b_s w.ofLp)
      (WithLp.toLp 2 (H_s *ᵥ w₀.ofLp - b_s)) w₀ := by
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin H_s).toContinuousLinearMap
  have hA_apply : ∀ x : EuclideanSpace ℝ (Fin d), (A x).ofLp = H_s *ᵥ x.ofLp := by
    intro x
    change (Matrix.toLpLin 2 2 H_s x).ofLp = H_s *ᵥ x.ofLp
    rw [Matrix.toLpLin_apply]
  have hsymm : ∀ x y : EuclideanSpace ℝ (Fin d), ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := by
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hA_apply]
    rw [Matrix.dotProduct_mulVec]
    have hHtr : H_sᵀ = H_s := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hHs.eq
    rw [← Matrix.vecMul_transpose, hHtr, dotProduct_comm]
  have hderivA : HasFDerivAt A A w₀ := A.hasFDerivAt
  have hquad : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪w, A w⟫_ℝ)
      (innerSL ℝ (A w₀)) w₀ := by
    have hpair := (hasFDerivAt_id w₀).inner ℝ hderivA
    have hsm := hpair.const_mul (1 / 2 : ℝ)
    refine hsm.congr_fderiv ?_
    ext h
    simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
      smul_eq_mul, id_eq, fderivInnerCLM_apply, innerSL_apply_apply]
    rw [← hsymm w₀ h, real_inner_comm h (A w₀)]
    ring
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪WithLp.toLp 2 b_s, w⟫_ℝ)
      (innerSL ℝ (WithLp.toLp 2 b_s)) w₀ :=
    (innerSL ℝ (WithLp.toLp 2 b_s)).hasFDerivAt
  have hsub := hquad.sub hlin
  have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ sampleQuadraticObj H_s b_s w.ofLp) =
      fun w : EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ⟪w, A w⟫_ℝ - ⟪WithLp.toLp 2 b_s, w⟫_ℝ := by
    ext w
    simp only [sampleQuadraticObj_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      hA_apply]
    rw [dotProduct_comm (H_s *ᵥ w.ofLp) w.ofLp, dotProduct_comm w.ofLp b_s]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine hsub.congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sub, Pi.sub_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, ← inner_sub_left]
  congr 1

/-- Stochastic gradient noise vector `n_t = H w - b - (H_s w - b_s)`. -/
def noiseVec {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H_s : Matrix (Fin d) (Fin d) ℝ) (b_s w : Fin d → ℝ) : Fin d → ℝ :=
  H *ᵥ w - b - (H_s *ᵥ w - b_s)

theorem noiseVec_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    noiseVec H b = fun H_s b_s w ↦ H *ᵥ w - b - (H_s *ᵥ w - b_s) := by
  rfl

@[simp]
theorem noiseVec_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H_s : Matrix (Fin d) (Fin d) ℝ) (b_s w : Fin d → ℝ) :
    noiseVec H b H_s b_s w = H *ᵥ w - b - (H_s *ᵥ w - b_s) := by
  rfl

/-- Expected outer-product covariance matrix `𝔼[n_t n_tᵀ]` defined entrywise. -/
noncomputable def noiseCov {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : MeasureTheory.Measure Ω) (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H_samp : Ω → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → Fin d → ℝ)
    (w : Ω → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ ω, noiseVec H b (H_samp ω) (b_samp ω) (w ω) i *
      noiseVec H b (H_samp ω) (b_samp ω) (w ω) j ∂P

theorem noiseCov_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : MeasureTheory.Measure Ω) (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    noiseCov P H b = fun H_samp b_samp w ↦ Matrix.of fun i j ↦
      ∫ ω, noiseVec H b (H_samp ω) (b_samp ω) (w ω) i *
        noiseVec H b (H_samp ω) (b_samp ω) (w ω) j ∂P := by
  rfl

@[simp]
theorem noiseCov_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : MeasureTheory.Measure Ω) (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H_samp : Ω → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → Fin d → ℝ)
    (w : Ω → Fin d → ℝ) (i j : Fin d) :
    noiseCov P H b H_samp b_samp w i j =
      ∫ ω, noiseVec H b (H_samp ω) (b_samp ω) (w ω) i *
        noiseVec H b (H_samp ω) (b_samp ω) (w ω) j ∂P := by
  rfl

/-- The noise covariance matrix `noiseCov` is always symmetric (`IsHermitian`). -/
theorem noiseCov_isHermitian {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : MeasureTheory.Measure Ω) (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H_samp : Ω → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → Fin d → ℝ)
    (w : Ω → Fin d → ℝ) :
    (noiseCov P H b H_samp b_samp w).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, noiseCov_apply]
  congr 1 with ω
  ring

end ObjectiveAndNoise

/-! ### SGD and EMA iterates -/

section Iterates

/-- Standard SGD iterate sequence `w_0, w_1, ...` for quadratic samples `(H_samp t, b_samp t)`
and scalar learning rate schedule `η`. -/
def sgdIterate {d : ℕ} (H_samp : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : ℕ → Fin d → ℝ) (η : ℕ → ℝ) (w₀ : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => w₀
  | t + 1 =>
    let w := sgdIterate H_samp b_samp η w₀ t
    w - η t • (H_samp t *ᵥ w - b_samp t)

@[simp]
theorem sgdIterate_zero {d : ℕ} (H_samp : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : ℕ → Fin d → ℝ) (η : ℕ → ℝ) (w₀ : Fin d → ℝ) :
    sgdIterate H_samp b_samp η w₀ 0 = w₀ := by
  rfl

@[simp]
theorem sgdIterate_succ {d : ℕ} (H_samp : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : ℕ → Fin d → ℝ) (η : ℕ → ℝ) (w₀ : Fin d → ℝ) (t : ℕ) :
    sgdIterate H_samp b_samp η w₀ (t + 1) =
      sgdIterate H_samp b_samp η w₀ t -
        η t • (H_samp t *ᵥ sgdIterate H_samp b_samp η w₀ t - b_samp t) := by
  rfl

/-- Coordinate-wise SGD iterate sequence with step size `η t j` on coordinate `j`. -/
def sgdCoordIterate {d : ℕ} (H_samp : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : ℕ → Fin d → ℝ) (η : ℕ → Fin d → ℝ) (w₀ : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => w₀
  | t + 1 => fun j ↦
    let w := sgdCoordIterate H_samp b_samp η w₀ t
    w j - η t j * ((H_samp t *ᵥ w) j - b_samp t j)

@[simp]
theorem sgdCoordIterate_zero {d : ℕ} (H_samp : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : ℕ → Fin d → ℝ) (η : ℕ → Fin d → ℝ) (w₀ : Fin d → ℝ) :
    sgdCoordIterate H_samp b_samp η w₀ 0 = w₀ := by
  rfl

@[simp]
theorem sgdCoordIterate_succ {d : ℕ} (H_samp : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : ℕ → Fin d → ℝ) (η : ℕ → Fin d → ℝ) (w₀ : Fin d → ℝ) (t : ℕ) (j : Fin d) :
    sgdCoordIterate H_samp b_samp η w₀ (t + 1) j =
      sgdCoordIterate H_samp b_samp η w₀ t j -
        η t j * ((H_samp t *ᵥ sgdCoordIterate H_samp b_samp η w₀ t) j - b_samp t j) := by
  rfl

/-- `sgdIterate` coincides with `sgdCoordIterate` when `η` is constant across coordinates. -/
theorem sgdIterate_eq_sgdCoordIterate {d : ℕ} (H_samp : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : ℕ → Fin d → ℝ) (η : ℕ → ℝ) (w₀ : Fin d → ℝ) (t : ℕ) :
    sgdIterate H_samp b_samp η w₀ t = sgdCoordIterate H_samp b_samp (fun s _ ↦ η s) w₀ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    ext j
    simp [sgdIterate_succ, sgdCoordIterate_succ, ih]

/-- Exponential moving average (EMA) sequence `w̄_t = α w_t + (1 - α) w̄_{t-1}` with
`w̄_0 = α w_0`. -/
def emaIterate {d : ℕ} (α : ℝ) (w : ℕ → Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => α • w 0
  | t + 1 => α • w (t + 1) + (1 - α) • emaIterate α w t

@[simp]
theorem emaIterate_zero {d : ℕ} (α : ℝ) (w : ℕ → Fin d → ℝ) :
    emaIterate α w 0 = α • w 0 := by
  rfl

@[simp]
theorem emaIterate_succ {d : ℕ} (α : ℝ) (w : ℕ → Fin d → ℝ) (t : ℕ) :
    emaIterate α w (t + 1) = α • w (t + 1) + (1 - α) • emaIterate α w t := by
  rfl

end Iterates

/-! ### Hessian spectral extremes and dyadic eigenvalue bins -/

section HessianSpectrum

/-- Smallest eigenvalue `μ = λ_min(H)` of a Hermitian `d × d` real matrix (`0 < d`). -/
noncomputable def hessianMinEig {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

/-- Largest eigenvalue `L = λ_max(H)` of a Hermitian `d × d` real matrix (`0 < d`). -/
noncomputable def hessianMaxEig {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues

/-- Condition number `κ = L / μ`. -/
noncomputable def hessianCondNum {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : ℝ :=
  hessianMaxEig hH / hessianMinEig hH

theorem hessianMinEig_def {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    hessianMinEig hH = Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues := by
  rfl

theorem hessianMaxEig_def {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    hessianMaxEig hH = Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues := by
  rfl

theorem hessianCondNum_def {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    hessianCondNum hH = hessianMaxEig hH / hessianMinEig hH := by
  rfl

theorem hessianMinEig_le_eigenvalues {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (j : Fin d) :
    hessianMinEig hH ≤ hH.eigenvalues j := by
  rw [hessianMinEig_def]
  exact Finset.inf'_le _ (Finset.mem_univ j)

theorem eigenvalues_le_hessianMaxEig {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (j : Fin d) :
    hH.eigenvalues j ≤ hessianMaxEig hH := by
  rw [hessianMaxEig_def]
  exact Finset.le_sup' _ (Finset.mem_univ j)

theorem exists_eigenvalues_eq_hessianMinEig {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    ∃ j : Fin d, hH.eigenvalues j = hessianMinEig hH := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  exact ⟨j, hj.symm⟩

theorem exists_eigenvalues_eq_hessianMaxEig {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    ∃ j : Fin d, hH.eigenvalues j = hessianMaxEig hH := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hH.eigenvalues
  exact ⟨j, hj.symm⟩

theorem hessianMinEig_pos {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) :
    0 < hessianMinEig hH.1 := by
  obtain ⟨j, hj⟩ := exists_eigenvalues_eq_hessianMinEig hH.1
  simpa [← hj] using hH.eigenvalues_pos j

theorem hessianMinEig_le_hessianMaxEig {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    hessianMinEig hH ≤ hessianMaxEig hH := by
  let j₀ : Fin d := ⟨0, NeZero.pos d⟩
  exact (hessianMinEig_le_eigenvalues hH j₀).trans (eigenvalues_le_hessianMaxEig hH j₀)

theorem hessianMaxEig_pos {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) :
    0 < hessianMaxEig hH.1 :=
  lt_of_lt_of_le (hessianMinEig_pos hH) (hessianMinEig_le_hessianMaxEig hH.1)

theorem one_le_hessianCondNum {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) :
    1 ≤ hessianCondNum hH.1 := by
  rw [hessianCondNum_def, one_le_div (hessianMinEig_pos hH)]
  exact hessianMinEig_le_hessianMaxEig hH.1

/-- Number of dyadic eigenvalue intervals `I_max = max 1 ⌈log_2 κ⌉₊`. -/
noncomputable def eigencurveIntervalCount (κ : ℝ) : ℕ :=
  max 1 ⌈Real.logb 2 κ⌉₊

theorem eigencurveIntervalCount_def (κ : ℝ) :
    eigencurveIntervalCount κ = max 1 ⌈Real.logb 2 κ⌉₊ := by
  rfl

theorem eigencurveIntervalCount_pos (κ : ℝ) : 0 < eigencurveIntervalCount κ := by
  rw [eigencurveIntervalCount_def]
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem one_le_eigencurveIntervalCount (κ : ℝ) : 1 ≤ eigencurveIntervalCount κ :=
  eigencurveIntervalCount_pos κ

/-- When `1 ≤ κ`, `κ ≤ 2 ^ eigencurveIntervalCount κ`. -/
theorem condNum_le_two_pow_eigencurveIntervalCount {κ : ℝ} (hκ : 1 ≤ κ) :
    κ ≤ (2 : ℝ) ^ eigencurveIntervalCount κ := by
  have hlog : Real.logb 2 κ ≤ (eigencurveIntervalCount κ : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    rw [eigencurveIntervalCount_def]
    exact_mod_cast le_max_right 1 ⌈Real.logb 2 κ⌉₊
  have hle : Real.logb 2 κ ≤ Real.logb 2 ((2 : ℝ) ^ eigencurveIntervalCount κ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    exact hlog
  have hκpos : 0 < κ := lt_of_lt_of_le one_pos hκ
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ eigencurveIntervalCount κ := by positivity
  exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hκpos hpowpos).1 hle

/-- Repaired dyadic spectral bin `i`: half-open `[μ * 2^i, μ * 2^{i+1})` for `i + 1 < I_max`,
and closed `[μ * 2^i, μ * 2^{i+1}]` for `i + 1 = I_max` (or `I_max ≤ i + 1`). -/
def eigencurveBin (μ : ℝ) (I_max i : ℕ) (x : ℝ) : Prop :=
  μ * (2 : ℝ) ^ i ≤ x ∧
    if i + 1 < I_max then x < μ * (2 : ℝ) ^ (i + 1) else x ≤ μ * (2 : ℝ) ^ (i + 1)

theorem eigencurveBin_def (μ : ℝ) (I_max i : ℕ) (x : ℝ) :
    eigencurveBin μ I_max i x =
      (μ * (2 : ℝ) ^ i ≤ x ∧
        if i + 1 < I_max then x < μ * (2 : ℝ) ^ (i + 1) else x ≤ μ * (2 : ℝ) ^ (i + 1)) := by
  rfl

/-- Number of Hessian eigenvalues lying in bin `i`. -/
noncomputable def eigencurveBinCount {d : ℕ} (μ : ℝ) (eigenvalues : Fin d → ℝ)
    (I_max i : ℕ) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter (fun j ↦ eigencurveBin μ I_max i (eigenvalues j))).card

theorem eigencurveBinCount_def {d : ℕ} (μ : ℝ) (eigenvalues : Fin d → ℝ) (I_max i : ℕ) :
    eigencurveBinCount μ eigenvalues I_max i =
      let _ := Classical.propDecidable
      (Finset.univ.filter (fun j ↦ eigencurveBin μ I_max i (eigenvalues j))).card := by
  rfl

end HessianSpectrum

/-! ### Learning rate schedule definitions -/

section ScheduleDefs

/-- Inverse time decay schedule `η_t = 1 / (L + μ * t)`. -/
noncomputable def inverseTimeSchedule (L μ : ℝ) (t : ℕ) : ℝ :=
  1 / (L + μ * (t : ℝ))

theorem inverseTimeSchedule_def (L μ : ℝ) :
    inverseTimeSchedule L μ = fun t : ℕ ↦ 1 / (L + μ * (t : ℝ)) := by
  rfl

@[simp]
theorem inverseTimeSchedule_apply (L μ : ℝ) (t : ℕ) :
    inverseTimeSchedule L μ t = 1 / (L + μ * (t : ℝ)) := by
  rfl

/-- One-based inverse time decay schedule (`η_0 = 0`, `η_t = 1 / (L + μ * t)` for `t ≥ 1`). -/
noncomputable def inverseTimeSchedule₁ (L μ : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 0 else 1 / (L + μ * (t : ℝ))

@[simp]
theorem inverseTimeSchedule₁_zero (L μ : ℝ) :
    inverseTimeSchedule₁ L μ 0 = 0 := by
  rfl

@[simp]
theorem inverseTimeSchedule₁_succ (L μ : ℝ) (t : ℕ) :
    inverseTimeSchedule₁ L μ (t + 1) = 1 / (L + μ * (t + 1 : ℕ)) := by
  simp [inverseTimeSchedule₁]

/-- Breakpoint inverse learning rate `α_i = L + μ * ∑_{j=0}^{i-1} (bp (j + 1) - bp j) * 2^j`. -/
noncomputable def eigencurveAlpha (L μ : ℝ) (bp : ℕ → ℕ) (i : ℕ) : ℝ :=
  L + μ * ∑ j ∈ Finset.range i, ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j

theorem eigencurveAlpha_def (L μ : ℝ) (bp : ℕ → ℕ) (i : ℕ) :
    eigencurveAlpha L μ bp i =
      L + μ * ∑ j ∈ Finset.range i, ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j := by
  rfl

@[simp]
theorem eigencurveAlpha_zero (L μ : ℝ) (bp : ℕ → ℕ) :
    eigencurveAlpha L μ bp 0 = L := by
  simp [eigencurveAlpha]

theorem eigencurveAlpha_succ (L μ : ℝ) (bp : ℕ → ℕ) (i : ℕ) :
    eigencurveAlpha L μ bp (i + 1) =
      eigencurveAlpha L μ bp i + μ * ((bp (i + 1) - bp i : ℕ) : ℝ) * (2 : ℝ) ^ i := by
  simp [eigencurveAlpha, Finset.sum_range_succ, mul_add]
  ring

/-- Interval index `i ∈ {0, ..., I_max}` containing iteration `t` for monotone breakpoints
`bp`. -/
def eigencurveIntervalIndex (bp : ℕ → ℕ) (I_max t : ℕ) : ℕ :=
  ((Finset.range I_max).filter (fun i ↦ bp (i + 1) ≤ t)).card

theorem eigencurveIntervalIndex_def (bp : ℕ → ℕ) (I_max t : ℕ) :
    eigencurveIntervalIndex bp I_max t =
      ((Finset.range I_max).filter (fun i ↦ bp (i + 1) ≤ t)).card := by
  rfl

/-- Eigencurve piecewise inverse time decay schedule `η_t` defined on `[bp i, bp (i + 1))` for
`0 ≤ i < I_max` and extended monotonically past `bp I_max`. -/
noncomputable def eigencurveSchedule (L μ : ℝ) (bp : ℕ → ℕ) (I_max t : ℕ) : ℝ :=
  let i := eigencurveIntervalIndex bp I_max t
  1 / (eigencurveAlpha L μ bp i + (2 : ℝ) ^ i * μ * ((t - bp i : ℕ) : ℝ))

theorem eigencurveSchedule_def (L μ : ℝ) (bp : ℕ → ℕ) (I_max t : ℕ) :
    eigencurveSchedule L μ bp I_max t =
      let i := eigencurveIntervalIndex bp I_max t
      1 / (eigencurveAlpha L μ bp i + (2 : ℝ) ^ i * μ * ((t - bp i : ℕ) : ℝ)) := by
  rfl

/-- Ideal real-valued phase duration `Δ_{i+1} = (√s_i / ∑_{i'=0}^{I_max-1} √s_{i'}) * T`
from `eq:delta`. -/
noncomputable def eigencurveIdealDelta (s : ℕ → ℕ) (I_max T i : ℕ) : ℝ :=
  Real.sqrt (s i) / (∑ i' ∈ Finset.range I_max, Real.sqrt (s i')) * T

theorem eigencurveIdealDelta_def (s : ℕ → ℕ) (I_max T i : ℕ) :
    eigencurveIdealDelta s I_max T i =
      Real.sqrt (s i) / (∑ i' ∈ Finset.range I_max, Real.sqrt (s i')) * T := by
  rfl

/-- Step decay schedule of Ge et al. (2019) with stage length `B`: `η_0 = 0` and
`η_t = η₁ / 2^ℓ` on `1 + B * ℓ ≤ t ≤ B * (ℓ + 1)` (`ℓ = (t - 1) / B`). -/
noncomputable def geStepDecaySchedule (η₁ : ℝ) (B t : ℕ) : ℝ :=
  if t = 0 then 0 else η₁ / (2 : ℝ) ^ ((t - 1) / B)

theorem geStepDecaySchedule_def (η₁ : ℝ) (B t : ℕ) :
    geStepDecaySchedule η₁ B t = if t = 0 then 0 else η₁ / (2 : ℝ) ^ ((t - 1) / B) := by
  rfl

@[simp]
theorem geStepDecaySchedule_zero (η₁ : ℝ) (B : ℕ) :
    geStepDecaySchedule η₁ B 0 = 0 := by
  rfl

/-- Elastic Step Decay schedule (`sec:eigencurve_derivatives`): `η_t = η₀ / 2^k` when
`t ∈ [(1 - r^k) T, (1 - r^{k+1}) T)` for `r ∈ (0, 1)`. -/
noncomputable def elasticStepDecaySchedule (η₀ r : ℝ) (T t : ℕ) : ℝ :=
  if h : 0 < r ∧ r < 1 ∧ (t : ℝ) < (T : ℝ) then
    let _ := Classical.propDecidable
    let k := Nat.find (by
      have hr : r < 1 := h.2.1
      have hpos : 0 < 1 - (t : ℝ) / (T : ℝ) := by
        have hT : (0 : ℝ) < T := lt_of_le_of_lt (Nat.cast_nonneg t) h.2.2
        rw [sub_pos, div_lt_one hT]
        exact h.2.2
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos hr
      exact ⟨k, hk⟩ : ∃ k : ℕ, r ^ k < 1 - (t : ℝ) / (T : ℝ))
    η₀ / (2 : ℝ) ^ (k - 1)
  else 0

theorem elasticStepDecaySchedule_def (η₀ r : ℝ) (T t : ℕ) :
    elasticStepDecaySchedule η₀ r T t =
      if h : 0 < r ∧ r < 1 ∧ (t : ℝ) < (T : ℝ) then
        let _ := Classical.propDecidable
        let k := Nat.find (by
          have hr : r < 1 := h.2.1
          have hpos : 0 < 1 - (t : ℝ) / (T : ℝ) := by
            have hT : (0 : ℝ) < T := lt_of_le_of_lt (Nat.cast_nonneg t) h.2.2
            rw [sub_pos, div_lt_one hT]
            exact h.2.2
          obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos hr
          exact ⟨k, hk⟩ : ∃ k : ℕ, r ^ k < 1 - (t : ℝ) / (T : ℝ))
        η₀ / (2 : ℝ) ^ (k - 1)
      else 0 := by
  rfl

/-- Cosine-power Decay schedule (`sec:eigencurve_derivatives`):
`η_t = η_min + (η₀ - η_min) * ((1 / 2) * (1 + cos(t / t_max * π))) ^ α`. -/
noncomputable def cosinePowerSchedule (η₀ η_min α : ℝ) (t_max t : ℕ) : ℝ :=
  η_min + (η₀ - η_min) * ((1 / 2 : ℝ) * (1 + Real.cos ((t : ℝ) / (t_max : ℝ) * Real.pi))) ^ α

theorem cosinePowerSchedule_def (η₀ η_min α : ℝ) (t_max t : ℕ) :
    cosinePowerSchedule η₀ η_min α t_max t =
      η_min + (η₀ - η_min) *
        ((1 / 2 : ℝ) * (1 + Real.cos ((t : ℝ) / (t_max : ℝ) * Real.pi))) ^ α := by
  rfl

end ScheduleDefs

end Papers.arxiv_2110_14109
