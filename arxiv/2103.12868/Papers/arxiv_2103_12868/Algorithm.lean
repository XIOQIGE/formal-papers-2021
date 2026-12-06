module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer McDonald, Yingnan Cui, Joseph E.
   Gaudio, Anuradha M. Annaswamy, "A High-order Tuner for Accelerated Learning and Control",
   arXiv:2103.12868 (v1), https://arxiv.org/abs/2103.12868. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Process.Adapted

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-!
# High-Order Tuner Algorithm, Drift Constants, and Stochastic Model

This module formalizes the regularized high-order tuner (HOT) algorithm, its parameter
admissibility conditions, the quadratic Lyapunov function, the drift constants entering the
stochastic Lyapunov drift inequality, the stochastic regression model `HotStochasticModel`,
mean-square integrability and adaptedness of the iterates and Lyapunov process, and a
non-degenerate `Bool` probability-space witness.

## Main declarations

* `Papers.arxiv_2103_12868.HotParams`, `Papers.arxiv_2103_12868.HotParams.IsAdmissible`:
  gain triple `(μ, β, γ)` and step-size admissibility conditions together with derived scalar
  bounds (`γ_lt_one_div_sixteen`, `γ_le_β_div_eight`, `sqrt_γ_lt_one_fourth`).
* `Papers.arxiv_2103_12868.normFactor`, `outputModel`, `outputEstimate`, `outputError`,
  `lossFn`, `regObjective`, `noisyLossGrad`, `regGrad`, `thetaBar`, `thetaNext`, `varthetaNext`,
  `lyapV`: regression model, regularized objective, high-order tuner iterates, and Lyapunov
  function, with normalization bounds and `φ`-uniform affine norm bounds.
* `Papers.arxiv_2103_12868.driftC1`–`driftC5`, `driftCHat`, `driftThresholdK`, `expSetBoundK`:
  Lyapunov drift constants and threshold radii, including `driftThresholdK_spec`.
* `Papers.arxiv_2103_12868.HotStochasticModel`: stochastic linear regression model bundling the
  filtered probability space, noise conditional-moment bounds, and recursive tuner updates, with
  `memLp_θ`, `memLp_ϑ`, `integrable_lyapProcess`, `stronglyAdapted_lyapProcess`, and the
  non-degenerate two-point witness `witnessHotModel`.

## Source correspondence

* `arXiv:2103.12868v1` (`main.tex`).
* `Eq. (1)`–`Eq. (4)` (`main.tex:96–104`): noise conditional moment and boundedness assumptions
  in `HotStochasticModel`.
* `Eq. (5)`–`Eq. (8)` (`main.tex:107–122`): `outputModel`, `outputEstimate`, `outputError`,
  `lossFn`.
* `Eq. (11)` (`main.tex:158–161`), `Algorithm 1` (`main.tex:163–178`), `Eq. (12)`–`Eq. (16)`
  (`main.tex:183–192`): `normFactor`, `regObjective`, `noisyLossGrad`, `regGrad`, `thetaBar`,
  `thetaNext`, `varthetaNext`.
* `Theorem 4.1` (`main.tex:206–209`), `Eq. (17)` (`main.tex:212–215`), `Eq. (18)`
  (`main.tex:217–223`), `Eq. (22)` (`main.tex:253–264`), `Theorem 4.2` (`main.tex:281–284`):
  `HotParams.IsAdmissible`, `lyapV`, `driftC1`–`driftC5`, `driftCHat`, `driftThresholdK`, and
  `expSetBoundK`.

## Formalization Notes

None in the definitions formalized in this module. Note that the appendix (`Section 6`,
`main.tex:392–440`) uses the typo `\bar{\theta}_{k+1}` for `\bar{\theta}_k` from `Algorithm 1`,
which is resolved here by defining `thetaBar` directly at step `k`.
-/

public section

namespace Papers.arxiv_2103_12868

noncomputable section

open MeasureTheory
open scoped InnerProductSpace MeasureTheory ENNReal

/-! ## 1. Parameter Triple and Admissibility Bounds -/

/-- Gain triple `(μ, β, γ)` for the regularized high-order tuner: regularization weight `μ`,
momentum parameter `β`, and step-size gain `γ`. -/
@[ext]
structure HotParams where
  /-- Regularization parameter `μ`. -/
  μ : ℝ
  /-- Momentum/interpolation gain `β`. -/
  β : ℝ
  /-- Outer step-size gain `γ`. -/
  γ : ℝ

attribute [nolint defsWithUnderscore] HotParams.μ HotParams.β HotParams.γ

namespace HotParams

/-- Admissibility condition on the high-order tuner gains `(μ, β, γ)`: `0 < μ < 1`,
`0 < β < 1`, and `0 < γ ≤ β * (2 - β) / (16 + β ^ 2 + μ * ((57 * β + 1) / (16 * β)))`. -/
@[nolint defsWithUnderscore]
def IsAdmissible (p : HotParams) : Prop :=
  0 < p.μ ∧ p.μ < 1 ∧ 0 < p.β ∧ p.β < 1 ∧ 0 < p.γ ∧
    p.γ ≤ p.β * (2 - p.β) / (16 + p.β ^ 2 + p.μ * ((57 * p.β + 1) / (16 * p.β)))

theorem isAdmissible_def (p : HotParams) :
    p.IsAdmissible = (0 < p.μ ∧ p.μ < 1 ∧ 0 < p.β ∧ p.β < 1 ∧ 0 < p.γ ∧
      p.γ ≤ p.β * (2 - p.β) / (16 + p.β ^ 2 + p.μ * ((57 * p.β + 1) / (16 * p.β)))) := by
  unfold IsAdmissible; rfl

@[simp, grind =]
theorem isAdmissible_iff {p : HotParams} :
    p.IsAdmissible ↔ 0 < p.μ ∧ p.μ < 1 ∧ 0 < p.β ∧ p.β < 1 ∧ 0 < p.γ ∧
      p.γ ≤ p.β * (2 - p.β) / (16 + p.β ^ 2 + p.μ * ((57 * p.β + 1) / (16 * p.β))) := by
  unfold IsAdmissible; exact Iff.rfl

namespace IsAdmissible

variable {p : HotParams}

/-- Positivity of `p.μ` under admissibility. -/
theorem μ_pos (hp : p.IsAdmissible) : 0 < p.μ := hp.1
/-- Upper bound `p.μ < 1` under admissibility. -/
theorem μ_lt_one (hp : p.IsAdmissible) : p.μ < 1 := hp.2.1
/-- Positivity of `p.β` under admissibility. -/
theorem β_pos (hp : p.IsAdmissible) : 0 < p.β := hp.2.2.1
/-- Upper bound `p.β < 1` under admissibility. -/
theorem β_lt_one (hp : p.IsAdmissible) : p.β < 1 := hp.2.2.2.1
/-- Positivity of `p.γ` under admissibility. -/
theorem γ_pos (hp : p.IsAdmissible) : 0 < p.γ := hp.2.2.2.2.1

/-- Explicit gain upper bound on `p.γ` under admissibility. -/
theorem γ_le (hp : p.IsAdmissible) :
    p.γ ≤ p.β * (2 - p.β) / (16 + p.β ^ 2 + p.μ * ((57 * p.β + 1) / (16 * p.β))) :=
  hp.2.2.2.2.2

/-- Strict positivity of `1 - p.β` under admissibility. -/
theorem one_sub_β_pos (hp : p.IsAdmissible) : 0 < 1 - p.β := sub_pos.mpr hp.β_lt_one
/-- Strict positivity of `1 - p.μ` under admissibility. -/
theorem one_sub_μ_pos (hp : p.IsAdmissible) : 0 < 1 - p.μ := sub_pos.mpr hp.μ_lt_one

private lemma denom_gt_sixteen (hp : p.IsAdmissible) :
    16 < 16 + p.β ^ 2 + p.μ * ((57 * p.β + 1) / (16 * p.β)) := by
  have hβ := hp.β_pos
  have hμ := hp.μ_pos
  have hnum : 0 < 57 * p.β + 1 := by linarith
  have hden : 0 < 16 * p.β := by linarith
  have h3 : 0 < p.β ^ 2 + p.μ * ((57 * p.β + 1) / (16 * p.β)) := by positivity
  linarith

/-- Strict bound `p.γ < 1 / 16` under admissibility. -/
theorem γ_lt_one_div_sixteen (hp : p.IsAdmissible) : p.γ < 1 / 16 := by
  have hden := hp.denom_gt_sixteen
  have hnum : p.β * (2 - p.β) < 1 := by nlinarith [sq_pos_of_pos hp.one_sub_β_pos]
  calc
    p.γ ≤ p.β * (2 - p.β) / (16 + p.β ^ 2 + p.μ * ((57 * p.β + 1) / (16 * p.β))) := hp.γ_le
    _ < 1 / (16 + p.β ^ 2 + p.μ * ((57 * p.β + 1) / (16 * p.β))) :=
      div_lt_div_of_pos_right hnum (by linarith)
    _ < 1 / 16 := one_div_lt_one_div_of_lt (by norm_num) hden

/-- Step-size bound `p.γ ≤ p.β / 8` under admissibility. -/
theorem γ_le_β_div_eight (hp : p.IsAdmissible) : p.γ ≤ p.β / 8 := by
  have hden := hp.denom_gt_sixteen
  have hnum : p.β * (2 - p.β) < 2 * p.β := by nlinarith [hp.β_pos]
  have hdiv :
      p.β * (2 - p.β) / (16 + p.β ^ 2 + p.μ * ((57 * p.β + 1) / (16 * p.β))) <
        (2 * p.β) / 16 := by
    calc
      p.β * (2 - p.β) / (16 + p.β ^ 2 + p.μ * ((57 * p.β + 1) / (16 * p.β)))
          < (2 * p.β) / (16 + p.β ^ 2 + p.μ * ((57 * p.β + 1) / (16 * p.β))) :=
            div_lt_div_of_pos_right hnum (by linarith)
      _ < (2 * p.β) / 16 :=
            div_lt_div_of_pos_left (by linarith [hp.β_pos]) (by norm_num) hden
  linarith [hp.γ_le]

/-- Strict square-root bound `Real.sqrt p.γ < 1 / 4` under admissibility. -/
theorem sqrt_γ_lt_one_fourth (hp : p.IsAdmissible) : Real.sqrt p.γ < 1 / 4 := by
  have h := Real.sqrt_lt_sqrt hp.γ_pos.le hp.γ_lt_one_div_sixteen
  have hsq : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Strict positivity of `1 - p.γ` under admissibility. -/
theorem one_sub_γ_pos (hp : p.IsAdmissible) : 0 < 1 - p.γ := by
  linarith [hp.γ_lt_one_div_sixteen]

end IsAdmissible

end HotParams

/-! ## 2. Regression Model, High-Order Tuner Updates, and Lyapunov Function -/

section Algorithm

variable {N : ℕ}

/-- Regressor normalization factor `1 + ‖φ‖ ^ 2`. -/
@[nolint defsWithUnderscore]
def normFactor (φ : EuclideanSpace ℝ (Fin N)) : ℝ := 1 + ‖φ‖ ^ 2
theorem normFactor_def (φ : EuclideanSpace ℝ (Fin N)) : normFactor φ = 1 + ‖φ‖ ^ 2 := by
  unfold normFactor; rfl

/-- Noisy linear regression output `⟪φ, θStar⟫_ℝ + η`. -/
@[nolint defsWithUnderscore]
def outputModel (φ θStar : EuclideanSpace ℝ (Fin N)) (η : ℝ) : ℝ := ⟪φ, θStar⟫_ℝ + η
theorem outputModel_def (φ θStar : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    outputModel φ θStar η = ⟪φ, θStar⟫_ℝ + η := by
  unfold outputModel; rfl

/-- Estimated linear regression output `⟪θ, φ⟫_ℝ`. -/
@[nolint defsWithUnderscore]
def outputEstimate (φ θ : EuclideanSpace ℝ (Fin N)) : ℝ := ⟪θ, φ⟫_ℝ
theorem outputEstimate_def (φ θ : EuclideanSpace ℝ (Fin N)) :
    outputEstimate φ θ = ⟪θ, φ⟫_ℝ := by
  unfold outputEstimate; rfl

/-- Prediction output error `outputEstimate φ θ - outputModel φ θStar η`. -/
@[nolint defsWithUnderscore]
def outputError (φ θStar θ : EuclideanSpace ℝ (Fin N)) (η : ℝ) : ℝ :=
  outputEstimate φ θ - outputModel φ θStar η
theorem outputError_def (φ θStar θ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    outputError φ θStar θ η = outputEstimate φ θ - outputModel φ θStar η := by
  unfold outputError; rfl

/-- Characterization of `outputError` in terms of the parameter estimation error `θ - θStar`. -/
theorem outputError_eq (φ θStar θ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    outputError φ θStar θ η = ⟪θ - θStar, φ⟫_ℝ - η := by
  rw [outputError_def, outputEstimate_def, outputModel_def, inner_sub_left,
    real_inner_comm φ θStar]
  ring

/-- Instantaneous noise-free quadratic loss `(1 / 2) * (⟪θ - θStar, φ⟫_ℝ) ^ 2`. -/
@[nolint defsWithUnderscore]
def lossFn (φ θStar θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * (⟪θ - θStar, φ⟫_ℝ) ^ 2
theorem lossFn_def (φ θStar θ : EuclideanSpace ℝ (Fin N)) :
    lossFn φ θStar θ = (1 / 2 : ℝ) * (⟪θ - θStar, φ⟫_ℝ) ^ 2 := by
  unfold lossFn; rfl

/-- Regularized objective `lossFn φ θStar θ / normFactor φ + (p.μ / 2) * ‖θ - θ₀‖ ^ 2`. -/
@[nolint defsWithUnderscore]
def regObjective (p : HotParams) (φ θStar θ₀ θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  lossFn φ θStar θ / normFactor φ + (p.μ / 2) * ‖θ - θ₀‖ ^ 2
theorem regObjective_def (p : HotParams) (φ θStar θ₀ θ : EuclideanSpace ℝ (Fin N)) :
    regObjective p φ θStar θ₀ θ =
      lossFn φ θStar θ / normFactor φ + (p.μ / 2) * ‖θ - θ₀‖ ^ 2 := by
  unfold regObjective; rfl

/-- Noisy loss gradient `(⟪θ - θStar, φ⟫_ℝ - η) • φ`. -/
@[nolint defsWithUnderscore]
def noisyLossGrad (φ θStar θ : EuclideanSpace ℝ (Fin N)) (η : ℝ) : EuclideanSpace ℝ (Fin N) :=
  (⟪θ - θStar, φ⟫_ℝ - η) • φ
theorem noisyLossGrad_def (φ θStar θ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    noisyLossGrad φ θStar θ η = (⟪θ - θStar, φ⟫_ℝ - η) • φ := by
  unfold noisyLossGrad; rfl

/-- Regularized noisy gradient `(normFactor φ)⁻¹ • noisyLossGrad φ θStar θ η + p.μ • (θ - θ₀)`. -/
@[nolint defsWithUnderscore]
def regGrad (p : HotParams) (φ θStar θ₀ θ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  (normFactor φ)⁻¹ • noisyLossGrad φ θStar θ η + p.μ • (θ - θ₀)
theorem regGrad_def (p : HotParams) (φ θStar θ₀ θ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    regGrad p φ θStar θ₀ θ η =
      (normFactor φ)⁻¹ • noisyLossGrad φ θStar θ η + p.μ • (θ - θ₀) := by
  unfold regGrad; rfl

/-- Intermediate high-order tuner state `θ - (p.γ * p.β) • regGrad p φ θStar θ₀ θ η`. -/
@[nolint defsWithUnderscore]
def thetaBar (p : HotParams) (φ θStar θ₀ θ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  θ - (p.γ * p.β) • regGrad p φ θStar θ₀ θ η
theorem thetaBar_def (p : HotParams) (φ θStar θ₀ θ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    thetaBar p φ θStar θ₀ θ η = θ - (p.γ * p.β) • regGrad p φ θStar θ₀ θ η := by
  unfold thetaBar; rfl

/-- Next parameter estimate `θ_{k+1} = tb - p.β • (tb - ϑ)` with `tb = thetaBar ...`. -/
@[nolint defsWithUnderscore]
def thetaNext (p : HotParams) (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  let tb := thetaBar p φ θStar θ₀ θ η
  tb - p.β • (tb - ϑ)
theorem thetaNext_def (p : HotParams) (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    thetaNext p φ θStar θ₀ θ ϑ η =
      thetaBar p φ θStar θ₀ θ η - p.β • (thetaBar p φ θStar θ₀ θ η - ϑ) := by
  unfold thetaNext; rfl

/-- Next momentum parameter `ϑ_{k+1} = ϑ - p.γ • regGrad p φ θStar θ₀ (thetaNext ...) η`. -/
@[nolint defsWithUnderscore]
def varthetaNext (p : HotParams) (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  let tn := thetaNext p φ θStar θ₀ θ ϑ η
  ϑ - p.γ • regGrad p φ θStar θ₀ tn η
theorem varthetaNext_def (p : HotParams) (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    varthetaNext p φ θStar θ₀ θ ϑ η =
      ϑ - p.γ • regGrad p φ θStar θ₀ (thetaNext p φ θStar θ₀ θ ϑ η) η := by
  unfold varthetaNext; rfl

/-- Quadratic Lyapunov function `p.γ⁻¹ * ‖ϑ - θStar‖ ^ 2 + p.γ⁻¹ * ‖θ - ϑ‖ ^ 2`. -/
@[nolint defsWithUnderscore]
def lyapV (p : HotParams) (θStar θ ϑ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  p.γ⁻¹ * ‖ϑ - θStar‖ ^ 2 + p.γ⁻¹ * ‖θ - ϑ‖ ^ 2
theorem lyapV_def (p : HotParams) (θStar θ ϑ : EuclideanSpace ℝ (Fin N)) :
    lyapV p θStar θ ϑ = p.γ⁻¹ * ‖ϑ - θStar‖ ^ 2 + p.γ⁻¹ * ‖θ - ϑ‖ ^ 2 := by
  unfold lyapV; rfl

/-- Lower bound `1 ≤ normFactor φ`. -/
theorem one_le_normFactor (φ : EuclideanSpace ℝ (Fin N)) : 1 ≤ normFactor φ := by
  rw [normFactor_def]; linarith [sq_nonneg ‖φ‖]

/-- Strict positivity of `normFactor φ`. -/
theorem normFactor_pos (φ : EuclideanSpace ℝ (Fin N)) : 0 < normFactor φ :=
  lt_of_lt_of_le zero_lt_one (one_le_normFactor φ)

/-- Uniform bound `‖φ‖ ^ 2 / normFactor φ ≤ 1`. -/
theorem norm_sq_div_normFactor_le_one (φ : EuclideanSpace ℝ (Fin N)) :
    ‖φ‖ ^ 2 / normFactor φ ≤ 1 := by
  rw [div_le_one (normFactor_pos φ), normFactor_def]; linarith

/-- Uniform bound `‖φ‖ / normFactor φ ≤ 1 / 2`. -/
theorem norm_div_normFactor_le_half (φ : EuclideanSpace ℝ (Fin N)) :
    ‖φ‖ / normFactor φ ≤ 1 / 2 := by
  rw [div_le_div_iff₀ (normFactor_pos φ) (by norm_num), normFactor_def]
  nlinarith [sq_nonneg (‖φ‖ - 1)]

/-- Nonnegativity of `lyapV` whenever `0 ≤ p.γ`. -/
theorem lyapV_nonneg {p : HotParams} (hγ : 0 ≤ p.γ) (θStar θ ϑ : EuclideanSpace ℝ (Fin N)) :
    0 ≤ lyapV p θStar θ ϑ := by
  rw [lyapV_def]; have hinv : 0 ≤ p.γ⁻¹ := inv_nonneg.mpr hγ; positivity

/-- Upper bound on `‖ϑ - θStar‖` in terms of `Real.sqrt (p.γ * lyapV p θStar θ ϑ)`. -/
theorem norm_vartheta_sub_thetaStar_le {p : HotParams} (hγ : 0 < p.γ)
    (θStar θ ϑ : EuclideanSpace ℝ (Fin N)) :
    ‖ϑ - θStar‖ ≤ Real.sqrt (p.γ * lyapV p θStar θ ϑ) := by
  have hsq : ‖ϑ - θStar‖ ^ 2 ≤ p.γ * lyapV p θStar θ ϑ := by
    rw [lyapV_def, mul_add, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
    have hrem : 0 ≤ p.γ * (p.γ⁻¹ * ‖θ - ϑ‖ ^ 2) :=
      mul_nonneg hγ.le (mul_nonneg (inv_nonneg.mpr hγ.le) (sq_nonneg _))
    linarith
  calc ‖ϑ - θStar‖ = Real.sqrt (‖ϑ - θStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (p.γ * lyapV p θStar θ ϑ) := Real.sqrt_le_sqrt hsq

/-- Upper bound on `‖θ - ϑ‖` in terms of `Real.sqrt (p.γ * lyapV p θStar θ ϑ)`. -/
theorem norm_theta_sub_vartheta_le {p : HotParams} (hγ : 0 < p.γ)
    (θStar θ ϑ : EuclideanSpace ℝ (Fin N)) :
    ‖θ - ϑ‖ ≤ Real.sqrt (p.γ * lyapV p θStar θ ϑ) := by
  have hsq : ‖θ - ϑ‖ ^ 2 ≤ p.γ * lyapV p θStar θ ϑ := by
    rw [lyapV_def, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
    linarith [sq_nonneg ‖ϑ - θStar‖]
  calc ‖θ - ϑ‖ = Real.sqrt (‖θ - ϑ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (p.γ * lyapV p θStar θ ϑ) := Real.sqrt_le_sqrt hsq

/-- Uniform `φ`-independent norm bound on the normalized noisy loss gradient. -/
theorem norm_inv_normFactor_smul_noisyLossGrad_le (φ θStar θ : EuclideanSpace ℝ (Fin N))
    (η : ℝ) :
    ‖(normFactor φ)⁻¹ • noisyLossGrad φ θStar θ η‖ ≤ ‖θ - θStar‖ + (1 / 2 : ℝ) * |η| := by
  rw [noisyLossGrad_def, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv,
    abs_of_pos (normFactor_pos φ)]
  have hinner : |⟪θ - θStar, φ⟫_ℝ - η| ≤ ‖θ - θStar‖ * ‖φ‖ + |η| := by
    linarith [abs_sub (⟪θ - θStar, φ⟫_ℝ) η, abs_real_inner_le_norm (θ - θStar) φ]
  have hnf_inv_nonneg : 0 ≤ (normFactor φ)⁻¹ := inv_nonneg.mpr (normFactor_pos φ).le
  calc
    (normFactor φ)⁻¹ * |⟪θ - θStar, φ⟫_ℝ - η| * ‖φ‖
        ≤ (normFactor φ)⁻¹ * (‖θ - θStar‖ * ‖φ‖ + |η|) * ‖φ‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinner hnf_inv_nonneg) (norm_nonneg φ)
    _ = ‖θ - θStar‖ * (‖φ‖ ^ 2 / normFactor φ) + |η| * (‖φ‖ / normFactor φ) := by ring
    _ ≤ ‖θ - θStar‖ * 1 + |η| * (1 / 2 : ℝ) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (norm_sq_div_normFactor_le_one φ) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (norm_div_normFactor_le_half φ) (abs_nonneg η))
    _ = ‖θ - θStar‖ + (1 / 2 : ℝ) * |η| := by ring

/-- Uniform `φ`-independent affine norm bound on `regGrad`. -/
theorem norm_regGrad_le {p : HotParams} (hμ : 0 ≤ p.μ)
    (φ θStar θ₀ θ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    ‖regGrad p φ θStar θ₀ θ η‖ ≤
      (1 + p.μ) * ‖θ‖ + (1 / 2 : ℝ) * |η| + (‖θStar‖ + p.μ * ‖θ₀‖) := by
  rw [regGrad_def]
  have h1 := norm_inv_normFactor_smul_noisyLossGrad_le φ θStar θ η
  have h2 : ‖p.μ • (θ - θ₀)‖ ≤ p.μ * (‖θ‖ + ‖θ₀‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
    exact mul_le_mul_of_nonneg_left (norm_sub_le θ θ₀) hμ
  have hsub := norm_sub_le θ θStar
  calc ‖(normFactor φ)⁻¹ • noisyLossGrad φ θStar θ η + p.μ • (θ - θ₀)‖
      ≤ ‖(normFactor φ)⁻¹ • noisyLossGrad φ θStar θ η‖ + ‖p.μ • (θ - θ₀)‖ := norm_add_le _ _
    _ ≤ (1 + p.μ) * ‖θ‖ + (1 / 2 : ℝ) * |η| + (‖θStar‖ + p.μ * ‖θ₀‖) := by linarith

/-- Uniform `φ`-independent affine norm bound on `thetaBar`. -/
theorem norm_thetaBar_le {p : HotParams} (hp : p.IsAdmissible)
    (φ θStar θ₀ θ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    ‖thetaBar p φ θStar θ₀ θ η‖ ≤
      (1 + p.γ * p.β * (1 + p.μ)) * ‖θ‖ + (p.γ * p.β / 2) * |η| +
        p.γ * p.β * (‖θStar‖ + p.μ * ‖θ₀‖) := by
  rw [thetaBar_def]
  have hγβ : 0 ≤ p.γ * p.β := mul_nonneg hp.γ_pos.le hp.β_pos.le
  have hreg := norm_regGrad_le hp.μ_pos.le φ θStar θ₀ θ η
  calc ‖θ - (p.γ * p.β) • regGrad p φ θStar θ₀ θ η‖
      ≤ ‖θ‖ + ‖(p.γ * p.β) • regGrad p φ θStar θ₀ θ η‖ := norm_sub_le _ _
    _ = ‖θ‖ + (p.γ * p.β) * ‖regGrad p φ θStar θ₀ θ η‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγβ]
    _ ≤ ‖θ‖ + (p.γ * p.β) *
          ((1 + p.μ) * ‖θ‖ + (1 / 2 : ℝ) * |η| + (‖θStar‖ + p.μ * ‖θ₀‖)) := by gcongr
    _ = (1 + p.γ * p.β * (1 + p.μ)) * ‖θ‖ + (p.γ * p.β / 2) * |η| +
          p.γ * p.β * (‖θStar‖ + p.μ * ‖θ₀‖) := by ring

/-- Uniform `φ`-independent affine norm bound on `thetaNext`. -/
theorem norm_thetaNext_le {p : HotParams} (hp : p.IsAdmissible)
    (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    ‖thetaNext p φ θStar θ₀ θ ϑ η‖ ≤
      (1 + p.γ * p.β * (1 + p.μ)) * ‖θ‖ + p.β * ‖ϑ‖ + (p.γ * p.β / 2) * |η| +
        p.γ * p.β * (‖θStar‖ + p.μ * ‖θ₀‖) := by
  rw [thetaNext_def]
  set tb := thetaBar p φ θStar θ₀ θ η
  have hlin : tb - p.β • (tb - ϑ) = (1 - p.β) • tb + p.β • ϑ := by
    ext i; simp [sub_eq_add_neg, smul_eq_mul]; ring
  rw [hlin]
  have htb := norm_thetaBar_le hp φ θStar θ₀ θ η
  calc ‖(1 - p.β) • tb + p.β • ϑ‖
      ≤ ‖(1 - p.β) • tb‖ + ‖p.β • ϑ‖ := norm_add_le _ _
    _ = (1 - p.β) * ‖tb‖ + p.β * ‖ϑ‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hp.one_sub_β_pos, abs_of_pos hp.β_pos]
    _ ≤ 1 * ‖tb‖ + p.β * ‖ϑ‖ := by gcongr; linarith [hp.β_pos]
    _ ≤ (1 + p.γ * p.β * (1 + p.μ)) * ‖θ‖ + p.β * ‖ϑ‖ + (p.γ * p.β / 2) * |η| +
          p.γ * p.β * (‖θStar‖ + p.μ * ‖θ₀‖) := by linarith

/-- Uniform `φ`-independent affine norm bound on `varthetaNext` in terms of `ϑ`, `thetaNext`, and
`η`. -/
theorem norm_varthetaNext_le {p : HotParams} (hp : p.IsAdmissible)
    (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    ‖varthetaNext p φ θStar θ₀ θ ϑ η‖ ≤
      ‖ϑ‖ + p.γ * ((1 + p.μ) * ‖thetaNext p φ θStar θ₀ θ ϑ η‖ +
        (1 / 2 : ℝ) * |η| + (‖θStar‖ + p.μ * ‖θ₀‖)) := by
  rw [varthetaNext_def]
  have hreg := norm_regGrad_le hp.μ_pos.le φ θStar θ₀ (thetaNext p φ θStar θ₀ θ ϑ η) η
  calc ‖ϑ - p.γ • regGrad p φ θStar θ₀ (thetaNext p φ θStar θ₀ θ ϑ η) η‖
      ≤ ‖ϑ‖ + ‖p.γ • regGrad p φ θStar θ₀ (thetaNext p φ θStar θ₀ θ ϑ η) η‖ := norm_sub_le _ _
    _ = ‖ϑ‖ + p.γ * ‖regGrad p φ θStar θ₀ (thetaNext p φ θStar θ₀ θ ϑ η) η‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp.γ_pos]
    _ ≤ ‖ϑ‖ + p.γ * ((1 + p.μ) * ‖thetaNext p φ θStar θ₀ θ ϑ η‖ +
          (1 / 2 : ℝ) * |η| + (‖θStar‖ + p.μ * ‖θ₀‖)) := by gcongr; exact hp.γ_pos.le

end Algorithm

/-! ## 3. Drift Constants and Threshold Radii -/

section DriftConstants

variable {N : ℕ}

/-- Linear Lyapunov decay coefficient `(10 / 16) * p.μ * p.γ * p.β`. -/
@[nolint defsWithUnderscore]
def driftC1 (p : HotParams) : ℝ := (10 / 16 : ℝ) * p.μ * p.γ * p.β
theorem driftC1_def (p : HotParams) : driftC1 p = (10 / 16 : ℝ) * p.μ * p.γ * p.β := by
  unfold driftC1; rfl

/-- Square-root drift coefficient `(19609 / 6144) * dMax`. -/
@[nolint defsWithUnderscore]
def driftC2 (dMax : ℝ) : ℝ := (19609 / 6144 : ℝ) * dMax
theorem driftC2_def (dMax : ℝ) : driftC2 dMax = (19609 / 6144 : ℝ) * dMax := by
  unfold driftC2; rfl

/-- Regularization offset constant `p.μ * ((3570 * p.β + 896) / (224 * p.β)) * ‖θStar - θ₀‖ ^ 2`. -/
@[nolint defsWithUnderscore]
def driftC3 (p : HotParams) (θStar θ₀ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  p.μ * ((3570 * p.β + 896) / (224 * p.β)) * ‖θStar - θ₀‖ ^ 2
theorem driftC3_def (p : HotParams) (θStar θ₀ : EuclideanSpace ℝ (Fin N)) :
    driftC3 p θStar θ₀ = p.μ * ((3570 * p.β + 896) / (224 * p.β)) * ‖θStar - θ₀‖ ^ 2 := by
  unfold driftC3; rfl

/-- First-moment noise offset constant in the Lyapunov drift inequality. -/
@[nolint defsWithUnderscore]
def driftC4 (dMax : ℝ) (θStar θ₀ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (67 / 256 : ℝ) * dMax * ‖θ₀‖ + (1 / 8 : ℝ) * dMax * ‖θStar - θ₀‖ +
    (15001 / 1536 : ℝ) * dMax * ‖θStar‖
theorem driftC4_def (dMax : ℝ) (θStar θ₀ : EuclideanSpace ℝ (Fin N)) :
    driftC4 dMax θStar θ₀ =
      (67 / 256 : ℝ) * dMax * ‖θ₀‖ + (1 / 8 : ℝ) * dMax * ‖θStar - θ₀‖ +
        (15001 / 1536 : ℝ) * dMax * ‖θStar‖ := by
  unfold driftC4; rfl

/-- Second-moment noise variance offset constant in the Lyapunov drift inequality. -/
@[nolint defsWithUnderscore]
def driftC5 (p : HotParams) (σMaxSq : ℝ) : ℝ :=
  4 * p.γ * p.β * σMaxSq * |1 - (3 / 2 : ℝ) * p.β| +
    2 * (1 - p.β) * p.γ * p.β * σMaxSq + 2 * p.γ * σMaxSq
theorem driftC5_def (p : HotParams) (σMaxSq : ℝ) :
    driftC5 p σMaxSq =
      4 * p.γ * p.β * σMaxSq * |1 - (3 / 2 : ℝ) * p.β| +
        2 * (1 - p.β) * p.γ * p.β * σMaxSq + 2 * p.γ * σMaxSq := by
  unfold driftC5; rfl

/-- Total constant offset `driftC3 + driftC4 + driftC5` in the Lyapunov drift inequality. -/
@[nolint defsWithUnderscore]
def driftCHat (p : HotParams) (dMax σMaxSq : ℝ) (θStar θ₀ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  driftC3 p θStar θ₀ + driftC4 dMax θStar θ₀ + driftC5 p σMaxSq
theorem driftCHat_def (p : HotParams) (dMax σMaxSq : ℝ)
    (θStar θ₀ : EuclideanSpace ℝ (Fin N)) :
    driftCHat p dMax σMaxSq θStar θ₀ =
      driftC3 p θStar θ₀ + driftC4 dMax θStar θ₀ + driftC5 p σMaxSq := by
  unfold driftCHat; rfl

/-- Largest positive root of `-c₁ * x + c₂ * Real.sqrt x + cHat = 0`. -/
@[nolint defsWithUnderscore]
def driftThresholdK (c₁ c₂ cHat : ℝ) : ℝ :=
  (c₂ ^ 2 + 2 * c₁ * cHat + Real.sqrt (c₂ ^ 4 + 4 * c₁ * c₂ ^ 2 * cHat)) / (2 * c₁ ^ 2)
theorem driftThresholdK_def (c₁ c₂ cHat : ℝ) :
    driftThresholdK c₁ c₂ cHat =
      (c₂ ^ 2 + 2 * c₁ * cHat + Real.sqrt (c₂ ^ 4 + 4 * c₁ * c₂ ^ 2 * cHat)) /
        (2 * c₁ ^ 2) := by
  unfold driftThresholdK; rfl

/-- Compact-set radius `max (c₂ ^ 2 / (α - c₁) ^ 2) (cHat / α)` for exponential convergence. -/
@[nolint defsWithUnderscore]
def expSetBoundK (c₁ c₂ cHat α : ℝ) : ℝ := max (c₂ ^ 2 / (α - c₁) ^ 2) (cHat / α)
theorem expSetBoundK_def (c₁ c₂ cHat α : ℝ) :
    expSetBoundK c₁ c₂ cHat α = max (c₂ ^ 2 / (α - c₁) ^ 2) (cHat / α) := by
  unfold expSetBoundK; rfl

/-- Strict positivity of `driftC1 p` under admissibility. -/
theorem driftC1_pos {p : HotParams} (hp : p.IsAdmissible) : 0 < driftC1 p := by
  rw [driftC1_def]; have hμ := hp.μ_pos; have hγ := hp.γ_pos; have hβ := hp.β_pos; positivity

/-- Upper bound `driftC1 p < 1` under admissibility. -/
theorem driftC1_lt_one {p : HotParams} (hp : p.IsAdmissible) : driftC1 p < 1 := by
  rw [driftC1_def]
  have hμγ : p.μ * p.γ < 1 / 16 := by
    simpa using mul_lt_mul'' hp.μ_lt_one hp.γ_lt_one_div_sixteen hp.μ_pos.le hp.γ_pos.le
  have hμγβ : p.μ * p.γ * p.β < 1 / 16 := by
    simpa using mul_lt_mul'' hμγ hp.β_lt_one (mul_nonneg hp.μ_pos.le hp.γ_pos.le) hp.β_pos.le
  linarith

/-- Nonnegativity of `driftC2 dMax` when `0 ≤ dMax`. -/
theorem driftC2_nonneg {dMax : ℝ} (hd : 0 ≤ dMax) : 0 ≤ driftC2 dMax := by
  rw [driftC2_def]; positivity

/-- Nonnegativity of `driftC3` under admissibility. -/
theorem driftC3_nonneg {p : HotParams} (hp : p.IsAdmissible)
    (θStar θ₀ : EuclideanSpace ℝ (Fin N)) : 0 ≤ driftC3 p θStar θ₀ := by
  rw [driftC3_def]; have hμ := hp.μ_pos; have hβ := hp.β_pos; positivity

/-- Nonnegativity of `driftC4` when `0 ≤ dMax`. -/
theorem driftC4_nonneg {dMax : ℝ} (hd : 0 ≤ dMax) (θStar θ₀ : EuclideanSpace ℝ (Fin N)) :
    0 ≤ driftC4 dMax θStar θ₀ := by
  rw [driftC4_def]; positivity

/-- Nonnegativity of `driftC5` under admissibility when `0 ≤ σMaxSq`. -/
theorem driftC5_nonneg {p : HotParams} (hp : p.IsAdmissible) {σMaxSq : ℝ} (hσ : 0 ≤ σMaxSq) :
    0 ≤ driftC5 p σMaxSq := by
  rw [driftC5_def]
  have hγ := hp.γ_pos.le; have hβ := hp.β_pos.le; have h1β := hp.one_sub_β_pos.le
  positivity

/-- Nonnegativity of `driftCHat` under admissibility when `0 ≤ dMax` and `0 ≤ σMaxSq`. -/
theorem driftCHat_nonneg {p : HotParams} (hp : p.IsAdmissible) {dMax σMaxSq : ℝ}
    (hd : 0 ≤ dMax) (hσ : 0 ≤ σMaxSq) (θStar θ₀ : EuclideanSpace ℝ (Fin N)) :
    0 ≤ driftCHat p dMax σMaxSq θStar θ₀ := by
  rw [driftCHat_def]
  exact add_nonneg (add_nonneg (driftC3_nonneg hp θStar θ₀) (driftC4_nonneg hd θStar θ₀))
    (driftC5_nonneg hp hσ)

/-- Nonnegativity of `driftThresholdK c₁ c₂ cHat` for `0 < c₁` and `0 ≤ cHat`. -/
theorem driftThresholdK_nonneg {c₁ c₂ cHat : ℝ} (hc1 : 0 < c₁) (hcH : 0 ≤ cHat) :
    0 ≤ driftThresholdK c₁ c₂ cHat := by
  rw [driftThresholdK_def]; positivity

/-- Quadratic root identity `-c₁ * K + c₂ * Real.sqrt K + cHat = 0` for
`K = driftThresholdK c₁ c₂ cHat`. -/
theorem driftThresholdK_spec {c₁ c₂ cHat : ℝ} (hc1 : 0 < c₁) (hc2 : 0 ≤ c₂) (hcH : 0 ≤ cHat) :
    -c₁ * driftThresholdK c₁ c₂ cHat + c₂ * Real.sqrt (driftThresholdK c₁ c₂ cHat) +
      cHat = 0 := by
  set r := Real.sqrt (c₂ ^ 2 + 4 * c₁ * cHat)
  set s := (c₂ + r) / (2 * c₁)
  have hr_sq : r ^ 2 = c₂ ^ 2 + 4 * c₁ * cHat := Real.sq_sqrt (by positivity)
  have hs_nonneg : 0 ≤ s := by positivity
  have hc2r : c₂ * r = Real.sqrt (c₂ ^ 4 + 4 * c₁ * c₂ ^ 2 * cHat) := by
    calc c₂ * r = Real.sqrt (c₂ ^ 2) * Real.sqrt (c₂ ^ 2 + 4 * c₁ * cHat) := by
          rw [Real.sqrt_sq hc2]
      _ = Real.sqrt (c₂ ^ 2 * (c₂ ^ 2 + 4 * c₁ * cHat)) :=
          (Real.sqrt_mul (sq_nonneg c₂) _).symm
      _ = Real.sqrt (c₂ ^ 4 + 4 * c₁ * c₂ ^ 2 * cHat) := by ring_nf
  have hs_sq : s ^ 2 = driftThresholdK c₁ c₂ cHat := by
    rw [driftThresholdK_def]
    calc s ^ 2 = (c₂ ^ 2 + 2 * (c₂ * r) + r ^ 2) / (4 * c₁ ^ 2) := by dsimp [s]; ring
      _ = (c₂ ^ 2 + 2 * Real.sqrt (c₂ ^ 4 + 4 * c₁ * c₂ ^ 2 * cHat) +
            (c₂ ^ 2 + 4 * c₁ * cHat)) / (4 * c₁ ^ 2) := by rw [hc2r, hr_sq]
      _ = (c₂ ^ 2 + 2 * c₁ * cHat + Real.sqrt (c₂ ^ 4 + 4 * c₁ * c₂ ^ 2 * cHat)) /
            (2 * c₁ ^ 2) := by ring
  have hsqrt : Real.sqrt (driftThresholdK c₁ c₂ cHat) = s := by
    rw [← hs_sq, Real.sqrt_sq hs_nonneg]
  rw [hsqrt, ← hs_sq]
  calc -c₁ * s ^ 2 + c₂ * s + cHat = (c₂ ^ 2 + 4 * c₁ * cHat - r ^ 2) / (4 * c₁) := by
        dsimp [s]; field_simp [hc1.ne']; ring
    _ = 0 := by rw [hr_sq]; ring

/-- Nonnegativity of `expSetBoundK c₁ c₂ cHat α`. -/
theorem expSetBoundK_nonneg (c₁ c₂ cHat α : ℝ) : 0 ≤ expSetBoundK c₁ c₂ cHat α := by
  rw [expSetBoundK_def]; exact le_max_of_le_left (by positivity)

end DriftConstants

/-! ## 4. Stochastic Linear Regression Model and L² Integrability -/

/-- Stochastic linear regression model driven by the high-order tuner on a filtered probability
space `(Ω, mΩ, P, ℱ)`. -/
structure HotStochasticModel (N : ℕ) (Ω : Type*) where
  /-- Ambient measurable space structure on `Ω`. -/
  mΩ : MeasurableSpace Ω
  /-- Ambient measure on `(Ω, mΩ)`. -/
  P : Measure[mΩ] Ω
  /-- Probability-measure witness for `P`. -/
  prob : IsProbabilityMeasure P
  /-- Filtration `(ℱ_k)_{k ≥ 0}` on `(Ω, mΩ)`. -/
  ℱ : Filtration ℕ mΩ
  /-- High-order tuner gain parameters `(μ, β, γ)`. -/
  params : HotParams
  /-- Admissibility witness for `params`. -/
  params_admissible : params.IsAdmissible
  /-- Unknown true parameter vector `θ^*`. -/
  θStar : EuclideanSpace ℝ (Fin N)
  /-- Regularization center `θ₀`. -/
  θ₀ : EuclideanSpace ℝ (Fin N)
  /-- Adapted regressor sequence `φ_k`. -/
  φ : ℕ → Ω → EuclideanSpace ℝ (Fin N)
  /-- Strong adaptedness of `φ` to `ℱ`. -/
  φ_adapted : StronglyAdapted ℱ φ
  /-- Additive observation noise process `η_k`. -/
  η : ℕ → Ω → ℝ
  /-- Conditional bias process `d_k`. -/
  d : ℕ → Ω → ℝ
  /-- Conditional second-moment process `σ_k^2`. -/
  σSq : ℕ → Ω → ℝ
  /-- Almost-sure uniform bound `dMax` on `|d_k|`. -/
  dMax : ℝ
  /-- Almost-sure uniform bound `σMaxSq` on `σ_k^2`. -/
  σMaxSq : ℝ
  /-- Square-integrability of `η_k` at every step. -/
  η_memLp : ∀ k, MemLp (η k) 2 P
  /-- Conditional first-moment identity `E[η_{k+1} | ℱ_k] = d_{k+1}` a.s. -/
  condExp_η : ∀ k, P[η (k + 1) | ℱ k] =ᵐ[P] d (k + 1)
  /-- Conditional second-moment identity `E[η_{k+1}^2 | ℱ_k] = σ_{k+1}^2` a.s. -/
  condExp_η_sq : ∀ k, P[fun ω ↦ (η (k + 1) ω) ^ 2 | ℱ k] =ᵐ[P] σSq (k + 1)
  /-- Almost-sure upper bound `|d_k| ≤ dMax`. -/
  abs_d_le : ∀ k, ∀ᵐ ω ∂P, |d k ω| ≤ dMax
  /-- Almost-sure upper bound `σ_k^2 ≤ σMaxSq`. -/
  σSq_le : ∀ k, ∀ᵐ ω ∂P, σSq k ω ≤ σMaxSq
  /-- Primary parameter estimate sequence `θ_k`. -/
  θ : ℕ → Ω → EuclideanSpace ℝ (Fin N)
  /-- Momentum parameter estimate sequence `ϑ_k`. -/
  ϑ : ℕ → Ω → EuclideanSpace ℝ (Fin N)
  /-- Square-integrability of the initial estimate `θ_0`. -/
  θ_init_L2 : MemLp (θ 0) 2 P
  /-- Square-integrability of the initial momentum state `ϑ_0`. -/
  ϑ_init_L2 : MemLp (ϑ 0) 2 P
  /-- Strong adaptedness of `θ` to `ℱ`. -/
  θ_adapted : StronglyAdapted ℱ θ
  /-- Strong adaptedness of `ϑ` to `ℱ`. -/
  ϑ_adapted : StronglyAdapted ℱ ϑ
  /-- One-step recursion for `θ_{k+1}`. -/
  θ_succ : ∀ k ω,
    θ (k + 1) ω = thetaNext params (φ k ω) θStar θ₀ (θ k ω) (ϑ k ω) (η (k + 1) ω)
  /-- One-step recursion for `ϑ_{k+1}`. -/
  ϑ_succ : ∀ k ω,
    ϑ (k + 1) ω = varthetaNext params (φ k ω) θStar θ₀ (θ k ω) (ϑ k ω) (η (k + 1) ω)

attribute [nolint defsWithUnderscore]
  HotStochasticModel.mΩ HotStochasticModel.P HotStochasticModel.ℱ HotStochasticModel.params
  HotStochasticModel.θStar HotStochasticModel.θ₀ HotStochasticModel.φ HotStochasticModel.η
  HotStochasticModel.d HotStochasticModel.σSq HotStochasticModel.dMax HotStochasticModel.σMaxSq
  HotStochasticModel.θ HotStochasticModel.ϑ

namespace HotStochasticModel

variable {N : ℕ} {Ω : Type*}

/-- Lyapunov process `V_k(ω) = lyapV M.params M.θStar (M.θ k ω) (M.ϑ k ω)`. -/
@[nolint defsWithUnderscore]
def lyapProcess (M : HotStochasticModel N Ω) (k : ℕ) (ω : Ω) : ℝ :=
  lyapV M.params M.θStar (M.θ k ω) (M.ϑ k ω)
theorem lyapProcess_def (M : HotStochasticModel N Ω) (k : ℕ) (ω : Ω) :
    M.lyapProcess k ω = lyapV M.params M.θStar (M.θ k ω) (M.ϑ k ω) := by
  unfold lyapProcess; rfl

/-- Pointwise nonnegativity of `M.lyapProcess`. -/
theorem lyapProcess_nonneg (M : HotStochasticModel N Ω) (k : ℕ) (ω : Ω) :
    0 ≤ M.lyapProcess k ω :=
  lyapV_nonneg M.params_admissible.γ_pos.le M.θStar (M.θ k ω) (M.ϑ k ω)

/-- Nonnegativity of `M.dMax`, deduced from the almost-sure bound `|M.d 0 ω| ≤ M.dMax`. -/
theorem dMax_nonneg (M : HotStochasticModel N Ω) : 0 ≤ M.dMax := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  exact Filter.eventually_const.mp ((M.abs_d_le 0).mono fun _ hω ↦ (abs_nonneg _).trans hω)

/-- Nonnegativity of `M.σMaxSq`, deduced from conditional nonnegativity of `E[η_1^2 | ℱ_0]`. -/
theorem σMaxSq_nonneg (M : HotStochasticModel N Ω) : 0 ≤ M.σMaxSq := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  have hnn : 0 ≤ᵐ[M.P] M.P[fun ω ↦ (M.η 1 ω) ^ 2 | M.ℱ 0] :=
    condExp_nonneg (ae_of_all M.P fun ω ↦ sq_nonneg (M.η 1 ω))
  have h_ae : ∀ᵐ _ ∂M.P, 0 ≤ M.σMaxSq := by
    filter_upwards [hnn, M.condExp_η_sq 0, M.σSq_le 1] with ω h0 heq hle
    exact le_trans (heq ▸ h0) hle
  exact Filter.eventually_const.mp h_ae

private theorem memLp_θ_ϑ (M : HotStochasticModel N Ω) :
    ∀ k, MemLp (M.θ k) 2 M.P ∧ MemLp (M.ϑ k) 2 M.P := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  intro k
  induction k with
  | zero => exact ⟨M.θ_init_L2, M.ϑ_init_L2⟩
  | succ k ih =>
    rcases ih with ⟨hθ, hϑ⟩
    have hp := M.params_admissible
    set cConst : ℝ := M.params.γ * M.params.β * (‖M.θStar‖ + M.params.μ * ‖M.θ₀‖)
    let gθ : Ω → ℝ := fun ω ↦
      (1 + M.params.γ * M.params.β * (1 + M.params.μ)) * ‖M.θ k ω‖ + M.params.β * ‖M.ϑ k ω‖ +
        (M.params.γ * M.params.β / 2) * ‖M.η (k + 1) ω‖ + cConst
    have hgθ : MemLp gθ 2 M.P :=
      (((hθ.norm.const_mul _).add (hϑ.norm.const_mul _)).add
        ((M.η_memLp (k + 1)).norm.const_mul _)).add (memLp_const cConst)
    have hθ_succ_L2 : MemLp (M.θ (k + 1)) 2 M.P := by
      refine hgθ.mono' (M.θ_adapted.stronglyMeasurable (i := k + 1)).aestronglyMeasurable
        (ae_of_all M.P fun ω ↦ ?_)
      rw [M.θ_succ k ω]
      exact norm_thetaNext_le hp (M.φ k ω) M.θStar M.θ₀ (M.θ k ω) (M.ϑ k ω) (M.η (k + 1) ω)
    set cConst' : ℝ := M.params.γ * (‖M.θStar‖ + M.params.μ * ‖M.θ₀‖)
    let gϑ : Ω → ℝ := fun ω ↦
      ‖M.ϑ k ω‖ + (M.params.γ * (1 + M.params.μ)) * ‖M.θ (k + 1) ω‖ +
        (M.params.γ / 2) * ‖M.η (k + 1) ω‖ + cConst'
    have hgϑ : MemLp gϑ 2 M.P :=
      ((hϑ.norm.add (hθ_succ_L2.norm.const_mul _)).add
        ((M.η_memLp (k + 1)).norm.const_mul _)).add (memLp_const cConst')
    have hϑ_succ_L2 : MemLp (M.ϑ (k + 1)) 2 M.P := by
      refine hgϑ.mono' (M.ϑ_adapted.stronglyMeasurable (i := k + 1)).aestronglyMeasurable
        (ae_of_all M.P fun ω ↦ ?_)
      rw [M.ϑ_succ k ω]
      have hbd := norm_varthetaNext_le hp (M.φ k ω) M.θStar M.θ₀ (M.θ k ω) (M.ϑ k ω)
        (M.η (k + 1) ω)
      rw [← M.θ_succ k ω] at hbd
      dsimp only [gϑ]
      simpa [Real.norm_eq_abs, cConst'] using hbd.trans_eq (by ring)
    exact ⟨hθ_succ_L2, hϑ_succ_L2⟩

/-- Square-integrability `MemLp (M.θ k) 2 M.P` for every step `k`. -/
theorem memLp_θ (M : HotStochasticModel N Ω) (k : ℕ) : MemLp (M.θ k) 2 M.P :=
  (M.memLp_θ_ϑ k).1

/-- Square-integrability `MemLp (M.ϑ k) 2 M.P` for every step `k`. -/
theorem memLp_ϑ (M : HotStochasticModel N Ω) (k : ℕ) : MemLp (M.ϑ k) 2 M.P :=
  (M.memLp_θ_ϑ k).2

/-- Integrability of the Lyapunov process `M.lyapProcess k` at every step `k`. -/
theorem integrable_lyapProcess (M : HotStochasticModel N Ω) (k : ℕ) :
    Integrable (M.lyapProcess k) M.P := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  have h1 : MemLp (fun ω ↦ ‖M.ϑ k ω - M.θStar‖) 2 M.P :=
    ((M.memLp_ϑ k).sub (memLp_const M.θStar)).norm
  have h2 : MemLp (fun ω ↦ ‖M.θ k ω - M.ϑ k ω‖) 2 M.P :=
    ((M.memLp_θ k).sub (M.memLp_ϑ k)).norm
  change Integrable (fun ω ↦ M.params.γ⁻¹ * ‖M.ϑ k ω - M.θStar‖ ^ 2 +
      M.params.γ⁻¹ * ‖M.θ k ω - M.ϑ k ω‖ ^ 2) M.P
  exact (h1.integrable_sq.const_mul _).add (h2.integrable_sq.const_mul _)

/-- Strong adaptedness of `M.lyapProcess` to the filtration `M.ℱ`. -/
theorem stronglyAdapted_lyapProcess (M : HotStochasticModel N Ω) :
    StronglyAdapted M.ℱ M.lyapProcess := by
  intro k
  have h1 : StronglyMeasurable[M.ℱ k] (fun ω ↦ ‖M.ϑ k ω - M.θStar‖ ^ 2) :=
    ((M.ϑ_adapted k).sub stronglyMeasurable_const).norm.pow 2
  have h2 : StronglyMeasurable[M.ℱ k] (fun ω ↦ ‖M.θ k ω - M.ϑ k ω‖ ^ 2) :=
    ((M.θ_adapted k).sub (M.ϑ_adapted k)).norm.pow 2
  change StronglyMeasurable[M.ℱ k] (fun ω ↦
      M.params.γ⁻¹ * ‖M.ϑ k ω - M.θStar‖ ^ 2 + M.params.γ⁻¹ * ‖M.θ k ω - M.ϑ k ω‖ ^ 2)
  exact (h1.const_mul _).add (h2.const_mul _)

end HotStochasticModel

/-! ## 5. Non-Degenerate Two-Point Witness -/

section Witness

private def witnessParams : HotParams := ⟨1 / 2, 1 / 2, 1 / 32⟩

private lemma witnessParams_isAdmissible : witnessParams.IsAdmissible := by
  rw [HotParams.isAdmissible_iff]; norm_num [witnessParams]

private def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private lemma isProbabilityMeasure_fairCoinMeasure :
    IsProbabilityMeasure fairCoinMeasure := by
  constructor
  simp only [fairCoinMeasure, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private def witnessFiltration : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq k := if k = 0 then ⊥ else ⊤
  mono' i j hij := by
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' k := by split_ifs <;> simp

private def witnessThetaStar : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℝ)

private def witnessPhi (k : ℕ) (_ : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if Even k then EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 1 (1 : ℝ)

private def witnessEta (_ : ℕ) (ω : Bool) : ℝ := if ω then 1 else -1

private def witnessD (k : ℕ) (ω : Bool) : ℝ := if k ≤ 1 then 0 else witnessEta k ω

private def witnessState :
    ℕ → Bool → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0, _ => (0, 0)
  | k + 1, ω =>
      let st := witnessState k ω
      (thetaNext witnessParams (witnessPhi k ω) witnessThetaStar 0 st.1 st.2 (witnessEta (k + 1) ω),
        varthetaNext witnessParams (witnessPhi k ω) witnessThetaStar 0 st.1 st.2
          (witnessEta (k + 1) ω))

private lemma integral_witnessEta :
    ∫ ω, witnessEta 1 ω ∂fairCoinMeasure = 0 := by
  rw [fairCoinMeasure, integral_smul_measure, integral_add_measure
    Integrable.of_finite Integrable.of_finite, integral_dirac, integral_dirac]
  norm_num [witnessEta]

/-- Concrete non-degenerate `HotStochasticModel 2 Bool` witness with `θStar ≠ θ₀`,
time-varying regressors `φ`, nontrivial coin noise `η`, and nontrivial random iterates `θ`. -/
@[nolint defsWithUnderscore]
def witnessHotModel : HotStochasticModel 2 Bool where
  mΩ := ⊤
  P := fairCoinMeasure
  prob := isProbabilityMeasure_fairCoinMeasure
  ℱ := witnessFiltration
  params := witnessParams
  params_admissible := witnessParams_isAdmissible
  θStar := witnessThetaStar
  θ₀ := 0
  φ := witnessPhi
  φ_adapted _ := stronglyMeasurable_const
  η := witnessEta
  d := witnessD
  σSq _ _ := 1
  dMax := 1
  σMaxSq := 1
  η_memLp _ := by
    have : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
    exact MemLp.of_discrete
  condExp_η k := by
    have : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
    cases k with
    | zero =>
      change fairCoinMeasure[witnessEta 1 | ⊥] =ᵐ[fairCoinMeasure] witnessD 1
      rw [condExp_bot]
      exact ae_of_all _ fun _ ↦ by simp [witnessD, integral_witnessEta]
    | succ k =>
      change fairCoinMeasure[witnessEta (k + 2) | ⊤] =ᵐ[fairCoinMeasure] witnessD (k + 2)
      have hsm : StronglyMeasurable[(⊤ : MeasurableSpace Bool)] (witnessEta (k + 2)) :=
        (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable
      rw [condExp_of_stronglyMeasurable le_rfl hsm Integrable.of_finite]
      exact ae_of_all _ fun _ ↦ by simp [witnessD]
  condExp_η_sq k := by
    have : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
    have heq : (fun ω ↦ (witnessEta (k + 1) ω) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω; cases ω <;> norm_num [witnessEta]
    rw [heq, condExp_const (witnessFiltration.le k) (1 : ℝ)]
  abs_d_le k := ae_of_all _ fun ω ↦ by
    by_cases hk : k ≤ 1 <;> cases ω <;> norm_num [witnessD, witnessEta, hk]
  σSq_le _ := ae_of_all _ fun _ ↦ le_rfl
  θ k ω := (witnessState k ω).1
  ϑ k ω := (witnessState k ω).2
  θ_init_L2 := by
    have : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
    exact MemLp.of_discrete
  ϑ_init_L2 := by
    have : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
    exact MemLp.of_discrete
  θ_adapted k := by
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ k =>
      let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel _
      have : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
      change StronglyMeasurable[(⊤ : MeasurableSpace Bool)] fun ω ↦ (witnessState (k + 1) ω).1
      exact (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable
  ϑ_adapted k := by
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ k =>
      let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel _
      have : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
      change StronglyMeasurable[(⊤ : MeasurableSpace Bool)] fun ω ↦ (witnessState (k + 1) ω).2
      exact (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable
  θ_succ _ _ := rfl
  ϑ_succ _ _ := rfl

/-- Non-degeneracy properties of `witnessHotModel`: distinct `θStar` and `θ₀`, time-varying
regressors `φ 0 ≠ φ 1`, nontrivial coin noise `η 1 true ≠ η 1 false`, and nontrivial random
iterate `θ 1 true ≠ θ 1 false`. -/
theorem witnessHotModel_nondegenerate :
    witnessHotModel.θStar ≠ witnessHotModel.θ₀ ∧
      witnessHotModel.φ 0 ≠ witnessHotModel.φ 1 ∧
      witnessHotModel.η 1 true ≠ witnessHotModel.η 1 false ∧
      witnessHotModel.θ 1 true ≠ witnessHotModel.θ 1 false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    dsimp only [witnessHotModel, witnessThetaStar] at h0
    simp at h0
  · intro h
    have h0 := congrArg (fun f : Bool → EuclideanSpace ℝ (Fin 2) ↦ (f false) 0) h
    dsimp only [witnessHotModel, witnessPhi] at h0
    simp at h0
  · norm_num [witnessHotModel, witnessEta]
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hnf : normFactor (witnessPhi 0 true) = 2 := by
      rw [normFactor_def, witnessPhi]
      simp
      norm_num
    have hinner :
        ⟪(0 : EuclideanSpace ℝ (Fin 2)) - witnessThetaStar, witnessPhi 0 true⟫_ℝ = -1 := by
      simp [witnessThetaStar, witnessPhi, inner_neg_left]
    have hinnerF :
        ⟪(0 : EuclideanSpace ℝ (Fin 2)) - witnessThetaStar, witnessPhi 0 false⟫_ℝ = -1 := by
      simp [witnessThetaStar, witnessPhi, inner_neg_left]
    dsimp only [witnessHotModel, witnessState, thetaNext, thetaBar, regGrad, noisyLossGrad] at h0
    rw [hnf, hinner, hinnerF] at h0
    simp [witnessParams, witnessPhi, witnessEta] at h0
    norm_num at h0

/-- Existence of a non-degenerate `HotStochasticModel 2 Bool`. -/
theorem exists_nondegenerate_hotStochasticModel :
    ∃ M : HotStochasticModel 2 Bool,
      M.θStar ≠ M.θ₀ ∧ M.φ 0 ≠ M.φ 1 ∧ M.η 1 true ≠ M.η 1 false ∧ M.θ 1 true ≠ M.θ 1 false :=
  ⟨witnessHotModel, witnessHotModel_nondegenerate⟩

end Witness

end

end Papers.arxiv_2103_12868
