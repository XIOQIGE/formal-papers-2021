module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick S. Hagan, Andrew Lesniewski,
   Georgios E. Skoufis, Diana E. Woodward, "Portfolio risk allocation through Shapley value",
   arXiv:2103.05453 (v1), https://arxiv.org/abs/2103.05453, DOI:
   https://doi.org/10.13140/RG.2.2.34681.80484. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05453.ShapleyFoundations
public import Papers.arxiv_2103_05453.VarianceVolatilityGames
public import Papers.arxiv_2103_05453.EllipticalVaRES
public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.Distributions.Elliptical
public import PaperLib.Statistics.Dependence.Correlation
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Quantile.Finite
import TauCeti.Probability.Quantile.Map

/-!
# Shapley Value Attribution of Value-at-Risk and Expected Shortfall

Formalizes Section 5 of Hagan, Lesniewski, Skoufis, and Woodward (2021),
*Portfolio risk allocation through Shapley value* (`arXiv:2103.05453v1`), under standard Lean
axioms:

- Elliptical VaR/ES games (`ellipticalVaR`, `ellipticalES`, `ellipticalVaRGame`,
  `ellipticalESGame`), exact Shapley decompositions, and correlation approximations (Eqs. 44–45,
  48–49).
- Canonical `rvValueAtRisk` and `rvExpectedShortfall` bridges (`ellipticalTrueVaRGame`,
  `ellipticalTrueESGame`, `gaussianUpperTailESConstant`) under `IsEllipticalWith` and
  `multivariateGaussian` (Eqs. 44–47).
- Historical bootstrapping VaR/ES games (`rankedLosses`, `historicalVaR`, `historicalES`,
  `historicalVaRGame`, `historicalESGame`), `empiricalMeasureOfFintype` bridges, and a `Fin 4`
  witness with ties (Section 5.2, Eqs. 50–51).
-/

public section

noncomputable section

open MeasureTheory Filter Matrix Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory InnerProductSpace Topology

namespace Papers.arxiv_2103_05453

/-! ### 1. Elliptical distribution VaR and ES risk functionals (Eqs. 44–45) -/

section EllipticalRisk

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Elliptical VaR functional (Section 5.1, Eq. 44): `E[Y] - A_q √Var(Y)`. -/
@[expose] def ellipticalVaR (A_q : ℝ) (μ : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  (∫ ω, Y ω ∂μ) - A_q * √(ProbabilityTheory.variance Y μ)
theorem ellipticalVaR_def (A_q : ℝ) (μ : Measure Ω) :
    ellipticalVaR A_q μ = fun Y ↦ (∫ ω, Y ω ∂μ) - A_q * √(ProbabilityTheory.variance Y μ) := rfl
@[simp, grind =] theorem ellipticalVaR_apply (A_q : ℝ) (μ : Measure Ω) (Y : Ω → ℝ) :
    ellipticalVaR A_q μ Y = (∫ ω, Y ω ∂μ) - A_q * √(ProbabilityTheory.variance Y μ) := rfl
theorem ellipticalVaR_zero (A_q : ℝ) (μ : Measure Ω) : ellipticalVaR A_q μ 0 = 0 := by simp

/-- Elliptical ES functional (Section 5.1, Eq. 45): `E[Y] - B_q √Var(Y)`. -/
@[expose] def ellipticalES (B_q : ℝ) (μ : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  (∫ ω, Y ω ∂μ) - B_q * √(ProbabilityTheory.variance Y μ)
theorem ellipticalES_def (B_q : ℝ) (μ : Measure Ω) :
    ellipticalES B_q μ = fun Y ↦ (∫ ω, Y ω ∂μ) - B_q * √(ProbabilityTheory.variance Y μ) := rfl
@[simp, grind =] theorem ellipticalES_apply (B_q : ℝ) (μ : Measure Ω) (Y : Ω → ℝ) :
    ellipticalES B_q μ Y = (∫ ω, Y ω ∂μ) - B_q * √(ProbabilityTheory.variance Y μ) := rfl
theorem ellipticalES_zero (B_q : ℝ) (μ : Measure Ω) : ellipticalES B_q μ 0 = 0 := by simp

section Games
variable {ι : Type*}

/-- Coalitional game induced by `ellipticalVaR A_q μ` on factor P&L sums `∑ j ∈ S, X j`. -/
@[expose] def ellipticalVaRGame (A_q : ℝ) (X : ι → Ω → ℝ) (μ : Measure Ω) (S : Finset ι) : ℝ :=
  ellipticalVaR A_q μ (fun ω ↦ ∑ j ∈ S, X j ω)
theorem ellipticalVaRGame_def (A_q : ℝ) (X : ι → Ω → ℝ) (μ : Measure Ω) :
    ellipticalVaRGame A_q X μ = fun S ↦ ellipticalVaR A_q μ (fun ω ↦ ∑ j ∈ S, X j ω) := rfl
@[simp, grind =] theorem ellipticalVaRGame_apply (A_q : ℝ) (X : ι → Ω → ℝ) (μ : Measure Ω)
    (S : Finset ι) :
    ellipticalVaRGame A_q X μ S = ellipticalVaR A_q μ (fun ω ↦ ∑ j ∈ S, X j ω) := rfl

/-- `ellipticalVaRGame` satisfies `v ∅ = 0` and therefore defines a coalitional game. -/
theorem isCoalitionalGame_ellipticalVaRGame (A_q : ℝ) (X : ι → Ω → ℝ) (μ : Measure Ω) :
    IsCoalitionalGame (ellipticalVaRGame A_q X μ) :=
  isCoalitionalGame_riskCoalitionGame (ellipticalVaR_zero A_q μ) X

/-- Coalitional game induced by `ellipticalES B_q μ` on factor P&L sums `∑ j ∈ S, X j`. -/
@[expose] def ellipticalESGame (B_q : ℝ) (X : ι → Ω → ℝ) (μ : Measure Ω) (S : Finset ι) : ℝ :=
  ellipticalES B_q μ (fun ω ↦ ∑ j ∈ S, X j ω)
theorem ellipticalESGame_def (B_q : ℝ) (X : ι → Ω → ℝ) (μ : Measure Ω) :
    ellipticalESGame B_q X μ = fun S ↦ ellipticalES B_q μ (fun ω ↦ ∑ j ∈ S, X j ω) := rfl
@[simp, grind =] theorem ellipticalESGame_apply (B_q : ℝ) (X : ι → Ω → ℝ) (μ : Measure Ω)
    (S : Finset ι) :
    ellipticalESGame B_q X μ S = ellipticalES B_q μ (fun ω ↦ ∑ j ∈ S, X j ω) := rfl

/-- `ellipticalESGame` satisfies `v ∅ = 0` and therefore defines a coalitional game. -/
theorem isCoalitionalGame_ellipticalESGame (B_q : ℝ) (X : ι → Ω → ℝ) (μ : Measure Ω) :
    IsCoalitionalGame (ellipticalESGame B_q X μ) :=
  isCoalitionalGame_riskCoalitionGame (ellipticalES_zero B_q μ) X

end Games
end EllipticalRisk

/-! ### 2. Exact Shapley decomposition and correlation approximations (Eqs. 48–49) -/

section EllipticalShapley

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

private lemma shapleyValue_finset_sum_const [DecidableEq ι] (c : ι → ℝ) (i : ι) :
    GameTheory.Coalition.shapleyValue (fun S : Finset ι ↦ ∑ j ∈ S, c j) i = c i := by
  rw [GameTheory.Coalition.shapleyValue_def]
  have hterm : ∀ U ∈ (Finset.univ.erase i).powerset,
      GameTheory.Coalition.shapleyWeight (Fintype.card ι) U.card *
          ((∑ j ∈ insert i U, c j) - ∑ j ∈ U, c j) =
        c i * (GameTheory.Coalition.shapleyWeight (Fintype.card ι) U.card *
          (GameTheory.Coalition.unanimityGame ({i} : Finset ι) (insert i U) -
            GameTheory.Coalition.unanimityGame ({i} : Finset ι) U)) := fun U hU ↦ by
    have hiU : i ∉ U := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hU h)).1 rfl
    simp [Finset.sum_insert hiU, GameTheory.Coalition.unanimityGame_apply, hiU]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← GameTheory.Coalition.shapleyValue_def,
    GameTheory.Coalition.shapleyValue_unanimityGame]; simp

/-- Linearity of the Shapley value on the expected P&L game (`main.tex:687`). -/
theorem shapleyValue_meanGame [DecidableEq ι] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (hX : ∀ j, Integrable (X j) μ) (i : ι) :
    GameTheory.Coalition.shapleyValue (fun S ↦ ∫ ω, ∑ j ∈ S, X j ω ∂μ) i = ∫ ω, X i ω ∂μ := by
  rw [show (fun S : Finset ι ↦ ∫ ω, ∑ j ∈ S, X j ω ∂μ) = fun S : Finset ι ↦
      ∑ j ∈ S, ∫ ω, X j ω ∂μ from funext fun S ↦ MeasureTheory.integral_finsetSum S fun j _ ↦ hX j,
    shapleyValue_finset_sum_const]

/-- Exact Shapley value decomposition of `ellipticalVaRGame` (`main.tex:688`). -/
theorem shapleyValue_ellipticalVaRGame [DecidableEq ι] {μ : Measure Ω}
    (A_q : ℝ) {X : ι → Ω → ℝ} (hX : ∀ j, Integrable (X j) μ) (i : ι) :
    GameTheory.Coalition.shapleyValue (ellipticalVaRGame A_q X μ) i = (∫ ω, X i ω ∂μ) -
      A_q * GameTheory.Coalition.shapleyValue
        (fun S ↦ √(ProbabilityTheory.variance (fun ω ↦ ∑ j ∈ S, X j ω) μ)) i := by
  rw [show ellipticalVaRGame A_q X μ = (fun S ↦ ∫ ω, ∑ j ∈ S, X j ω ∂μ) -
      A_q • (fun S ↦ √(ProbabilityTheory.variance (fun ω ↦ ∑ j ∈ S, X j ω) μ)) from
    funext fun S ↦ by simp [ellipticalVaRGame_apply, ellipticalVaR_apply],
    GameTheory.Coalition.shapleyValue_sub, GameTheory.Coalition.shapleyValue_smul,
    shapleyValue_meanGame hX i]

/-- Exact Shapley value decomposition of `ellipticalESGame` (`main.tex:692`). -/
theorem shapleyValue_ellipticalESGame [DecidableEq ι] {μ : Measure Ω}
    (B_q : ℝ) {X : ι → Ω → ℝ} (hX : ∀ j, Integrable (X j) μ) (i : ι) :
    GameTheory.Coalition.shapleyValue (ellipticalESGame B_q X μ) i = (∫ ω, X i ω ∂μ) -
      B_q * GameTheory.Coalition.shapleyValue
        (fun S ↦ √(ProbabilityTheory.variance (fun ω ↦ ∑ j ∈ S, X j ω) μ)) i := by
  rw [show ellipticalESGame B_q X μ = (fun S ↦ ∫ ω, ∑ j ∈ S, X j ω ∂μ) -
      B_q • (fun S ↦ √(ProbabilityTheory.variance (fun ω ↦ ∑ j ∈ S, X j ω) μ)) from
    funext fun S ↦ by simp [ellipticalESGame_apply, ellipticalES_apply],
    GameTheory.Coalition.shapleyValue_sub, GameTheory.Coalition.shapleyValue_smul,
    shapleyValue_meanGame hX i]

/-- Efficiency of the exact Shapley allocation for `ellipticalVaRGame`. -/
theorem sum_shapleyValue_ellipticalVaRGame [DecidableEq ι] (A_q : ℝ) (X : ι → Ω → ℝ)
    (μ : Measure Ω) : ∑ i : ι, GameTheory.Coalition.shapleyValue (ellipticalVaRGame A_q X μ) i =
      ellipticalVaR A_q μ (fun ω ↦ ∑ j, X j ω) :=
  sum_shapleyValue_of_isCoalitionalGame (isCoalitionalGame_ellipticalVaRGame A_q X μ)

/-- Efficiency of the exact Shapley allocation for `ellipticalESGame`. -/
theorem sum_shapleyValue_ellipticalESGame [DecidableEq ι] (B_q : ℝ) (X : ι → Ω → ℝ)
    (μ : Measure Ω) : ∑ i : ι, GameTheory.Coalition.shapleyValue (ellipticalESGame B_q X μ) i =
      ellipticalES B_q μ (fun ω ↦ ∑ j, X j ω) :=
  sum_shapleyValue_of_isCoalitionalGame (isCoalitionalGame_ellipticalESGame B_q X μ)

/-- Pearson-correlation approximation to elliptical VaR Shapley attribution (Eq. 48). -/
@[expose] def ellipticalVaRShapleyApprox (A_q : ℝ) (X : ι → Ω → ℝ) (μ : Measure Ω) (i : ι) : ℝ :=
  (∫ ω, X i ω ∂μ) - A_q * ProbabilityTheory.pearsonCorr (X i) (fun ω ↦ ∑ j, X j ω) μ *
    √(ProbabilityTheory.variance (X i) μ)
theorem ellipticalVaRShapleyApprox_def (A_q : ℝ) (X : ι → Ω → ℝ) (μ : Measure Ω) :
    ellipticalVaRShapleyApprox A_q X μ = fun i ↦ (∫ ω, X i ω ∂μ) - A_q *
      ProbabilityTheory.pearsonCorr (X i) (fun ω ↦ ∑ j, X j ω) μ *
      √(ProbabilityTheory.variance (X i) μ) := rfl
@[simp, grind =] theorem ellipticalVaRShapleyApprox_apply (A_q : ℝ) (X : ι → Ω → ℝ)
    (μ : Measure Ω) (i : ι) : ellipticalVaRShapleyApprox A_q X μ i = (∫ ω, X i ω ∂μ) - A_q *
      ProbabilityTheory.pearsonCorr (X i) (fun ω ↦ ∑ j, X j ω) μ *
      √(ProbabilityTheory.variance (X i) μ) := rfl

/-- Pearson-correlation approximation to elliptical ES Shapley attribution (Eq. 49). -/
@[expose] def ellipticalESShapleyApprox (B_q : ℝ) (X : ι → Ω → ℝ) (μ : Measure Ω) (i : ι) : ℝ :=
  (∫ ω, X i ω ∂μ) - B_q * ProbabilityTheory.pearsonCorr (X i) (fun ω ↦ ∑ j, X j ω) μ *
    √(ProbabilityTheory.variance (X i) μ)
theorem ellipticalESShapleyApprox_def (B_q : ℝ) (X : ι → Ω → ℝ) (μ : Measure Ω) :
    ellipticalESShapleyApprox B_q X μ = fun i ↦ (∫ ω, X i ω ∂μ) - B_q *
      ProbabilityTheory.pearsonCorr (X i) (fun ω ↦ ∑ j, X j ω) μ *
      √(ProbabilityTheory.variance (X i) μ) := rfl
@[simp, grind =] theorem ellipticalESShapleyApprox_apply (B_q : ℝ) (X : ι → Ω → ℝ)
    (μ : Measure Ω) (i : ι) : ellipticalESShapleyApprox B_q X μ i = (∫ ω, X i ω ∂μ) - B_q *
      ProbabilityTheory.pearsonCorr (X i) (fun ω ↦ ∑ j, X j ω) μ *
      √(ProbabilityTheory.variance (X i) μ) := rfl

private lemma sum_pearsonCorr_mul_sqrt_variance {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → ℝ} (hX : ∀ j, MemLp (X j) 2 μ)
    (hvar_sum : 0 < ProbabilityTheory.variance (fun ω ↦ ∑ j, X j ω) μ) :
    ∑ i : ι, ProbabilityTheory.pearsonCorr (X i) (fun ω ↦ ∑ j, X j ω) μ *
        √(ProbabilityTheory.variance (X i) μ) =
      √(ProbabilityTheory.variance (fun ω ↦ ∑ j, X j ω) μ) := by
  rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [← coalitionSum_def X Finset.univ, ← volatilityShapleyApprox_apply],
    sum_volatilityShapleyApprox X hX hvar_sum, volatilityGame_apply, varianceGame_apply,
    coalitionSum_def]

/-- Exact efficiency of `ellipticalVaRShapleyApprox` for `MemLp 2` factors with positive total
portfolio variance. -/
theorem sum_ellipticalVaRShapleyApprox {μ : Measure Ω} [IsFiniteMeasure μ] (A_q : ℝ)
    {X : ι → Ω → ℝ} (hX : ∀ j, MemLp (X j) 2 μ)
    (hvar_sum : 0 < ProbabilityTheory.variance (fun ω ↦ ∑ j, X j ω) μ) :
    ∑ i : ι, ellipticalVaRShapleyApprox A_q X μ i = ellipticalVaR A_q μ (fun ω ↦ ∑ j, X j ω) := by
  simp only [ellipticalVaRShapleyApprox_apply, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum, ellipticalVaR_apply]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ (hX i).integrable one_le_two,
    sum_pearsonCorr_mul_sqrt_variance hX hvar_sum]

/-- Exact efficiency of `ellipticalESShapleyApprox` for `MemLp 2` factors with positive total
portfolio variance. -/
theorem sum_ellipticalESShapleyApprox {μ : Measure Ω} [IsFiniteMeasure μ] (B_q : ℝ)
    {X : ι → Ω → ℝ} (hX : ∀ j, MemLp (X j) 2 μ)
    (hvar_sum : 0 < ProbabilityTheory.variance (fun ω ↦ ∑ j, X j ω) μ) :
    ∑ i : ι, ellipticalESShapleyApprox B_q X μ i = ellipticalES B_q μ (fun ω ↦ ∑ j, X j ω) := by
  simp only [ellipticalESShapleyApprox_apply, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum, ellipticalES_apply]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ (hX i).integrable one_le_two,
    sum_pearsonCorr_mul_sqrt_variance hX hvar_sum]

end EllipticalShapley

/-! ### 3. Canonical elliptical risk games and Gaussian specialization (Eqs. 44–47) -/

section CanonicalBridge

/-- Standard Gaussian upper-tail Expected Shortfall multiplier (Eq. 47): `φ(Φ⁻¹(q)) / (1 - q)`. -/
@[expose] def gaussianUpperTailESConstant (q : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1
      (ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q) / (1 - q)
theorem gaussianUpperTailESConstant_def :
    gaussianUpperTailESConstant = fun q ↦ ProbabilityTheory.gaussianPDFReal 0 1
      (ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q) / (1 - q) := rfl
@[simp, grind =] theorem gaussianUpperTailESConstant_apply (q : ℝ) :
    gaussianUpperTailESConstant q = ProbabilityTheory.gaussianPDFReal 0 1
      (ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q) / (1 - q) := rfl

/-- `gaussianUpperTailESConstant q` equals `expectedShortfall (gaussianReal 0 1) q` on `(0, 1)`. -/
theorem gaussianUpperTailESConstant_eq_expectedShortfall {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianUpperTailESConstant q =
      ProbabilityTheory.expectedShortfall (ProbabilityTheory.gaussianReal 0 1) q := by
  rw [gaussianUpperTailESConstant_apply, expectedShortfall_gaussianReal_zero_one hq]

section TrueGames
variable {ι κ : Type*} [Fintype κ]

/-- Canonical portfolio VaR coalitional game via `rvValueAtRisk` at level `1 - q` (Eq. 44). -/
@[expose] def ellipticalTrueVaRGame (q : ℝ) (w : ι → EuclideanSpace ℝ κ)
    (ν : Measure (EuclideanSpace ℝ κ)) (S : Finset ι) : ℝ :=
  ProbabilityTheory.rvValueAtRisk ν (1 - q) (fun y ↦ ⟪∑ j ∈ S, w j, y⟫_ℝ)
theorem ellipticalTrueVaRGame_def (q : ℝ) (w : ι → EuclideanSpace ℝ κ)
    (ν : Measure (EuclideanSpace ℝ κ)) : ellipticalTrueVaRGame q w ν = fun S ↦
      ProbabilityTheory.rvValueAtRisk ν (1 - q) (fun y ↦ ⟪∑ j ∈ S, w j, y⟫_ℝ) := rfl
@[simp, grind =] theorem ellipticalTrueVaRGame_apply (q : ℝ) (w : ι → EuclideanSpace ℝ κ)
    (ν : Measure (EuclideanSpace ℝ κ)) (S : Finset ι) : ellipticalTrueVaRGame q w ν S =
      ProbabilityTheory.rvValueAtRisk ν (1 - q) (fun y ↦ ⟪∑ j ∈ S, w j, y⟫_ℝ) := rfl

/-- `ellipticalTrueVaRGame q w ν` satisfies `v ∅ = 0` for `q ∈ (0, 1)` on any probability space. -/
theorem isCoalitionalGame_ellipticalTrueVaRGame {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (w : ι → EuclideanSpace ℝ κ) (ν : Measure (EuclideanSpace ℝ κ)) [IsProbabilityMeasure ν] :
    IsCoalitionalGame (ellipticalTrueVaRGame q w ν) := by
  rw [isCoalitionalGame_iff, ellipticalTrueVaRGame_apply, ProbabilityTheory.rvValueAtRisk_apply,
    ProbabilityTheory.valueAtRisk_apply, show (fun y : EuclideanSpace ℝ κ ↦
      ⟪∑ j ∈ (∅ : Finset ι), w j, y⟫_ℝ) = fun _ ↦ (0 : ℝ) from funext fun y ↦ by simp,
    Measure.map_const, measure_univ, one_smul]
  exact Measure.quantile_dirac (0 : ℝ) (sub_pos.mpr hq.2) (sub_le_self 1 hq.1.le)

/-- Canonical portfolio ES coalitional game via `-rvExpectedShortfall` on `-⟪w_S, y⟫` (Eq. 45). -/
@[expose] def ellipticalTrueESGame (q : ℝ) (w : ι → EuclideanSpace ℝ κ)
    (ν : Measure (EuclideanSpace ℝ κ)) (S : Finset ι) : ℝ :=
  -ProbabilityTheory.rvExpectedShortfall ν q (fun y ↦ -⟪∑ j ∈ S, w j, y⟫_ℝ)
theorem ellipticalTrueESGame_def (q : ℝ) (w : ι → EuclideanSpace ℝ κ)
    (ν : Measure (EuclideanSpace ℝ κ)) : ellipticalTrueESGame q w ν = fun S ↦
      -ProbabilityTheory.rvExpectedShortfall ν q (fun y ↦ -⟪∑ j ∈ S, w j, y⟫_ℝ) := rfl
@[simp, grind =] theorem ellipticalTrueESGame_apply (q : ℝ) (w : ι → EuclideanSpace ℝ κ)
    (ν : Measure (EuclideanSpace ℝ κ)) (S : Finset ι) : ellipticalTrueESGame q w ν S =
      -ProbabilityTheory.rvExpectedShortfall ν q (fun y ↦ -⟪∑ j ∈ S, w j, y⟫_ℝ) := rfl

/-- `ellipticalTrueESGame q w ν` satisfies `v ∅ = 0` for `q ∈ (0, 1)` on any probability space. -/
theorem isCoalitionalGame_ellipticalTrueESGame {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (w : ι → EuclideanSpace ℝ κ) (ν : Measure (EuclideanSpace ℝ κ)) [IsProbabilityMeasure ν] :
    IsCoalitionalGame (ellipticalTrueESGame q w ν) := by
  rw [isCoalitionalGame_iff, ellipticalTrueESGame_apply, show (fun y : EuclideanSpace ℝ κ ↦
      -⟪∑ j ∈ (∅ : Finset ι), w j, y⟫_ℝ) = 0 from funext fun y ↦ by simp,
    ProbabilityTheory.rvExpectedShortfall_zero hq, neg_zero]

private lemma inner_finset_sum_fun (S : Finset ι) (w : ι → EuclideanSpace ℝ κ) :
    (fun y ↦ ⟪∑ j ∈ S, w j, y⟫_ℝ) = fun y ↦ ∑ j ∈ S, ⟪w j, y⟫_ℝ :=
  funext fun y ↦ sum_inner S w y

end TrueGames

section TrueBridges
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma integrable_inner_isEllipticalWith
    {m e : EuclideanSpace ℝ κ} {P : Matrix κ κ ℝ} {Q ν : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure Q] (hν : ProbabilityTheory.IsEllipticalWith m P Q ν) (he : ‖e‖ = 1)
    (hvarQ : 0 < Var[fun z ↦ ⟪e, z⟫_ℝ; Q]) (v : EuclideanSpace ℝ κ) :
    Integrable (fun y ↦ ⟪v, y⟫_ℝ) ν := by
  have hid_e : Integrable id (Q.map (fun z ↦ ⟪e, z⟫_ℝ)) :=
    (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mpr
      ((ProbabilityTheory.memLp_two_of_variance_ne_zero (by fun_prop) hvarQ.ne').integrable
        one_le_two)
  refine (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mp ?_
  rw [hν.2, hν.1.map_inner_ellipticalTransform m P he v]
  exact (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mpr
    ((hid_e.const_mul _).add (integrable_const _))

private lemma integrable_inner_multivariateGaussian
    (m w : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) :
    Integrable (fun y ↦ ⟪w, y⟫_ℝ) (ProbabilityTheory.multivariateGaussian m S) :=
  (innerSL ℝ w).integrable_comp ProbabilityTheory.IsGaussian.integrable_id

section
variable {ι : Type*}

/-- **Bridge theorem for elliptical VaR**: on `IsEllipticalWith m P Q ν`,
`ellipticalTrueVaRGame` equals `ellipticalVaRGame (ellipticalVaRCoeff Q e q)`. -/
theorem ellipticalTrueVaRGame_eq {q : ℝ} {w : ι → EuclideanSpace ℝ κ}
    {m e : EuclideanSpace ℝ κ} {P : Matrix κ κ ℝ} {Q ν : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure Q] (hν : ProbabilityTheory.IsEllipticalWith m P Q ν) (he : ‖e‖ = 1)
    (hvarQ : 0 < Var[fun z ↦ ⟪e, z⟫_ℝ; Q]) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ellipticalTrueVaRGame q w ν =
      ellipticalVaRGame (ellipticalVaRCoeff Q e q) (fun j y ↦ ⟪w j, y⟫_ℝ) ν := by
  ext S; rw [ellipticalTrueVaRGame_apply, ellipticalVaRGame_apply, ellipticalVaR_apply,
    ← inner_finset_sum_fun S w]; exact rvValueAtRisk_inner_isEllipticalWith hν he hvarQ hq

/-- **Bridge theorem for elliptical ES**: on `IsEllipticalWith m P Q ν`,
`ellipticalTrueESGame` equals `ellipticalESGame (ellipticalESCoeff Q e q)`. -/
theorem ellipticalTrueESGame_eq {q : ℝ} {w : ι → EuclideanSpace ℝ κ}
    {m e : EuclideanSpace ℝ κ} {P : Matrix κ κ ℝ} {Q ν : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure Q] (hν : ProbabilityTheory.IsEllipticalWith m P Q ν) (he : ‖e‖ = 1)
    (hvarQ : 0 < Var[fun z ↦ ⟪e, z⟫_ℝ; Q]) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ellipticalTrueESGame q w ν =
      ellipticalESGame (ellipticalESCoeff Q e q) (fun j y ↦ ⟪w j, y⟫_ℝ) ν := by
  ext S; rw [ellipticalTrueESGame_apply, ellipticalESGame_apply, ellipticalES_apply,
    ← inner_finset_sum_fun S w]
  exact neg_rvExpectedShortfall_neg_inner_isEllipticalWith hν he hvarQ hq

/-- Bridge theorem for `multivariateGaussian m S` Value-at-Risk games (`main.tex:679`, Eq. 46). -/
theorem ellipticalTrueVaRGame_multivariateGaussian {q : ℝ} (w : ι → EuclideanSpace ℝ κ)
    (m : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ellipticalTrueVaRGame q w (ProbabilityTheory.multivariateGaussian m S) =
      ellipticalVaRGame (ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q)
        (fun j y ↦ ⟪w j, y⟫_ℝ) (ProbabilityTheory.multivariateGaussian m S) := by
  ext T; rw [ellipticalTrueVaRGame_apply, ellipticalVaRGame_apply, ellipticalVaR_apply,
    ← inner_finset_sum_fun T w, rvValueAtRisk_inner_multivariateGaussian m (∑ j ∈ T, w j) hS hq,
    integral_inner_multivariateGaussian]

/-- Bridge theorem for `multivariateGaussian m S` Expected Shortfall games (`main.tex:683`,
Eq. 47). -/
theorem ellipticalTrueESGame_multivariateGaussian {q : ℝ} (w : ι → EuclideanSpace ℝ κ)
    (m : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ellipticalTrueESGame q w (ProbabilityTheory.multivariateGaussian m S) =
      ellipticalESGame (gaussianUpperTailESConstant q)
        (fun j y ↦ ⟪w j, y⟫_ℝ) (ProbabilityTheory.multivariateGaussian m S) := by
  ext T; rw [ellipticalTrueESGame_apply, ellipticalESGame_apply, ellipticalES_apply,
    gaussianUpperTailESConstant_apply, ← inner_finset_sum_fun T w,
    neg_rvExpectedShortfall_neg_inner_multivariateGaussian m (∑ j ∈ T, w j) hS hq,
    integral_inner_multivariateGaussian]

variable [Fintype ι] [DecidableEq ι]

/-- **Exact Shapley decomposition of the canonical elliptical VaR game**. -/
theorem shapleyValue_ellipticalTrueVaRGame {q : ℝ} (w : ι → EuclideanSpace ℝ κ)
    {m e : EuclideanSpace ℝ κ} {P : Matrix κ κ ℝ} {Q ν : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure Q] (hν : ProbabilityTheory.IsEllipticalWith m P Q ν) (he : ‖e‖ = 1)
    (hvarQ : 0 < Var[fun z ↦ ⟪e, z⟫_ℝ; Q]) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (i : ι) :
    GameTheory.Coalition.shapleyValue (ellipticalTrueVaRGame q w ν) i =
      ⟪w i, m⟫_ℝ - ellipticalVaRCoeff Q e q *
        GameTheory.Coalition.shapleyValue (volatilityGame (fun j y ↦ ⟪w j, y⟫_ℝ) ν) i := by
  let _ := isProbabilityMeasure_of_isEllipticalWith hν
  rw [ellipticalTrueVaRGame_eq hν he hvarQ hq, shapleyValue_ellipticalVaRGame _
      (fun j ↦ integrable_inner_isEllipticalWith hν he hvarQ (w j)) i,
    integral_inner_isEllipticalWith hν he
      (ProbabilityTheory.memLp_two_of_variance_ne_zero (by fun_prop) hvarQ.ne')]; rfl

/-- **Exact Shapley decomposition of the canonical elliptical ES game**. -/
theorem shapleyValue_ellipticalTrueESGame {q : ℝ} (w : ι → EuclideanSpace ℝ κ)
    {m e : EuclideanSpace ℝ κ} {P : Matrix κ κ ℝ} {Q ν : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure Q] (hν : ProbabilityTheory.IsEllipticalWith m P Q ν) (he : ‖e‖ = 1)
    (hvarQ : 0 < Var[fun z ↦ ⟪e, z⟫_ℝ; Q]) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (i : ι) :
    GameTheory.Coalition.shapleyValue (ellipticalTrueESGame q w ν) i =
      ⟪w i, m⟫_ℝ - ellipticalESCoeff Q e q *
        GameTheory.Coalition.shapleyValue (volatilityGame (fun j y ↦ ⟪w j, y⟫_ℝ) ν) i := by
  let _ := isProbabilityMeasure_of_isEllipticalWith hν
  rw [ellipticalTrueESGame_eq hν he hvarQ hq, shapleyValue_ellipticalESGame _
      (fun j ↦ integrable_inner_isEllipticalWith hν he hvarQ (w j)) i,
    integral_inner_isEllipticalWith hν he
      (ProbabilityTheory.memLp_two_of_variance_ne_zero (by fun_prop) hvarQ.ne')]; rfl

/-- **Multivariate Gaussian VaR Shapley decomposition** (`main.tex:679, 688`, Eqs. 46, 48). -/
theorem shapleyValue_multivariateGaussianVaRGame {q : ℝ} (w : ι → EuclideanSpace ℝ κ)
    (m : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (i : ι) :
    GameTheory.Coalition.shapleyValue (ellipticalTrueVaRGame q w
        (ProbabilityTheory.multivariateGaussian m S)) i =
      ⟪w i, m⟫_ℝ - ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q *
        GameTheory.Coalition.shapleyValue (volatilityGame (fun j y ↦ ⟪w j, y⟫_ℝ)
          (ProbabilityTheory.multivariateGaussian m S)) i := by
  rw [ellipticalTrueVaRGame_multivariateGaussian w m hS hq, shapleyValue_ellipticalVaRGame _
      (fun j ↦ integrable_inner_multivariateGaussian m (w j) S) i,
    integral_inner_multivariateGaussian]; rfl

/-- **Multivariate Gaussian ES Shapley decomposition** (`main.tex:683, 692`, Eqs. 47, 49). -/
theorem shapleyValue_multivariateGaussianESGame {q : ℝ} (w : ι → EuclideanSpace ℝ κ)
    (m : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (i : ι) :
    GameTheory.Coalition.shapleyValue (ellipticalTrueESGame q w
        (ProbabilityTheory.multivariateGaussian m S)) i =
      ⟪w i, m⟫_ℝ - (ProbabilityTheory.gaussianPDFReal 0 1
          (ProbabilityTheory.valueAtRisk (ProbabilityTheory.gaussianReal 0 1) q) / (1 - q)) *
        GameTheory.Coalition.shapleyValue (volatilityGame (fun j y ↦ ⟪w j, y⟫_ℝ)
          (ProbabilityTheory.multivariateGaussian m S)) i := by
  rw [ellipticalTrueESGame_multivariateGaussian w m hS hq, shapleyValue_ellipticalESGame _
      (fun j ↦ integrable_inner_multivariateGaussian m (w j) S) i,
    integral_inner_multivariateGaussian, gaussianUpperTailESConstant_apply]; rfl

end
end TrueBridges
end CanonicalBridge

/-! ### 4. Historical bootstrapping VaR and ES attribution (Section 5.2, Eqs. 50–51) -/

section HistoricalBootstrapping

variable {T : ℕ}

/-- Ascending order statistics `PL_1 ≤ ... ≤ PL_T` of a finite sample `x : Fin T → ℝ`. -/
@[expose] def rankedLosses (x : Fin T → ℝ) (k : Fin T) : ℝ :=
  ((List.ofFn x).mergeSort (· ≤ ·))[k.val]'(by simp)
theorem rankedLosses_def (x : Fin T → ℝ) :
    rankedLosses x = fun k : Fin T ↦ ((List.ofFn x).mergeSort (· ≤ ·))[k.val]'(by simp) := rfl
@[simp, grind =] theorem rankedLosses_apply (x : Fin T → ℝ) (k : Fin T) :
    rankedLosses x k = ((List.ofFn x).mergeSort (· ≤ ·))[k.val]'(by simp) := rfl

/-- `rankedLosses x` is monotonically nondecreasing in `Fin T`: `PL_1 ≤ ... ≤ PL_T`. -/
theorem monotone_rankedLosses (x : Fin T → ℝ) : Monotone (rankedLosses x) := by
  intro i j hij; simp only [rankedLosses_apply]
  exact (List.sortedLE_iff_getElem_le_getElem_of_le.mp List.sortedLE_mergeSort) hij

theorem rankedLosses_zero (k : Fin T) : rankedLosses (0 : Fin T → ℝ) k = 0 := by
  have hmem : rankedLosses (0 : Fin T → ℝ) k ∈ (List.ofFn (0 : Fin T → ℝ)).mergeSort (· ≤ ·) :=
    List.getElem_mem _
  rw [(List.mergeSort_perm (List.ofFn (0 : Fin T → ℝ)) (· ≤ ·)).mem_iff, List.mem_ofFn] at hmem
  exact hmem.choose_spec.symm

/-- Historical bootstrapping Value-at-Risk at rank `k : Fin T` (Section 5.2): `PL_{k+1}`. -/
@[expose] def historicalVaR (x : Fin T → ℝ) (k : Fin T) : ℝ := rankedLosses x k
theorem historicalVaR_def (x : Fin T → ℝ) : historicalVaR x = rankedLosses x := rfl
@[simp, grind =] theorem historicalVaR_apply (x : Fin T → ℝ) (k : Fin T) :
    historicalVaR x k = rankedLosses x k := rfl
theorem historicalVaR_zero (k : Fin T) : historicalVaR (0 : Fin T → ℝ) k = 0 := rankedLosses_zero k

/-- Historical bootstrapping ES (Section 5.2): `(k+1)⁻¹ ∑_{j ≤ k} PL_{j+1}`. -/
@[expose] def historicalES (x : Fin T → ℝ) (k : Fin T) : ℝ :=
  ((k.val + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ j ≤ k), rankedLosses x j
theorem historicalES_def (x : Fin T → ℝ) : historicalES x = fun k : Fin T ↦
    ((k.val + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ j ≤ k),
      rankedLosses x j := rfl
@[simp, grind =] theorem historicalES_apply (x : Fin T → ℝ) (k : Fin T) :
    historicalES x k = ((k.val + 1 : ℝ))⁻¹ *
      ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ j ≤ k), rankedLosses x j := rfl
theorem historicalES_zero (k : Fin T) : historicalES (0 : Fin T → ℝ) k = 0 := by
  rw [historicalES_apply]; simp only [rankedLosses_zero, Finset.sum_const_zero, mul_zero]

/-- Tail-average dominance: `historicalES x k ≤ historicalVaR x k`. -/
theorem historicalES_le_historicalVaR (x : Fin T → ℝ) (k : Fin T) :
    historicalES x k ≤ historicalVaR x k := by
  have hk_pos : (0 : ℝ) < k.val + 1 := by positivity
  have hcard : ((Finset.univ.filter (fun j : Fin T ↦ j ≤ k)).card : ℝ) = k.val + 1 := by
    rw [show Finset.univ.filter (fun j : Fin T ↦ j ≤ k) = Finset.Iic k by ext; simp,
      Fin.card_Iic]; push_cast; ring
  rw [historicalES_apply, historicalVaR_apply, inv_mul_le_iff₀ hk_pos, ← hcard,
    ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j hj ↦ monotone_rankedLosses x (Finset.mem_filter.mp hj).2

section HistoricalGames
variable {ι : Type*}

/-- Coalitional characteristic function `VaR^h(S)` (Eq. 50, `main.tex:706`). -/
@[expose] def historicalVaRGame (X : Fin T → ι → ℝ) (k : Fin T) (S : Finset ι) : ℝ :=
  historicalVaR (fun t : Fin T ↦ ∑ j ∈ S, X t j) k
theorem historicalVaRGame_def (X : Fin T → ι → ℝ) (k : Fin T) :
    historicalVaRGame X k = fun S ↦ historicalVaR (fun t : Fin T ↦ ∑ j ∈ S, X t j) k := rfl
@[simp, grind =] theorem historicalVaRGame_apply (X : Fin T → ι → ℝ) (k : Fin T) (S : Finset ι) :
    historicalVaRGame X k S = historicalVaR (fun t : Fin T ↦ ∑ j ∈ S, X t j) k := rfl

/-- `historicalVaRGame` satisfies `v ∅ = 0` and therefore defines a coalitional game. -/
theorem isCoalitionalGame_historicalVaRGame (X : Fin T → ι → ℝ) (k : Fin T) :
    IsCoalitionalGame (historicalVaRGame X k) := by
  rw [isCoalitionalGame_iff, historicalVaRGame_apply, show (fun t : Fin T ↦
      ∑ j ∈ (∅ : Finset ι), X t j) = 0 from funext fun _ ↦ by simp, historicalVaR_zero]

/-- Coalitional characteristic function `ES^h(S)` (Eq. 51, `main.tex:710`). -/
@[expose] def historicalESGame (X : Fin T → ι → ℝ) (k : Fin T) (S : Finset ι) : ℝ :=
  historicalES (fun t : Fin T ↦ ∑ j ∈ S, X t j) k
theorem historicalESGame_def (X : Fin T → ι → ℝ) (k : Fin T) :
    historicalESGame X k = fun S ↦ historicalES (fun t : Fin T ↦ ∑ j ∈ S, X t j) k := rfl
@[simp, grind =] theorem historicalESGame_apply (X : Fin T → ι → ℝ) (k : Fin T) (S : Finset ι) :
    historicalESGame X k S = historicalES (fun t : Fin T ↦ ∑ j ∈ S, X t j) k := rfl

/-- `historicalESGame` satisfies `v ∅ = 0` and therefore defines a coalitional game. -/
theorem isCoalitionalGame_historicalESGame (X : Fin T → ι → ℝ) (k : Fin T) :
    IsCoalitionalGame (historicalESGame X k) := by
  rw [isCoalitionalGame_iff, historicalESGame_apply, show (fun t : Fin T ↦
      ∑ j ∈ (∅ : Finset ι), X t j) = 0 from funext fun _ ↦ by simp, historicalES_zero]

/-- Coalition-wise dominance `ES^h(S) ≤ VaR^h(S)`. -/
theorem historicalESGame_le_historicalVaRGame (X : Fin T → ι → ℝ) (k : Fin T) (S : Finset ι) :
    historicalESGame X k S ≤ historicalVaRGame X k S :=
  historicalES_le_historicalVaR _ k

/-- Shapley efficiency for historical VaR (Section 5.2, `main.tex:712`). -/
theorem sum_shapleyValue_historicalVaRGame [Fintype ι] [DecidableEq ι] (X : Fin T → ι → ℝ)
    (k : Fin T) : ∑ i : ι, GameTheory.Coalition.shapleyValue (historicalVaRGame X k) i =
      historicalVaRGame X k Finset.univ :=
  sum_shapleyValue_of_isCoalitionalGame (isCoalitionalGame_historicalVaRGame X k)

/-- Shapley efficiency for historical ES (Section 5.2, `main.tex:712`). -/
theorem sum_shapleyValue_historicalESGame [Fintype ι] [DecidableEq ι] (X : Fin T → ι → ℝ)
    (k : Fin T) : ∑ i : ι, GameTheory.Coalition.shapleyValue (historicalESGame X k) i =
      historicalESGame X k Finset.univ :=
  sum_shapleyValue_of_isCoalitionalGame (isCoalitionalGame_historicalESGame X k)

end HistoricalGames

section EmpiricalMeasureBridge

private lemma card_filter_rankedLosses_eq (x : Fin T → ℝ) (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin T ↦ P (rankedLosses x i))).card =
      (Finset.univ.filter (fun t : Fin T ↦ P (x t))).card := by
  have hlist : List.ofFn (rankedLosses x) = (List.ofFn x).mergeSort (· ≤ ·) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp only [List.getElem_ofFn, rankedLosses_apply]
  have hsum := ((by rw [hlist]; exact List.mergeSort_perm (List.ofFn x) (· ≤ ·) :
    (List.ofFn (rankedLosses x)).Perm (List.ofFn x)).map (fun r ↦ if P r then 1 else 0)).sum_eq
  rw [List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn] at hsum
  simpa only [Function.comp_def, Finset.sum_boole, Nat.cast_id] using hsum

variable [NeZero T]

/-- **Canonical empirical-measure quantile bridge** (Section 5.2, `main.tex:700`):
`valueAtRisk (empiricalMeasureOfFintype x) u = rankedLosses x k` for every
`u ∈ (k / T, (k + 1) / T] ∩ (0, 1)`, including in the presence of sample ties. -/
theorem valueAtRisk_empiricalMeasureOfFintype_eq_rankedLosses (x : Fin T → ℝ) (k : Fin T) {u : ℝ}
    (hu : u ∈ Set.Ioc ((k.val : ℝ) / T) (((k.val : ℝ) + 1) / T)) (hu1 : u < 1) :
    ProbabilityTheory.valueAtRisk
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) u =
      rankedLosses x k := by
  classical
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  rw [ProbabilityTheory.valueAtRisk_apply,
    TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn x,
    Measure.quantile_map_finite_eq_iff _ x
      ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hT_pos.le) hu.1, hu1⟩]
  have hreal_pre (s : Set ℝ) : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))).real
      (x ⁻¹' s) = ((Finset.univ.filter (fun t : Fin T ↦ x t ∈ s)).card : ℝ) / T := by
    rw [show x ⁻¹' s = ((Finset.univ.filter (fun t : Fin T ↦ x t ∈ s) : Finset (Fin T)) :
        Set (Fin T)) from Set.ext fun _ ↦ by simp, measureReal_def,
      ProbabilityTheory.uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_fin]
  constructor
  · simp only [hreal_pre, Set.mem_Iio,
      ← card_filter_rankedLosses_eq x (fun r ↦ r < rankedLosses x k)]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hT_pos.le) hu.1
    exact_mod_cast (Finset.card_le_card fun i hi ↦ Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr
      (Nat.lt_of_not_ge fun hge ↦ (monotone_rankedLosses x (Fin.mk_le_mk.mpr hge)).not_gt
        (Finset.mem_filter.mp hi).2))).trans_eq (Fin.card_Iio k)
  · simp only [hreal_pre, Set.mem_Iic,
      ← card_filter_rankedLosses_eq x (fun r ↦ r ≤ rankedLosses x k)]
    refine le_trans hu.2 (div_le_div_of_nonneg_right ?_ hT_pos.le)
    exact_mod_cast (Fin.card_Iic k).symm.trans_le (Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, monotone_rankedLosses x (Finset.mem_Iic.mp hi)⟩)

/-- Specialization of `valueAtRisk_empiricalMeasureOfFintype_eq_rankedLosses` to
`1 - q = (k + 1) / T` (`k.val + 1 < T`). -/
theorem valueAtRisk_empiricalMeasureOfFintype_one_sub_eq_historicalVaR (x : Fin T → ℝ) (k : Fin T)
    (hk : k.val + 1 < T) :
    let q : ℝ := 1 - ((k.val : ℝ) + 1) / T;
    ProbabilityTheory.valueAtRisk (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
      (1 - q) = historicalVaR x k := by
  intro q; have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have h1q : 1 - q = ((k.val : ℝ) + 1) / T := by dsimp [q]; ring
  rw [historicalVaR_apply, h1q]
  exact valueAtRisk_empiricalMeasureOfFintype_eq_rankedLosses x k
    ⟨div_lt_div_of_pos_right (lt_add_one _) hT_pos, le_rfl⟩
    ((div_lt_one hT_pos).mpr (by exact_mod_cast hk))

/-- **Canonical empirical-measure Expected Shortfall bridge** (Section 5.2, `main.tex:700`):
for `q := 1 - (k.val + 1) / T ∈ [0, 1)`, `-expectedShortfall (empiricalMeasure (-x)) q = ES^h`. -/
theorem expectedShortfall_empiricalMeasureOfFintype_neg_eq_historicalES (x : Fin T → ℝ)
    (k : Fin T) :
    let q : ℝ := 1 - ((k.val : ℝ) + 1) / T;
    -ProbabilityTheory.expectedShortfall
        (TauCeti.Probability.empiricalMeasureOfFintype (fun t ↦ -x t) : Measure ℝ) q =
      historicalES x k := by
  intro q
  let μ : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
  let μ_neg : Measure ℝ :=
    (TauCeti.Probability.empiricalMeasureOfFintype (fun t ↦ -x t) : Measure ℝ)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have h1q : 1 - q = ((k.val : ℝ) + 1) / T := by dsimp [q]; ring
  have hμ_neg : μ_neg = μ.neg := by
    dsimp only [μ, μ_neg]; rw [Measure.neg_def, ← ProbabilityMeasure.toMeasure_map,
      TauCeti.Probability.map_empiricalMeasureOfFintype measurable_neg x]; rfl
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) / T
  have ha_le (n : ℕ) : a n ≤ a (n + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hT_pos.le
  have ha1 (j : Fin T) : a (j.val + 1) ≤ 1 := by
    dsimp [a]; rw [div_le_one hT_pos]; exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hq_I (j : Fin T) {w : ℝ} (hw : w ∈ Set.Ioo (a j.val) (a (j.val + 1))) :
      μ.quantile w = rankedLosses x j := by
    rw [← ProbabilityTheory.valueAtRisk_apply]
    exact valueAtRisk_empiricalMeasureOfFintype_eq_rankedLosses x j
      ⟨hw.1, by simpa [a] using hw.2.le⟩ (lt_of_lt_of_le hw.2 (ha1 j))
  have hquant_I (j : Fin T) (v : ℝ) (hv : v ∈ Set.Ioo (a j.val) (a (j.val + 1))) :
      μ_neg.quantile (1 - v) = -rankedLosses x j := by
    have hv0 : 0 < v := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hT_pos.le) hv.1
    have hv1 : v < 1 := lt_of_lt_of_le hv.2 (ha1 j)
    have hcont : ContinuousWithinAt μ.quantile (Set.Ioi v) v :=
      continuousWithinAt_const.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhdsGT hv.2] with w hw; exact hq_I j ⟨hv.1.trans hw.1, hw.2⟩)
        (hq_I j hv)
    rw [hμ_neg, Measure.quantile_neg (sub_pos.mpr hv1) (sub_lt_self 1 hv0), sub_sub_cancel,
      Measure.upperQuantile_eq_quantile_of_continuousWithinAt μ hcont, hq_I j hv]
  have hint_sub : (∫ u in Set.Ioo q 1, μ_neg.quantile u) =
      ∑ j ∈ Finset.range (k.val + 1), ∫ v in a j..a (j + 1), μ_neg.quantile (1 - v) := by
    have h := intervalIntegral.integral_comp_sub_left (f := μ_neg.quantile) (a := 0) (b := 1 - q) 1
    rw [sub_zero, show 1 - (1 - q) = q from sub_sub_cancel 1 q] at h
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
      (by linarith [show 0 < 1 - q by rw [h1q]; positivity] : q ≤ 1), ← h,
      ← show a 0 = 0 by simp [a], ← show a (k.val + 1) = 1 - q by dsimp [a]; push_cast; rw [h1q]]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦
      (intervalIntegrable_const (c := -rankedLosses x
        ⟨j, lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) k.isLt⟩)).congr_uIoo fun v hv ↦ by
        rw [Set.uIoo_of_le (ha_le j)] at hv; exact (hquant_I _ v hv).symm).symm
  have hbij : (∑ j ∈ Finset.range (k.val + 1), ∫ v in a j..a (j + 1), μ_neg.quantile (1 - v)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ j ≤ k), (T : ℝ)⁻¹ * (-rankedLosses x j) := by
    refine Finset.sum_bij (fun (j : ℕ) hj ↦
        (⟨j, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) k.isLt⟩ : Fin T))
      (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩) (fun _ _ _ _ h ↦ Fin.mk.inj h)
      (fun m hm ↦ ⟨m.val, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hm).2),
        Fin.ext rfl⟩) fun j hj ↦ ?_
    let jf : Fin T := ⟨j, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) k.isLt⟩
    rw [intervalIntegral.integral_of_le (ha_le j), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (hquant_I jf), setIntegral_const, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (ha_le j)), smul_eq_mul]
    dsimp [a]; push_cast; ring
  rw [ProbabilityTheory.expectedShortfall_apply]
  change -((1 - q)⁻¹ * ∫ u in Set.Ioo q 1, μ_neg.quantile u) = historicalES x k
  rw [hint_sub, hbij, ← Finset.mul_sum, Finset.sum_neg_distrib, historicalES_apply, h1q]
  field_simp [hT_pos.ne', show ((k.val : ℝ) + 1) ≠ 0 by positivity]

/-- Equivalence between `historicalVaRGame` and `rvValueAtRisk` on `uniformOn Set.univ`. -/
theorem historicalVaRGame_eq_rvValueAtRisk {ι : Type*} (X : Fin T → ι → ℝ) (k : Fin T)
    (hk : k.val + 1 < T) (S : Finset ι) :
    let q : ℝ := 1 - ((k.val : ℝ) + 1) / T;
    historicalVaRGame X k S = ProbabilityTheory.rvValueAtRisk (ProbabilityTheory.uniformOn
      (Set.univ : Set (Fin T))) (1 - q) (fun t ↦ ∑ j ∈ S, X t j) := by
  intro q; rw [historicalVaRGame_apply, ProbabilityTheory.rvValueAtRisk_apply,
    ← TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn]
  exact (valueAtRisk_empiricalMeasureOfFintype_one_sub_eq_historicalVaR _ k hk).symm

/-- Equivalence between `historicalESGame` and `-rvExpectedShortfall` on `uniformOn Set.univ`. -/
theorem historicalESGame_eq_neg_rvExpectedShortfall {ι : Type*} (X : Fin T → ι → ℝ) (k : Fin T)
    (S : Finset ι) :
    let q : ℝ := 1 - ((k.val : ℝ) + 1) / T;
    historicalESGame X k S = -ProbabilityTheory.rvExpectedShortfall (ProbabilityTheory.uniformOn
      (Set.univ : Set (Fin T))) q (fun t ↦ -(∑ j ∈ S, X t j)) := by
  intro q; rw [historicalESGame_apply, ProbabilityTheory.rvExpectedShortfall_apply,
    ← TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn]
  exact (expectedShortfall_empiricalMeasureOfFintype_neg_eq_historicalES _ k).symm

end EmpiricalMeasureBridge
end HistoricalBootstrapping

section HistoricalWitness

private lemma rankedLosses_fin4 {x : Fin 4 → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hperm : ([x 0, x 1, x 2, x 3] : List ℝ).Perm [a, b, c, d]) :
    rankedLosses x = ![a, b, c, d] := by
  have hmono : Monotone ![a, b, c, d] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  have hlist : (List.ofFn x).mergeSort (· ≤ ·) = List.ofFn ![a, b, c, d] :=
    List.Perm.eq_of_sortedLE List.sortedLE_mergeSort (List.sortedLE_ofFn_iff.mpr hmono)
      ((List.mergeSort_perm (List.ofFn x) (· ≤ ·)).trans (by simpa [List.ofFn_succ] using hperm))
  ext k; rw [rankedLosses_apply]; simp only [hlist, List.getElem_ofFn]

private lemma historicalES_fin4_k1 (x : Fin 4 → ℝ) :
    historicalES x 1 = (rankedLosses x 0 + rankedLosses x 1) / 2 := by
  rw [historicalES_apply, show Finset.univ.filter (fun j : Fin 4 ↦ j ≤ 1) = {0, 1} by decide,
    Finset.sum_pair (by decide)]; norm_num; ring

private lemma shapleyValue_fin2_eq (v : Finset (Fin 2) → ℝ) (hv : v ∅ = 0) :
    GameTheory.Coalition.shapleyValue v 0 = (v {0} + v Finset.univ - v {1}) / 2 ∧
      GameTheory.Coalition.shapleyValue v 1 = (v {1} + v Finset.univ - v {0}) / 2 := by
  have h0 : (Finset.univ.erase (0 : Fin 2)).powerset = {∅, {1}} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 2)).powerset = {∅, {0}} := by decide
  constructor <;> [rw [shapleyValue_eq_binom_sum, Fintype.card_fin, h0, Finset.sum_pair (by decide),
      show insert (0 : Fin 2) ∅ = ({0} : Finset (Fin 2)) from rfl,
      show insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ by decide, hv];
    rw [shapleyValue_eq_binom_sum, Fintype.card_fin, h1, Finset.sum_pair (by decide),
      show insert (1 : Fin 2) ∅ = ({1} : Finset (Fin 2)) from rfl,
      show insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ by decide, hv]] <;>
    · norm_num; ring

/-- **Non-vacuity `Fin 4` historical bootstrapping witness** (with two risk factors and ties). -/
theorem finFour_historical_witness :
    let X : Fin 4 → Fin 2 → ℝ := fun t j ↦
      if j = 0 then ![-4, 2, -2, 4] t else ![-1, -1, 3, 1] t
    let k : Fin 4 := 1
    IsCoalitionalGame (historicalVaRGame X k) ∧ IsCoalitionalGame (historicalESGame X k) ∧
      historicalVaRGame X k {0} = -2 ∧ historicalVaRGame X k {1} = -1 ∧
      historicalVaRGame X k Finset.univ = 1 ∧
      historicalESGame X k {0} = -3 ∧ historicalESGame X k {1} = -1 ∧
      historicalESGame X k Finset.univ = -2 ∧
      historicalESGame X k Finset.univ < historicalVaRGame X k Finset.univ ∧
      GameTheory.Coalition.shapleyValue (historicalVaRGame X k) 0 = 0 ∧
      GameTheory.Coalition.shapleyValue (historicalVaRGame X k) 1 = 1 ∧
      GameTheory.Coalition.shapleyValue (historicalESGame X k) 0 = -2 ∧
      GameTheory.Coalition.shapleyValue (historicalESGame X k) 1 = 0 := by
  intro X k
  have hrank0 : rankedLosses (fun t : Fin 4 ↦ ∑ j ∈ ({0} : Finset (Fin 2)), X t j) =
      ![-4, -2, 2, 4] := rankedLosses_fin4 (by norm_num) (by norm_num) (by norm_num)
    (by simpa [X] using List.Perm.swap (-2 : ℝ) 2 [4])
  have hrank1 : rankedLosses (fun t : Fin 4 ↦ ∑ j ∈ ({1} : Finset (Fin 2)), X t j) =
      ![-1, -1, 1, 3] := rankedLosses_fin4 (by norm_num) (by norm_num) (by norm_num)
    (by simpa [X] using List.Perm.swap (1 : ℝ) 3 [])
  have hrankU : rankedLosses (fun t : Fin 4 ↦ ∑ j ∈ (Finset.univ : Finset (Fin 2)), X t j) =
      ![-5, 1, 1, 5] := rankedLosses_fin4 (by norm_num) (by norm_num) (by norm_num)
    (by simp [Fin.sum_univ_two, X]; norm_num)
  have hV0 : historicalVaRGame X k {0} = -2 := (congrFun hrank0 k).trans rfl
  have hV1 : historicalVaRGame X k {1} = -1 := (congrFun hrank1 k).trans rfl
  have hVU : historicalVaRGame X k Finset.univ = 1 := (congrFun hrankU k).trans rfl
  have hE0 : historicalESGame X k {0} = -3 :=
    (historicalES_fin4_k1 _).trans (by rw [hrank0]; norm_num)
  have hE1 : historicalESGame X k {1} = -1 :=
    (historicalES_fin4_k1 _).trans (by rw [hrank1]; norm_num)
  have hEU : historicalESGame X k Finset.univ = -2 :=
    (historicalES_fin4_k1 _).trans (by rw [hrankU]; norm_num)
  have hV := isCoalitionalGame_historicalVaRGame X k
  have hE := isCoalitionalGame_historicalESGame X k
  have hShV := shapleyValue_fin2_eq (historicalVaRGame X k) ((isCoalitionalGame_iff _).mp hV)
  have hShE := shapleyValue_fin2_eq (historicalESGame X k) ((isCoalitionalGame_iff _).mp hE)
  rw [hV0, hV1, hVU] at hShV; rw [hE0, hE1, hEU] at hShE
  exact ⟨hV, hE, hV0, hV1, hVU, hE0, hE1, hEU, by rw [hEU, hVU]; norm_num,
    hShV.1.trans (by norm_num), hShV.2.trans (by norm_num),
    hShE.1.trans (by norm_num), hShE.2.trans (by norm_num)⟩

end HistoricalWitness

end Papers.arxiv_2103_05453
