module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Slavkovic, Roberto Molinari,
   "Perturbed M-Estimation: A Further Investigation of Robust Statistics for Differential
   Privacy", arXiv:2108.08266 (v1), https://arxiv.org/abs/2108.08266. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import PaperLib.Statistics.Asymptotic.MEstimator

/-!
# Definitions for Perturbed M-Estimation and Robust Differential Privacy

Core mathematical definitions from Slavkovic and Molinari, *Perturbed M-Estimation: A Further
Investigation of Robust Statistics for Differential Privacy* (`arXiv:2108.08266v1`):
differential privacy and dataset sensitivity, the gross-error contamination model and influence
function, general empirical M-estimators, the Robust Hyperbolic Tangent (`RobHyt`) loss and
score-derivative functions, and the Tuned Objective Perturbation mechanism.

## Main declarations

* `Papers.arxiv_2108_08266.AreNeighboringDatabases`,
  `Papers.arxiv_2108_08266.IsApproxDiffPrivate`,
  `Papers.arxiv_2108_08266.IsPureDiffPrivate`,
  `Papers.arxiv_2108_08266.globalSensitivity`,
  `Papers.arxiv_2108_08266.localSensitivity`: differential privacy and query sensitivity.
* `Papers.arxiv_2108_08266.contaminationModel`,
  `Papers.arxiv_2108_08266.sensitivityCurveMeasure`,
  `Papers.arxiv_2108_08266.HasInfluenceFunction`,
  `Papers.arxiv_2108_08266.grossErrorSensitivity`: contamination and B-robustness notions.
* `Papers.arxiv_2108_08266.empiricalRisk`, `Papers.arxiv_2108_08266.IsEmpiricalMinimizer`,
  `Papers.arxiv_2108_08266.robhytLoss`, `Papers.arxiv_2108_08266.robhytPsi`,
  `Papers.arxiv_2108_08266.robhytSecondDeriv`, `Papers.arxiv_2108_08266.robhytThirdDeriv`,
  `Papers.arxiv_2108_08266.l2EmpiricalRisk`, `Papers.arxiv_2108_08266.robhytEmpiricalRisk`,
  `Papers.arxiv_2108_08266.IsL2Estimator`, `Papers.arxiv_2108_08266.IsRobhytEstimator`:
  M-estimation and the Robust Hyperbolic Tangent (`RobHyt`) objective.
* `Papers.arxiv_2108_08266.perturbedRobhytObjective`,
  `Papers.arxiv_2108_08266.IsPerturbedMEstimator`,
  `Papers.arxiv_2108_08266.opmDelta`,
  `Papers.arxiv_2108_08266.opmNoiseUnnormDensity`,
  `Papers.arxiv_2108_08266.PerturbedMEstimationSetup`: Tuned Objective Perturbation.

## Source correspondence

From `main.tex` (`arXiv:2108.08266v1`):

- Section 2: `AreNeighboringDatabases`, `IsApproxDiffPrivate`,
  `IsPureDiffPrivate`, `globalSensitivity`, `localSensitivity`.
- Equation (1): `contaminationModel`, `sensitivityCurveMeasure`,
  `HasInfluenceFunction`, `grossErrorSensitivity`.
- Equation (2): `empiricalRisk`, `IsEmpiricalMinimizer`.
- Definition 1: `robhytLoss`, `robhytPsi`, `robhytSecondDeriv`, `robhytThirdDeriv`.
- Equations (3) & (4): `l2EmpiricalRisk`, `robhytEmpiricalRisk`,
  `IsL2Estimator`, `IsRobhytEstimator`.
- Definition 2, Equation (6), & Algorithm 1:
  `perturbedRobhytObjective`, `IsPerturbedMEstimator`, `opmDelta`, `opmNoiseUnnormDensity`,
  `PerturbedMEstimationSetup`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2108_08266

/-! ### 1. Differential Privacy and Sensitivity (Section 2) -/

/-- Two length-`n` datasets `D, D' : Fin n → 𝒟` are neighboring if they differ in at most one
coordinate (replacement-based differential privacy). -/
def AreNeighboringDatabases {n : ℕ} {𝒟 : Type*} (D D' : Fin n → 𝒟) : Prop :=
  ∃ i : Fin n, ∀ j : Fin n, j ≠ i → D j = D' j

/-- Unfolding lemma for `AreNeighboringDatabases`. -/
theorem areNeighboringDatabases_def {n : ℕ} {𝒟 : Type*} (D D' : Fin n → 𝒟) :
    AreNeighboringDatabases D D' = ∃ i : Fin n, ∀ j : Fin n, j ≠ i → D j = D' j := by rfl

/-- Characterization of `AreNeighboringDatabases`. -/
@[simp, grind =]
theorem areNeighboringDatabases_iff {n : ℕ} {𝒟 : Type*} {D D' : Fin n → 𝒟} :
    AreNeighboringDatabases D D' ↔ ∃ i : Fin n, ∀ j : Fin n, j ≠ i → D j = D' j := by exact Iff.rfl

/-- A randomized mechanism `M : (Fin n → 𝒟) → Measure 𝒴` satisfies `(ε, δ)`-differential
privacy if each `M D` is a probability measure and for all neighboring datasets `D, D'` and
every measurable output event `S`, `ℙ[M(D) ∈ S] ≤ exp(ε) * ℙ[M(D') ∈ S] + δ`. -/
def IsApproxDiffPrivate {n : ℕ} {𝒟 𝒴 : Type*} [MeasurableSpace 𝒴]
    (ε δ : ℝ) (M : (Fin n → 𝒟) → Measure 𝒴) : Prop :=
  (∀ D : Fin n → 𝒟, IsProbabilityMeasure (M D)) ∧
    ∀ D D' : Fin n → 𝒟, AreNeighboringDatabases D D' → ∀ S : Set 𝒴, MeasurableSet S →
      M D S ≤ ENNReal.ofReal (Real.exp ε) * M D' S + ENNReal.ofReal δ

/-- Unfolding lemma for `IsApproxDiffPrivate`. -/
theorem isApproxDiffPrivate_def {n : ℕ} {𝒟 𝒴 : Type*} [MeasurableSpace 𝒴]
    (ε δ : ℝ) (M : (Fin n → 𝒟) → Measure 𝒴) :
    IsApproxDiffPrivate ε δ M =
      ((∀ D : Fin n → 𝒟, IsProbabilityMeasure (M D)) ∧
        ∀ D D' : Fin n → 𝒟, AreNeighboringDatabases D D' → ∀ S : Set 𝒴, MeasurableSet S →
          M D S ≤ ENNReal.ofReal (Real.exp ε) * M D' S + ENNReal.ofReal δ) := by
  rfl

/-- Characterization of `IsApproxDiffPrivate`. -/
theorem isApproxDiffPrivate_iff {n : ℕ} {𝒟 𝒴 : Type*} [MeasurableSpace 𝒴]
    {ε δ : ℝ} {M : (Fin n → 𝒟) → Measure 𝒴} :
    IsApproxDiffPrivate ε δ M ↔
      (∀ D : Fin n → 𝒟, IsProbabilityMeasure (M D)) ∧
        ∀ D D' : Fin n → 𝒟, AreNeighboringDatabases D D' → ∀ S : Set 𝒴, MeasurableSet S →
          M D S ≤ ENNReal.ofReal (Real.exp ε) * M D' S + ENNReal.ofReal δ := by
  exact Iff.rfl

/-- A randomized mechanism `M : (Fin n → 𝒟) → Measure 𝒴` satisfies pure `ε`-differential
privacy when `δ = 0`. -/
def IsPureDiffPrivate {n : ℕ} {𝒟 𝒴 : Type*} [MeasurableSpace 𝒴]
    (ε : ℝ) (M : (Fin n → 𝒟) → Measure 𝒴) : Prop :=
  IsApproxDiffPrivate ε 0 M

/-- Unfolding lemma for `IsPureDiffPrivate`. -/
theorem isPureDiffPrivate_def {n : ℕ} {𝒟 𝒴 : Type*} [MeasurableSpace 𝒴]
    (ε : ℝ) (M : (Fin n → 𝒟) → Measure 𝒴) :
    IsPureDiffPrivate ε M = IsApproxDiffPrivate ε 0 M := by rfl

/-- The global sensitivity `GS_f = sup_{D ~ D'} ‖f(D) - f(D')‖` of a query `f` into a seminormed
space `E`. -/
noncomputable def globalSensitivity {n : ℕ} {𝒟 E : Type*} [SeminormedAddCommGroup E]
    (f : (Fin n → 𝒟) → E) : ℝ :=
  ⨆ p : {p : (Fin n → 𝒟) × (Fin n → 𝒟) // AreNeighboringDatabases p.1 p.2},
    ‖f p.1.1 - f p.1.2‖

/-- Unfolding lemma for `globalSensitivity`. -/
theorem globalSensitivity_def {n : ℕ} {𝒟 E : Type*} [SeminormedAddCommGroup E]
    (f : (Fin n → 𝒟) → E) :
    globalSensitivity f =
      ⨆ p : {p : (Fin n → 𝒟) × (Fin n → 𝒟) // AreNeighboringDatabases p.1 p.2},
        ‖f p.1.1 - f p.1.2‖ := by rfl

/-- The local sensitivity `LS_f(D) = sup_{D' ~ D} ‖f(D) - f(D')‖` at a fixed reference
dataset `D`. -/
noncomputable def localSensitivity {n : ℕ} {𝒟 E : Type*} [SeminormedAddCommGroup E]
    (f : (Fin n → 𝒟) → E) (D : Fin n → 𝒟) : ℝ :=
  ⨆ D' : {D' : Fin n → 𝒟 // AreNeighboringDatabases D D'}, ‖f D - f D'.1‖

/-- Unfolding lemma for `localSensitivity`. -/
theorem localSensitivity_def {n : ℕ} {𝒟 E : Type*} [SeminormedAddCommGroup E]
    (f : (Fin n → 𝒟) → E) (D : Fin n → 𝒟) :
    localSensitivity f D =
      ⨆ D' : {D' : Fin n → 𝒟 // AreNeighboringDatabases D D'}, ‖f D - f D'.1‖ := by rfl

/-! ### 2. Gross-Error Contamination, Influence Function, and GES (Section 2.1) -/

/-- The gross-error contamination model `F_λ = (1 - λ) F + λ G` for contamination weight `λ`
between two measures `F` and `G`. -/
noncomputable def contaminationModel {𝒵 : Type*} [MeasurableSpace 𝒵]
    (lam : ℝ) (F G : Measure 𝒵) : Measure 𝒵 :=
  ENNReal.ofReal (1 - lam) • F + ENNReal.ofReal lam • G

/-- Unfolding lemma for `contaminationModel`. -/
theorem contaminationModel_def {𝒵 : Type*} [MeasurableSpace 𝒵]
    (lam : ℝ) (F G : Measure 𝒵) :
    contaminationModel lam F G =
      ENNReal.ofReal (1 - lam) • F + ENNReal.ofReal lam • G := by rfl

/-- The finite-sample sensitivity curve mixture `((n - 1) / n) F_n + (1 / n) δ_{z₀}`
at `λ = 1/n`. -/
noncomputable def sensitivityCurveMeasure {𝒵 : Type*} [MeasurableSpace 𝒵]
    (n : ℕ) (F_n : Measure 𝒵) (z₀ : 𝒵) : Measure 𝒵 :=
  contaminationModel ((1 : ℝ) / (n : ℝ)) F_n (Measure.dirac z₀)

/-- Unfolding lemma for `sensitivityCurveMeasure`. -/
theorem sensitivityCurveMeasure_def {𝒵 : Type*} [MeasurableSpace 𝒵]
    (n : ℕ) (F_n : Measure 𝒵) (z₀ : 𝒵) :
    sensitivityCurveMeasure n F_n z₀ =
      contaminationModel ((1 : ℝ) / (n : ℝ)) F_n (Measure.dirac z₀) := by rfl

/-- A statistical functional `T : Measure 𝒵 → E` has influence function value `v` at `(z₀, F)` if
`λ⁻¹ • (T((1 - λ) F + λ δ_{z₀}) - T(F)) → v` as `λ → 0⁺`. -/
def HasInfluenceFunction {𝒵 E : Type*} [MeasurableSpace 𝒵] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : Measure 𝒵 → E) (F : Measure 𝒵) (z₀ : 𝒵) (v : E) : Prop :=
  Tendsto (fun lam : ℝ ↦ lam⁻¹ • (T (contaminationModel lam F (Measure.dirac z₀)) - T F))
    (𝓝[>] 0) (𝓝 v)

/-- Unfolding lemma for `HasInfluenceFunction`. -/
theorem hasInfluenceFunction_def {𝒵 E : Type*} [MeasurableSpace 𝒵] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : Measure 𝒵 → E) (F : Measure 𝒵) (z₀ : 𝒵) (v : E) :
    HasInfluenceFunction T F z₀ v =
      Tendsto (fun lam : ℝ ↦ lam⁻¹ • (T (contaminationModel lam F (Measure.dirac z₀)) - T F))
        (𝓝[>] 0) (𝓝 v) := by rfl

/-- The Gross Error Sensitivity `γ(T, F) = sup_{z₀} ‖IF_T(z₀, F)‖` given an influence function
map `ifVal : 𝒵 → E`. -/
noncomputable def grossErrorSensitivity {𝒵 E : Type*} [SeminormedAddCommGroup E]
    (ifVal : 𝒵 → E) : ℝ :=
  ⨆ z₀ : 𝒵, ‖ifVal z₀‖

/-- Unfolding lemma for `grossErrorSensitivity`. -/
theorem grossErrorSensitivity_def {𝒵 E : Type*} [SeminormedAddCommGroup E]
    (ifVal : 𝒵 → E) :
    grossErrorSensitivity ifVal = ⨆ z₀ : 𝒵, ‖ifVal z₀‖ := by rfl

/-! ### 3. Empirical Risk, RobHyt Loss, and Non-Private M-Estimators (Section 3.1) -/

/-- The empirical risk `(1 / n) ∑_{i=1}^n loss θ (d i)` on a sample `d : Fin n → 𝒟`. -/
noncomputable def empiricalRisk {n : ℕ} {Θ 𝒟 : Type*}
    (loss : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, loss θ (d i)

/-- Unfolding lemma for `empiricalRisk`. -/
theorem empiricalRisk_def {n : ℕ} {Θ 𝒟 : Type*} (loss : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) :
    empiricalRisk loss d θ = (1 / (n : ℝ)) * ∑ i : Fin n, loss θ (d i) := by rfl

/-- Evaluation lemma for `empiricalRisk`. -/
@[simp]
theorem empiricalRisk_apply {n : ℕ} {Θ 𝒟 : Type*} (loss : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) :
    empiricalRisk loss d θ = (1 / (n : ℝ)) * ∑ i : Fin n, loss θ (d i) := by rfl

/-- `θ_hat ∈ Θ` is an exact empirical risk minimizer of `loss` over `Θ`. -/
def IsEmpiricalMinimizer {n : ℕ} {Θ 𝒟 : Type*}
    (Θ_set : Set Θ) (loss : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ_hat : Θ) : Prop :=
  θ_hat ∈ Θ_set ∧ ∀ θ ∈ Θ_set, empiricalRisk loss d θ_hat ≤ empiricalRisk loss d θ

/-- Unfolding lemma for `IsEmpiricalMinimizer`. -/
theorem isEmpiricalMinimizer_def {n : ℕ} {Θ 𝒟 : Type*}
    (Θ_set : Set Θ) (loss : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ_hat : Θ) :
    IsEmpiricalMinimizer Θ_set loss d θ_hat =
      (θ_hat ∈ Θ_set ∧ ∀ θ ∈ Θ_set, empiricalRisk loss d θ_hat ≤ empiricalRisk loss d θ) := by rfl

/-- Characterization of `IsEmpiricalMinimizer`. -/
@[simp, grind =]
theorem isEmpiricalMinimizer_iff {n : ℕ} {Θ 𝒟 : Type*}
    {Θ_set : Set Θ} {loss : Θ → 𝒟 → ℝ} {d : Fin n → 𝒟} {θ_hat : Θ} :
    IsEmpiricalMinimizer Θ_set loss d θ_hat ↔
      θ_hat ∈ Θ_set ∧ ∀ θ ∈ Θ_set, empiricalRisk loss d θ_hat ≤ empiricalRisk loss d θ := by
  exact Iff.rfl

/-- The Robust Hyperbolic Tangent (`RobHyt`) loss function
`ρ_k(z) := (k^2 / 2) * log(cosh((2 / k) * z))` for tuning parameter `k > 0`. -/
noncomputable def robhytLoss (k z : ℝ) : ℝ :=
  (k ^ 2 / 2) * Real.log (Real.cosh ((2 / k) * z))

/-- Unfolding lemma for `robhytLoss`. -/
theorem robhytLoss_def (k z : ℝ) :
    robhytLoss k z = (k ^ 2 / 2) * Real.log (Real.cosh ((2 / k) * z)) := by rfl

/-- Evaluation lemma for `robhytLoss`. -/
@[simp]
theorem robhytLoss_apply (k z : ℝ) :
    robhytLoss k z = (k ^ 2 / 2) * Real.log (Real.cosh ((2 / k) * z)) := by rfl

/-- The first derivative of the RobHyt loss, `ψ_k(z) := k * tanh((2 / k) * z)`. -/
noncomputable def robhytPsi (k z : ℝ) : ℝ :=
  k * Real.tanh ((2 / k) * z)

/-- Unfolding lemma for `robhytPsi`. -/
theorem robhytPsi_def (k z : ℝ) :
    robhytPsi k z = k * Real.tanh ((2 / k) * z) := by rfl

/-- Evaluation lemma for `robhytPsi`. -/
@[simp]
theorem robhytPsi_apply (k z : ℝ) :
    robhytPsi k z = k * Real.tanh ((2 / k) * z) := by rfl

/-- The second derivative of the RobHyt loss, `ρ_k''(z) = 2 * sech^2((2 / k) * z)`. -/
noncomputable def robhytSecondDeriv (k z : ℝ) : ℝ :=
  2 * (Real.cosh ((2 / k) * z))⁻¹ ^ 2

/-- Unfolding lemma for `robhytSecondDeriv`. -/
theorem robhytSecondDeriv_def (k z : ℝ) :
    robhytSecondDeriv k z = 2 * (Real.cosh ((2 / k) * z))⁻¹ ^ 2 := by rfl

/-- Evaluation lemma for `robhytSecondDeriv`. -/
@[simp]
theorem robhytSecondDeriv_apply (k z : ℝ) :
    robhytSecondDeriv k z = 2 * (Real.cosh ((2 / k) * z))⁻¹ ^ 2 := by rfl

/-- The third derivative of the RobHyt loss,
`ρ_k'''(z) = -(8 / k) * tanh((2 / k) * z) * sech^2((2 / k) * z)`. -/
noncomputable def robhytThirdDeriv (k z : ℝ) : ℝ :=
  -(8 / k) * Real.tanh ((2 / k) * z) * (Real.cosh ((2 / k) * z))⁻¹ ^ 2

/-- Unfolding lemma for `robhytThirdDeriv`. -/
theorem robhytThirdDeriv_def (k z : ℝ) :
    robhytThirdDeriv k z =
      -(8 / k) * Real.tanh ((2 / k) * z) * (Real.cosh ((2 / k) * z))⁻¹ ^ 2 := by rfl

/-- Evaluation lemma for `robhytThirdDeriv`. -/
@[simp]
theorem robhytThirdDeriv_apply (k z : ℝ) :
    robhytThirdDeriv k z =
      -(8 / k) * Real.tanh ((2 / k) * z) * (Real.cosh ((2 / k) * z))⁻¹ ^ 2 := by rfl

/-- The empirical `L_2` score risk `(1 / n) ∑_{i=1}^n s(θ; d_i)^2`. -/
noncomputable def l2EmpiricalRisk {n : ℕ} {Θ 𝒟 : Type*}
    (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) : ℝ :=
  empiricalRisk (fun θ' x ↦ (s θ' x) ^ 2) d θ

/-- Unfolding lemma for `l2EmpiricalRisk`. -/
theorem l2EmpiricalRisk_def {n : ℕ} {Θ 𝒟 : Type*} (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) :
    l2EmpiricalRisk s d θ = (1 / (n : ℝ)) * ∑ i : Fin n, (s θ (d i)) ^ 2 := by rfl

/-- Evaluation lemma for `l2EmpiricalRisk`. -/
@[simp]
theorem l2EmpiricalRisk_apply {n : ℕ} {Θ 𝒟 : Type*} (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) :
    l2EmpiricalRisk s d θ = (1 / (n : ℝ)) * ∑ i : Fin n, (s θ (d i)) ^ 2 := by rfl

/-- The empirical RobHyt score risk `(1 / n) ∑_{i=1}^n ρ_k(s(θ; d_i))`. -/
noncomputable def robhytEmpiricalRisk {n : ℕ} {Θ 𝒟 : Type*}
    (k : ℝ) (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) : ℝ :=
  empiricalRisk (fun θ' x ↦ robhytLoss k (s θ' x)) d θ

/-- Unfolding lemma for `robhytEmpiricalRisk`. -/
theorem robhytEmpiricalRisk_def {n : ℕ} {Θ 𝒟 : Type*}
    (k : ℝ) (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) :
    robhytEmpiricalRisk k s d θ = (1 / (n : ℝ)) * ∑ i : Fin n, robhytLoss k (s θ (d i)) := by rfl

/-- Evaluation lemma for `robhytEmpiricalRisk`. -/
@[simp]
theorem robhytEmpiricalRisk_apply {n : ℕ} {Θ 𝒟 : Type*}
    (k : ℝ) (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) :
    robhytEmpiricalRisk k s d θ = (1 / (n : ℝ)) * ∑ i : Fin n, robhytLoss k (s θ (d i)) := by rfl

/-- `θ_tilde ∈ Θ` is an `L_2` score M-estimator (minimizer of `l2EmpiricalRisk`). -/
def IsL2Estimator {n : ℕ} {Θ 𝒟 : Type*}
    (Θ_set : Set Θ) (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ_tilde : Θ) : Prop :=
  IsEmpiricalMinimizer Θ_set (fun θ' x ↦ (s θ' x) ^ 2) d θ_tilde

/-- Unfolding lemma for `IsL2Estimator`. -/
theorem isL2Estimator_def {n : ℕ} {Θ 𝒟 : Type*}
    (Θ_set : Set Θ) (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ_tilde : Θ) :
    IsL2Estimator Θ_set s d θ_tilde =
      (θ_tilde ∈ Θ_set ∧ ∀ θ ∈ Θ_set, l2EmpiricalRisk s d θ_tilde ≤ l2EmpiricalRisk s d θ) := by rfl

/-- `θ_hat ∈ Θ` is a non-private RobHyt M-estimator (minimizer of `robhytEmpiricalRisk`). -/
def IsRobhytEstimator {n : ℕ} {Θ 𝒟 : Type*}
    (Θ_set : Set Θ) (k : ℝ) (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ_hat : Θ) : Prop :=
  IsEmpiricalMinimizer Θ_set (fun θ' x ↦ robhytLoss k (s θ' x)) d θ_hat

/-- Unfolding lemma for `IsRobhytEstimator`. -/
theorem isRobhytEstimator_def {n : ℕ} {Θ 𝒟 : Type*}
    (Θ_set : Set Θ) (k : ℝ) (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ_hat : Θ) :
    IsRobhytEstimator Θ_set k s d θ_hat =
      (θ_hat ∈ Θ_set ∧
        ∀ θ ∈ Θ_set, robhytEmpiricalRisk k s d θ_hat ≤ robhytEmpiricalRisk k s d θ) := by rfl

/-! ### 4. Tuned Objective Perturbation Mechanism (Section 3.2) -/

/-- The perturbed RobHyt objective function
`L_DP(θ) = (1/n) ∑_{i=1}^n ρ_k(s(θ; d_i)) + (Δ_k / (2n)) ‖θ‖^2 + ⟪b_k, θ⟫ / n`. -/
noncomputable def perturbedRobhytObjective {n : ℕ} {E 𝒟 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k Δ_k : ℝ) (b_k : E) (s : E → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : E) : ℝ :=
  robhytEmpiricalRisk k s d θ + (Δ_k / (2 * (n : ℝ))) * ‖θ‖ ^ 2 + inner ℝ b_k θ / (n : ℝ)

/-- Unfolding lemma for `perturbedRobhytObjective`. -/
theorem perturbedRobhytObjective_def {n : ℕ} {E 𝒟 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k Δ_k : ℝ) (b_k : E) (s : E → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : E) :
    perturbedRobhytObjective k Δ_k b_k s d θ =
      robhytEmpiricalRisk k s d θ + (Δ_k / (2 * (n : ℝ))) * ‖θ‖ ^ 2 + inner ℝ b_k θ / (n : ℝ) := by
  rfl

/-- Evaluation lemma for `perturbedRobhytObjective`. -/
@[simp]
theorem perturbedRobhytObjective_apply {n : ℕ} {E 𝒟 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k Δ_k : ℝ) (b_k : E) (s : E → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : E) :
    perturbedRobhytObjective k Δ_k b_k s d θ =
      robhytEmpiricalRisk k s d θ + (Δ_k / (2 * (n : ℝ))) * ‖θ‖ ^ 2 + inner ℝ b_k θ / (n : ℝ) := by
  rfl

/-- `θ_dp ∈ Θ` is a Perturbed M-Estimator (minimizer of `perturbedRobhytObjective` on `Θ`). -/
def IsPerturbedMEstimator {n : ℕ} {E 𝒟 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Θ_set : Set E) (k Δ_k : ℝ) (b_k : E) (s : E → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ_dp : E) : Prop :=
  θ_dp ∈ Θ_set ∧
    ∀ θ ∈ Θ_set,
      perturbedRobhytObjective k Δ_k b_k s d θ_dp ≤ perturbedRobhytObjective k Δ_k b_k s d θ

/-- Unfolding lemma for `IsPerturbedMEstimator`. -/
theorem isPerturbedMEstimator_def {n : ℕ} {E 𝒟 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Θ_set : Set E) (k Δ_k : ℝ) (b_k : E) (s : E → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ_dp : E) :
    IsPerturbedMEstimator Θ_set k Δ_k b_k s d θ_dp =
      (θ_dp ∈ Θ_set ∧ ∀ θ ∈ Θ_set,
        perturbedRobhytObjective k Δ_k b_k s d θ_dp ≤
          perturbedRobhytObjective k Δ_k b_k s d θ) := by rfl

/-- Regularization parameter `Δ_k = 2 λ_k / ε` in Step 1 of Algorithm 1. -/
noncomputable def opmDelta (eps lam_k : ℝ) : ℝ :=
  2 * lam_k / eps

/-- Unfolding lemma for `opmDelta`. -/
theorem opmDelta_def (eps lam_k : ℝ) : opmDelta eps lam_k = 2 * lam_k / eps := by rfl

/-- Evaluation lemma for `opmDelta`. -/
@[simp]
theorem opmDelta_apply (eps lam_k : ℝ) : opmDelta eps lam_k = 2 * lam_k / eps := by rfl

/-- Unnormalized perturbation noise density `exp(-(ε / (2 ξ_k)) ‖b‖)` in Step 2 of Algorithm 1. -/
noncomputable def opmNoiseUnnormDensity {E : Type*} [SeminormedAddCommGroup E]
    (eps xi_k : ℝ) (b : E) : ℝ :=
  Real.exp (-(eps / (2 * xi_k)) * ‖b‖)

/-- Unfolding lemma for `opmNoiseUnnormDensity`. -/
theorem opmNoiseUnnormDensity_def {E : Type*} [SeminormedAddCommGroup E]
    (eps xi_k : ℝ) (b : E) :
    opmNoiseUnnormDensity eps xi_k b = Real.exp (-(eps / (2 * xi_k)) * ‖b‖) := by rfl

/-- Evaluation lemma for `opmNoiseUnnormDensity`. -/
@[simp]
theorem opmNoiseUnnormDensity_apply {E : Type*} [SeminormedAddCommGroup E]
    (eps xi_k : ℝ) (b : E) :
    opmNoiseUnnormDensity eps xi_k b = Real.exp (-(eps / (2 * xi_k)) * ‖b‖) := by rfl

/-- Valid hyperparameter and sensitivity-bound specification for Algorithm 1
(Tuned Objective Perturbation): privacy budget `ε > 0`, RobHyt tuning constant `k > 0`,
convex parameter domain `Θ`, convex RobHyt component losses, gradient bound `ξ_k > 0`, and
Hessian operator bound `λ_k > 0`. -/
structure PerturbedMEstimationSetup (E 𝒟 : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Privacy-loss budget `ε > 0`. -/
  eps : ℝ
  /-- RobHyt tuning constant `k > 0`. -/
  k : ℝ
  /-- Convex parameter domain `Θ ⊆ E`. -/
  domain : Set E
  /-- Score function `s(θ; d)`. -/
  score : E → 𝒟 → ℝ
  /-- Upper bound `ξ_k > 0` on `‖∇_θ ρ_k(s(θ; d))‖`. -/
  xiK : ℝ
  /-- Upper bound `λ_k > 0` on the Hessian operator norm of `ρ_k(s(θ; d))`. -/
  lamK : ℝ
  /-- Positivity of privacy budget `ε`. -/
  eps_pos : 0 < eps
  /-- Positivity of RobHyt tuning constant `k`. -/
  k_pos : 0 < k
  /-- Convexity of the parameter domain `Θ`. -/
  domain_convex : Convex ℝ domain
  /-- Nonemptiness of the parameter domain `Θ`. -/
  domain_nonempty : domain.Nonempty
  /-- Convexity of each composite loss `θ ↦ ρ_k(s(θ; d))` on `domain`. -/
  loss_convex : ∀ d : 𝒟, ConvexOn ℝ domain (fun θ ↦ robhytLoss k (score θ d))
  /-- Positivity of gradient sensitivity bound `ξ_k`. -/
  xiK_pos : 0 < xiK
  /-- Positivity of Hessian sensitivity bound `λ_k`. -/
  lamK_pos : 0 < lamK
  /-- Gradient sensitivity bound `‖D(ρ_k ∘ s(·, d))(θ)‖ ≤ ξ_k` on `domain`. -/
  grad_bound : ∀ d : 𝒟, ∀ θ ∈ domain, ‖fderiv ℝ (fun θ' ↦ robhytLoss k (score θ' d)) θ‖ ≤ xiK
  /-- Hessian operator bound `‖D^2(ρ_k ∘ s(·, d))(θ)‖ ≤ λ_k` on `domain`. -/
  hess_bound : ∀ d : 𝒟, ∀ θ ∈ domain,
    ‖fderiv ℝ (fderiv ℝ (fun θ' ↦ robhytLoss k (score θ' d))) θ‖ ≤ lamK

end Papers.arxiv_2108_08266
