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

public import Papers.arxiv_2108_08266.RobHytCalculus
public import Mathlib.Analysis.Convex.Strong
public import PaperLib.Statistics.LinearModel.MultipleOLS

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Tuned Objective Perturbation, Sensitivity Bounds, and Regression Applications

Formalizes the differential privacy sensitivity properties, gross-error contamination and
influence-function bounds, first- and second-order Fréchet derivative chain-rule bounds for the
Perturbed M-Estimation mechanism, strong convexity, existence, and uniqueness of the perturbed
RobHyt M-estimator, and concrete linear and logistic regression instantiations from Sections 2,
3.2, and 4 of Slavkovic and Molinari (*Perturbed M-Estimation: A Further Investigation of Robust
Statistics for Differential Privacy*, `arXiv:2108.08266v1`).

## Main declarations

* `Papers.arxiv_2108_08266.areNeighboringDatabases_refl`,
  `Papers.arxiv_2108_08266.areNeighboringDatabases_symm`,
  `Papers.arxiv_2108_08266.IsApproxDiffPrivate.mono`,
  `Papers.arxiv_2108_08266.IsPureDiffPrivate.isApproxDiffPrivate`,
  `Papers.arxiv_2108_08266.isPureDiffPrivate_const`,
  `Papers.arxiv_2108_08266.localSensitivity_le_globalSensitivity`,
  `Papers.arxiv_2108_08266.empiricalMean`,
  `Papers.arxiv_2108_08266.globalSensitivity_empiricalMean_le`,
  `Papers.arxiv_2108_08266.globalSensitivity_empiricalMean_robhytPsi_le`:
  differential privacy monotonicity and empirical-mean / `ψ_k`-score sensitivity bounds.
* `Papers.arxiv_2108_08266.isProbabilityMeasure_contaminationModel`,
  `Papers.arxiv_2108_08266.sensitivityCurveMeasure_eq`,
  `Papers.arxiv_2108_08266.scalarMEstimatorIF`,
  `Papers.arxiv_2108_08266.grossErrorSensitivity_scalarMEstimatorIF_robhyt_le`,
  `Papers.arxiv_2108_08266.hasInfluenceFunction_linearFunctional`:
  gross-error contamination model, sensitivity curve, and bounded gross error sensitivity.
* `Papers.arxiv_2108_08266.hasFDerivAt_robhytLoss_comp`,
  `Papers.arxiv_2108_08266.norm_fderiv_robhytLoss_comp_le`,
  `Papers.arxiv_2108_08266.hasFDerivAt_fderiv_robhytLoss_comp`,
  `Papers.arxiv_2108_08266.norm_fderiv_fderiv_robhytLoss_comp_le`:
  chain-rule gradient and Hessian operator-norm bounds for `ρ_k ∘ s(·, d)`.
* `Papers.arxiv_2108_08266.strongConvexOn_perturbedRobhytObjective`,
  `Papers.arxiv_2108_08266.PerturbedMEstimationSetup.strongConvexOn_perturbedRobhytObjective`,
  `Papers.arxiv_2108_08266.PerturbedMEstimationSetup.eq_of_isPerturbedMEstimator`,
  `Papers.arxiv_2108_08266.PerturbedMEstimationSetup.existsUnique_isPerturbedMEstimator`:
  strong convexity, uniqueness, and existence of the Perturbed M-Estimator `θ̂_DP`.
* `Papers.arxiv_2108_08266.linearScore`,
  `Papers.arxiv_2108_08266.linearRegressionPerturbedSetup`,
  `Papers.arxiv_2108_08266.isL2Estimator_linearScore_iff_eq_multipleOlsEstimate`,
  `Papers.arxiv_2108_08266.logisticLink`,
  `Papers.arxiv_2108_08266.logisticScore`,
  `Papers.arxiv_2108_08266.logisticRegressionConvexRadius`,
  `Papers.arxiv_2108_08266.convexOn_robhytLoss_logisticScore_closedBall`,
  `Papers.arxiv_2108_08266.logisticRegressionPerturbedSetup`,
  `Papers.arxiv_2108_08266.logisticRegressionClosedBallSetup`:
  concrete linear and logistic regression instantiations.

## Source correspondence

From `main.tex` (`arXiv:2108.08266v1`):

- Section 2 (lines 189–200): `areNeighboringDatabases_refl`,
  `areNeighboringDatabases_symm`, `IsApproxDiffPrivate.mono`,
  `IsPureDiffPrivate.isApproxDiffPrivate`, `isPureDiffPrivate_const`,
  `localSensitivity_le_globalSensitivity`, `globalSensitivity_empiricalMean_le`,
  `globalSensitivity_empiricalMean_robhytPsi_le`.
- Equation (1) (lines 206–238, 273–276):
  `isProbabilityMeasure_contaminationModel`, `sensitivityCurveMeasure_eq`, `scalarMEstimatorIF`,
  `grossErrorSensitivity_scalarMEstimatorIF_robhyt_le`, `hasInfluenceFunction_linearFunctional`.
- Definition 2, Equation (6), & Algorithm 1 (lines 353–397):
  `hasFDerivAt_robhytLoss_comp`, `norm_fderiv_robhytLoss_comp_le`,
  `hasFDerivAt_fderiv_robhytLoss_comp`, `norm_fderiv_fderiv_robhytLoss_comp_le`,
  `strongConvexOn_perturbedRobhytObjective`,
  `PerturbedMEstimationSetup.eq_of_isPerturbedMEstimator`,
  `PerturbedMEstimationSetup.existsUnique_isPerturbedMEstimator`.
- Section 4 (lines 408–560): `linearScore`, `linearRegressionPerturbedSetup`,
  `isL2Estimator_linearScore_iff_eq_multipleOlsEstimate`, `logisticLink`, `logisticScore`,
  `logisticRegressionConvexRadius`, `convexOn_robhytLoss_logisticScore_closedBall`,
  `logisticRegressionPerturbedSetup`, `logisticRegressionClosedBallSetup`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2108_08266

/-! ### 1. Differential Privacy and Dataset Sensitivity (Section 2) -/

/-- Reflexivity of the neighboring-database relation for positive sample sizes `n > 0`. -/
theorem areNeighboringDatabases_refl {n : ℕ} {𝒟 : Type*} (hn : 0 < n) (D : Fin n → 𝒟) :
    AreNeighboringDatabases D D := by
  rw [areNeighboringDatabases_iff]
  exact ⟨⟨0, hn⟩, fun _ _ ↦ rfl⟩

/-- Symmetry of the neighboring-database relation. -/
theorem areNeighboringDatabases_symm {n : ℕ} {𝒟 : Type*} {D D' : Fin n → 𝒟}
    (h : AreNeighboringDatabases D D') : AreNeighboringDatabases D' D := by
  rw [areNeighboringDatabases_iff] at h ⊢
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun j hj ↦ (hi j hj).symm⟩

/-- Monotonicity of `(ε, δ)`-differential privacy with respect to larger privacy budgets
`ε ≤ ε'` and failure probabilities `δ ≤ δ'`. -/
theorem IsApproxDiffPrivate.mono {n : ℕ} {𝒟 𝒴 : Type*} [MeasurableSpace 𝒴]
    {ε ε' δ δ' : ℝ} {M : (Fin n → 𝒟) → Measure 𝒴}
    (hM : IsApproxDiffPrivate ε δ M) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    IsApproxDiffPrivate ε' δ' M := by
  rw [isApproxDiffPrivate_iff] at hM ⊢
  refine ⟨hM.1, fun D D' hDD' S hS ↦ ?_⟩
  have h1 : ENNReal.ofReal (Real.exp ε) ≤ ENNReal.ofReal (Real.exp ε') :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hε)
  have h2 : ENNReal.ofReal δ ≤ ENNReal.ofReal δ' := ENNReal.ofReal_le_ofReal hδ
  calc
    M D S ≤ ENNReal.ofReal (Real.exp ε) * M D' S + ENNReal.ofReal δ :=
      hM.2 D D' hDD' S hS
    _ ≤ ENNReal.ofReal (Real.exp ε') * M D' S + ENNReal.ofReal δ' :=
      add_le_add (mul_le_mul_of_nonneg_right h1 zero_le) h2

/-- Any pure `ε`-differentially private mechanism is `(ε, δ)`-differentially private for every
`δ ≥ 0`. -/
theorem IsPureDiffPrivate.isApproxDiffPrivate {n : ℕ} {𝒟 𝒴 : Type*} [MeasurableSpace 𝒴]
    {ε : ℝ} {M : (Fin n → 𝒟) → Measure 𝒴}
    (hM : IsPureDiffPrivate ε M) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsApproxDiffPrivate ε δ M := by
  rw [isPureDiffPrivate_def] at hM
  exact hM.mono le_rfl hδ

/-- Any data-independent probability measure `μ : Measure 𝒴` (discrete or continuous) defines a
pure `ε`-differentially private mechanism for every `ε ≥ 0`. -/
theorem isPureDiffPrivate_const {n : ℕ} {𝒟 𝒴 : Type*} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 ≤ ε) :
    IsPureDiffPrivate ε (fun _ : Fin n → 𝒟 ↦ μ) := by
  rw [isPureDiffPrivate_def, isApproxDiffPrivate_iff]
  refine ⟨fun _ ↦ inferInstance, fun _ _ _ S _ ↦ ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  calc
    μ S = 1 * μ S + ENNReal.ofReal 0 := by simp
    _ ≤ ENNReal.ofReal (Real.exp ε) * μ S + ENNReal.ofReal 0 :=
      add_le_add (mul_le_mul_of_nonneg_right h1 zero_le) le_rfl

/-- Nonnegativity of local sensitivity at any reference dataset. -/
theorem localSensitivity_nonneg {n : ℕ} {𝒟 E : Type*} [SeminormedAddCommGroup E]
    (f : (Fin n → 𝒟) → E) (D : Fin n → 𝒟) : 0 ≤ localSensitivity f D := by
  rw [localSensitivity_def]
  exact Real.iSup_nonneg fun D' ↦ norm_nonneg _

/-- Nonnegativity of global sensitivity. -/
theorem globalSensitivity_nonneg {n : ℕ} {𝒟 E : Type*} [SeminormedAddCommGroup E]
    (f : (Fin n → 𝒟) → E) : 0 ≤ globalSensitivity f := by
  rw [globalSensitivity_def]
  exact Real.iSup_nonneg fun p ↦ norm_nonneg _

/-- Local sensitivity at any dataset `D` is bounded above by global sensitivity whenever
neighboring-database query differences are uniformly bounded. -/
theorem localSensitivity_le_globalSensitivity {n : ℕ} {𝒟 E : Type*} [SeminormedAddCommGroup E]
    {f : (Fin n → 𝒟) → E} {C : ℝ}
    (hC : ∀ D D' : Fin n → 𝒟, AreNeighboringDatabases D D' → ‖f D - f D'‖ ≤ C)
    (D : Fin n → 𝒟) :
    localSensitivity f D ≤ globalSensitivity f := by
  rw [localSensitivity_def]
  refine Real.iSup_le (fun D' ↦ ?_) (globalSensitivity_nonneg f)
  have hbdd : BddAbove (Set.range fun p : {p : (Fin n → 𝒟) × (Fin n → 𝒟) //
      AreNeighboringDatabases p.1 p.2} ↦ ‖f p.1.1 - f p.1.2‖) :=
    ⟨C, Set.forall_mem_range.mpr fun p ↦ hC p.1.1 p.1.2 p.2⟩
  rw [globalSensitivity_def]
  exact le_ciSup hbdd ⟨(D, D'.1), D'.2⟩

/-- The empirical mean `(1 / n) • ∑_{i=1}^n g(D_i)` of a feature map `g : 𝒟 → E`. -/
noncomputable def empiricalMean {n : ℕ} {𝒟 E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : 𝒟 → E) (D : Fin n → 𝒟) : E :=
  (1 / (n : ℝ)) • ∑ i : Fin n, g (D i)

/-- Unfolding lemma for `empiricalMean`. -/
theorem empiricalMean_def {n : ℕ} {𝒟 E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : 𝒟 → E) (D : Fin n → 𝒟) :
    empiricalMean g D = (1 / (n : ℝ)) • ∑ i : Fin n, g (D i) := by rfl

/-- Evaluation lemma for `empiricalMean`. -/
@[simp]
theorem empiricalMean_apply {n : ℕ} {𝒟 E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : 𝒟 → E) (D : Fin n → 𝒟) :
    empiricalMean g D = (1 / (n : ℝ)) • ∑ i : Fin n, g (D i) := by rfl

/-- Neighboring-database deviation bound for empirical averages: if `‖g(d) - g(d')‖ ≤ B` for all
rows `d, d'`, then changing one coordinate changes `empiricalMean g` by at most `B / n`. -/
theorem norm_empiricalMean_sub_le_of_neighboring {n : ℕ} {𝒟 E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {g : 𝒟 → E} {B : ℝ} (hB : ∀ d d' : 𝒟, ‖g d - g d'‖ ≤ B)
    {D D' : Fin n → 𝒟} (hDD' : AreNeighboringDatabases D D') :
    ‖empiricalMean g D - empiricalMean g D'‖ ≤ B / (n : ℝ) := by
  rw [areNeighboringDatabases_iff] at hDD'
  obtain ⟨i₀, hi₀⟩ := hDD'
  rw [empiricalMean_def, empiricalMean_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
  have hsum : (∑ i : Fin n, (g (D i) - g (D' i))) = g (D i₀) - g (D' i₀) := by
    refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun hnot ↦ (hnot (Finset.mem_univ i₀)).elim)
    rw [hi₀ i hi, sub_self]
  rw [hsum, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hB (D i₀) (D' i₀)) (Nat.cast_nonneg n)

/-- Global sensitivity of an empirical mean is bounded by `B / n` when pairwise row differences
have norm at most `B ≥ 0`. -/
theorem globalSensitivity_empiricalMean_le (n : ℕ) {𝒟 E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {g : 𝒟 → E} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ d d' : 𝒟, ‖g d - g d'‖ ≤ B) :
    globalSensitivity (empiricalMean (n := n) g) ≤ B / (n : ℝ) := by
  rw [globalSensitivity_def]
  exact Real.iSup_le (fun p ↦ norm_empiricalMean_sub_le_of_neighboring hB p.2)
    (div_nonneg hB0 (Nat.cast_nonneg n))

/-- Neighboring-database sensitivity bound `(2 * k) / n` for the empirical RobHyt estimating
equation `(1 / n) ∑_{i=1}^n ψ_k(s(θ; d_i))`. -/
theorem norm_empiricalMean_robhytPsi_sub_le {n : ℕ} {Θ 𝒟 : Type*}
    {k : ℝ} (hk : 0 ≤ k) (s : Θ → 𝒟 → ℝ) (θ : Θ)
    {D D' : Fin n → 𝒟} (hDD' : AreNeighboringDatabases D D') :
    ‖empiricalMean (fun d ↦ robhytPsi k (s θ d)) D -
        empiricalMean (fun d ↦ robhytPsi k (s θ d)) D'‖ ≤ (2 * k) / (n : ℝ) := by
  refine norm_empiricalMean_sub_le_of_neighboring (fun d d' ↦ ?_) hDD'
  rw [Real.norm_eq_abs]
  calc
    |robhytPsi k (s θ d) - robhytPsi k (s θ d')|
        ≤ |robhytPsi k (s θ d)| + |robhytPsi k (s θ d')| := abs_sub _ _
    _ ≤ k + k := add_le_add (abs_robhytPsi_le hk _) (abs_robhytPsi_le hk _)
    _ = 2 * k := by ring

/-- Global sensitivity of the empirical RobHyt estimating equation is at most `(2 * k) / n`. -/
theorem globalSensitivity_empiricalMean_robhytPsi_le (n : ℕ) {Θ 𝒟 : Type*}
    {k : ℝ} (hk : 0 ≤ k) (s : Θ → 𝒟 → ℝ) (θ : Θ) :
    globalSensitivity (empiricalMean (n := n) (fun d ↦ robhytPsi k (s θ d))) ≤
      (2 * k) / (n : ℝ) := by
  refine globalSensitivity_empiricalMean_le n (by positivity) (fun d d' ↦ ?_)
  rw [Real.norm_eq_abs]
  calc
    |robhytPsi k (s θ d) - robhytPsi k (s θ d')|
        ≤ |robhytPsi k (s θ d)| + |robhytPsi k (s θ d')| := abs_sub _ _
    _ ≤ k + k := add_le_add (abs_robhytPsi_le hk _) (abs_robhytPsi_le hk _)
    _ = 2 * k := by ring

/-! ### 2. Gross-Error Contamination, Influence Function, and GES (Section 2.1) -/

/-- The gross-error contamination mixture `(1 - λ) F + λ G` of two probability measures is a
probability measure whenever `0 ≤ λ ≤ 1`. -/
theorem isProbabilityMeasure_contaminationModel {𝒵 : Type*} [MeasurableSpace 𝒵]
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (F G : Measure 𝒵) [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    IsProbabilityMeasure (contaminationModel lam F G) := by
  constructor
  rw [contaminationModel_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one]

/-- Finite-sample sensitivity curve identity at `λ = 1 / n` (`n ≥ 1`):
`F_{1/n} = ((n - 1) / n) F_n + (1 / n) δ_{z₀}`. -/
theorem sensitivityCurveMeasure_eq {𝒵 : Type*} [MeasurableSpace 𝒵]
    {n : ℕ} (hn : 1 ≤ n) (F_n : Measure 𝒵) (z₀ : 𝒵) :
    sensitivityCurveMeasure n F_n z₀ =
      ENNReal.ofReal (((n : ℝ) - 1) / (n : ℝ)) • F_n +
        ENNReal.ofReal (1 / (n : ℝ)) • Measure.dirac z₀ := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [sensitivityCurveMeasure_def, contaminationModel_def]
  congr 2
  congr 1
  field_simp [hn0]

/-- Scalar M-estimator influence function `IF(z₀) = -ψ(z₀ - θ₀) * B⁻¹` for score derivative `ψ`
and nonzero Fisher information slope `B`. -/
noncomputable def scalarMEstimatorIF (ψ : ℝ → ℝ) (θ₀ B z₀ : ℝ) : ℝ :=
  -ψ (z₀ - θ₀) * B⁻¹

/-- Unfolding lemma for `scalarMEstimatorIF`. -/
theorem scalarMEstimatorIF_def (ψ : ℝ → ℝ) (θ₀ B z₀ : ℝ) :
    scalarMEstimatorIF ψ θ₀ B z₀ = -ψ (z₀ - θ₀) * B⁻¹ := by rfl

/-- Evaluation lemma for `scalarMEstimatorIF`. -/
@[simp]
theorem scalarMEstimatorIF_apply (ψ : ℝ → ℝ) (θ₀ B z₀ : ℝ) :
    scalarMEstimatorIF ψ θ₀ B z₀ = -ψ (z₀ - θ₀) * B⁻¹ := by rfl

/-- Bounded Gross Error Sensitivity `γ ≤ k / |B|` of a scalar RobHyt M-estimator. -/
theorem grossErrorSensitivity_scalarMEstimatorIF_robhyt_le
    {k : ℝ} (hk : 0 ≤ k) (θ₀ B : ℝ) :
    grossErrorSensitivity (scalarMEstimatorIF (robhytPsi k) θ₀ B) ≤ k / |B| := by
  rw [grossErrorSensitivity_def]
  refine Real.iSup_le (fun z₀ ↦ ?_) (div_nonneg hk (abs_nonneg B))
  rw [scalarMEstimatorIF_def, Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (abs_robhytPsi_le hk _) (inv_nonneg.mpr (abs_nonneg B))

/-- First-principles influence function of a centered bounded linear statistical functional
`T(μ) = (∫ z, ψ(z) dμ) * B⁻¹` at a probability measure `F`: `IF_T(z₀, F) = ψ(z₀) * B⁻¹` and
`γ(T, F) ≤ k / |B|`. -/
theorem hasInfluenceFunction_linearFunctional {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : Measure 𝒵} [IsProbabilityMeasure F]
    {ψ : 𝒵 → ℝ} (hψ_meas : StronglyMeasurable ψ) {k : ℝ} (hk : 0 ≤ k)
    (hψ_bound : ∀ z : 𝒵, |ψ z| ≤ k) (hψ_center : ∫ z, ψ z ∂F = 0)
    (B : ℝ) (z₀ : 𝒵) :
    HasInfluenceFunction (fun μ ↦ (∫ z, ψ z ∂μ) * B⁻¹) F z₀ (ψ z₀ * B⁻¹) ∧
      grossErrorSensitivity (fun z ↦ ψ z * B⁻¹) ≤ k / |B| := by
  have hF_int : Integrable ψ F :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable k (Eventually.of_forall hψ_bound)
  have hdirac_int : Integrable ψ (Measure.dirac z₀) :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable k (Eventually.of_forall hψ_bound)
  refine ⟨?_, ?_⟩
  · rw [hasInfluenceFunction_def]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with lam hlam
    have hlam0 : 0 < lam := hlam.1
    have hlam1 : lam < 1 := hlam.2
    have hint : ∫ z, ψ z ∂(contaminationModel lam F (Measure.dirac z₀)) = lam * ψ z₀ := by
      rw [contaminationModel_def,
        integral_add_measure (hF_int.smul_measure ENNReal.ofReal_ne_top)
          (hdirac_int.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlam1.le),
        ENNReal.toReal_ofReal hlam0.le,
        smul_eq_mul, smul_eq_mul, hψ_center, mul_zero, zero_add,
        integral_dirac' ψ z₀ hψ_meas]
    rw [hint, hψ_center, zero_mul, sub_zero, smul_eq_mul]
    field_simp [hlam0.ne']
  · rw [grossErrorSensitivity_def]
    refine Real.iSup_le (fun z ↦ ?_) (div_nonneg hk (abs_nonneg B))
    rw [Real.norm_eq_abs, abs_mul, abs_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hψ_bound z) (inv_nonneg.mpr (abs_nonneg B))

/-! ### 3. Chain-Rule Gradient and Hessian Bounds for `ρ_k ∘ s` (Section 3.2) -/

/-- First-order Fréchet derivative chain rule for the composite RobHyt loss `θ ↦ ρ_k(s(θ; d))`:
`D(ρ_k ∘ s(·, d))(θ) = ψ_k(s(θ; d)) • Ds(θ)`. -/
theorem hasFDerivAt_robhytLoss_comp {E 𝒟 : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → 𝒟 → ℝ} {Ds : E →L[ℝ] ℝ} {θ : E} {d : 𝒟}
    (hs : HasFDerivAt (fun θ' ↦ s θ' d) Ds θ) {k : ℝ} (hk : k ≠ 0) :
    HasFDerivAt (fun θ' ↦ robhytLoss k (s θ' d)) (robhytPsi k (s θ d) • Ds) θ :=
  (hasDerivAt_robhytLoss hk (s θ d)).comp_hasFDerivAt θ hs

/-- Exact Fréchet derivative formula `fderiv ℝ (ρ_k ∘ s(·, d)) θ = ψ_k(s(θ; d)) • Ds`. -/
theorem fderiv_robhytLoss_comp {E 𝒟 : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → 𝒟 → ℝ} {Ds : E →L[ℝ] ℝ} {θ : E} {d : 𝒟}
    (hs : HasFDerivAt (fun θ' ↦ s θ' d) Ds θ) {k : ℝ} (hk : k ≠ 0) :
    fderiv ℝ (fun θ' ↦ robhytLoss k (s θ' d)) θ = robhytPsi k (s θ d) • Ds :=
  (hasFDerivAt_robhytLoss_comp hs hk).fderiv

/-- Gradient sensitivity bound `‖D(ρ_k ∘ s(·, d))(θ)‖ ≤ k * ‖Ds‖` for `k > 0`. -/
theorem norm_fderiv_robhytLoss_comp_le {E 𝒟 : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → 𝒟 → ℝ} {Ds : E →L[ℝ] ℝ} {θ : E} {d : 𝒟}
    (hs : HasFDerivAt (fun θ' ↦ s θ' d) Ds θ) {k : ℝ} (hk : 0 < k) :
    ‖fderiv ℝ (fun θ' ↦ robhytLoss k (s θ' d)) θ‖ ≤ k * ‖Ds‖ := by
  rw [fderiv_robhytLoss_comp hs hk.ne', norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_robhytPsi_le hk.le _) (norm_nonneg Ds)

/-- Second-order Fréchet derivative chain rule for `θ ↦ ρ_k(s(θ; d))` (Section 3.2):
`D²(ρ_k ∘ s(·, d))(θ) = (ρ_k''(s(θ; d)) • Ds(θ)).smulRight (Ds(θ)) + ψ_k(s(θ; d)) • D²s(θ)`. -/
theorem hasFDerivAt_fderiv_robhytLoss_comp {E 𝒟 : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → 𝒟 → ℝ} {Ds : E → E →L[ℝ] ℝ} {D2s : E →L[ℝ] (E →L[ℝ] ℝ)}
    {θ : E} {d : 𝒟}
    (hs₁ : ∀ θ' : E, HasFDerivAt (fun u ↦ s u d) (Ds θ') θ')
    (hs₂ : HasFDerivAt Ds D2s θ) {k : ℝ} (hk : k ≠ 0) :
    HasFDerivAt (fderiv ℝ (fun u ↦ robhytLoss k (s u d)))
      ((robhytSecondDeriv k (s θ d) • Ds θ).smulRight (Ds θ) + robhytPsi k (s θ d) • D2s) θ := by
  have hfun : fderiv ℝ (fun u ↦ robhytLoss k (s u d)) = fun θ' ↦ robhytPsi k (s θ' d) • Ds θ' :=
    funext fun θ' ↦ fderiv_robhytLoss_comp (hs₁ θ') hk
  rw [hfun]
  have hpsi : HasFDerivAt (fun θ' ↦ robhytPsi k (s θ' d))
      (robhytSecondDeriv k (s θ d) • Ds θ) θ :=
    (hasDerivAt_robhytPsi hk (s θ d)).comp_hasFDerivAt θ (hs₁ θ)
  have hprod : HasFDerivAt (fun θ' ↦ robhytPsi k (s θ' d) • Ds θ')
      (robhytPsi k (s θ d) • D2s + (robhytSecondDeriv k (s θ d) • Ds θ).smulRight (Ds θ)) θ :=
    hpsi.smul hs₂
  rw [add_comm] at hprod
  exact hprod

/-- Bilinear evaluation of the second Fréchet derivative of `ρ_k ∘ s(·, d)` at `(u, v)`:
`D²(ρ_k ∘ s(·, d))(θ) u v =
  ρ_k''(s(θ; d)) * Ds(θ)(u) * Ds(θ)(v) + ψ_k(s(θ; d)) * D²s(θ)(u)(v)`. -/
theorem fderiv_fderiv_robhytLoss_comp_apply {E 𝒟 : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → 𝒟 → ℝ} {Ds : E → E →L[ℝ] ℝ} {D2s : E →L[ℝ] (E →L[ℝ] ℝ)}
    {θ : E} {d : 𝒟}
    (hs₁ : ∀ θ' : E, HasFDerivAt (fun u ↦ s u d) (Ds θ') θ')
    (hs₂ : HasFDerivAt Ds D2s θ) {k : ℝ} (hk : k ≠ 0) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun w ↦ robhytLoss k (s w d))) θ u v =
      robhytSecondDeriv k (s θ d) * Ds θ u * Ds θ v + robhytPsi k (s θ d) * D2s u v := by
  rw [(hasFDerivAt_fderiv_robhytLoss_comp hs₁ hs₂ hk).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

/-- Hessian operator-norm bound `‖D²(ρ_k ∘ s(·, d))(θ)‖ ≤ 2 * ‖Ds(θ)‖^2 + k * ‖D²s(θ)‖`
for `k > 0`. -/
theorem norm_fderiv_fderiv_robhytLoss_comp_le {E 𝒟 : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → 𝒟 → ℝ} {Ds : E → E →L[ℝ] ℝ} {D2s : E →L[ℝ] (E →L[ℝ] ℝ)}
    {θ : E} {d : 𝒟}
    (hs₁ : ∀ θ' : E, HasFDerivAt (fun u ↦ s u d) (Ds θ') θ')
    (hs₂ : HasFDerivAt Ds D2s θ) {k : ℝ} (hk : 0 < k) :
    ‖fderiv ℝ (fderiv ℝ (fun u ↦ robhytLoss k (s u d))) θ‖ ≤
      2 * ‖Ds θ‖ ^ 2 + k * ‖D2s‖ := by
  rw [(hasFDerivAt_fderiv_robhytLoss_comp hs₁ hs₂ hk.ne').fderiv]
  have h1 : ‖(robhytSecondDeriv k (s θ d) • Ds θ).smulRight (Ds θ)‖ ≤ 2 * ‖Ds θ‖ ^ 2 := by
    calc
      ‖(robhytSecondDeriv k (s θ d) • Ds θ).smulRight (Ds θ)‖
          = ‖robhytSecondDeriv k (s θ d) • Ds θ‖ * ‖Ds θ‖ :=
        ContinuousLinearMap.norm_smulRight_apply _ _
      _ = |robhytSecondDeriv k (s θ d)| * ‖Ds θ‖ * ‖Ds θ‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ = robhytSecondDeriv k (s θ d) * ‖Ds θ‖ ^ 2 := by
        rw [abs_of_pos (robhytSecondDeriv_pos k _), sq]
        ring
      _ ≤ 2 * ‖Ds θ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (robhytSecondDeriv_le_two k _) (sq_nonneg _)
  have h2 : ‖robhytPsi k (s θ d) • D2s‖ ≤ k * ‖D2s‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_robhytPsi_le hk.le _) (norm_nonneg D2s)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- When `s(·, d)` has vanishing second derivative (`D²s = 0`), the Hessian bound
`‖D²(ρ_k ∘ s(·, d))(θ)‖ ≤ 2 * ‖Ds(θ)‖^2` is independent of `k > 0`. -/
theorem norm_fderiv_fderiv_robhytLoss_comp_le_of_secondDeriv_zero {E 𝒟 : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → 𝒟 → ℝ} {Ds : E → E →L[ℝ] ℝ}
    {θ : E} {d : 𝒟}
    (hs₁ : ∀ θ' : E, HasFDerivAt (fun u ↦ s u d) (Ds θ') θ')
    (hs₂ : HasFDerivAt Ds (0 : E →L[ℝ] (E →L[ℝ] ℝ)) θ) {k : ℝ} (hk : 0 < k) :
    ‖fderiv ℝ (fderiv ℝ (fun u ↦ robhytLoss k (s u d))) θ‖ ≤ 2 * ‖Ds θ‖ ^ 2 := by
  simpa using norm_fderiv_fderiv_robhytLoss_comp_le hs₁ hs₂ hk

/-! ### 4. Strong Convexity, Existence, and Uniqueness of `θ̂_DP` (Algorithm 1) -/

/-- Positivity of the regularization parameter `Δ_k = 2 λ_k / ε` when `ε > 0` and `λ_k > 0`. -/
theorem opmDelta_pos {eps lam_k : ℝ} (heps : 0 < eps) (hlam : 0 < lam_k) :
    0 < opmDelta eps lam_k := by
  rw [opmDelta_def]
  positivity

/-- Strict positivity of the unnormalized perturbation noise density
`exp(-(ε / (2 ξ_k)) ‖b‖)`. -/
theorem opmNoiseUnnormDensity_pos {E : Type*} [SeminormedAddCommGroup E]
    (eps xi_k : ℝ) (b : E) : 0 < opmNoiseUnnormDensity eps xi_k b := by
  rw [opmNoiseUnnormDensity_def]
  exact Real.exp_pos _

/-- Convexity of the empirical RobHyt risk `(1 / n) ∑_{i=1}^n ρ_k(s(θ; d_i))` on `Θ` when each
individual loss `θ ↦ ρ_k(s(θ; d_i))` is convex on `Θ`. -/
theorem convexOn_robhytEmpiricalRisk {n : ℕ} {E 𝒟 : Type*}
    [NormedAddCommGroup E] [Module ℝ E]
    {Θ_set : Set E} (hΘ : Convex ℝ Θ_set) {k : ℝ} {s : E → 𝒟 → ℝ}
    (hs : ∀ d : 𝒟, ConvexOn ℝ Θ_set (fun θ ↦ robhytLoss k (s θ d)))
    (d : Fin n → 𝒟) :
    ConvexOn ℝ Θ_set (robhytEmpiricalRisk k s d) := by
  have hsum : ConvexOn ℝ Θ_set (fun θ ↦ ∑ i : Fin n, robhytLoss k (s θ (d i))) := by
    classical
    suffices ∀ S : Finset (Fin n),
        ConvexOn ℝ Θ_set (fun θ ↦ ∑ i ∈ S, robhytLoss k (s θ (d i))) from this Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa using (convexOn_const (0 : ℝ) hΘ)
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hs (d i)).add ih
  have hfun : robhytEmpiricalRisk k s d =
      fun θ ↦ (1 / (n : ℝ)) • ∑ i : Fin n, robhytLoss k (s θ (d i)) := by
    ext θ
    simp [robhytEmpiricalRisk_apply, smul_eq_mul]
  rw [hfun]
  exact hsum.smul (by positivity : 0 ≤ (1 : ℝ) / (n : ℝ))

/-- Strong convexity of the quadratic regularizer `θ ↦ (m / 2) * ‖θ‖^2` with modulus `m` on any
convex subset `Θ` of a real inner product space. -/
theorem strongConvexOn_half_mul_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Θ_set : Set E} (hΘ : Convex ℝ Θ_set) (m : ℝ) :
    StrongConvexOn Θ_set m (fun θ : E ↦ (m / 2) * ‖θ‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  simpa using convexOn_const (0 : ℝ) hΘ

/-- Strong convexity of the perturbed RobHyt objective `L_DP` with modulus `Δ_k / n` on `Θ`
whenever each component loss `θ ↦ ρ_k(s(θ; d_i))` is convex on `Θ`. -/
theorem strongConvexOn_perturbedRobhytObjective {n : ℕ} {E 𝒟 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Θ_set : Set E} (hΘ : Convex ℝ Θ_set) {k Δ_k : ℝ} (b_k : E)
    {s : E → 𝒟 → ℝ} (hs : ∀ d : 𝒟, ConvexOn ℝ Θ_set (fun θ ↦ robhytLoss k (s θ d)))
    (d : Fin n → 𝒟) :
    StrongConvexOn Θ_set (Δ_k / (n : ℝ)) (perturbedRobhytObjective k Δ_k b_k s d) := by
  rw [strongConvexOn_iff_convex]
  have hlin : ConvexOn ℝ Θ_set (fun θ : E ↦ inner ℝ b_k θ / (n : ℝ)) := by
    let φ : E →ₗ[ℝ] ℝ := (1 / (n : ℝ)) • (innerSL ℝ b_k).toLinearMap
    have hφ : (fun θ : E ↦ inner ℝ b_k θ / (n : ℝ)) = φ := by
      ext θ
      simp [φ, LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hφ]
    exact φ.convexOn hΘ
  have heq : (fun θ ↦ perturbedRobhytObjective k Δ_k b_k s d θ - (Δ_k / (n : ℝ)) / 2 * ‖θ‖ ^ 2) =
      (fun θ ↦ robhytEmpiricalRisk k s d θ + inner ℝ b_k θ / (n : ℝ)) := by
    ext θ
    simp only [perturbedRobhytObjective_apply]
    ring
  rw [heq]
  exact (convexOn_robhytEmpiricalRisk hΘ hs d).add hlin

/-- Strong convexity of the Algorithm 1 objective with modulus `(2 λ_k / ε) / n` for any valid
`PerturbedMEstimationSetup`. -/
theorem PerturbedMEstimationSetup.strongConvexOn_perturbedRobhytObjective
    {E 𝒟 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (setup : PerturbedMEstimationSetup E 𝒟) {n : ℕ} (b_k : E) (d : Fin n → 𝒟) :
    StrongConvexOn setup.domain (opmDelta setup.eps setup.lamK / (n : ℝ))
      (perturbedRobhytObjective setup.k (opmDelta setup.eps setup.lamK) b_k setup.score d) :=
  Papers.arxiv_2108_08266.strongConvexOn_perturbedRobhytObjective
    setup.domain_convex b_k setup.loss_convex d

/-- Strict convexity of the Algorithm 1 objective on `setup.domain` for `n ≥ 1`. -/
theorem PerturbedMEstimationSetup.strictConvexOn_perturbedRobhytObjective
    {E 𝒟 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (setup : PerturbedMEstimationSetup E 𝒟) {n : ℕ} (hn : 1 ≤ n) (b_k : E) (d : Fin n → 𝒟) :
    StrictConvexOn ℝ setup.domain
      (perturbedRobhytObjective setup.k (opmDelta setup.eps setup.lamK) b_k setup.score d) := by
  have hm : 0 < opmDelta setup.eps setup.lamK / (n : ℝ) :=
    div_pos (opmDelta_pos setup.eps_pos setup.lamK_pos) (by positivity)
  exact (setup.strongConvexOn_perturbedRobhytObjective b_k d).strictConvexOn hm

/-- Uniqueness of the Perturbed M-Estimator `θ̂_DP` in Algorithm 1 for any sample size `n ≥ 1`. -/
theorem PerturbedMEstimationSetup.eq_of_isPerturbedMEstimator
    {E 𝒟 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (setup : PerturbedMEstimationSetup E 𝒟) {n : ℕ} (hn : 1 ≤ n)
    {b_k : E} {d : Fin n → 𝒟} {θ₁ θ₂ : E}
    (h₁ : IsPerturbedMEstimator setup.domain setup.k
      (opmDelta setup.eps setup.lamK) b_k setup.score d θ₁)
    (h₂ : IsPerturbedMEstimator setup.domain setup.k
      (opmDelta setup.eps setup.lamK) b_k setup.score d θ₂) :
    θ₁ = θ₂ := by
  by_contra hne
  rw [isPerturbedMEstimator_def] at h₁ h₂
  have hsc := setup.strictConvexOn_perturbedRobhytObjective hn b_k d
  have hlt := hsc.2 h₁.1 h₂.1 hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂ ∈ setup.domain :=
    setup.domain_convex h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hle1 := h₁.2 _ hmid
  have hle2 := h₂.2 _ hmid
  simp only [smul_eq_mul] at hlt
  linarith

/-- Existence and uniqueness (`∃! θ_dp`) of the Perturbed M-Estimator `θ̂_DP` in Algorithm 1 on
any closed convex domain `Θ ⊆ E` in a finite-dimensional real inner product space (such as
`ℝ^p`) when `n ≥ 1` and the score function is continuous in `θ`. -/
theorem PerturbedMEstimationSetup.existsUnique_isPerturbedMEstimator
    {E 𝒟 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (setup : PerturbedMEstimationSetup E 𝒟) (hclosed : IsClosed setup.domain)
    {n : ℕ} (hn : 1 ≤ n) (b_k : E) (d : Fin n → 𝒟)
    (hcont : ∀ i : Fin n, Continuous (fun θ ↦ setup.score θ (d i))) :
    ∃! θ_dp : E, IsPerturbedMEstimator setup.domain setup.k
      (opmDelta setup.eps setup.lamK) b_k setup.score d θ_dp := by
  set Δ_k : ℝ := opmDelta setup.eps setup.lamK
  set L : E → ℝ := perturbedRobhytObjective setup.k Δ_k b_k setup.score d
  have hΔ : 0 < Δ_k := opmDelta_pos setup.eps_pos setup.lamK_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_cont : Continuous L := by
    have hloss_cont : Continuous (robhytLoss setup.k) :=
      (differentiable_robhytLoss setup.k_pos.ne').continuous
    have hemp_cont : Continuous (robhytEmpiricalRisk setup.k setup.score d) := by
      have hfun : robhytEmpiricalRisk setup.k setup.score d =
          fun θ ↦ (1 / (n : ℝ)) * ∑ i : Fin n, robhytLoss setup.k (setup.score θ (d i)) :=
        funext (robhytEmpiricalRisk_def setup.k setup.score d)
      rw [hfun]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        hloss_cont.comp (hcont i))
    have hreg_cont : Continuous (fun θ : E ↦ (Δ_k / (2 * (n : ℝ))) * ‖θ‖ ^ 2) :=
      continuous_const.mul (continuous_norm.pow 2)
    have hlin_cont : Continuous (fun θ : E ↦ inner ℝ b_k θ / (n : ℝ)) :=
      (continuous_const.inner continuous_id).div_const _
    have hLfun : L = fun θ ↦ robhytEmpiricalRisk setup.k setup.score d θ +
        (Δ_k / (2 * (n : ℝ))) * ‖θ‖ ^ 2 + inner ℝ b_k θ / (n : ℝ) :=
      funext (perturbedRobhytObjective_def setup.k Δ_k b_k setup.score d)
    rw [hLfun]
    exact (hemp_cont.add hreg_cont).add hlin_cont
  obtain ⟨θ₀, hθ₀⟩ := setup.domain_nonempty
  set c : ℝ := Δ_k / (2 * (n : ℝ))
  set β : ℝ := ‖b_k‖ / (n : ℝ)
  have hc : 0 < c := by positivity
  have hcoercive : ∀ θ : E, c * ‖θ‖ ^ 2 - β * ‖θ‖ ≤ L θ := by
    intro θ
    have hemp_nonneg : 0 ≤ robhytEmpiricalRisk setup.k setup.score d θ := by
      rw [robhytEmpiricalRisk_def]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ robhytLoss_nonneg setup.k _)
    have hinner : -(β * ‖θ‖) ≤ inner ℝ b_k θ / (n : ℝ) := by
      have habs : |inner ℝ b_k θ| ≤ ‖b_k‖ * ‖θ‖ := abs_real_inner_le_norm b_k θ
      have h1 : -(‖b_k‖ * ‖θ‖) ≤ inner ℝ b_k θ := (abs_le.mp habs).1
      calc
        -(β * ‖θ‖) = (-(‖b_k‖ * ‖θ‖)) / (n : ℝ) := by simp [β]; ring
        _ ≤ inner ℝ b_k θ / (n : ℝ) := div_le_div_of_nonneg_right h1 hn_pos.le
    simp only [L, perturbedRobhytObjective_apply]
    linarith
  set R : ℝ := max (‖θ₀‖ + 1) ((β + |L θ₀| + 1) / c + 1)
  have hR1 : 1 ≤ R := by
    have : 1 ≤ ‖θ₀‖ + 1 := by linarith [norm_nonneg θ₀]
    exact this.trans (le_max_left _ _)
  have hR_θ₀ : ‖θ₀‖ ≤ R := by
    have : ‖θ₀‖ ≤ ‖θ₀‖ + 1 := by linarith
    exact this.trans (le_max_left _ _)
  have hR_growth : (β + |L θ₀| + 1) / c + 1 ≤ R := le_max_right _ _
  set K : Set E := setup.domain ∩ Metric.closedBall 0 R
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : E) R).inter_left hclosed
  have hK_nonempty : K.Nonempty := ⟨θ₀, hθ₀, by simp [hR_θ₀]⟩
  obtain ⟨θ_dp, hθ_dp_mem, hθ_dp_min⟩ :=
    hK_compact.exists_isMinOn hK_nonempty hL_cont.continuousOn
  have hθ_dp_min_global :
      IsPerturbedMEstimator setup.domain setup.k Δ_k b_k setup.score d θ_dp := by
    rw [isPerturbedMEstimator_def]
    refine ⟨hθ_dp_mem.1, fun θ hθ ↦ ?_⟩
    by_cases hnorm : ‖θ‖ ≤ R
    · exact hθ_dp_min ⟨hθ, by simp [hnorm]⟩
    · push Not at hnorm
      have h1_lt : 1 < ‖θ‖ := lt_of_le_of_lt hR1 hnorm
      have hsq : ‖θ‖ ≤ ‖θ‖ ^ 2 := by nlinarith
      have hc_mul : β + |L θ₀| + 1 ≤ c * ‖θ‖ := by
        have hgt : (β + |L θ₀| + 1) / c < ‖θ‖ := by linarith
        have hmul := mul_lt_mul_of_pos_left hgt hc
        have heq : c * ((β + |L θ₀| + 1) / c) = β + |L θ₀| + 1 := by field_simp [hc.ne']
        linarith
      have hL_gt : L θ₀ < L θ := by
        have hL0_le : L θ₀ ≤ |L θ₀| := le_abs_self _
        have hc_mul_sq : (β + |L θ₀| + 1) * ‖θ‖ ≤ c * ‖θ‖ ^ 2 := by
          calc
            (β + |L θ₀| + 1) * ‖θ‖ ≤ (c * ‖θ‖) * ‖θ‖ :=
              mul_le_mul_of_nonneg_right hc_mul (norm_nonneg θ)
            _ = c * ‖θ‖ ^ 2 := by ring
        have hpos_term : |L θ₀| + 1 ≤ (|L θ₀| + 1) * ‖θ‖ := by nlinarith [abs_nonneg (L θ₀)]
        have hcoer := hcoercive θ
        linarith
      have h0_le : L θ_dp ≤ L θ₀ := hθ_dp_min ⟨hθ₀, by simp [hR_θ₀]⟩
      exact h0_le.trans hL_gt.le
  refine ⟨θ_dp, hθ_dp_min_global, fun θ' hθ' ↦ ?_⟩
  exact setup.eq_of_isPerturbedMEstimator hn hθ' hθ_dp_min_global

/-! ### 5. Applications: Linear Regression and Logistic Regression (Section 4) -/

/-- Linear regression residual score `s(β; (x, y)) = y - ⟪x, β⟫` (Section 4.1). -/
noncomputable def linearScore {p : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (d : EuclideanSpace ℝ (Fin p) × ℝ) : ℝ :=
  d.2 - inner ℝ d.1 β

/-- Unfolding lemma for `linearScore`. -/
theorem linearScore_def {p : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (d : EuclideanSpace ℝ (Fin p) × ℝ) :
    linearScore β d = d.2 - inner ℝ d.1 β := by rfl

/-- Evaluation lemma for `linearScore`. -/
@[simp]
theorem linearScore_apply {p : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (d : EuclideanSpace ℝ (Fin p) × ℝ) :
    linearScore β d = d.2 - inner ℝ d.1 β := by rfl

/-- First Fréchet derivative of `β ↦ linearScore β d`: `Ds(β) = -innerSL ℝ d.1`. -/
theorem hasFDerivAt_linearScore {p : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (d : EuclideanSpace ℝ (Fin p) × ℝ) :
    HasFDerivAt (fun β' ↦ linearScore β' d) (-(innerSL ℝ d.1)) β := by
  have hfun : (fun β' ↦ linearScore β' d) = fun β' ↦ d.2 - innerSL ℝ d.1 β' := by
    ext β'
    simp [linearScore_apply]
  rw [hfun]
  exact (innerSL ℝ d.1).hasFDerivAt.const_sub d.2

/-- Second Fréchet derivative of `β ↦ linearScore β d` vanishes identically (`D²s = 0`). -/
theorem hasFDerivAt_fderiv_linearScore {p : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (d : EuclideanSpace ℝ (Fin p) × ℝ) :
    HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin p) ↦ -(innerSL ℝ d.1))
      (0 : EuclideanSpace ℝ (Fin p) →L[ℝ] (EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)) β :=
  hasFDerivAt_const _ β

/-- Convexity of the RobHyt linear-regression loss `β ↦ ρ_k(y - ⟪x, β⟫)` on all of `ℝ^p` for
every `k > 0` and every observation `(x, y)` (without requiring bounded responses `y`). -/
theorem convexOn_robhytLoss_linearScore {p : ℕ} {k : ℝ} (hk : 0 < k)
    (d : EuclideanSpace ℝ (Fin p) × ℝ) :
    ConvexOn ℝ Set.univ (fun β ↦ robhytLoss k (linearScore β d)) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  have haff : linearScore (a • β₁ + b • β₂) d =
      a * linearScore β₁ d + b * linearScore β₂ d := by
    simp only [linearScore_apply, inner_add_right, inner_smul_right]
    calc
      d.2 - (a * inner ℝ d.1 β₁ + b * inner ℝ d.1 β₂)
          = (a + b) * d.2 - (a * inner ℝ d.1 β₁ + b * inner ℝ d.1 β₂) := by rw [hab, one_mul]
      _ = a * (d.2 - inner ℝ d.1 β₁) + b * (d.2 - inner ℝ d.1 β₂) := by ring
  change robhytLoss k (linearScore (a • β₁ + b • β₂) d) ≤
    a * robhytLoss k (linearScore β₁ d) + b * robhytLoss k (linearScore β₂ d)
  rw [haff]
  exact (convexOn_robhytLoss hk).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Gradient sensitivity bound `‖D(ρ_k ∘ linearScore(·, d))(β)‖ ≤ k * R` when `‖x‖ ≤ R`. -/
theorem norm_fderiv_robhytLoss_linearScore_le {p : ℕ} {k R : ℝ} (hk : 0 < k)
    {d : EuclideanSpace ℝ (Fin p) × ℝ} (hd : ‖d.1‖ ≤ R) (β : EuclideanSpace ℝ (Fin p)) :
    ‖fderiv ℝ (fun β' ↦ robhytLoss k (linearScore β' d)) β‖ ≤ k * R := by
  have h1 := norm_fderiv_robhytLoss_comp_le (hasFDerivAt_linearScore β d) hk
  rw [norm_neg, innerSL_apply_norm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hd hk.le)

/-- Hessian operator-norm bound `‖D²(ρ_k ∘ linearScore(·, d))(β)‖ ≤ 2 * R^2` (independent of `k`
and `y`) when `‖x‖ ≤ R`. -/
theorem norm_fderiv_fderiv_robhytLoss_linearScore_le {p : ℕ} {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R)
    {d : EuclideanSpace ℝ (Fin p) × ℝ} (hd : ‖d.1‖ ≤ R) (β : EuclideanSpace ℝ (Fin p)) :
    ‖fderiv ℝ (fderiv ℝ (fun β' ↦ robhytLoss k (linearScore β' d))) β‖ ≤ 2 * R ^ 2 := by
  have h1 := norm_fderiv_fderiv_robhytLoss_comp_le_of_secondDeriv_zero
    (fun β' ↦ hasFDerivAt_linearScore β' d) (hasFDerivAt_fderiv_linearScore β d) hk
  rw [norm_neg, innerSL_apply_norm] at h1
  have hsq : ‖d.1‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg d.1]
  exact h1.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))

/-- Concrete `PerturbedMEstimationSetup` instantiation for linear regression on `ℝ^p` with
covariate bound `‖x‖ ≤ R` (`R > 0`), unconstrained domain `Θ = ℝ^p`, unconstrained responses
`y ∈ ℝ`, gradient bound `ξ_k = k * R`, and `k`-independent Hessian bound `λ_k = 2 * R^2`
(Section 4.1). -/
noncomputable def linearRegressionPerturbedSetup (p : ℕ) {R eps k : ℝ}
    (hR : 0 < R) (heps : 0 < eps) (hk : 0 < k) :
    PerturbedMEstimationSetup (EuclideanSpace ℝ (Fin p))
      {d : EuclideanSpace ℝ (Fin p) × ℝ // ‖d.1‖ ≤ R} where
  eps := eps
  k := k
  domain := Set.univ
  score := fun β d ↦ linearScore β d.1
  xiK := k * R
  lamK := 2 * R ^ 2
  eps_pos := heps
  k_pos := hk
  domain_convex := convex_univ
  domain_nonempty := Set.univ_nonempty
  loss_convex := fun d ↦ convexOn_robhytLoss_linearScore hk d.1
  xiK_pos := mul_pos hk hR
  lamK_pos := by positivity
  grad_bound := fun d β _ ↦ norm_fderiv_robhytLoss_linearScore_le hk d.2 β
  hess_bound := fun d β _ ↦ norm_fderiv_fderiv_robhytLoss_linearScore_le hk hR.le d.2 β

/-- Identification of the non-private `L_2` linear-regression estimator (`IsL2Estimator`) on
full-column-rank design matrix `X` with the closed-form ordinary least-squares estimator
`ProbabilityTheory.multipleOlsEstimate X y = (Xᵀ X)⁻¹ Xᵀ y` (Section 4.1). -/
theorem isL2Estimator_linearScore_iff_eq_multipleOlsEstimate {n p : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (ProbabilityTheory.gramMatrix X).det)
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    IsL2Estimator Set.univ linearScore
      (fun i : Fin n ↦ (WithLp.toLp 2 (X i), y i)) β ↔
      β.ofLp = ProbabilityTheory.multipleOlsEstimate X y := by
  have hobj : ∀ β' : EuclideanSpace ℝ (Fin p),
      l2EmpiricalRisk linearScore (fun i : Fin n ↦ (WithLp.toLp 2 (X i), y i)) β' =
        (1 / (n : ℝ)) * ProbabilityTheory.olsObjective X y β'.ofLp := by
    intro β'
    simp only [l2EmpiricalRisk_apply, ProbabilityTheory.olsObjective_apply, linearScore_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : inner ℝ (WithLp.toLp 2 (X i)) β' = (X.mulVec β'.ofLp) i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Matrix.mulVec_apply, mul_comm]
    rw [hinner]
  rw [isL2Estimator_def, ← ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hX y]
  rw [isMinOn_univ_iff]
  simp only [Set.mem_univ, true_and, hobj, forall_true_left]
  have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  refine ⟨fun h v ↦ ?_, fun h β' ↦ mul_le_mul_of_nonneg_left (h β'.ofLp) hn_pos.le⟩
  exact le_of_mul_le_mul_left (h (WithLp.toLp 2 v)) hn_pos

/-- Standard logistic link function `η(t) = exp(t) / (1 + exp(t))` (Section 4.2). -/
noncomputable def logisticLink (t : ℝ) : ℝ :=
  Real.exp t / (1 + Real.exp t)

/-- Unfolding lemma for `logisticLink`. -/
theorem logisticLink_def (t : ℝ) : logisticLink t = Real.exp t / (1 + Real.exp t) := by rfl

/-- Evaluation lemma for `logisticLink`. -/
@[simp]
theorem logisticLink_apply (t : ℝ) : logisticLink t = Real.exp t / (1 + Real.exp t) := by rfl

/-- Strict positivity `0 < η(t)` of the logistic link function. -/
theorem logisticLink_pos (t : ℝ) : 0 < logisticLink t := by
  rw [logisticLink_def]
  exact div_pos (Real.exp_pos t) (by linarith [Real.exp_pos t])

/-- Strict upper bound `η(t) < 1` for the logistic link function. -/
theorem logisticLink_lt_one (t : ℝ) : logisticLink t < 1 := by
  rw [logisticLink_def, div_lt_one (by linarith [Real.exp_pos t])]
  linarith

/-- First derivative of the logistic link: `η'(t) = η(t) * (1 - η(t))`. -/
theorem hasDerivAt_logisticLink (t : ℝ) :
    HasDerivAt logisticLink (logisticLink t * (1 - logisticLink t)) t := by
  have hfun : logisticLink = fun u ↦ Real.exp u / (1 + Real.exp u) := funext logisticLink_def
  rw [hfun]
  have hden : 1 + Real.exp t ≠ 0 := by linarith [Real.exp_pos t]
  have hd := (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add 1) hden
  have hval : (Real.exp t * (1 + Real.exp t) - Real.exp t * Real.exp t) / (1 + Real.exp t) ^ 2 =
      logisticLink t * (1 - logisticLink t) := by
    rw [logisticLink_def]
    field_simp [hden]
  rwa [hval] at hd

/-- Derivative bound `|η'(t)| ≤ 1 / 4` for the logistic link function. -/
theorem abs_deriv_logisticLink_le (t : ℝ) : |deriv logisticLink t| ≤ 1 / 4 := by
  rw [(hasDerivAt_logisticLink t).deriv]
  set p := logisticLink t
  have hp0 : 0 < p := logisticLink_pos t
  have hp1 : p < 1 := logisticLink_lt_one t
  rw [abs_of_pos (mul_pos hp0 (sub_pos.mpr hp1))]
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- Second derivative of the logistic link: `η''(t) = η(t) * (1 - η(t)) * (1 - 2 * η(t))`. -/
theorem hasDerivAt_deriv_logisticLink (t : ℝ) :
    HasDerivAt (deriv logisticLink)
      (logisticLink t * (1 - logisticLink t) * (1 - 2 * logisticLink t)) t := by
  have hfun : deriv logisticLink = fun u ↦ logisticLink u * (1 - logisticLink u) :=
    funext fun u ↦ (hasDerivAt_logisticLink u).deriv
  rw [hfun]
  have hsub :
      HasDerivAt (fun u ↦ 1 - logisticLink u) (-(logisticLink t * (1 - logisticLink t))) t :=
    (hasDerivAt_logisticLink t).const_sub 1
  have hd := (hasDerivAt_logisticLink t).mul hsub
  have hval : logisticLink t * (1 - logisticLink t) * (1 - logisticLink t) +
      logisticLink t * -(logisticLink t * (1 - logisticLink t)) =
      logisticLink t * (1 - logisticLink t) * (1 - 2 * logisticLink t) := by ring
  rwa [hval] at hd

/-- Second-derivative bound `|η''(t)| ≤ 1 / 4` for the logistic link function. -/
theorem abs_deriv_deriv_logisticLink_le (t : ℝ) : |deriv (deriv logisticLink) t| ≤ 1 / 4 := by
  rw [(hasDerivAt_deriv_logisticLink t).deriv, abs_mul]
  set p := logisticLink t
  have hp0 : 0 < p := logisticLink_pos t
  have hp1 : p < 1 := logisticLink_lt_one t
  have h1 : |p * (1 - p)| ≤ 1 / 4 := by
    rw [abs_of_pos (mul_pos hp0 (sub_pos.mpr hp1))]
    nlinarith [sq_nonneg (p - 1 / 2)]
  have h2 : |1 - 2 * p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |p * (1 - p)| * |1 - 2 * p| ≤ (1 / 4) * 1 :=
      mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = 1 / 4 := mul_one _

/-- Logistic regression residual score `s(β; (x, y)) = y - η(⟪x, β⟫)` (Section 4.2). -/
noncomputable def logisticScore {p : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (d : EuclideanSpace ℝ (Fin p) × ℝ) : ℝ :=
  d.2 - logisticLink (inner ℝ d.1 β)

/-- Unfolding lemma for `logisticScore`. -/
theorem logisticScore_def {p : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (d : EuclideanSpace ℝ (Fin p) × ℝ) :
    logisticScore β d = d.2 - logisticLink (inner ℝ d.1 β) := by rfl

/-- Evaluation lemma for `logisticScore`. -/
@[simp]
theorem logisticScore_apply {p : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (d : EuclideanSpace ℝ (Fin p) × ℝ) :
    logisticScore β d = d.2 - logisticLink (inner ℝ d.1 β) := by rfl

/-- First Fréchet derivative of `β ↦ logisticScore β d`:
`Ds(β) = -η'(⟪x, β⟫) • innerSL ℝ x`. -/
theorem hasFDerivAt_logisticScore {p : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (d : EuclideanSpace ℝ (Fin p) × ℝ) :
    HasFDerivAt (fun β' ↦ logisticScore β' d)
      (-(deriv logisticLink (inner ℝ d.1 β)) • innerSL ℝ d.1) β := by
  have hfun : (fun β' ↦ logisticScore β' d) = fun β' ↦ d.2 - logisticLink (innerSL ℝ d.1 β') := by
    ext β'
    simp [logisticScore_apply]
  rw [hfun]
  have hd_link :
      HasDerivAt logisticLink (deriv logisticLink (inner ℝ d.1 β)) (inner ℝ d.1 β) := by
    rw [(hasDerivAt_logisticLink _).deriv]
    exact hasDerivAt_logisticLink _
  have hcomp : HasFDerivAt (fun β' ↦ logisticLink (innerSL ℝ d.1 β'))
      (deriv logisticLink (inner ℝ d.1 β) • innerSL ℝ d.1) β :=
    hd_link.comp_hasFDerivAt β (innerSL ℝ d.1).hasFDerivAt
  simpa [neg_smul] using hcomp.const_sub d.2

/-- Second Fréchet derivative of `β ↦ logisticScore β d`:
`D²s(β) = -η''(⟪x, β⟫) • (innerSL ℝ x).smulRight (innerSL ℝ x)`. -/
theorem hasFDerivAt_fderiv_logisticScore {p : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (d : EuclideanSpace ℝ (Fin p) × ℝ) :
    HasFDerivAt (fun β' ↦ -(deriv logisticLink (inner ℝ d.1 β')) • innerSL ℝ d.1)
      (-(deriv (deriv logisticLink) (inner ℝ d.1 β)) •
        (innerSL ℝ d.1).smulRight (innerSL ℝ d.1)) β := by
  have hd2 : HasDerivAt (deriv logisticLink)
      (deriv (deriv logisticLink) (inner ℝ d.1 β)) (inner ℝ d.1 β) := by
    rw [(hasDerivAt_deriv_logisticLink _).deriv]
    exact hasDerivAt_deriv_logisticLink _
  have hcomp : HasFDerivAt (fun β' ↦ -(deriv logisticLink (inner ℝ d.1 β')))
      (-(deriv (deriv logisticLink) (inner ℝ d.1 β) • innerSL ℝ d.1)) β :=
    (hd2.comp_hasFDerivAt β (innerSL ℝ d.1).hasFDerivAt).neg
  have hsmul : HasFDerivAt (fun β' ↦ -(deriv logisticLink (inner ℝ d.1 β')) • innerSL ℝ d.1)
      ((-(deriv (deriv logisticLink) (inner ℝ d.1 β) • innerSL ℝ d.1)).smulRight
        (innerSL ℝ d.1)) β :=
    hcomp.smul_const (innerSL ℝ d.1)
  have heq : (-(deriv (deriv logisticLink) (inner ℝ d.1 β) • innerSL ℝ d.1)).smulRight
      (innerSL ℝ d.1) =
      -(deriv (deriv logisticLink) (inner ℝ d.1 β)) •
        (innerSL ℝ d.1).smulRight (innerSL ℝ d.1) := by
    ext u v
    simp [mul_assoc]
  rw [heq] at hsmul
  exact hsmul

/-- Gradient sensitivity bound `‖D(ρ_k ∘ logisticScore(·, d))(β)‖ ≤ (k / 4) * R` when `‖x‖ ≤ R`
(Section 4.2). -/
theorem norm_fderiv_robhytLoss_logisticScore_le {p : ℕ} {k R : ℝ} (hk : 0 < k)
    {d : EuclideanSpace ℝ (Fin p) × ℝ} (hd : ‖d.1‖ ≤ R) (β : EuclideanSpace ℝ (Fin p)) :
    ‖fderiv ℝ (fun β' ↦ robhytLoss k (logisticScore β' d)) β‖ ≤ (k / 4) * R := by
  have h1 := norm_fderiv_robhytLoss_comp_le (hasFDerivAt_logisticScore β d) hk
  have hDs : ‖-(deriv logisticLink (inner ℝ d.1 β)) • innerSL ℝ d.1‖ ≤ (1 / 4) * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, innerSL_apply_norm]
    exact mul_le_mul (abs_deriv_logisticLink_le _) hd (norm_nonneg d.1) (by norm_num)
  calc
    ‖fderiv ℝ (fun β' ↦ robhytLoss k (logisticScore β' d)) β‖
        ≤ k * ‖-(deriv logisticLink (inner ℝ d.1 β)) • innerSL ℝ d.1‖ := h1
    _ ≤ k * ((1 / 4) * R) := mul_le_mul_of_nonneg_left hDs hk.le
    _ = (k / 4) * R := by ring

/-- Hessian operator-norm bound `‖D²(ρ_k ∘ logisticScore(·, d))(β)‖ ≤ (1 / 8 + k / 4) * R^2`
when `‖x‖ ≤ R` (Section 4.2). -/
theorem norm_fderiv_fderiv_robhytLoss_logisticScore_le {p : ℕ} {k R : ℝ} (hk : 0 < k)
    {d : EuclideanSpace ℝ (Fin p) × ℝ} (hd : ‖d.1‖ ≤ R) (β : EuclideanSpace ℝ (Fin p)) :
    ‖fderiv ℝ (fderiv ℝ (fun β' ↦ robhytLoss k (logisticScore β' d))) β‖ ≤
      (1 / 8 + k / 4) * R ^ 2 := by
  have h1 := norm_fderiv_fderiv_robhytLoss_comp_le
    (fun β' ↦ hasFDerivAt_logisticScore β' d) (hasFDerivAt_fderiv_logisticScore β d) hk
  have hDs : ‖-(deriv logisticLink (inner ℝ d.1 β)) • innerSL ℝ d.1‖ ≤ (1 / 4) * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, innerSL_apply_norm]
    exact mul_le_mul (abs_deriv_logisticLink_le _) hd (norm_nonneg d.1) (by norm_num)
  have hD2s : ‖-(deriv (deriv logisticLink) (inner ℝ d.1 β)) •
      (innerSL ℝ d.1).smulRight (innerSL ℝ d.1)‖ ≤ (1 / 4) * R ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have hsr : ‖(innerSL ℝ d.1).smulRight (innerSL ℝ d.1)‖ ≤ R ^ 2 := by
      calc
        ‖(innerSL ℝ d.1).smulRight (innerSL ℝ d.1)‖
            = ‖innerSL ℝ d.1‖ * ‖innerSL ℝ d.1‖ := ContinuousLinearMap.norm_smulRight_apply _ _
        _ = ‖d.1‖ ^ 2 := by rw [innerSL_apply_norm, sq]
        _ ≤ R ^ 2 := by nlinarith [norm_nonneg d.1]
    exact mul_le_mul (abs_deriv_deriv_logisticLink_le _) hsr (norm_nonneg _) (by norm_num)
  have hDs_sq :
      ‖-(deriv logisticLink (inner ℝ d.1 β)) • innerSL ℝ d.1‖ ^ 2 ≤ ((1 / 4) * R) ^ 2 := by
    nlinarith [norm_nonneg (-(deriv logisticLink (inner ℝ d.1 β)) • innerSL ℝ d.1)]
  calc
    ‖fderiv ℝ (fderiv ℝ (fun β' ↦ robhytLoss k (logisticScore β' d))) β‖
        ≤ 2 * ‖-(deriv logisticLink (inner ℝ d.1 β)) • innerSL ℝ d.1‖ ^ 2 +
            k * ‖-(deriv (deriv logisticLink) (inner ℝ d.1 β)) •
              (innerSL ℝ d.1).smulRight (innerSL ℝ d.1)‖ := h1
    _ ≤ 2 * ((1 / 4) * R) ^ 2 + k * ((1 / 4) * R ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hDs_sq (by norm_num))
          (mul_le_mul_of_nonneg_left hD2s hk.le)
    _ = (1 / 8 + k / 4) * R ^ 2 := by ring

/-- Explicit radius `r > 0` around the origin on which every binary-response (`y ∈ {0, 1}`)
logistic RobHyt loss `β ↦ ρ_k(y - η(⟪x, β⟫))` with `‖x‖ ≤ R` is convex. -/
noncomputable def logisticRegressionConvexRadius (R k : ℝ) : ℝ :=
  min (1 / R) ((4 / (k * R)) * (Real.cosh (2 / k))⁻¹ ^ 2 *
    (logisticLink 1 * (1 - logisticLink 1)))

/-- Unfolding lemma for `logisticRegressionConvexRadius`. -/
theorem logisticRegressionConvexRadius_def (R k : ℝ) :
    logisticRegressionConvexRadius R k =
      min (1 / R) ((4 / (k * R)) * (Real.cosh (2 / k))⁻¹ ^ 2 *
        (logisticLink 1 * (1 - logisticLink 1))) := by rfl

/-- Positivity of `logisticRegressionConvexRadius R k` for `R > 0` and `k > 0`. -/
theorem logisticRegressionConvexRadius_pos {R k : ℝ} (hR : 0 < R) (hk : 0 < k) :
    0 < logisticRegressionConvexRadius R k := by
  rw [logisticRegressionConvexRadius_def]
  refine lt_min (by positivity) ?_
  have h1 : 0 < logisticLink 1 * (1 - logisticLink 1) :=
    mul_pos (logisticLink_pos 1) (sub_pos.mpr (logisticLink_lt_one 1))
  have h2 : 0 < (Real.cosh (2 / k))⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos _))
  positivity

private lemma logisticLink_neg (t : ℝ) : logisticLink (-t) = 1 - logisticLink t := by
  rw [logisticLink_def, logisticLink_def, Real.exp_neg]
  have hexp : 0 < Real.exp t := Real.exp_pos t
  field_simp
  ring

private lemma strictMono_logisticLink : StrictMono logisticLink := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hasDerivAt_logisticLink t).deriv]
  exact mul_pos (logisticLink_pos t) (sub_pos.mpr (logisticLink_lt_one t))

private lemma abs_one_sub_two_mul_logisticLink_le (t : ℝ) :
    |1 - 2 * logisticLink t| ≤ (1 / 2) * |t| := by
  let h : ℝ → ℝ := fun u ↦ 1 - 2 * logisticLink u
  have hh0 : h 0 = 0 := by
    simp only [h, logisticLink_def, Real.exp_zero]
    norm_num
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (-2 * deriv logisticLink u) u := by
    intro u
    have hu : HasDerivAt logisticLink (deriv logisticLink u) u := by
      rw [(hasDerivAt_logisticLink u).deriv]
      exact hasDerivAt_logisticLink u
    have hc := (hu.const_mul 2).const_sub 1
    simpa [h, neg_mul] using hc
  have hh_bound : ∀ u ∈ convexHull ℝ ({0, t} : Set ℝ),
      ‖-2 * deriv logisticLink u‖ ≤ (1 / 2 : ℝ) := by
    intro u _
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_deriv_logisticLink_le u]
  have hmvt := convex_segment 0 t |>.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (hh_deriv u).differentiableAt)
    (fun u hu ↦ by
      rw [(hh_deriv u).deriv]
      exact hh_bound u (by simpa [segment_eq_image'] using hu))
    (right_mem_segment ℝ 0 t) (left_mem_segment ℝ 0 t)
  rw [hh0, zero_sub, zero_sub, norm_neg, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt

private lemma convexOn_robhytLoss_logisticLink_Icc {k y : ℝ} (hk : 0 < k)
    (hy : y = 0 ∨ y = 1) :
    ConvexOn ℝ (Set.Icc (-min 1 ((4 / k) * (Real.cosh (2 / k))⁻¹ ^ 2 *
        (logisticLink 1 * (1 - logisticLink 1))))
      (min 1 ((4 / k) * (Real.cosh (2 / k))⁻¹ ^ 2 *
        (logisticLink 1 * (1 - logisticLink 1)))))
      (fun t ↦ robhytLoss k (y - logisticLink t)) := by
  set M : ℝ := min 1 ((4 / k) * (Real.cosh (2 / k))⁻¹ ^ 2 *
    (logisticLink 1 * (1 - logisticLink 1)))
  have hM_nonneg : 0 ≤ M := by
    have h1 : 0 < logisticLink 1 * (1 - logisticLink 1) :=
      mul_pos (logisticLink_pos 1) (sub_pos.mpr (logisticLink_lt_one 1))
    have h2 : 0 < (Real.cosh (2 / k))⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos _))
    exact le_min zero_le_one (by positivity)
  let f : ℝ → ℝ := fun t ↦ robhytLoss k (y - logisticLink t)
  let f' : ℝ → ℝ := fun t ↦
    -robhytPsi k (y - logisticLink t) * (logisticLink t * (1 - logisticLink t))
  let f'' : ℝ → ℝ := fun t ↦
    logisticLink t * (1 - logisticLink t) *
      (robhytSecondDeriv k (y - logisticLink t) * (logisticLink t * (1 - logisticLink t)) -
        robhytPsi k (y - logisticLink t) * (1 - 2 * logisticLink t))
  have hf_cont : Continuous f := by
    have hlink_cont : Continuous logisticLink :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_logisticLink t).continuousAt
    exact (differentiable_robhytLoss hk.ne').continuous.comp (continuous_const.sub hlink_cont)
  have hf'_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have hsub := (hasDerivAt_logisticLink t).const_sub y
    have hcomp := (hasDerivAt_robhytLoss hk.ne' (y - logisticLink t)).comp t hsub
    have hval : robhytPsi k (y - logisticLink t) *
        -(logisticLink t * (1 - logisticLink t)) = f' t := by
      dsimp [f']
      ring
    rwa [hval] at hcomp
  have hf''_deriv : ∀ t : ℝ, HasDerivAt f' (f'' t) t := by
    intro t
    have hsub := (hasDerivAt_logisticLink t).const_sub y
    have hpsi : HasDerivAt (fun u ↦ -robhytPsi k (y - logisticLink u))
        (robhytSecondDeriv k (y - logisticLink t) * (logisticLink t * (1 - logisticLink t))) t := by
      have h1 := ((hasDerivAt_robhytPsi hk.ne' (y - logisticLink t)).comp t hsub).neg
      have h1val : -(robhytSecondDeriv k (y - logisticLink t) *
          -(logisticLink t * (1 - logisticLink t))) =
          robhytSecondDeriv k (y - logisticLink t) *
            (logisticLink t * (1 - logisticLink t)) := by
        ring
      rwa [h1val] at h1
    have hderiv_fun : HasDerivAt (fun u ↦ logisticLink u * (1 - logisticLink u))
        (logisticLink t * (1 - logisticLink t) * (1 - 2 * logisticLink t)) t := by
      have hd := hasDerivAt_deriv_logisticLink t
      have hfun : deriv logisticLink = fun u ↦ logisticLink u * (1 - logisticLink u) :=
        funext fun u ↦ (hasDerivAt_logisticLink u).deriv
      rwa [hfun] at hd
    have hmul := hpsi.mul hderiv_fun
    have hval : robhytSecondDeriv k (y - logisticLink t) * (logisticLink t * (1 - logisticLink t)) *
          (logisticLink t * (1 - logisticLink t)) +
        (-robhytPsi k (y - logisticLink t)) *
          (logisticLink t * (1 - logisticLink t) * (1 - 2 * logisticLink t)) = f'' t := by
      dsimp [f'']
      ring
    rwa [hval] at hmul
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (-M) M) hf_cont.continuousOn
    (fun t _ ↦ (hf'_deriv t).hasDerivWithinAt)
    (fun t _ ↦ (hf''_deriv t).hasDerivWithinAt)
    (fun t ht ↦ ?_)
  have ht_icc := interior_subset ht
  have ht_abs : |t| ≤ M := abs_le.mpr ⟨ht_icc.1, ht_icc.2⟩
  have ht_one : |t| ≤ 1 := ht_abs.trans (min_le_left _ _)
  have ht_rad : |t| ≤ (4 / k) * (Real.cosh (2 / k))⁻¹ ^ 2 *
      (logisticLink 1 * (1 - logisticLink 1)) :=
    ht_abs.trans (min_le_right _ _)
  have h_pos_link : 0 < logisticLink t * (1 - logisticLink t) :=
    mul_pos (logisticLink_pos t) (sub_pos.mpr (logisticLink_lt_one t))
  have ht_ge : -1 ≤ t := (abs_le.mp ht_one).1
  have ht_le : t ≤ 1 := (abs_le.mp ht_one).2
  have hlink_lo : 1 - logisticLink 1 ≤ logisticLink t := by
    rw [← logisticLink_neg 1]
    exact strictMono_logisticLink.monotone ht_ge
  have hlink_hi : logisticLink t ≤ logisticLink 1 :=
    strictMono_logisticLink.monotone ht_le
  have hquad_lb : logisticLink 1 * (1 - logisticLink 1) ≤
      logisticLink t * (1 - logisticLink t) := by
    nlinarith
  have hy_abs : |y - logisticLink t| ≤ 1 := by
    have hp0 := logisticLink_pos t
    have hp1 := logisticLink_lt_one t
    rcases hy with rfl | rfl
    · rw [zero_sub, abs_neg, abs_of_pos hp0]
      exact hp1.le
    · rw [abs_of_pos (sub_pos.mpr hp1)]
      linarith
  have hcosh_le : Real.cosh ((2 / k) * (y - logisticLink t)) ≤ Real.cosh (2 / k) := by
    rw [Real.cosh_le_cosh, abs_mul, abs_of_pos (by positivity : 0 < 2 / k)]
    exact mul_le_of_le_one_right (by positivity) hy_abs
  have h2deriv_lb : 2 * (Real.cosh (2 / k))⁻¹ ^ 2 ≤
      robhytSecondDeriv k (y - logisticLink t) := by
    rw [robhytSecondDeriv_def]
    have hinv : (Real.cosh (2 / k))⁻¹ ≤ (Real.cosh ((2 / k) * (y - logisticLink t)))⁻¹ :=
      inv_anti₀ (Real.cosh_pos _) hcosh_le
    have hsq : (Real.cosh (2 / k))⁻¹ ^ 2 ≤ (Real.cosh ((2 / k) * (y - logisticLink t)))⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos _).le) hinv 2
    linarith
  have hterm1 : 2 * (Real.cosh (2 / k))⁻¹ ^ 2 * (logisticLink 1 * (1 - logisticLink 1)) ≤
      robhytSecondDeriv k (y - logisticLink t) * (logisticLink t * (1 - logisticLink t)) := by
    refine mul_le_mul h2deriv_lb hquad_lb ?_ ?_
    · exact (mul_pos (logisticLink_pos 1) (sub_pos.mpr (logisticLink_lt_one 1))).le
    · exact (robhytSecondDeriv_pos k _).le
  have hterm2 : |robhytPsi k (y - logisticLink t) * (1 - 2 * logisticLink t)| ≤
      2 * (Real.cosh (2 / k))⁻¹ ^ 2 * (logisticLink 1 * (1 - logisticLink 1)) := by
    rw [abs_mul]
    calc
      |robhytPsi k (y - logisticLink t)| * |1 - 2 * logisticLink t|
          ≤ k * ((1 / 2) * |t|) :=
            mul_le_mul (abs_robhytPsi_le hk.le _) (abs_one_sub_two_mul_logisticLink_le t)
              (abs_nonneg _) hk.le
      _ = (k / 2) * |t| := by ring
      _ ≤ (k / 2) * ((4 / k) * (Real.cosh (2 / k))⁻¹ ^ 2 *
            (logisticLink 1 * (1 - logisticLink 1))) :=
          mul_le_mul_of_nonneg_left ht_rad (by positivity)
      _ = 2 * (Real.cosh (2 / k))⁻¹ ^ 2 * (logisticLink 1 * (1 - logisticLink 1)) := by
          field_simp [hk.ne']
          ring
  have hbrack : 0 ≤ robhytSecondDeriv k (y - logisticLink t) *
        (logisticLink t * (1 - logisticLink t)) -
      robhytPsi k (y - logisticLink t) * (1 - 2 * logisticLink t) := by
    linarith [(abs_le.mp hterm2).2]
  exact mul_nonneg h_pos_link.le hbrack

/-- Local convexity of the logistic RobHyt loss `β ↦ ρ_k(y - η(⟪x, β⟫))` on the closed ball
`closedBall 0 (logisticRegressionConvexRadius R k)` for every `R > 0`, `k > 0`, bounded covariates
`‖x‖ ≤ R`, and binary responses `y ∈ {0, 1}` (Section 4.2). -/
theorem convexOn_robhytLoss_logisticScore_closedBall {p : ℕ} {R k : ℝ}
    (hR : 0 < R) (hk : 0 < k) {d : EuclideanSpace ℝ (Fin p) × ℝ}
    (hx : ‖d.1‖ ≤ R) (hy : d.2 = 0 ∨ d.2 = 1) :
    ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p))
        (logisticRegressionConvexRadius R k))
      (fun β ↦ robhytLoss k (logisticScore β d)) := by
  set r := logisticRegressionConvexRadius R k
  set M := min 1 ((4 / k) * (Real.cosh (2 / k))⁻¹ ^ 2 *
    (logisticLink 1 * (1 - logisticLink 1)))
  have hconv_1d := convexOn_robhytLoss_logisticLink_Icc hk hy
  refine ⟨convex_closedBall 0 r, fun β₁ hβ₁ β₂ hβ₂ a b ha hb hab ↦ ?_⟩
  have hR_mul : R * r = M := by
    rw [show r = logisticRegressionConvexRadius R k by rfl, logisticRegressionConvexRadius_def,
      mul_min_of_nonneg _ _ hR.le]
    congr 1
    · field_simp [hR.ne']
    · field_simp [hR.ne', hk.ne']
  have hmem : ∀ β ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) r,
      inner ℝ d.1 β ∈ Set.Icc (-M) M := by
    intro β hβ
    have hnorm : ‖β‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hβ
    have habs : |inner ℝ d.1 β| ≤ M := calc
      |inner ℝ d.1 β| ≤ ‖d.1‖ * ‖β‖ := abs_real_inner_le_norm d.1 β
      _ ≤ R * r := mul_le_mul hx hnorm (norm_nonneg β) hR.le
      _ = M := hR_mul
    exact abs_le.mp habs
  have hlin : inner ℝ d.1 (a • β₁ + b • β₂) =
      a * inner ℝ d.1 β₁ + b * inner ℝ d.1 β₂ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [logisticScore_apply, smul_eq_mul]
  rw [hlin]
  exact hconv_1d.2 (hmem β₁ hβ₁) (hmem β₂ hβ₂) ha hb hab

/-- Concrete `PerturbedMEstimationSetup` instantiation for binary-response logistic regression
(`y ∈ {0, 1}`) on any nonempty convex domain `Θ` where each component loss `β ↦ ρ_k(y - η(⟪x, β⟫))`
is convex, with covariate bound `‖x‖ ≤ R` (`R > 0`), gradient bound `ξ_k = (k / 4) * R`, and Hessian
bound `λ_k = (1 / 8 + k / 4) * R^2` (Section 4.2). -/
noncomputable def logisticRegressionPerturbedSetup (p : ℕ) {R eps k : ℝ}
    (hR : 0 < R) (heps : 0 < eps) (hk : 0 < k)
    (Θ_set : Set (EuclideanSpace ℝ (Fin p))) (hΘ : Convex ℝ Θ_set) (hΘ_ne : Θ_set.Nonempty)
    (hconv : ∀ d : {d : EuclideanSpace ℝ (Fin p) × ℝ // ‖d.1‖ ≤ R ∧ (d.2 = 0 ∨ d.2 = 1)},
      ConvexOn ℝ Θ_set (fun β ↦ robhytLoss k (logisticScore β d.1))) :
    PerturbedMEstimationSetup (EuclideanSpace ℝ (Fin p))
      {d : EuclideanSpace ℝ (Fin p) × ℝ // ‖d.1‖ ≤ R ∧ (d.2 = 0 ∨ d.2 = 1)} where
  eps := eps
  k := k
  domain := Θ_set
  score := fun β d ↦ logisticScore β d.1
  xiK := (k / 4) * R
  lamK := (1 / 8 + k / 4) * R ^ 2
  eps_pos := heps
  k_pos := hk
  domain_convex := hΘ
  domain_nonempty := hΘ_ne
  loss_convex := hconv
  xiK_pos := by positivity
  lamK_pos := by positivity
  grad_bound := fun d β _ ↦ norm_fderiv_robhytLoss_logisticScore_le hk d.2.1 β
  hess_bound := fun d β _ ↦ norm_fderiv_fderiv_robhytLoss_logisticScore_le hk d.2.1 β

/-- Unconditional `PerturbedMEstimationSetup` instantiation for binary-response logistic regression
on the non-singleton closed ball `closedBall 0 (logisticRegressionConvexRadius R k)` for every
`p : ℕ`, `R > 0`, `ε > 0`, and `k > 0` (Section 4.2). -/
noncomputable def logisticRegressionClosedBallSetup (p : ℕ) {R eps k : ℝ}
    (hR : 0 < R) (heps : 0 < eps) (hk : 0 < k) :
    PerturbedMEstimationSetup (EuclideanSpace ℝ (Fin p))
      {d : EuclideanSpace ℝ (Fin p) × ℝ // ‖d.1‖ ≤ R ∧ (d.2 = 0 ∨ d.2 = 1)} :=
  logisticRegressionPerturbedSetup p hR heps hk
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) (logisticRegressionConvexRadius R k))
    (convex_closedBall 0 _)
    ⟨0, Metric.mem_closedBall_self (logisticRegressionConvexRadius_pos hR hk).le⟩
    (fun d ↦ convexOn_robhytLoss_logisticScore_closedBall hR hk d.2.1 d.2.2)

/-- Unfolding lemma for `logisticRegressionClosedBallSetup`. -/
theorem logisticRegressionClosedBallSetup_def (p : ℕ) {R eps k : ℝ}
    (hR : 0 < R) (heps : 0 < eps) (hk : 0 < k) :
    logisticRegressionClosedBallSetup p hR heps hk =
      logisticRegressionPerturbedSetup p hR heps hk
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) (logisticRegressionConvexRadius R k))
        (convex_closedBall 0 _)
        ⟨0, Metric.mem_closedBall_self (logisticRegressionConvexRadius_pos hR hk).le⟩
        (fun d ↦ convexOn_robhytLoss_logisticScore_closedBall hR hk d.2.1 d.2.2) := by
  rfl

/-- Non-vacuity witness for `logisticRegressionClosedBallSetup` (and
`logisticRegressionPerturbedSetup`): for every dimension `p ≥ 1`, `R > 0`, `ε > 0`, `k > 0`,
sample size `n ≥ 1`, perturbation vector `b_k`, and binary-response dataset `d`, the closed-ball
domain contains two distinct points and admits a unique Perturbed M-Estimator `θ̂_DP`. -/
theorem logisticRegressionClosedBallSetup_nonvacuous {p : ℕ} (hp : 1 ≤ p) {R eps k : ℝ}
    (hR : 0 < R) (heps : 0 < eps) (hk : 0 < k) {n : ℕ} (hn : 1 ≤ n)
    (b_k : EuclideanSpace ℝ (Fin p))
    (d : Fin n → {d : EuclideanSpace ℝ (Fin p) × ℝ // ‖d.1‖ ≤ R ∧ (d.2 = 0 ∨ d.2 = 1)}) :
    (∃ β₁ ∈ (logisticRegressionClosedBallSetup p hR heps hk).domain,
        ∃ β₂ ∈ (logisticRegressionClosedBallSetup p hR heps hk).domain, β₁ ≠ β₂) ∧
      (∃! θ_dp : EuclideanSpace ℝ (Fin p),
        IsPerturbedMEstimator (logisticRegressionClosedBallSetup p hR heps hk).domain k
          (opmDelta eps ((1 / 8 + k / 4) * R ^ 2)) b_k (fun β obs ↦ logisticScore β obs.1)
          d θ_dp) := by
  have hr : 0 < logisticRegressionConvexRadius R k := logisticRegressionConvexRadius_pos hR hk
  let e₀ : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (fun i : Fin p ↦ if i.1 = 0 then (1 : ℝ) else 0)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ∑ i : Fin p, ‖if i.1 = 0 then (1 : ℝ) else 0‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
      · simp
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [hj0]
      · simp
    rw [EuclideanSpace.norm_eq]
    simpa [e₀] using congrArg Real.sqrt hsq
  let β₂ : EuclideanSpace ℝ (Fin p) := (logisticRegressionConvexRadius R k) • e₀
  have hβ₂_mem : β₂ ∈ (logisticRegressionClosedBallSetup p hR heps hk).domain := by
    change β₂ ∈ Metric.closedBall 0 (logisticRegressionConvexRadius R k)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, he₀_norm,
      mul_one]
  have hβ₂_ne : (0 : EuclideanSpace ℝ (Fin p)) ≠ β₂ := by
    intro heq
    have hnorm := congrArg norm heq
    rw [norm_zero, norm_smul, Real.norm_of_nonneg hr.le, he₀_norm, mul_one] at hnorm
    exact hr.ne hnorm
  refine ⟨⟨0, Metric.mem_closedBall_self hr.le, β₂, hβ₂_mem, hβ₂_ne⟩, ?_⟩
  have hcont : ∀ i : Fin n,
      Continuous (fun β ↦ (logisticRegressionClosedBallSetup p hR heps hk).score β (d i)) := by
    intro i
    have hlink_cont : Continuous logisticLink :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_logisticLink t).continuousAt
    exact continuous_const.sub (hlink_cont.comp ((innerSL ℝ (d i).1.1).continuous))
  exact (logisticRegressionClosedBallSetup p hR heps hk).existsUnique_isPerturbedMEstimator
    Metric.isClosed_closedBall hn b_k d hcont

end Papers.arxiv_2108_08266
