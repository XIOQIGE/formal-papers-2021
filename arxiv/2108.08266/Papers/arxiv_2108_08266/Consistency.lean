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
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IsLUB

/-!
# Statistical Consistency of the RobHyt M-Estimator (`k_n → ∞`)

Formalizes the asymptotic consistency theory of the non-private Robust Hyperbolic Tangent
(`RobHyt`) M-estimator from Section 3.1 and Appendix A.1 of Slavkovic and Molinari,
*Perturbed M-Estimation: A Further Investigation of Robust Statistics for Differential Privacy*
(`arXiv:2108.08266v1`): population `L_2`, RobHyt, and `L_1` score risks; uniform convergence in
probability and compactness identifiability under Assumptions (A1)–(A4); the deterministic and
stochastic third-order remainder decomposition; and statistical consistency as `k_n → ∞`.

## Main declarations

* `Papers.arxiv_2108_08266.populationL2Risk`,
  `Papers.arxiv_2108_08266.populationRobhytRisk`,
  `Papers.arxiv_2108_08266.populationL1Risk`: population score risks.
* `Papers.arxiv_2108_08266.HasUniformCriterionConvergence`,
  `Papers.arxiv_2108_08266.HasUniformRiskConvergence`,
  `Papers.arxiv_2108_08266.IsStochasticallyBounded`: uniform convergence in probability and
  `O_P(1)` stochastic boundedness predicates.
* `Papers.arxiv_2108_08266.isWellSeparatedMaximizer_neg_populationL2Risk`,
  `Papers.arxiv_2108_08266.tendsto_robhytEstimator_of_assumptions`: M-estimator consistency
  under Assumptions (A1)–(A4).
* `Papers.arxiv_2108_08266.robhyt_populationL2_triangle_ineq`,
  `Papers.arxiv_2108_08266.l2EmpiricalRisk_sub_robhytEmpiricalRisk_nonneg`,
  `Papers.arxiv_2108_08266.abs_robhytEmpiricalRisk_sub_l2EmpiricalRisk_le`,
  `Papers.arxiv_2108_08266.hasUniformRiskConvergence_of_uniformL2_and_cubicBound`,
  `Papers.arxiv_2108_08266.prop_consistency_of_uniformL2_and_cubicBound`,
  `Papers.arxiv_2108_08266.tendsto_l2EmpiricalRisk_pointwise_of_iid`,
  `Papers.arxiv_2108_08266.prop_consistency_of_iid`: Appendix A.1 decomposition and consistency
  for `k_n → ∞`.

## Source correspondence

From `main.tex` (`arXiv:2108.08266v1`):

- `\label{cond_compact}`, `\label{cond_uniconv}`
  (lines 307–312): `HasUniformRiskConvergence`, `isWellSeparatedMaximizer_neg_populationL2Risk`,
  `tendsto_robhytEstimator_of_assumptions`.
- `\label{eq_trianineq}`, `\label{prop.consistency}` (lines 316–320, 649–697):
  `robhyt_populationL2_triangle_ineq`, `l2EmpiricalRisk_sub_robhytEmpiricalRisk_nonneg`,
  `abs_robhytEmpiricalRisk_sub_l2EmpiricalRisk_le`, `prop_consistency_of_uniformL2_and_cubicBound`,
  `prop_consistency_of_iid`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_08266

/-! ### 1. Population Score Risks and Uniform Convergence Assumptions -/

/-- The population `L_2` score risk `E_μ[s(θ; d)^2]`. -/
noncomputable def populationL2Risk {Θ 𝒟 : Type*} [MeasurableSpace 𝒟]
    (μ : Measure 𝒟) (s : Θ → 𝒟 → ℝ) (θ : Θ) : ℝ :=
  ∫ x, (s θ x) ^ 2 ∂μ

/-- Unfolding lemma for `populationL2Risk`. -/
theorem populationL2Risk_def {Θ 𝒟 : Type*} [MeasurableSpace 𝒟]
    (μ : Measure 𝒟) (s : Θ → 𝒟 → ℝ) (θ : Θ) :
    populationL2Risk μ s θ = ∫ x, (s θ x) ^ 2 ∂μ := by rfl

/-- Evaluation lemma for `populationL2Risk`. -/
@[simp]
theorem populationL2Risk_apply {Θ 𝒟 : Type*} [MeasurableSpace 𝒟]
    (μ : Measure 𝒟) (s : Θ → 𝒟 → ℝ) (θ : Θ) :
    populationL2Risk μ s θ = ∫ x, (s θ x) ^ 2 ∂μ := by rfl

/-- The population RobHyt score risk `E_μ[ρ_k(s(θ; d))]`. -/
noncomputable def populationRobhytRisk {Θ 𝒟 : Type*} [MeasurableSpace 𝒟]
    (k : ℝ) (μ : Measure 𝒟) (s : Θ → 𝒟 → ℝ) (θ : Θ) : ℝ :=
  ∫ x, robhytLoss k (s θ x) ∂μ

/-- Unfolding lemma for `populationRobhytRisk`. -/
theorem populationRobhytRisk_def {Θ 𝒟 : Type*} [MeasurableSpace 𝒟]
    (k : ℝ) (μ : Measure 𝒟) (s : Θ → 𝒟 → ℝ) (θ : Θ) :
    populationRobhytRisk k μ s θ = ∫ x, robhytLoss k (s θ x) ∂μ := by rfl

/-- Evaluation lemma for `populationRobhytRisk`. -/
@[simp]
theorem populationRobhytRisk_apply {Θ 𝒟 : Type*} [MeasurableSpace 𝒟]
    (k : ℝ) (μ : Measure 𝒟) (s : Θ → 𝒟 → ℝ) (θ : Θ) :
    populationRobhytRisk k μ s θ = ∫ x, robhytLoss k (s θ x) ∂μ := by rfl

/-- The population `L_1` score risk `E_μ[|s(θ; d)|]`. -/
noncomputable def populationL1Risk {Θ 𝒟 : Type*} [MeasurableSpace 𝒟]
    (μ : Measure 𝒟) (s : Θ → 𝒟 → ℝ) (θ : Θ) : ℝ :=
  ∫ x, |s θ x| ∂μ

/-- Unfolding lemma for `populationL1Risk`. -/
theorem populationL1Risk_def {Θ 𝒟 : Type*} [MeasurableSpace 𝒟]
    (μ : Measure 𝒟) (s : Θ → 𝒟 → ℝ) (θ : Θ) :
    populationL1Risk μ s θ = ∫ x, |s θ x| ∂μ := by rfl

/-- Evaluation lemma for `populationL1Risk`. -/
@[simp]
theorem populationL1Risk_apply {Θ 𝒟 : Type*} [MeasurableSpace 𝒟]
    (μ : Measure 𝒟) (s : Θ → 𝒟 → ℝ) (θ : Θ) :
    populationL1Risk μ s θ = ∫ x, |s θ x| ∂μ := by rfl

/-- Uniform convergence in probability of a random criterion `M_emp n ω θ` to a deterministic limit
`M θ` over `Θ_set` via measurable uniform discrepancy envelopes `U n`. -/
def HasUniformCriterionConvergence {Θ : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (Θ_set : Set Θ)
    (M_emp : (n : ℕ) → Ω n → Θ → ℝ) (M : Θ → ℝ) : Prop :=
  ∃ U : (n : ℕ) → Ω n → ℝ, (∀ n, Measurable (U n)) ∧
    (∀ n ω, ∀ θ ∈ Θ_set, |M_emp n ω θ - M θ| ≤ U n ω) ∧
    ∀ c : ℝ, 0 < c → Tendsto (fun n ↦ (P n).real {ω | c ≤ U n ω}) atTop (𝓝 0)

/-- Unfolding lemma for `HasUniformCriterionConvergence`. -/
theorem hasUniformCriterionConvergence_def {Θ : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : (n : ℕ) → Measure (Ω n)) (Θ_set : Set Θ)
    (M_emp : (n : ℕ) → Ω n → Θ → ℝ) (M : Θ → ℝ) :
    HasUniformCriterionConvergence P Θ_set M_emp M =
      ∃ U : (n : ℕ) → Ω n → ℝ, (∀ n, Measurable (U n)) ∧
        (∀ n ω, ∀ θ ∈ Θ_set, |M_emp n ω θ - M θ| ≤ U n ω) ∧
        ∀ c : ℝ, 0 < c → Tendsto (fun n ↦ (P n).real {ω | c ≤ U n ω}) atTop (𝓝 0) := by rfl

/-- Characterization of `HasUniformCriterionConvergence`. -/
@[simp, grind =]
theorem hasUniformCriterionConvergence_iff {Θ : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} {Θ_set : Set Θ}
    {M_emp : (n : ℕ) → Ω n → Θ → ℝ} {M : Θ → ℝ} :
    HasUniformCriterionConvergence P Θ_set M_emp M ↔
      ∃ U : (n : ℕ) → Ω n → ℝ, (∀ n, Measurable (U n)) ∧
        (∀ n ω, ∀ θ ∈ Θ_set, |M_emp n ω θ - M θ| ≤ U n ω) ∧
        ∀ c : ℝ, 0 < c → Tendsto (fun n ↦ (P n).real {ω | c ≤ U n ω}) atTop (𝓝 0) :=
  Iff.rfl

/-- Uniform convergence in probability of the empirical RobHyt risk to the population `L_2` score
risk on `Θ_set` (Assumption (A4)). -/
def HasUniformRiskConvergence {Θ 𝒟 : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace 𝒟]
    (P : (n : ℕ) → Measure (Ω n)) (Θ_set : Set Θ) (μ : Measure 𝒟) (s : Θ → 𝒟 → ℝ)
    (k : ℕ → ℝ) (D : (n : ℕ) → Ω n → Fin (n + 1) → 𝒟) : Prop :=
  HasUniformCriterionConvergence P Θ_set
    (fun n ω θ ↦ robhytEmpiricalRisk (k n) s (D n ω) θ) (populationL2Risk μ s)

/-- Unfolding lemma for `HasUniformRiskConvergence`. -/
theorem hasUniformRiskConvergence_def {Θ 𝒟 : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace 𝒟]
    (P : (n : ℕ) → Measure (Ω n)) (Θ_set : Set Θ) (μ : Measure 𝒟) (s : Θ → 𝒟 → ℝ)
    (k : ℕ → ℝ) (D : (n : ℕ) → Ω n → Fin (n + 1) → 𝒟) :
    HasUniformRiskConvergence P Θ_set μ s k D =
      HasUniformCriterionConvergence P Θ_set
        (fun n ω θ ↦ robhytEmpiricalRisk (k n) s (D n ω) θ) (populationL2Risk μ s) := by rfl

/-- Characterization of `HasUniformRiskConvergence`. -/
@[simp, grind =]
theorem hasUniformRiskConvergence_iff {Θ 𝒟 : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace 𝒟]
    {P : (n : ℕ) → Measure (Ω n)} {Θ_set : Set Θ} {μ : Measure 𝒟} {s : Θ → 𝒟 → ℝ}
    {k : ℕ → ℝ} {D : (n : ℕ) → Ω n → Fin (n + 1) → 𝒟} :
    HasUniformRiskConvergence P Θ_set μ s k D ↔
      HasUniformCriterionConvergence P Θ_set
        (fun n ω θ ↦ robhytEmpiricalRisk (k n) s (D n ω) θ) (populationL2Risk μ s) :=
  Iff.rfl

/-- Stochastic boundedness (`O_P(1)`) for a sequence of nonnegative measurable real random
variables `B n : Ω n → ℝ`. -/
def IsStochasticallyBounded {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (B : (n : ℕ) → Ω n → ℝ) : Prop :=
  (∀ n, Measurable (B n)) ∧ (∀ n ω, 0 ≤ B n ω) ∧
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, (P n).real {ω | M ≤ B n ω} < ε

/-- Unfolding lemma for `IsStochasticallyBounded`. -/
theorem isStochasticallyBounded_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (B : (n : ℕ) → Ω n → ℝ) :
    IsStochasticallyBounded P B =
      ((∀ n, Measurable (B n)) ∧ (∀ n ω, 0 ≤ B n ω) ∧
        ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, (P n).real {ω | M ≤ B n ω} < ε) := by rfl

/-- Characterization of `IsStochasticallyBounded`. -/
@[simp, grind =]
theorem isStochasticallyBounded_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {B : (n : ℕ) → Ω n → ℝ} :
    IsStochasticallyBounded P B ↔
      (∀ n, Measurable (B n)) ∧ (∀ n ω, 0 ≤ B n ω) ∧
        ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, (P n).real {ω | M ≤ B n ω} < ε :=
  Iff.rfl

/-- On a compact metric space `Θ`, if `populationL2Risk μ s` is continuous and uniquely minimized
at `θ₀`, then `-populationL2Risk μ s` is a well-separated maximizer at `θ₀`. -/
theorem isWellSeparatedMaximizer_neg_populationL2Risk {Θ 𝒟 : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace 𝒟]
    (μ : Measure 𝒟) (s : Θ → 𝒟 → ℝ) (θ₀ : Θ)
    (hcont : Continuous (populationL2Risk μ s))
    (huniq : ∀ θ : Θ, θ ≠ θ₀ → populationL2Risk μ s θ₀ < populationL2Risk μ s θ) :
    IsWellSeparatedMaximizer (fun θ ↦ -populationL2Risk μ s θ) θ₀ :=
  isWellSeparatedMaximizer_of_compact hcont.neg.upperSemicontinuous
    fun θ hne ↦ neg_lt_neg (huniq θ hne)

/-- General M-estimator consistency from uniform criterion convergence and strict uniqueness on a
compact subset `Θ_set`. -/
theorem tendsto_minimizer_of_hasUniformCriterionConvergence {Θ : Type*} {Ω : ℕ → Type*}
    [MetricSpace Θ] [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {Θ_set : Set Θ} (hΘ : IsCompact Θ_set)
    {M_emp : (n : ℕ) → Ω n → Θ → ℝ} {M : Θ → ℝ} {θ₀ : Θ} (hθ₀ : θ₀ ∈ Θ_set)
    (hcont : ContinuousOn M Θ_set) (huniq : ∀ θ ∈ Θ_set, θ ≠ θ₀ → M θ₀ < M θ)
    (hconv : HasUniformCriterionConvergence P Θ_set M_emp M)
    {θ_hat : (n : ℕ) → Ω n → Θ}
    (hest : ∀ n ω, θ_hat n ω ∈ Θ_set ∧ ∀ θ ∈ Θ_set, M_emp n ω (θ_hat n ω) ≤ M_emp n ω θ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ dist (θ_hat n ω) θ₀}) atTop (𝓝 0) := by
  have : CompactSpace Θ_set := isCompact_iff_compactSpace.mp hΘ
  let θ₀_sub : Θ_set := ⟨θ₀, hθ₀⟩
  let M_sub : Θ_set → ℝ := fun θ ↦ -M θ.1
  have hM_cont : Continuous M_sub := (continuousOn_iff_continuous_domRestrict.mp hcont).neg
  have hsep : IsWellSeparatedMaximizer M_sub θ₀_sub :=
    isWellSeparatedMaximizer_of_compact hM_cont.upperSemicontinuous
      fun θ hne ↦ neg_lt_neg (huniq θ.1 θ.2 (fun h ↦ hne (Subtype.ext h)))
  let θ_sub : (n : ℕ) → Ω n → Θ_set := fun n ω ↦ ⟨θ_hat n ω, (hest n ω).1⟩
  have hmax : IsApproxMaximizer atTop P (fun n ω (θ : Θ_set) ↦ -M_emp n ω θ.1) θ₀_sub θ_sub := by
    rw [isApproxMaximizer_iff]
    refine ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ le_rfl, fun c hc ↦ ?_, fun n ω ↦ ?_⟩
    · have hemp : ∀ n, {ω : Ω n | c ≤ (0 : ℝ)} = ∅ := fun n ↦
        Set.eq_empty_of_forall_notMem fun _ hle ↦ not_lt_of_ge hle hc
      simp_rw [hemp, measureReal_empty]
      exact tendsto_const_nhds
    · simpa only [sub_zero, neg_le_neg_iff] using (hest n ω).2 θ₀ hθ₀
  obtain ⟨U, hU_meas, hU_bound, hU_tend⟩ := hconv
  have hU_sub : ∀ n ω (θ : Θ_set), |-M_emp n ω θ.1 - M_sub θ| ≤ U n ω := by
    intro n ω θ
    have heq : |-M_emp n ω θ.1 - M_sub θ| = |M_emp n ω θ.1 - M θ.1| := by
      dsimp [M_sub]
      rw [← abs_neg]
      congr 1
      ring
    rw [heq]
    exact hU_bound n ω θ.1 θ.2
  exact tendsto_measureReal_dist_ge_of_isApproxMaximizer hsep hmax hU_meas hU_sub hU_tend hε

/-- Consistency of the RobHyt M-estimator under Assumptions (A1)–(A4): on any compact parameter
subset `Θ_set`, if `populationL2Risk μ s` is continuous on `Θ_set` and uniquely minimized at
`θ₀ ∈ Θ_set`, and `HasUniformRiskConvergence P Θ_set μ s k D` holds, then every RobHyt
M-estimator `θ_hat` satisfies `P_n {ω | ε ≤ dist (θ_hat n ω) θ₀} → 0` for all `ε > 0`. -/
theorem tendsto_robhytEstimator_of_assumptions {Θ 𝒟 : Type*} {Ω : ℕ → Type*}
    [MetricSpace Θ] [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace 𝒟]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {Θ_set : Set Θ} (hΘ : IsCompact Θ_set) {μ : Measure 𝒟} {s : Θ → 𝒟 → ℝ} {θ₀ : Θ}
    (hθ₀ : θ₀ ∈ Θ_set) (hcont : ContinuousOn (populationL2Risk μ s) Θ_set)
    (huniq : ∀ θ ∈ Θ_set, θ ≠ θ₀ → populationL2Risk μ s θ₀ < populationL2Risk μ s θ)
    {k : ℕ → ℝ} {D : (n : ℕ) → Ω n → Fin (n + 1) → 𝒟}
    (hA4 : HasUniformRiskConvergence P Θ_set μ s k D)
    {θ_hat : (n : ℕ) → Ω n → Θ}
    (hest : ∀ n ω, IsRobhytEstimator Θ_set (k n) s (D n ω) (θ_hat n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ dist (θ_hat n ω) θ₀}) atTop (𝓝 0) :=
  tendsto_minimizer_of_hasUniformCriterionConvergence hΘ hθ₀ hcont huniq hA4
    (fun n ω ↦ (isRobhytEstimator_def Θ_set (k n) s (D n ω) (θ_hat n ω)).mp (hest n ω)) hε

/-! ### 2. Appendix A.1 Decomposition and Consistency for `k_n → ∞` -/

/-- Triangle-inequality decomposition separating the empirical RobHyt vs. `L_2` discrepancy from
the `L_2` empirical vs. population discrepancy. -/
theorem robhyt_populationL2_triangle_ineq {n : ℕ} {Θ 𝒟 : Type*} [MeasurableSpace 𝒟]
    (k : ℝ) (μ : Measure 𝒟) (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) :
    |robhytEmpiricalRisk k s d θ - populationL2Risk μ s θ| ≤
      |robhytEmpiricalRisk k s d θ - l2EmpiricalRisk s d θ| +
        |l2EmpiricalRisk s d θ - populationL2Risk μ s θ| :=
  abs_sub_le _ _ _

/-- Deterministic dominance `robhytEmpiricalRisk k s d θ ≤ l2EmpiricalRisk s d θ` for `k > 0`. -/
theorem l2EmpiricalRisk_sub_robhytEmpiricalRisk_nonneg {n : ℕ} {Θ 𝒟 : Type*}
    {k : ℝ} (hk : 0 < k) (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) :
    0 ≤ l2EmpiricalRisk s d θ - robhytEmpiricalRisk k s d θ := by
  rw [l2EmpiricalRisk_def, robhytEmpiricalRisk_def, ← mul_sub, ← Finset.sum_sub_distrib]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ sq_sub_robhytLoss_nonneg hk (s θ (d i)))

/-- Empirical third-order Taylor remainder bound:
`|robhytEmpiricalRisk k s d θ - l2EmpiricalRisk s d θ| ≤ (1 / k) * ((1 / n) ∑_i |s(θ; d_i)|^3)`
for every `k > 0`. -/
theorem abs_robhytEmpiricalRisk_sub_l2EmpiricalRisk_le {n : ℕ} {Θ 𝒟 : Type*}
    {k : ℝ} (hk : 0 < k) (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) :
    |robhytEmpiricalRisk k s d θ - l2EmpiricalRisk s d θ| ≤
      (1 / k) * ((1 / (n : ℝ)) * ∑ i : Fin n, |s θ (d i)| ^ 3) := by
  have hnn := l2EmpiricalRisk_sub_robhytEmpiricalRisk_nonneg hk s d θ
  rw [abs_sub_comm, abs_of_nonneg hnn, l2EmpiricalRisk_def, robhytEmpiricalRisk_def,
    ← mul_sub, ← Finset.sum_sub_distrib]
  have hsum : ∑ i : Fin n, ((s θ (d i)) ^ 2 - robhytLoss k (s θ (d i))) ≤
      (1 / k) * ∑ i : Fin n, |s θ (d i)| ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [one_div, inv_mul_eq_div] using sq_sub_robhytLoss_le_cube hk (s θ (d i))
  calc
    (1 / (n : ℝ)) * ∑ i : Fin n, ((s θ (d i)) ^ 2 - robhytLoss k (s θ (d i)))
        ≤ (1 / (n : ℝ)) * ((1 / k) * ∑ i : Fin n, |s θ (d i)| ^ 3) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / k) * ((1 / (n : ℝ)) * ∑ i : Fin n, |s θ (d i)| ^ 3) := by ring

/-- Uniform convergence in probability of `robhytEmpiricalRisk (k n) s (D n ω)` to
`populationL2Risk μ s` follows from uniform `L_2` empirical convergence together with a uniform
stochastically bounded (`O_P(1)`) upper bound on empirical third moments whenever `0 < k n` and
`k n → ∞`. -/
theorem hasUniformRiskConvergence_of_uniformL2_and_cubicBound {Θ 𝒟 : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace 𝒟]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {Θ_set : Set Θ} {μ : Measure 𝒟} {s : Θ → 𝒟 → ℝ}
    {k : ℕ → ℝ} (hk_pos : ∀ n, 0 < k n) (hk_top : Tendsto k atTop atTop)
    {D : (n : ℕ) → Ω n → Fin (n + 1) → 𝒟}
    (hL2 : HasUniformCriterionConvergence P Θ_set
      (fun n ω θ ↦ l2EmpiricalRisk s (D n ω) θ) (populationL2Risk μ s))
    {B : (n : ℕ) → Ω n → ℝ} (hB_bdd : IsStochasticallyBounded P B)
    (hB_dom : ∀ n ω, ∀ θ ∈ Θ_set,
      ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), |s θ (D n ω i)| ^ 3 ≤ B n ω) :
    HasUniformRiskConvergence P Θ_set μ s k D := by
  rw [hasUniformRiskConvergence_iff, hasUniformCriterionConvergence_iff]
  obtain ⟨U₂, hU₂_meas, hU₂_bound, hU₂_tend⟩ := hL2
  obtain ⟨hB_meas, _, hB_tail⟩ := hB_bdd
  refine ⟨fun n ω ↦ (1 / k n) * B n ω + U₂ n ω,
    fun n ↦ (measurable_const.mul (hB_meas n)).add (hU₂_meas n), fun n ω θ hθ ↦ ?_, fun c hc ↦ ?_⟩
  · have hk_inv_nn : 0 ≤ 1 / k n := one_div_nonneg.mpr (hk_pos n).le
    have h1 : |robhytEmpiricalRisk (k n) s (D n ω) θ - l2EmpiricalRisk s (D n ω) θ| ≤
        (1 / k n) * B n ω :=
      (abs_robhytEmpiricalRisk_sub_l2EmpiricalRisk_le (hk_pos n) s (D n ω) θ).trans
        (mul_le_mul_of_nonneg_left (hB_dom n ω θ hθ) hk_inv_nn)
    exact (robhyt_populationL2_triangle_ineq (k n) μ s (D n ω) θ).trans
      (add_le_add h1 (hU₂_bound n ω θ hθ))
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨M, _, hev_B⟩ := hB_tail (ε / 2) hε2
    have hk_ev : ∀ᶠ n in atTop, M / (c / 2) < k n :=
      hk_top.eventually (eventually_gt_atTop (M / (c / 2)))
    have hU₂_ev : ∀ᶠ n in atTop, (P n).real {ω | c / 2 ≤ U₂ n ω} < ε / 2 := by
      filter_upwards [(hU₂_tend (c / 2) (half_pos hc)).eventually (gt_mem_nhds hε2)] with n hn
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hn
    filter_upwards [hev_B, hk_ev, hU₂_ev] with n hnB hnk hnU₂
    have hsub : {ω : Ω n | c ≤ (1 / k n) * B n ω + U₂ n ω} ⊆
        {ω | M ≤ B n ω} ∪ {ω | c / 2 ≤ U₂ n ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hlt
      have hMk : M / k n < c / 2 := (div_lt_iff₀ (hk_pos n)).mpr <| by
        have hmul := mul_lt_mul_of_pos_right hnk (half_pos hc)
        have heq : (M / (c / 2)) * (c / 2) = M := by field_simp [hc.ne']
        linarith
      have h1 : (1 / k n) * B n ω < c / 2 := by
        have hdiv : (1 / k n) * B n ω = B n ω / k n := by ring
        linarith [div_lt_div_of_pos_right hlt.1 (hk_pos n)]
      linarith [hlt.2]
    have hreal : (P n).real {ω | c ≤ (1 / k n) * B n ω + U₂ n ω} < ε :=
      (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt
        (by linarith [add_halves ε]))
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hreal

/-- Modular form of Proposition 1: on a compact parameter subset
`Θ_set`, continuity and unique minimization of `populationL2Risk μ s` at `θ₀ ∈ Θ_set`, uniform
`L_2` empirical convergence, and an `O_P(1)` uniform empirical third-moment bound imply consistency
of the RobHyt M-estimator whenever `k n > 0` and `k n → ∞`. -/
theorem prop_consistency_of_uniformL2_and_cubicBound {Θ 𝒟 : Type*} {Ω : ℕ → Type*}
    [MetricSpace Θ] [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace 𝒟]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {Θ_set : Set Θ} (hΘ : IsCompact Θ_set) {μ : Measure 𝒟} {s : Θ → 𝒟 → ℝ} {θ₀ : Θ}
    (hθ₀ : θ₀ ∈ Θ_set) (hcont : ContinuousOn (populationL2Risk μ s) Θ_set)
    (huniq : ∀ θ ∈ Θ_set, θ ≠ θ₀ → populationL2Risk μ s θ₀ < populationL2Risk μ s θ)
    {k : ℕ → ℝ} (hk_pos : ∀ n, 0 < k n) (hk_top : Tendsto k atTop atTop)
    {D : (n : ℕ) → Ω n → Fin (n + 1) → 𝒟}
    (hL2 : HasUniformCriterionConvergence P Θ_set
      (fun n ω θ ↦ l2EmpiricalRisk s (D n ω) θ) (populationL2Risk μ s))
    {B : (n : ℕ) → Ω n → ℝ} (hB_bdd : IsStochasticallyBounded P B)
    (hB_dom : ∀ n ω, ∀ θ ∈ Θ_set,
      ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), |s θ (D n ω i)| ^ 3 ≤ B n ω)
    {θ_hat : (n : ℕ) → Ω n → Θ}
    (hest : ∀ n ω, IsRobhytEstimator Θ_set (k n) s (D n ω) (θ_hat n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ dist (θ_hat n ω) θ₀}) atTop (𝓝 0) :=
  tendsto_robhytEstimator_of_assumptions hΘ hθ₀ hcont huniq
    (hasUniformRiskConvergence_of_uniformL2_and_cubicBound hk_pos hk_top hL2 hB_bdd hB_dom)
    hest hε

/-! ### 3. First-Principles Uniform WLLN and Proposition 1 for i.i.d. Data -/

private lemma integrable_pow_three_of_integrable_pow_four {𝒟 : Type*} [MeasurableSpace 𝒟]
    {μ : Measure 𝒟} [IsFiniteMeasure μ] {f : 𝒟 → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_nn : ∀ x, 0 ≤ f x) (hf4 : Integrable (fun x ↦ (f x) ^ 4) μ) :
    Integrable (fun x ↦ (f x) ^ 3) μ := by
  refine ((integrable_const (1 : ℝ)).add hf4).mono' (hf_meas.pow 3)
    (Eventually.of_forall fun x ↦ ?_)
  have hx : 0 ≤ f x := hf_nn x
  rw [Real.norm_of_nonneg (by positivity)]
  dsimp only [Pi.add_apply]
  by_cases h1 : f x ≤ 1
  · linarith [pow_le_pow_left₀ hx h1 3, (one_pow 3 : (1 : ℝ) ^ 3 = 1), pow_nonneg hx 4]
  · push Not at h1
    have hsq : 0 ≤ f x ^ 3 := by positivity
    nlinarith

/-- On a finite measure space, square-integrability of a nonnegative function implies
integrability. -/
theorem integrable_of_integrable_pow_two {𝒟 : Type*} [MeasurableSpace 𝒟]
    {μ : Measure 𝒟} [IsFiniteMeasure μ] {f : 𝒟 → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_nn : ∀ x, 0 ≤ f x) (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) :
    Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hf2).mono' hf_meas (Eventually.of_forall fun x ↦ ?_)
  have hx : 0 ≤ f x := hf_nn x
  rw [Real.norm_of_nonneg hx]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (f x - 1 / 2)]

/-- On a finite measure space, fourth-power integrability implies square-integrability. -/
theorem integrable_pow_two_of_integrable_pow_four {𝒟 : Type*} [MeasurableSpace 𝒟]
    {μ : Measure 𝒟} [IsFiniteMeasure μ] {f : 𝒟 → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf4 : Integrable (fun x ↦ (f x) ^ 4) μ) :
    Integrable (fun x ↦ (f x) ^ 2) μ :=
  integrable_of_integrable_pow_two (hf_meas.pow 2) (fun _ ↦ sq_nonneg _)
    (by simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using hf4)

private lemma empiricalMean_const_bound_isStochasticallyBounded {Ω 𝒟 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒟] {P : Measure Ω}
    {μ : Measure 𝒟} {X : ℕ → Ω → 𝒟}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, Measure.map (X i) P = μ)
    {M_env : 𝒟 → ℝ} (hM_meas : Measurable M_env) (hM_nn : ∀ x, 0 ≤ M_env x)
    (hM_int : Integrable M_env μ) :
    IsStochasticallyBounded (fun _ : ℕ ↦ P)
      (fun n ω ↦ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), M_env (X i ω)) := by
  rw [isStochasticallyBounded_iff]
  refine ⟨fun n ↦ measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin (n + 1)))
      fun i _ ↦ hM_meas.comp (hX_meas i)),
    fun n ω ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hM_nn (X i ω)),
    fun ε hε ↦ ?_⟩
  let I : ℝ := ∫ x, M_env x ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg hM_nn
  refine ⟨(I + 1) / ε, by positivity, Eventually.of_forall fun n ↦ ?_⟩
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmp (i : ℕ) : MeasurePreserving (X i) P μ := ⟨hX_meas i, hX_law i⟩
  have hterm_int (i : ℕ) : Integrable (fun ω ↦ M_env (X i ω)) P :=
    (hmp i).integrable_comp_of_integrable hM_int
  let S : Ω → ℝ := fun ω ↦ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), M_env (X i ω)
  have hS_int : Integrable S P :=
    (integrable_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun i _ ↦ hterm_int i).const_mul _
  have hint_eq : (∫ ω, S ω ∂P) = I := by
    dsimp [S]
    rw [integral_const_mul,
      integral_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun i _ ↦ hterm_int i]
    have hcomp (i : Fin (n + 1)) : (∫ ω, M_env (X i ω) ∂P) = I := by
      dsimp only [I]
      rw [← (hmp i).map_eq, integral_map (hX_meas i).aemeasurable hM_meas.aestronglyMeasurable]
    simp_rw [hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦
    mul_nonneg (by positivity : 0 ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
      (Finset.sum_nonneg fun i _ ↦ hM_nn (X i ω))
  have hmul := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hS_nn) hS_int ((I + 1) / ε)
  have hmarkov : P.real {ω | (I + 1) / ε ≤ S ω} ≤ I / ((I + 1) / ε) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hlt : I / ((I + 1) / ε) < ε := by
    rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity : 0 < I + 1)]; nlinarith
  exact hmarkov.trans_lt hlt

private lemma pointwise_empiricalMean_tendsto_measureReal_of_iid {Ω 𝒟 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒟] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure 𝒟} {X : ℕ → Ω → 𝒟}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, Measure.map (X i) P = μ)
    (hX_indep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {g : 𝒟 → ℝ} (hg_meas : Measurable g) (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ P.real {ω | c ≤
      |((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), g (X i ω) - ∫ x, g x ∂μ|})
      atTop (𝓝 0) := by
  have hg_memLp2 : MemLp g 2 μ :=
    (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mpr hg2
  have hmp (i : ℕ) : MeasurePreserving (X i) P μ := ⟨hX_meas i, hX_law i⟩
  have hterm_memLp2 (i : ℕ) : MemLp (fun ω ↦ g (X i ω)) 2 P :=
    hg_memLp2.comp_measurePreserving (hmp i)
  have hterm_int (i : ℕ) : Integrable (fun ω ↦ g (X i ω)) P :=
    (hterm_memLp2 i).integrable one_le_two
  have hexp_eq (i : ℕ) : (∫ ω, g (X i ω) ∂P) = ∫ x, g x ∂μ := by
    rw [← (hmp i).map_eq, integral_map (hX_meas i).aemeasurable hg_meas.aestronglyMeasurable]
  have hvar_eq (i : ℕ) : variance (fun ω ↦ g (X i ω)) P = variance g μ :=
    (hmp i).variance_fun_comp hg_meas.aemeasurable
  have hzero : Tendsto (fun n : ℕ ↦ variance g μ / (((n + 1 : ℕ) : ℝ) * c ^ 2)) atTop (𝓝 0) := by
    refine (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun n : ℕ ↦ (variance g μ / c ^ 2) / ((n : ℝ) + 1)) atTop (𝓝 0)).congr fun n ↦ ?_
    push_cast; rw [div_div, mul_comm (c ^ 2)]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hzero
  let S : Ω → ℝ := fun ω ↦ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), g (X i ω)
  have hS_memLp : MemLp S 2 P :=
    (memLp_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun i _ ↦ hterm_memLp2 i).const_mul _
  have hS_exp : (∫ ω, S ω ∂P) = ∫ x, g x ∂μ := by
    dsimp [S]
    rw [integral_const_mul,
      integral_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun i _ ↦ hterm_int i]
    simp_rw [hexp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    field_simp [hn_pos.ne']
  have hS_indep : Pairwise fun i j : Fin (n + 1) ↦
      IndepFun (fun ω ↦ g (X i ω)) (fun ω ↦ g (X j ω)) P := fun i j hij ↦
    (hX_indep (Fin.val_ne_of_ne hij)).comp hg_meas hg_meas
  have hS_var : variance S P = variance g μ / ((n + 1 : ℕ) : ℝ) := by
    dsimp [S]
    rw [variance_const_mul]
    have hsum_fn : (fun ω ↦ ∑ i : Fin (n + 1), g (X i ω)) =
        ∑ i : Fin (n + 1), fun ω ↦ g (X i ω) := by ext ω; simp
    rw [hsum_fn, IndepFun.variance_sum (s := (Finset.univ : Finset (Fin (n + 1))))
      (fun i _ ↦ hterm_memLp2 i) (fun i _ j _ hij ↦ hS_indep hij)]
    simp_rw [hvar_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    field_simp [hn_pos.ne']
  have hcheb := meas_ge_le_variance_div_sq hS_memLp hc
  rw [hS_exp, hS_var] at hcheb
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rw [← measureReal_def] at hto
  have hto' :
      P.real {ω | c ≤ |S ω - ∫ x, g x ∂μ|} ≤ variance g μ / ((n + 1 : ℕ) : ℝ) / c ^ 2 := by
    rwa [ENNReal.toReal_ofReal
      (div_nonneg (div_nonneg (variance_nonneg g μ) (by positivity)) (sq_nonneg c))] at hto
  simpa only [S, div_div] using hto'

/-- Pointwise `O_P(1/√n)` Chebyshev WLLN bound for `|l2EmpiricalRisk - populationL2Risk|`
for i.i.d. samples when `s θ` has finite fourth moment. -/
theorem tendsto_l2EmpiricalRisk_pointwise_of_iid {Θ 𝒟 Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒟] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure 𝒟} {X : ℕ → Ω → 𝒟}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, Measure.map (X i) P = μ)
    (hX_indep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {s : Θ → 𝒟 → ℝ} (θ : Θ) (hs_meas : Measurable (s θ))
    (hs4 : Integrable (fun x ↦ (s θ x) ^ 4) μ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ P.real {ω | c ≤
      |l2EmpiricalRisk s (fun i : Fin (n + 1) ↦ X i ω) θ - populationL2Risk μ s θ|})
      atTop (𝓝 0) := by
  have h2 : Integrable (fun x ↦ ((s θ x) ^ 2) ^ 2) μ := by
    simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using hs4
  simpa only [l2EmpiricalRisk_apply, populationL2Risk_apply] using
    pointwise_empiricalMean_tendsto_measureReal_of_iid hX_meas hX_law hX_indep
      (hs_meas.pow_const 2) h2 hc

/-- Uniform weak law of large numbers over a compact metric space `Θ` for i.i.d. empirical
averages of a Lipschitz-dominated family `φ : Θ → 𝒟 → ℝ`. -/
theorem uniform_empiricalMean_convergence_of_iid {Θ 𝒟 Ω : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Ω] [MeasurableSpace 𝒟]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure 𝒟} {X : ℕ → Ω → 𝒟}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, Measure.map (X i) P = μ)
    (hX_indep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {φ : Θ → 𝒟 → ℝ} (hφ_meas : ∀ θ, Measurable (φ θ))
    (hφ1 : ∀ θ, Integrable (φ θ) μ) (hφ2 : ∀ θ, Integrable (fun x ↦ (φ θ x) ^ 2) μ)
    {K_env : 𝒟 → ℝ} (hK_meas : Measurable K_env) (hK_nn : ∀ x, 0 ≤ K_env x)
    (hK_lip : ∀ θ θ' x, |φ θ x - φ θ' x| ≤ K_env x * dist θ θ')
    (hK1 : Integrable K_env μ) :
    HasUniformCriterionConvergence (fun _ : ℕ ↦ P) Set.univ
      (fun n ω θ ↦ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), φ θ (X i ω))
      (fun θ ↦ ∫ x, φ θ x ∂μ) := by
  rw [hasUniformCriterionConvergence_iff]
  have : TopologicalSpace.SeparableSpace Θ :=
    TopologicalSpace.isSeparable_univ_iff.mp isCompact_univ.isSeparable
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq Θ
  let avg : (n : ℕ) → Ω → Θ → ℝ := fun n ω θ ↦
    ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), φ θ (X i ω)
  let D_fn : (n : ℕ) → Ω → Θ → ℝ := fun n ω θ ↦ |avg n ω θ - ∫ x, φ θ x ∂μ|
  have hD_meas (θ : Θ) (n : ℕ) : Measurable (fun ω ↦ D_fn n ω θ) := by
    have hemp : Measurable (fun ω ↦ avg n ω θ) :=
      measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin (n + 1)))
        fun i _ ↦ (hφ_meas θ).comp (hX_meas i))
    exact continuous_abs.measurable.comp (hemp.sub measurable_const)
  let U : (n : ℕ) → Ω → ℝ := fun n ω ↦ ⨆ k : ℕ, D_fn n ω (u k)
  let I_K : ℝ := ∫ x, K_env x ∂μ
  have hI_K_nn : 0 ≤ I_K := integral_nonneg hK_nn
  let B_K : ℕ → Ω → ℝ := fun n ω ↦
    ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), K_env (X i ω) + I_K
  have hD_lip (n : ℕ) (ω : Ω) (θ θ' : Θ) : |D_fn n ω θ - D_fn n ω θ'| ≤ B_K n ω * dist θ θ' := by
    have htri : |D_fn n ω θ - D_fn n ω θ'| ≤
        |avg n ω θ - avg n ω θ'| + |(∫ x, φ θ x ∂μ) - ∫ x, φ θ' x ∂μ| :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans <| by
        have heq : (avg n ω θ - ∫ x, φ θ x ∂μ) - (avg n ω θ' - ∫ x, φ θ' x ∂μ) =
            (avg n ω θ - avg n ω θ') - ((∫ x, φ θ x ∂μ) - ∫ x, φ θ' x ∂μ) := by ring
        rw [heq]; exact abs_sub _ _
    have hemp_diff : |avg n ω θ - avg n ω θ'| ≤
        (((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), K_env (X i ω)) * dist θ θ' := by
      dsimp [avg]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ))]
      have hsum : |∑ i : Fin (n + 1), (φ θ (X i ω) - φ θ' (X i ω))| ≤
          (∑ i : Fin (n + 1), K_env (X i ω)) * dist θ θ' := by
        rw [Finset.sum_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hK_lip θ θ' _)
      nlinarith [show (0 : ℝ) ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) by positivity]
    have hpop_diff : |(∫ x, φ θ x ∂μ) - ∫ x, φ θ' x ∂μ| ≤ I_K * dist θ θ' := by
      rw [← integral_sub (hφ1 θ) (hφ1 θ')]
      have h2 : ∫ x, |φ θ x - φ θ' x| ∂μ ≤ ∫ x, dist θ θ' * K_env x ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hK1.const_mul (dist θ θ')) (Eventually.of_forall fun x ↦ by
            linarith [hK_lip θ θ' x, show dist θ θ' * K_env x = K_env x * dist θ θ' by ring])
      rw [integral_const_mul] at h2
      linarith [(abs_integral_le_integral_abs (μ := μ) (f := fun x ↦ φ θ x - φ θ' x)),
        show dist θ θ' * I_K = I_K * dist θ θ' by ring]
    dsimp [B_K]; linarith
  have hD_cont (n : ℕ) (ω : Ω) : Continuous (D_fn n ω) := by
    refine continuous_iff_continuousAt.mpr fun θ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    have hB_nn : 0 ≤ B_K n ω := add_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ hK_nn _)) hI_K_nn
    refine ⟨ε / (B_K n ω + 1), div_pos hε (by linarith), fun {θ'} hdist ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : |D_fn n ω θ' - D_fn n ω θ| ≤ (B_K n ω + 1) * dist θ' θ :=
      (hD_lip n ω θ' θ).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    have h2 : (B_K n ω + 1) * dist θ' θ < (B_K n ω + 1) * (ε / (B_K n ω + 1)) :=
      mul_lt_mul_of_pos_left hdist (by linarith)
    rw [mul_div_cancel₀ ε (by linarith : B_K n ω + 1 ≠ 0)] at h2
    exact h1.trans_lt h2
  have hD_bdd (n : ℕ) (ω : Ω) : BddAbove (Set.range (D_fn n ω)) := by
    simpa only [Set.image_univ] using (isCompact_univ.image (hD_cont n ω)).bddAbove
  have hU_bdd (n : ℕ) (ω : Ω) : BddAbove (Set.range fun k : ℕ ↦ D_fn n ω (u k)) :=
    (hD_bdd n ω).mono (Set.range_comp_subset_range u (D_fn n ω))
  refine ⟨U, fun n ↦ Measurable.iSup fun k ↦ hD_meas (u k) n, fun n ω θ _ ↦ ?_, fun c hc ↦ ?_⟩
  · by_contra! hlt
    obtain ⟨k, hk⟩ := hu_dense.exists_mem_open (isOpen_lt continuous_const (hD_cont n ω)) ⟨θ, hlt⟩
    exact not_lt_of_ge (le_ciSup (hU_bdd n ω) k) hk
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hB_K_bdd : IsStochasticallyBounded (fun _ : ℕ ↦ P) B_K := by
      have hbase := empiricalMean_const_bound_isStochasticallyBounded hX_meas hX_law
        hK_meas hK_nn hK1
      rw [isStochasticallyBounded_iff] at hbase ⊢
      refine ⟨fun n ↦ (hbase.1 n).add measurable_const,
        fun n ω ↦ add_nonneg (hbase.2.1 n ω) hI_K_nn, fun η hη ↦ ?_⟩
      obtain ⟨M₀, _, hev⟩ := hbase.2.2 η hη
      refine ⟨M₀ + I_K + 1, by positivity, ?_⟩
      filter_upwards [hev] with n hn
      refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hn
      simp only [Set.mem_ofPred_eq] at hω ⊢
      dsimp [B_K] at hω; linarith
    rw [isStochasticallyBounded_iff] at hB_K_bdd
    obtain ⟨M₀, hM₀_pos, hev_B⟩ := hB_K_bdd.2.2 (ε / 2) hε2
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      Metric.totallyBounded_iff.mp (isCompact_univ : IsCompact (Set.univ : Set Θ)).totallyBounded
        ((c / 2) / M₀) (by positivity)
    have hU_le_fin (n : ℕ) (ω : Ω) (hω_B : B_K n ω < M₀) :
        U n ω ≤ (⨆ θ ∈ t, D_fn n ω θ) + c / 2 := by
      refine ciSup_le fun k ↦ ?_
      have hmem : u k ∈ ⋃ y ∈ t, Metric.ball y ((c / 2) / M₀) := ht_cov (Set.mem_univ (u k))
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨y, hy_t, hy_ball⟩ := hmem
      have hdiff := hD_lip n ω (u k) y
      have h1 : B_K n ω * dist (u k) y ≤ M₀ * ((c / 2) / M₀) :=
        mul_le_mul hω_B.le hy_ball.le dist_nonneg hM₀_pos.le
      have hMδ : M₀ * ((c / 2) / M₀) = c / 2 := by field_simp [hM₀_pos.ne']
      have hy_le : D_fn n ω y ≤ ⨆ θ ∈ t, D_fn n ω θ := by
        have hbdd_in : BddAbove (Set.range fun θ : Θ ↦ ⨆ (_ : θ ∈ t), D_fn n ω θ) := by
          obtain ⟨C, hC⟩ := hD_bdd n ω
          refine ⟨max C 0, Set.forall_mem_range.mpr fun θ ↦ ?_⟩
          classical
          by_cases hθ : θ ∈ t
          · rw [ciSup_pos hθ]; exact (hC ⟨θ, rfl⟩).trans (le_max_left _ _)
          · rw [ciSup_neg hθ]; exact Real.sSup_empty.le.trans (le_max_right _ _)
        have h_sup : D_fn n ω y ≤ ⨆ (_ : y ∈ t), D_fn n ω y := by rw [ciSup_pos hy_t]
        exact h_sup.trans (le_ciSup hbdd_in y)
      linarith [(abs_le.mp hdiff).2]
    have ht_tend : Tendsto (fun n : ℕ ↦ ∑ θ ∈ ht_fin.toFinset, P.real {ω | c / 2 ≤ D_fn n ω θ})
        atTop (𝓝 0) := by
      classical
      induction ht_fin.toFinset using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        simpa only [zero_add] using (pointwise_empiricalMean_tendsto_measureReal_of_iid
          hX_meas hX_law hX_indep (hφ_meas a) (hφ2 a) (half_pos hc)).add ih
    have ht_ev : ∀ᶠ n in atTop,
        (∑ θ ∈ ht_fin.toFinset, P.real {ω | c / 2 ≤ D_fn n ω θ}) < ε / 2 := by
      filter_upwards [ht_tend.eventually (gt_mem_nhds hε2)] with n hn
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)] using hn
    filter_upwards [hev_B, ht_ev] with n hnB hnt
    have hsub : {ω : Ω | c ≤ U n ω} ⊆
        {ω | M₀ ≤ B_K n ω} ∪ ⋃ θ ∈ ht_fin.toFinset, {ω | c / 2 ≤ D_fn n ω θ} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hω ⊢
      by_cases hB : M₀ ≤ B_K n ω
      · exact Or.inl hB
      · push Not at hB
        right
        have hsup_ge : c / 2 ≤ ⨆ θ ∈ t, D_fn n ω θ := by linarith [hU_le_fin n ω hB]
        by_contra! hlt
        rcases Set.eq_empty_or_nonempty t with rfl | ht_ne
        · simp at hsup_ge; linarith [half_pos hc]
        · obtain ⟨θmax, hθmax_t, hθmax_isMax⟩ :=
            ht_fin.isCompact.exists_isMaxOn ht_ne (hD_cont n ω).continuousOn
          have hsup_le_max : (⨆ θ ∈ t, D_fn n ω θ) ≤ D_fn n ω θmax := by
            refine ciSup_le fun θ ↦ ?_
            classical
            by_cases hθ : θ ∈ t
            · rw [ciSup_pos hθ]; exact hθmax_isMax hθ
            · rw [ciSup_neg hθ, Real.sSup_empty]; exact abs_nonneg _
          exact not_lt_of_ge (hsup_ge.trans hsup_le_max)
            (hlt θmax ((ht_fin.mem_toFinset).mpr hθmax_t))
    have hreal : P.real {ω | c ≤ U n ω} < ε :=
      (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt
        ((add_le_add le_rfl (measureReal_biUnion_finset_le ht_fin.toFinset _)).trans_lt
          (by linarith [add_halves ε])))
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hreal

/-- Difference-of-squares Lipschitz bound: if `|a|, |b| ≤ M` and `|a - b| ≤ L * δ`, then
`|a^2 - b^2| ≤ 2 * M * L * δ`. -/
theorem abs_sq_sub_sq_le_of_lip {a b M L δ : ℝ}
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hab : |a - b| ≤ L * δ) :
    |a ^ 2 - b ^ 2| ≤ 2 * M * L * δ := by
  have hM0 : 0 ≤ M := (abs_nonneg a).trans ha
  have hsum : |a + b| ≤ 2 * M := (abs_add_le a b).trans (by linarith)
  calc
    |a ^ 2 - b ^ 2| = |(a + b) * (a - b)| := by ring_nf
    _ = |a + b| * |a - b| := abs_mul _ _
    _ ≤ (2 * M) * (L * δ) := mul_le_mul hsum hab (abs_nonneg _) (by positivity)
    _ = 2 * M * L * δ := by ring

private lemma uniformL2_convergence_of_iid {Θ 𝒟 Ω : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Ω] [MeasurableSpace 𝒟]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure 𝒟} [IsFiniteMeasure μ]
    {X : ℕ → Ω → 𝒟} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, Measure.map (X i) P = μ)
    (hX_indep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {s : Θ → 𝒟 → ℝ} (hs_meas : ∀ θ, Measurable (s θ))
    {M_env L_env : 𝒟 → ℝ}
    (hM_meas : Measurable M_env) (hM_nn : ∀ x, 0 ≤ M_env x)
    (hM_bound : ∀ θ x, |s θ x| ≤ M_env x) (hM4 : Integrable (fun x ↦ (M_env x) ^ 4) μ)
    (hL_meas : Measurable L_env) (hL_nn : ∀ x, 0 ≤ L_env x)
    (hL_lip : ∀ θ θ' x, |s θ x - s θ' x| ≤ L_env x * dist θ θ')
    (hL2 : Integrable (fun x ↦ (L_env x) ^ 2) μ) :
    HasUniformCriterionConvergence (fun _ : ℕ ↦ P) Set.univ
      (fun n ω θ ↦ l2EmpiricalRisk s (fun i : Fin (n + 1) ↦ X i ω) θ)
      (populationL2Risk μ s) := by
  have hM2 : Integrable (fun x ↦ (M_env x) ^ 2) μ :=
    integrable_pow_two_of_integrable_pow_four hM_meas.aestronglyMeasurable hM4
  have hML1 : Integrable (fun x ↦ M_env x * L_env x) μ :=
    (hM2.add hL2).mono' (hM_meas.mul hL_meas).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hM_nn x) (hL_nn x))]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (M_env x - L_env x)])
  have h1 (θ : Θ) : Integrable (fun x ↦ (s θ x) ^ 2) μ :=
    hM2.mono' ((hs_meas θ).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsq : |s θ x| ^ 2 = s θ x ^ 2 := sq_abs _
      nlinarith [abs_nonneg (s θ x), hM_bound θ x])
  have h2 (θ : Θ) : Integrable (fun x ↦ ((s θ x) ^ 2) ^ 2) μ :=
    hM4.mono' (((hs_meas θ).pow_const 2).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _),
          show ((s θ x) ^ 2) ^ 2 = |s θ x| ^ 4 by
            calc ((s θ x) ^ 2) ^ 2 = (|s θ x| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |s θ x| ^ 4 := by ring]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM_bound θ x) 4)
  rw [show populationL2Risk μ s = fun θ ↦ ∫ x, (s θ x) ^ 2 ∂μ from
    funext (populationL2Risk_def μ s)]
  simpa only [l2EmpiricalRisk_apply] using
    uniform_empiricalMean_convergence_of_iid hX_meas hX_law hX_indep
      (fun θ ↦ (hs_meas θ).pow_const 2) h1 h2
      (measurable_const.mul (hM_meas.mul hL_meas))
      (fun x ↦ mul_nonneg zero_le_two (mul_nonneg (hM_nn x) (hL_nn x)))
      (fun θ θ' x ↦
        (abs_sq_sub_sq_le_of_lip (hM_bound θ x) (hM_bound θ' x) (hL_lip θ θ' x)).trans_eq
          (by dsimp only [Pi.mul_apply]; ring))
      (hML1.const_mul 2)

/-- First-principles Proposition 1 for i.i.d. observations:
on a nonempty compact metric parameter space `Θ`, given i.i.d. samples `X : ℕ → Ω → 𝒟` with
common law `μ`, a score `s` dominated by an `L_4(μ)` envelope `M_env` with `L_2(μ)`-Lipschitz
modulus `L_env` in `θ`, continuous `populationL2Risk μ s` uniquely minimized at `θ₀`, and any
tuning sequence `k n > 0` with `k n → ∞`, every RobHyt M-estimator `θ_hat n` converges in
probability to `θ₀`. -/
theorem prop_consistency_of_iid {Θ 𝒟 Ω : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω] [MeasurableSpace 𝒟] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure 𝒟} [IsFiniteMeasure μ] {X : ℕ → Ω → 𝒟}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, Measure.map (X i) P = μ)
    (hX_indep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {s : Θ → 𝒟 → ℝ} (hs_meas : ∀ θ, Measurable (s θ))
    {M_env L_env : 𝒟 → ℝ}
    (hM_meas : Measurable M_env) (hM_nn : ∀ x, 0 ≤ M_env x)
    (hM_bound : ∀ θ x, |s θ x| ≤ M_env x) (hM4 : Integrable (fun x ↦ (M_env x) ^ 4) μ)
    (hL_meas : Measurable L_env) (hL_nn : ∀ x, 0 ≤ L_env x)
    (hL_lip : ∀ θ θ' x, |s θ x - s θ' x| ≤ L_env x * dist θ θ')
    (hL2 : Integrable (fun x ↦ (L_env x) ^ 2) μ)
    {θ₀ : Θ} (hcont : Continuous (populationL2Risk μ s))
    (huniq : ∀ θ : Θ, θ ≠ θ₀ → populationL2Risk μ s θ₀ < populationL2Risk μ s θ)
    {k : ℕ → ℝ} (hk_pos : ∀ n, 0 < k n) (hk_top : Tendsto k atTop atTop)
    {θ_hat : ℕ → Ω → Θ}
    (hest : ∀ n ω, IsRobhytEstimator Set.univ (k n) s (fun i : Fin (n + 1) ↦ X i ω) (θ_hat n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ dist (θ_hat n ω) θ₀}) atTop (𝓝 0) := by
  have hM3 : Integrable (fun x ↦ (M_env x) ^ 3) μ :=
    integrable_pow_three_of_integrable_pow_four hM_meas.aestronglyMeasurable hM_nn hM4
  have hL2_conv := uniformL2_convergence_of_iid hX_meas hX_law hX_indep hs_meas
    hM_meas hM_nn hM_bound hM4 hL_meas hL_nn hL_lip hL2
  have hB_bdd := empiricalMean_const_bound_isStochasticallyBounded hX_meas hX_law
    (hM_meas.pow_const 3) (fun x ↦ pow_nonneg (hM_nn x) 3) hM3
  have hB_dom : ∀ (n : ℕ) (ω : Ω), ∀ θ ∈ (Set.univ : Set Θ),
      ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), |s θ (X i ω)| ^ 3 ≤
        ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), (M_env (X i ω)) ^ 3 :=
    fun n ω θ _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hM_bound θ (X i ω)) 3)
      (by positivity)
  exact prop_consistency_of_uniformL2_and_cubicBound isCompact_univ (Set.mem_univ θ₀)
    hcont.continuousOn (fun θ _ hne ↦ huniq θ hne) hk_pos hk_top hL2_conv hB_bdd hB_dom hest hε

end Papers.arxiv_2108_08266
