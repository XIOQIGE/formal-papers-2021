module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin M. Smith and Margaret P. Chapman,
   "On Exponential Utility and Conditional Value-at-Risk as Risk-Averse Performance Criteria",
   arXiv:2108.01771 (v2, 2023), https://arxiv.org/abs/2108.01771.
   Original paper copyright (c) 2021 Kevin M. Smith and Margaret P. Chapman, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2108_01771.CVaRVerification
public import Papers.arxiv_2108_01771.ModelBenchmarks

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Risk-Averse Safe Sets, Monotonicity, and Uniform Risk-Neutral Convergence

This module formalizes Section VI (`main.tex` lines 683–709), Section II-C/D & III-B3
(`main.tex` lines 227–264, 405–418), and Supplementary Material Section 1.1 (`supp_material.tex`
lines 3–44) of Smith and Chapman (`arXiv:2108.01771`):

1. **EU-, CVaR-, and Risk-Neutral Safe Sets** (Section VI, `main.tex` lines 688–705):
   `\mathcal{E}_\theta^r := \{ x \in S : V_\theta^*(x) \le r \}`,
   `\mathcal{C}_\alpha^r := \{ x \in S : J_\alpha^*(x) \le r \}`, and
   `\mathcal{R}^r := \{ x \in S : \underline{b} + J'(x) \le r \}`, together with threshold
   monotonicity in `r`.
2. **Parameter Antitonicity and Safe-Set Contraction**:
   * Exponential utility `\theta \mapsto \rho_\theta(Z)` (via Jensen's inequality for `t ↦ t^p`,
     `p = \theta_2/\theta_1 \ge 1`), policy EU `\rho_{\theta, x}^\pi(Z)`, and optimal value
     `V_\theta^*(x)` are antitone on `(-\infty, 0)`, so more negative `\theta` contracts
     `\mathcal{E}_{\theta_2}^r \subseteq \mathcal{E}_{\theta_1}^r`.
   * Optimal CVaR `J_\alpha^*(x)` is antitone on `(0, 1]`, so smaller `\alpha` contracts
     `\mathcal{C}_{\alpha_1}^r \subseteq \mathcal{C}_{\alpha_2}^r`.
3. **Risk-Neutral DP Equivalence, `J_1^* = \underline{b} + J'`, and Safe-Set Inclusions**:
   defines the risk-neutral backward DP `riskNeutralDPFromEnd`, proves
   `cvarDPFromEnd M k x s = riskNeutralDPFromEnd M k x - s` for all `s \le 0`, identifies
   `J'(x) = cvarInnerValue M x 0` and `J_1^*(x) = \underline{b} + J'(x)` under `Assumption2`
   with continuous costs, deduces `\underline{b} + J'(x) \le J_\alpha^*(x)` and
   `\underline{b} + J'(x) \le V_\theta^*(x)`, and proves
   `\mathcal{C}_\alpha^r \subseteq \mathcal{R}^r`, `\mathcal{E}_\theta^r \subseteq \mathcal{R}^r`,
   and the Section III-B3 inner approximation `\{x \mid \underline{b} + \alpha^{-1} J'(x) \le r\}
   \subseteq \mathcal{C}_\alpha^r`.
4. **Uniform Risk-Neutral Convergence as `\theta \to 0^-` and `\alpha \to 1^-`** (Section VI,
   Fig. 12): proves explicit uniform error bounds
   `0 \le V_\theta^*(x) - (\underline{b} + J'(x)) \le (-\theta/4)\bar{a}^2 e^{(-\theta/2)\bar{a}}`
   and `0 \le J_\alpha^*(x) - (\underline{b} + J'(x)) \le ((1-\alpha)/\alpha)\bar{a}`, uniform
   convergence limits, safe-set sandwich inclusions, and uniform closeness
   `|V_\theta^*(x) - J_\alpha^*(x)| \to 0`.
5. **Soft-Constraint Benchmark Inclusions** (Section IV & VI): shows
   `\mathcal{C}_\alpha^0 \subseteq K_{\mathrm{storm}}` and `\mathcal{E}_\theta^0 \subseteq
   K_{\mathrm{storm}}` for `stormwaterCompactModel`, and
   `\mathcal{C}_\alpha^{-N/2} \subseteq K_{\mathrm{therm}}` and
   `\mathcal{E}_\theta^{-N/2} \subseteq K_{\mathrm{therm}}` for `thermostaticCompactModel`
   whenever `[20, 21] \subset (x_{\min}, x_{\max})`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2108_01771

/-! ## Section VI: Risk-Averse and Risk-Neutral Safe Sets -/

section SafeSets

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- Exponential-Utility-safe set `\mathcal{E}_\theta^r := \{ x \in S : V_\theta^*(x) \le r \}`
(Section VI, `main.tex` line 688). -/
def ControlSystemModel.euSafeSet (M : ControlSystemModel S A D) (θ r : ℝ) : Set S :=
  {x : S | M.optimalEUValue θ x ≤ r}

theorem ControlSystemModel.euSafeSet_def (M : ControlSystemModel S A D) (θ r : ℝ) :
    M.euSafeSet θ r = {x : S | M.optimalEUValue θ x ≤ r} := by rfl

theorem ControlSystemModel.mem_euSafeSet_iff (M : ControlSystemModel S A D) (θ r : ℝ) (x : S) :
    x ∈ M.euSafeSet θ r ↔ M.optimalEUValue θ x ≤ r := by rfl

/-- CVaR-safe set `\mathcal{C}_\alpha^r := \{ x \in S : J_\alpha^*(x) \le r \}`
(Section VI, `main.tex` line 689). -/
def ControlSystemModel.cvarSafeSet (M : ControlSystemModel S A D) (α r : ℝ) : Set S :=
  {x : S | M.optimalCVaRValue α x ≤ r}

theorem ControlSystemModel.cvarSafeSet_def (M : ControlSystemModel S A D) (α r : ℝ) :
    M.cvarSafeSet α r = {x : S | M.optimalCVaRValue α x ≤ r} := by rfl

theorem ControlSystemModel.mem_cvarSafeSet_iff (M : ControlSystemModel S A D) (α r : ℝ) (x : S) :
    x ∈ M.cvarSafeSet α r ↔ M.optimalCVaRValue α x ≤ r := by rfl

/-- Risk-neutral safe set `\mathcal{R}^r := \{ x \in S : \underline{b} + J'(x) \le r \}`. -/
def ControlSystemModel.riskNeutralSafeSet (M : ControlSystemModel S A D) (r : ℝ) : Set S :=
  {x : S | M.cumCostLowerBound + M.riskNeutralTranslatedValue x ≤ r}

theorem ControlSystemModel.riskNeutralSafeSet_def (M : ControlSystemModel S A D) (r : ℝ) :
    M.riskNeutralSafeSet r =
      {x : S | M.cumCostLowerBound + M.riskNeutralTranslatedValue x ≤ r} := by rfl

theorem ControlSystemModel.mem_riskNeutralSafeSet_iff (M : ControlSystemModel S A D)
    (r : ℝ) (x : S) :
    x ∈ M.riskNeutralSafeSet r ↔ M.cumCostLowerBound + M.riskNeutralTranslatedValue x ≤ r := by rfl

/-- Monotonicity of EU-safe sets in the risk threshold `r`:
`r_1 \le r_2 \implies \mathcal{E}_\theta^{r_1} \subseteq \mathcal{E}_\theta^{r_2}`. -/
theorem ControlSystemModel.euSafeSet_mono_threshold (M : ControlSystemModel S A D)
    (θ : ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    M.euSafeSet θ r₁ ⊆ M.euSafeSet θ r₂ := fun _ hx ↦ by
  rw [M.mem_euSafeSet_iff] at hx ⊢
  exact le_trans hx hr

/-- Monotonicity of CVaR-safe sets in the risk threshold `r`:
`r_1 \le r_2 \implies \mathcal{C}_\alpha^{r_1} \subseteq \mathcal{C}_\alpha^{r_2}`. -/
theorem ControlSystemModel.cvarSafeSet_mono_threshold (M : ControlSystemModel S A D)
    (α : ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    M.cvarSafeSet α r₁ ⊆ M.cvarSafeSet α r₂ := fun _ hx ↦ by
  rw [M.mem_cvarSafeSet_iff] at hx ⊢
  exact le_trans hx hr

/-- Monotonicity of risk-neutral safe sets in the threshold `r`:
`r_1 \le r_2 \implies \mathcal{R}^{r_1} \subseteq \mathcal{R}^{r_2}`. -/
theorem ControlSystemModel.riskNeutralSafeSet_mono_threshold (M : ControlSystemModel S A D)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    M.riskNeutralSafeSet r₁ ⊆ M.riskNeutralSafeSet r₂ := fun _ hx ↦ by
  rw [M.mem_riskNeutralSafeSet_iff] at hx ⊢
  exact le_trans hx hr

end SafeSets

/-! ## Parameter Antitonicity and Safe-Set Contraction -/

section Antitonicity

/-- For any bounded measurable cost `Z`, `\theta \mapsto \rho_\theta(Z)` is antitone on
`(-\infty, 0)`: making `\theta` more negative increases Exponential Utility. -/
theorem expUtility_antitoneOn_Iio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_bdd : ∃ C : ℝ, ∀ ω, |Z ω| ≤ C) :
    AntitoneOn (fun θ ↦ expUtility P θ Z) (Set.Iio 0) := by
  rcases hZ_bdd with ⟨C, hC⟩
  intro θ₂ hθ₂ θ₁ hθ₁ hle
  change θ₂ < 0 at hθ₂
  change θ₁ < 0 at hθ₁
  dsimp only
  let p : ℝ := θ₂ / θ₁
  have hp : 1 ≤ p := (one_le_div_of_neg hθ₁).mpr hle
  have hp_pos : 0 < p := div_pos_of_neg_of_neg hθ₂ hθ₁
  let Y : Ω → ℝ := fun ω ↦ Real.exp ((-θ₁ / 2) * Z ω)
  have hY_meas : Measurable Y :=
    Real.measurable_exp.comp (measurable_const.mul hZ_meas)
  have hY_nonneg : ∀ ω, 0 ≤ Y ω := fun ω ↦ (Real.exp_pos _).le
  have hY_low : ∀ ω, Real.exp ((-θ₁ / 2) * (-C)) ≤ Y ω := fun ω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hC ω)) (by linarith))
  have hY_high : ∀ ω, Y ω ≤ Real.exp ((-θ₁ / 2) * C) := fun ω ↦
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC ω)) (by linarith))
  have hY_int : Integrable Y P :=
    Integrable.of_mem_Icc (Real.exp ((-θ₁ / 2) * (-C))) (Real.exp ((-θ₁ / 2) * C))
      hY_meas.aemeasurable (Eventually.of_forall fun ω ↦ ⟨hY_low ω, hY_high ω⟩)
  have hYp_eq : (fun ω ↦ (Y ω) ^ p) = fun ω ↦ Real.exp ((-θ₂ / 2) * Z ω) := by
    ext ω
    dsimp only [Y]
    rw [← Real.exp_mul]
    congr 1
    have hθ₁_ne : θ₁ ≠ 0 := hθ₁.ne
    dsimp only [p]
    field_simp [hθ₁_ne]
  have hYp_low : ∀ ω, Real.exp ((-θ₂ / 2) * (-C)) ≤ (Y ω) ^ p := fun ω ↦ by
    rw [congrFun hYp_eq ω]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hC ω)) (by linarith))
  have hYp_high : ∀ ω, (Y ω) ^ p ≤ Real.exp ((-θ₂ / 2) * C) := fun ω ↦ by
    rw [congrFun hYp_eq ω]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC ω)) (by linarith))
  have hYp_int : Integrable (fun ω ↦ (Y ω) ^ p) P := by
    rw [hYp_eq]
    refine Integrable.of_mem_Icc (Real.exp ((-θ₂ / 2) * (-C))) (Real.exp ((-θ₂ / 2) * C))
      (Real.measurable_exp.comp (measurable_const.mul hZ_meas)).aemeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [← congrFun hYp_eq ω]
    exact ⟨hYp_low ω, hYp_high ω⟩
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := convexOn_rpow hp
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ici (0 : ℝ)) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (le_of_lt hp_pos)
  have hjensen := hconv.map_integral_le hcont isClosed_Ici (Eventually.of_forall hY_nonneg)
    hY_int hYp_int
  have hpos_int : 0 < ∫ ω, Y ω ∂P := by
    refine lt_of_lt_of_le (Real.exp_pos ((-θ₁ / 2) * (-C))) ?_
    calc Real.exp ((-θ₁ / 2) * (-C))
        = ∫ _ω, Real.exp ((-θ₁ / 2) * (-C)) ∂P := by simp
      _ ≤ ∫ ω, Y ω ∂P := integral_mono (integrable_const _) hY_int hY_low
  have hlog : Real.log ((∫ ω, Y ω ∂P) ^ p) ≤ Real.log (∫ ω, (Y ω) ^ p ∂P) :=
    Real.log_le_log (Real.rpow_pos_of_pos hpos_int p) hjensen
  rw [Real.log_rpow hpos_int] at hlog
  have hYp_int_eq : (∫ ω, (Y ω) ^ p ∂P) = ∫ ω, Real.exp ((-θ₂ / 2) * Z ω) ∂P := by
    rw [hYp_eq]
  rw [expUtility_apply, expUtility_apply, ← hYp_int_eq]
  have hneg2 : 0 ≤ -2 / θ₂ := div_nonneg_of_nonpos (by norm_num) hθ₂.le
  have hmul := mul_le_mul_of_nonneg_left hlog hneg2
  have hcoeff : (-2 / θ₂) * p = -2 / θ₁ := by
    dsimp only [p]
    have hθ₁_ne : θ₁ ≠ 0 := hθ₁.ne
    have hθ₂_ne : θ₂ ≠ 0 := hθ₂.ne
    field_simp [hθ₁_ne, hθ₂_ne]
  rw [← mul_assoc, hcoeff] at hmul
  exact hmul

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- For any bounded-cost `ControlSystemModel` and measurable policy `\pi \in \Pi'`,
`\theta \mapsto \rho_{\theta, x}^\pi(Z)` is antitone on `(-\infty, 0)`. -/
theorem ControlSystemModel.policyEU_antitoneOn (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    AntitoneOn (fun θ ↦ M.policyEU θ π x) (Set.Iio 0) := by
  intro θ₂ hθ₂ θ₁ hθ₁ hle
  change θ₂ < 0 at hθ₂
  change θ₁ < 0 at hθ₁
  dsimp only
  rw [← expUtility_markovTrajMeasure_eq_policyEU M hθ₁ hM hπ x,
    ← expUtility_markovTrajMeasure_eq_policyEU M hθ₂ hM hπ x]
  refine expUtility_antitoneOn_Iio M.measurable_cumulativeCost ?_ hθ₂ hθ₁ hle
  let C : ℝ := max (abs M.cumCostLowerBound) (abs (((M.horizon : ℝ) + 1) * dBar))
  refine ⟨C, fun ω ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [M.cumCostLowerBound_le_cumulativeCost ω, neg_abs_le M.cumCostLowerBound,
      le_max_left (abs M.cumCostLowerBound) (abs (((M.horizon : ℝ) + 1) * dBar))]
  · linarith [M.cumulativeCost_le hM ω, le_abs_self (((M.horizon : ℝ) + 1) * dBar),
      le_max_right (abs M.cumCostLowerBound) (abs (((M.horizon : ℝ) + 1) * dBar))]

/-- Optimal Exponential Utility `\theta \mapsto V_\theta^*(x)` is antitone on `(-\infty, 0)`:
stronger risk aversion (`\theta_2 \le \theta_1 < 0`) increases `V_\theta^*(x)`. -/
theorem ControlSystemModel.optimalEUValue_antitoneOn (M : ControlSystemModel S A D) [Nonempty A]
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) (x : S) :
    AntitoneOn (fun θ ↦ M.optimalEUValue θ x) (Set.Iio 0) := by
  intro θ₂ hθ₂ θ₁ hθ₁ hle
  change θ₂ < 0 at hθ₂
  change θ₁ < 0 at hθ₁
  dsimp only
  rw [M.optimalEUValue_def, M.optimalEUValue_def]
  refine le_ciInf fun p ↦ ?_
  have h_bdd : BddBelow (Set.range fun q :
      {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π} ↦
      M.policyEU θ₁ q.1 x) := by
    refine ⟨M.cumCostLowerBound, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact M.cumCostLowerBound_le_policyEU hθ₁ hM q.2 x
  exact (ciInf_le h_bdd p).trans (M.policyEU_antitoneOn hM p.2 x hθ₂ hθ₁ hle)

/-- EU-safe-set contraction (`main.tex` Section VI, line 693):
`\theta_2 \le \theta_1 < 0 \implies \mathcal{E}_{\theta_2}^r \subseteq \mathcal{E}_{\theta_1}^r`. -/
theorem ControlSystemModel.euSafeSet_mono_theta (M : ControlSystemModel S A D) [Nonempty A]
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    {θ₁ θ₂ : ℝ} (hθ : θ₂ ≤ θ₁) (hθ₁ : θ₁ < 0) (r : ℝ) :
    M.euSafeSet θ₂ r ⊆ M.euSafeSet θ₁ r := fun x hx ↦
  le_trans (M.optimalEUValue_antitoneOn hM x (lt_of_le_of_lt hθ hθ₁) hθ₁ hθ) hx

/-- Policy CVaR `\alpha \mapsto \mathrm{CVaR}_{\alpha, (x, s_0)}^\pi(Z)` is antitone on `(0, 1]`. -/
theorem ControlSystemModel.policyCVaRAt_antitoneOn (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) (s₀ : ℝ) :
    AntitoneOn (fun α ↦ M.policyCVaRAt α π hπ x s₀) (Set.Ioc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  have hint : Integrable M.augCumulativeCost (augTrajMeasure M π hπ x s₀) := by
    refine Integrable.of_mem_Icc M.cumCostLowerBound (((M.horizon : ℝ) + 1) * dBar)
      M.measurable_augCumulativeCost.aemeasurable (Eventually.of_forall fun ω ↦ ?_)
    exact M.augCumulativeCost_bounds hM ω
  exact paperCVaR_antitoneOn hint hα₁ hα₂ hle

/-- Optimal CVaR value `\alpha \mapsto J_\alpha^*(x)` is antitone on `(0, 1]` (`main.tex` lines
257–263, Section VI line 693): smaller `\alpha` yields larger `J_\alpha^*(x)`. -/
theorem ControlSystemModel.optimalCVaRValue_antitoneOn (M : ControlSystemModel S A D) [Nonempty A]
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) (x : S) :
    AntitoneOn (fun α ↦ M.optimalCVaRValue α x) (Set.Ioc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  dsimp only
  rw [M.optimalCVaRValue_def, M.optimalCVaRValue_def]
  refine le_ciInf fun p ↦ ?_
  have h_bdd : BddBelow (Set.range fun q :
      {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π} ↦
      M.policyCVaR α₂ q.1 q.2 x) := by
    refine ⟨M.cumCostLowerBound, ?_⟩
    rintro _ ⟨q, rfl⟩
    dsimp only
    rw [M.policyCVaR_def]
    exact M.cumCostLowerBound_le_policyCVaRAt hα₂ hM q.1 q.2 x 0
  refine (ciInf_le h_bdd p).trans ?_
  rw [M.policyCVaR_def, M.policyCVaR_def]
  exact M.policyCVaRAt_antitoneOn hM p.1 p.2 x 0 hα₁ hα₂ hle

/-- CVaR-safe-set contraction (`main.tex` Section VI, Fig. 12, line 693):
`0 < \alpha_1 \le \alpha_2 \le 1 \implies \mathcal{C}_{\alpha_1}^r \subseteq
\mathcal{C}_{\alpha_2}^r`. -/
theorem ControlSystemModel.cvarSafeSet_mono_alpha (M : ControlSystemModel S A D) [Nonempty A]
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc 0 1) (hα₂ : α₂ ∈ Set.Ioc 0 1) (hle : α₁ ≤ α₂) (r : ℝ) :
    M.cvarSafeSet α₁ r ⊆ M.cvarSafeSet α₂ r := fun x hx ↦
  le_trans (M.optimalCVaRValue_antitoneOn hM x hα₁ hα₂ hle) hx

end Antitonicity

/-! ## Risk-Neutral DP Equivalence, `J_1^* = b + J'`, and Safe-Set Inclusions -/

section RiskNeutralComparison

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- Backward dynamic programming recursion on `S` for the risk-neutral translated objective
`J'(x) = \inf_{\mu \in \Pi'} E_x^\mu(Z')`. -/
noncomputable def ControlSystemModel.riskNeutralDPFromEnd (M : ControlSystemModel S A D) :
    ℕ → S → ℝ
  | 0, x => M.translatedTerminalCost x
  | k + 1, x =>
    ⨅ u : A, (M.translatedStageCost x u +
      ∫ w, M.riskNeutralDPFromEnd k (M.dynamics x u w) ∂(M.disturbanceKernel (x, u)))

@[simp, grind =]
theorem ControlSystemModel.riskNeutralDPFromEnd_zero (M : ControlSystemModel S A D) (x : S) :
    M.riskNeutralDPFromEnd 0 x = M.translatedTerminalCost x := by rfl

@[simp, grind =]
theorem ControlSystemModel.riskNeutralDPFromEnd_succ (M : ControlSystemModel S A D)
    (k : ℕ) (x : S) :
    M.riskNeutralDPFromEnd (k + 1) x =
      ⨅ u : A, (M.translatedStageCost x u +
        ∫ w, M.riskNeutralDPFromEnd k (M.dynamics x u w) ∂(M.disturbanceKernel (x, u))) := by rfl

private lemma ControlSystemModel.riskNeutralDPFromEnd_nonneg (M : ControlSystemModel S A D)
    [Nonempty A] :
    ∀ (k : ℕ) (x : S), 0 ≤ M.riskNeutralDPFromEnd k x
  | 0, x => M.translatedTerminalCost_nonneg x
  | k + 1, x => by
    rw [M.riskNeutralDPFromEnd_succ]
    exact Real.iInf_nonneg fun u ↦ add_nonneg (M.translatedStageCost_nonneg x u)
      (integral_nonneg fun w ↦ M.riskNeutralDPFromEnd_nonneg k (M.dynamics x u w))

private lemma riskNeutralDPFromEnd_meas_and_le_of_eq
    (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [TopologicalSpace.PseudoMetrizableSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost)
    (k : ℕ) (h_eq : ∀ y : S, M.riskNeutralDPFromEnd k y = M.cvarDPFromEnd k y 0) :
    Measurable (fun y : S ↦ M.riskNeutralDPFromEnd k y) ∧
      ∀ y : S, M.riskNeutralDPFromEnd k y ≤ (dBar - M.costLowerBound) * ((k : ℝ) + 1) := by
  have hContBdd := cvarDPFromEnd_continuous_and_bounds M hAssump hc_cont hcN_cont k
  have hRN_eq : (fun y : S ↦ M.riskNeutralDPFromEnd k y) = fun y : S ↦ M.cvarDPFromEnd k y 0 :=
    funext h_eq
  refine ⟨?_, ?_⟩
  · rw [hRN_eq]
    exact (hContBdd.1.comp (continuous_id.prodMk continuous_const)).measurable
  · intro y
    let _ : Nonempty S := ⟨y⟩
    have hcd := M.costLowerBound_le_of_hasUpperCostBound hAssump.hasUpperCostBound
    have hnn : 0 ≤ ((k : ℝ) + 1) * (dBar - M.costLowerBound) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hcd)
    have hb := (hContBdd.2 y 0).2
    rw [sub_zero, max_eq_left hnn] at hb
    rw [h_eq y]
    linarith

private lemma cvarDPFromEnd_eq_riskNeutralDPFromEnd_sub
    (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [TopologicalSpace.PseudoMetrizableSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost) :
    ∀ (k : ℕ) (x : S) {s : ℝ}, s ≤ 0 →
      M.cvarDPFromEnd k x s = M.riskNeutralDPFromEnd k x - s
  | 0, x, s, hs => by
    rw [M.cvarDPFromEnd_zero, M.riskNeutralDPFromEnd_zero]
    exact max_eq_left (sub_nonneg.mpr (le_trans hs (M.translatedTerminalCost_nonneg x)))
  | k + 1, x, s, hs => by
    have hIH := cvarDPFromEnd_eq_riskNeutralDPFromEnd_sub M hAssump hc_cont hcN_cont k
    have ⟨hRN_meas, hRN_le⟩ :=
      riskNeutralDPFromEnd_meas_and_le_of_eq M hAssump hc_cont hcN_cont k fun y ↦ by
        rw [hIH y le_rfl, sub_zero]
    have hStepEq : ∀ u : A,
        M.cvarStepOp (M.cvarDPFromEnd k) x s u =
          (M.translatedStageCost x u +
            ∫ w, M.riskNeutralDPFromEnd k (M.dynamics x u w)
              ∂(M.disturbanceKernel (x, u))) - s := by
      intro u
      rw [M.cvarStepOp_def]
      have hs' : s - M.translatedStageCost x u ≤ 0 :=
        sub_nonpos.mpr (le_trans hs (M.translatedStageCost_nonneg x u))
      have hint_rn : Integrable (fun w : D ↦ M.riskNeutralDPFromEnd k (M.dynamics x u w))
          (M.disturbanceKernel (x, u)) := by
        refine Integrable.of_mem_Icc 0 ((dBar - M.costLowerBound) * ((k : ℝ) + 1))
          (hRN_meas.comp (M.measurable_dynamics_right x u)).aemeasurable
          (Eventually.of_forall fun w ↦ ⟨M.riskNeutralDPFromEnd_nonneg k _, hRN_le _⟩)
      have h_integrand :
          (fun w : D ↦ M.cvarDPFromEnd k (M.dynamics x u w) (s - M.translatedStageCost x u)) =
            fun w : D ↦ M.riskNeutralDPFromEnd k (M.dynamics x u w) -
              (s - M.translatedStageCost x u) := by
        ext w
        exact hIH (M.dynamics x u w) hs'
      rw [h_integrand, integral_sub hint_rn (integrable_const _), integral_const,
        probReal_univ, one_smul]
      ring
    rw [M.cvarDPFromEnd_succ, M.riskNeutralDPFromEnd_succ]
    simp_rw [hStepEq]
    have h_bdd : BddBelow (Set.range fun u : A ↦ M.translatedStageCost x u +
        ∫ w, M.riskNeutralDPFromEnd k (M.dynamics x u w) ∂(M.disturbanceKernel (x, u))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact add_nonneg (M.translatedStageCost_nonneg x u)
        (integral_nonneg fun w ↦ M.riskNeutralDPFromEnd_nonneg k (M.dynamics x u w))
    have h_bdd_sub : BddBelow (Set.range fun u : A ↦ (M.translatedStageCost x u +
        ∫ w, M.riskNeutralDPFromEnd k (M.dynamics x u w) ∂(M.disturbanceKernel (x, u))) - s) := by
      refine ⟨-s, ?_⟩
      rintro _ ⟨u, rfl⟩
      have h_int_nn : 0 ≤ ∫ w, M.riskNeutralDPFromEnd k (M.dynamics x u w)
          ∂(M.disturbanceKernel (x, u)) :=
        integral_nonneg fun w ↦ M.riskNeutralDPFromEnd_nonneg k (M.dynamics x u w)
      linarith [M.translatedStageCost_nonneg x u]
    refine le_antisymm ?_ ?_
    · rw [le_sub_iff_add_le]
      refine le_ciInf fun u ↦ ?_
      rw [← le_sub_iff_add_le]
      exact ciInf_le h_bdd_sub u
    · refine le_ciInf fun u ↦ ?_
      rw [sub_le_iff_le_add, sub_add_cancel]
      exact ciInf_le h_bdd u

private lemma riskNeutralDPFromEnd_le_policyTranslatedFromEnd
    (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [TopologicalSpace.PseudoMetrizableSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) :
    ∀ {k : ℕ}, k ≤ M.horizon → ∀ (x : S),
      M.riskNeutralDPFromEnd k x ≤ M.policyTranslatedFromEnd π k x
  | 0, _, x => by
    rw [M.riskNeutralDPFromEnd_zero, M.policyTranslatedFromEnd_zero]
  | k + 1, hk, x => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    have hIH := riskNeutralDPFromEnd_le_policyTranslatedFromEnd M hAssump hc_cont hcN_cont hπ hk_le
    have ⟨hRN_meas, hRN_le⟩ :=
      riskNeutralDPFromEnd_meas_and_le_of_eq M hAssump hc_cont hcN_cont k fun y ↦ by
        rw [cvarDPFromEnd_eq_riskNeutralDPFromEnd_sub M hAssump hc_cont hcN_cont k y le_rfl,
          sub_zero]
    let u := π (M.horizon - (k + 1)) x
    have hint_rn : Integrable (fun w : D ↦ M.riskNeutralDPFromEnd k (M.dynamics x u w))
        (M.disturbanceKernel (x, u)) :=
      Integrable.of_mem_Icc 0 ((dBar - M.costLowerBound) * ((k : ℝ) + 1))
        (hRN_meas.comp (M.measurable_dynamics_right x u)).aemeasurable
        (Eventually.of_forall fun w ↦ ⟨M.riskNeutralDPFromEnd_nonneg k _, hRN_le _⟩)
    have hint_pi : Integrable (fun w : D ↦ M.policyTranslatedFromEnd π k (M.dynamics x u w))
        (M.disturbanceKernel (x, u)) := by
      refine Integrable.of_mem_Icc 0 ((dBar - M.costLowerBound) * ((k : ℝ) + 1))
        ((M.measurable_policyTranslatedFromEnd hπ hk_le).comp
          (M.measurable_dynamics_right x u)).aemeasurable
        (Eventually.of_forall fun w ↦ ⟨M.policyTranslatedFromEnd_nonneg π k _,
          M.policyTranslatedFromEnd_le hAssump.hasUpperCostBound hπ hk_le _⟩)
    have h_bdd : BddBelow (Set.range fun v : A ↦ M.translatedStageCost x v +
        ∫ w, M.riskNeutralDPFromEnd k (M.dynamics x v w) ∂(M.disturbanceKernel (x, v))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact add_nonneg (M.translatedStageCost_nonneg x v)
        (integral_nonneg fun w ↦ M.riskNeutralDPFromEnd_nonneg k (M.dynamics x v w))
    rw [M.riskNeutralDPFromEnd_succ, M.policyTranslatedFromEnd_succ]
    refine (ciInf_le h_bdd u).trans ?_
    exact add_le_add_right (integral_mono hint_rn hint_pi fun w ↦ hIH (M.dynamics x u w)) _

private lemma policyTranslatedFromEnd_eq_riskNeutralDPFromEnd_of_selector
    (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [TopologicalSpace.PseudoMetrizableSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost)
    (κ : ℕ → S × ℝ → A)
    (hsel : ∀ t < M.horizon, ∀ x : S, ∀ s : ℝ,
      M.cvarDPValue t x s = M.cvarDPActionValue t x s (κ t (x, s))) :
    ∀ {k : ℕ}, k ≤ M.horizon → ∀ (x : S),
      M.policyTranslatedFromEnd (fun t y ↦ κ t (y, 0)) k x = M.riskNeutralDPFromEnd k x
  | 0, _, x => by
    rw [M.policyTranslatedFromEnd_zero, M.riskNeutralDPFromEnd_zero]
  | k + 1, hk, x => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    have hIH := policyTranslatedFromEnd_eq_riskNeutralDPFromEnd_of_selector M hAssump hc_cont
      hcN_cont κ hsel hk_le
    have ⟨hRN_meas, hRN_le⟩ :=
      riskNeutralDPFromEnd_meas_and_le_of_eq M hAssump hc_cont hcN_cont k fun y ↦ by
        rw [cvarDPFromEnd_eq_riskNeutralDPFromEnd_sub M hAssump hc_cont hcN_cont k y le_rfl,
          sub_zero]
    let t := M.horizon - (k + 1)
    have ht : t < M.horizon := by omega
    have ht_succ : M.horizon - (t + 1) = k := by omega
    have hval_eq : M.cvarDPValue (t + 1) = M.cvarDPFromEnd k := by
      ext y r
      rw [M.cvarDPValue_def, ht_succ]
    have hsel_t := hsel t ht x 0
    rw [M.cvarDPValue_def, M.cvarDPActionValue_def, hval_eq,
      (by omega : M.horizon - t = k + 1), M.cvarStepOp_def] at hsel_t
    rw [cvarDPFromEnd_eq_riskNeutralDPFromEnd_sub M hAssump hc_cont hcN_cont (k + 1) x le_rfl,
      sub_zero] at hsel_t
    have h_int_eq : (∫ w, M.cvarDPFromEnd k (M.dynamics x (κ t (x, 0)) w)
        (0 - M.translatedStageCost x (κ t (x, 0))) ∂(M.disturbanceKernel (x, κ t (x, 0)))) =
        M.translatedStageCost x (κ t (x, 0)) +
          ∫ w, M.riskNeutralDPFromEnd k (M.dynamics x (κ t (x, 0)) w)
            ∂(M.disturbanceKernel (x, κ t (x, 0))) := by
      have hsub : (fun w : D ↦ M.cvarDPFromEnd k (M.dynamics x (κ t (x, 0)) w)
            (0 - M.translatedStageCost x (κ t (x, 0)))) =
          fun w : D ↦ M.riskNeutralDPFromEnd k (M.dynamics x (κ t (x, 0)) w) +
            M.translatedStageCost x (κ t (x, 0)) := by
        ext w
        rw [cvarDPFromEnd_eq_riskNeutralDPFromEnd_sub M hAssump hc_cont hcN_cont k _
          (by linarith [M.translatedStageCost_nonneg x (κ t (x, 0))])]
        ring
      have hint_rn : Integrable
          (fun w : D ↦ M.riskNeutralDPFromEnd k (M.dynamics x (κ t (x, 0)) w))
          (M.disturbanceKernel (x, κ t (x, 0))) :=
        Integrable.of_mem_Icc 0 ((dBar - M.costLowerBound) * ((k : ℝ) + 1))
          (hRN_meas.comp (M.measurable_dynamics_right x (κ t (x, 0)))).aemeasurable
          (Eventually.of_forall fun w ↦ ⟨M.riskNeutralDPFromEnd_nonneg k _, hRN_le _⟩)
      rw [hsub, integral_add hint_rn (integrable_const _), integral_const, probReal_univ, one_smul,
        add_comm]
    rw [M.policyTranslatedFromEnd_succ]
    change M.translatedStageCost x (κ t (x, 0)) +
        ∫ w, M.policyTranslatedFromEnd (fun t y ↦ κ t (y, 0)) k (M.dynamics x (κ t (x, 0)) w)
          ∂(M.disturbanceKernel (x, κ t (x, 0))) = M.riskNeutralDPFromEnd (k + 1) x
    simp_rw [hIH _]
    rw [← h_int_eq, ← hsel_t]

/-- Under `Assumption2` and continuous `c, c_N`, the risk-neutral optimal translated value
`J'(x)` coincides with `cvarDPFromEnd M M.horizon x 0`, `riskNeutralDPFromEnd M M.horizon x`, and
the CVaR inner optimization value `J^*(x, 0) = \inf_{\pi \in \Pi} E_{x,0}^\pi(Z')`, and is
attained by the deterministic Markov selector `\mu_t^{\mathrm{RN}}(x) := \kappa_t(x, 0)`. -/
theorem ControlSystemModel.riskNeutralTranslatedValue_eq_cvarInnerValue_zero
    (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost) (x : S) :
    M.riskNeutralTranslatedValue x = M.riskNeutralDPFromEnd M.horizon x ∧
      M.riskNeutralTranslatedValue x = M.cvarInnerValue x 0 ∧
      ∃ (μ : MarkovPolicy S A), IsMeasurableMarkovPolicy M.horizon μ ∧
        ∀ y : S, M.riskNeutralTranslatedValue y = M.policyTranslatedExpectation μ y := by
  obtain ⟨_, κ, hκ, hsel, hthm⟩ := cvarTheorem1 M hAssump hc_cont hcN_cont
  let μ : MarkovPolicy S A := fun t y ↦ κ t (y, 0)
  have hμ : IsMeasurableMarkovPolicy M.horizon μ := fun t _ ↦
    (hκ t).comp (measurable_id.prodMk measurable_const)
  have h_eq_dp : ∀ y : S, M.riskNeutralTranslatedValue y = M.riskNeutralDPFromEnd M.horizon y := by
    intro y
    refine le_antisymm ?_ ?_
    · rw [← policyTranslatedFromEnd_eq_riskNeutralDPFromEnd_of_selector M hAssump hc_cont
        hcN_cont κ hsel le_rfl y]
      rw [← M.policyTranslatedExpectation_def μ y]
      exact M.riskNeutralTranslatedValue_le_policyTranslatedExpectation hμ y
    · rw [M.riskNeutralTranslatedValue_def]
      refine le_ciInf fun p ↦ ?_
      rw [M.policyTranslatedExpectation_def]
      exact riskNeutralDPFromEnd_le_policyTranslatedFromEnd M hAssump hc_cont hcN_cont p.2 le_rfl y
  have h_eq_inner : M.riskNeutralDPFromEnd M.horizon x = M.cvarInnerValue x 0 := by
    have hc1 := (hthm x 0).1
    rw [M.cvarDPValue_def, Nat.sub_zero] at hc1
    have h0 := cvarDPFromEnd_eq_riskNeutralDPFromEnd_sub M hAssump hc_cont hcN_cont M.horizon x
      le_rfl
    rw [sub_zero] at h0
    rw [← h0, hc1]
  refine ⟨h_eq_dp x, (h_eq_dp x).trans h_eq_inner, μ, hμ, fun y ↦ ?_⟩
  rw [h_eq_dp y, M.policyTranslatedExpectation_def]
  exact (policyTranslatedFromEnd_eq_riskNeutralDPFromEnd_of_selector M hAssump hc_cont hcN_cont
    κ hsel le_rfl y).symm

/-- Exact `\alpha = 1` identity (`main.tex` line 260 & Section III-B3): under `Assumption2` and
continuous `c, c_N`, `J_1^*(x) = \underline{b} + J'(x)`. -/
theorem ControlSystemModel.optimalCVaRValue_one_eq
    (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost) (x : S) :
    M.optimalCVaRValue 1 x = M.cumCostLowerBound + M.riskNeutralTranslatedValue x := by
  have hM := hAssump.hasUpperCostBound
  have h1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have h_upper : M.optimalCVaRValue 1 x ≤ M.cumCostLowerBound + M.riskNeutralTranslatedValue x := by
    simpa only [inv_one, one_mul] using M.optimalCVaRValue_le_riskNeutral h1 hM x
  have h_lower : M.cumCostLowerBound + M.riskNeutralTranslatedValue x ≤ M.optimalCVaRValue 1 x := by
    have hW : M.riskNeutralTranslatedValue x ≤ M.translatedOptimalCVaRValue 1 x := by
      rw [(M.riskNeutralTranslatedValue_eq_cvarInnerValue_zero hAssump hc_cont hcN_cont x).2.1,
        M.cvarInnerValue_def, M.cvarInnerValueAt_def, M.translatedOptimalCVaRValue_def]
      refine le_ciInf fun p ↦ ?_
      have h_bdd : BddBelow (Set.range fun q :
          {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π} ↦
          ∫ ω, max (M.augTranslatedCumulativeCost ω - 0) 0 ∂(augTrajMeasure M q.1 q.2 x 0)) :=
        ⟨0, by rintro _ ⟨q, rfl⟩; exact integral_nonneg fun _ ↦ le_max_right _ _⟩
      have hint_Z' : Integrable M.augTranslatedCumulativeCost (augTrajMeasure M p.1 p.2 x 0) :=
        Integrable.of_mem_Icc 0 (M.cumCostSpan dBar)
          M.measurable_augTranslatedCumulativeCost.aemeasurable
          (Eventually.of_forall fun ω ↦ M.augTranslatedCumulativeCost_bounds hM ω)
      have h_nonneg : (fun ω ↦ max (M.augTranslatedCumulativeCost ω - 0) 0) =
          M.augTranslatedCumulativeCost := by
        ext ω
        rw [sub_zero, max_eq_left (M.augTranslatedCumulativeCost_nonneg ω)]
      have hcvar1 : M.policyTranslatedCVaR 1 p.1 p.2 x =
          ∫ ω, max (M.augTranslatedCumulativeCost ω - 0) 0 ∂(augTrajMeasure M p.1 p.2 x 0) := by
        rw [M.policyTranslatedCVaR_def, M.policyTranslatedCVaRAt_def, paperCVaR_one hint_Z',
          h_nonneg]
      rw [hcvar1]
      exact ciInf_le h_bdd p
    have hsub := M.translatedOptimalCVaRValue_eq_sub h1 hM x
    linarith
  exact le_antisymm h_upper h_lower

/-- Under `Assumption2` and continuous `c, c_N`, CVaR optimization dominates risk-neutral
expectation for every `\alpha \in (0, 1]`: `\underline{b} + J'(x) \le J_\alpha^*(x)`. -/
theorem ControlSystemModel.riskNeutralTranslatedValue_add_le_optimalCVaRValue
    (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (x : S) :
    M.cumCostLowerBound + M.riskNeutralTranslatedValue x ≤ M.optimalCVaRValue α x := by
  rw [← M.optimalCVaRValue_one_eq hAssump hc_cont hcN_cont x]
  exact M.optimalCVaRValue_antitoneOn hAssump.hasUpperCostBound x hα ⟨zero_lt_one, le_rfl⟩ hα.2

/-- Under `HasUpperCostBound dBar` and `\theta < 0`, Exponential Utility optimization dominates
risk-neutral expectation: `\underline{b} + J'(x) \le V_\theta^*(x)`. -/
theorem ControlSystemModel.riskNeutralTranslatedValue_add_le_optimalEUValue
    (M : ControlSystemModel S A D) [Nonempty A]
    {dBar θ : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar) (x : S) :
    M.cumCostLowerBound + M.riskNeutralTranslatedValue x ≤ M.optimalEUValue θ x := by
  rw [M.optimalEUValue_def]
  refine le_ciInf fun p ↦ ?_
  have h1 : M.cumCostLowerBound + M.riskNeutralTranslatedValue x ≤
      M.cumCostLowerBound + M.policyTranslatedExpectation p.1 x :=
    add_le_add_right (M.riskNeutralTranslatedValue_le_policyTranslatedExpectation p.2 x) _
  have h2 : M.cumCostLowerBound + M.policyTranslatedExpectation p.1 x =
      ∫ ω, M.cumulativeCost ω ∂(markovTrajMeasure M p.1 p.2 x) := by
    rw [← M.policyExpectation_def, integral_cumulativeCost_eq_policyExpectation M hM p.2 x]
  have h_bdd : ∃ C : ℝ, ∀ ω : Trajectory S A M.horizon, |M.cumulativeCost ω| ≤ C := by
    let C : ℝ := max (abs M.cumCostLowerBound) (abs (((M.horizon : ℝ) + 1) * dBar))
    refine ⟨C, fun ω ↦ abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [M.cumCostLowerBound_le_cumulativeCost ω, neg_abs_le M.cumCostLowerBound,
        le_max_left (abs M.cumCostLowerBound) (abs (((M.horizon : ℝ) + 1) * dBar))]
    · linarith [M.cumulativeCost_le hM ω, le_abs_self (((M.horizon : ℝ) + 1) * dBar),
        le_max_right (abs M.cumCostLowerBound) (abs (((M.horizon : ℝ) + 1) * dBar))]
  have h3 : ∫ ω, M.cumulativeCost ω ∂(markovTrajMeasure M p.1 p.2 x) ≤ M.policyEU θ p.1 x := by
    rw [← expUtility_markovTrajMeasure_eq_policyEU M hθ hM p.2 x]
    exact integral_le_expUtility hθ M.measurable_cumulativeCost h_bdd
  exact h1.trans (h2.trans_le h3)

/-- Every CVaR-safe set is contained in the risk-neutral safe set at the same threshold `r`:
`\mathcal{C}_\alpha^r \subseteq \mathcal{R}^r`. -/
theorem ControlSystemModel.cvarSafeSet_subset_riskNeutralSafeSet
    (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (r : ℝ) :
    M.cvarSafeSet α r ⊆ M.riskNeutralSafeSet r := fun x hx ↦
  le_trans (M.riskNeutralTranslatedValue_add_le_optimalCVaRValue hAssump hc_cont hcN_cont hα x) hx

/-- Every EU-safe set is contained in the risk-neutral safe set at the same threshold `r`:
`\mathcal{E}_\theta^r \subseteq \mathcal{R}^r`. -/
theorem ControlSystemModel.euSafeSet_subset_riskNeutralSafeSet
    (M : ControlSystemModel S A D) [Nonempty A]
    {dBar θ : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar) (r : ℝ) :
    M.euSafeSet θ r ⊆ M.riskNeutralSafeSet r := fun x hx ↦
  le_trans (M.riskNeutralTranslatedValue_add_le_optimalEUValue hθ hM x) hx

/-- Section III-B3 (Eq. (16)) inner approximation of CVaR-safe sets by risk-neutral
dynamic programming without state-space augmentation:
`\{x \in S \mid \underline{b} + \alpha^{-1} J'(x) \le r\} \subseteq \mathcal{C}_\alpha^r`. -/
theorem ControlSystemModel.upperBoundSafeSet_subset_cvarSafeSet
    (M : ControlSystemModel S A D) [Nonempty A]
    {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1) (hM : M.HasUpperCostBound dBar) (r : ℝ) :
    {x : S | M.cumCostLowerBound + α⁻¹ * M.riskNeutralTranslatedValue x ≤ r} ⊆
      M.cvarSafeSet α r := fun x hx ↦
  le_trans (M.optimalCVaRValue_le_riskNeutral hα hM x) hx

end RiskNeutralComparison

/-! ## Uniform Risk-Neutral Convergence as `\theta \to 0^-` and `\alpha \to 1^-` (Section VI) -/

section UniformConvergence

/-- Elementary second-order exponential inequality: for `u \in [0, M]`,
`\exp(u) \le 1 + u + \frac{M^2}{2} \exp(M)`. -/
private lemma exp_le_one_add_sq_mul_exp {u M : ℝ} (hu₀ : 0 ≤ u) (huM : u ≤ M) :
    Real.exp u ≤ 1 + u + (M ^ 2 / 2) * Real.exp M := by
  have hM : 0 ≤ M := le_trans hu₀ huM
  let g : ℝ → ℝ := fun t ↦ Real.exp M * t - (Real.exp t - 1)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp M - Real.exp t) t := fun t ↦ by
    have h : HasDerivAt g (Real.exp M * 1 - Real.exp t) t :=
      ((hasDerivAt_id t).const_mul (Real.exp M)).sub ((Real.hasDerivAt_exp t).sub_const 1)
    rw [mul_one] at h
    exact h
  have hg_mono : MonotoneOn g (Set.Iic M) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic M) ?_ ?_ ?_
    · exact ((continuous_const.mul continuous_id).sub
        (Real.continuous_exp.sub continuous_const)).continuousOn
    · exact fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Iic] at ht
      rw [(hg_deriv t).deriv]
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (le_of_lt ht))
  have hg_nonneg : ∀ t ∈ Set.Icc 0 M, 0 ≤ g t := fun t ht ↦ by
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hg_mono (mem_Iic.mpr hM) (mem_Iic.mpr ht.2) ht.1
  let f : ℝ → ℝ := fun t ↦ Real.exp M * (t ^ 2 / 2) - (Real.exp t - 1 - t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp M * (x ^ 2 / 2)) (Real.exp M * t) t := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      simpa using hsq.const_mul (Real.exp M)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1 - x) (Real.exp t - 1) t := by
      refine (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    refine (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hf_mono : MonotoneOn f (Set.Icc 0 M) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 M) ?_ ?_ ?_
    · exact ((continuous_const.mul ((continuous_pow 2).div_const 2)).sub
        ((Real.continuous_exp.sub continuous_const).sub continuous_id)).continuousOn
    · exact fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hf_deriv t).deriv]
      exact hg_nonneg t ht'
  have hf_nonneg : 0 ≤ f u := by
    have h0 : f 0 = 0 := by simp [f]
    rw [← h0]
    exact hf_mono ⟨le_rfl, hM⟩ ⟨hu₀, huM⟩ hu₀
  have hsq : u ^ 2 ≤ M ^ 2 := by nlinarith
  have hexp_nonneg : 0 ≤ Real.exp M := (Real.exp_pos M).le
  dsimp only [f] at hf_nonneg
  nlinarith

/-- Quantitative upper bound on Exponential Utility for a bounded non-negative random variable
`0 \le Z'(\omega) \le \bar{a}`:
`E(Z') \le \rho_\theta(Z') \le E(Z') + \frac{-\theta}{4}\bar{a}^2 \exp\big(\frac{-\theta}{2}
\bar{a}\big)`. -/
theorem expUtility_le_integral_add_quadratic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ aBar : ℝ} (hθ : θ < 0)
    {Z' : Ω → ℝ} (hZ'_meas : Measurable Z') (hZ'_bounds : ∀ ω, Z' ω ∈ Set.Icc 0 aBar) :
    ∫ ω, Z' ω ∂P ≤ expUtility P θ Z' ∧
      expUtility P θ Z' ≤
        (∫ ω, Z' ω ∂P) + (-θ / 4) * aBar ^ 2 * Real.exp ((-θ / 2) * aBar) := by
  have h_nonempty : Nonempty Ω := by
    by_contra h_empty
    have : IsEmpty Ω := not_nonempty_iff.mp h_empty
    have huniv : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.mpr this
    have h0 : P Set.univ = 0 := by rw [huniv, measure_empty]
    exact one_ne_zero (measure_univ.symm.trans h0)
  obtain ⟨ω₀⟩ := h_nonempty
  have haBar_nonneg : 0 ≤ aBar := le_trans (hZ'_bounds ω₀).1 (hZ'_bounds ω₀).2
  have hZ'_int : Integrable Z' P :=
    Integrable.of_mem_Icc 0 aBar hZ'_meas.aemeasurable (Eventually.of_forall hZ'_bounds)
  have hZ'_bdd : ∃ M : ℝ, ∀ ω, |Z' ω| ≤ M :=
    ⟨aBar, fun ω ↦ by rw [abs_of_nonneg (hZ'_bounds ω).1]; exact (hZ'_bounds ω).2⟩
  have h_low : ∫ ω, Z' ω ∂P ≤ expUtility P θ Z' := integral_le_expUtility hθ hZ'_meas hZ'_bdd
  have h_pt : ∀ ω : Ω, Real.exp ((-θ / 2) * Z' ω) ≤
      1 + (-θ / 2) * Z' ω +
        (((-θ / 2) * aBar) ^ 2 / 2) * Real.exp ((-θ / 2) * aBar) := fun ω ↦
    exp_le_one_add_sq_mul_exp (mul_nonneg (by linarith) (hZ'_bounds ω).1)
      (mul_le_mul_of_nonneg_left (hZ'_bounds ω).2 (by linarith))
  have hexp_int : Integrable (fun ω ↦ Real.exp ((-θ / 2) * Z' ω)) P :=
    Integrable.of_mem_Icc 1 (Real.exp ((-θ / 2) * aBar))
      (Real.measurable_exp.comp (measurable_const.mul hZ'_meas)).aemeasurable
      (Eventually.of_forall fun ω ↦
        ⟨Real.one_le_exp (mul_nonneg (by linarith) (hZ'_bounds ω).1),
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hZ'_bounds ω).2 (by linarith))⟩)
  let c₀ : ℝ := 1 + (((-θ / 2) * aBar) ^ 2 / 2) * Real.exp ((-θ / 2) * aBar)
  have h_rhs_int : Integrable (fun ω ↦ c₀ + (-θ / 2) * Z' ω) P :=
    (integrable_const c₀).add (hZ'_int.const_mul (-θ / 2))
  have h_int_le : (∫ ω, Real.exp ((-θ / 2) * Z' ω) ∂P) ≤
      1 + (-θ / 2) * (∫ ω, Z' ω ∂P) +
        (((-θ / 2) * aBar) ^ 2 / 2) * Real.exp ((-θ / 2) * aBar) := by
    have h_mono : (∫ ω, Real.exp ((-θ / 2) * Z' ω) ∂P) ≤ ∫ ω, (c₀ + (-θ / 2) * Z' ω) ∂P :=
      integral_mono hexp_int h_rhs_int fun ω ↦ by dsimp only [c₀]; linarith [h_pt ω]
    rw [integral_add (integrable_const c₀) (hZ'_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul] at h_mono
    dsimp only [c₀] at h_mono
    linarith
  have hexp_pos : 0 < ∫ ω, Real.exp ((-θ / 2) * Z' ω) ∂P := by
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = ∫ _ω, (1 : ℝ) ∂P := by simp
      _ ≤ ∫ ω, Real.exp ((-θ / 2) * Z' ω) ∂P :=
          integral_mono (integrable_const 1) hexp_int fun ω ↦
            Real.one_le_exp (mul_nonneg (by linarith) (hZ'_bounds ω).1)
  have h_log : Real.log (∫ ω, Real.exp ((-θ / 2) * Z' ω) ∂P) ≤
      (-θ / 2) * (∫ ω, Z' ω ∂P) +
        (((-θ / 2) * aBar) ^ 2 / 2) * Real.exp ((-θ / 2) * aBar) := by
    have h1 := Real.log_le_sub_one_of_pos hexp_pos
    linarith
  have hneg2 : 0 ≤ -2 / θ := div_nonneg_of_nonpos (by norm_num) hθ.le
  have h_mul := mul_le_mul_of_nonneg_left h_log hneg2
  have hθ_ne : θ ≠ 0 := hθ.ne
  have h_simp : (-2 / θ) * ((-θ / 2) * (∫ ω, Z' ω ∂P) +
      (((-θ / 2) * aBar) ^ 2 / 2) * Real.exp ((-θ / 2) * aBar)) =
      (∫ ω, Z' ω ∂P) + (-θ / 4) * aBar ^ 2 * Real.exp ((-θ / 2) * aBar) := by
    field_simp [hθ_ne]
    ring
  refine ⟨h_low, ?_⟩
  rw [expUtility_apply]
  exact h_mul.trans_eq h_simp

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- Uniform finite-horizon error bound for Exponential Utility optimal values (`\theta < 0`):
`0 \le V_\theta^*(x) - (\underline{b} + J'(x)) \le
\frac{-\theta}{4}\bar{a}^2 \exp\big(\frac{-\theta}{2}\bar{a}\big)` for all `x \in S`. -/
theorem ControlSystemModel.optimalEUValue_sub_riskNeutral_bounds
    (M : ControlSystemModel S A D) [Nonempty A]
    {dBar θ : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar) (x : S) :
    0 ≤ M.optimalEUValue θ x - (M.cumCostLowerBound + M.riskNeutralTranslatedValue x) ∧
      M.optimalEUValue θ x - (M.cumCostLowerBound + M.riskNeutralTranslatedValue x) ≤
        (-θ / 4) * (M.cumCostSpan dBar) ^ 2 * Real.exp ((-θ / 2) * M.cumCostSpan dBar) := by
  have h_low : 0 ≤ M.optimalEUValue θ x - (M.cumCostLowerBound + M.riskNeutralTranslatedValue x) :=
    sub_nonneg.mpr (M.riskNeutralTranslatedValue_add_le_optimalEUValue hθ hM x)
  let err : ℝ := (-θ / 4) * (M.cumCostSpan dBar) ^ 2 * Real.exp ((-θ / 2) * M.cumCostSpan dBar)
  have h_pol : ∀ (μ : MarkovPolicy S A) (hμ : IsMeasurableMarkovPolicy M.horizon μ),
      M.policyEU θ μ x ≤ M.cumCostLowerBound + M.policyTranslatedExpectation μ x + err := by
    intro μ hμ
    rw [← expUtilityTranslated_markovTrajMeasure_eq_policyEU M hθ hM hμ x,
      expUtilityTranslated_eq_add_expUtility,
      ← integral_translatedCumulativeCost_eq_policyTranslatedExpectation M hM hμ x]
    have hq := (expUtility_le_integral_add_quadratic hθ M.measurable_translatedCumulativeCost
      (fun ω ↦ ⟨M.translatedCumulativeCost_nonneg ω,
        M.translatedCumulativeCost_le_cumCostSpan hM ω⟩)
      (P := markovTrajMeasure M μ hμ x)).2
    dsimp only [err]
    linarith
  have h_upper_val : M.optimalEUValue θ x ≤
      M.cumCostLowerBound + M.riskNeutralTranslatedValue x + err := by
    rw [M.riskNeutralTranslatedValue_def]
    have h_le_all : ∀ p : {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π},
        M.optimalEUValue θ x - M.cumCostLowerBound - err ≤
          M.policyTranslatedExpectation p.1 x := fun p ↦ by
      have hp := (M.optimalEUValue_le_policyEU hθ hM p.2 x).trans (h_pol p.1 p.2)
      linarith
    linarith [le_ciInf h_le_all]
  dsimp only [err] at h_upper_val
  exact ⟨h_low, by linarith⟩

/-- Uniform finite-horizon error bound for CVaR optimal values (`\alpha \in (0, 1]`):
`0 \le J_\alpha^*(x) - (\underline{b} + J'(x)) \le \frac{1 - \alpha}{\alpha}\bar{a}`
for all `x \in S`. -/
theorem ControlSystemModel.optimalCVaRValue_sub_riskNeutral_bounds
    (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar α : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost)
    (hα : α ∈ Set.Ioc 0 1) (x : S) :
    0 ≤ M.optimalCVaRValue α x - (M.cumCostLowerBound + M.riskNeutralTranslatedValue x) ∧
      M.optimalCVaRValue α x - (M.cumCostLowerBound + M.riskNeutralTranslatedValue x) ≤
        ((1 - α) / α) * M.cumCostSpan dBar := by
  have hM := hAssump.hasUpperCostBound
  have h_low :
      0 ≤ M.optimalCVaRValue α x - (M.cumCostLowerBound + M.riskNeutralTranslatedValue x) :=
    sub_nonneg.mpr
      (M.riskNeutralTranslatedValue_add_le_optimalCVaRValue hAssump hc_cont hcN_cont hα x)
  have h_up := M.optimalCVaRValue_le_riskNeutral hα hM x
  have h_span := M.riskNeutralTranslatedValue_le_cumCostSpan hM x
  have h_coef : α⁻¹ - 1 = (1 - α) / α := by
    have hα_ne : α ≠ 0 := hα.1.ne'
    field_simp [hα_ne]
  have h_coef_nonneg : 0 ≤ (1 - α) / α := div_nonneg (sub_nonneg.mpr hα.2) hα.1.le
  have h_mul : ((1 - α) / α) * M.riskNeutralTranslatedValue x ≤
      ((1 - α) / α) * M.cumCostSpan dBar :=
    mul_le_mul_of_nonneg_left h_span h_coef_nonneg
  refine ⟨h_low, ?_⟩
  linarith [show M.optimalCVaRValue α x - (M.cumCostLowerBound + M.riskNeutralTranslatedValue x) ≤
      (α⁻¹ - 1) * M.riskNeutralTranslatedValue x by linarith,
    show (α⁻¹ - 1) * M.riskNeutralTranslatedValue x =
      ((1 - α) / α) * M.riskNeutralTranslatedValue x by rw [h_coef]]

/-- Pointwise and uniform convergence `V_\theta^*(x) \to \underline{b} + J'(x)` as
`\theta \to 0^-` (`main.tex` Section VI, Fig. 12, line 693). -/
theorem ControlSystemModel.tendsto_optimalEUValue_nhdsLT_zero
    (M : ControlSystemModel S A D) [Nonempty A]
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) :
    (∀ x : S, Tendsto (fun θ ↦ M.optimalEUValue θ x) (𝓝[<] 0)
        (𝓝 (M.cumCostLowerBound + M.riskNeutralTranslatedValue x))) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ θ ∈ Set.Ioo (-δ) 0, ∀ x : S,
        |M.optimalEUValue θ x - (M.cumCostLowerBound + M.riskNeutralTranslatedValue x)| ≤ ε := by
  let g : ℝ → ℝ := fun θ ↦
    (-θ / 4) * (M.cumCostSpan dBar) ^ 2 * Real.exp ((-θ / 2) * M.cumCostSpan dBar)
  have hg_cont : Continuous g := by fun_prop
  have hg_lim : Tendsto g (𝓝 0) (𝓝 0) := by
    have h0 : g 0 = 0 := by simp [g]
    simpa [h0] using (hg_cont.continuousAt (x := 0)).tendsto
  have hg_zero : Tendsto g (𝓝[<] 0) (𝓝 0) := hg_lim.mono_left nhdsWithin_le_nhds
  refine ⟨fun x ↦ ?_, fun {ε} hε ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ ↦ M.cumCostLowerBound + M.riskNeutralTranslatedValue x)
      (h := fun θ ↦ M.cumCostLowerBound + M.riskNeutralTranslatedValue x + g θ)
      tendsto_const_nhds ?_ ?_ ?_
    · simpa only [add_zero] using
        (tendsto_const_nhds (x := M.cumCostLowerBound + M.riskNeutralTranslatedValue x)).add
          hg_zero
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact M.riskNeutralTranslatedValue_add_le_optimalEUValue hθ hM x
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      dsimp only [g]
      linarith [(M.optimalEUValue_sub_riskNeutral_bounds hθ hM x).2]
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ_pos, fun θ hθ x ↦ ?_⟩
    have hdist : dist θ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hθ.2]
      linarith [hθ.1]
    have hg_lt : g θ < ε := by
      have h_gdist := hδ hdist
      simp only [g, neg_zero, zero_div, zero_mul, Real.exp_zero, mul_one,
        Real.dist_eq, sub_zero] at h_gdist
      exact (le_abs_self _).trans_lt h_gdist
    have hb := M.optimalEUValue_sub_riskNeutral_bounds hθ.2 hM x
    rw [abs_of_nonneg hb.1]
    exact hb.2.trans hg_lt.le

/-- Pointwise and uniform convergence `J_\alpha^*(x) \to \underline{b} + J'(x)` as
`\alpha \to 1^-` (`main.tex` Section VI, Fig. 12, line 693). -/
theorem ControlSystemModel.tendsto_optimalCVaRValue_nhdsWithin_one
    (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost) :
    (∀ x : S, Tendsto (fun α ↦ M.optimalCVaRValue α x) (𝓝[Set.Ioc 0 1] 1)
        (𝓝 (M.cumCostLowerBound + M.riskNeutralTranslatedValue x))) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Ioc δ 1, ∀ x : S,
        |M.optimalCVaRValue α x - (M.cumCostLowerBound + M.riskNeutralTranslatedValue x)| ≤ ε := by
  let g : ℝ → ℝ := fun α ↦ ((1 - α) / α) * M.cumCostSpan dBar
  have hg_cont : ContinuousAt g 1 := by
    have h_div : ContinuousAt (fun α : ℝ ↦ (1 - α) / α) 1 :=
      (continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero
    exact h_div.mul continuousAt_const
  have hg_lim : Tendsto g (𝓝 1) (𝓝 0) := by
    have h1 : g 1 = 0 := by simp [g]
    simpa [h1] using hg_cont.tendsto
  have hg_zero : Tendsto g (𝓝[Set.Ioc 0 1] 1) (𝓝 0) := hg_lim.mono_left nhdsWithin_le_nhds
  refine ⟨fun x ↦ ?_, fun {ε} hε ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ ↦ M.cumCostLowerBound + M.riskNeutralTranslatedValue x)
      (h := fun α ↦ M.cumCostLowerBound + M.riskNeutralTranslatedValue x + g α)
      tendsto_const_nhds ?_ ?_ ?_
    · simpa only [add_zero] using
        (tendsto_const_nhds (x := M.cumCostLowerBound + M.riskNeutralTranslatedValue x)).add
          hg_zero
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact M.riskNeutralTranslatedValue_add_le_optimalCVaRValue hAssump hc_cont hcN_cont hα x
    · filter_upwards [self_mem_nhdsWithin] with α hα
      dsimp only [g]
      linarith [(M.optimalCVaRValue_sub_riskNeutral_bounds hAssump hc_cont hcN_cont hα x).2]
  · by_cases hS : Nonempty S
    · obtain ⟨x₀⟩ := hS
      have hM := hAssump.hasUpperCostBound
      let δ : ℝ := M.cumCostSpan dBar / (M.cumCostSpan dBar + ε)
      have hspan : 0 ≤ M.cumCostSpan dBar :=
        (M.riskNeutralTranslatedValue_nonneg x₀).trans
          (M.riskNeutralTranslatedValue_le_cumCostSpan hM x₀)
      have hden_pos : 0 < M.cumCostSpan dBar + ε := by linarith
      have hδ_pos : 0 < max δ (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have hδ_lt : max δ (1 / 2) < 1 :=
        max_lt ((div_lt_one hden_pos).mpr (by linarith)) (by norm_num)
      refine ⟨max δ (1 / 2), ⟨hδ_pos, hδ_lt⟩, fun α hα x ↦ ?_⟩
      have hα_Ioc : α ∈ Set.Ioc 0 1 := ⟨lt_trans hδ_pos hα.1, hα.2⟩
      have hα_pos : 0 < α := hα_Ioc.1
      have hδ_le_α : δ ≤ α := le_trans (le_max_left δ (1 / 2)) hα.1.le
      have h_ratio : ((1 - α) / α) * M.cumCostSpan dBar ≤ ε := by
        have h1 : M.cumCostSpan dBar ≤ α * (M.cumCostSpan dBar + ε) := by
          rw [div_le_iff₀ hden_pos] at hδ_le_α
          exact hδ_le_α
        rw [div_mul_eq_mul_div, div_le_iff₀ hα_pos]
        nlinarith [hspan, hε, hα_pos]
      have hb := M.optimalCVaRValue_sub_riskNeutral_bounds hAssump hc_cont hcN_cont hα_Ioc x
      rw [abs_of_nonneg hb.1]
      exact hb.2.trans h_ratio
    · refine ⟨1 / 2, by norm_num, fun α _ x ↦ False.elim (hS ⟨x⟩)⟩

/-- Uniform safe-set sandwich convergence and EU/CVaR near-risk-neutral agreement (`main.tex`
Section VI, Fig. 12, line 693): for every `\varepsilon > 0`, near risk neutrality (`\theta`
near `0^-` and `\alpha` near `1^-`),
- `\mathcal{R}^{r - \varepsilon} \subseteq \mathcal{E}_\theta^r \subseteq \mathcal{R}^r`,
- `\mathcal{R}^{r - \varepsilon} \subseteq \mathcal{C}_\alpha^r \subseteq \mathcal{R}^r`, and
- `|V_\theta^*(x) - J_\alpha^*(x)| \le \varepsilon` uniformly for all `x \in S`. -/
theorem ControlSystemModel.safeSet_sandwich_and_eu_cvar_close
    (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δEU : ℝ) (δCVaR : ℝ), 0 < δEU ∧ δCVaR ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ θ ∈ Set.Ioo (-δEU) 0, ∀ r : ℝ,
        M.riskNeutralSafeSet (r - ε) ⊆ M.euSafeSet θ r ∧
          M.euSafeSet θ r ⊆ M.riskNeutralSafeSet r) ∧
      (∀ α ∈ Set.Ioc δCVaR 1, ∀ r : ℝ,
        M.riskNeutralSafeSet (r - ε) ⊆ M.cvarSafeSet α r ∧
          M.cvarSafeSet α r ⊆ M.riskNeutralSafeSet r) ∧
      (∀ θ ∈ Set.Ioo (-δEU) 0, ∀ α ∈ Set.Ioc δCVaR 1, ∀ x : S,
        |M.optimalEUValue θ x - M.optimalCVaRValue α x| ≤ ε) := by
  have hM := hAssump.hasUpperCostBound
  obtain ⟨δEU, hδEU, hEU_unif⟩ :=
    (M.tendsto_optimalEUValue_nhdsLT_zero hM).2 (half_pos hε)
  obtain ⟨δCVaR, hδCVaR, hCVaR_unif⟩ :=
    (M.tendsto_optimalCVaRValue_nhdsWithin_one hAssump hc_cont hcN_cont).2 (half_pos hε)
  refine ⟨δEU, δCVaR, hδEU, hδCVaR, fun θ hθ r ↦ ⟨?_, ?_⟩, fun α hα r ↦ ⟨?_, ?_⟩,
    fun θ hθ α hα x ↦ ?_⟩
  · intro x hx
    rw [M.mem_euSafeSet_iff]
    rw [M.mem_riskNeutralSafeSet_iff] at hx
    have h1 := (abs_le.mp (hEU_unif θ hθ x)).2
    linarith
  · exact M.euSafeSet_subset_riskNeutralSafeSet hθ.2 hM r
  · intro x hx
    rw [M.mem_cvarSafeSet_iff]
    rw [M.mem_riskNeutralSafeSet_iff] at hx
    have h1 := (abs_le.mp (hCVaR_unif α hα x)).2
    linarith
  · exact M.cvarSafeSet_subset_riskNeutralSafeSet hAssump hc_cont hcN_cont
      ⟨lt_trans hδCVaR.1 hα.1, hα.2⟩ r
  · have h1 := hEU_unif θ hθ x
    have h2 := hCVaR_unif α hα x
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith

end UniformConvergence

/-! ## Soft-Constraint Benchmark Inclusions (Sections IV & VI) -/

section BenchmarkSafetyInclusions

private lemma ControlSystemModel.lowerBound_add_le_riskNeutralTranslatedValue
    {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]
    (M : ControlSystemModel S A D) [Nonempty A] (x : S) (c : ℝ)
    (hstage : ∀ u : A, c ≤ M.translatedStageCost x u)
    (hterm : c ≤ M.translatedTerminalCost x) :
    c ≤ M.riskNeutralTranslatedValue x := by
  rw [M.riskNeutralTranslatedValue_def]
  refine le_ciInf fun p ↦ ?_
  rcases p with ⟨π, _⟩
  rw [M.policyTranslatedExpectation_def]
  dsimp only
  rcases Nat.eq_zero_or_pos M.horizon with h0 | hpos
  · rw [h0, M.policyTranslatedFromEnd_zero]
    exact hterm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, M.policyTranslatedFromEnd_succ]
    have h_int : 0 ≤ ∫ w, M.policyTranslatedFromEnd π k
        (M.dynamics x (π (M.horizon - (k + 1)) x) w)
        ∂(M.disturbanceKernel (x, π (M.horizon - (k + 1)) x)) :=
      integral_nonneg fun w ↦ M.policyTranslatedFromEnd_nonneg π k _
    linarith [hstage (π (M.horizon - (k + 1)) x)]

/-- Soft-constraint inclusion for the Section IV-B two-tank stormwater system:
because cumulative cost is non-negative (`\underline{b} = 0`) and stage/terminal cost at
`x` equals `P.stormwaterClampedCost x`, any initial water level `x \in \mathcal{C}_\alpha^0`
satisfies `x \in K_{\mathrm{storm}} = (-\infty, z_{\mathrm{cs}, 1}] \times (-\infty,
z_{\mathrm{cs}, 2}]` (`main.tex` Section IV-B & VI, lines 557–562, 702). -/
theorem stormwaterCompactModel_cvarSafeSet_subset
    (P : StormwaterParams) (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W]
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    (stormwaterCompactModel P μ_W).cvarSafeSet α 0 ⊆ P.stormwaterConstraintSet := by
  let _ : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨hAssump, hc_cont, hcN_cont⟩ := stormwaterCompactModel_assumption2 P μ_W
  intro x hx
  have hx_rn :=
    (stormwaterCompactModel P μ_W).cvarSafeSet_subset_riskNeutralSafeSet
      hAssump hc_cont hcN_cont hα 0 hx
  rw [ControlSystemModel.mem_riskNeutralSafeSet_iff,
    (stormwaterCompactModel P μ_W).cumCostLowerBound_def,
    stormwaterCompactModel_costLowerBound, mul_zero, zero_add] at hx_rn
  have hc_le : P.stormwaterClampedCost x ≤
      (stormwaterCompactModel P μ_W).riskNeutralTranslatedValue x := by
    refine ControlSystemModel.lowerBound_add_le_riskNeutralTranslatedValue
      (stormwaterCompactModel P μ_W) x (P.stormwaterClampedCost x) (fun u ↦ ?_) ?_
    · rw [ControlSystemModel.translatedStageCost_def, stormwaterCompactModel_stageCost,
        stormwaterCompactModel_costLowerBound, sub_zero]
    · rw [ControlSystemModel.translatedTerminalCost_def, stormwaterCompactModel_terminalCost,
        stormwaterCompactModel_costLowerBound, sub_zero]
  have hclamp_zero : P.stormwaterClampedCost x = 0 :=
    le_antisymm (hc_le.trans hx_rn) (P.stormwaterClampedCost_nonneg x)
  rw [P.stormwaterClampedCost_def, P.stormwaterCost_eq_zero_iff] at hclamp_zero
  rw [P.mem_stormwaterConstraintSet_iff]
  exact ⟨(min_le_iff.mp hclamp_zero.1).resolve_left (not_le_of_gt P.hzCS₁),
    (min_le_iff.mp hclamp_zero.2).resolve_left (not_le_of_gt P.hzCS₂)⟩

/-- EU analogue of `stormwaterCompactModel_cvarSafeSet_subset`:
`\mathcal{E}_\theta^0 \subseteq K_{\mathrm{storm}}` for all `\theta < 0`. -/
theorem stormwaterCompactModel_euSafeSet_subset
    (P : StormwaterParams) (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W]
    {θ : ℝ} (hθ : θ < 0) :
    (stormwaterCompactModel P μ_W).euSafeSet θ 0 ⊆ P.stormwaterConstraintSet := by
  let _ : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  intro x hx
  have hx_rn :=
    (stormwaterCompactModel P μ_W).euSafeSet_subset_riskNeutralSafeSet
      hθ (stormwaterCompactModel_hasUpperCostBound P μ_W) 0 hx
  rw [ControlSystemModel.mem_riskNeutralSafeSet_iff,
    (stormwaterCompactModel P μ_W).cumCostLowerBound_def,
    stormwaterCompactModel_costLowerBound, mul_zero, zero_add] at hx_rn
  have hc_le : P.stormwaterClampedCost x ≤
      (stormwaterCompactModel P μ_W).riskNeutralTranslatedValue x := by
    refine ControlSystemModel.lowerBound_add_le_riskNeutralTranslatedValue
      (stormwaterCompactModel P μ_W) x (P.stormwaterClampedCost x) (fun u ↦ ?_) ?_
    · rw [ControlSystemModel.translatedStageCost_def, stormwaterCompactModel_stageCost,
        stormwaterCompactModel_costLowerBound, sub_zero]
    · rw [ControlSystemModel.translatedTerminalCost_def, stormwaterCompactModel_terminalCost,
        stormwaterCompactModel_costLowerBound, sub_zero]
  have hclamp_zero : P.stormwaterClampedCost x = 0 :=
    le_antisymm (hc_le.trans hx_rn) (P.stormwaterClampedCost_nonneg x)
  rw [P.stormwaterClampedCost_def, P.stormwaterCost_eq_zero_iff] at hclamp_zero
  rw [P.mem_stormwaterConstraintSet_iff]
  exact ⟨(min_le_iff.mp hclamp_zero.1).resolve_left (not_le_of_gt P.hzCS₁),
    (min_le_iff.mp hclamp_zero.2).resolve_left (not_le_of_gt P.hzCS₂)⟩

private lemma thermostaticClampedCost_le_zero_imp_mem
    {xMin xMax x : ℝ} (hMin : xMin < 20) (hMax : 21 < xMax)
    (hx : thermostaticClampedCost xMin xMax x ≤ 0) :
    x ∈ thermostaticConstraintSet := by
  rw [thermostaticClampedCost_def, thermostaticCost_le_zero_iff_mem_constraintSet,
    mem_thermostaticConstraintSet_iff] at hx
  rw [mem_thermostaticConstraintSet_iff]
  have hx1 : 20 ≤ min xMax x := by
    rcases max_choice xMin (min xMax x) with h | h
    · linarith [hx.1]
    · linarith [hx.1]
  have hx2 : min xMax x ≤ 21 := (le_max_right xMin (min xMax x)).trans hx.2
  have h_not : ¬ xMax ≤ x := fun hle ↦ by
    rw [min_eq_left hle] at hx2
    linarith
  rw [min_eq_right (le_of_lt (lt_of_not_ge h_not))] at hx1 hx2
  exact ⟨hx1, hx2⟩

/-- Soft-constraint inclusion for the Section IV-A thermostatic regulator:
whenever the operating box `[x_{\min}, x_{\max}]` strictly encloses `K = [20, 21]` (e.g., `[18, 23]`
in Table II), every initial temperature in `\mathcal{C}_\alpha^{-N/2}` lies inside `K = [20, 21]`.
-/
theorem thermostaticCompactModel_cvarSafeSet_subset
    (P : ThermostaticParams) {xMin xMax : ℝ} (hMin : xMin < 20) (hMax : 21 < xMax)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    (thermostaticCompactModel P xMin xMax μ_W).cvarSafeSet α (-(P.N : ℝ) / 2) ⊆
      thermostaticConstraintSet := by
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have hbox : xMin ≤ xMax := by linarith
  obtain ⟨hAssump, hc_cont, hcN_cont⟩ := thermostaticCompactModel_assumption2 P hbox μ_W
  intro x hx
  have hx_rn :=
    (thermostaticCompactModel P xMin xMax μ_W).cvarSafeSet_subset_riskNeutralSafeSet
      hAssump hc_cont hcN_cont hα (-(P.N : ℝ) / 2) hx
  rw [ControlSystemModel.mem_riskNeutralSafeSet_iff,
    (thermostaticCompactModel P xMin xMax μ_W).cumCostLowerBound_def,
    thermostaticCompactModel_horizon, thermostaticCompactModel_costLowerBound] at hx_rn
  have hc_le : thermostaticClampedCost xMin xMax x + 1 / 2 ≤
      (thermostaticCompactModel P xMin xMax μ_W).riskNeutralTranslatedValue x := by
    refine ControlSystemModel.lowerBound_add_le_riskNeutralTranslatedValue
      (thermostaticCompactModel P xMin xMax μ_W) x
      (thermostaticClampedCost xMin xMax x + 1 / 2) (fun u ↦ ?_) ?_
    · rw [ControlSystemModel.translatedStageCost_def, thermostaticCompactModel_stageCost,
        thermostaticCompactModel_costLowerBound]
      linarith
    · rw [ControlSystemModel.translatedTerminalCost_def, thermostaticCompactModel_terminalCost,
        thermostaticCompactModel_costLowerBound]
      linarith
  have h_le_zero : thermostaticClampedCost xMin xMax x ≤ 0 := by linarith
  exact thermostaticClampedCost_le_zero_imp_mem hMin hMax h_le_zero

/-- EU analogue of `thermostaticCompactModel_cvarSafeSet_subset`:
`\mathcal{E}_\theta^{-N/2} \subseteq K = [20, 21]` whenever `x_{\min} < 20` and `21 < x_{\max}`. -/
theorem thermostaticCompactModel_euSafeSet_subset
    (P : ThermostaticParams) {xMin xMax : ℝ} (hMin : xMin < 20) (hMax : 21 < xMax)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] {θ : ℝ} (hθ : θ < 0) :
    (thermostaticCompactModel P xMin xMax μ_W).euSafeSet θ (-(P.N : ℝ) / 2) ⊆
      thermostaticConstraintSet := by
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have hbox : xMin ≤ xMax := by linarith
  intro x hx
  have hx_rn :=
    (thermostaticCompactModel P xMin xMax μ_W).euSafeSet_subset_riskNeutralSafeSet
      hθ (thermostaticCompactModel_hasUpperCostBound P hbox μ_W) (-(P.N : ℝ) / 2) hx
  rw [ControlSystemModel.mem_riskNeutralSafeSet_iff,
    (thermostaticCompactModel P xMin xMax μ_W).cumCostLowerBound_def,
    thermostaticCompactModel_horizon, thermostaticCompactModel_costLowerBound] at hx_rn
  have hc_le : thermostaticClampedCost xMin xMax x + 1 / 2 ≤
      (thermostaticCompactModel P xMin xMax μ_W).riskNeutralTranslatedValue x := by
    refine ControlSystemModel.lowerBound_add_le_riskNeutralTranslatedValue
      (thermostaticCompactModel P xMin xMax μ_W) x
      (thermostaticClampedCost xMin xMax x + 1 / 2) (fun u ↦ ?_) ?_
    · rw [ControlSystemModel.translatedStageCost_def, thermostaticCompactModel_stageCost,
        thermostaticCompactModel_costLowerBound]
      linarith
    · rw [ControlSystemModel.translatedTerminalCost_def, thermostaticCompactModel_terminalCost,
        thermostaticCompactModel_costLowerBound]
      linarith
  have h_le_zero : thermostaticClampedCost xMin xMax x ≤ 0 := by linarith
  exact thermostaticClampedCost_le_zero_imp_mem hMin hMax h_le_zero

end BenchmarkSafetyInclusions

end Papers.arxiv_2108_01771
