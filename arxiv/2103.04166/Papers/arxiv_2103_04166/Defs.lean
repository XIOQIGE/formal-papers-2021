module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Anh Nguyen, "Workload Balancing Among
   Heathcare Workers Under Uncertain Service Time Using Distributionally Robust Optimization",
   arXiv:2103.04166 (v1), https://arxiv.org/abs/2103.04166. Original paper copyright (c) 2021
   Duy Anh Nguyen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Optimization.Conic.WorstCaseCvar
public import PaperLib.Optimization.Stochastic.MomentChance.Bonferroni
public import PaperLib.Probability.Decision.RiskMeasure

/-!
# Stochastic Fair Task Allocation, Rockafellar–Uryasev CVaR, and Bonferroni Bounds

This module formalizes the foundational objects and baseline stochastic fairness formulations of
`arXiv:2103.04166v1`:

* **Rockafellar–Uryasev Conditional Value-at-Risk** (`cvarObj`, `cvar`): for a probability
  measure $Q$, risk tolerance $\varepsilon \in (0, 1)$, and integrable loss
  $\ell : \Xi \to \mathbb{R}$, defines
  $Q\text{-}\mathrm{CVaR}_\varepsilon(\ell) = \inf_{\tau \in \mathbb{R}} \{\tau + \varepsilon^{-1}
  \mathbb{E}_Q[\max\{0, \ell(\xi) - \tau\}]\}$, bridges it to
  `ProbabilityTheory.rockafellarUryasevObj` and `ProbabilityTheory.rvExpectedShortfall` at
  confidence level $1 - \varepsilon$, and establishes the Nemirovski–Shapiro CVaR-to-chance
  conservative bound $Q\text{-}\mathrm{CVaR}_\varepsilon(\ell) \le 0 \implies
  Q(\ell(\xi) \le 0) \ge 1 - \varepsilon$.
* **Binary task assignments, rewards, workloads, and spread** (`taskAssignmentSet`,
  `allocationReward`, `workerWorkload`, `workloadDiff`, `workloadSpread`, `workloadFairEvent`):
  models binary one-worker-per-task assignment matrices $\mathbb{X} \subseteq \{0, 1\}^{\mathcal{I}
  \times \mathcal{J}}$, linear assignment rewards, per-worker total service times, pairwise
  workload differences, maximum-minus-minimum workload spread, and the joint fairness event
  $\{\xi \mid \forall j, j',\, |\sum_i \xi_i (x_{ij} - x_{ij'})| \le \Delta\}$.
* **Stochastic joint chance constraint, row-major constraint indexing, empirical violation rate, and
  Bonferroni split** (`IsStochasticFairFeasible`, `IsStochasticFairOptimal`,
  `finWorkloadIdxEquiv`, `unscaledWorkloadConstraintFin`, `IsIndividualFairFeasible`):
  connects the stochastic fairness program to `ChanceConstrained.IsMeasureJCCFeasible` and
  `ChanceConstrained.sampleJCCViolationRate` over `Fin (2 * nJ ^ 2)` and proves sum-budget and
  uniform $\varepsilon / (2 |\mathcal{J}|^2)$ Bonferroni sufficiency for individual pairwise chance
  constraints.

## Main declarations

* `cvarObj`, `cvar`, `cvarObj_eq_rockafellarUryasevObj`, `bddBelow_range_cvarObj`,
  `cvar_le_cvarObj`, `isLeast_range_cvarObj`, `cvar_eq_rvExpectedShortfall`,
  `prob_le_zero_ge_one_sub_of_cvar_nonpos`
* `taskAssignmentSet`, `taskAssignmentSet_nonempty`, `finite_taskAssignmentSet`,
  `exists_allocationReward_max_on_taskAssignmentSet`, `allocationReward`, `workerWorkload`,
  `workloadDiff`, `workloadSpread`, `workloadSpread_le_iff`, `workloadFairEvent`,
  `measurableSet_workloadFairEvent`, `mem_workloadFairEvent_iff_linear`,
  `mem_workloadFairEvent_iff_spread_le`
* `IsStochasticFairFeasible`, `IsStochasticFairOptimal`, `finWorkloadIdxEquiv`,
  `unscaledWorkloadConstraintFin`, `jointSatisfiedEvent_unscaledWorkloadConstraintFin`,
  `isStochasticFairFeasible_iff_isMeasureJCCFeasible`,
  `sampleJCCViolationRate_unscaledWorkloadConstraintFin`, `IsIndividualFairFeasible`,
  `isStochasticFairFeasible_of_individual_bonferroni`, `isStochasticFairFeasible_sum_of_individual`,
  `isStochasticFairFeasible_of_uniform_individual`

## Source correspondence

* `Fair.tex` (`arXiv:2103.04166v1`):
  * Section 1 Notations (``, line 97): `cvarObj`, `cvar`,
    `cvarObj_eq_rockafellarUryasevObj`, `isLeast_range_cvarObj`, `cvar_eq_rvExpectedShortfall`,
    `prob_le_zero_ge_one_sub_of_cvar_nonpos`.
  * Section 2 Model Formulations (``, ``, lines
    102–132): `taskAssignmentSet`, `allocationReward`, `workerWorkload`, `workloadDiff`,
    `workloadFairEvent`, `IsStochasticFairFeasible`, `IsStochasticFairOptimal`,
    `isStochasticFairFeasible_iff_isMeasureJCCFeasible`.
  * Section 2 Individual Chance Constraints (``, lines 175–188):
    `IsIndividualFairFeasible`, `isStochasticFairFeasible_of_individual_bonferroni`,
    `isStochasticFairFeasible_sum_of_individual`, `isStochasticFairFeasible_of_uniform_individual`.
  * Section 3 Constraint Indexing (``, ``, ``,
    lines 195–241): `mem_workloadFairEvent_iff_linear`, `finWorkloadIdxEquiv`,
    `unscaledWorkloadConstraintFin`, `jointSatisfiedEvent_unscaledWorkloadConstraintFin`.
  * Section 5 Spread and Empirical Violation Rate (``, ``,
    lines 545–554): `workloadSpread`, `workloadSpread_le_iff`,
    `mem_workloadFairEvent_iff_spread_le`, `sampleJCCViolationRate_unscaledWorkloadConstraintFin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_04166

open Filter MeasureTheory ProbabilityTheory Set ChanceConstrained
open scoped ENNReal NNReal Topology

/-! ### Section 1: Rockafellar–Uryasev CVaR functional and chance-constraint bound -/

section CVaR

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- The Rockafellar–Uryasev excess-loss objective `τ + ε⁻¹ * ∫ ξ, max 0 (ℓ ξ - τ) ∂Q` of a loss
function `ℓ : Ξ → ℝ` under measure `Q` at tail risk tolerance `ε` and threshold `τ`. -/
noncomputable def cvarObj (Q : Measure Ξ) (ε : ℝ) (ℓ : Ξ → ℝ) (τ : ℝ) : ℝ :=
  τ + ε⁻¹ * ∫ ξ, max 0 (ℓ ξ - τ) ∂Q

/-- Definitional unfolding of `cvarObj`. -/
theorem cvarObj_def (Q : Measure Ξ) (ε : ℝ) (ℓ : Ξ → ℝ) (τ : ℝ) :
    cvarObj Q ε ℓ τ = τ + ε⁻¹ * ∫ ξ, max 0 (ℓ ξ - τ) ∂Q := rfl

@[simp, grind =]
theorem cvarObj_apply (Q : Measure Ξ) (ε : ℝ) (ℓ : Ξ → ℝ) (τ : ℝ) :
    cvarObj Q ε ℓ τ = τ + ε⁻¹ * ∫ ξ, max 0 (ℓ ξ - τ) ∂Q := rfl

/-- Conditional Value-at-Risk `ProbabilityTheory.cvar Q ε ℓ`, equal to
`sInf (Set.range (cvarObj Q ε ℓ))`, the Rockafellar–Uryasev variational infimum over `τ : ℝ`. -/
noncomputable abbrev cvar (Q : Measure Ξ) (ε : ℝ) (ℓ : Ξ → ℝ) : ℝ :=
  ProbabilityTheory.cvar Q ε ℓ

/-- Definitional unfolding of `cvar`. -/
theorem cvar_def (Q : Measure Ξ) (ε : ℝ) (ℓ : Ξ → ℝ) :
    cvar Q ε ℓ = sInf (Set.range (cvarObj Q ε ℓ)) := by
  dsimp only [cvar]
  rw [ProbabilityTheory.cvar_def]
  congr 1
  ext y
  simp [cvarObj_apply, max_comm]

/-- Explicit Rockafellar–Uryasev formula for `cvar`. -/
theorem cvar_apply (Q : Measure Ξ) (ε : ℝ) (ℓ : Ξ → ℝ) :
    cvar Q ε ℓ = sInf (Set.range (cvarObj Q ε ℓ)) :=
  cvar_def Q ε ℓ

/-- For an integrable loss `ℓ`, `cvarObj Q ε ℓ τ` agrees with
`ProbabilityTheory.rockafellarUryasevObj (Q.map ℓ) (1 - ε) τ`. -/
theorem cvarObj_eq_rockafellarUryasevObj {Q : Measure Ξ} {ℓ : Ξ → ℝ} (hℓ : Integrable ℓ Q)
    (ε τ : ℝ) :
    cvarObj Q ε ℓ τ = ProbabilityTheory.rockafellarUryasevObj (Q.map ℓ) (1 - ε) τ := by
  rw [cvarObj_apply, ProbabilityTheory.rockafellarUryasevObj_apply, sub_sub_cancel,
    integral_map hℓ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  congr 2
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ max_comm 0 (ℓ ξ - τ))

/-- Under a probability measure `Q`, risk tolerance `ε ∈ Set.Ioo 0 1`, and integrable loss `ℓ`,
`ProbabilityTheory.rvExpectedShortfall Q (1 - ε) ℓ` is the least element of
`Set.range (cvarObj Q ε ℓ)`. -/
theorem isLeast_range_cvarObj {Q : Measure Ξ} [IsProbabilityMeasure Q] {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) {ℓ : Ξ → ℝ} (hℓ : Integrable ℓ Q) :
    IsLeast (Set.range (cvarObj Q ε ℓ)) (ProbabilityTheory.rvExpectedShortfall Q (1 - ε) ℓ) := by
  have hprob : IsProbabilityMeasure (Q.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).mpr ‹_›
  have hid : Integrable id (Q.map ℓ) :=
    (integrable_map_measure aestronglyMeasurable_id hℓ.aemeasurable).mpr hℓ
  have h1ε : 1 - ε ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  have hfun : cvarObj Q ε ℓ = ProbabilityTheory.rockafellarUryasevObj (Q.map ℓ) (1 - ε) :=
    funext (cvarObj_eq_rockafellarUryasevObj hℓ ε)
  rw [hfun, ProbabilityTheory.rvExpectedShortfall_apply]
  exact ProbabilityTheory.isLeast_range_rockafellarUryasevObj hid h1ε

/-- Under a probability measure `Q`, risk tolerance `ε ∈ Set.Ioo 0 1`, and integrable loss `ℓ`,
`Set.range (cvarObj Q ε ℓ)` is bounded below. -/
theorem bddBelow_range_cvarObj {Q : Measure Ξ} [IsProbabilityMeasure Q] {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) {ℓ : Ξ → ℝ} (hℓ : Integrable ℓ Q) :
    BddBelow (Set.range (cvarObj Q ε ℓ)) :=
  (isLeast_range_cvarObj hε hℓ).bddBelow

/-- Under a probability measure `Q`, risk tolerance `ε ∈ Set.Ioo 0 1`, and integrable loss `ℓ`,
`cvar Q ε ℓ` is bounded above by `cvarObj Q ε ℓ τ` at every threshold `τ : ℝ`. -/
theorem cvar_le_cvarObj {Q : Measure Ξ} [IsProbabilityMeasure Q] {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) {ℓ : Ξ → ℝ} (hℓ : Integrable ℓ Q) (τ : ℝ) :
    cvar Q ε ℓ ≤ cvarObj Q ε ℓ τ := by
  rw [cvar_apply]
  exact csInf_le (bddBelow_range_cvarObj hε hℓ) ⟨τ, rfl⟩

/-- Under a probability measure `Q`, risk tolerance `ε ∈ Set.Ioo 0 1`, and integrable loss `ℓ`,
the Rockafellar–Uryasev infimum `cvar Q ε ℓ` equals
`ProbabilityTheory.rvExpectedShortfall Q (1 - ε) ℓ`. -/
theorem cvar_eq_rvExpectedShortfall {Q : Measure Ξ} [IsProbabilityMeasure Q] {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) {ℓ : Ξ → ℝ} (hℓ : Integrable ℓ Q) :
    cvar Q ε ℓ = ProbabilityTheory.rvExpectedShortfall Q (1 - ε) ℓ := by
  rw [cvar_apply]
  exact (isLeast_range_cvarObj hε hℓ).csInf_eq

/-- **Nemirovski–Shapiro CVaR-to-chance bound**: if `Q` is a probability measure,
`ε ∈ Set.Ioo 0 1`, and `ℓ : Ξ → ℝ` is measurable and `Q`-integrable with `cvar Q ε ℓ ≤ 0`, then
`1 - ε ≤ Q.real {ξ | ℓ ξ ≤ 0}`. -/
theorem prob_le_zero_ge_one_sub_of_cvar_nonpos {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {ℓ : Ξ → ℝ} (hℓ_meas : Measurable ℓ)
    (hℓ_int : Integrable ℓ Q) (hcvar : cvar Q ε ℓ ≤ 0) :
    1 - ε ≤ Q.real {ξ | ℓ ξ ≤ 0} := by
  by_contra hlt
  push Not at hlt
  have hm_le : MeasurableSet {ξ | ℓ ξ ≤ 0} := measurableSet_le hℓ_meas measurable_const
  have hcompl : {ξ | ℓ ξ ≤ 0}ᶜ = {ξ | 0 < ℓ ξ} := by ext ξ; simp
  have hpos_gt : ε < Q.real {ξ | 0 < ℓ ξ} := by
    have h1 : Q.real {ξ | 0 < ℓ ξ} = 1 - Q.real {ξ | ℓ ξ ≤ 0} := by
      rw [← hcompl, measureReal_compl hm_le, probReal_univ]
    linarith
  let A : ℕ → Set Ξ := fun n ↦ {ξ | ((n : ℝ) + 1)⁻¹ ≤ ℓ ξ}
  have hmA : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_le measurable_const hℓ_meas
  have hmono : Monotone A := by
    intro m n hmn ξ hξ
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
      inv_anti₀ hm_pos (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact hle.trans hξ
  have hiUnion : (⋃ n : ℕ, A n) = {ξ | 0 < ℓ ξ} := by
    ext ξ
    simp only [mem_iUnion, mem_ofPred_eq, A]
    refine ⟨fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn, fun hξ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hξ
    exact ⟨n, by simpa only [one_div] using hn.le⟩
  have htendsto : Tendsto (fun n ↦ Q.real (A n)) atTop (𝓝 (Q.real {ξ | 0 < ℓ ξ})) := by
    have ht := (ENNReal.tendsto_toReal (measure_ne_top Q (⋃ n, A n))).comp
      (tendsto_measure_iUnion_atTop hmono)
    simpa only [Measure.real, Function.comp_def, hiUnion] using ht
  obtain ⟨n, hn⟩ := ((htendsto.eventually (Ioi_mem_nhds hpos_gt)).exists)
  set δ : ℝ := ((n : ℝ) + 1)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have h_all : ∀ τ : ℝ, δ ≤ cvarObj Q ε ℓ τ := by
    intro τ
    rw [cvarObj_apply]
    rcases le_or_gt δ τ with hδτ | hτδ
    · have hint_nn : 0 ≤ ∫ ξ, max 0 (ℓ ξ - τ) ∂Q :=
        integral_nonneg fun _ ↦ le_max_left 0 _
      have hmul_nn : 0 ≤ ε⁻¹ * ∫ ξ, max 0 (ℓ ξ - τ) ∂Q :=
        mul_nonneg (inv_nonneg.mpr hε.1.le) hint_nn
      linarith
    · have hmax_int : Integrable (fun ξ ↦ max 0 (ℓ ξ - τ)) Q :=
        (integrable_zero Ξ ℝ Q).sup (hℓ_int.sub (integrable_const τ))
      have hind_int : Integrable ((A n).indicator fun _ ↦ δ - τ) Q :=
        (integrable_const (δ - τ)).indicator (hmA n)
      have hpt : (A n).indicator (fun _ ↦ δ - τ) ≤ fun ξ ↦ max 0 (ℓ ξ - τ) := by
        intro ξ
        by_cases hξ : ξ ∈ A n
        · rw [Set.indicator_of_mem hξ]
          exact (sub_le_sub_right hξ τ).trans (le_max_right 0 (ℓ ξ - τ))
        · rw [Set.indicator_of_notMem hξ]
          exact le_max_left 0 (ℓ ξ - τ)
      have hint_ge : Q.real (A n) * (δ - τ) ≤ ∫ ξ, max 0 (ℓ ξ - τ) ∂Q := by
        have h1 := integral_mono hind_int hmax_int hpt
        rw [integral_indicator (hmA n), setIntegral_const, smul_eq_mul] at h1
        exact h1
      have hsub_pos : 0 < δ - τ := sub_pos.mpr hτδ
      have hmul1 : ε * (δ - τ) ≤ ∫ ξ, max 0 (ℓ ξ - τ) ∂Q :=
        (mul_le_mul_of_nonneg_right (le_of_lt hn) hsub_pos.le).trans hint_ge
      have hmul2 : δ - τ ≤ ε⁻¹ * ∫ ξ, max 0 (ℓ ξ - τ) ∂Q := by
        have h2 := mul_le_mul_of_nonneg_left hmul1 (inv_nonneg.mpr hε.1.le)
        rwa [inv_mul_cancel_left₀ hε.1.ne'] at h2
      linarith
  have hδ_le_cvar : δ ≤ cvar Q ε ℓ := by
    rw [cvar_apply]
    exact le_csInf ⟨cvarObj Q ε ℓ 0, 0, rfl⟩ (by rintro _ ⟨τ, rfl⟩; exact h_all τ)
  linarith

end CVaR

/-! ### Section 2: Task assignments, rewards, workloads, spread, and fairness event -/

section TaskAllocation

/-- Binary task-assignment matrices `x : Matrix I J ℝ` assigning each task `i : I` to a unique
worker `j : J`, i.e. `x i j ∈ {0, 1}` and `∑ j, x i j = 1` for every `i : I`. -/
def taskAssignmentSet (I J : Type*) [Fintype J] : Set (Matrix I J ℝ) :=
  {x | (∀ i j, x i j = 0 ∨ x i j = 1) ∧ ∀ i, ∑ j, x i j = 1}

/-- Definitional unfolding of `taskAssignmentSet`. -/
theorem taskAssignmentSet_def (I J : Type*) [Fintype J] :
    taskAssignmentSet I J = {x | (∀ i j, x i j = 0 ∨ x i j = 1) ∧ ∀ i, ∑ j, x i j = 1} := rfl

@[simp, grind =]
theorem mem_taskAssignmentSet_iff {I J : Type*} [Fintype J] {x : Matrix I J ℝ} :
    x ∈ taskAssignmentSet I J ↔
      (∀ i j, x i j = 0 ∨ x i j = 1) ∧ ∀ i, ∑ j, x i j = 1 := Iff.rfl

/-- Every entry of a feasible binary task assignment is nonnegative. -/
theorem entry_nonneg_of_mem_taskAssignmentSet {I J : Type*} [Fintype J] {x : Matrix I J ℝ}
    (hx : x ∈ taskAssignmentSet I J) (i : I) (j : J) : 0 ≤ x i j := by
  rcases hx.1 i j with h | h <;> linarith

/-- Every entry of a feasible binary task assignment is at most `1`. -/
theorem entry_le_one_of_mem_taskAssignmentSet {I J : Type*} [Fintype J] {x : Matrix I J ℝ}
    (hx : x ∈ taskAssignmentSet I J) (i : I) (j : J) : x i j ≤ 1 := by
  rcases hx.1 i j with h | h <;> linarith

/-- Whenever the worker set `J` is finite and nonempty, `taskAssignmentSet I J` is nonempty
(witnessed by assigning every task to a single worker). -/
theorem taskAssignmentSet_nonempty {I J : Type*} [Fintype J] [Nonempty J] :
    (taskAssignmentSet I J).Nonempty := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine ⟨Matrix.of fun _ j ↦ if j = j₀ then 1 else 0, ?_⟩
  simp only [mem_taskAssignmentSet_iff, Matrix.of_apply]
  exact ⟨fun _ j ↦ by by_cases h : j = j₀ <;> simp [h], fun _ ↦ by simp⟩

/-- For finite task and worker sets `I` and `J`, `taskAssignmentSet I J` is finite. -/
theorem finite_taskAssignmentSet {I J : Type*} [Finite I] [Fintype J] :
    (taskAssignmentSet I J).Finite := by
  classical
  refine (Set.finite_range
    (fun f : I → J → Bool ↦ Matrix.of fun i j ↦ if f i j then (1 : ℝ) else 0)).subset ?_
  intro x hx
  refine ⟨fun i j ↦ decide (x i j = 1), ?_⟩
  ext i j
  simp only [Matrix.of_apply]
  rcases hx.1 i j with h | h <;> simp [h]

/-- Total deterministic reward `∑ i, ∑ j, r i j * x i j` of an allocation matrix `x` under reward
matrix `r`. -/
def allocationReward {I J : Type*} [Fintype I] [Fintype J] (r x : Matrix I J ℝ) : ℝ :=
  ∑ i : I, ∑ j : J, r i j * x i j

/-- Definitional unfolding of `allocationReward`. -/
theorem allocationReward_def {I J : Type*} [Fintype I] [Fintype J] (r x : Matrix I J ℝ) :
    allocationReward r x = ∑ i : I, ∑ j : J, r i j * x i j := rfl

@[simp, grind =]
theorem allocationReward_apply {I J : Type*} [Fintype I] [Fintype J] (r x : Matrix I J ℝ) :
    allocationReward r x = ∑ i : I, ∑ j : J, r i j * x i j := rfl

/-- Total realized service time `∑ i, ξ i * x i j` assigned to worker `j` under task durations `ξ`
and allocation `x`. -/
def workerWorkload {I J : Type*} [Fintype I] (ξ : I → ℝ) (x : Matrix I J ℝ) (j : J) : ℝ :=
  ∑ i : I, ξ i * x i j

/-- Definitional unfolding of `workerWorkload`. -/
theorem workerWorkload_def {I J : Type*} [Fintype I] (ξ : I → ℝ) (x : Matrix I J ℝ) (j : J) :
    workerWorkload ξ x j = ∑ i : I, ξ i * x i j := rfl

@[simp, grind =]
theorem workerWorkload_apply {I J : Type*} [Fintype I] (ξ : I → ℝ) (x : Matrix I J ℝ) (j : J) :
    workerWorkload ξ x j = ∑ i : I, ξ i * x i j := rfl

/-- Pairwise workload difference `∑ i, ξ i * (x i j - x i j')` between workers `j` and `j'` under
service-time vector `ξ` and allocation `x`. -/
def workloadDiff {I J : Type*} [Fintype I] (ξ : I → ℝ) (x : Matrix I J ℝ) (j j' : J) : ℝ :=
  ∑ i : I, ξ i * (x i j - x i j')

/-- Definitional unfolding of `workloadDiff`. -/
theorem workloadDiff_def {I J : Type*} [Fintype I] (ξ : I → ℝ) (x : Matrix I J ℝ) (j j' : J) :
    workloadDiff ξ x j j' = ∑ i : I, ξ i * (x i j - x i j') := rfl

@[simp, grind =]
theorem workloadDiff_apply {I J : Type*} [Fintype I] (ξ : I → ℝ) (x : Matrix I J ℝ) (j j' : J) :
    workloadDiff ξ x j j' = ∑ i : I, ξ i * (x i j - x i j') := rfl

/-- `workloadDiff ξ x j j'` equals `workerWorkload ξ x j - workerWorkload ξ x j'`. -/
theorem workloadDiff_eq_sub {I J : Type*} [Fintype I] (ξ : I → ℝ) (x : Matrix I J ℝ) (j j' : J) :
    workloadDiff ξ x j j' = workerWorkload ξ x j - workerWorkload ξ x j' := by
  simp only [workloadDiff_apply, workerWorkload_apply, mul_sub, Finset.sum_sub_distrib]

/-- The workload difference between any worker `j` and itself vanishes. -/
@[grind =]
theorem workloadDiff_self {I J : Type*} [Fintype I] (ξ : I → ℝ) (x : Matrix I J ℝ) (j : J) :
    workloadDiff ξ x j j = 0 := by
  simp

/-- Antisymmetry of `workloadDiff` upon swapping workers `j` and `j'`. -/
theorem workloadDiff_swap {I J : Type*} [Fintype I] (ξ : I → ℝ) (x : Matrix I J ℝ) (j j' : J) :
    workloadDiff ξ x j j' = -workloadDiff ξ x j' j := by
  rw [workloadDiff_eq_sub, workloadDiff_eq_sub, neg_sub]

/-- Total workload spread `max_j T_j - min_j T_j` across a nonempty finite worker set `J` under
realized task service times `ξ` and allocation `x`. -/
def workloadSpread {I J : Type*} [Fintype I] [Fintype J] [Nonempty J] (ξ : I → ℝ)
    (x : Matrix I J ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (workerWorkload ξ x) -
    Finset.univ.inf' Finset.univ_nonempty (workerWorkload ξ x)

/-- Definitional unfolding of `workloadSpread`. -/
theorem workloadSpread_def {I J : Type*} [Fintype I] [Fintype J] [Nonempty J] (ξ : I → ℝ)
    (x : Matrix I J ℝ) :
    workloadSpread ξ x =
      Finset.univ.sup' Finset.univ_nonempty (workerWorkload ξ x) -
        Finset.univ.inf' Finset.univ_nonempty (workerWorkload ξ x) := rfl

@[simp, grind =]
theorem workloadSpread_apply {I J : Type*} [Fintype I] [Fintype J] [Nonempty J] (ξ : I → ℝ)
    (x : Matrix I J ℝ) :
    workloadSpread ξ x =
      Finset.univ.sup' Finset.univ_nonempty (workerWorkload ξ x) -
        Finset.univ.inf' Finset.univ_nonempty (workerWorkload ξ x) := rfl

/-- The workload spread across workers is always nonnegative. -/
theorem workloadSpread_nonneg {I J : Type*} [Fintype I] [Fintype J] [Nonempty J] (ξ : I → ℝ)
    (x : Matrix I J ℝ) : 0 ≤ workloadSpread ξ x := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  rw [workloadSpread_apply, sub_nonneg]
  exact (Finset.inf'_le (workerWorkload ξ x) (Finset.mem_univ j₀)).trans
    (Finset.le_sup' (workerWorkload ξ x) (Finset.mem_univ j₀))

/-- Bounding the maximum-minus-minimum workload spread by `Δ` is equivalent to bounding every
pairwise absolute workload difference `|workloadDiff ξ x j j'|` by `Δ`. -/
theorem workloadSpread_le_iff {I J : Type*} [Fintype I] [Fintype J] [Nonempty J] (ξ : I → ℝ)
    (x : Matrix I J ℝ) (Δ : ℝ) :
    workloadSpread ξ x ≤ Δ ↔ ∀ j j' : J, |workloadDiff ξ x j j'| ≤ Δ := by
  rw [workloadSpread_apply, sub_le_iff_le_add, Finset.sup'_le_iff]
  refine ⟨fun h j j' ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj := h j (Finset.mem_univ j)
    have hj' := h j' (Finset.mem_univ j')
    have hinf_j := Finset.inf'_le (workerWorkload ξ x) (Finset.mem_univ j)
    have hinf_j' := Finset.inf'_le (workerWorkload ξ x) (Finset.mem_univ j')
    rw [workloadDiff_eq_sub, abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hle : workerWorkload ξ x j - Δ ≤
        Finset.univ.inf' Finset.univ_nonempty (workerWorkload ξ x) := by
      rw [Finset.le_inf'_iff]
      intro j' _
      have hjj' := (abs_le.mp (h j j')).2
      rw [workloadDiff_eq_sub] at hjj'
      linarith
    linarith

/-- The joint workload-fairness event `{ξ | ∀ j j' : J, |workloadDiff ξ x j j'| ≤ Δ}` of
service-time realizations under which all pairwise worker workload differences are at most `Δ`. -/
def workloadFairEvent {I J : Type*} [Fintype I] (x : Matrix I J ℝ) (Δ : ℝ) : Set (I → ℝ) :=
  {ξ | ∀ j j' : J, |workloadDiff ξ x j j'| ≤ Δ}

/-- Definitional unfolding of `workloadFairEvent`. -/
theorem workloadFairEvent_def {I J : Type*} [Fintype I] (x : Matrix I J ℝ) (Δ : ℝ) :
    workloadFairEvent x Δ = {ξ | ∀ j j' : J, |workloadDiff ξ x j j'| ≤ Δ} := rfl

@[simp, grind =]
theorem mem_workloadFairEvent_iff {I J : Type*} [Fintype I] {x : Matrix I J ℝ} {Δ : ℝ}
    {ξ : I → ℝ} :
    ξ ∈ workloadFairEvent x Δ ↔ ∀ j j' : J, |workloadDiff ξ x j j'| ≤ Δ := Iff.rfl

/-- For finite task and worker sets `I` and `J`, `workloadFairEvent x Δ` is Borel measurable on
`I → ℝ`. -/
theorem measurableSet_workloadFairEvent {I J : Type*} [Fintype I] [Finite J] (x : Matrix I J ℝ)
    (Δ : ℝ) : MeasurableSet (workloadFairEvent x Δ) := by
  have heq : workloadFairEvent x Δ = ⋂ j : J, ⋂ j' : J, {ξ | |workloadDiff ξ x j j'| ≤ Δ} := by
    ext ξ; simp
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun j' ↦ ?_
  have hcont : Continuous fun ξ : I → ℝ ↦ |workloadDiff ξ x j j'| := by
    simp only [workloadDiff_apply]
    fun_prop
  exact measurableSet_le hcont.measurable measurable_const

/-- Decomposition of `ξ ∈ workloadFairEvent x Δ` into the two signed linear inequalities
`workloadDiff ξ x j j' - Δ ≤ 0` and `-workloadDiff ξ x j j' - Δ ≤ 0` for each worker pair
`(j, j')`. -/
theorem mem_workloadFairEvent_iff_linear {I J : Type*} [Fintype I] {x : Matrix I J ℝ} {Δ : ℝ}
    {ξ : I → ℝ} :
    ξ ∈ workloadFairEvent x Δ ↔
      ∀ j j' : J, workloadDiff ξ x j j' - Δ ≤ 0 ∧ -workloadDiff ξ x j j' - Δ ≤ 0 := by
  rw [mem_workloadFairEvent_iff]
  refine ⟨fun h j j' ↦ ?_, fun h j j' ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := abs_le.mp (h j j')
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h₁, h₂⟩ := h j j'
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- On a nonempty finite worker set `J`, `ξ ∈ workloadFairEvent x Δ` is equivalent to the spread
bound `workloadSpread ξ x ≤ Δ`. -/
theorem mem_workloadFairEvent_iff_spread_le {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {x : Matrix I J ℝ} {Δ : ℝ} {ξ : I → ℝ} :
    ξ ∈ workloadFairEvent x Δ ↔ workloadSpread ξ x ≤ Δ :=
  (workloadSpread_le_iff ξ x Δ).symm

end TaskAllocation

/-! ### Section 2–3: Stochastic fairness JCC, row-major `Fin (2 * nJ ^ 2)` bridge, and ICCs -/

section StochasticFairness

/-- Stochastic joint fairness feasibility: under service-time measure `P`, the joint fairness event
`workloadFairEvent x Δ` holds with real measure at least `1 - ε`. -/
def IsStochasticFairFeasible {I J : Type*} [Fintype I] (P : Measure (I → ℝ)) (Δ ε : ℝ)
    (x : Matrix I J ℝ) : Prop :=
  1 - ε ≤ P.real (workloadFairEvent x Δ)

/-- Definitional unfolding of `IsStochasticFairFeasible`. -/
theorem isStochasticFairFeasible_def {I J : Type*} [Fintype I] (P : Measure (I → ℝ)) (Δ ε : ℝ)
    (x : Matrix I J ℝ) :
    IsStochasticFairFeasible P Δ ε x ↔ 1 - ε ≤ P.real (workloadFairEvent x Δ) := Iff.rfl

@[simp, grind =]
theorem isStochasticFairFeasible_iff {I J : Type*} [Fintype I] {P : Measure (I → ℝ)} {Δ ε : ℝ}
    {x : Matrix I J ℝ} :
    IsStochasticFairFeasible P Δ ε x ↔ 1 - ε ≤ P.real (workloadFairEvent x Δ) := Iff.rfl

/-- Optimality predicate for the stochastic fairness-constrained task allocation problem: `x` is a
binary task assignment satisfying the joint fairness chance constraint at `(Δ, ε)` and maximizing
`allocationReward r` among all such assignments. -/
def IsStochasticFairOptimal {I J : Type*} [Fintype I] [Fintype J] (P : Measure (I → ℝ))
    (r : Matrix I J ℝ) (Δ ε : ℝ) (x : Matrix I J ℝ) : Prop :=
  x ∈ taskAssignmentSet I J ∧ IsStochasticFairFeasible P Δ ε x ∧
    ∀ x' ∈ taskAssignmentSet I J, IsStochasticFairFeasible P Δ ε x' →
      allocationReward r x' ≤ allocationReward r x

/-- Definitional unfolding of `IsStochasticFairOptimal`. -/
theorem isStochasticFairOptimal_def {I J : Type*} [Fintype I] [Fintype J] (P : Measure (I → ℝ))
    (r : Matrix I J ℝ) (Δ ε : ℝ) (x : Matrix I J ℝ) :
    IsStochasticFairOptimal P r Δ ε x ↔
      x ∈ taskAssignmentSet I J ∧ IsStochasticFairFeasible P Δ ε x ∧
        ∀ x' ∈ taskAssignmentSet I J, IsStochasticFairFeasible P Δ ε x' →
          allocationReward r x' ≤ allocationReward r x := Iff.rfl

@[simp, grind =]
theorem isStochasticFairOptimal_iff {I J : Type*} [Fintype I] [Fintype J] {P : Measure (I → ℝ)}
    {r : Matrix I J ℝ} {Δ ε : ℝ} {x : Matrix I J ℝ} :
    IsStochasticFairOptimal P r Δ ε x ↔
      x ∈ taskAssignmentSet I J ∧ IsStochasticFairFeasible P Δ ε x ∧
        ∀ x' ∈ taskAssignmentSet I J, IsStochasticFairFeasible P Δ ε x' →
          allocationReward r x' ≤ allocationReward r x := Iff.rfl

private lemma row_major_lt_sq {nJ : ℕ} (j j' : Fin nJ) : j.1 * nJ + j'.1 < nJ ^ 2 := by
  calc j.1 * nJ + j'.1
    _ < j.1 * nJ + nJ := Nat.add_lt_add_left j'.isLt _
    _ = (j.1 + 1) * nJ := (Nat.succ_mul j.1 nJ).symm
    _ ≤ nJ * nJ := Nat.mul_le_mul_right nJ (Nat.succ_le_of_lt j.isLt)
    _ = nJ ^ 2 := (sq nJ).symm

/-- Explicit row-major equivalence between the two signed blocks of worker pairs
`(Fin nJ × Fin nJ) ⊕ (Fin nJ × Fin nJ)` and `Fin (2 * nJ ^ 2)`, mapping `.inl (j, j')` to
`j.1 * nJ + j'.1` and `.inr (j, j')` to `nJ ^ 2 + j.1 * nJ + j'.1`. -/
def finWorkloadIdxEquiv (nJ : ℕ) :
    (Fin nJ × Fin nJ) ⊕ (Fin nJ × Fin nJ) ≃ Fin (2 * nJ ^ 2) where
  toFun
    | .inl (j, j') => ⟨j.1 * nJ + j'.1, by
        have h := row_major_lt_sq j j'; omega⟩
    | .inr (j, j') => ⟨nJ ^ 2 + j.1 * nJ + j'.1, by
        have h := row_major_lt_sq j j'; omega⟩
  invFun k :=
    have hnJ : 0 < nJ := by
      rcases Nat.eq_zero_or_pos nJ with rfl | h
      · exact False.elim (by simpa using k.isLt)
      · exact h
    if hk : k.1 < nJ ^ 2 then
      .inl (⟨k.1 / nJ, (Nat.div_lt_iff_lt_mul hnJ).mpr (by simpa only [sq] using hk)⟩,
        ⟨k.1 % nJ, Nat.mod_lt k.1 hnJ⟩)
    else
      let m := k.1 - nJ ^ 2
      have hm : m < nJ ^ 2 := by omega
      .inr (⟨m / nJ, (Nat.div_lt_iff_lt_mul hnJ).mpr (by simpa only [sq] using hm)⟩,
        ⟨m % nJ, Nat.mod_lt m hnJ⟩)
  left_inv := by
    rintro (⟨j, j'⟩ | ⟨j, j'⟩)
    · have hlt : j.1 * nJ + j'.1 < nJ ^ 2 := row_major_lt_sq j j'
      have hnJ : 0 < nJ := Nat.zero_le j.1 |>.trans_lt j.isLt
      simp only [hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq]
      refine ⟨Fin.ext ?_, Fin.ext ?_⟩
      · calc (j.1 * nJ + j'.1) / nJ
          _ = (j'.1 + nJ * j.1) / nJ := by rw [Nat.add_comm, Nat.mul_comm]
          _ = j'.1 / nJ + j.1 := Nat.add_mul_div_left j'.1 j.1 hnJ
          _ = j.1 := by rw [Nat.div_eq_of_lt j'.isLt, Nat.zero_add]
      · calc (j.1 * nJ + j'.1) % nJ
          _ = (j'.1 + nJ * j.1) % nJ := by rw [Nat.add_comm, Nat.mul_comm]
          _ = j'.1 % nJ := Nat.add_mul_mod_self_left j'.1 nJ j.1
          _ = j'.1 := Nat.mod_eq_of_lt j'.isLt
    · have hlt : j.1 * nJ + j'.1 < nJ ^ 2 := row_major_lt_sq j j'
      have hnlt : ¬ nJ ^ 2 + j.1 * nJ + j'.1 < nJ ^ 2 := by omega
      have hsub : nJ ^ 2 + j.1 * nJ + j'.1 - nJ ^ 2 = j.1 * nJ + j'.1 := by omega
      have hnJ : 0 < nJ := Nat.zero_le j.1 |>.trans_lt j.isLt
      simp only [hnlt, ↓reduceDIte, hsub, Sum.inr.injEq, Prod.mk.injEq]
      refine ⟨Fin.ext ?_, Fin.ext ?_⟩
      · calc (j.1 * nJ + j'.1) / nJ
          _ = (j'.1 + nJ * j.1) / nJ := by rw [Nat.add_comm, Nat.mul_comm]
          _ = j'.1 / nJ + j.1 := Nat.add_mul_div_left j'.1 j.1 hnJ
          _ = j.1 := by rw [Nat.div_eq_of_lt j'.isLt, Nat.zero_add]
      · calc (j.1 * nJ + j'.1) % nJ
          _ = (j'.1 + nJ * j.1) % nJ := by rw [Nat.add_comm, Nat.mul_comm]
          _ = j'.1 % nJ := Nat.add_mul_mod_self_left j'.1 nJ j.1
          _ = j'.1 := Nat.mod_eq_of_lt j'.isLt
  right_inv k := by
    by_cases hk : k.1 < nJ ^ 2
    · simp only [hk, ↓reduceDIte]
      refine Fin.ext ?_
      simpa only [Nat.mul_comm] using Nat.div_add_mod k.1 nJ
    · simp only [hk, ↓reduceDIte]
      refine Fin.ext ?_
      dsimp only
      have hdm : (k.1 - nJ ^ 2) / nJ * nJ + (k.1 - nJ ^ 2) % nJ = k.1 - nJ ^ 2 := by
        simpa only [Nat.mul_comm] using Nat.div_add_mod (k.1 - nJ ^ 2) nJ
      rw [Nat.add_assoc, hdm]
      omega

/-- Row-major value formula of `finWorkloadIdxEquiv` on the positive-sign block `.inl (j, j')`. -/
theorem finWorkloadIdxEquiv_apply_inl (nJ : ℕ) (j j' : Fin nJ) :
    finWorkloadIdxEquiv nJ (.inl (j, j')) =
      ⟨j.1 * nJ + j'.1, by have h := row_major_lt_sq j j'; omega⟩ := rfl

/-- Row-major value formula of `finWorkloadIdxEquiv` on the negative-sign block `.inr (j, j')`. -/
theorem finWorkloadIdxEquiv_apply_inr (nJ : ℕ) (j j' : Fin nJ) :
    finWorkloadIdxEquiv nJ (.inr (j, j')) =
      ⟨nJ ^ 2 + j.1 * nJ + j'.1, by have h := row_major_lt_sq j j'; omega⟩ := rfl

@[simp, grind =]
theorem val_finWorkloadIdxEquiv_inl (nJ : ℕ) (j j' : Fin nJ) :
    (finWorkloadIdxEquiv nJ (.inl (j, j'))).1 = j.1 * nJ + j'.1 := rfl

@[simp, grind =]
theorem val_finWorkloadIdxEquiv_inr (nJ : ℕ) (j j' : Fin nJ) :
    (finWorkloadIdxEquiv nJ (.inr (j, j'))).1 = nJ ^ 2 + j.1 * nJ + j'.1 := rfl

/-- Inverse formula for `(finWorkloadIdxEquiv nJ).symm k` on the first block `k.1 < nJ ^ 2`. -/
theorem finWorkloadIdxEquiv_symm_apply_of_lt {nJ : ℕ} (k : Fin (2 * nJ ^ 2)) (hk : k.1 < nJ ^ 2) :
    (finWorkloadIdxEquiv nJ).symm k =
      have hnJ : 0 < nJ := by
        rcases Nat.eq_zero_or_pos nJ with rfl | h
        · exact False.elim (by simp at hk)
        · exact h
      .inl (⟨k.1 / nJ, (Nat.div_lt_iff_lt_mul hnJ).mpr (by simpa only [sq] using hk)⟩,
        ⟨k.1 % nJ, Nat.mod_lt k.1 hnJ⟩) := by
  simp [finWorkloadIdxEquiv, hk]

/-- Inverse formula for `(finWorkloadIdxEquiv nJ).symm k` on the second block `nJ ^ 2 ≤ k.1`. -/
theorem finWorkloadIdxEquiv_symm_apply_of_le {nJ : ℕ} (k : Fin (2 * nJ ^ 2)) (hk : nJ ^ 2 ≤ k.1) :
    (finWorkloadIdxEquiv nJ).symm k =
      have hnJ : 0 < nJ := by
        rcases Nat.eq_zero_or_pos nJ with rfl | h
        · exact False.elim (by have := k.isLt; simp at this)
        · exact h
      have hm : k.1 - nJ ^ 2 < nJ ^ 2 := by omega
      .inr (⟨(k.1 - nJ ^ 2) / nJ,
          (Nat.div_lt_iff_lt_mul hnJ).mpr (by simpa only [sq] using hm)⟩,
        ⟨(k.1 - nJ ^ 2) % nJ, Nat.mod_lt (k.1 - nJ ^ 2) hnJ⟩) := by
  have hnlt : ¬ k.1 < nJ ^ 2 := not_lt.mpr hk
  simp [finWorkloadIdxEquiv, hnlt]

/-- Unscaled linear fairness constraint family indexed by `k : Fin (2 * nJ ^ 2)`, evaluating to
`workloadDiff ξ x j j' - Δ` on `.inl (j, j')` and `-workloadDiff ξ x j j' - Δ` on `.inr (j, j')`
under `(finWorkloadIdxEquiv nJ).symm k`. -/
def unscaledWorkloadConstraintFin {I : Type*} [Fintype I] {nJ : ℕ} (Δ : ℝ)
    (k : Fin (2 * nJ ^ 2)) (x : Matrix I (Fin nJ) ℝ) (ξ : I → ℝ) : ℝ :=
  match (finWorkloadIdxEquiv nJ).symm k with
  | .inl (j, j') => workloadDiff ξ x j j' - Δ
  | .inr (j, j') => -workloadDiff ξ x j j' - Δ

/-- Definitional unfolding of `unscaledWorkloadConstraintFin`. -/
theorem unscaledWorkloadConstraintFin_def {I : Type*} [Fintype I] {nJ : ℕ} (Δ : ℝ)
    (k : Fin (2 * nJ ^ 2)) (x : Matrix I (Fin nJ) ℝ) (ξ : I → ℝ) :
    unscaledWorkloadConstraintFin Δ k x ξ =
      match (finWorkloadIdxEquiv nJ).symm k with
      | .inl (j, j') => workloadDiff ξ x j j' - Δ
      | .inr (j, j') => -workloadDiff ξ x j j' - Δ := rfl

@[simp, grind =]
theorem unscaledWorkloadConstraintFin_apply_inl {I : Type*} [Fintype I] {nJ : ℕ} (Δ : ℝ)
    (j j' : Fin nJ) (x : Matrix I (Fin nJ) ℝ) (ξ : I → ℝ) :
    unscaledWorkloadConstraintFin Δ (finWorkloadIdxEquiv nJ (.inl (j, j'))) x ξ =
      workloadDiff ξ x j j' - Δ := by
  simp [unscaledWorkloadConstraintFin]

@[simp, grind =]
theorem unscaledWorkloadConstraintFin_apply_inr {I : Type*} [Fintype I] {nJ : ℕ} (Δ : ℝ)
    (j j' : Fin nJ) (x : Matrix I (Fin nJ) ℝ) (ξ : I → ℝ) :
    unscaledWorkloadConstraintFin Δ (finWorkloadIdxEquiv nJ (.inr (j, j'))) x ξ =
      -workloadDiff ξ x j j' - Δ := by
  simp [unscaledWorkloadConstraintFin]

/-- The `ChanceConstrained.jointSatisfiedEvent` of the `2 * nJ ^ 2` linear constraints
`unscaledWorkloadConstraintFin Δ` coincides with `workloadFairEvent x Δ`. -/
theorem jointSatisfiedEvent_unscaledWorkloadConstraintFin {I : Type*} [Fintype I] {nJ : ℕ}
    (Δ : ℝ) (x : Matrix I (Fin nJ) ℝ) :
    ChanceConstrained.jointSatisfiedEvent (unscaledWorkloadConstraintFin Δ) x =
      workloadFairEvent x Δ := by
  ext ξ
  rw [mem_jointSatisfiedEvent_iff, jointSatisfied_iff,
    ← (finWorkloadIdxEquiv nJ).forall_congr_right, Sum.forall, Prod.forall, Prod.forall,
    mem_workloadFairEvent_iff_linear]
  simp only [unscaledWorkloadConstraintFin_apply_inl, unscaledWorkloadConstraintFin_apply_inr]
  exact ⟨fun ⟨h₁, h₂⟩ j j' ↦ ⟨h₁ j j', h₂ j j'⟩,
    fun h ↦ ⟨fun j j' ↦ (h j j').1, fun j j' ↦ (h j j').2⟩⟩

/-- Stochastic fairness feasibility over `Fin nJ` workers is equivalent to
`ChanceConstrained.IsMeasureJCCFeasible` for `unscaledWorkloadConstraintFin Δ`. -/
theorem isStochasticFairFeasible_iff_isMeasureJCCFeasible {I : Type*} [Fintype I] {nJ : ℕ}
    (P : Measure (I → ℝ)) (Δ ε : ℝ) (x : Matrix I (Fin nJ) ℝ) :
    IsStochasticFairFeasible P Δ ε x ↔
      ChanceConstrained.IsMeasureJCCFeasible P (unscaledWorkloadConstraintFin Δ) ε x := by
  rw [isStochasticFairFeasible_iff, isMeasureJCCFeasible_iff,
    jointSatisfiedEvent_unscaledWorkloadConstraintFin]

/-- Empirical violation rate bridge: for `nJ ≠ 0` workers, the empirical joint-constraint violation
rate `ChanceConstrained.sampleJCCViolationRate` of `unscaledWorkloadConstraintFin Δ` over `samples`
equals the fraction of scenarios whose workload spread strictly exceeds `Δ`. -/
theorem sampleJCCViolationRate_unscaledWorkloadConstraintFin {I : Type*} [Fintype I]
    {nJ n : ℕ} [NeZero nJ] (Δ : ℝ) (x : Matrix I (Fin nJ) ℝ) (samples : Fin n → (I → ℝ)) :
    ChanceConstrained.sampleJCCViolationRate (unscaledWorkloadConstraintFin Δ) x samples =
      (n : ℝ)⁻¹ * ∑ s : Fin n, if Δ < workloadSpread (samples s) x then (1 : ℝ) else 0 := by
  rw [sampleJCCViolationRate_def, jointSatisfiedEvent_unscaledWorkloadConstraintFin]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  by_cases h : workloadSpread (samples s) x ≤ Δ
  · have hmem : samples s ∈ workloadFairEvent x Δ := mem_workloadFairEvent_iff_spread_le.mpr h
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem),
      eq_comm, ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr h hlt).elim]
  · have hnmem : samples s ∉ workloadFairEvent x Δ :=
      mt mem_workloadFairEvent_iff_spread_le.mp h
    rw [Set.indicator_of_mem (Set.mem_compl hnmem), Pi.one_apply,
      eq_comm, ite_eq_left_iff.mpr fun hnlt ↦ (hnlt (lt_of_not_ge h)).elim]

/-- Individual pairwise fairness chance-constraint feasibility: for every pair `(j, j')` of workers,
`workloadDiff ξ x j j' ≤ Δ` holds with probability at least `1 - ε₁ j j'` and
`workloadDiff ξ x j' j ≤ Δ` holds with probability at least `1 - ε₂ j j'`. -/
def IsIndividualFairFeasible {I J : Type*} [Fintype I] (P : Measure (I → ℝ)) (Δ : ℝ)
    (ε₁ ε₂ : Matrix J J ℝ) (x : Matrix I J ℝ) : Prop :=
  ∀ j j' : J,
    1 - ε₁ j j' ≤ P.real {ξ | workloadDiff ξ x j j' ≤ Δ} ∧
    1 - ε₂ j j' ≤ P.real {ξ | workloadDiff ξ x j' j ≤ Δ}

/-- Definitional unfolding of `IsIndividualFairFeasible`. -/
theorem isIndividualFairFeasible_def {I J : Type*} [Fintype I] (P : Measure (I → ℝ)) (Δ : ℝ)
    (ε₁ ε₂ : Matrix J J ℝ) (x : Matrix I J ℝ) :
    IsIndividualFairFeasible P Δ ε₁ ε₂ x ↔
      ∀ j j' : J,
        1 - ε₁ j j' ≤ P.real {ξ | workloadDiff ξ x j j' ≤ Δ} ∧
        1 - ε₂ j j' ≤ P.real {ξ | workloadDiff ξ x j' j ≤ Δ} := Iff.rfl

@[simp, grind =]
theorem isIndividualFairFeasible_iff {I J : Type*} [Fintype I] {P : Measure (I → ℝ)} {Δ : ℝ}
    {ε₁ ε₂ : Matrix J J ℝ} {x : Matrix I J ℝ} :
    IsIndividualFairFeasible P Δ ε₁ ε₂ x ↔
      ∀ j j' : J,
        1 - ε₁ j j' ≤ P.real {ξ | workloadDiff ξ x j j' ≤ Δ} ∧
        1 - ε₂ j j' ≤ P.real {ξ | workloadDiff ξ x j' j ≤ Δ} := Iff.rfl

/-- **Bonferroni sum-budget sufficiency**: under a probability measure `P`, if `x` satisfies the
individual pairwise fairness chance constraints with risk budgets `ε₁, ε₂` satisfying
`∑ j, ∑ j', (ε₁ j j' + ε₂ j j') ≤ ε`, then `x` satisfies the joint stochastic fairness constraint
at level `ε`. -/
theorem isStochasticFairFeasible_of_individual_bonferroni {I J : Type*} [Fintype I] [Fintype J]
    (P : Measure (I → ℝ)) [IsProbabilityMeasure P] {Δ ε : ℝ} {ε₁ ε₂ : Matrix J J ℝ}
    {x : Matrix I J ℝ} (hsum : ∑ j : J, ∑ j' : J, (ε₁ j j' + ε₂ j j') ≤ ε)
    (hind : IsIndividualFairFeasible P Δ ε₁ ε₂ x) :
    IsStochasticFairFeasible P Δ ε x := by
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let x' : Matrix I (Fin (Fintype.card J)) ℝ := x.submatrix id e.symm
  have hdiff : ∀ (ξ : I → ℝ) (j₁ j₂ : Fin (Fintype.card J)),
      workloadDiff ξ x' j₁ j₂ = workloadDiff ξ x (e.symm j₁) (e.symm j₂) := by
    intro ξ j₁ j₂
    rfl
  have hev : workloadFairEvent x' Δ = workloadFairEvent x Δ := by
    ext ξ
    simp only [mem_workloadFairEvent_iff, hdiff]
    exact ⟨fun h j j' ↦ by simpa using h (e j) (e j'), fun h j₁ j₂ ↦ h (e.symm j₁) (e.symm j₂)⟩
  let εs : Fin (2 * Fintype.card J ^ 2) → ℝ := fun k ↦
    match (finWorkloadIdxEquiv (Fintype.card J)).symm k with
    | .inl (j₁, j₂) => ε₁ (e.symm j₁) (e.symm j₂)
    | .inr (j₁, j₂) => ε₂ (e.symm j₁) (e.symm j₂)
  have hmeas : ∀ k, MeasurableSet {ξ | unscaledWorkloadConstraintFin Δ k x' ξ ≤ 0} := by
    intro k
    have hcont : Continuous fun ξ : I → ℝ ↦ unscaledWorkloadConstraintFin Δ k x' ξ := by
      rw [← (finWorkloadIdxEquiv (Fintype.card J)).apply_symm_apply k]
      rcases (finWorkloadIdxEquiv (Fintype.card J)).symm k with ⟨j₁, j₂⟩ | ⟨j₁, j₂⟩ <;>
        simp only [unscaledWorkloadConstraintFin_apply_inl,
          unscaledWorkloadConstraintFin_apply_inr, workloadDiff_apply] <;>
        fun_prop
    exact measurableSet_le hcont.measurable measurable_const
  have hsum_k : ∑ k, εs k ≤ ε := by
    have heq : ∑ k, εs k = ∑ j : J, ∑ j' : J, (ε₁ j j' + ε₂ j j') := by
      rw [← (finWorkloadIdxEquiv (Fintype.card J)).sum_comp, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [εs, Equiv.symm_apply_apply]
      have hs₁ : (∑ j₁, ∑ j₂, ε₁ (e.symm j₁) (e.symm j₂)) = ∑ j, ∑ j', ε₁ j j' :=
        e.symm.sum_comp (fun j ↦ ∑ j₂, ε₁ j (e.symm j₂)) |>.trans
          (Finset.sum_congr rfl fun j _ ↦ e.symm.sum_comp (fun j' ↦ ε₁ j j'))
      have hs₂ : (∑ j₁, ∑ j₂, ε₂ (e.symm j₁) (e.symm j₂)) = ∑ j, ∑ j', ε₂ j j' :=
        e.symm.sum_comp (fun j ↦ ∑ j₂, ε₂ j (e.symm j₂)) |>.trans
          (Finset.sum_congr rfl fun j _ ↦ e.symm.sum_comp (fun j' ↦ ε₂ j j'))
      rw [hs₁, hs₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_add_distrib).symm
    exact heq.trans_le hsum
  have hicc : ∀ k, 1 - εs k ≤ P.real {ξ | unscaledWorkloadConstraintFin Δ k x' ξ ≤ 0} := by
    intro k
    rw [← (finWorkloadIdxEquiv (Fintype.card J)).apply_symm_apply k]
    rcases (finWorkloadIdxEquiv (Fintype.card J)).symm k with ⟨j₁, j₂⟩ | ⟨j₁, j₂⟩
    · simp only [εs, Equiv.symm_apply_apply, unscaledWorkloadConstraintFin_apply_inl, hdiff,
        sub_nonpos]
      exact (hind (e.symm j₁) (e.symm j₂)).1
    · simp only [εs, Equiv.symm_apply_apply, unscaledWorkloadConstraintFin_apply_inr, hdiff]
      have hset : {ξ | -workloadDiff ξ x (e.symm j₁) (e.symm j₂) - Δ ≤ 0} =
          {ξ | workloadDiff ξ x (e.symm j₂) (e.symm j₁) ≤ Δ} := by
        ext ξ
        simp only [mem_ofPred_eq]
        rw [workloadDiff_swap ξ x (e.symm j₁) (e.symm j₂), neg_neg]
        constructor <;> intro h <;> linarith
      rw [hset]
      exact (hind (e.symm j₁) (e.symm j₂)).2
  have hjcc :=
    PaperLib.ChanceConstrained.isMeasureJCCFeasible_of_bonferroni P hmeas hsum_k hicc
  have hsf' : IsStochasticFairFeasible P Δ ε x' :=
    (isStochasticFairFeasible_iff_isMeasureJCCFeasible P Δ ε x').mpr hjcc
  rw [isStochasticFairFeasible_iff] at hsf' ⊢
  rwa [hev] at hsf'

/-- **Bonferroni sum-budget guarantee**: under a probability measure `P`, if `x` satisfies the
individual pairwise fairness chance constraints with risk budgets `ε₁, ε₂`, then `x` satisfies the
joint stochastic fairness constraint at tolerance `∑ j : J, ∑ j' : J, (ε₁ j j' + ε₂ j j')`. -/
theorem isStochasticFairFeasible_sum_of_individual {I J : Type*} [Fintype I] [Fintype J]
    (P : Measure (I → ℝ)) [IsProbabilityMeasure P] {Δ : ℝ} {ε₁ ε₂ : Matrix J J ℝ}
    {x : Matrix I J ℝ} (hind : IsIndividualFairFeasible P Δ ε₁ ε₂ x) :
    IsStochasticFairFeasible P Δ (∑ j : J, ∑ j' : J, (ε₁ j j' + ε₂ j j')) x :=
  isStochasticFairFeasible_of_individual_bonferroni P le_rfl hind

/-- **Uniform Bonferroni split**: on a nonempty finite worker set `J` under a probability measure
`P`, if `x` satisfies the individual pairwise fairness chance constraints with common per-constraint
tolerance `ε / (2 * (Fintype.card J : ℝ) ^ 2)`, then `x` is joint stochastic fairness-feasible at
risk tolerance `ε`. -/
theorem isStochasticFairFeasible_of_uniform_individual {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] (P : Measure (I → ℝ)) [IsProbabilityMeasure P] {Δ ε : ℝ} {x : Matrix I J ℝ}
    (hind : IsIndividualFairFeasible P Δ
      (Matrix.of fun _ _ ↦ ε / (2 * (Fintype.card J : ℝ) ^ 2))
      (Matrix.of fun _ _ ↦ ε / (2 * (Fintype.card J : ℝ) ^ 2)) x) :
    IsStochasticFairFeasible P Δ ε x := by
  refine isStochasticFairFeasible_of_individual_bonferroni P ?_ hind
  have hcard : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by field_simp [hcard]; ring)

/-- For finite `I`, nonempty finite `J`, and reward matrix `r`, `allocationReward r` attains its
maximum on `taskAssignmentSet I J`. -/
theorem exists_allocationReward_max_on_taskAssignmentSet {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] (r : Matrix I J ℝ) :
    ∃ x_max ∈ taskAssignmentSet I J,
      ∀ x ∈ taskAssignmentSet I J, allocationReward r x ≤ allocationReward r x_max := by
  classical
  have hne : (finite_taskAssignmentSet (I := I) (J := J)).toFinset.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := taskAssignmentSet_nonempty (I := I) (J := J)
    exact ⟨x₀, Set.Finite.mem_toFinset _ |>.mpr hx₀⟩
  obtain ⟨x_max, hx_mem, hx_max⟩ :=
    (finite_taskAssignmentSet (I := I) (J := J)).toFinset.exists_max_image
      (allocationReward r) hne
  exact ⟨x_max, (Set.Finite.mem_toFinset _).mp hx_mem, fun x hx ↦
    hx_max x ((Set.Finite.mem_toFinset _).mpr hx)⟩

end StochasticFairness

end Papers.arxiv_2103_04166
