module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Carruth, Maximilian F. Eggl, Charles
   Fefferman, Clarence W. Rowley, Melanie Weber, "Controlling unknown linear dynamics with
   bounded multiplicative regret", arXiv:2109.06350, https://arxiv.org/abs/2109.06350, DOI:
   https://doi.org/10.4171/rmi/1377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06350.ErrataCounterexamples
public import Papers.arxiv_2109_06350.PrelimExitBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Preliminary Epoch Cost and Small-Drift Exit-Time Bounds

Formalization of the stabilizing-regime epoch cost bound (``) and
small-drift exit-time concentration (``) from Section 3 of
`arXiv:2109.06350` (Jacob Carruth, Maximilian F. Eggl, Charles Fefferman, Clarence W. Rowley,
Melanie Weber, *"Controlling Unknown Linear Dynamics with Bounded Multiplicative Regret"*):

1. **Joint gain measurability**: `measurableSet_epochOccurs_inter_gains_stopped` and
   `epochStateInitPath_sq_of_occurs`.
2. **Stabilizing-regime epoch cost bound (``)**:
   `setLIntegral_epochCostENN_le`, `setLIntegral_epochCostENN_le_mul`, and `cond_epochCostENN_le`,
   showing that whenever an event `A` keeps `(a + m) / 2 ≤ epochGainVar a W k ≤ M` on
   `A ∩ epochOccurs T a W k` (`m > 0`, `M ≥ 0`), the expected epoch cost satisfies
   $$\int_A S_{k-1}(a)\,dP
     \le \frac{2(1 + T)(1 + M^2)(1 + q_{k-1}^2)}{m}\,P(A \cap E_{k-1}).$$
3. **Small-drift upper-control exit-time concentration (``)**:
   * `prob_postExitTime_le_tPrime_le` and `prob_tDoublePrime_le_postExitTime_le` on the Brownian
     kernel `C(ℝ≥0, ℝ)`.
   * `prob_postExitTime_mem_Ioo_of_small_uc` and `prob_condEpochTime_mem_Ioo_of_small_uc` (repaired
     Part 1 with strict `(t0 : ℝ) + t' < T`, matching the exact negation of
     `lem_prob_small_uc_1_counterexample`).
   * `prob_postExitTime_lt_of_small_uc` and `measure_inter_epochOccurs_of_small_uc` (Part 2 for
     `(T : ℝ) ≤ t0 + t'`).

## Main declarations

* `Papers.arxiv_2109_06350.measurableSet_epochOccurs_inter_gains_stopped`
* `Papers.arxiv_2109_06350.epochStateInitPath_sq_of_occurs`
* `Papers.arxiv_2109_06350.setLIntegral_epochCostENN_le`
* `Papers.arxiv_2109_06350.setLIntegral_epochCostENN_le_mul`
* `Papers.arxiv_2109_06350.cond_epochCostENN_le`
* `Papers.arxiv_2109_06350.prob_postExitTime_le_tPrime_le`
* `Papers.arxiv_2109_06350.prob_tDoublePrime_le_postExitTime_le`
* `Papers.arxiv_2109_06350.prob_postExitTime_mem_Ioo_of_small_uc`
* `Papers.arxiv_2109_06350.prob_condEpochTime_mem_Ioo_of_small_uc`
* `Papers.arxiv_2109_06350.prob_postExitTime_lt_of_small_uc`
* `Papers.arxiv_2109_06350.measure_inter_epochOccurs_of_small_uc`

## Source correspondence

* `bounded_regret.tex`:
  * Section 3, ``: `setLIntegral_epochCostENN_le`,
    `setLIntegral_epochCostENN_le_mul`, `cond_epochCostENN_le`.
  * Section 3, ``: `prob_postExitTime_le_tPrime_le`,
    `prob_tDoublePrime_le_postExitTime_le`, `prob_postExitTime_mem_Ioo_of_small_uc`,
    `prob_condEpochTime_mem_Ioo_of_small_uc`, `prob_postExitTime_lt_of_small_uc`,
    `measure_inter_epochOccurs_of_small_uc`.

## Formalization Notes

See `README.md#formalization-notes` for `` (1) at the boundary
$\tilde{t} + t' = T$. Part 1 is proved under the sharp strict hypothesis `(t0 : ℝ) + t' < T`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2109_06350

/-! ### 1. Joint Gain Measurability and Initial-State Square Helpers -/

section Helpers

/-- Measurability of
`epochOccurs T a W k ∩ {ω | (epochGainVar a W k ω, epochPrevGainVar a W k ω) ∈ S}`
in the bounded stopped $\sigma$-algebra `(isStoppingTime_epochBoundedStop ...).measurableSpace`. -/
theorem measurableSet_epochOccurs_inter_gains_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet[(isStoppingTime_epochBoundedStop hW_adp hW_cont T a k).measurableSpace]
      (epochOccurs T a W k ∩
        {ω | (epochGainVar a W k ω, epochPrevGainVar a W k ω) ∈ S}) := by
  classical
  have h1 := measurable_ite_epochOccurs_epochGainVar hW_adp hW_cont T a k
  have h2 := measurable_ite_epochOccurs_epochPrevGainVar hW_adp hW_cont T a k
  have heq : epochOccurs T a W k ∩
        {ω | (epochGainVar a W k ω, epochPrevGainVar a W k ω) ∈ S} =
      epochOccurs T a W k ∩
        ((fun ω ↦ (if ω ∈ epochOccurs T a W k then epochGainVar a W k ω else 0,
          if ω ∈ epochOccurs T a W k then epochPrevGainVar a W k ω else 0)) ⁻¹' S) := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
    exact ⟨fun ⟨hocc, hmem⟩ ↦ ⟨hocc, by simpa [hocc] using hmem⟩,
      fun ⟨hocc, hmem⟩ ↦ ⟨hocc, by simpa [hocc] using hmem⟩⟩
  rw [heq]
  exact (measurableSet_epochOccurs_stopped hW_adp hW_cont T a k).inter (hS.preimage (h1.prodMk h2))

/-- On `ω ∈ epochOccurs T a W k`, the initial-state square `epochStateInitPath a (W · ω) k ^ 2`
equals `epochLevel ((k : ℤ) - 1) ^ 2` for every `k : ℕ`. -/
theorem epochStateInitPath_sq_of_occurs {Ω : Type*} {T : ℝ≥0} {a : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (W · ω)) {k : ℕ} {ω : Ω} (hω : ω ∈ epochOccurs T a W k) :
    epochStateInitPath a (fun s ↦ W s ω) k ^ 2 = epochLevel ((k : ℤ) - 1) ^ 2 := by
  cases k with
  | zero => simp [epochStateInitPath_zero, epochLevel_neg_one]
  | succ n =>
      rw [← sq_abs, abs_epochStateInitPath_of_occurs hcont hω]
      simp

end Helpers

/-! ### 2. Stabilizing-Regime Epoch Cost Bound (`lem:gen score f`) -/

section GenScoreF

/-- **Lemma `lem:gen score f` (integrated form over `A ∩ epochOccurs T a W k`)**: for any
`M ≥ 0`, `m > 0`, `k : ℕ`, and event `A` whose intersection with `epochOccurs T a W k` is
`hτ.measurableSpace`-measurable and implies `(a + m) / 2 ≤ a_{k-1} ≤ M`,
$$\int_A \mathrm{epochCostENN}(T, a, W, k)\,dP
  \le \frac{2(1 + T)(1 + M^2)(1 + q_{k-1}^2)}{m}\,P(A \cap E_{k-1}).$$ -/
theorem setLIntegral_epochCostENN_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m) {A : Set Ω}
    (hA_meas :
      MeasurableSet[(isStoppingTime_epochBoundedStop hW.adapted hcont T a k).measurableSpace]
        (A ∩ epochOccurs T a W k))
    (hA_lb : ∀ ω ∈ A ∩ epochOccurs T a W k, (a + m) / 2 ≤ epochGainVar a W k ω)
    (hA_ub : ∀ ω ∈ A ∩ epochOccurs T a W k, epochGainVar a W k ω ≤ M) :
    ∫⁻ ω in A, epochCostENN T a W k ω ∂P ≤
      ENNReal.ofReal (2 * (1 + (T : ℝ)) * (1 + M ^ 2) *
        (1 + epochLevel ((k : ℤ) - 1) ^ 2) / m) * P (A ∩ epochOccurs T a W k) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := epochBoundedStop T a W k
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_epochBoundedStop hW.adapted hcont T a k
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := ae_of_all P (epochBoundedStop_ne_top T a W k)
  let E : Set Ω := epochOccurs T a W k
  let B : Set Ω := A ∩ E
  have hE_amb : MeasurableSet E :=
    hτ.measurableSpace_le _ (measurableSet_epochOccurs_stopped hW.adapted hcont T a k)
  have hB_amb : MeasurableSet B := hτ.measurableSpace_le _ hA_meas
  have hA_sub : A ⊆ B ∪ Eᶜ := fun ω hω ↦ by
    by_cases hE : ω ∈ E
    · exact Or.inl ⟨hω, hE⟩
    · exact Or.inr hE
  have hdisj : Disjoint B Eᶜ := disjoint_compl_right.mono_left inter_subset_right
  have hzero_compl : ∫⁻ ω in Eᶜ, epochCostENN T a W k ω ∂P = 0 := by
    refine setLIntegral_eq_zero hE_amb.compl fun ω hω ↦ ?_
    apply epochCostENN_eq_zero_of_ge
    change ω ∉ epochOccurs T a W k at hω
    rw [epochOccurs_def, mem_ofPred_eq, not_lt] at hω
    exact hω
  have hreduce : ∫⁻ ω in A, epochCostENN T a W k ω ∂P ≤
      ∫⁻ ω in B, epochCostENN T a W k ω ∂P := by
    calc ∫⁻ ω in A, epochCostENN T a W k ω ∂P
        ≤ ∫⁻ ω in B ∪ Eᶜ, epochCostENN T a W k ω ∂P := lintegral_mono_set hA_sub
      _ = (∫⁻ ω in B, epochCostENN T a W k ω ∂P) +
            ∫⁻ ω in Eᶜ, epochCostENN T a W k ω ∂P := by
            rw [Measure.restrict_union hdisj hE_amb.compl, lintegral_add_measure]
      _ = ∫⁻ ω in B, epochCostENN T a W k ω ∂P := by rw [hzero_compl, add_zero]
  have hfact := setLIntegral_epochCostENN_eq hW hcont T a k (A := B) inter_subset_right hA_meas
  have hbrown := isBrownianReal_eval_map_shiftedPath hW hcont hτ hτ_fin
  have hpt : ∀ ω ∈ B,
      ∫⁻ γ, postEpochCostENN (T - (τ ω).untopD 0) a (epochGainVar a W k ω)
          (epochStateInitPath a (fun s ↦ W s ω) k) k γ
        ∂(P.map (shiftedPath W τ hcont)) ≤
        ENNReal.ofReal (2 * (1 + (T : ℝ)) * (1 + M ^ 2) *
          (1 + epochLevel ((k : ℤ) - 1) ^ 2) / m) := by
    intro ω hω
    let g := epochGainVar a W k ω
    let y₀ := epochStateInitPath a (fun s ↦ W s ω) k
    have hg_lb : (a + m) / 2 ≤ g := hA_lb ω hω
    have hg_ub : g ≤ M := hA_ub ω hω
    have hg_nn : 0 ≤ g := epochGainVar_nonneg a hcont k ω
    have hb_le : a - 2 * g ≤ -m := by linarith
    have hb_neg : a - 2 * g < 0 := by linarith
    have hkern := lintegral_postEpochCostENN_le_of_neg hbrown.2.2 (T - (τ ω).untopD 0) y₀ k hb_neg
    refine hkern.trans (ENNReal.ofReal_le_ofReal ?_)
    have hctrl_le : 1 + (-2 * g) ^ 2 ≤ 4 * (1 + M ^ 2) := by
      have hg2 : g ^ 2 ≤ M ^ 2 := by nlinarith
      linarith
    have hy0_sq : y₀ ^ 2 = epochLevel ((k : ℤ) - 1) ^ 2 :=
      epochStateInitPath_sq_of_occurs hcont hω.2
    have hrem_le : ((T - (τ ω).untopD 0 : ℝ≥0) : ℝ) ≤ (T : ℝ) :=
      NNReal.coe_le_coe.mpr tsub_le_self
    have hq_nn : 0 ≤ epochLevel ((k : ℤ) - 1) ^ 2 := sq_nonneg _
    have hnum_le : y₀ ^ 2 + ((T - (τ ω).untopD 0 : ℝ≥0) : ℝ) ≤
        (1 + (T : ℝ)) * (1 + epochLevel ((k : ℤ) - 1) ^ 2) := by
      rw [hy0_sq]
      nlinarith [T.coe_nonneg]
    have hden_ge : 2 * m ≤ 2 * -(a - 2 * g) := by linarith
    have hnum_nn : 0 ≤ y₀ ^ 2 + ((T - (τ ω).untopD 0 : ℝ≥0) : ℝ) := by positivity
    have hfrac_le : (y₀ ^ 2 + ((T - (τ ω).untopD 0 : ℝ≥0) : ℝ)) / (2 * -(a - 2 * g)) ≤
        ((1 + (T : ℝ)) * (1 + epochLevel ((k : ℤ) - 1) ^ 2)) / (2 * m) := by
      calc (y₀ ^ 2 + ((T - (τ ω).untopD 0 : ℝ≥0) : ℝ)) / (2 * -(a - 2 * g))
          ≤ (y₀ ^ 2 + ((T - (τ ω).untopD 0 : ℝ≥0) : ℝ)) / (2 * m) :=
              div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge
        _ ≤ ((1 + (T : ℝ)) * (1 + epochLevel ((k : ℤ) - 1) ^ 2)) / (2 * m) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
    calc (1 + (-2 * g) ^ 2) *
          ((y₀ ^ 2 + ((T - (τ ω).untopD 0 : ℝ≥0) : ℝ)) / (2 * -(a - 2 * g)))
        ≤ (4 * (1 + M ^ 2)) *
            (((1 + (T : ℝ)) * (1 + epochLevel ((k : ℤ) - 1) ^ 2)) / (2 * m)) :=
          mul_le_mul hctrl_le hfrac_le (div_nonneg hnum_nn (by linarith)) (by positivity)
      _ = 2 * (1 + (T : ℝ)) * (1 + M ^ 2) * (1 + epochLevel ((k : ℤ) - 1) ^ 2) / m := by ring
  calc ∫⁻ ω in A, epochCostENN T a W k ω ∂P
      ≤ ∫⁻ ω in B, epochCostENN T a W k ω ∂P := hreduce
    _ = ∫⁻ ω in B, ∫⁻ γ,
          postEpochCostENN (T - (τ ω).untopD 0) a (epochGainVar a W k ω)
            (epochStateInitPath a (fun s ↦ W s ω) k) k γ
          ∂(P.map (shiftedPath W τ hcont)) ∂P := hfact
    _ ≤ ∫⁻ _ in B, ENNReal.ofReal (2 * (1 + (T : ℝ)) * (1 + M ^ 2) *
          (1 + epochLevel ((k : ℤ) - 1) ^ 2) / m) ∂P := setLIntegral_mono' hB_amb hpt
    _ = ENNReal.ofReal (2 * (1 + (T : ℝ)) * (1 + M ^ 2) *
          (1 + epochLevel ((k : ℤ) - 1) ^ 2) / m) * P B := setLIntegral_const B _

/-- Corollary of `setLIntegral_epochCostENN_le` bounding `P (A ∩ epochOccurs T a W k) ≤ P A`. -/
theorem setLIntegral_epochCostENN_le_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m) {A : Set Ω}
    (hA_meas :
      MeasurableSet[(isStoppingTime_epochBoundedStop hW.adapted hcont T a k).measurableSpace]
        (A ∩ epochOccurs T a W k))
    (hA_lb : ∀ ω ∈ A ∩ epochOccurs T a W k, (a + m) / 2 ≤ epochGainVar a W k ω)
    (hA_ub : ∀ ω ∈ A ∩ epochOccurs T a W k, epochGainVar a W k ω ≤ M) :
    ∫⁻ ω in A, epochCostENN T a W k ω ∂P ≤
      ENNReal.ofReal (2 * (1 + (T : ℝ)) * (1 + M ^ 2) *
        (1 + epochLevel ((k : ℤ) - 1) ^ 2) / m) * P A :=
  (setLIntegral_epochCostENN_le hW hcont T a k hM hm hA_meas hA_lb hA_ub).trans
    (mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) bot_le)

/-- **Lemma `lem:gen score f` (conditional expectation form)**: conditional on `A`,
$$\mathbb{E}\bigl[\mathrm{epochCostENN}(T, a, W, k) \bigm| A\bigr]
  \le \frac{2(1 + T)(1 + M^2)(1 + q_{k-1}^2)}{m}.$$ -/
theorem cond_epochCostENN_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m) {A : Set Ω}
    (hA_meas :
      MeasurableSet[(isStoppingTime_epochBoundedStop hW.adapted hcont T a k).measurableSpace]
        (A ∩ epochOccurs T a W k))
    (hA_lb : ∀ ω ∈ A ∩ epochOccurs T a W k, (a + m) / 2 ≤ epochGainVar a W k ω)
    (hA_ub : ∀ ω ∈ A ∩ epochOccurs T a W k, epochGainVar a W k ω ≤ M) :
    ∫⁻ ω, epochCostENN T a W k ω ∂(P[|A]) ≤
      ENNReal.ofReal (2 * (1 + (T : ℝ)) * (1 + M ^ 2) *
        (1 + epochLevel ((k : ℤ) - 1) ^ 2) / m) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [ProbabilityTheory.cond, lintegral_smul_measure]
  have hmul := setLIntegral_epochCostENN_le_mul hW hcont T a k hM hm hA_meas hA_lb hA_ub
  by_cases hA0 : P A = 0
  · rw [hA0, mul_zero, nonpos_iff_eq_zero] at hmul
    simp [hA0, hmul]
  · have hA_top : P A ≠ ⊤ := measure_ne_top P A
    calc (P A)⁻¹ * ∫⁻ ω in A, epochCostENN T a W k ω ∂P
        ≤ (P A)⁻¹ * (ENNReal.ofReal (2 * (1 + (T : ℝ)) * (1 + M ^ 2) *
            (1 + epochLevel ((k : ℤ) - 1) ^ 2) / m) * P A) := by gcongr
      _ = ENNReal.ofReal (2 * (1 + (T : ℝ)) * (1 + M ^ 2) *
            (1 + epochLevel ((k : ℤ) - 1) ^ 2) / m) * ((P A)⁻¹ * P A) := by ring
      _ = ENNReal.ofReal (2 * (1 + (T : ℝ)) * (1 + M ^ 2) *
            (1 + epochLevel ((k : ℤ) - 1) ^ 2) / m) := by
          rw [ENNReal.inv_mul_cancel hA0 hA_top, mul_one]

end GenScoreF

/-! ### 3. Small-Drift Upper-Control Exit-Time Concentration (`lem: prob-small-uc`) -/

section ProbSmallUc

private lemma drift_ge_half_of_le_quarter {a a0 : ℝ} (_ha : 0 < a) (ha0 : a0 ≤ a / 4) :
    a / 2 ≤ a - 2 * a0 := by linarith

private lemma tPrime_pos {a a0 δ : ℝ} (ha : 0 < a) (ha0 : a0 ≤ a / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < (Real.log 2 - Real.log (1 + δ)) / (a - 2 * a0) := by
  have hb : 0 < a - 2 * a0 := by linarith
  have hlog : Real.log (1 + δ) < Real.log 2 :=
    Real.log_lt_log (by linarith) (by linarith)
  exact div_pos (sub_pos.mpr hlog) hb

private lemma tDoublePrime_pos {a a0 δ : ℝ} (ha : 0 < a) (ha0 : a0 ≤ a / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < (Real.log 2 - Real.log (1 - δ)) / (a - 2 * a0) := by
  have hb : 0 < a - 2 * a0 := by linarith
  have hlog : Real.log (1 - δ) < Real.log 2 :=
    Real.log_lt_log (by linarith) (by linarith)
  exact div_pos (sub_pos.mpr hlog) hb

private lemma exp_neg_mul_tPrime {a a0 δ : ℝ} (ha : 0 < a) (ha0 : a0 ≤ a / 4)
    (hδ0 : 0 < δ) :
    Real.exp (-(a - 2 * a0) * ((Real.log 2 - Real.log (1 + δ)) / (a - 2 * a0))) =
      (1 + δ) / 2 := by
  have hb : a - 2 * a0 ≠ 0 := by linarith
  have harg : -(a - 2 * a0) * ((Real.log 2 - Real.log (1 + δ)) / (a - 2 * a0)) =
      Real.log ((1 + δ) / 2) := by
    rw [Real.log_div (by linarith) two_ne_zero]
    field_simp [hb]
    ring
  rw [harg, Real.exp_log (by linarith)]

private lemma exp_neg_mul_tDoublePrime {a a0 δ : ℝ} (ha : 0 < a) (ha0 : a0 ≤ a / 4)
    (hδ1 : δ < 1) :
    Real.exp (-(a - 2 * a0) * ((Real.log 2 - Real.log (1 - δ)) / (a - 2 * a0))) =
      (1 - δ) / 2 := by
  have hb : a - 2 * a0 ≠ 0 := by linarith
  have harg : -(a - 2 * a0) * ((Real.log 2 - Real.log (1 - δ)) / (a - 2 * a0)) =
      Real.log ((1 - δ) / 2) := by
    rw [Real.log_div (by linarith) two_ne_zero]
    field_simp [hb]
    ring
  rw [harg, Real.exp_log (by linarith)]

/-- **Lemma `lem: prob-small-uc` (lower exit-time tail on Brownian kernel)**: for `ν ≥ 1`, `a > 0`,
`a0 ≤ a / 4`, `0 < δ < 1`, `|y₀| = 2 ^ (ν - 1)`, and `t' = (log 2 - log (1 + δ)) / (a - 2 * a0)`,
$$\mu\bigl(\{\mathrm{postExitTime}(a, a_0, y_0, \nu) \le t'\}\bigr)
  \le 2 \exp\bigl(-\tfrac{1}{32} 2^{2\nu} a \delta^2\bigr).$$ -/
theorem prob_postExitTime_le_tPrime_le {μ : Measure C(ℝ≥0, ℝ)}
    (hB : IsBrownianReal (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) μ)
    {a a0 y₀ δ : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (ha : 0 < a) (ha0 : a0 ≤ a / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy₀ : |y₀| = (2 : ℝ) ^ (ν - 1)) :
    let t' := (Real.log 2 - Real.log (1 + δ)) / (a - 2 * a0)
    μ {γ | postExitTime a a0 y₀ ν γ ≤ (t'.toNNReal : WithTop ℝ≥0)} ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2)) := by
  intro t'
  let b : ℝ := a - 2 * a0
  let ev : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t γ ↦ γ t
  have hb_ge : a / 2 ≤ b := drift_ge_half_of_le_quarter ha ha0
  have hb_pos : 0 < b := by linarith
  have ht'_pos : 0 < t' := tPrime_pos ha ha0 hδ0 hδ1
  let t'nn : ℝ≥0 := t'.toNNReal
  have ht'_coe : (t'nn : ℝ) = t' := Real.coe_toNNReal t' ht'_pos.le
  have ht'_nn_pos : 0 < t'nn := by rw [← NNReal.coe_pos, ht'_coe]; exact ht'_pos
  let η : ℝ := (1 / 4 : ℝ) * (2 : ℝ) ^ ν * δ
  have hη : 0 < η := by positivity
  have hy₀_lt : |y₀| < (2 : ℝ) ^ ν := by
    rw [hy₀]; exact pow_lt_pow_right₀ (by norm_num) (Nat.sub_lt hν zero_lt_one)
  have hsub : {γ | postExitTime a a0 y₀ ν γ ≤ (t'nn : WithTop ℝ≥0)} ⊆
      {γ | η < processRunningMax (fun s γ' ↦ |ouNormalizedState b y₀ ev s γ'|) t'nn γ} := by
    intro γ hγ
    simp only [mem_ofPred_eq] at hγ ⊢
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hγ)
    have hd_le : d ≤ t'nn := WithTop.coe_le_coe.mp (hd ▸ hγ)
    have hd_le_real : (d : ℝ) ≤ t' := by rw [← ht'_coe]; exact NNReal.coe_le_coe.mpr hd_le
    obtain ⟨_, hlin_eq, _⟩ := abs_linSol_at_postExitTime hν hy₀_lt γ hd.symm
    have hexp_ge : (1 + δ) / 2 ≤ Real.exp (-b * (d : ℝ)) := by
      have harg : -b * t' ≤ -b * (d : ℝ) := by nlinarith
      calc (1 + δ) / 2 = Real.exp (-b * t') := (exp_neg_mul_tPrime ha ha0 hδ0).symm
        _ ≤ Real.exp (-b * (d : ℝ)) := Real.exp_le_exp.mpr harg
    have hpow_nu : (2 : ℝ) ^ ν = 2 * (2 : ℝ) ^ (ν - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hν]
    have hOU_ge : (2 : ℝ) ^ (ν - 1) * δ ≤ |ouNormalizedState b y₀ ev d γ| := by
      rw [ouNormalizedState_def]
      have hrev : |Real.exp (-b * (d : ℝ)) * linSol b y₀ (fun s ↦ γ s - γ 0) d| - |y₀| ≤
          |Real.exp (-b * (d : ℝ)) * linSol b y₀ (fun s ↦ γ s - γ 0) d - y₀| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_mul, abs_of_pos (Real.exp_pos _), hlin_eq, hy₀] at hrev
      have hprod : (1 + δ) * (2 : ℝ) ^ (ν - 1) ≤ Real.exp (-b * (d : ℝ)) * (2 : ℝ) ^ ν := by
        rw [hpow_nu]
        calc (1 + δ) * (2 : ℝ) ^ (ν - 1)
            = ((1 + δ) / 2) * (2 * (2 : ℝ) ^ (ν - 1)) := by ring
          _ ≤ Real.exp (-b * (d : ℝ)) * (2 * (2 : ℝ) ^ (ν - 1)) :=
              mul_le_mul_of_nonneg_right hexp_ge (by positivity)
      linarith
    have hOU_lt : η < |ouNormalizedState b y₀ ev d γ| := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (ν - 1) * δ := by positivity
      have hη_eq : η = (1 / 2 : ℝ) * ((2 : ℝ) ^ (ν - 1) * δ) := by
        dsimp only [η]; rw [hpow_nu]; ring
      linarith
    exact hOU_lt.trans_le (le_processRunningMax_of_mem_Icc
      (X := fun s γ' ↦ |ouNormalizedState b y₀ ev s γ'|)
      (continuous_ouNormalizedState b y₀ γ.continuous).abs ⟨zero_le, hd_le⟩)
  have hmeas : ∀ s : ℝ≥0, Measurable (ev s) := fun s ↦ ContinuousMap.measurable_eval s
  have hcont_ev : ∀ γ : C(ℝ≥0, ℝ), Continuous (fun s ↦ ev s γ) := fun γ ↦ γ.continuous
  have hrefl := measure_lt_processRunningMax_abs_ouNormalizedState_le hB.toIsPreBrownianReal
    hmeas hcont_ev hb_pos.ne' y₀ t'nn hη
  have hlaw := ouNormalizedState_hasLaw hB.toIsPreBrownianReal (ae_of_all μ hcont_ev)
    hb_pos.ne' y₀ t'nn
  have hv_pos : 0 < ouVariance b t'nn := ouVariance_pos_of_pos b ht'_nn_pos
  have htail := measure_lt_gaussianReal hv_pos hlaw hη.le
  have h2_bound : μ {γ | η < processRunningMax
        (fun s γ' ↦ |ouNormalizedState b y₀ ev s γ'|) t'nn γ} ≤
      ENNReal.ofReal (2 * Real.exp (-η ^ 2 / (2 * (ouVariance b t'nn : ℝ)))) := by
    calc μ _ ≤ 4 * μ {γ | η < ouNormalizedState b y₀ ev t'nn γ} := hrefl
      _ ≤ 4 * ENNReal.ofReal ((1 / 2 : ℝ) *
            Real.exp (-η ^ 2 / (2 * (ouVariance b t'nn : ℝ)))) := by gcongr
      _ = ENNReal.ofReal (2 * Real.exp (-η ^ 2 / (2 * (ouVariance b t'nn : ℝ)))) := by
          rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  refine (measure_mono hsub).trans (h2_bound.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))))
  have hv_lt : 2 * (ouVariance b t'nn : ℝ) ≤ 1 / b := by
    rw [coe_ouVariance_of_ne_zero hb_pos.ne']
    have heq : 2 * ((1 - Real.exp (-2 * b * (t'nn : ℝ))) / (2 * b)) =
        (1 - Real.exp (-2 * b * (t'nn : ℝ))) / b := by field_simp [hb_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-2 * b * (t'nn : ℝ))]) hb_pos.le
  have hη_sq : η ^ 2 = (1 / 16 : ℝ) * (2 : ℝ) ^ (2 * ν) * δ ^ 2 := by
    dsimp only [η]; rw [mul_pow, mul_pow, ← pow_mul, mul_comm ν 2]; ring
  have hv_pos_r : 0 < (ouVariance b t'nn : ℝ) := NNReal.coe_pos.mpr hv_pos
  have hexp : (1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2 ≤
      η ^ 2 / (2 * (ouVariance b t'nn : ℝ)) := by
    rw [hη_sq, le_div_iff₀ (by positivity)]
    calc (1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2 * (2 * (ouVariance b t'nn : ℝ))
        ≤ (1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2 * (1 / b) := by gcongr
      _ = (1 / 16 : ℝ) * (2 : ℝ) ^ (2 * ν) * δ ^ 2 * ((a / 2) / b) := by ring
      _ ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (2 * ν) * δ ^ 2 * 1 := by
          gcongr; exact (div_le_one hb_pos).mpr hb_ge
      _ = (1 / 16 : ℝ) * (2 : ℝ) ^ (2 * ν) * δ ^ 2 := mul_one _
  calc -η ^ 2 / (2 * (ouVariance b t'nn : ℝ))
      = -(η ^ 2 / (2 * (ouVariance b t'nn : ℝ))) := neg_div _ _
    _ ≤ -((1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2) := neg_le_neg hexp
    _ = -(1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2 := by ring

/-- **Lemma `lem: prob-small-uc` (upper exit-time tail on Brownian kernel)**: under the hypotheses
of `prob_postExitTime_le_tPrime_le` with `t'' = (log 2 - log (1 - δ)) / (a - 2 * a0)`,
$$\mu\bigl(\{t'' \le \mathrm{postExitTime}(a, a_0, y_0, \nu)\}\bigr)
  \le \exp\bigl(-\tfrac{1}{8} 2^{2\nu} a \delta^2\bigr).$$ -/
theorem prob_tDoublePrime_le_postExitTime_le {μ : Measure C(ℝ≥0, ℝ)}
    (hB : IsBrownianReal (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) μ)
    {a a0 y₀ δ : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (ha : 0 < a) (ha0 : a0 ≤ a / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy₀ : |y₀| = (2 : ℝ) ^ (ν - 1)) :
    let t'' := (Real.log 2 - Real.log (1 - δ)) / (a - 2 * a0)
    μ {γ | (t''.toNNReal : WithTop ℝ≥0) ≤ postExitTime a a0 y₀ ν γ} ≤
      ENNReal.ofReal (Real.exp (-(1 / 8 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2)) := by
  intro t''
  let b : ℝ := a - 2 * a0
  let ev : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t γ ↦ γ t
  have hb_ge : a / 2 ≤ b := drift_ge_half_of_le_quarter ha ha0
  have hb_pos : 0 < b := by linarith
  have ht''_pos : 0 < t'' := tDoublePrime_pos ha ha0 hδ0 hδ1
  let t''nn : ℝ≥0 := t''.toNNReal
  have ht''_coe : (t''nn : ℝ) = t'' := Real.coe_toNNReal t'' ht''_pos.le
  have ht''_nn_pos : 0 < t''nn := by rw [← NNReal.coe_pos, ht''_coe]; exact ht''_pos
  let η : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ ν * δ
  have hη_nn : 0 ≤ η := by positivity
  have hsub : {γ | (t''nn : WithTop ℝ≥0) ≤ postExitTime a a0 y₀ ν γ} ⊆
      {γ | η ≤ |ouNormalizedState b y₀ ev t''nn γ|} := by
    intro γ hγ
    simp only [mem_ofPred_eq] at hγ ⊢
    let f : ℝ≥0 → ℝ := fun r ↦ linSol b y₀ (fun s ↦ γ s - γ 0) r
    have hf_cont : Continuous f := continuous_linSol b y₀ (γ.continuous.sub continuous_const)
    have hlt : ∀ τ < t''nn, |f τ| < (2 : ℝ) ^ ν := fun τ hτ ↦ by
      have hτ_hit : (τ : WithTop ℝ≥0) < postExitTime a a0 y₀ ν γ :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hτ) hγ
      exact lt_of_not_ge (notMem_of_lt_hittingAfter hτ_hit bot_le)
    have hf_le : |f t''nn| ≤ (2 : ℝ) ^ ν := by
      have hlim : Tendsto (fun τ : ℝ≥0 ↦ |f τ|) (𝓝[<] t''nn) (𝓝 |f t''nn|) :=
        (hf_cont.abs.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have : (𝓝[<] t''nn).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht''_nn_pos⟩
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hlt τ hτ).le)
    have hexp_eq : Real.exp (-b * (t''nn : ℝ)) = (1 - δ) / 2 := by
      rw [ht''_coe]; exact exp_neg_mul_tDoublePrime ha ha0 hδ1
    have hpow_nu : (2 : ℝ) ^ ν = 2 * (2 : ℝ) ^ (ν - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hν]
    have hterm_le : |Real.exp (-b * (t''nn : ℝ)) * f t''nn| ≤ (1 - δ) * (2 : ℝ) ^ (ν - 1) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), hexp_eq]
      calc ((1 - δ) / 2) * |f t''nn|
          ≤ ((1 - δ) / 2) * (2 : ℝ) ^ ν := mul_le_mul_of_nonneg_left hf_le (by linarith)
        _ = (1 - δ) * (2 : ℝ) ^ (ν - 1) := by rw [hpow_nu]; ring
    have htri : |y₀| ≤ |Real.exp (-b * (t''nn : ℝ)) * f t''nn| +
        |ouNormalizedState b y₀ ev t''nn γ| := by
      have hy_eq : y₀ = Real.exp (-b * (t''nn : ℝ)) * f t''nn -
          ouNormalizedState b y₀ ev t''nn γ := by
        rw [ouNormalizedState_def]; dsimp only [ev, f]; ring
      conv_lhs => rw [hy_eq]
      exact abs_sub _ _
    have hη_eq : η = (2 : ℝ) ^ (ν - 1) * δ := by dsimp only [η]; rw [hpow_nu]; ring
    rw [hy₀] at htri
    linarith
  have hcont_ev : ∀ γ : C(ℝ≥0, ℝ), Continuous (fun s ↦ ev s γ) := fun γ ↦ γ.continuous
  have hlaw := ouNormalizedState_hasLaw hB.toIsPreBrownianReal (ae_of_all μ hcont_ev)
    hb_pos.ne' y₀ t''nn
  have hv_pos : 0 < ouVariance b t''nn := ouVariance_pos_of_pos b ht''_nn_pos
  have htail := measure_le_abs_gaussianReal hv_pos hlaw hη_nn
  refine (measure_mono hsub).trans (htail.trans (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr ?_)))
  have hv_lt : 2 * (ouVariance b t''nn : ℝ) ≤ 1 / b := by
    rw [coe_ouVariance_of_ne_zero hb_pos.ne']
    have heq : 2 * ((1 - Real.exp (-2 * b * (t''nn : ℝ))) / (2 * b)) =
        (1 - Real.exp (-2 * b * (t''nn : ℝ))) / b := by field_simp [hb_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-2 * b * (t''nn : ℝ))]) hb_pos.le
  have hη_sq : η ^ 2 = (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * ν) * δ ^ 2 := by
    dsimp only [η]; rw [mul_pow, mul_pow, ← pow_mul, mul_comm ν 2]; ring
  have hv_pos_r : 0 < (ouVariance b t''nn : ℝ) := NNReal.coe_pos.mpr hv_pos
  have hexp : (1 / 8 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2 ≤
      η ^ 2 / (2 * (ouVariance b t''nn : ℝ)) := by
    rw [hη_sq, le_div_iff₀ (by positivity)]
    calc (1 / 8 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2 * (2 * (ouVariance b t''nn : ℝ))
        ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2 * (1 / b) := by gcongr
      _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * ν) * δ ^ 2 * ((a / 2) / b) := by ring
      _ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * ν) * δ ^ 2 * 1 := by
          gcongr; exact (div_le_one hb_pos).mpr hb_ge
      _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * ν) * δ ^ 2 := mul_one _
  calc -η ^ 2 / (2 * (ouVariance b t''nn : ℝ))
      = -(η ^ 2 / (2 * (ouVariance b t''nn : ℝ))) := neg_div _ _
    _ ≤ -((1 / 8 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2) := neg_le_neg hexp
    _ = -(1 / 8 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2 := by ring

/-- Concentration of `postExitTime` in the open interval `(t', t'')` under Brownian measure `μ`. -/
theorem prob_postExitTime_mem_Ioo_of_small_uc {μ : Measure C(ℝ≥0, ℝ)}
    (hB : IsBrownianReal (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) μ)
    {a a0 y₀ δ : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (ha : 0 < a) (ha0 : a0 ≤ a / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy₀ : |y₀| = (2 : ℝ) ^ (ν - 1)) :
    let t' := (Real.log 2 - Real.log (1 + δ)) / (a - 2 * a0)
    let t'' := (Real.log 2 - Real.log (1 - δ)) / (a - 2 * a0)
    ENNReal.ofReal (1 - 3 * Real.exp (-(1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2)) ≤
      μ {γ | ∃ d : ℝ≥0, postExitTime a a0 y₀ ν γ = (d : WithTop ℝ≥0) ∧
        t' < (d : ℝ) ∧ (d : ℝ) < t''} := by
  intro t' t''
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have ht'_pos : 0 < t' := tPrime_pos ha ha0 hδ0 hδ1
  have ht''_pos : 0 < t'' := tDoublePrime_pos ha ha0 hδ0 hδ1
  have ht'_coe : (t'.toNNReal : ℝ) = t' := Real.coe_toNNReal t' ht'_pos.le
  have ht''_coe : (t''.toNNReal : ℝ) = t'' := Real.coe_toNNReal t'' ht''_pos.le
  let good : Set C(ℝ≥0, ℝ) :=
    {γ | ∃ d : ℝ≥0, postExitTime a a0 y₀ ν γ = (d : WithTop ℝ≥0) ∧
      t' < (d : ℝ) ∧ (d : ℝ) < t''}
  let bad1 : Set C(ℝ≥0, ℝ) := {γ | postExitTime a a0 y₀ ν γ ≤ (t'.toNNReal : WithTop ℝ≥0)}
  let bad2 : Set C(ℝ≥0, ℝ) := {γ | (t''.toNNReal : WithTop ℝ≥0) ≤ postExitTime a a0 y₀ ν γ}
  have hsub : goodᶜ ⊆ bad1 ∪ bad2 := by
    intro γ hγ
    simp only [mem_compl_iff, good, mem_ofPred_eq, not_exists, not_and] at hγ
    simp only [mem_union, bad1, bad2, mem_ofPred_eq]
    by_cases htop : postExitTime a a0 y₀ ν γ = ⊤
    · exact Or.inr (htop ▸ le_top)
    · obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp htop
      by_cases hd1 : d ≤ t'.toNNReal
      · exact Or.inl (hd ▸ WithTop.coe_le_coe.mpr hd1)
      · refine Or.inr ?_
        have hgt : t' < (d : ℝ) := by rw [← ht'_coe]; exact NNReal.coe_lt_coe.mpr (not_le.mp hd1)
        have hge : t'' ≤ (d : ℝ) := not_lt.mp (hγ d hd.symm hgt)
        rw [← hd, WithTop.coe_le_coe, ← NNReal.coe_le_coe, ht''_coe]
        exact hge
  have hbad1 := prob_postExitTime_le_tPrime_le hB hν ha ha0 hδ0 hδ1 hy₀
  have hbad2 : μ bad2 ≤
      ENNReal.ofReal (Real.exp (-(1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2)) := by
    refine (prob_tDoublePrime_le_postExitTime_le hB hν ha ha0 hδ0 hδ1 hy₀).trans ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hnn : 0 ≤ (2 : ℝ) ^ (2 * ν) * a * δ ^ 2 := by positivity
    linarith
  have hcompl : μ goodᶜ ≤
      ENNReal.ofReal (3 * Real.exp (-(1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2)) := by
    calc μ goodᶜ ≤ μ (bad1 ∪ bad2) := measure_mono hsub
      _ ≤ μ bad1 + μ bad2 := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2)) +
            ENNReal.ofReal (Real.exp (-(1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2)) :=
          add_le_add hbad1 hbad2
      _ = ENNReal.ofReal (3 * Real.exp (-(1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  rcases le_or_gt (1 - 3 * Real.exp (-(1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2)) 0 with
    hle0 | _
  · rw [ENNReal.ofReal_eq_zero.mpr hle0]; exact bot_le
  · rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one, tsub_le_iff_right]
    have hcov_u : (1 : ℝ≥0∞) ≤ μ good + μ goodᶜ := by
      rw [← measure_univ (μ := μ), ← union_compl_self good]
      exact measure_union_le _ _
    exact hcov_u.trans (add_le_add le_rfl hcompl)

/-- **Lemma `lem: prob-small-uc`, Part 1 (repaired with strict `(t0 : ℝ) + t' < T`)**:
for `ν ≥ 1`, `a > 0`, `a0 ≤ a / 4`, `0 < δ < 1`, `|y₀| = 2 ^ (ν - 1)`, and `(t0 : ℝ) + t' < T`,
$$\mu\bigl(\{t' < \mathrm{condEpochTime}(T, t_0, a, a_0, y_0, \nu, \gamma) - t_0 < t''\}\bigr)
  \ge 1 - 3 \exp\bigl(-\tfrac{1}{32} 2^{2\nu} a \delta^2\bigr).$$ -/
theorem prob_condEpochTime_mem_Ioo_of_small_uc {μ : Measure C(ℝ≥0, ℝ)}
    (hB : IsBrownianReal (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) μ)
    (h0 : ∀ᵐ γ ∂μ, γ 0 = 0) (T t0 : ℝ≥0) {a a0 y₀ δ : ℝ} {ν : ℕ} (hν : 1 ≤ ν)
    (ha : 0 < a) (ha0 : a0 ≤ a / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hy₀ : |y₀| = (2 : ℝ) ^ (ν - 1))
    (hsum : (t0 : ℝ) + (Real.log 2 - Real.log (1 + δ)) / (a - 2 * a0) < (T : ℝ)) :
    let t' := (Real.log 2 - Real.log (1 + δ)) / (a - 2 * a0)
    let t'' := (Real.log 2 - Real.log (1 - δ)) / (a - 2 * a0)
    ENNReal.ofReal (1 - 3 * Real.exp (-(1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2)) ≤
      μ {γ | t' < (condEpochTime T t0 a a0 y₀ ν (fun r ↦ γ r) : ℝ) - (t0 : ℝ) ∧
        (condEpochTime T t0 a a0 y₀ ν (fun r ↦ γ r) : ℝ) - (t0 : ℝ) < t''} := by
  intro t' t''
  have hmain := prob_postExitTime_mem_Ioo_of_small_uc hB hν ha ha0 hδ0 hδ1 hy₀
  let A₀ := {γ : C(ℝ≥0, ℝ) | ∃ d : ℝ≥0, postExitTime a a0 y₀ ν γ = (d : WithTop ℝ≥0) ∧
    t' < (d : ℝ) ∧ (d : ℝ) < t''}
  let B := {γ : C(ℝ≥0, ℝ) | t' < (condEpochTime T t0 a a0 y₀ ν (fun r ↦ γ r) : ℝ) - (t0 : ℝ) ∧
    (condEpochTime T t0 a a0 y₀ ν (fun r ↦ γ r) : ℝ) - (t0 : ℝ) < t''}
  have hsub : A₀ ∩ {γ | γ 0 = 0} ⊆ B := by
    rintro γ ⟨⟨d, hd, hd_gt, hd_lt⟩, hγ0⟩
    have hhit : hittingAfter (fun r (_ : Unit) ↦ linSol (a - 2 * a0) y₀ (fun r ↦ γ r) r)
        {x : ℝ | (2 : ℝ) ^ ν ≤ |x|} 0 () = (d : WithTop ℝ≥0) := by
      rw [postExitTime_def] at hd
      rw [mem_ofPred_eq] at hγ0
      have hfun : (fun s : ℝ≥0 ↦ γ s - γ 0) = fun r ↦ γ r := by ext s; simp [hγ0]
      rwa [hfun] at hd
    have hcond : condEpochTime T t0 a a0 y₀ ν (fun r ↦ γ r) = min (t0 + d) T := by
      rw [condEpochTime_def, hhit]
    simp only [B, mem_ofPred_eq, hcond]
    rcases le_or_gt (t0 + d) T with hle | hlt
    · rw [min_eq_left hle, NNReal.coe_add, add_sub_cancel_left]
      exact ⟨hd_gt, hd_lt⟩
    · rw [min_eq_right hlt.le]
      have hlt_real : (T : ℝ) < (t0 : ℝ) + (d : ℝ) := by exact_mod_cast hlt
      exact ⟨by linarith, by linarith⟩
  have hnull : μ {γ | γ 0 ≠ 0} = 0 := ae_iff.mp h0
  have hle : μ A₀ ≤ μ B := by
    have hcov : A₀ ⊆ (A₀ ∩ {γ | γ 0 = 0}) ∪ {γ | γ 0 ≠ 0} := fun γ hγ ↦ by
      by_cases h : γ 0 = 0
      · exact Or.inl ⟨hγ, h⟩
      · exact Or.inr h
    calc μ A₀ ≤ μ ((A₀ ∩ {γ | γ 0 = 0}) ∪ {γ | γ 0 ≠ 0}) := measure_mono hcov
      _ ≤ μ (A₀ ∩ {γ | γ 0 = 0}) + μ {γ | γ 0 ≠ 0} := measure_union_le _ _
      _ = μ (A₀ ∩ {γ | γ 0 = 0}) := by rw [hnull, add_zero]
      _ ≤ μ B := measure_mono hsub
  exact hmain.trans hle

/-- **Lemma `lem: prob-small-uc`, Part 2 (Brownian kernel)**: when `(T : ℝ) ≤ (t0 : ℝ) + t'`,
$$\mu\bigl(\{\mathrm{postExitTime}(a, a_0, y_0, \nu) < T - t_0\}\bigr)
  \le 2 \exp\bigl(-\tfrac{1}{32} 2^{2\nu} a \delta^2\bigr).$$ -/
theorem prob_postExitTime_lt_of_small_uc {μ : Measure C(ℝ≥0, ℝ)}
    (hB : IsBrownianReal (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) μ)
    (T t0 : ℝ≥0) {a a0 y₀ δ : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (ha : 0 < a) (ha0 : a0 ≤ a / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy₀ : |y₀| = (2 : ℝ) ^ (ν - 1))
    (hsum : (T : ℝ) ≤ (t0 : ℝ) + (Real.log 2 - Real.log (1 + δ)) / (a - 2 * a0)) :
    μ {γ | postExitTime a a0 y₀ ν γ < ((T - t0 : ℝ≥0) : WithTop ℝ≥0)} ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2)) := by
  let t' := (Real.log 2 - Real.log (1 + δ)) / (a - 2 * a0)
  have ht'_pos : 0 < t' := tPrime_pos ha ha0 hδ0 hδ1
  have hrem_le : T - t0 ≤ t'.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal t' ht'_pos.le]
    rcases le_or_gt t0 T with hle | hlt
    · rw [NNReal.coe_sub hle]; linarith
    · rw [tsub_eq_zero_of_le hlt.le, NNReal.coe_zero]; exact ht'_pos.le
  have hsub : {γ | postExitTime a a0 y₀ ν γ < ((T - t0 : ℝ≥0) : WithTop ℝ≥0)} ⊆
      {γ | postExitTime a a0 y₀ ν γ ≤ (t'.toNNReal : WithTop ℝ≥0)} := fun γ hγ ↦
    le_trans (le_of_lt hγ) (WithTop.coe_le_coe.mpr hrem_le)
  exact (measure_mono hsub).trans (prob_postExitTime_le_tPrime_le hB hν ha ha0 hδ0 hδ1 hy₀)

/-- **Lemma `lem: prob-small-uc`, Part 2 (integrated stopped-Markov form)**: for any continuous
filtered Brownian space `(ℱ, W, P)`, `ν ≥ 1`, `a > 0`, `0 < δ < 1`, and any
`hτ.measurableSpace`-measurable event `A ⊆ epochOccurs T a W ν` on which
`epochGainVar a W ν ω ≤ a / 4` and `(T : ℝ) ≤ t_{ν-1}(ω) + t'(a_{ν-1}(ω))`,
$$P\bigl(A \cap E_\nu\bigr)
  \le 2 \exp\bigl(-\tfrac{1}{32} 2^{2\nu} a \delta^2\bigr)\,P(A).$$ -/
theorem measure_inter_epochOccurs_of_small_uc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a δ : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (ha : 0 < a) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {A : Set Ω} (hA_sub : A ⊆ epochOccurs T a W ν)
    (hA_meas :
      MeasurableSet[(isStoppingTime_epochBoundedStop hW.adapted hcont T a ν).measurableSpace] A)
    (hA_gain : ∀ ω ∈ A, epochGainVar a W ν ω ≤ a / 4)
    (hA_time : ∀ ω ∈ A, (T : ℝ) ≤ (((epochBoundedStop T a W ν ω).untopD 0 : ℝ≥0) : ℝ) +
      (Real.log 2 - Real.log (1 + δ)) / (a - 2 * epochGainVar a W ν ω)) :
    P (A ∩ epochOccurs T a W (ν + 1)) ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2)) * P A := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := epochBoundedStop T a W ν
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_epochBoundedStop hW.adapted hcont T a ν
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := ae_of_all P (epochBoundedStop_ne_top T a W ν)
  let Z : Ω → ℝ≥0 × ℝ × ℝ := epochPreState T a W ν
  have hZ_meas : Measurable[hτ.measurableSpace] Z :=
    measurable_epochPreState hW.adapted hcont T a ν
  let S : Set ((ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ)) :=
    {q | postExitTime a q.1.2.1 q.1.2.2 ν q.2 < ((T - q.1.1 : ℝ≥0) : WithTop ℝ≥0)}
  have hS_meas : MeasurableSet S := by
    let proj3 : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) → (ℝ × ℝ) × C(ℝ≥0, ℝ) :=
      fun q ↦ ((q.1.2.1, q.1.2.2), q.2)
    have hproj3 : Measurable proj3 :=
      (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd
    have hm_exit : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
        postExitTime a q.1.2.1 q.1.2.2 ν q.2) := by
      convert (measurable_postExitTime a ν).comp hproj3
      dsimp only [Function.comp_def]
    have hm_rem : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
        ((T - q.1.1 : ℝ≥0) : WithTop ℝ≥0)) :=
      WithTop.continuous_coe.measurable.comp (measurable_const.sub measurable_fst.fst)
    exact measurableSet_lt hm_exit hm_rem
  have hbrown := isBrownianReal_eval_map_shiftedPath hW hcont hτ hτ_fin
  have hM : ∀ ω ∈ A, (P.map (shiftedPath W τ hcont)) {q | (Z ω, q) ∈ S} ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * δ ^ 2)) := by
    intro ω hω
    have hocc := hA_sub hω
    let u : ℝ≥0 := (τ ω).untopD 0
    have hy₀ : |epochStateInitPath a (fun s ↦ W s ω) ν| = (2 : ℝ) ^ (ν - 1) :=
      abs_epochStateInitPath_of_occurs_ge_one hcont hν hocc
    have hZ_eq : (Z ω).1 = u ∧ (Z ω).2.1 = epochGainVar a W ν ω ∧
        (Z ω).2.2 = epochStateInitPath a (fun s ↦ W s ω) ν := by
      simp [Z, τ, epochPreState_def, hocc, u]
    have hset_eq : {q | (Z ω, q) ∈ S} =
        {q | postExitTime a (epochGainVar a W ν ω)
          (epochStateInitPath a (fun s ↦ W s ω) ν) ν q < ((T - u : ℝ≥0) : WithTop ℝ≥0)} := by
      ext q; simp only [mem_ofPred_eq, S, hZ_eq.1, hZ_eq.2.1, hZ_eq.2.2]
    rw [hset_eq]
    exact prob_postExitTime_lt_of_small_uc hbrown.2.2 T u hν ha (hA_gain ω hω) hδ0 hδ1 hy₀
      (hA_time ω hω)
  have hbound :=
    measure_inter_le_mul_of_forall_stopped hW hcont hτ hτ_fin hZ_meas hA_meas hS_meas hM
  have heq_set : A ∩ epochOccurs T a W (ν + 1) =
      A ∩ {ω | (Z ω, shiftedPath W τ hcont ω) ∈ S} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hωA, hocc1⟩
      have hocc0 : ω ∈ epochOccurs T a W ν := hA_sub hωA
      have hZ_eq : (Z ω).1 = (τ ω).untopD 0 ∧ (Z ω).2.1 = epochGainVar a W ν ω ∧
          (Z ω).2.2 = epochStateInitPath a (fun s ↦ W s ω) ν := by
        simp [Z, τ, epochPreState_def, hocc0]
      refine ⟨hωA, ?_⟩
      simp only [S, mem_ofPred_eq, hZ_eq.1, hZ_eq.2.1, hZ_eq.2.2]
      exact (mem_epochOccurs_succ_iff_postExitTime hcont hocc0).mp hocc1
    · rintro ⟨hωA, hS⟩
      have hocc0 : ω ∈ epochOccurs T a W ν := hA_sub hωA
      have hZ_eq : (Z ω).1 = (τ ω).untopD 0 ∧ (Z ω).2.1 = epochGainVar a W ν ω ∧
          (Z ω).2.2 = epochStateInitPath a (fun s ↦ W s ω) ν := by
        simp [Z, τ, epochPreState_def, hocc0]
      simp only [S, mem_ofPred_eq, hZ_eq.1, hZ_eq.2.1, hZ_eq.2.2] at hS
      exact ⟨hωA, (mem_epochOccurs_succ_iff_postExitTime hcont hocc0).mpr hS⟩
  rwa [heq_set]

end ProbSmallUc

end Papers.arxiv_2109_06350

end
