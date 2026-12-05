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

public import Papers.arxiv_2109_06350.PrelimCostAndTimeBounds

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shared Epoch Cost, Gain-Step, and Series Helpers

Reusable infrastructure for the regime analyses (`1 ≤ a`, `|a| ≤ 1`, and `a ≤ -1`) in Sections 4--6
of `arXiv:2109.06350` (Jacob Carruth, Maximilian F. Eggl, Charles Fefferman, Clarence W. Rowley,
Melanie Weber, *"Controlling Unknown Linear Dynamics with Bounded Multiplicative Regret"*):

1. **Epoch-gain step monotonicity and joint measurability**:
   `epochGainVar_succ_ge_C1_mul`, `measurableSet_epochOccurs_inter_gain`,
   `measurableSet_epochOccurs_inter_gain_inter_prev_stopped`, and
   `measurableSet_epochOccurs_inter_gain_inter_prev`.
2. **Bounded-gain, Prologue, and Epoch-0 cost bounds**:
   `setLIntegral_epochCostENN_le_of_gain_le`, `setLIntegral_epochCostENN_le_of_gain_le_mul`,
   `epochExpectedCostENN_zero_le`, `epochExpectedCostENN_one_le`, and
   `expectedCostENN_starProcess_split`.
3. **Exponential-vs-power and `ENNReal` geometric series bounds**:
   `exp_neg_mul_le_div_sq`, `exp_neg_mul_le_div_cube`, `tsum_ofReal_div_pow_two`,
   `tsum_ofReal_div_pow_two_shift`, `tsum_ofReal_div_pow_four_succ`, and
   `tsum_ofReal_div_pow_two_double`.

## Main declarations

 * `Papers.arxiv_2109_06350.epochGainEvent`, `Papers.arxiv_2109_06350.epochRelOverEvent`
 * `Papers.arxiv_2109_06350.lintegral_cond_mul_eq_setLIntegral`
 * `Papers.arxiv_2109_06350.epochGainVar_succ_ge_C1_mul`
 * `Papers.arxiv_2109_06350.measurableSet_epochOccurs_inter_gain_inter_prev_stopped`
 * `Papers.arxiv_2109_06350.setLIntegral_epochCostENN_le_of_gain_le`
 * `Papers.arxiv_2109_06350.epochExpectedCostENN_zero_le`
 * `Papers.arxiv_2109_06350.epochExpectedCostENN_one_le`
 * `Papers.arxiv_2109_06350.expectedCostENN_starProcess_split`
 * `Papers.arxiv_2109_06350.inv_forty_lt_betaGamma_threshold`
 * `Papers.arxiv_2109_06350.exists_dyadic_ge`
 * `Papers.arxiv_2109_06350.exp_neg_mul_le_div_sq`
 * `Papers.arxiv_2109_06350.exp_neg_mul_le_div_cube`
 * `Papers.arxiv_2109_06350.tsum_ofReal_div_pow_two`
 * `Papers.arxiv_2109_06350.tsum_ofReal_div_pow_four_succ`

## Source correspondence

* `bounded_regret.tex`:
  * Section 3 (``, ``), Section 4 (``),
    Section 5 (``), Section 6 (``), and Remark
    `` (`exp(-x) ≤ C_N x^{-N}`): shared helpers above.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2109_06350

/-! ### 1. Epoch-Gain Events (`rmk: occur`), Step Monotonicity, and Stopping-Time Measurability -/

section GainAndMeasurability

/-- Epoch-gain event: epoch $\nu$ occurs (`t_\nu < T`, index `ν + 1`) and its adaptive gain
$a_\nu = \mathrm{epochGainVar}(a, W, \nu + 1)$ lies in `I`. -/
def epochGainEvent {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (ν : ℕ) (I : Set ℝ) :
    Set Ω :=
  epochOccurs T a W (ν + 1) ∩ epochGainVar a W (ν + 1) ⁻¹' I

/-- Definitional unfolding of `epochGainEvent`. -/
theorem epochGainEvent_def {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (ν : ℕ) (I : Set ℝ) :
    epochGainEvent T a W ν I =
      epochOccurs T a W (ν + 1) ∩ epochGainVar a W (ν + 1) ⁻¹' I := by rfl

/-- Membership characterization of `epochGainEvent`. -/
@[simp, grind =]
theorem mem_epochGainEvent_iff {Ω : Type*} {T : ℝ≥0} {a : ℝ} {W : ℝ≥0 → Ω → ℝ} {ν : ℕ}
    {I : Set ℝ} {ω : Ω} :
    ω ∈ epochGainEvent T a W ν I ↔
      ω ∈ epochOccurs T a W (ν + 1) ∧ epochGainVar a W (ν + 1) ω ∈ I := by rfl

/-- Inclusion `epochGainEvent T a W ν I ⊆ epochOccurs T a W (ν + 1)`. -/
theorem epochGainEvent_subset_occurs {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (ν : ℕ)
    (I : Set ℝ) :
    epochGainEvent T a W ν I ⊆ epochOccurs T a W (ν + 1) :=
  inter_subset_left

/-- Stopping-time measurability of `epochGainEvent T a W ν I` in
`(isStoppingTime_epochBoundedStop hW_adp hW_cont T a (ν + 1)).measurableSpace`. -/
theorem measurableSet_epochGainEvent_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (ν : ℕ) {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet[(isStoppingTime_epochBoundedStop hW_adp hW_cont T a (ν + 1)).measurableSpace]
      (epochGainEvent T a W ν I) :=
  measurableSet_epochOccurs_inter_gain_stopped hW_adp hW_cont T a (ν + 1) hI

/-- Ambient measurability of `epochGainEvent T a W ν I`. -/
theorem measurableSet_epochGainEvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (ν : ℕ) {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (epochGainEvent T a W ν I) :=
  (isStoppingTime_epochBoundedStop hW_adp hW_cont T a (ν + 1)).measurableSpace_le _
    (measurableSet_epochGainEvent_stopped hW_adp hW_cont T a ν hI)

/-- Joint relative-overcontrol event $(a_\nu \in A_{o,\nu}^\ell) \cap (a_{\nu-1} \in Y)$:
epoch $\nu$ occurs (`epochOccurs T a W (ν + 1)`), $a_{\nu-1} \in Y$, and
$2^\ell a_{\nu-1} \le a_\nu < 2^{\ell+1} a_{\nu-1}$. -/
def epochRelOverEvent {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (ν ℓ : ℕ) (Y : Set ℝ) :
    Set Ω :=
  epochOccurs T a W (ν + 1) ∩
    {ω | epochGainVar a W ν ω ∈ Y ∧
      (2 : ℝ) ^ ℓ * epochGainVar a W ν ω ≤ epochGainVar a W (ν + 1) ω ∧
      epochGainVar a W (ν + 1) ω < (2 : ℝ) ^ (ℓ + 1) * epochGainVar a W ν ω}

/-- Definitional unfolding of `epochRelOverEvent`. -/
theorem epochRelOverEvent_def {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (ν ℓ : ℕ)
    (Y : Set ℝ) :
    epochRelOverEvent T a W ν ℓ Y =
      epochOccurs T a W (ν + 1) ∩
        {ω | epochGainVar a W ν ω ∈ Y ∧
          (2 : ℝ) ^ ℓ * epochGainVar a W ν ω ≤ epochGainVar a W (ν + 1) ω ∧
          epochGainVar a W (ν + 1) ω < (2 : ℝ) ^ (ℓ + 1) * epochGainVar a W ν ω} := by rfl

/-- Membership characterization of `epochRelOverEvent`. -/
@[simp, grind =]
theorem mem_epochRelOverEvent_iff {Ω : Type*} {T : ℝ≥0} {a : ℝ} {W : ℝ≥0 → Ω → ℝ} {ν ℓ : ℕ}
    {Y : Set ℝ} {ω : Ω} :
    ω ∈ epochRelOverEvent T a W ν ℓ Y ↔
      ω ∈ epochOccurs T a W (ν + 1) ∧ epochGainVar a W ν ω ∈ Y ∧
        (2 : ℝ) ^ ℓ * epochGainVar a W ν ω ≤ epochGainVar a W (ν + 1) ω ∧
        epochGainVar a W (ν + 1) ω < (2 : ℝ) ^ (ℓ + 1) * epochGainVar a W ν ω := by rfl

/-- Inclusion `epochRelOverEvent T a W ν ℓ Y ⊆ epochOccurs T a W (ν + 1)`. -/
theorem epochRelOverEvent_subset_occurs {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (ν ℓ : ℕ)
    (Y : Set ℝ) :
    epochRelOverEvent T a W ν ℓ Y ⊆ epochOccurs T a W (ν + 1) :=
  inter_subset_left

/-- Stopping-time measurability of `epochRelOverEvent T a W ν ℓ Y` in
`(isStoppingTime_epochBoundedStop hW_adp hW_cont T a (ν + 1)).measurableSpace`. -/
theorem measurableSet_epochRelOverEvent_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (ν ℓ : ℕ) {Y : Set ℝ} (hY : MeasurableSet Y) :
    MeasurableSet[(isStoppingTime_epochBoundedStop hW_adp hW_cont T a (ν + 1)).measurableSpace]
      (epochRelOverEvent T a W ν ℓ Y) := by
  let S : Set (ℝ × ℝ) :=
    {p | p.2 ∈ Y ∧ (2 : ℝ) ^ ℓ * p.2 ≤ p.1 ∧ p.1 < (2 : ℝ) ^ (ℓ + 1) * p.2}
  have hS : MeasurableSet S :=
    (hY.preimage measurable_snd).inter
      ((measurableSet_le (measurable_const.mul measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_const.mul measurable_snd)))
  have heq : epochRelOverEvent T a W ν ℓ Y =
      epochOccurs T a W (ν + 1) ∩
        {ω | (epochGainVar a W (ν + 1) ω, epochPrevGainVar a W (ν + 1) ω) ∈ S} := by
    ext ω
    simp only [epochRelOverEvent_def, mem_inter_iff, mem_ofPred_eq, epochPrevGainVar_def, S]
  rw [heq]
  exact measurableSet_epochOccurs_inter_gains_stopped hW_adp hW_cont T a (ν + 1) hS

/-- Ambient measurability of `epochRelOverEvent T a W ν ℓ Y`. -/
theorem measurableSet_epochRelOverEvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (ν ℓ : ℕ) {Y : Set ℝ} (hY : MeasurableSet Y) :
    MeasurableSet (epochRelOverEvent T a W ν ℓ Y) :=
  (isStoppingTime_epochBoundedStop hW_adp hW_cont T a (ν + 1)).measurableSpace_le _
    (measurableSet_epochRelOverEvent_stopped hW_adp hW_cont T a ν ℓ hY)

/-- Exact law-of-total-expectation product identity for `ProbabilityTheory.cond`:
for any finite measure `P`, event `B`, and `f : Ω → ℝ≥0∞`,
`(∫⁻ ω, f ω ∂(P[|B])) * P B = ∫⁻ ω in B, f ω ∂P`. -/
theorem lintegral_cond_mul_eq_setLIntegral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (B : Set Ω) (f : Ω → ℝ≥0∞) :
    (∫⁻ ω, f ω ∂(P[|B])) * P B = ∫⁻ ω in B, f ω ∂P := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure]
  by_cases hB0 : P B = 0
  · have hres0 : P.restrict B = 0 := Measure.restrict_eq_zero.mpr hB0
    simp [hB0, hres0]
  · have hB_top : P B ≠ ⊤ := measure_ne_top P B
    calc ((P B)⁻¹ * ∫⁻ ω in B, f ω ∂P) * P B
        = ((P B)⁻¹ * P B) * ∫⁻ ω in B, f ω ∂P := by ring
      _ = ∫⁻ ω in B, f ω ∂P := by rw [ENNReal.inv_mul_cancel hB0 hB_top, one_mul]

/-- Whenever `1 ≤ ν` and epoch `ν` occurs (`ω ∈ epochOccurs T a W (ν + 1)`), the adaptive gain
satisfies `C1 * epochGainVar a W ν ω ≤ epochGainVar a W (ν + 1) ω`. -/
theorem epochGainVar_succ_ge_C1_mul {Ω : Type*} {T : ℝ≥0} {a : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (W · ω)) {ν : ℕ} (hν : 1 ≤ ν) {ω : Ω}
    (hω : ω ∈ epochOccurs T a W (ν + 1)) :
    C1 * epochGainVar a W ν ω ≤ epochGainVar a W (ν + 1) ω := by
  have hfin : epochStartPath a (fun s ↦ W s ω) (ν + 1) < ⊤ :=
    hω.trans (WithTop.coe_lt_top T)
  obtain ⟨_, u, d, hu, hv, hd_pos, _⟩ := epochStartPath_strict_step a (hcont ω) hfin
  have hdiff : ((WithTop.untopD (0 : ℝ≥0) (epochStartPath a (fun s ↦ W s ω) (ν + 1)) : ℝ≥0) :
        ℝ) -
      ((WithTop.untopD (0 : ℝ≥0) (epochStartPath a (fun s ↦ W s ω) ν) : ℝ≥0) : ℝ) = (d : ℝ) := by
    rw [hu, hv, WithTop.untopD_coe, WithTop.untopD_coe, NNReal.coe_add]
    ring
  rw [epochGainVar_def, epochGainVar_def, epochGainPath_succ_eq a (hcont ω) hν hfin, hdiff]
  have hterm : 0 ≤ C0 * Real.log 2 / (d : ℝ) :=
    div_nonneg (mul_nonneg C0_pos.le (Real.log_nonneg (by norm_num)))
      (NNReal.coe_pos.mpr hd_pos).le
  linarith

/-- Ambient measurability of `epochOccurs T a W k ∩ epochGainVar a W k ⁻¹' X`. -/
theorem measurableSet_epochOccurs_inter_gain {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) {X : Set ℝ} (hX : MeasurableSet X) :
    MeasurableSet (epochOccurs T a W k ∩ epochGainVar a W k ⁻¹' X) :=
  (isStoppingTime_epochBoundedStop hW_adp hW_cont T a k).measurableSpace_le _
    (measurableSet_epochOccurs_inter_gain_stopped hW_adp hW_cont T a k hX)

/-- Measurability of
`epochOccurs T a W (ν + 1) ∩ epochGainVar a W (ν + 1) ⁻¹' X ∩ epochGainVar a W ν ⁻¹' Y`
in the stopped $\sigma$-algebra `(isStoppingTime_epochBoundedStop ... (ν + 1)).measurableSpace`. -/
theorem measurableSet_epochOccurs_inter_gain_inter_prev_stopped {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (ν : ℕ) {X Y : Set ℝ} (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    MeasurableSet[(isStoppingTime_epochBoundedStop hW_adp hW_cont T a (ν + 1)).measurableSpace]
      (epochOccurs T a W (ν + 1) ∩ epochGainVar a W (ν + 1) ⁻¹' X ∩
        epochGainVar a W ν ⁻¹' Y) := by
  have heq : epochOccurs T a W (ν + 1) ∩ epochGainVar a W (ν + 1) ⁻¹' X ∩
        epochGainVar a W ν ⁻¹' Y =
      epochOccurs T a W (ν + 1) ∩
        {ω | (epochGainVar a W (ν + 1) ω, epochPrevGainVar a W (ν + 1) ω) ∈ X ×ˢ Y} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_prod, epochPrevGainVar_def]
    tauto
  rw [heq]
  exact measurableSet_epochOccurs_inter_gains_stopped hW_adp hW_cont T a (ν + 1) (hX.prod hY)

/-- Ambient measurability of
`epochOccurs T a W (ν + 1) ∩ epochGainVar a W (ν + 1) ⁻¹' X ∩ epochGainVar a W ν ⁻¹' Y`. -/
theorem measurableSet_epochOccurs_inter_gain_inter_prev {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (ν : ℕ) {X Y : Set ℝ} (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    MeasurableSet (epochOccurs T a W (ν + 1) ∩ epochGainVar a W (ν + 1) ⁻¹' X ∩
      epochGainVar a W ν ⁻¹' Y) :=
  (isStoppingTime_epochBoundedStop hW_adp hW_cont T a (ν + 1)).measurableSpace_le _
    (measurableSet_epochOccurs_inter_gain_inter_prev_stopped hW_adp hW_cont T a ν hX hY)

end GainAndMeasurability

/-! ### 2. Bounded-Gain, Prologue, and Epoch-0 `epochCostENN` Bounds -/

section BoundedGainCost

/-- Direct pathwise upper bound on `epochCostENN` when `epochGainVar a W k ω ≤ M` on
`A ∩ epochOccurs T a W k`:
$$\int_A \mathrm{epochCostENN}(T, a, W, k)\,dP
  \le T (1 + 4 M^2) 2^{2k}\,P(A \cap E_{k-1}).$$ -/
theorem setLIntegral_epochCostENN_le_of_gain_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW_adp : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) {M : ℝ} (hM : 0 ≤ M) {A : Set Ω}
    (hA_meas : MeasurableSet (A ∩ epochOccurs T a W k))
    (hA_ub : ∀ ω ∈ A ∩ epochOccurs T a W k, epochGainVar a W k ω ≤ M) :
    ∫⁻ ω in A, epochCostENN T a W k ω ∂P ≤
      ENNReal.ofReal ((T : ℝ) * (1 + 4 * M ^ 2) * (2 : ℝ) ^ (2 * k)) *
        P (A ∩ epochOccurs T a W k) := by
  let τ := epochBoundedStop T a W k
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_epochBoundedStop hW_adp hcont T a k
  let E : Set Ω := epochOccurs T a W k
  let B : Set Ω := A ∩ E
  have hE_amb : MeasurableSet E :=
    hτ.measurableSpace_le _ (measurableSet_epochOccurs_stopped hW_adp hcont T a k)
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
  let c : ℝ := (1 + 4 * M ^ 2) * (2 : ℝ) ^ (2 * k)
  have hc_nn : 0 ≤ c := by positivity
  have hpt : ∀ ω ∈ B, epochCostENN T a W k ω ≤ ENNReal.ofReal ((T : ℝ) * c) := by
    intro ω hω
    have hg_ub : epochGainVar a W k ω ≤ M := hA_ub ω hω
    have hg_nn : 0 ≤ epochGainVar a W k ω := epochGainVar_nonneg a hcont k ω
    have hg_sq : epochGainVar a W k ω ^ 2 ≤ M ^ 2 := by nlinarith
    rw [epochCostENN_def]
    have hinner : ∀ s : ℝ≥0,
        (if epochStartTime a W k ω ≤ (s : WithTop ℝ≥0) ∧
            (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω then
          ENNReal.ofReal (starStateProcess a W s ω ^ 2 + starCtrlProcess a W s ω ^ 2)
        else 0) ≤ ENNReal.ofReal c := by
      intro s
      split_ifs with hs
      · refine ENNReal.ofReal_le_ofReal ?_
        have hq_lt : |starStateProcess a W s ω| < (2 : ℝ) ^ k :=
          abs_starStatePath_lt_pow a (hcont ω) hs.2
        have hq_sq : starStateProcess a W s ω ^ 2 ≤ (2 : ℝ) ^ (2 * k) := by
          have h1 : starStateProcess a W s ω ^ 2 = |starStateProcess a W s ω| ^ 2 := (sq_abs _).symm
          have h2 : |starStateProcess a W s ω| ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by
            nlinarith [abs_nonneg (starStateProcess a W s ω)]
          have h3 : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
          linarith
        have hidx : starEpochIndex a (fun r ↦ W r ω) s = k :=
          starEpochIndex_eq_of_mem (hcont ω) hs.1 hs.2
        have hu_eq : starCtrlProcess a W s ω =
            -2 * epochGainVar a W k ω * starStateProcess a W s ω := by
          rw [starCtrlProcess_def, starCtrlPath_def, hidx, epochGainVar_def, starStateProcess_def,
            mul_assoc]
        have hsum_eq : starStateProcess a W s ω ^ 2 + starCtrlProcess a W s ω ^ 2 =
            (1 + 4 * epochGainVar a W k ω ^ 2) * starStateProcess a W s ω ^ 2 := by
          rw [hu_eq]; ring
        rw [hsum_eq]
        exact mul_le_mul (by linarith) hq_sq (sq_nonneg _) (by positivity)
      · exact bot_le
    calc ∫⁻ s in Ioc 0 T,
          (if epochStartTime a W k ω ≤ (s : WithTop ℝ≥0) ∧
              (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω then
            ENNReal.ofReal (starStateProcess a W s ω ^ 2 + starCtrlProcess a W s ω ^ 2)
          else 0) ∂nnvolume
        ≤ ∫⁻ _ in Ioc 0 T, ENNReal.ofReal c ∂nnvolume :=
            setLIntegral_mono' measurableSet_Ioc fun s _ ↦ hinner s
      _ = ENNReal.ofReal c * nnvolume (Ioc 0 T) := setLIntegral_const (Ioc 0 T) _
      _ = ENNReal.ofReal c * ENNReal.ofReal (T : ℝ) := by
            rw [nnvolume_Ioc, tsub_zero, ENNReal.ofReal_coe_nnreal]
      _ = ENNReal.ofReal ((T : ℝ) * c) := by
            rw [← ENNReal.ofReal_mul hc_nn, mul_comm]
  have hbound : ∫⁻ ω in B, epochCostENN T a W k ω ∂P ≤ ENNReal.ofReal ((T : ℝ) * c) * P B := by
    calc ∫⁻ ω in B, epochCostENN T a W k ω ∂P
        ≤ ∫⁻ _ in B, ENNReal.ofReal ((T : ℝ) * c) ∂P := setLIntegral_mono' hA_meas hpt
      _ = ENNReal.ofReal ((T : ℝ) * c) * P B := setLIntegral_const B _
  calc ∫⁻ ω in A, epochCostENN T a W k ω ∂P
      ≤ ∫⁻ ω in B, epochCostENN T a W k ω ∂P := hreduce
    _ ≤ ENNReal.ofReal ((T : ℝ) * c) * P B := hbound
    _ = ENNReal.ofReal ((T : ℝ) * (1 + 4 * M ^ 2) * (2 : ℝ) ^ (2 * k)) *
          P (A ∩ epochOccurs T a W k) := by
          rw [show (T : ℝ) * c = (T : ℝ) * (1 + 4 * M ^ 2) * (2 : ℝ) ^ (2 * k) by
            dsimp only [c]; ring]

/-- Corollary of `setLIntegral_epochCostENN_le_of_gain_le` bounding
`P (A ∩ epochOccurs T a W k) ≤ P A`. -/
theorem setLIntegral_epochCostENN_le_of_gain_le_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW_adp : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) {M : ℝ} (hM : 0 ≤ M) {A : Set Ω}
    (hA_meas : MeasurableSet (A ∩ epochOccurs T a W k))
    (hA_ub : ∀ ω ∈ A ∩ epochOccurs T a W k, epochGainVar a W k ω ≤ M) :
    ∫⁻ ω in A, epochCostENN T a W k ω ∂P ≤
      ENNReal.ofReal ((T : ℝ) * (1 + 4 * M ^ 2) * (2 : ℝ) ^ (2 * k)) * P A :=
  (setLIntegral_epochCostENN_le_of_gain_le P hW_adp hcont T a k hM hA_meas hA_ub).trans
    (mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) bot_le)

/-- Uniform Prologue expected cost bound (`k = 0`, $\nu = -1$):
`epochExpectedCostENN T a W 0 P ≤ ENNReal.ofReal (T : ℝ)`. -/
theorem epochExpectedCostENN_zero_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) :
    epochExpectedCostENN T a W 0 P ≤ ENNReal.ofReal (T : ℝ) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [epochExpectedCostENN_def, ← setLIntegral_univ]
  have hE_meas : MeasurableSet (univ ∩ epochOccurs T a W 0) := by
    rw [univ_inter]
    exact (isStoppingTime_epochBoundedStop hW.adapted hcont T a 0).measurableSpace_le _
      (measurableSet_epochOccurs_stopped hW.adapted hcont T a 0)
  have h := setLIntegral_epochCostENN_le_of_gain_le_mul P hW.adapted hcont T a 0 (M := 0) le_rfl
    hE_meas fun ω _ ↦ by rw [epochGainVar_def, epochGainPath_zero]
  refine h.trans_eq ?_
  rw [measure_univ, mul_one]
  congr 1; ring

/-- Uniform Epoch-`0` expected cost bound (`k = 1`, $\nu = 0$):
`epochExpectedCostENN T a W 1 P ≤ ENNReal.ofReal (4 * (T : ℝ))`. -/
theorem epochExpectedCostENN_one_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) :
    epochExpectedCostENN T a W 1 P ≤ ENNReal.ofReal (4 * (T : ℝ)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [epochExpectedCostENN_def, ← setLIntegral_univ]
  have hE_meas : MeasurableSet (univ ∩ epochOccurs T a W 1) := by
    rw [univ_inter]
    exact (isStoppingTime_epochBoundedStop hW.adapted hcont T a 1).measurableSpace_le _
      (measurableSet_epochOccurs_stopped hW.adapted hcont T a 1)
  have h := setLIntegral_epochCostENN_le_of_gain_le_mul P hW.adapted hcont T a 1 (M := 0) le_rfl
    hE_meas fun ω _ ↦ by rw [epochGainVar_def, epochGainPath_one]
  refine h.trans_eq ?_
  rw [measure_univ, mul_one]
  congr 1; ring

/-- Finite-prefix plus tail decomposition for `ℝ≥0∞`-valued series:
`(∑ i ∈ Finset.range k, f i) + ∑' n : ℕ, f (n + k) = ∑' n : ℕ, f n`. -/
theorem ennreal_sum_range_add_tsum_nat_add (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) + ∑' n : ℕ, f (n + k) = ∑' n : ℕ, f n := by
  induction k with
  | zero => simp
  | succ m ih =>
      have hsplit : ∑' n : ℕ, f (n + m) = f m + ∑' n : ℕ, f (n + (m + 1)) := by
        have h0 := tsum_eq_zero_add' (f := fun n ↦ f (n + m)) CompleteLattice.summable
        rw [zero_add] at h0
        exact h0.trans (congrArg (f m + ·) (tsum_congr fun n ↦ congrArg f (by omega)))
      rw [Finset.sum_range_succ, add_assoc, ← hsplit, ih]

/-- Decomposition of the total `expectedCostENN` of `(starStateProcess a W, starCtrlProcess a W)`
into Prologue (`k = 0`), Epoch `0` (`k = 1`), and Epochs `ν ≥ 1` (`k = ν + 2`). -/
theorem expectedCostENN_starProcess_split {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW_adp : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω)) (T : ℝ≥0) (a : ℝ) :
    expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P =
      epochExpectedCostENN T a W 0 P + epochExpectedCostENN T a W 1 P +
        ∑' n : ℕ, epochExpectedCostENN T a W (n + 2) P := by
  rw [expectedCostENN_starProcess_eq_tsum_epochExpectedCostENN hW_adp hcont T a,
    ← ennreal_sum_range_add_tsum_nat_add (fun k ↦ epochExpectedCostENN T a W k P) 2,
    Finset.sum_range_succ, Finset.sum_range_one]

/-- Elementary epoch-level square bound
`1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2 ≤ 2 * 2 ^ (2 * ν)` valid for all `ν : ℕ`. -/
theorem one_add_epochLevel_succ_sq_le (ν : ℕ) :
    1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2 ≤ 2 * (2 : ℝ) ^ (2 * ν) := by
  have hidx : (((ν + 1 : ℕ) : ℤ) - 1) = (ν : ℤ) := by push_cast; ring
  rw [hidx, epochLevel_natCast, ← pow_mul, mul_comm ν 2]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ν) := one_le_pow₀ (by norm_num)
  linarith

end BoundedGainCost

/-! ### 3. Dyadic Partition, Threshold, Exponential-vs-Power, and Geometric Series Bounds -/

section ExponentialVsPowerAndSeries

/-- Numerical margin `1 / 40 < 1 / (10 * C0 * log 2)` discharging the upper-gain deviation ratio
hypothesis whenever `γ(x) / β(x) ≤ 1 / 40`. -/
theorem inv_forty_lt_betaGamma_threshold :
    (1 / 40 : ℝ) < 1 / (10 * C0 * Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2_lt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  rw [C0_def]
  exact one_div_lt_one_div_of_lt (mul_pos (by norm_num) hlog2_pos) (by linarith)

/-- Dyadic bin existence: for any `0 < x` and `(2 : ℝ) ^ k₀ * x ≤ y`, there exists `ℓ ≥ k₀` with
`(2 : ℝ) ^ ℓ * x ≤ y < (2 : ℝ) ^ (ℓ + 1) * x`. -/
theorem exists_dyadic_ge {x y : ℝ} {k₀ : ℕ} (hx : 0 < x) (hy : (2 : ℝ) ^ k₀ * x ≤ y) :
    ∃ ℓ : ℕ, k₀ ≤ ℓ ∧ (2 : ℝ) ^ ℓ * x ≤ y ∧ y < (2 : ℝ) ^ (ℓ + 1) * x := by
  classical
  have hex : ∃ n : ℕ, y < (2 : ℝ) ^ (k₀ + n + 1) * x := by
    obtain ⟨m, hm⟩ := exists_nat_gt (y / x)
    refine ⟨m, ?_⟩
    have hm_lt : (m : ℝ) < (2 : ℝ) ^ (k₀ + m + 1) := by
      have hnat : m < 2 ^ (k₀ + m + 1) :=
        calc m ≤ k₀ + m + 1 := by omega
          _ < 2 ^ (k₀ + m + 1) := Nat.lt_two_pow_self
      exact_mod_cast hnat
    exact (div_lt_iff₀ hx).mp (hm.trans hm_lt)
  let n := Nat.find hex
  have hn : y < (2 : ℝ) ^ (k₀ + n + 1) * x := Nat.find_spec hex
  refine ⟨k₀ + n, Nat.le_add_right k₀ n, ?_, hn⟩
  cases h : n with
  | zero => simpa using hy
  | succ m =>
      have hlt_n : m < n := by omega
      have hmin := Nat.find_min hex hlt_n
      have heq : k₀ + m + 1 = k₀ + (m + 1) := by omega
      rw [← heq]
      exact not_lt.mp hmin

/-- Pairwise disjointness of dyadic intervals `Ico (2 ^ ℓ * x) (2 ^ (ℓ + 1) * x)` for `0 < x`. -/
theorem pairwise_disjoint_dyadic_Ico {x : ℝ} (hx : 0 < x) :
    Pairwise fun i j : ℕ ↦
      Disjoint (Ico ((2 : ℝ) ^ i * x) ((2 : ℝ) ^ (i + 1) * x))
        (Ico ((2 : ℝ) ^ j * x) ((2 : ℝ) ^ (j + 1) * x)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro y hyi hyj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hle : (2 : ℝ) ^ (i + 1) * x ≤ (2 : ℝ) ^ j * x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)) hx.le
    linarith [hyi.2, hyj.1]
  · exact hij rfl
  · have hle : (2 : ℝ) ^ (j + 1) * x ≤ (2 : ℝ) ^ i * x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)) hx.le
    linarith [hyj.2, hyi.1]

/-- Quadratic exponential-vs-power bound (`N = 2` in `exp_neg_le_factorial_div_pow`):
for `0 < c` and `0 < x`, `Real.exp (-c * x) ≤ 2 / (c ^ 2 * x ^ 2)`. -/
theorem exp_neg_mul_le_div_sq {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Real.exp (-c * x) ≤ 2 / (c ^ 2 * x ^ 2) := by
  have h := exp_neg_le_factorial_div_pow 2 (mul_pos hc hx)
  rw [show -(c * x) = -c * x by ring] at h
  refine h.trans_eq ?_
  rw [Nat.factorial_two, Nat.cast_ofNat, zpow_neg, zpow_natCast, mul_pow, ← one_div, mul_one_div]

/-- Cubic exponential-vs-power bound (`N = 3` in `exp_neg_le_factorial_div_pow`):
for `0 < c` and `0 < x`, `Real.exp (-c * x) ≤ 6 / (c ^ 3 * x ^ 3)`. -/
theorem exp_neg_mul_le_div_cube {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Real.exp (-c * x) ≤ 6 / (c ^ 3 * x ^ 3) := by
  have h := exp_neg_le_factorial_div_pow 3 (mul_pos hc hx)
  rw [show -(c * x) = -c * x by ring] at h
  refine h.trans_eq ?_
  have hf : (3 : ℕ).factorial = 6 := by decide
  rw [hf, Nat.cast_ofNat, zpow_neg, zpow_natCast, mul_pow, ← one_div, mul_one_div]

/-- General `ENNReal.ofReal` geometric series identity for ratio `r⁻¹` with `1 < r`:
$$\sum_{n=0}^{\infty} \mathrm{ofReal}\!\left(\frac{C}{r^n}\right)
  = \mathrm{ofReal}\!\left(\frac{C r}{r - 1}\right).$$ -/
theorem tsum_ofReal_div_pow {r : ℝ} (hr : 1 < r) (C : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (C / r ^ n) = ENNReal.ofReal (C * r / (r - 1)) := by
  by_cases hC : 0 ≤ C
  · have hr_pos : 0 < r := zero_lt_one.trans hr
    have hterm (n : ℕ) :
        ENNReal.ofReal (C / r ^ n) = ENNReal.ofReal C * (ENNReal.ofReal r⁻¹) ^ n := by
      rw [div_eq_mul_inv, ← inv_pow, ENNReal.ofReal_mul hC, ENNReal.ofReal_pow (by positivity)]
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : 1 - ENNReal.ofReal r⁻¹ = ENNReal.ofReal (1 - r⁻¹) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (by positivity)]
    have hinv_pos : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
    rw [hsub, ← ENNReal.ofReal_inv_of_pos hinv_pos, ← ENNReal.ofReal_mul hC]
    congr 1
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hrm1 : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'
    field_simp [hr_ne, hrm1]
  · have hC_neg : C < 0 := not_le.mp hC
    have hzero_l : ∀ n : ℕ, ENNReal.ofReal (C / r ^ n) = 0 := fun n ↦
      ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hC_neg.le (by positivity))
    have hzero_r : ENNReal.ofReal (C * r / (r - 1)) = 0 :=
      ENNReal.ofReal_eq_zero.mpr
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC_neg.le (by linarith))
          (by linarith))
    simp [hzero_l, hzero_r]

/-- Base-`2` `ENNReal.ofReal` geometric series:
$\sum_{n=0}^{\infty} \mathrm{ofReal}(C / 2^n) = \mathrm{ofReal}(2C)$. -/
theorem tsum_ofReal_div_pow_two (C : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ n) = ENNReal.ofReal (2 * C) := by
  rw [tsum_ofReal_div_pow (by norm_num : (1 : ℝ) < 2)]
  congr 1; ring

/-- Shifted base-`2` `ENNReal.ofReal` geometric series:
$\sum_{n=0}^{\infty} \mathrm{ofReal}(C / 2^{n+k}) = \mathrm{ofReal}(2C / 2^k)$. -/
theorem tsum_ofReal_div_pow_two_shift (C : ℝ) (k : ℕ) :
    ∑' n : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ (n + k)) =
      ENNReal.ofReal (2 * C / (2 : ℝ) ^ k) := by
  have heq (n : ℕ) : C / (2 : ℝ) ^ (n + k) = (C / (2 : ℝ) ^ k) / (2 : ℝ) ^ n := by
    rw [pow_add]; ring
  simp_rw [heq, tsum_ofReal_div_pow_two]
  congr 1; ring

/-- Shifted base-`4` `ENNReal.ofReal` geometric series:
$\sum_{n=0}^{\infty} \mathrm{ofReal}(C / 4^{n+1}) = \mathrm{ofReal}(C / 3)$. -/
theorem tsum_ofReal_div_pow_four_succ (C : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (C / (4 : ℝ) ^ (n + 1)) = ENNReal.ofReal (C / 3) := by
  have heq (n : ℕ) : C / (4 : ℝ) ^ (n + 1) = (C / 4) / (4 : ℝ) ^ n := by
    rw [pow_succ]; ring
  simp_rw [heq, tsum_ofReal_div_pow (by norm_num : (1 : ℝ) < 4)]
  congr 1; ring

/-- Double-exponent base-`2` `ENNReal.ofReal` geometric series:
$\sum_{n=0}^{\infty} \mathrm{ofReal}(C / 2^{2n}) = \mathrm{ofReal}(4C / 3)$. -/
theorem tsum_ofReal_div_pow_two_double (C : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ (2 * n)) = ENNReal.ofReal (4 * C / 3) := by
  have heq (n : ℕ) : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by
    rw [pow_mul]; norm_num
  simp_rw [heq, tsum_ofReal_div_pow (by norm_num : (1 : ℝ) < 4)]
  congr 1; ring

/-- Shifted double-exponent base-`2` `ENNReal.ofReal` geometric series:
$\sum_{n=0}^{\infty} \mathrm{ofReal}(C / 2^{2(n+1)}) = \mathrm{ofReal}(C / 3)$. -/
theorem tsum_ofReal_div_pow_two_double_succ (C : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ (2 * (n + 1))) = ENNReal.ofReal (C / 3) := by
  have heq (n : ℕ) : (2 : ℝ) ^ (2 * (n + 1)) = (4 : ℝ) ^ (n + 1) := by
    rw [pow_mul]; norm_num
  simp_rw [heq]
  exact tsum_ofReal_div_pow_four_succ C

end ExponentialVsPowerAndSeries

end Papers.arxiv_2109_06350

end


