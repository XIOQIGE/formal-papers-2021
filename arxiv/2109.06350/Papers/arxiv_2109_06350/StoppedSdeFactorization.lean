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

public import Papers.arxiv_2109_06350.EpochDecomposition
public import Papers.arxiv_2109_06350.LinearSdeMarkov
public import PaperLib.Probability.BrownianMotion.StrongMarkov

import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Process.HittingTime.Countable

/-!
# Stopped-SDE Strong-Markov Path Factorization

Strong-Markov post-stopping path factorization at bounded epoch entry times
$\tau_k = \min(t_{k-1}, T)$ for `arXiv:2109.06350` (Jacob Carruth, Maximilian F. Eggl, Charles
Fefferman, Clarence W. Rowley, Melanie Weber, *"Controlling Unknown Linear Dynamics with Bounded
Multiplicative Regret"*):

1. **Bounded epoch stopping times and canonical shifted paths (`epochBoundedStop`,
   `shiftedPath`)**: bounded stopping time $\min(t_{k-1}, T)$ with exact equivalence to
   `epochOccurs`, plus the continuous-path wrapper `shiftedPath` in `C(ℝ≥0, ℝ)`.
2. **Pre-epoch measurability (`epochPreState`)**: measurability in the stopped $\sigma$-algebra
   `(isStoppingTime_epochBoundedStop ...).measurableSpace` of subsets of `epochOccurs T a W k`,
   `epochGainVar`, `epochPrevGainVar`, `epochStateInitPath`, and `epochPreState`.
3. **Post-stopping Brownian law & product independence**: `isBrownianReal_eval_map_shiftedPath`,
   `indep_shiftedPath_stoppedMeasurableSpace`, and `indepFun_of_measurable_stopped`.
4. **Deterministic post-stopping exit time, gain, and epoch cost (`postExitTime`,
   `postEpochGain`, `postEpochCostENN`)**: joint measurability on `((ℝ × ℝ) × C(ℝ≥0, ℝ))` and
   pathwise congruence identities on `epochOccurs T a W k`.
5. **Disintegrated Fubini / Markov factorization**: `measure_inter_preimage_stopped_eq`,
   uniform upper/lower disintegration bounds, `setLIntegral_epochCostENN_eq`, and
   `lintegral_postEpochCostENN_le`.

## Main declarations

* `Papers.arxiv_2109_06350.epochBoundedStop`, `Papers.arxiv_2109_06350.shiftedPath`,
  `Papers.arxiv_2109_06350.epochPreState`
* `Papers.arxiv_2109_06350.isBrownianReal_eval_map_shiftedPath`,
  `Papers.arxiv_2109_06350.indepFun_of_measurable_stopped`
* `Papers.arxiv_2109_06350.postExitTime`, `Papers.arxiv_2109_06350.postEpochGain`,
  `Papers.arxiv_2109_06350.postEpochCostENN`
* `Papers.arxiv_2109_06350.measure_inter_preimage_stopped_eq`,
  `Papers.arxiv_2109_06350.setLIntegral_epochCostENN_eq`,
  `Papers.arxiv_2109_06350.lintegral_postEpochCostENN_le`

## Source correspondence

* `bounded_regret.tex`:
  * Section 3 (``, ``): strong-Markov restart of the
    controlled linear-SDE branch on $[t_{k-1}, t_k \wedge T]$ and expected epoch cost bounds.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2109_06350

/-! ### 1. Bounded Epoch Stopping Times and Canonical Shifted Paths -/

section BoundedStopAndShiftedPath

/-- Epoch entry time truncated at horizon `T : ℝ≥0`: `min (epochStartTime a W k ω) T`. -/
def epochBoundedStop {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    WithTop ℝ≥0 :=
  min (epochStartTime a W k ω) (T : WithTop ℝ≥0)

/-- Definitional unfolding of `epochBoundedStop`. -/
theorem epochBoundedStop_def {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    epochBoundedStop T a W k ω = min (epochStartTime a W k ω) (T : WithTop ℝ≥0) := rfl

/-- `epochBoundedStop T a W k` is an `ℱ`-stopping time for any `ℱ`-adapted continuous `W`. -/
theorem isStoppingTime_epochBoundedStop {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) :
    IsStoppingTime ℱ (epochBoundedStop T a W k) :=
  (isStoppingTime_epochStartTime hW_adp hW_cont a k).min_const T

/-- Every value of `epochBoundedStop T a W k` is bounded above by `T`. -/
theorem epochBoundedStop_le_const {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ)
    (ω : Ω) :
    epochBoundedStop T a W k ω ≤ (T : WithTop ℝ≥0) :=
  min_le_right _ _

/-- Every value of `epochBoundedStop T a W k` is finite (`≠ ⊤`). -/
theorem epochBoundedStop_ne_top {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ)
    (ω : Ω) :
    epochBoundedStop T a W k ω ≠ ⊤ :=
  ne_top_of_le_ne_top WithTop.coe_ne_top (epochBoundedStop_le_const T a W k ω)

/-- `epochOccurs T a W k` coincides with `{ω | epochBoundedStop T a W k ω < T}`. -/
theorem epochOccurs_eq_boundedStop_lt {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) :
    epochOccurs T a W k = {ω | epochBoundedStop T a W k ω < (T : WithTop ℝ≥0)} := by
  ext ω
  simp only [epochOccurs_def, epochBoundedStop_def, mem_ofPred_eq, min_lt_iff, lt_self_iff_false,
    or_false]

/-- Equivalence `(epochBoundedStop T a W k ω).untopD 0 < T ↔ ω ∈ epochOccurs T a W k`. -/
theorem untopD_epochBoundedStop_lt_iff {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ)
    (ω : Ω) :
    (epochBoundedStop T a W k ω).untopD 0 < T ↔ ω ∈ epochOccurs T a W k := by
  rw [epochOccurs_eq_boundedStop_lt, mem_ofPred_eq]
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (epochBoundedStop_ne_top T a W k ω)
  rw [← hu, WithTop.untopD_coe, WithTop.coe_lt_coe]

/-- On `epochOccurs T a W k`, `epochStartTime a W k ω` equals
`(((epochBoundedStop T a W k ω).untopD (0 : ℝ≥0)) : WithTop ℝ≥0)`. -/
theorem untopD_epochBoundedStop_eq_of_occurs {Ω : Type*} {T : ℝ≥0} {a : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {k : ℕ} {ω : Ω} (hω : ω ∈ epochOccurs T a W k) :
    epochStartTime a W k ω =
      (((epochBoundedStop T a W k ω).untopD (0 : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0) := by
  rw [epochOccurs_def, mem_ofPred_eq] at hω
  have hle : epochStartTime a W k ω ≤ (T : WithTop ℝ≥0) := hω.le
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  rw [epochBoundedStop_def, min_eq_left hle, ← hu, WithTop.untopD_coe]

/-- `epochBoundedStop T a W k ω ≤ T` as nonnegative reals after `untopD 0`. -/
theorem untopD_epochBoundedStop_le {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ)
    (ω : Ω) :
    (epochBoundedStop T a W k ω).untopD 0 ≤ T := by
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (epochBoundedStop_ne_top T a W k ω)
  have hle := epochBoundedStop_le_const T a W k ω
  rw [← hu, WithTop.untopD_coe]
  exact WithTop.coe_le_coe.mp (hu ▸ hle)

/-- Continuous-path wrapper `C(ℝ≥0, ℝ)` for the post-stopping shifted Brownian motion
`t ↦ shiftedBrownian W τ t ω`. -/
def shiftedPath {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (hcont : ∀ ω, Continuous (W · ω)) (ω : Ω) : C(ℝ≥0, ℝ) where
  toFun := fun t ↦ shiftedBrownian W τ t ω
  continuous_toFun :=
    ((hcont ω).comp (continuous_id'.add continuous_const)).sub continuous_const

/-- Pointwise evaluation of `shiftedPath`. -/
@[simp, grind =]
theorem shiftedPath_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (hcont : ∀ ω, Continuous (W · ω)) (ω : Ω) (t : ℝ≥0) :
    shiftedPath W τ hcont ω t = shiftedBrownian W τ t ω := rfl

/-- Initial value `shiftedPath W τ hcont ω 0 = 0`. -/
@[grind =]
theorem shiftedPath_zero {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (hcont : ∀ ω, Continuous (W · ω)) (ω : Ω) :
    shiftedPath W τ hcont ω 0 = 0 :=
  shiftedBrownian_zero W τ ω

/-- Borel measurability of `shiftedPath W τ hcont : Ω → C(ℝ≥0, ℝ)`. -/
theorem measurable_shiftedPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_meas : ∀ s, Measurable (W s)) (hcont : ∀ ω, Continuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Measurable (shiftedPath W τ hcont) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _
  simpa only [shiftedPath_apply] using measurable_shiftedBrownian hW_meas hcont hτ t

end BoundedStopAndShiftedPath

/-! ### 2. Pre-Epoch Measurability in the Bounded Stopped Sigma-Algebra -/

section StoppedMeasurability

private lemma epochStateInitPath_eq_zero_of_eq_top {Ω : Type*} {a : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {k : ℕ} {ω : Ω} (htop : epochStartTime a W k ω = ⊤) :
    epochStateInitPath a (fun s ↦ W s ω) k = 0 := by
  cases k with
  | zero => simp [epochStartTime_def] at htop
  | succ m =>
      change (epochStatePath a (fun s ↦ W s ω) (m + 1)).start = ⊤ at htop
      rw [epochStateInitPath_def, epochStatePath_succ_def, epochStep_def]
      rw [epochStatePath_succ_def, epochStep_def] at htop
      cases hm : (epochStatePath a (fun s ↦ W s ω) m).start with
      | top => simp
      | coe u =>
          simp only [hm] at htop ⊢
          cases hh : hittingAfter (fun r (_ : Unit) ↦
              epochStepBranch a (fun s ↦ W s ω) (epochStatePath a (fun s ↦ W s ω) m) r)
              {x : ℝ | (2 : ℝ) ^ m ≤ |x|} 0 () with
          | top => simp
          | coe d =>
              simp only [hh] at htop
              exact absurd htop WithTop.coe_ne_top

/-- Any subset `A ⊆ epochOccurs T a W k` measurable with respect to the unbounded stopped
$\sigma$-algebra `(isStoppingTime_epochStartTime ...).measurableSpace` is also measurable with
respect to `(isStoppingTime_epochBoundedStop ...).measurableSpace`. -/
theorem measurableSet_stoppedBounded_of_subset_epochOccurs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) {A : Set Ω}
    (hA_sub : A ⊆ epochOccurs T a W k)
    (hA_meas : MeasurableSet[(isStoppingTime_epochStartTime hW_adp hW_cont a k).measurableSpace]
      A) :
    MeasurableSet[(isStoppingTime_epochBoundedStop hW_adp hW_cont T a k).measurableSpace] A := by
  have hτ₀ := isStoppingTime_epochStartTime hW_adp hW_cont a k
  have hEq : A = A ∩ {ω | epochStartTime a W k ω ≤ (T : WithTop ℝ≥0)} := by
    ext ω
    refine ⟨fun hω ↦ ⟨hω, ?_⟩, fun hω ↦ hω.1⟩
    have hlt := hA_sub hω
    rw [epochOccurs_def, mem_ofPred_eq] at hlt
    exact hlt.le
  rw [hEq]
  exact (hτ₀.measurableSet_inter_le_const_iff A T).mp
    (hA_meas.inter (hτ₀.measurableSet_le' T))

/-- `epochOccurs T a W k` is measurable in `(isStoppingTime_epochStartTime ...).measurableSpace`. -/
theorem measurableSet_epochOccurs_start {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) :
    MeasurableSet[(isStoppingTime_epochStartTime hW_adp hW_cont a k).measurableSpace]
      (epochOccurs T a W k) :=
  (isStoppingTime_epochStartTime hW_adp hW_cont a k).measurableSet_lt' T

/-- `epochOccurs T a W k` is measurable in
`(isStoppingTime_epochBoundedStop ...).measurableSpace`. -/
theorem measurableSet_epochOccurs_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) :
    MeasurableSet[(isStoppingTime_epochBoundedStop hW_adp hW_cont T a k).measurableSpace]
      (epochOccurs T a W k) :=
  measurableSet_stoppedBounded_of_subset_epochOccurs hW_adp hW_cont T a k Subset.rfl
    (measurableSet_epochOccurs_start hW_adp hW_cont T a k)

/-- `epochStateInitPath a (W · ω) k` is measurable with respect to the stopped $\sigma$-algebra
`(isStoppingTime_epochStartTime hW_adp hW_cont a k).measurableSpace`. -/
theorem measurable_epochStateInit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (a : ℝ) (k : ℕ) :
    Measurable[(isStoppingTime_epochStartTime hW_adp hW_cont a k).measurableSpace]
      (fun ω ↦ epochStateInitPath a (fun s ↦ W s ω) k) := by
  classical
  have hτ := isStoppingTime_epochStartTime hW_adp hW_cont a k
  let Y : Ω → ℝ := fun ω ↦ epochStateInitPath a (fun s ↦ W s ω) k
  intro s hs
  rw [hτ.measurableSet]
  refine ⟨?_, fun T ↦ ?_⟩
  · have hcov : Y ⁻¹' s =
        (⋃ n : ℕ, (Y ⁻¹' s ∩
          {ω | epochStartTime a W k ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)})) ∪
          (Y ⁻¹' s ∩ {ω | epochStartTime a W k ω = ⊤}) := by
      ext ω
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      cases h : epochStartTime a W k ω with
      | top => simp
      | coe u =>
          obtain ⟨n, hn⟩ := exists_nat_ge u
          simp only [WithTop.coe_le_coe, WithTop.coe_ne_top, and_false, or_false]
          exact ⟨fun hys ↦ ⟨n, hys, hn⟩, fun ⟨_, hys, _⟩ ↦ hys⟩
    rw [hcov]
    refine .union (.iUnion fun n ↦ ?_) ?_
    · have hsub : Y ⁻¹' s ∩
          {ω | epochStartTime a W k ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} =
          ((fun ω ↦ if epochStartTime a W k ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) then
            Y ω else 0) ⁻¹' s) ∩
            {ω | epochStartTime a W k ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
        ext ω
        by_cases h : epochStartTime a W k ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
        · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, ite_eq_left h]
        · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, h, and_false]
      rw [hsub]
      exact le_iSup ℱ (n : ℝ≥0) _ (((stronglyMeasurable_epochStateInit_ite_le hW_adp hW_cont a k
        n).measurable hs).inter (hτ n))
    · have htop_eq : Y ⁻¹' s ∩ {ω | epochStartTime a W k ω = ⊤} =
          if (0 : ℝ) ∈ s then {ω | epochStartTime a W k ω = ⊤} else ∅ := by
        ext ω
        split_ifs with h0
        · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_iff_right_iff_imp]
          intro htop
          rw [show Y ω = 0 from epochStateInitPath_eq_zero_of_eq_top htop]
          exact h0
        · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false,
            not_and]
          intro hys htop
          exact h0 (epochStateInitPath_eq_zero_of_eq_top htop ▸ hys)
      rw [htop_eq]
      split_ifs
      · exact hτ.measurableSet_eq_top'
      · exact @MeasurableSet.empty _ (⨆ t, ℱ t)
  · have hsub : Y ⁻¹' s ∩ {ω | epochStartTime a W k ω ≤ (T : WithTop ℝ≥0)} =
        ((fun ω ↦ if epochStartTime a W k ω ≤ (T : WithTop ℝ≥0) then Y ω else 0) ⁻¹' s) ∩
          {ω | epochStartTime a W k ω ≤ (T : WithTop ℝ≥0)} := by
      ext ω
      by_cases h : epochStartTime a W k ω ≤ (T : WithTop ℝ≥0)
      · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, ite_eq_left h]
      · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, h, and_false]
    rw [hsub]
    exact ((stronglyMeasurable_epochStateInit_ite_le hW_adp hW_cont a k T).measurable hs).inter
      (hτ T)

/-- Truncating any `hτ₀.measurableSpace`-measurable real random variable to `0` off
`epochOccurs T a W k` makes it measurable in
`(isStoppingTime_epochBoundedStop ...).measurableSpace`. -/
theorem measurable_ite_epochOccurs_of_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) {f : Ω → ℝ}
    (hf : Measurable[(isStoppingTime_epochStartTime hW_adp hW_cont a k).measurableSpace] f)
    [DecidablePred (· ∈ epochOccurs T a W k)] :
    Measurable[(isStoppingTime_epochBoundedStop hW_adp hW_cont T a k).measurableSpace]
      (fun ω ↦ if ω ∈ epochOccurs T a W k then f ω else 0) := by
  classical
  have hτ := isStoppingTime_epochBoundedStop hW_adp hW_cont T a k
  intro s hs
  have hsplit : (fun ω ↦ if ω ∈ epochOccurs T a W k then f ω else 0) ⁻¹' s =
      (f ⁻¹' s ∩ epochOccurs T a W k) ∪
        (if (0 : ℝ) ∈ s then (epochOccurs T a W k)ᶜ else ∅) := by
    ext ω
    by_cases hω : ω ∈ epochOccurs T a W k <;> by_cases h0 : (0 : ℝ) ∈ s <;>
      simp [hω, h0]
  rw [hsplit]
  have h1 : MeasurableSet[hτ.measurableSpace] (f ⁻¹' s ∩ epochOccurs T a W k) :=
    measurableSet_stoppedBounded_of_subset_epochOccurs hW_adp hW_cont T a k inter_subset_right
      ((hf hs).inter (measurableSet_epochOccurs_start hW_adp hW_cont T a k))
  have h2 : MeasurableSet[hτ.measurableSpace]
      (if (0 : ℝ) ∈ s then (epochOccurs T a W k)ᶜ else ∅) := by
    split_ifs
    · exact (measurableSet_epochOccurs_stopped hW_adp hW_cont T a k).compl
    · exact @MeasurableSet.empty _ hτ.measurableSpace
  exact h1.union h2

/-- Application of `measurable_ite_epochOccurs_of_measurable` to `epochGainVar`. -/
theorem measurable_ite_epochOccurs_epochGainVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) [DecidablePred (· ∈ epochOccurs T a W k)] :
    Measurable[(isStoppingTime_epochBoundedStop hW_adp hW_cont T a k).measurableSpace]
      (fun ω ↦ if ω ∈ epochOccurs T a W k then epochGainVar a W k ω else 0) :=
  measurable_ite_epochOccurs_of_measurable hW_adp hW_cont T a k
    (measurable_epochGainVar hW_adp hW_cont a k)

/-- Application of `measurable_ite_epochOccurs_of_measurable` to `epochPrevGainVar`. -/
theorem measurable_ite_epochOccurs_epochPrevGainVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) [DecidablePred (· ∈ epochOccurs T a W k)] :
    Measurable[(isStoppingTime_epochBoundedStop hW_adp hW_cont T a k).measurableSpace]
      (fun ω ↦ if ω ∈ epochOccurs T a W k then epochPrevGainVar a W k ω else 0) :=
  measurable_ite_epochOccurs_of_measurable hW_adp hW_cont T a k
    (measurable_epochPrevGainVar hW_adp hW_cont a k)

/-- Application of `measurable_ite_epochOccurs_of_measurable` to `epochStateInitPath`. -/
theorem measurable_ite_epochOccurs_epochStateInit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) [DecidablePred (· ∈ epochOccurs T a W k)] :
    Measurable[(isStoppingTime_epochBoundedStop hW_adp hW_cont T a k).measurableSpace]
      (fun ω ↦ if ω ∈ epochOccurs T a W k then epochStateInitPath a (fun s ↦ W s ω) k else 0) :=
  measurable_ite_epochOccurs_of_measurable hW_adp hW_cont T a k
    (measurable_epochStateInit hW_adp hW_cont a k)

/-- Pre-epoch state triple `(t_{k-1} ∧ T, a_{k-1} 1_{E_k}, yInit_{k-1} 1_{E_k})`, measurable in
the bounded stopped $\sigma$-algebra `(isStoppingTime_epochBoundedStop ...).measurableSpace`. -/
def epochPreState {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ℝ≥0 × ℝ × ℝ := by
  classical
  exact ((epochBoundedStop T a W k ω).untopD 0,
    if ω ∈ epochOccurs T a W k then epochGainVar a W k ω else 0,
    if ω ∈ epochOccurs T a W k then epochStateInitPath a (fun s ↦ W s ω) k else 0)

/-- Definitional unfolding of `epochPreState`. -/
theorem epochPreState_def {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω)
    [DecidablePred (· ∈ epochOccurs T a W k)] :
    epochPreState T a W k ω =
      ((epochBoundedStop T a W k ω).untopD 0,
        if ω ∈ epochOccurs T a W k then epochGainVar a W k ω else 0,
        if ω ∈ epochOccurs T a W k then epochStateInitPath a (fun s ↦ W s ω) k else 0) := by
  classical
  simp only [epochPreState]
  congr!

private lemma measurable_untopD_zero_of_ne_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ) (hfin : ∀ ω, τ ω ≠ ⊤) :
    Measurable (fun ω ↦ (τ ω).untopD 0) := by
  refine measurable_of_Iic fun r ↦ ?_
  have hpre : (fun ω ↦ (τ ω).untopD 0) ⁻¹' Iic r = {ω | τ ω ≤ (r : WithTop ℝ≥0)} := by
    ext ω
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (hfin ω)
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, ← hu, WithTop.untopD_coe, WithTop.coe_le_coe]
  rw [hpre]
  exact hτ measurableSet_Iic

/-- `epochPreState T a W k` is measurable with respect to the bounded stopped $\sigma$-algebra
`(isStoppingTime_epochBoundedStop ...).measurableSpace`. -/
theorem measurable_epochPreState {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) :
    Measurable[(isStoppingTime_epochBoundedStop hW_adp hW_cont T a k).measurableSpace]
      (epochPreState T a W k) := by
  classical
  have hτ := isStoppingTime_epochBoundedStop hW_adp hW_cont T a k
  have h1 : Measurable[hτ.measurableSpace] (fun ω ↦ (epochBoundedStop T a W k ω).untopD 0) :=
    measurable_untopD_zero_of_ne_top hτ.measurable (epochBoundedStop_ne_top T a W k)
  have hsub : epochPreState T a W k = fun ω ↦
      ((epochBoundedStop T a W k ω).untopD 0,
        if ω ∈ epochOccurs T a W k then epochGainVar a W k ω else 0,
        if ω ∈ epochOccurs T a W k then epochStateInitPath a (fun s ↦ W s ω) k else 0) := by
    ext ω <;> rfl
  rw [hsub]
  exact h1.prodMk ((measurable_ite_epochOccurs_epochGainVar hW_adp hW_cont T a k).prodMk
    (measurable_ite_epochOccurs_epochStateInit hW_adp hW_cont T a k))

end StoppedMeasurability

/-! ### 3. Canonical Post-Stopping Brownian Law & Strong-Markov Independence -/

section CanonicalPostStoppingLaw

/-- Pushforward measure `P.map (shiftedPath W τ hcont)` on `C(ℝ≥0, ℝ)` is a probability measure
under which the canonical coordinate process `(t, γ) ↦ γ t` is a standard `IsBrownianReal`
starting everywhere-a.s. at `0`. -/
theorem isBrownianReal_eval_map_shiftedPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    let μ : Measure C(ℝ≥0, ℝ) := P.map (shiftedPath W τ hcont)
    IsProbabilityMeasure μ ∧ (∀ᵐ γ ∂μ, γ 0 = 0) ∧
      IsBrownianReal (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) μ := by
  intro μ
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hsp_meas : Measurable (shiftedPath W τ hcont) :=
    measurable_shiftedPath hW_meas hcont hτ
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hzero : ∀ᵐ γ ∂μ, γ 0 = 0 := by
    refine (ae_map_iff hsp_meas.aemeasurable ((measurableSet_singleton (0 : ℝ)).preimage
      (ContinuousMap.measurable_eval 0))).mpr ?_
    filter_upwards with ω
    exact shiftedPath_zero W τ hcont ω
  have hsh_bm := hW.isBrownianReal_shiftedBrownian (ae_of_all P hcont) hτ hτ_fin
  have hpre : IsPreBrownianReal (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) μ := by
    refine ⟨fun I ↦ ?_⟩
    have hlaw_I := hsh_bm.toIsPreBrownianReal.hasLaw I
    have hcomp : (fun γ : C(ℝ≥0, ℝ) ↦ I.restrict fun t ↦ γ t) ∘ shiftedPath W τ hcont =
        fun ω ↦ I.restrict (shiftedBrownian W τ · ω) := rfl
    have heval_I : Measurable (fun γ : C(ℝ≥0, ℝ) ↦ I.restrict fun t ↦ γ t) :=
      measurable_pi_iff.mpr fun i ↦ ContinuousMap.measurable_eval i.1
    refine ⟨heval_I.aemeasurable, ?_⟩
    rw [Measure.map_map heval_I hsp_meas, hcomp]
    exact hlaw_I.map_eq
  refine ⟨hprob, hzero, hpre, ae_of_all μ fun γ ↦ γ.continuous⟩

/-- Full independence of the canonical path `shiftedPath W τ hcont : Ω → C(ℝ≥0, ℝ)` from the
stopped $\sigma$-algebra `hτ.measurableSpace`. -/
theorem indep_shiftedPath_stoppedMeasurableSpace {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    Indep (.comap (shiftedPath W τ hcont) inferInstance) hτ.measurableSpace P := by
  have hind := hW.indep_shiftedBrownian_stoppedMeasurableSpace hcont hτ hτ_fin
  have hle : MeasurableSpace.comap (shiftedPath W τ hcont) inferInstance ≤
      MeasurableSpace.comap (fun ω t ↦ shiftedBrownian W τ t ω) inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense (D := Set.univ) dense_univ,
      MeasurableSpace.comap_iSup]
    refine iSup_le fun t ↦ ?_
    rw [MeasurableSpace.comap_comp]
    have hcomp : (fun γ : C(ℝ≥0, ℝ) ↦ γ (t : ℝ≥0)) ∘ shiftedPath W τ hcont =
        Function.eval (t : ℝ≥0) ∘ (fun ω s ↦ shiftedBrownian W τ s ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (t : ℝ≥0)).comap_le
  exact indep_of_indep_of_le_left hind hle

/-- Independence and exact product-measure factorization for any `hτ.measurableSpace`-measurable
random variable `Z` and the post-stopping shifted path `shiftedPath W τ hcont`. -/
theorem indepFun_of_measurable_stopped {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {Z : Ω → α} (hZ : Measurable[hτ.measurableSpace] Z) :
    IndepFun Z (shiftedPath W τ hcont) P ∧
      P.map (fun ω ↦ (Z ω, shiftedPath W τ hcont ω)) =
        (P.map Z).prod (P.map (shiftedPath W τ hcont)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hind : Indep (.comap Z inferInstance)
      (.comap (shiftedPath W τ hcont) inferInstance) P :=
    (indep_of_indep_of_le_right
      (indep_shiftedPath_stoppedMeasurableSpace hW hcont hτ hτ_fin) hZ.comap_le).symm
  have hfun : IndepFun Z (shiftedPath W τ hcont) P :=
    (IndepFun_iff_Indep _ _ _).mpr hind
  have hZ_amb : Measurable Z := hZ.mono hτ.measurableSpace_le le_rfl
  have hsp_meas : Measurable (shiftedPath W τ hcont) := measurable_shiftedPath hW_meas hcont hτ
  exact ⟨hfun, hfun.map_prod_eq_prod_map_map hZ_amb.aemeasurable hsp_meas.aemeasurable⟩

end CanonicalPostStoppingLaw

/-! ### 4. Deterministic Post-Stopping Exit Time, Gain, Cost, and Congruences -/

section DeterministicPostOperators

/-- Deterministic post-stopping hitting time $\inf \{r \ge 0 : |\mathrm{linSol}(a - 2g, y_0,
\gamma - \gamma(0), r)| \ge 2^k\}$ as a function of `(a, g, y₀, k, γ)`. -/
def postExitTime (a g y₀ : ℝ) (k : ℕ) (γ : C(ℝ≥0, ℝ)) : WithTop ℝ≥0 :=
  hittingAfter (fun r (_ : Unit) ↦ linSol (a - 2 * g) y₀ (fun s ↦ γ s - γ 0) r)
    {x : ℝ | (2 : ℝ) ^ k ≤ |x|} 0 ()

/-- Definitional unfolding of `postExitTime`. -/
theorem postExitTime_def (a g y₀ : ℝ) (k : ℕ) (γ : C(ℝ≥0, ℝ)) :
    postExitTime a g y₀ k γ =
      hittingAfter (fun r (_ : Unit) ↦ linSol (a - 2 * g) y₀ (fun s ↦ γ s - γ 0) r)
        {x : ℝ | (2 : ℝ) ^ k ≤ |x|} 0 () := rfl

/-- Deterministic post-stopping adaptive gain `a_k` for epoch `k + 1` as a function of
`(a, g, y₀, k, γ)`. -/
def postEpochGain (a g y₀ : ℝ) (k : ℕ) (γ : C(ℝ≥0, ℝ)) : ℝ :=
  match k with
  | 0 => 0
  | _ + 1 =>
      match postExitTime a g y₀ k γ with
      | ⊤ => 0
      | some d => if (0 : ℝ) < (d : ℝ) then C0 * Real.log 2 / (d : ℝ) + C1 * g else 0

/-- Definitional unfolding of `postEpochGain`. -/
theorem postEpochGain_def (a g y₀ : ℝ) (k : ℕ) (γ : C(ℝ≥0, ℝ)) :
    postEpochGain a g y₀ k γ =
      match k with
      | 0 => 0
      | _ + 1 =>
          match postExitTime a g y₀ k γ with
          | ⊤ => 0
          | some d => if (0 : ℝ) < (d : ℝ) then C0 * Real.log 2 / (d : ℝ) + C1 * g else 0 := rfl

/-- Deterministic post-stopping quadratic cost accumulated over `(0, rem] ∩ [0, postExitTime)`:
$$\int_0^{\mathrm{rem}} \mathbf{1}_{\{\tau < d\}} (1 + 4 g^2)\,
  \mathrm{linSol}(a - 2g, y_0, \gamma - \gamma(0), \tau)^2\,d\tau.$$ -/
def postEpochCostENN (rem : ℝ≥0) (a g y₀ : ℝ) (k : ℕ) (γ : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  ∫⁻ τ in Ioc 0 rem,
    if (τ : WithTop ℝ≥0) < postExitTime a g y₀ k γ then
      ENNReal.ofReal ((1 + (-2 * g) ^ 2) *
        (linSol (a - 2 * g) y₀ (fun s ↦ γ s - γ 0) τ) ^ 2)
    else 0 ∂nnvolume

/-- Definitional unfolding of `postEpochCostENN`. -/
theorem postEpochCostENN_def (rem : ℝ≥0) (a g y₀ : ℝ) (k : ℕ) (γ : C(ℝ≥0, ℝ)) :
    postEpochCostENN rem a g y₀ k γ =
      ∫⁻ τ in Ioc 0 rem,
        if (τ : WithTop ℝ≥0) < postExitTime a g y₀ k γ then
          ENNReal.ofReal ((1 + (-2 * g) ^ 2) *
            (linSol (a - 2 * g) y₀ (fun s ↦ γ s - γ 0) τ) ^ 2)
        else 0 ∂nnvolume := rfl

private lemma continuous_linSol_eval (t : ℝ≥0) :
    Continuous (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      linSol p.1.1 p.1.2 (fun s ↦ p.2 s - p.2 0) t) := by
  have heq : (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      linSol p.1.1 p.1.2 (fun s ↦ p.2 s - p.2 0) t) =
      fun p ↦ Real.exp (p.1.1 * (t : ℝ)) * p.1.2 + (p.2 t - p.2 0) +
        p.1.1 * ∫ u in (0 : ℝ)..(t : ℝ),
          Real.exp (p.1.1 * ((t : ℝ) - u)) * (p.2 u.toNNReal - p.2 0) := rfl
  rw [heq]
  have h1 : Continuous fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦ Real.exp (p.1.1 * (t : ℝ)) * p.1.2 :=
    (Real.continuous_exp.comp (continuous_fst.fst.mul continuous_const)).mul continuous_fst.snd
  have h2 : Continuous fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦ p.2 t - p.2 0 :=
    (continuous_eval.comp (continuous_snd.prodMk continuous_const)).sub
      (continuous_eval.comp (continuous_snd.prodMk continuous_const))
  have hint : Continuous fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      ∫ u in (0 : ℝ)..(t : ℝ),
        Real.exp (p.1.1 * ((t : ℝ) - u)) * (p.2 u.toNNReal - p.2 0) := by
    let F : (ℝ × ℝ) × C(ℝ≥0, ℝ) → ℝ → ℝ := fun p u ↦
      Real.exp (p.1.1 * ((t : ℝ) - u)) * (p.2 u.toNNReal - p.2 0)
    have hF : Continuous (Function.uncurry F) := by
      have h_exp : Continuous fun q : ((ℝ × ℝ) × C(ℝ≥0, ℝ)) × ℝ ↦
          Real.exp (q.1.1.1 * ((t : ℝ) - q.2)) :=
        Real.continuous_exp.comp
          ((continuous_fst.fst.fst).mul (continuous_const.sub continuous_snd))
      have h_ev1 : Continuous fun q : ((ℝ × ℝ) × C(ℝ≥0, ℝ)) × ℝ ↦ q.1.2 q.2.toNNReal :=
        continuous_eval.comp
          (continuous_fst.snd.prodMk (continuous_real_toNNReal.comp continuous_snd))
      have h_ev0 : Continuous fun q : ((ℝ × ℝ) × C(ℝ≥0, ℝ)) × ℝ ↦ q.1.2 0 :=
        continuous_eval.comp (continuous_fst.snd.prodMk continuous_const)
      exact h_exp.mul (h_ev1.sub h_ev0)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF continuous_const
  exact (h1.add h2).add (continuous_fst.fst.mul hint)

/-- Joint measurability of `((b, y₀), γ) ↦ linSol b y₀ (fun s ↦ γ s - γ 0) t` for fixed `t`. -/
theorem measurable_linSol_eval (t : ℝ≥0) :
    Measurable (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      linSol p.1.1 p.1.2 (fun s ↦ p.2 s - p.2 0) t) :=
  (continuous_linSol_eval t).measurable

/-- Joint measurability of `(((b, y₀), γ), τ) ↦ linSol b y₀ (fun s ↦ γ s - γ 0) τ` across time
`τ` and parameters `((b, y₀), γ)`. -/
theorem measurable_linSol_uncurry :
    Measurable (fun q : ((ℝ × ℝ) × C(ℝ≥0, ℝ)) × ℝ≥0 ↦
      linSol q.1.1.1 q.1.1.2 (fun s ↦ q.1.2 s - q.1.2 0) q.2) := by
  have heq : (fun q : ((ℝ × ℝ) × C(ℝ≥0, ℝ)) × ℝ≥0 ↦
      linSol q.1.1.1 q.1.1.2 (fun s ↦ q.1.2 s - q.1.2 0) q.2) =
      (Function.uncurry fun (τ : ℝ≥0) (p : (ℝ × ℝ) × C(ℝ≥0, ℝ)) ↦
        linSol p.1.1 p.1.2 (fun s ↦ p.2 s - p.2 0) τ) ∘ Prod.swap := rfl
  rw [heq]
  refine (measurable_uncurry_of_continuous_of_measurable (fun p ↦ ?_)
    measurable_linSol_eval).comp measurable_swap
  exact continuous_linSol p.1.1 p.1.2 (p.2.continuous.sub continuous_const)

/-- Joint Borel measurability of `postExitTime a p.1.1 p.1.2 k p.2` in `((g, y₀), γ)`. -/
theorem measurable_postExitTime (a : ℝ) (k : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦ postExitTime a p.1.1 p.1.2 k p.2) := by
  let X : ℝ≥0 → ((ℝ × ℝ) × C(ℝ≥0, ℝ)) → ℝ := fun r p ↦
    |linSol (a - 2 * p.1.1) p.1.2 (fun s ↦ p.2 s - p.2 0) r|
  have hX_meas (r : ℝ≥0) : Measurable (X r) := by
    have hcomp : X r = (fun q : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
        |linSol q.1.1 q.1.2 (fun s ↦ q.2 s - q.2 0) r|) ∘
        fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦ ((a - 2 * p.1.1, p.1.2), p.2) := rfl
    rw [hcomp]
    refine (continuous_abs.measurable.comp (measurable_linSol_eval r)).comp ?_
    exact ((measurable_const.sub (measurable_const.mul measurable_fst.fst)).prodMk
      measurable_fst.snd).prodMk measurable_snd
  have hX_cont (p : (ℝ × ℝ) × C(ℝ≥0, ℝ)) : Continuous (fun r ↦ X r p) :=
    (continuous_linSol _ _ (p.2.continuous.sub continuous_const)).abs
  have heq : (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦ postExitTime a p.1.1 p.1.2 k p.2) =
      hittingAfter X (Ici ((2 : ℝ) ^ k)) 0 := by
    ext p
    simp only [postExitTime_def, hittingAfter_def, X, mem_Ici]
    rfl
  rw [heq]
  exact TauCeti.Probability.measurable_hittingAfter_Ici hX_meas hX_cont ((2 : ℝ) ^ k)

/-- Joint Borel measurability of `postEpochGain a p.1.1 p.1.2 k p.2` in `((g, y₀), γ)`. -/
theorem measurable_postEpochGain (a : ℝ) (k : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦ postEpochGain a p.1.1 p.1.2 k p.2) := by
  cases k with
  | zero => simp [postEpochGain_def]
  | succ m =>
      have hhit := measurable_postExitTime a (m + 1)
      have hd_nn : Measurable (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
          WithTop.untopD (0 : ℝ≥0) (postExitTime a p.1.1 p.1.2 (m + 1) p.2)) := by
        refine measurable_of_Iic fun r ↦ ?_
        have hpre : (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
            WithTop.untopD (0 : ℝ≥0) (postExitTime a p.1.1 p.1.2 (m + 1) p.2)) ⁻¹' Iic r =
            {p | postExitTime a p.1.1 p.1.2 (m + 1) p.2 = ⊤} ∪
              {p | postExitTime a p.1.1 p.1.2 (m + 1) p.2 ≤ (r : WithTop ℝ≥0)} := by
          ext p
          simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq]
          cases h : postExitTime a p.1.1 p.1.2 (m + 1) p.2 with
          | top => simp
          | coe d =>
              rw [WithTop.untopD_coe]
              simp only [WithTop.coe_ne_top, WithTop.coe_le_coe, false_or]
        rw [hpre]
        exact (hhit (measurableSet_singleton ⊤)).union (hhit measurableSet_Iic)
      have hd_meas : Measurable (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
          ((WithTop.untopD (0 : ℝ≥0) (postExitTime a p.1.1 p.1.2 (m + 1) p.2) : ℝ≥0) : ℝ)) :=
        NNReal.continuous_coe.measurable.comp hd_nn
      have hne_top : MeasurableSet
          {p : (ℝ × ℝ) × C(ℝ≥0, ℝ) | postExitTime a p.1.1 p.1.2 (m + 1) p.2 ≠ ⊤} :=
        (hhit (measurableSet_singleton ⊤)).compl
      have hpos : MeasurableSet {p : (ℝ × ℝ) × C(ℝ≥0, ℝ) |
          (0 : ℝ) <
            ((WithTop.untopD (0 : ℝ≥0) (postExitTime a p.1.1 p.1.2 (m + 1) p.2) : ℝ≥0) : ℝ)} :=
        hd_meas measurableSet_Ioi
      have hval : Measurable (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
          C0 * Real.log 2 /
              ((WithTop.untopD (0 : ℝ≥0) (postExitTime a p.1.1 p.1.2 (m + 1) p.2) : ℝ≥0) : ℝ) +
            C1 * p.1.1) :=
        (measurable_const.div hd_meas).add (measurable_const.mul measurable_fst.fst)
      have heq : (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦ postEpochGain a p.1.1 p.1.2 (m + 1) p.2) =
          fun p ↦ if postExitTime a p.1.1 p.1.2 (m + 1) p.2 ≠ ⊤ ∧
              (0 : ℝ) < ((WithTop.untopD (0 : ℝ≥0)
                (postExitTime a p.1.1 p.1.2 (m + 1) p.2) : ℝ≥0) : ℝ) then
            C0 * Real.log 2 /
              ((WithTop.untopD (0 : ℝ≥0) (postExitTime a p.1.1 p.1.2 (m + 1) p.2) : ℝ≥0) : ℝ) +
              C1 * p.1.1 else 0 := by
        ext p
        rw [postEpochGain_def]
        cases h : postExitTime a p.1.1 p.1.2 (m + 1) p.2 with
        | top => simp
        | coe d =>
            rw [WithTop.untopD_coe]
            simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, true_and]
      rw [heq]
      exact hval.ite (hne_top.inter hpos) measurable_const

/-- Joint Borel measurability of `postEpochCostENN p.1.1 a p.1.2.1 p.1.2.2 k p.2` in
`((rem, g, y₀), γ)`. -/
theorem measurable_postEpochCostENN (a : ℝ) (k : ℕ) :
    Measurable (fun p : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      postEpochCostENN p.1.1 a p.1.2.1 p.1.2.2 k p.2) := by
  let g_fn : ((ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ)) → ℝ≥0 → ℝ≥0∞ := fun p τ ↦
    if τ ≤ p.1.1 ∧ (τ : WithTop ℝ≥0) < postExitTime a p.1.2.1 p.1.2.2 k p.2 then
      ENNReal.ofReal ((1 + (-2 * p.1.2.1) ^ 2) *
        (linSol (a - 2 * p.1.2.1) p.1.2.2 (fun s ↦ p.2 s - p.2 0) τ) ^ 2)
    else 0
  have hcov : (fun p : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      postEpochCostENN p.1.1 a p.1.2.1 p.1.2.2 k p.2) =
      fun p ↦ ⨆ N : ℕ, ∫⁻ τ in Ioc 0 (N : ℝ≥0), g_fn p τ ∂nnvolume := by
    ext p
    have hIoc_eq : postEpochCostENN p.1.1 a p.1.2.1 p.1.2.2 k p.2 =
        ∫⁻ τ in Ioc 0 p.1.1, g_fn p τ ∂nnvolume := by
      rw [postEpochCostENN_def]
      refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      have hτ_le : τ ≤ p.1.1 := hτ.2
      simp only [g_fn, hτ_le, true_and]
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge p.1.1
    have hconst_N : ∀ N ≥ N₀, ∫⁻ τ in Ioc 0 (N : ℝ≥0), g_fn p τ ∂nnvolume =
        ∫⁻ τ in Ioc 0 p.1.1, g_fn p τ ∂nnvolume := fun N hN ↦ by
      have hpN : p.1.1 ≤ (N : ℝ≥0) := hN₀.trans (Nat.cast_le.mpr hN)
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun τ ↦ ?_
      by_cases hτp : τ ≤ p.1.1
      · by_cases hτ0 : 0 < τ
        · simp [mem_Ioc, hτ0, hτp, hτp.trans hpN]
        · simp [mem_Ioc, hτ0]
      · simp [g_fn, hτp]
    rw [hIoc_eq]
    refine le_antisymm ?_ (iSup_le fun N ↦ ?_)
    · rw [← hconst_N N₀ le_rfl]
      exact le_iSup (fun N : ℕ ↦ ∫⁻ τ in Ioc 0 (N : ℝ≥0), g_fn p τ ∂nnvolume) N₀
    · rcases le_total N N₀ with hle | hge
      · rw [← hconst_N N₀ le_rfl, ← lintegral_indicator measurableSet_Ioc,
          ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_mono fun τ ↦ ?_
        by_cases hN : τ ∈ Ioc 0 (N : ℝ≥0)
        · have hN0 : τ ∈ Ioc 0 (N₀ : ℝ≥0) :=
            ⟨hN.1, hN.2.trans (Nat.cast_le.mpr hle)⟩
          simp [indicator_of_mem hN, indicator_of_mem hN0]
        · simp [indicator_of_notMem hN]
      · rw [hconst_N N hge]
  rw [hcov]
  refine Measurable.iSup fun N ↦ ?_
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 (N : ℝ≥0))) := by
    constructor; rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top
  let cond1 : Set (ℝ≥0 × ((ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ))) := {q | q.1 ≤ q.2.1.1}
  have hcond1 : MeasurableSet cond1 := measurableSet_le measurable_fst measurable_snd.fst.fst
  let proj3 : ℝ≥0 × ((ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ)) → (ℝ × ℝ) × C(ℝ≥0, ℝ) :=
    fun q ↦ ((q.2.1.2.1, q.2.1.2.2), q.2.2)
  have hproj3 : Measurable proj3 :=
    (measurable_snd.fst.snd.fst.prodMk measurable_snd.fst.snd.snd).prodMk measurable_snd.snd
  have hhit : Measurable (fun q ↦ postExitTime a (proj3 q).1.1 (proj3 q).1.2 k (proj3 q).2) :=
    (measurable_postExitTime a k).comp hproj3
  let cond2 : Set (ℝ≥0 × ((ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ))) :=
    {q | (q.1 : WithTop ℝ≥0) < postExitTime a (proj3 q).1.1 (proj3 q).1.2 k (proj3 q).2}
  have hcond2 : MeasurableSet cond2 :=
    measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_fst) hhit
  let proj4 : ℝ≥0 × ((ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ)) → ((ℝ × ℝ) × C(ℝ≥0, ℝ)) × ℝ≥0 :=
    fun q ↦ (((a - 2 * q.2.1.2.1, q.2.1.2.2), q.2.2), q.1)
  have hproj4 : Measurable proj4 :=
    (((measurable_const.sub (measurable_const.mul measurable_snd.fst.snd.fst)).prodMk
      measurable_snd.fst.snd.snd).prodMk measurable_snd.snd).prodMk measurable_fst
  have hlin : Measurable (fun q ↦ linSol (proj4 q).1.1.1 (proj4 q).1.1.2
      (fun s ↦ (proj4 q).1.2 s - (proj4 q).1.2 0) (proj4 q).2) :=
    measurable_linSol_uncurry.comp hproj4
  have hcoeff : Measurable (fun q : ℝ≥0 × ((ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ)) ↦
      1 + (-2 * q.2.1.2.1) ^ 2) :=
    measurable_const.add ((measurable_const.mul measurable_snd.fst.snd.fst).pow_const 2)
  have hval : Measurable (fun q : ℝ≥0 × ((ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ)) ↦
      ENNReal.ofReal ((1 + (-2 * q.2.1.2.1) ^ 2) *
        (linSol (proj4 q).1.1.1 (proj4 q).1.1.2
          (fun s ↦ (proj4 q).1.2 s - (proj4 q).1.2 0) (proj4 q).2) ^ 2)) :=
    (hcoeff.mul (hlin.pow_const 2)).ennreal_ofReal
  have hF_meas : Measurable (fun q : ℝ≥0 × ((ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ)) ↦ g_fn q.2 q.1) :=
    hval.ite (hcond1.inter hcond2) measurable_const
  exact hF_meas.lintegral_prod_left'

private lemma shiftedPath_sub_zero_eq {Ω : Type*} {T : ℝ≥0} {a : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {k : ℕ} (hcont : ∀ ω, Continuous (W · ω)) {ω : Ω} (hω : ω ∈ epochOccurs T a W k)
    (s : ℝ≥0) :
    shiftedPath W (epochBoundedStop T a W k) hcont ω s -
      shiftedPath W (epochBoundedStop T a W k) hcont ω 0 =
      W ((epochStartTime a W k ω).untopD 0 + s) ω - W ((epochStartTime a W k ω).untopD 0) ω := by
  have hu : (epochBoundedStop T a W k ω).untopD 0 = (epochStartTime a W k ω).untopD 0 := by
    rw [untopD_epochBoundedStop_eq_of_occurs hω, WithTop.untopD_coe]
  rw [shiftedPath_zero, sub_zero, shiftedPath_apply, shiftedBrownian_apply, hu, add_comm]

/-- On `ω ∈ epochOccurs T a W k`, the local branch `epochBranchPath a (W · ω) k r` agrees for
all `r : ℝ≥0` with `linSol (a - 2 * g) y₀ (γ - γ 0) r`. -/
theorem epochBranchPath_eq_linSol_shiftedPath {Ω : Type*} {T : ℝ≥0} {a : ℝ}
    {W : ℝ≥0 → Ω → ℝ} {k : ℕ} (hcont : ∀ ω, Continuous (W · ω)) {ω : Ω}
    (hω : ω ∈ epochOccurs T a W k) (r : ℝ≥0) :
    epochBranchPath a (fun s ↦ W s ω) k r =
      linSol (a - 2 * epochGainVar a W k ω) (epochStateInitPath a (fun s ↦ W s ω) k)
        (fun s ↦ shiftedPath W (epochBoundedStop T a W k) hcont ω s -
          shiftedPath W (epochBoundedStop T a W k) hcont ω 0) r := by
  have hfun : (fun s ↦ shiftedPath W (epochBoundedStop T a W k) hcont ω s -
      shiftedPath W (epochBoundedStop T a W k) hcont ω 0) =
      fun s ↦ W ((epochStartTime a W k ω).untopD 0 + s) ω -
        W ((epochStartTime a W k ω).untopD 0) ω :=
    funext (shiftedPath_sub_zero_eq hcont hω)
  rw [hfun]
  rfl

/-- On `ω ∈ epochOccurs T a W k`, `epochStartTime a W (k + 1) ω` equals
`u + postExitTime a g y₀ k γ`. -/
theorem epochStartTime_succ_eq_add_postExitTime {Ω : Type*} {T : ℝ≥0} {a : ℝ}
    {W : ℝ≥0 → Ω → ℝ} {k : ℕ} (hcont : ∀ ω, Continuous (W · ω)) {ω : Ω}
    (hω : ω ∈ epochOccurs T a W k) :
    epochStartTime a W (k + 1) ω =
      (((epochBoundedStop T a W k ω).untopD (0 : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0) +
        postExitTime a (epochGainVar a W k ω) (epochStateInitPath a (fun s ↦ W s ω) k) k
          (shiftedPath W (epochBoundedStop T a W k) hcont ω) := by
  let u : ℝ≥0 := (epochBoundedStop T a W k ω).untopD (0 : ℝ≥0)
  have hu : epochStartTime a W k ω = (u : WithTop ℝ≥0) :=
    untopD_epochBoundedStop_eq_of_occurs hω
  have hst : (epochStatePath a (fun s ↦ W s ω) k).start = (u : WithTop ℝ≥0) := hu
  have hbr : (fun r (_ : Unit) ↦ epochStepBranch a (fun s ↦ W s ω)
        (epochStatePath a (fun s ↦ W s ω) k) r) =
      fun r (_ : Unit) ↦ linSol (a - 2 * epochGainVar a W k ω)
        (epochStateInitPath a (fun s ↦ W s ω) k)
        (fun s ↦ shiftedPath W (epochBoundedStop T a W k) hcont ω s -
          shiftedPath W (epochBoundedStop T a W k) hcont ω 0) r := by
    ext r _; exact epochBranchPath_eq_linSol_shiftedPath hcont hω r
  have hh_eq : hittingAfter (fun r (_ : Unit) ↦
      epochStepBranch a (fun s ↦ W s ω) (epochStatePath a (fun s ↦ W s ω) k) r)
      {x : ℝ | (2 : ℝ) ^ k ≤ |x|} 0 () =
      postExitTime a (epochGainVar a W k ω) (epochStateInitPath a (fun s ↦ W s ω) k) k
        (shiftedPath W (epochBoundedStop T a W k) hcont ω) := by
    rw [postExitTime_def, hbr]
  rw [epochStartTime_def, epochStartPath_def, epochStatePath_succ_def, epochStep_def, hst]
  dsimp only []
  rw [hh_eq]
  cases postExitTime a (epochGainVar a W k ω) (epochStateInitPath a (fun s ↦ W s ω) k) k
      (shiftedPath W (epochBoundedStop T a W k) hcont ω) with
  | top => exact (WithTop.add_top _).symm
  | coe d => exact WithTop.coe_add u d

/-- On `ω ∈ epochOccurs T a W k`, `ω ∈ epochOccurs T a W (k + 1)` iff
`postExitTime a g y₀ k γ < T - u`. -/
theorem mem_epochOccurs_succ_iff_postExitTime {Ω : Type*} {T : ℝ≥0} {a : ℝ}
    {W : ℝ≥0 → Ω → ℝ} {k : ℕ} (hcont : ∀ ω, Continuous (W · ω)) {ω : Ω}
    (hω : ω ∈ epochOccurs T a W k) :
    ω ∈ epochOccurs T a W (k + 1) ↔
      postExitTime a (epochGainVar a W k ω) (epochStateInitPath a (fun s ↦ W s ω) k) k
        (shiftedPath W (epochBoundedStop T a W k) hcont ω) <
        ((T - (epochBoundedStop T a W k ω).untopD (0 : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0) := by
  let u : ℝ≥0 := (epochBoundedStop T a W k ω).untopD (0 : ℝ≥0)
  have huT : u < T := (untopD_epochBoundedStop_lt_iff T a W k ω).mpr hω
  rw [epochOccurs_def, mem_ofPred_eq, epochStartTime_succ_eq_add_postExitTime hcont hω]
  cases postExitTime a (epochGainVar a W k ω) (epochStateInitPath a (fun s ↦ W s ω) k) k
      (shiftedPath W (epochBoundedStop T a W k) hcont ω) with
  | top =>
      rw [add_top]
      exact ⟨fun h ↦ absurd h (not_lt_of_ge le_top), fun h ↦ absurd h (not_lt_of_ge le_top)⟩
  | coe d =>
      rw [← WithTop.coe_add u d, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
      exact (lt_tsub_iff_left (α := ℝ≥0)).symm

/-- On `ω ∈ epochOccurs T a W (k + 1)`, `epochGainVar a W (k + 1) ω = postEpochGain a g y₀ k γ`. -/
theorem epochGainVar_succ_eq_postEpochGain {Ω : Type*} {T : ℝ≥0} {a : ℝ}
    {W : ℝ≥0 → Ω → ℝ} {k : ℕ} (hcont : ∀ ω, Continuous (W · ω)) {ω : Ω}
    (hω1 : ω ∈ epochOccurs T a W (k + 1)) :
    epochGainVar a W (k + 1) ω =
      postEpochGain a (epochGainVar a W k ω) (epochStateInitPath a (fun s ↦ W s ω) k) k
        (shiftedPath W (epochBoundedStop T a W k) hcont ω) := by
  have hω : ω ∈ epochOccurs T a W k :=
    (epochStartTime_mono a W ω (Nat.le_succ k)).trans_lt hω1
  let u : ℝ≥0 := (epochBoundedStop T a W k ω).untopD (0 : ℝ≥0)
  have hu : epochStartTime a W k ω = (u : WithTop ℝ≥0) :=
    untopD_epochBoundedStop_eq_of_occurs hω
  have hst : (epochStatePath a (fun s ↦ W s ω) k).start = (u : WithTop ℝ≥0) := hu
  have hbr : (fun r (_ : Unit) ↦ epochStepBranch a (fun s ↦ W s ω)
        (epochStatePath a (fun s ↦ W s ω) k) r) =
      fun r (_ : Unit) ↦ linSol (a - 2 * epochGainVar a W k ω)
        (epochStateInitPath a (fun s ↦ W s ω) k)
        (fun s ↦ shiftedPath W (epochBoundedStop T a W k) hcont ω s -
          shiftedPath W (epochBoundedStop T a W k) hcont ω 0) r := by
    ext r _; exact epochBranchPath_eq_linSol_shiftedPath hcont hω r
  have hh_eq : hittingAfter (fun r (_ : Unit) ↦
      epochStepBranch a (fun s ↦ W s ω) (epochStatePath a (fun s ↦ W s ω) k) r)
      {x : ℝ | (2 : ℝ) ^ k ≤ |x|} 0 () =
      postExitTime a (epochGainVar a W k ω) (epochStateInitPath a (fun s ↦ W s ω) k) k
        (shiftedPath W (epochBoundedStop T a W k) hcont ω) := by
    rw [postExitTime_def, hbr]
  rw [epochGainVar_def, epochGainPath_def, epochStatePath_succ_def, epochStep_def, hst]
  dsimp only []
  rw [hh_eq]
  cases hpost : postExitTime a (epochGainVar a W k ω)
      (epochStateInitPath a (fun s ↦ W s ω) k) k
      (shiftedPath W (epochBoundedStop T a W k) hcont ω) with
  | top =>
      have htop : epochStartTime a W (k + 1) ω = ⊤ := by
        rw [epochStartTime_succ_eq_add_postExitTime hcont hω, hpost, add_top]
      rw [epochOccurs_def, mem_ofPred_eq, htop] at hω1
      exact absurd hω1 (not_lt_of_ge le_top)
  | coe d =>
      rw [postEpochGain_def]
      cases k with
      | zero => rfl
      | succ m =>
          simp only [hpost]
          rfl

/-- On `ω ∈ epochOccurs T a W k`, `epochCostENN T a W k ω = postEpochCostENN (T - u) a g y₀ k γ`.
-/
theorem epochCostENN_eq_postEpochCostENN {Ω : Type*} {T : ℝ≥0} {a : ℝ}
    {W : ℝ≥0 → Ω → ℝ} {k : ℕ} (hcont : ∀ ω, Continuous (W · ω)) {ω : Ω}
    (hω : ω ∈ epochOccurs T a W k) :
    epochCostENN T a W k ω =
      postEpochCostENN (T - (epochBoundedStop T a W k ω).untopD (0 : ℝ≥0)) a
        (epochGainVar a W k ω) (epochStateInitPath a (fun s ↦ W s ω) k) k
        (shiftedPath W (epochBoundedStop T a W k) hcont ω) := by
  let u : ℝ≥0 := (epochBoundedStop T a W k ω).untopD (0 : ℝ≥0)
  have hu : epochStartTime a W k ω = (u : WithTop ℝ≥0) :=
    untopD_epochBoundedStop_eq_of_occurs hω
  have huT : u < T := (untopD_epochBoundedStop_lt_iff T a W k ω).mpr hω
  let d_ext := postExitTime a (epochGainVar a W k ω) (epochStateInitPath a (fun s ↦ W s ω) k) k
    (shiftedPath W (epochBoundedStop T a W k) hcont ω)
  have hk1 : epochStartTime a W (k + 1) ω = (u : WithTop ℝ≥0) + d_ext :=
    epochStartTime_succ_eq_add_postExitTime hcont hω
  let F : ℝ≥0 → ℝ≥0∞ := fun τ ↦
    if (τ : WithTop ℝ≥0) < d_ext then
      ENNReal.ofReal ((1 + (-2 * epochGainVar a W k ω) ^ 2) *
        (linSol (a - 2 * epochGainVar a W k ω) (epochStateInitPath a (fun s ↦ W s ω) k)
          (fun s ↦ shiftedPath W (epochBoundedStop T a W k) hcont ω s -
            shiftedPath W (epochBoundedStop T a W k) hcont ω 0) τ) ^ 2)
    else 0
  let G : ℝ≥0 → ℝ≥0∞ := fun s ↦
    if epochStartTime a W k ω ≤ (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω then
      ENNReal.ofReal (starStateProcess a W s ω ^ 2 + starCtrlProcess a W s ω ^ 2)
    else 0
  have hG_shift (τ : ℝ≥0) : G (u + τ) = F τ := by
    have hle_u : epochStartTime a W k ω ≤ ((u + τ : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hu, WithTop.coe_le_coe]; exact le_self_add
    have hlt_iff : (((u + τ : ℝ≥0) : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω) ↔
        ((τ : WithTop ℝ≥0) < d_ext) := by
      rw [hk1]
      cases d_ext with
      | top =>
          rw [add_top]
          exact ⟨fun _ ↦ WithTop.coe_lt_top τ, fun _ ↦ WithTop.coe_lt_top _⟩
      | coe d =>
          rw [← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_lt_coe, add_lt_add_iff_left]
    by_cases hτd : (τ : WithTop ℝ≥0) < d_ext
    · have hlt_k1 : ((u + τ : ℝ≥0) : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω :=
        hlt_iff.mpr hτd
      have hst : starStateProcess a W (u + τ) ω =
          epochBranchPath a (fun s ↦ W s ω) k τ := by
        rw [starStateProcess_def, starStatePath_eq_branch a (hcont ω) hu le_self_add hlt_k1,
          add_tsub_cancel_left]
      have hct : starCtrlProcess a W (u + τ) ω =
          -2 * epochGainVar a W k ω * starStateProcess a W (u + τ) ω := by
        rw [starCtrlProcess_def, starCtrlPath_def,
          starEpochIndex_eq_of_mem (hcont ω) hle_u hlt_k1, epochGainVar_def, starStateProcess_def,
          mul_assoc]
      have hbr := epochBranchPath_eq_linSol_shiftedPath hcont hω τ
      have hsq : starStateProcess a W (u + τ) ω ^ 2 + starCtrlProcess a W (u + τ) ω ^ 2 =
          (1 + (-2 * epochGainVar a W k ω) ^ 2) *
            (linSol (a - 2 * epochGainVar a W k ω) (epochStateInitPath a (fun s ↦ W s ω) k)
              (fun s ↦ shiftedPath W (epochBoundedStop T a W k) hcont ω s -
                shiftedPath W (epochBoundedStop T a W k) hcont ω 0) τ) ^ 2 := by
        rw [hct, hst, hbr]; ring
      dsimp only [G, F]
      rw [ite_eq_left ⟨hle_u, hlt_k1⟩, ite_eq_left hτd, hsq]
    · have hnot : ¬ (epochStartTime a W k ω ≤ ((u + τ : ℝ≥0) : WithTop ℝ≥0) ∧
          ((u + τ : ℝ≥0) : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω) :=
        fun h ↦ hτd (hlt_iff.mp h.2)
      dsimp only [G, F]
      rw [ite_eq_right hnot, ite_eq_right hτd]
  have hG_lt (s : ℝ≥0) (hs : s < u) : G s = 0 := by
    have hnot : ¬ (epochStartTime a W k ω ≤ (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω) := fun h ↦
      (WithTop.coe_lt_coe.mpr hs).not_ge (hu ▸ h.1)
    exact ite_eq_right hnot
  have hG_shift_all (τ : ℝ≥0) (_ : τ ∈ Ioc 0 (T - u)) : G (u + τ) = F τ := hG_shift τ
  have hIoc_split : ∫⁻ s in Ioc 0 T, G s ∂nnvolume =
      (∫⁻ s in Ioc 0 u, G s ∂nnvolume) + ∫⁻ s in Ioc u T, G s ∂nnvolume := by
    have hunion : Ioc 0 T = Ioc 0 u ∪ Ioc u T := (Ioc_union_Ioc_eq_Ioc zero_le huT.le).symm
    rw [hunion, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le (le_refl u))]
  have hzero_left : ∫⁻ s in Ioc 0 u, G s ∂nnvolume = 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact setLIntegral_eq_zero measurableSet_Ioo fun s hs ↦ hG_lt s hs.2
  have hshift_Ioc : ∫⁻ s in Ioc u T, G s ∂nnvolume =
      ∫⁻ τ in Ioc 0 (T - u), G (u + τ) ∂nnvolume := by
    let shift : ℝ≥0 → ℝ≥0 := fun τ ↦ u + τ
    have hshift_meas : Measurable shift := (continuous_const.add continuous_id').measurable
    have hmap : (nnvolume.restrict (Ioc 0 (T - u))).map shift = nnvolume.restrict (Ioc u T) := by
      ext s hs
      rw [Measure.map_apply hshift_meas hs, Measure.restrict_apply (hshift_meas hs),
        Measure.restrict_apply hs]
      have him : shift '' (shift ⁻¹' s ∩ Ioc 0 (T - u)) = s ∩ Ioc u T := by
        ext y; simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioc, shift]
        constructor
        · rintro ⟨τ, ⟨hys, h0, hle⟩, rfl⟩
          exact ⟨hys, lt_add_of_pos_right u h0,
            (add_le_add_right hle u).trans_eq (add_tsub_cancel_of_le huT.le)⟩
        · rintro ⟨hys, huy, hyT⟩
          refine ⟨y - u, ⟨by rwa [add_tsub_cancel_of_le huy.le], tsub_pos_of_lt huy,
            tsub_le_tsub_right hyT u⟩, add_tsub_cancel_of_le huy.le⟩
      let S₁ : Set ℝ := ((↑) : ℝ≥0 → ℝ) '' (shift ⁻¹' s ∩ Ioc 0 (T - u))
      let S₂ : Set ℝ := ((↑) : ℝ≥0 → ℝ) '' (s ∩ Ioc u T)
      have hS₁ : S₁ = (fun r : ℝ ↦ (- (u : ℝ)) + r) '' S₂ := by
        have hS2_eq : S₂ = ((↑) : ℝ≥0 → ℝ) '' (shift '' (shift ⁻¹' s ∩ Ioc 0 (T - u))) := by
          rw [him]
        rw [hS2_eq]
        ext r
        simp only [S₁, mem_image, shift]
        constructor
        · rintro ⟨τ, hτ, rfl⟩
          refine ⟨(u : ℝ) + (τ : ℝ), ⟨u + τ, ⟨τ, hτ, rfl⟩, NNReal.coe_add u τ⟩, ?_⟩
          ring
        · rintro ⟨x, ⟨y, ⟨τ, hτ, rfl⟩, rfl⟩, rfl⟩
          refine ⟨τ, hτ, ?_⟩
          rw [NNReal.coe_add]
          ring
      have hvol : volume S₁ = volume S₂ := by
        rw [hS₁]
        have heq_pre : (fun r : ℝ ↦ (- (u : ℝ)) + r) '' S₂ =
            (fun r : ℝ ↦ (u : ℝ) + r) ⁻¹' S₂ := by
          ext r
          simp only [mem_image, mem_preimage]
          exact ⟨fun ⟨x, hx, h⟩ ↦ by rw [← h]; simpa using hx,
            fun h ↦ ⟨(u : ℝ) + r, h, by ring⟩⟩
        rw [heq_pre, measure_preimage_add]
      rw [nnvolume_apply, nnvolume_apply]
      exact hvol
    have hG_meas : Measurable G := by
      have hq_cont := continuous_starStatePath a (hcont ω)
      have hu_meas : Measurable (fun s ↦ starCtrlProcess a W s ω) := by
        let kT := starEpochIndex a (fun r ↦ W r ω)
        have idx_mono : Monotone kT := fun s₁ s₂ hs ↦ by
          by_contra hgt
          exact (((starEpochIndex_spec a (hcont ω) s₂).2.trans_le
            ((epochStartPath_mono a (fun r ↦ W r ω) (Nat.succ_le_of_lt (not_le.mp hgt))).trans
              (starEpochIndex_spec a (hcont ω) s₁).1)).trans_le (WithTop.coe_le_coe.mpr hs)).false
        exact (measurable_const.mul ((measurable_from_top
          (f := epochGainPath a (fun r ↦ W r ω))).comp idx_mono.measurable)).mul
            hq_cont.measurable
      have hset : MeasurableSet {s : ℝ≥0 | epochStartTime a W k ω ≤ (s : WithTop ℝ≥0) ∧
          (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω} := by
        have h1 : MeasurableSet {s : ℝ≥0 | epochStartTime a W k ω ≤ (s : WithTop ℝ≥0)} := by
          cases hk : epochStartTime a W k ω with
          | top =>
              have : {s : ℝ≥0 | (⊤ : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} = ∅ := by
                ext s; exact iff_of_false (not_le.mpr (WithTop.coe_lt_top s)) (notMem_empty s)
              rw [this]; exact MeasurableSet.empty
          | coe u₀ => convert measurableSet_Ici (a := u₀) using 1; ext s; exact WithTop.coe_le_coe
        have h2 : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω} := by
          cases hk1' : epochStartTime a W (k + 1) ω with
          | top =>
              have : {s : ℝ≥0 | (s : WithTop ℝ≥0) < ⊤} = univ := by
                ext s; exact iff_of_true (WithTop.coe_lt_top s) trivial
              rw [this]; exact MeasurableSet.univ
          | coe v₀ => convert measurableSet_Iio (a := v₀) using 1; ext s; exact WithTop.coe_lt_coe
        exact h1.inter h2
      exact (((hq_cont.measurable.pow_const 2).add (hu_meas.pow_const 2)).ennreal_ofReal).ite hset
        measurable_const
    rw [← hmap, lintegral_map hG_meas hshift_meas]
  rw [epochCostENN_def]
  change ∫⁻ s in Ioc 0 T, G s ∂nnvolume = postEpochCostENN (T - u) a (epochGainVar a W k ω)
    (epochStateInitPath a (fun s ↦ W s ω) k) k (shiftedPath W (epochBoundedStop T a W k) hcont ω)
  rw [hIoc_split, hzero_left, zero_add, hshift_Ioc, postEpochCostENN_def]
  exact setLIntegral_congr_fun measurableSet_Ioc hG_shift_all

end DeterministicPostOperators

/-! ### 5. Disintegrated Fubini / Markov Factorization Theorems -/

section DisintegratedFactorization

/-- Exact strong-Markov disintegration of `P (A ∩ {ω | (Z ω, shiftedPath W τ hcont ω) ∈ S})`
for any `hτ.measurableSpace`-measurable `Z`, `hτ.measurableSpace`-measurable event `A`, and
jointly measurable set `S : Set (α × C(ℝ≥0, ℝ))`. -/
theorem measure_inter_preimage_stopped_eq {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {Z : Ω → α} (hZ : Measurable[hτ.measurableSpace] Z)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {S : Set (α × C(ℝ≥0, ℝ))} (hS : MeasurableSet S) :
    P (A ∩ {ω | (Z ω, shiftedPath W τ hcont ω) ∈ S}) =
      ∫⁻ ω in A, (P.map (shiftedPath W τ hcont)) {γ | (Z ω, γ) ∈ S} ∂P := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hsp_meas : Measurable (shiftedPath W τ hcont) := measurable_shiftedPath hW_meas hcont hτ
  have hA_amb : MeasurableSet A := hτ.measurableSpace_le _ hA
  let Z' : Ω → α × Bool := fun ω ↦ (Z ω, decide (ω ∈ A))
  have hZ'_stopped : Measurable[hτ.measurableSpace] Z' := by
    refine hZ.prodMk ?_
    intro s _
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have : (fun ω ↦ decide (ω ∈ A)) ⁻¹' s = univ := by
        ext ω; by_cases h : ω ∈ A <;> simp [h, ht, hf]
      rw [this]; exact MeasurableSet.univ
    · have : (fun ω ↦ decide (ω ∈ A)) ⁻¹' s = A := by
        ext ω; by_cases h : ω ∈ A <;> simp [h, ht, hf]
      rw [this]; exact hA
    · have : (fun ω ↦ decide (ω ∈ A)) ⁻¹' s = Aᶜ := by
        ext ω; by_cases h : ω ∈ A <;> simp [h, ht, hf]
      rw [this]; exact hA.compl
    · have : (fun ω ↦ decide (ω ∈ A)) ⁻¹' s = ∅ := by
        ext ω; by_cases h : ω ∈ A <;> simp [h, ht, hf]
      rw [this]; exact @MeasurableSet.empty _ hτ.measurableSpace
  have hZ'_amb : Measurable Z' := hZ'_stopped.mono hτ.measurableSpace_le le_rfl
  have hprod := (indepFun_of_measurable_stopped hW hcont hτ hτ_fin hZ'_stopped).2
  let S' : Set ((α × Bool) × C(ℝ≥0, ℝ)) := {q | q.1.2 = true ∧ (q.1.1, q.2) ∈ S}
  have hS'_meas : MeasurableSet S' := by
    have h1 : MeasurableSet {q : (α × Bool) × C(ℝ≥0, ℝ) | q.1.2 = true} :=
      (measurableSet_singleton true).preimage measurable_fst.snd
    have h2 : MeasurableSet {q : (α × Bool) × C(ℝ≥0, ℝ) | (q.1.1, q.2) ∈ S} :=
      hS.preimage (measurable_fst.fst.prodMk measurable_snd)
    exact h1.inter h2
  let μ_W : Measure C(ℝ≥0, ℝ) := P.map (shiftedPath W τ hcont)
  have hprob_W : IsProbabilityMeasure μ_W := inferInstance
  have hmap_lhs : P (A ∩ {ω | (Z ω, shiftedPath W τ hcont ω) ∈ S}) =
      (P.map (fun ω ↦ (Z' ω, shiftedPath W τ hcont ω))) S' := by
    rw [Measure.map_apply (hZ'_amb.prodMk hsp_meas) hS'_meas]
    congr 1; ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, S', Z', decide_eq_true_eq]
  rw [hmap_lhs, hprod, Measure.prod_apply hS'_meas]
  have hmap_Z' : ∫⁻ p, μ_W (Prod.mk p ⁻¹' S') ∂(P.map Z') =
      ∫⁻ ω, μ_W (Prod.mk (Z' ω) ⁻¹' S') ∂P :=
    lintegral_map (measurable_measure_prodMk_left hS'_meas) hZ'_amb
  rw [hmap_Z', ← lintegral_indicator hA_amb]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ A
  · simp only [indicator_of_mem hω, Z', decide_eq_true_eq, hω, S', preimage_ofPred_eq, true_and]
    rfl
  · simp only [indicator_of_notMem hω, Z', decide_eq_false hω, S', preimage_ofPred_eq,
      Bool.false_eq_true, false_and, ofPred_false, measure_empty]

/-- Upper disintegration bound: if `μ_W {γ | (Z ω, γ) ∈ S} ≤ M` for every `ω ∈ A`, then
`P (A ∩ {ω | (Z ω, shiftedPath W τ hcont ω) ∈ S}) ≤ M * P A`. -/
theorem measure_inter_le_mul_of_forall_stopped {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {Z : Ω → α} (hZ : Measurable[hτ.measurableSpace] Z)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {S : Set (α × C(ℝ≥0, ℝ))} (hS : MeasurableSet S)
    {M : ℝ≥0∞} (hM : ∀ ω ∈ A, (P.map (shiftedPath W τ hcont)) {γ | (Z ω, γ) ∈ S} ≤ M) :
    P (A ∩ {ω | (Z ω, shiftedPath W τ hcont ω) ∈ S}) ≤ M * P A := by
  have hA_amb : MeasurableSet A := hτ.measurableSpace_le _ hA
  rw [measure_inter_preimage_stopped_eq hW hcont hτ hτ_fin hZ hA hS]
  calc ∫⁻ ω in A, (P.map (shiftedPath W τ hcont)) {γ | (Z ω, γ) ∈ S} ∂P
      ≤ ∫⁻ _ in A, M ∂P := setLIntegral_mono' hA_amb hM
    _ = M * P A := setLIntegral_const A M

/-- Lower disintegration bound: if `M ≤ μ_W {γ | (Z ω, γ) ∈ S}` for every `ω ∈ A`, then
`M * P A ≤ P (A ∩ {ω | (Z ω, shiftedPath W τ hcont ω) ∈ S})`. -/
theorem measure_inter_ge_mul_of_forall_stopped {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {Z : Ω → α} (hZ : Measurable[hτ.measurableSpace] Z)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {S : Set (α × C(ℝ≥0, ℝ))} (hS : MeasurableSet S)
    {M : ℝ≥0∞} (hM : ∀ ω ∈ A, M ≤ (P.map (shiftedPath W τ hcont)) {γ | (Z ω, γ) ∈ S}) :
    M * P A ≤ P (A ∩ {ω | (Z ω, shiftedPath W τ hcont ω) ∈ S}) := by
  have hA_amb : MeasurableSet A := hτ.measurableSpace_le _ hA
  rw [measure_inter_preimage_stopped_eq hW hcont hτ hτ_fin hZ hA hS]
  calc M * P A = ∫⁻ _ in A, M ∂P := (setLIntegral_const A M).symm
    _ ≤ ∫⁻ ω in A, (P.map (shiftedPath W τ hcont)) {γ | (Z ω, γ) ∈ S} ∂P := by
        refine setLIntegral_mono_ae' hA_amb (Eventually.of_forall hM)

/-- Disintegrated Tonelli/Fubini factorization of the epoch cost `epochCostENN T a W k` over any
`hτ.measurableSpace`-measurable subset `A ⊆ epochOccurs T a W k`. -/
theorem setLIntegral_epochCostENN_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) {A : Set Ω} (hA_sub : A ⊆ epochOccurs T a W k)
    (hA_meas :
      MeasurableSet[(isStoppingTime_epochBoundedStop hW.adapted hcont T a k).measurableSpace] A) :
    ∫⁻ ω in A, epochCostENN T a W k ω ∂P =
      ∫⁻ ω in A, ∫⁻ γ,
        postEpochCostENN (T - (epochBoundedStop T a W k ω).untopD 0) a (epochGainVar a W k ω)
          (epochStateInitPath a (fun s ↦ W s ω) k) k γ ∂(P.map
            (shiftedPath W (epochBoundedStop T a W k) hcont)) ∂P := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := epochBoundedStop T a W k
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_epochBoundedStop hW.adapted hcont T a k
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := ae_of_all P (epochBoundedStop_ne_top T a W k)
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hsp_meas : Measurable (shiftedPath W τ hcont) := measurable_shiftedPath hW_meas hcont hτ
  have hA_amb : MeasurableSet A := hτ.measurableSpace_le _ hA_meas
  let Z : Ω → ℝ≥0 × ℝ × ℝ := fun ω ↦ (T - (τ ω).untopD 0,
    if ω ∈ epochOccurs T a W k then epochGainVar a W k ω else 0,
    if ω ∈ epochOccurs T a W k then epochStateInitPath a (fun s ↦ W s ω) k else 0)
  have hZ_stopped : Measurable[hτ.measurableSpace] Z := by
    have hpre_meas := measurable_epochPreState hW.adapted hcont T a k
    have hsub : Measurable[hτ.measurableSpace] (fun ω ↦ T - (τ ω).untopD 0) :=
      measurable_const.sub (measurable_fst.comp hpre_meas)
    have hZ_eq : Z = fun ω ↦ (T - (epochPreState T a W k ω).1,
        (epochPreState T a W k ω).2.1, (epochPreState T a W k ω).2.2) := by
      ext ω <;> rfl
    rw [hZ_eq]
    exact hsub.prodMk ((measurable_fst.comp (measurable_snd.comp hpre_meas)).prodMk
      (measurable_snd.comp (measurable_snd.comp hpre_meas)))
  let Z' : Ω → (ℝ≥0 × ℝ × ℝ) × Bool := fun ω ↦ (Z ω, decide (ω ∈ A))
  have hZ'_stopped : Measurable[hτ.measurableSpace] Z' := by
    refine hZ_stopped.prodMk ?_
    intro s _
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have : (fun ω ↦ decide (ω ∈ A)) ⁻¹' s = univ := by
        ext ω; by_cases h : ω ∈ A <;> simp [h, ht, hf]
      rw [this]; exact MeasurableSet.univ
    · have : (fun ω ↦ decide (ω ∈ A)) ⁻¹' s = A := by
        ext ω; by_cases h : ω ∈ A <;> simp [h, ht, hf]
      rw [this]; exact hA_meas
    · have : (fun ω ↦ decide (ω ∈ A)) ⁻¹' s = Aᶜ := by
        ext ω; by_cases h : ω ∈ A <;> simp [h, ht, hf]
      rw [this]; exact hA_meas.compl
    · have : (fun ω ↦ decide (ω ∈ A)) ⁻¹' s = ∅ := by
        ext ω; by_cases h : ω ∈ A <;> simp [h, ht, hf]
      rw [this]; exact @MeasurableSet.empty _ hτ.measurableSpace
  have hZ'_amb : Measurable Z' := hZ'_stopped.mono hτ.measurableSpace_le le_rfl
  have hprod := (indepFun_of_measurable_stopped hW hcont hτ hτ_fin hZ'_stopped).2
  let μ_W : Measure C(ℝ≥0, ℝ) := P.map (shiftedPath W τ hcont)
  have hprob_W : IsProbabilityMeasure μ_W := inferInstance
  let Φ : ((ℝ≥0 × ℝ × ℝ) × Bool) × C(ℝ≥0, ℝ) → ℝ≥0∞ := fun q ↦
    if q.1.2 = true then postEpochCostENN q.1.1.1 a q.1.1.2.1 q.1.1.2.2 k q.2 else 0
  have hΦ_meas : Measurable Φ := by
    have hm_cost : Measurable (fun q : ((ℝ≥0 × ℝ × ℝ) × Bool) × C(ℝ≥0, ℝ) ↦
        postEpochCostENN q.1.1.1 a q.1.1.2.1 q.1.1.2.2 k q.2) :=
      (measurable_postEpochCostENN a k).comp (measurable_fst.fst.prodMk measurable_snd)
    have hset : MeasurableSet {q : ((ℝ≥0 × ℝ × ℝ) × Bool) × C(ℝ≥0, ℝ) | q.1.2 = true} :=
      (measurableSet_singleton true).preimage measurable_fst.snd
    exact hm_cost.ite hset measurable_const
  have hlhs_congr : ∫⁻ ω in A, epochCostENN T a W k ω ∂P =
      ∫⁻ ω, Φ (Z' ω, shiftedPath W τ hcont ω) ∂P := by
    rw [← lintegral_indicator hA_amb]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ A
    · have hocc : ω ∈ epochOccurs T a W k := hA_sub hω
      simp only [indicator_of_mem hω, Φ, Z', Z, decide_eq_true_eq, hω, hocc, ite_true]
      exact epochCostENN_eq_postEpochCostENN hcont hocc
    · simp only [indicator_of_notMem hω, Φ, Z', decide_eq_false hω, Bool.false_eq_true, ite_false]
  rw [hlhs_congr, ← lintegral_map hΦ_meas (hZ'_amb.prodMk hsp_meas), hprod,
    lintegral_prod _ hΦ_meas.aemeasurable, lintegral_map (hΦ_meas.lintegral_prod_right) hZ'_amb,
    ← lintegral_indicator hA_amb]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ A
  · have hocc : ω ∈ epochOccurs T a W k := hA_sub hω
    simp only [indicator_of_mem hω, Φ, Z', Z, decide_eq_true_eq, hω, hocc, ite_true]
    rfl
  · simp only [indicator_of_notMem hω, Φ, Z', decide_eq_false hω, Bool.false_eq_true, ite_false,
      lintegral_zero]

/-- Exact second-moment upper bound on the expected post-stopping epoch cost under `μ_W` for any
non-zero closed-loop drift `b = a - 2 * g ≠ 0`, plus the explicit closed-form bound when `b < 0`. -/
theorem lintegral_postEpochCostENN_le {μ : Measure C(ℝ≥0, ℝ)}
    (hB : IsBrownianReal (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) μ)
    (rem : ℝ≥0) {a g : ℝ} (y₀ : ℝ) (k : ℕ) (hb : a - 2 * g ≠ 0) :
    ∫⁻ γ, postEpochCostENN rem a g y₀ k γ ∂μ ≤
      ENNReal.ofReal ((1 + (-2 * g) ^ 2) *
        ∫ s in (0 : ℝ)..(rem : ℝ),
          (y₀ ^ 2 * Real.exp (2 * (a - 2 * g) * s) +
            (Real.exp (2 * (a - 2 * g) * s) - 1) / (2 * (a - 2 * g)))) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let b : ℝ := a - 2 * g
  let L : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun τ γ ↦ linSol b y₀ (fun s ↦ γ s - γ 0) τ
  have hL_meas : Measurable (Function.uncurry L) := by
    have hcomp : Function.uncurry L =
        (fun q : ((ℝ × ℝ) × C(ℝ≥0, ℝ)) × ℝ≥0 ↦
          linSol q.1.1.1 q.1.1.2 (fun s ↦ q.1.2 s - q.1.2 0) q.2) ∘
          fun q : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (((b, y₀), q.2), q.1) := rfl
    rw [hcomp]
    exact measurable_linSol_uncurry.comp
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have hstep1 : ∫⁻ γ, postEpochCostENN rem a g y₀ k γ ∂μ ≤
      ∫⁻ γ, ∫⁻ τ in Ioc 0 rem,
        ENNReal.ofReal ((1 + (-2 * g) ^ 2) * (L τ γ) ^ 2) ∂nnvolume ∂μ := by
    refine lintegral_mono fun γ ↦ ?_
    rw [postEpochCostENN_def]
    refine setLIntegral_mono' measurableSet_Ioc fun τ _ ↦ ?_
    split_ifs <;> simp [L, b]
  have hf_meas : Measurable (fun q : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      ENNReal.ofReal ((1 + (-2 * g) ^ 2) * (L q.1 q.2) ^ 2)) :=
    ((measurable_const.mul (hL_meas.pow_const 2)).ennreal_ofReal)
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 rem)) := by
    constructor; rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top
  have hswap : ∫⁻ γ, ∫⁻ τ in Ioc 0 rem,
      ENNReal.ofReal ((1 + (-2 * g) ^ 2) * (L τ γ) ^ 2) ∂nnvolume ∂μ =
      ∫⁻ τ in Ioc 0 rem, ∫⁻ γ,
        ENNReal.ofReal ((1 + (-2 * g) ^ 2) * (L τ γ) ^ 2) ∂μ ∂nnvolume :=
    (lintegral_prod_symm' _ hf_meas).symm.trans (lintegral_prod _ hf_meas.aemeasurable)
  have hinner (τ : ℝ≥0) : ∫⁻ γ, ENNReal.ofReal ((1 + (-2 * g) ^ 2) * (L τ γ) ^ 2) ∂μ =
      ENNReal.ofReal ((1 + (-2 * g) ^ 2) *
        (y₀ ^ 2 * Real.exp (2 * b * (τ : ℝ)) +
          (Real.exp (2 * b * (τ : ℝ)) - 1) / (2 * b))) := by
    have hmem : MemLp (fun γ ↦ L τ γ) 2 μ := memLp_linSol hB.toIsPreBrownianReal hB.cont b y₀ τ
    have hint_sq : Integrable (fun γ ↦ (L τ γ) ^ 2) μ := hmem.integrable_sq
    have hint_mul : Integrable (fun γ ↦ (1 + (-2 * g) ^ 2) * (L τ γ) ^ 2) μ :=
      hint_sq.const_mul _
    have hnn : 0 ≤ᵐ[μ] fun γ ↦ (1 + (-2 * g) ^ 2) * (L τ γ) ^ 2 :=
      ae_of_all μ fun γ ↦ mul_nonneg (by positivity) (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_mul hnn, integral_const_mul,
      integral_sq_linSol_eq hB.toIsPreBrownianReal hB.cont hb y₀ τ]
  have hint_nn : ∫⁻ τ in Ioc 0 rem,
      ENNReal.ofReal ((1 + (-2 * g) ^ 2) *
        (y₀ ^ 2 * Real.exp (2 * b * (τ : ℝ)) +
          (Real.exp (2 * b * (τ : ℝ)) - 1) / (2 * b))) ∂nnvolume =
      ENNReal.ofReal ((1 + (-2 * g) ^ 2) *
        ∫ s in (0 : ℝ)..(rem : ℝ),
          (y₀ ^ 2 * Real.exp (2 * b * s) + (Real.exp (2 * b * s) - 1) / (2 * b))) := by
    let φ : ℝ → ℝ := fun s ↦ (1 + (-2 * g) ^ 2) *
      (y₀ ^ 2 * Real.exp (2 * b * s) + (Real.exp (2 * b * s) - 1) / (2 * b))
    have hφ_cont : Continuous φ :=
      continuous_const.mul
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id'))).add
          (((Real.continuous_exp.comp
            (continuous_const.mul continuous_id')).sub continuous_const).div_const (2 * b)))
    have hφ_nn (τ : ℝ≥0) : 0 ≤ φ (τ : ℝ) := by
      have hint_eq := integral_sq_linSol_eq hB.toIsPreBrownianReal hB.cont hb y₀ τ
      have hsq_nn : 0 ≤ ∫ γ, (L τ γ) ^ 2 ∂μ := integral_nonneg fun γ ↦ sq_nonneg _
      rw [hint_eq] at hsq_nn
      exact mul_nonneg (by positivity) hsq_nn
    have hmap_nn : (nnvolume.restrict (Ioc 0 rem)).map ((↑) : ℝ≥0 → ℝ) =
        volume.restrict (Ioc (0 : ℝ) (rem : ℝ)) := by
      have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
        NNReal.isClosedEmbedding_coe.measurableEmbedding
      have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (rem : ℝ) = Ioc 0 rem := by
        ext x; simp [NNReal.coe_le_coe]
      rw [← hpre, ← he.restrict_map, map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr fun x hx ↦ mem_Ici.mpr (mem_Ioc.mp hx).1.le]
    have hint_real : IntegrableOn φ (Ioc (0 : ℝ) (rem : ℝ)) volume :=
      hφ_cont.integrableOn_Ioc
    have hφ_ae : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (rem : ℝ))] φ :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        simpa [Real.coe_toNNReal s hs.1.le] using hφ_nn s.toNNReal
    rw [← lintegral_congr (fun τ ↦ rfl),
      ← lintegral_map (hφ_cont.measurable.ennreal_ofReal) NNReal.continuous_coe.measurable,
      hmap_nn, ← ofReal_integral_eq_lintegral_ofReal hint_real hφ_ae,
      ← intervalIntegral.integral_of_le rem.coe_nonneg]
    congr 1
    exact intervalIntegral.integral_const_mul _ _
  refine hstep1.trans (le_of_eq (hswap.trans ?_))
  rw [setLIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ hinner τ]
  exact hint_nn

/-- Explicit closed-form upper bound on the expected post-stopping epoch cost when
`b = a - 2 * g < 0`:
$$\int \mathrm{postEpochCostENN}(\mathrm{rem}, a, g, y_0, k, \gamma)\,d\mu
  \le \mathrm{ENNReal.ofReal}\!\left(
    (1 + 4g^2)\,\frac{y_0^2 + \mathrm{rem}}{2\,|a - 2g|}\right).$$ -/
theorem lintegral_postEpochCostENN_le_of_neg {μ : Measure C(ℝ≥0, ℝ)}
    (hB : IsBrownianReal (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) μ)
    (rem : ℝ≥0) {a g : ℝ} (y₀ : ℝ) (k : ℕ) (hb : a - 2 * g < 0) :
    ∫⁻ γ, postEpochCostENN rem a g y₀ k γ ∂μ ≤
      ENNReal.ofReal ((1 + (-2 * g) ^ 2) *
        ((y₀ ^ 2 + (rem : ℝ)) / (2 * -(a - 2 * g)))) := by
  let b : ℝ := a - 2 * g
  have h1 := lintegral_postEpochCostENN_le hB rem y₀ k hb.ne
  refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have hdom : ∀ s ∈ uIcc (0 : ℝ) (rem : ℝ),
      y₀ ^ 2 * Real.exp (2 * b * s) + (Real.exp (2 * b * s) - 1) / (2 * b) ≤
        y₀ ^ 2 * Real.exp (2 * b * s) + 1 / (-2 * b) := fun s hs ↦ by
    rw [uIcc_of_le rem.coe_nonneg] at hs
    have hexp_pos : 0 < Real.exp (2 * b * s) := Real.exp_pos _
    have hdiv_le : (Real.exp (2 * b * s) - 1) / (2 * b) ≤ 1 / (-2 * b) := by
      have heq : (Real.exp (2 * b * s) - 1) / (2 * b) =
          (1 - Real.exp (2 * b * s)) / (-2 * b) := by
        have h2b : b ≠ 0 := hb.ne
        field_simp [h2b]
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hc1 : Continuous fun s : ℝ ↦
      y₀ ^ 2 * Real.exp (2 * b * s) + (Real.exp (2 * b * s) - 1) / (2 * b) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id'))).add
      (((Real.continuous_exp.comp
        (continuous_const.mul continuous_id')).sub continuous_const).div_const (2 * b))
  have hc2 : Continuous fun s : ℝ ↦ y₀ ^ 2 * Real.exp (2 * b * s) + 1 / (-2 * b) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id'))).add
      continuous_const
  have hint_mono : ∫ s in (0 : ℝ)..(rem : ℝ),
      (y₀ ^ 2 * Real.exp (2 * b * s) + (Real.exp (2 * b * s) - 1) / (2 * b)) ≤
      ∫ s in (0 : ℝ)..(rem : ℝ), (y₀ ^ 2 * Real.exp (2 * b * s) + 1 / (-2 * b)) :=
    intervalIntegral.integral_mono_on rem.coe_nonneg (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _) (fun s hs ↦ hdom s (uIcc_of_le rem.coe_nonneg ▸ hs))
  have hint_exp : ∫ s in (0 : ℝ)..(rem : ℝ), Real.exp (2 * b * s) =
      (1 - Real.exp (2 * b * (rem : ℝ))) / (-2 * b) := by
    have h2b : 2 * b ≠ 0 := by linarith
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) (rem : ℝ),
        HasDerivAt (fun x : ℝ ↦ Real.exp (2 * b * x) / (2 * b)) (Real.exp (2 * b * s)) s :=
      fun s _ ↦ by
        have h1 := ((hasDerivAt_id' s).const_mul (2 * b)).exp.div_const (2 * b)
        refine h1.congr_deriv ?_
        have hmul : Real.exp (2 * b * s) * (2 * b * 1) / (2 * b) = Real.exp (2 * b * s) := by
          rw [mul_one, mul_div_cancel_right₀ _ h2b]
        exact hmul
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).intervalIntegrable 0 _)]
    simp only [mul_zero, Real.exp_zero]
    field_simp [h2b]
    ring
  have hint_eval : ∫ s in (0 : ℝ)..(rem : ℝ), (y₀ ^ 2 * Real.exp (2 * b * s) + 1 / (-2 * b)) =
      y₀ ^ 2 * ((1 - Real.exp (2 * b * (rem : ℝ))) / (-2 * b)) + (rem : ℝ) / (-2 * b) := by
    have hadd : ∫ s in (0 : ℝ)..(rem : ℝ), (y₀ ^ 2 * Real.exp (2 * b * s) + 1 / (-2 * b)) =
        (∫ s in (0 : ℝ)..(rem : ℝ), y₀ ^ 2 * Real.exp (2 * b * s)) +
          ∫ _ in (0 : ℝ)..(rem : ℝ), (1 : ℝ) / (-2 * b) :=
      intervalIntegral.integral_add
        ((continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id'))).intervalIntegrable 0 _)
        (continuous_const.intervalIntegrable 0 _)
    rw [hadd, intervalIntegral.integral_const_mul, hint_exp, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hexp_le : (1 - Real.exp (2 * b * (rem : ℝ))) / (-2 * b) ≤ 1 / (-2 * b) :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (2 * b * (rem : ℝ))]) (by linarith)
  calc ∫ s in (0 : ℝ)..(rem : ℝ),
        (y₀ ^ 2 * Real.exp (2 * b * s) + (Real.exp (2 * b * s) - 1) / (2 * b))
      ≤ y₀ ^ 2 * ((1 - Real.exp (2 * b * (rem : ℝ))) / (-2 * b)) + (rem : ℝ) / (-2 * b) :=
        hint_mono.trans_eq hint_eval
    _ ≤ y₀ ^ 2 * (1 / (-2 * b)) + (rem : ℝ) / (-2 * b) := by
        gcongr
    _ = (y₀ ^ 2 + (rem : ℝ)) / (2 * -b) := by ring

end DisintegratedFactorization

end Papers.arxiv_2109_06350

end

