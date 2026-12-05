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

public import Papers.arxiv_2109_06350.StoppedSdeFactorization

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Preliminary Exit-Time and Tail-Deviation Bounds

Formalization of the exit-time and linear-SDE deviation lemmas from Section 3 of `arXiv:2109.06350`
(Jacob Carruth, Maximilian F. Eggl, Charles Fefferman, Clarence W. Rowley, Melanie Weber,
*"Controlling Unknown Linear Dynamics with Bounded Multiplicative Regret"*):

1. **Linear-SDE interval deviation bounds (``)**:
   `prob_abs_linSol_notMem_Icc_of_pos` (positive drift `b > 0`, arbitrary `t > 0`) and
   `prob_abs_linSol_notMem_Icc_of_small` (general `b ≠ 0`, small time `t ≤ 1 / (10 * |b|)`).
2. **Upper-gain deviation bound (``)**:
   `prob_postEpochGain_sub_ge_le` (post-stopping Brownian kernel),
   `measure_inter_epochGainVar_sub_ge_le`, and `cond_epochGainVar_sub_ge_le`, covering both
   `a - 2 * g ≠ 0` (via Ornstein–Uhlenbeck reflection) and `a - 2 * g = 0` (via Brownian
   reflection).
3. **Negative-drift epoch-entry bound (``)**:
   `prob_postExitTime_lt_of_neg_drift_le`, `measure_inter_epochOccurs_of_neg_drift_le` (sharp
   repaired bound with factor `1 + M` valid for all `0 < m < M`), and
   `measure_inter_epochOccurs_of_neg_drift_le_of_one_le` (matching `M` when `1 ≤ M`), plus
   conditional probability corollaries.

## Main declarations

* `Papers.arxiv_2109_06350.epochGainPath_nonneg`
* `Papers.arxiv_2109_06350.epochGainVar_nonneg`
* `Papers.arxiv_2109_06350.abs_linSol_at_postExitTime`
* `Papers.arxiv_2109_06350.prob_abs_linSol_notMem_Icc_of_pos`
* `Papers.arxiv_2109_06350.prob_abs_linSol_notMem_Icc_of_small`
* `Papers.arxiv_2109_06350.prob_postEpochGain_sub_ge_le`
* `Papers.arxiv_2109_06350.measure_inter_epochGainVar_sub_ge_le`
* `Papers.arxiv_2109_06350.cond_epochGainVar_sub_ge_le`
* `Papers.arxiv_2109_06350.prob_postExitTime_lt_of_neg_drift_le`
* `Papers.arxiv_2109_06350.measure_inter_epochOccurs_of_neg_drift_le`
* `Papers.arxiv_2109_06350.measure_inter_epochOccurs_of_neg_drift_le_of_one_le`
* `Papers.arxiv_2109_06350.cond_epochOccurs_of_neg_drift_le`

## Source correspondence

* `bounded_regret.tex`:
  * Section 3, ``: `prob_abs_linSol_notMem_Icc_of_pos`,
    `prob_abs_linSol_notMem_Icc_of_small`.
  * Section 3, ``: `prob_postEpochGain_sub_ge_le`,
    `measure_inter_epochGainVar_sub_ge_le`, `cond_epochGainVar_sub_ge_le`.
  * Section 3, ``: `prob_postExitTime_lt_of_neg_drift_le`,
    `measure_inter_epochOccurs_of_neg_drift_le`,
    `measure_inter_epochOccurs_of_neg_drift_le_of_one_le`, `cond_epochOccurs_of_neg_drift_le`.

## Formalization Notes

See `README.md#formalization-notes` for `` as $M \to 0^+$.
The sharp bound valid for all $0 < m < M$ uses factor $1 + M$ (matching $M$ whenever $1 \le M$).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2109_06350

/-! ### 1. Basic Epoch Gain, Exit-Time, and Conditioning Helpers -/

section Helpers

/-- Pathwise adaptive gain `epochGainPath a w k` is nonnegative for every `a`, continuous `w`,
and `k : ℕ`. -/
theorem epochGainPath_nonneg (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (k : ℕ) :
    0 ≤ epochGainPath a w k := by
  induction k with
  | zero => rw [epochGainPath_zero]
  | succ m _ =>
      cases m with
      | zero => rw [epochGainPath_one]
      | succ n =>
          by_cases hfin : epochStartPath a w (n + 2) < ⊤
          · exact (epochGainPath_pos a hw (by omega) hfin).le
          · have htop : epochStartPath a w (n + 2) = ⊤ := top_le_iff.mp (not_lt.mp hfin)
            rw [epochGainPath_def, epochStatePath_succ_def, epochStep_def]
            rw [epochStartPath_def, epochStatePath_succ_def, epochStep_def] at htop
            cases hm : (epochStatePath a w (n + 1)).start with
            | top => simp
            | coe u =>
                simp only [hm] at htop ⊢
                cases hh : hittingAfter (fun r (_ : Unit) ↦
                    epochStepBranch a w (epochStatePath a w (n + 1)) r)
                    {x : ℝ | (2 : ℝ) ^ (n + 1) ≤ |x|} 0 () with
                | top => simp
                | coe d =>
                    simp only [hh] at htop
                    exact absurd htop WithTop.coe_ne_top

/-- Adaptive gain random variable `epochGainVar a W k ω` is nonnegative when `W · ω` is
continuous. -/
theorem epochGainVar_nonneg {Ω : Type*} (a : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW_cont : ∀ ω, Continuous (W · ω)) (k : ℕ) (ω : Ω) :
    0 ≤ epochGainVar a W k ω :=
  epochGainPath_nonneg a (hW_cont ω) k

/-- On `ω ∈ epochOccurs T a W (k + 1)`, the previous initial state has absolute value `2 ^ k`. -/
theorem abs_epochStateInitPath_of_occurs {Ω : Type*} {T : ℝ≥0} {a : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (W · ω)) {k : ℕ} {ω : Ω}
    (hω : ω ∈ epochOccurs T a W (k + 1)) :
    |epochStateInitPath a (fun s ↦ W s ω) (k + 1)| = (2 : ℝ) ^ k :=
  abs_epochStateInitPath_succ a (hcont ω) (hω.trans (WithTop.coe_lt_top T))

/-- On `ω ∈ epochOccurs T a W ν` for `1 ≤ ν`, the initial state has absolute value `2 ^ (ν - 1)`. -/
theorem abs_epochStateInitPath_of_occurs_ge_one {Ω : Type*} {T : ℝ≥0} {a : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (W · ω)) {ν : ℕ} (hν : 1 ≤ ν) {ω : Ω}
    (hω : ω ∈ epochOccurs T a W ν) :
    |epochStateInitPath a (fun s ↦ W s ω) ν| = (2 : ℝ) ^ (ν - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hν
  simpa using abs_epochStateInitPath_of_occurs hcont hω

/-- Monotonicity inclusion `epochOccurs T a W k ⊆ epochOccurs T a W j` for `j ≤ k`. -/
theorem epochOccurs_subset_of_le {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ)
    {j k : ℕ} (hjk : j ≤ k) :
    epochOccurs T a W k ⊆ epochOccurs T a W j := fun _ hω ↦
  (epochStartTime_mono a W _ hjk).trans_lt hω

/-- Measurability of `epochOccurs T a W k ∩ epochGainVar a W k ⁻¹' X` in the bounded stopped
$\sigma$-algebra `(isStoppingTime_epochBoundedStop ...).measurableSpace`. -/
theorem measurableSet_epochOccurs_inter_gain_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) {X : Set ℝ} (hX : MeasurableSet X) :
    MeasurableSet[(isStoppingTime_epochBoundedStop hW_adp hW_cont T a k).measurableSpace]
      (epochOccurs T a W k ∩ epochGainVar a W k ⁻¹' X) := by
  classical
  have hτ := isStoppingTime_epochBoundedStop hW_adp hW_cont T a k
  have heq : epochOccurs T a W k ∩ epochGainVar a W k ⁻¹' X =
      epochOccurs T a W k ∩
        ((fun ω ↦ (epochPreState T a W k ω).2.1) ⁻¹' X) := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, epochPreState_def]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [h1] using h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [h1] using h2⟩⟩
  rw [heq]
  exact (measurableSet_epochOccurs_stopped hW_adp hW_cont T a k).inter
    (hX.preimage (measurable_fst.comp (measurable_snd.comp
      (measurable_epochPreState hW_adp hW_cont T a k))))

/-- Conditional-probability inequality deduced from `P (A ∩ B) ≤ M * P A`. -/
theorem cond_le_of_inter_le_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : Set Ω} (hA : MeasurableSet A) {M : ℝ≥0∞}
    (h : P (A ∩ B) ≤ M * P A) :
    P[B | A] ≤ M := by
  rw [cond_apply hA]
  by_cases hA0 : P A = 0
  · have hAB0 : P (A ∩ B) = 0 :=
      le_antisymm ((measure_mono inter_subset_left).trans hA0.le) bot_le
    simp [hA0, hAB0]
  · have hA_top : P A ≠ ⊤ := measure_ne_top P A
    calc (P A)⁻¹ * P (A ∩ B)
        ≤ (P A)⁻¹ * (M * P A) := by gcongr
      _ = M * ((P A)⁻¹ * P A) := by ring
      _ = M := by rw [ENNReal.inv_mul_cancel hA0 hA_top, mul_one]

/-- When `|y₀| < 2 ^ ν` and `postExitTime a g y₀ ν γ = some d`, we have `0 < d`,
`|linSol (a - 2 * g) y₀ (γ - γ 0) d| = 2 ^ ν`, and `postEpochGain` matches the formula for `ν ≥ 1`.
-/
theorem abs_linSol_at_postExitTime {a g y₀ : ℝ} {ν : ℕ} (hν : 1 ≤ ν)
    (hy₀ : |y₀| < (2 : ℝ) ^ ν) (γ : C(ℝ≥0, ℝ)) {d : ℝ≥0}
    (hd : postExitTime a g y₀ ν γ = (d : WithTop ℝ≥0)) :
    0 < d ∧ |linSol (a - 2 * g) y₀ (fun s ↦ γ s - γ 0) d| = (2 : ℝ) ^ ν ∧
      postEpochGain a g y₀ ν γ = C0 * Real.log 2 / (d : ℝ) + C1 * g := by
  let f : ℝ≥0 → ℝ := fun r ↦ linSol (a - 2 * g) y₀ (fun s ↦ γ s - γ 0) r
  have hf_cont : Continuous f :=
    continuous_linSol (a - 2 * g) y₀ (γ.continuous.sub continuous_const)
  have hf0 : |f 0| < (2 : ℝ) ^ ν := by
    have h0 : f 0 = y₀ := linSol_zero (sub_self (γ 0))
    rwa [h0]
  have hcl : IsClosed {x : ℝ | (2 : ℝ) ^ ν ≤ |x|} := isClosed_Ici.preimage continuous_abs
  have hne : hittingAfter (fun r (_ : Unit) ↦ f r) {x : ℝ | (2 : ℝ) ^ ν ≤ |x|} 0 () ≠ ⊤ := by
    change postExitTime a g y₀ ν γ ≠ ⊤
    rw [hd]; exact WithTop.coe_ne_top
  obtain ⟨r, hr, _, hmem⟩ := hcl.exists_hittingAfter_eq hf_cont hne
  have hr_eq : postExitTime a g y₀ ν γ = (r : WithTop ℝ≥0) := hr
  obtain rfl : d = r := WithTop.coe_injective (hd.symm.trans hr_eq)
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := le_antisymm (not_lt.mp h0) bot_le
    subst hd0
    exact hf0.not_ge hmem
  have hlt : ∀ τ < d, |f τ| < (2 : ℝ) ^ ν := fun τ hτ ↦ by
    have hlt_hit : (τ : WithTop ℝ≥0) <
        hittingAfter (fun r (_ : Unit) ↦ f r) {x : ℝ | (2 : ℝ) ^ ν ≤ |x|} 0 () := by
      change (τ : WithTop ℝ≥0) < postExitTime a g y₀ ν γ
      rw [hd]; exact WithTop.coe_lt_coe.mpr hτ
    exact lt_of_not_ge (notMem_of_lt_hittingAfter hlt_hit bot_le)
  have hle : |f d| ≤ (2 : ℝ) ^ ν := by
    have hlim : Tendsto (fun τ : ℝ≥0 ↦ |f τ|) (𝓝[<] d) (𝓝 |f d|) :=
      (hf_cont.abs.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have : (𝓝[<] d).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hd_pos⟩
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hlt τ hτ).le)
  have hgain : postEpochGain a g y₀ ν γ = C0 * Real.log 2 / (d : ℝ) + C1 * g := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hν
    rw [postEpochGain_def]
    simp only [hd]
    exact ite_eq_left (NNReal.coe_pos.mpr hd_pos)
  exact ⟨hd_pos, le_antisymm hle hmem, hgain⟩

end Helpers

/-! ### 2. Interval Deviation Bounds for Linear SDEs (`lem: error bound`) -/

section ErrorBound

private lemma mem_Icc_of_abs_mem_Icc_sub_add {x c δ : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ Icc (c * (1 - δ)) (c * (1 + δ))) :
    |x| ∈ Icc (c * (1 - δ)) (c * (1 + δ)) := by
  have hlo : -(c * (1 + δ)) ≤ c * (1 - δ) := by nlinarith
  exact ⟨hx.1.trans (le_abs_self x), abs_le.mpr ⟨hlo.trans hx.1, hx.2⟩⟩

private lemma notMem_Icc_abs_imp_ouNormalized_pos {Ω : Type*} {b : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {ν : ℕ} {δ : ℝ} {t : ℝ≥0} {ω : Ω}
    (hc_pos : 0 ≤ (2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)))
    (hnot : |linSol b ((2 : ℝ) ^ ν) (fun r ↦ W r ω - W 0 ω) t| ∉
      Icc ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 - δ))
          ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 + δ))) :
    (2 : ℝ) ^ ν * δ < |ouNormalizedState b ((2 : ℝ) ^ ν) W t ω| := by
  have hexp_pos : 0 < Real.exp (-b * (t : ℝ)) := Real.exp_pos _
  have hexp_mul : Real.exp (-b * (t : ℝ)) * Real.exp (b * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hnot_raw : linSol b ((2 : ℝ) ^ ν) (fun r ↦ W r ω - W 0 ω) t ∉
      Icc ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 - δ))
          ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 + δ)) :=
    fun hmem ↦ hnot (mem_Icc_of_abs_mem_Icc_sub_add hc_pos hmem)
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot_raw
  rw [ouNormalizedState_def]
  rcases hnot_raw with hlt | hgt
  · have h1 := mul_lt_mul_of_pos_left hlt hexp_pos
    have h2 : Real.exp (-b * (t : ℝ)) * ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 - δ)) =
        (2 : ℝ) ^ ν * (1 - δ) := by
      calc Real.exp (-b * (t : ℝ)) * ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 - δ))
          = (Real.exp (-b * (t : ℝ)) * Real.exp (b * (t : ℝ))) * ((2 : ℝ) ^ ν * (1 - δ)) := by
            ring
        _ = (2 : ℝ) ^ ν * (1 - δ) := by rw [hexp_mul, one_mul]
    rw [h2] at h1
    have hneg : Real.exp (-b * (t : ℝ)) * linSol b ((2 : ℝ) ^ ν) (fun r ↦ W r ω - W 0 ω) t -
        (2 : ℝ) ^ ν < -((2 : ℝ) ^ ν * δ) := by linarith
    exact (lt_neg.mp hneg).trans_le (neg_le_abs _)
  · have h1 := mul_lt_mul_of_pos_left hgt hexp_pos
    have h2 : Real.exp (-b * (t : ℝ)) * ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 + δ)) =
        (2 : ℝ) ^ ν * (1 + δ) := by
      calc Real.exp (-b * (t : ℝ)) * ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 + δ))
          = (Real.exp (-b * (t : ℝ)) * Real.exp (b * (t : ℝ))) * ((2 : ℝ) ^ ν * (1 + δ)) := by
            ring
        _ = (2 : ℝ) ^ ν * (1 + δ) := by rw [hexp_mul, one_mul]
    rw [h2] at h1
    have hpos : (2 : ℝ) ^ ν * δ < Real.exp (-b * (t : ℝ)) *
        linSol b ((2 : ℝ) ^ ν) (fun r ↦ W r ω - W 0 ω) t - (2 : ℝ) ^ ν := by linarith
    exact hpos.trans_le (le_abs_self _)

private lemma notMem_Icc_abs_imp_ouNormalized_neg {Ω : Type*} {b : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {ν : ℕ} {δ : ℝ} {t : ℝ≥0} {ω : Ω}
    (hc_pos : 0 ≤ (2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)))
    (hnot : |linSol b (-((2 : ℝ) ^ ν)) (fun r ↦ W r ω - W 0 ω) t| ∉
      Icc ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 - δ))
          ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 + δ))) :
    (2 : ℝ) ^ ν * δ < |ouNormalizedState b ((2 : ℝ) ^ ν) (-W) t ω| := by
  have hexp_pos : 0 < Real.exp (-b * (t : ℝ)) := Real.exp_pos _
  have hexp_mul : Real.exp (-b * (t : ℝ)) * Real.exp (b * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hnot_raw : -linSol b (-((2 : ℝ) ^ ν)) (fun r ↦ W r ω - W 0 ω) t ∉
      Icc ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 - δ))
          ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 + δ)) := fun hmem ↦
    hnot (by simpa [abs_neg] using mem_Icc_of_abs_mem_Icc_sub_add hc_pos hmem)
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot_raw
  rw [← ouNormalizedState_neg_eq b ((2 : ℝ) ^ ν) W t ω, abs_neg]
  rcases hnot_raw with hlt | hgt
  · have h1 := mul_lt_mul_of_pos_left hlt hexp_pos
    have h2 : Real.exp (-b * (t : ℝ)) * ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 - δ)) =
        (2 : ℝ) ^ ν * (1 - δ) := by
      calc Real.exp (-b * (t : ℝ)) * ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 - δ))
          = (Real.exp (-b * (t : ℝ)) * Real.exp (b * (t : ℝ))) * ((2 : ℝ) ^ ν * (1 - δ)) := by
            ring
        _ = (2 : ℝ) ^ ν * (1 - δ) := by rw [hexp_mul, one_mul]
    rw [h2] at h1
    have hneg : (2 : ℝ) ^ ν * δ < Real.exp (-b * (t : ℝ)) *
        linSol b (-((2 : ℝ) ^ ν)) (fun r ↦ W r ω - W 0 ω) t + (2 : ℝ) ^ ν := by linarith
    exact hneg.trans_le (le_abs_self _)
  · have h1 := mul_lt_mul_of_pos_left hgt hexp_pos
    have h2 : Real.exp (-b * (t : ℝ)) * ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 + δ)) =
        (2 : ℝ) ^ ν * (1 + δ) := by
      calc Real.exp (-b * (t : ℝ)) * ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 + δ))
          = (Real.exp (-b * (t : ℝ)) * Real.exp (b * (t : ℝ))) * ((2 : ℝ) ^ ν * (1 + δ)) := by
            ring
        _ = (2 : ℝ) ^ ν * (1 + δ) := by rw [hexp_mul, one_mul]
    rw [h2] at h1
    have hpos : Real.exp (-b * (t : ℝ)) *
        linSol b (-((2 : ℝ) ^ ν)) (fun r ↦ W r ω - W 0 ω) t + (2 : ℝ) ^ ν <
        -((2 : ℝ) ^ ν * δ) := by linarith
    exact (lt_neg.mp hpos).trans_le (neg_le_abs _)

private theorem prob_abs_linSol_notMem_Icc_le_of_ouVariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {b y₀ : ℝ} (hb : b ≠ 0) {ν : ℕ}
    (hy₀ : |y₀| = (2 : ℝ) ^ ν) {δ : ℝ} (hδ : 0 < δ) {t : ℝ≥0} (ht : 0 < t) :
    P {ω | |linSol b y₀ (fun r ↦ W r ω - W 0 ω) t| ∉
        Icc ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 - δ))
            ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 + δ))} ≤
      ENNReal.ofReal (Real.exp (-((2 : ℝ) ^ ν * δ) ^ 2 / (2 * (ouVariance b t : ℝ)))) := by
  have hc_pos : 0 ≤ (2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) := by positivity
  have hv_pos : 0 < ouVariance b t := ouVariance_pos_of_pos b ht
  have hη : 0 ≤ (2 : ℝ) ^ ν * δ := by positivity
  rcases eq_or_eq_neg_of_abs_eq hy₀ with rfl | rfl
  · have hsub : {ω | |linSol b ((2 : ℝ) ^ ν) (fun r ↦ W r ω - W 0 ω) t| ∉
          Icc ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 - δ))
              ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 + δ))} ⊆
        {ω | (2 : ℝ) ^ ν * δ < |ouNormalizedState b ((2 : ℝ) ^ ν) W t ω|} :=
      fun _ hω ↦ notMem_Icc_abs_imp_ouNormalized_pos hc_pos hω
    have hlaw := ouNormalizedState_hasLaw hW hcont hb ((2 : ℝ) ^ ν) t
    exact (measure_mono hsub).trans (measure_lt_abs_gaussianReal hv_pos hlaw hη)
  · have hsub : {ω | |linSol b (-((2 : ℝ) ^ ν)) (fun r ↦ W r ω - W 0 ω) t| ∉
          Icc ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 - δ))
              ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 + δ))} ⊆
        {ω | (2 : ℝ) ^ ν * δ < |ouNormalizedState b ((2 : ℝ) ^ ν) (-W) t ω|} :=
      fun _ hω ↦ notMem_Icc_abs_imp_ouNormalized_neg hc_pos hω
    have hlaw := ouNormalizedState_hasLaw hW.neg
      (hcont.mono fun ω h ↦ show Continuous (fun x ↦ (-W) x ω) from h.neg) hb ((2 : ℝ) ^ ν) t
    exact (measure_mono hsub).trans (measure_lt_abs_gaussianReal hv_pos hlaw hη)

/-- Positive-drift concentration bound for `linSol`: if `0 < b`, `|y₀| = 2 ^ ν`, `0 < δ`, and
`0 < t`, then
$$P\bigl(|\tilde{q}(t)| \notin [2^\nu e^{bt}(1 - \delta),\, 2^\nu e^{bt}(1 + \delta)]\bigr)
  \le \exp(-\delta^2 2^{2\nu} b).$$ -/
theorem prob_abs_linSol_notMem_Icc_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {b y₀ : ℝ} (hb : 0 < b) {ν : ℕ}
    (hy₀ : |y₀| = (2 : ℝ) ^ ν) {δ : ℝ} (hδ : 0 < δ) {t : ℝ≥0} (ht : 0 < t) :
    P {ω | |linSol b y₀ (fun r ↦ W r ω - W 0 ω) t| ∉
        Icc ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 - δ))
            ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 + δ))} ≤
      ENNReal.ofReal (Real.exp (-δ ^ 2 * (2 : ℝ) ^ (2 * ν) * b)) := by
  refine (prob_abs_linSol_notMem_Icc_le_of_ouVariance hW hcont hb.ne' hy₀ hδ ht).trans ?_
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hv_pos : 0 < (ouVariance b t : ℝ) := NNReal.coe_pos.mpr (ouVariance_pos_of_pos b ht)
  have hv_lt : 2 * (ouVariance b t : ℝ) ≤ 1 / b := by
    rw [coe_ouVariance_of_ne_zero hb.ne']
    have heq : 2 * ((1 - Real.exp (-2 * b * (t : ℝ))) / (2 * b)) =
        (1 - Real.exp (-2 * b * (t : ℝ))) / b := by field_simp [hb.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-2 * b * (t : ℝ))]) hb.le
  have hpow : ((2 : ℝ) ^ ν * δ) ^ 2 = δ ^ 2 * (2 : ℝ) ^ (2 * ν) := by
    rw [mul_pow, ← pow_mul, mul_comm ν 2]; ring
  have hdiv : δ ^ 2 * (2 : ℝ) ^ (2 * ν) * b ≤
      ((2 : ℝ) ^ ν * δ) ^ 2 / (2 * (ouVariance b t : ℝ)) := by
    rw [hpow, le_div_iff₀ (by positivity)]
    calc δ ^ 2 * (2 : ℝ) ^ (2 * ν) * b * (2 * (ouVariance b t : ℝ))
        = (δ ^ 2 * (2 : ℝ) ^ (2 * ν)) * (b * (2 * (ouVariance b t : ℝ))) := by ring
      _ ≤ (δ ^ 2 * (2 : ℝ) ^ (2 * ν)) * (b * (1 / b)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_lt hb.le) (by positivity)
      _ = δ ^ 2 * (2 : ℝ) ^ (2 * ν) := by field_simp [hb.ne']
  rw [neg_div]; linarith

/-- Short-time concentration bound for `linSol`: if `b ≠ 0`, `|y₀| = 2 ^ ν`, `0 < δ`, and
`0 ≤ t ≤ 1 / (10 * |b|)`, then
$$P\bigl(|\tilde{q}(t)| \notin [2^\nu e^{bt}(1 - \delta),\, 2^\nu e^{bt}(1 + \delta)]\bigr)
  \le \exp\bigl(-\tfrac{2}{5} \delta^2 2^{2\nu} / t\bigr).$$ -/
theorem prob_abs_linSol_notMem_Icc_of_small {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {b y₀ : ℝ} (hb : b ≠ 0) {ν : ℕ}
    (hy₀ : |y₀| = (2 : ℝ) ^ ν) {δ : ℝ} (hδ : 0 < δ) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ 1 / (10 * |b|)) :
    P {ω | |linSol b y₀ (fun r ↦ W r ω - W 0 ω) t| ∉
        Icc ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 - δ))
            ((2 : ℝ) ^ ν * Real.exp (b * (t : ℝ)) * (1 + δ))} ≤
      ENNReal.ofReal (Real.exp (-(2 / 5 : ℝ) * δ ^ 2 * (2 : ℝ) ^ (2 * ν) / (t : ℝ))) := by
  rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
  · have ht_nn : t = 0 := NNReal.coe_injective ht0.symm
    subst ht_nn
    have hemp : {ω | |linSol b y₀ (fun r ↦ W r ω - W 0 ω) 0| ∉
        Icc ((2 : ℝ) ^ ν * Real.exp (b * ((0 : ℝ≥0) : ℝ)) * (1 - δ))
            ((2 : ℝ) ^ ν * Real.exp (b * ((0 : ℝ≥0) : ℝ)) * (1 + δ))} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      rw [linSol_zero (sub_self (W 0 ω)), hy₀, NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one]
      exact ⟨by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) ν],
        by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) ν]⟩
    rw [hemp, measure_empty]
    exact bot_le
  · have ht_pos' : 0 < t := NNReal.coe_pos.mp ht_pos
    refine (prob_abs_linSol_notMem_Icc_le_of_ouVariance hW hcont hb hy₀ hδ ht_pos').trans ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hbt : |b * (t : ℝ)| ≤ 1 / 10 := by
      rw [abs_mul, abs_of_pos ht_pos]
      calc |b| * (t : ℝ) ≤ |b| * (1 / (10 * |b|)) :=
            mul_le_mul_of_nonneg_left ht (abs_nonneg b)
        _ = 1 / 10 := by field_simp [abs_ne_zero.mpr hb]
    have hv_ub := (ouVariance_bounds_of_abs_mul_le hb hbt).2
    have hpow : ((2 : ℝ) ^ ν * δ) ^ 2 = δ ^ 2 * (2 : ℝ) ^ (2 * ν) := by
      rw [mul_pow, ← pow_mul, mul_comm ν 2]; ring
    have hdiv : (2 / 5 : ℝ) * δ ^ 2 * (2 : ℝ) ^ (2 * ν) / (t : ℝ) ≤
        ((2 : ℝ) ^ ν * δ) ^ 2 / (2 * (ouVariance b t : ℝ)) := by
      rw [hpow]
      have hv_pos : 0 < (ouVariance b t : ℝ) := NNReal.coe_pos.mpr (ouVariance_pos_of_pos b ht_pos')
      rw [div_le_div_iff₀ ht_pos (by positivity)]
      calc (2 / 5 : ℝ) * δ ^ 2 * (2 : ℝ) ^ (2 * ν) * (2 * (ouVariance b t : ℝ))
          ≤ (2 / 5 : ℝ) * δ ^ 2 * (2 : ℝ) ^ (2 * ν) * (2 * ((5 / 4 : ℝ) * (t : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_ub (by positivity))
              (by positivity)
        _ = δ ^ 2 * (2 : ℝ) ^ (2 * ν) * (t : ℝ) := by ring
    calc -((2 : ℝ) ^ ν * δ) ^ 2 / (2 * (ouVariance b t : ℝ))
        = -(((2 : ℝ) ^ ν * δ) ^ 2 / (2 * (ouVariance b t : ℝ))) := neg_div _ _
      _ ≤ -((2 / 5 : ℝ) * δ ^ 2 * (2 : ℝ) ^ (2 * ν) / (t : ℝ)) := neg_le_neg hdiv
      _ = -(2 / 5 : ℝ) * δ ^ 2 * (2 : ℝ) ^ (2 * ν) / (t : ℝ) := by ring

end ErrorBound

/-! ### 3. Upper-Gain Deviation Bound (`lem: beta gamma`) -/

section BetaGamma

private lemma isPreBrownianReal_sub_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (h0 : ∀ᵐ ω ∂P, W 0 ω = 0) :
    IsPreBrownianReal (fun t ω ↦ W t ω - W 0 ω) P := by
  refine ⟨fun I ↦ ?_⟩
  have hW_I := hW.hasLaw I
  have hae : (fun ω ↦ I.restrict fun t ↦ W t ω - W 0 ω) =ᵐ[P]
      fun ω ↦ I.restrict fun t ↦ W t ω :=
    h0.mono fun ω hω0 ↦ by ext i; simp [hω0]
  exact hW_I.congr hae

private lemma prob_runningMax_abs_sub_zero_le {μ : Measure C(ℝ≥0, ℝ)}
    (hB : IsBrownianReal (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) μ)
    (h0 : ∀ᵐ γ ∂μ, γ 0 = 0) {t : ℝ≥0} (ht : 0 < t) {η : ℝ} (hη : 0 < η) :
    μ {γ | η < processRunningMax (fun s γ' ↦ |γ' s - γ' 0|) t γ} ≤
      ENNReal.ofReal (2 * Real.exp (-η ^ 2 / (2 * (t : ℝ)))) := by
  let W : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s γ ↦ γ s - γ 0
  have hW_cont (γ : C(ℝ≥0, ℝ)) : Continuous (fun s ↦ W s γ) :=
    γ.continuous.sub continuous_const
  have hW0 (γ : C(ℝ≥0, ℝ)) : W 0 γ = 0 := sub_self (γ 0)
  have hW_bm : IsPreBrownianReal W μ := isPreBrownianReal_sub_zero hB.toIsPreBrownianReal h0
  have hW_sm (s : ℝ≥0) : StronglyMeasurable (W s) :=
    ((ContinuousMap.measurable_eval s).sub (ContinuousMap.measurable_eval 0)).stronglyMeasurable
  have hfilt := hW_bm.isFilteredPreBrownianReal_natural hW_sm
  have hfilt_neg := hW_bm.neg.isFilteredPreBrownianReal_natural fun s ↦ (hW_sm s).neg
  have hsub : {γ | η < processRunningMax (fun s γ' ↦ |W s γ'|) t γ} ⊆
      {γ | η ≤ processRunningMax W t γ} ∪ {γ | η ≤ processRunningMax (-W) t γ} := by
    intro γ hγ
    simp only [mem_ofPred_eq, mem_union] at hγ ⊢
    obtain ⟨s, hs, hs_eq⟩ := exists_mem_Icc_eq_processRunningMax
      (X := fun s γ' ↦ |W s γ'|) ((hW_cont γ).abs) t
    rw [← hs_eq] at hγ
    rcases lt_abs.mp hγ with hpos | hneg
    · exact Or.inl (hpos.le.trans (le_processRunningMax_of_mem_Icc (hW_cont γ) hs))
    · exact Or.inr (hneg.le.trans (le_processRunningMax_of_mem_Icc
        (X := -W) (hW_cont γ).neg hs))
  have href1 := hfilt.measure_le_processRunningMax_eq_two_mul hW_cont hW0 ht hη.le
  have href2 := hfilt_neg.measure_le_processRunningMax_eq_two_mul
    (fun γ ↦ (hW_cont γ).neg) (fun γ ↦ by simp [hW0 γ]) ht hη.le
  have hlaw_pos : HasLaw (W t) (gaussianReal 0 t) μ :=
    (hB.toIsPreBrownianReal.hasLaw_eval t).congr (h0.mono fun γ hγ0 ↦ by simp [W, hγ0])
  have hlaw_neg : HasLaw ((-W) t) (gaussianReal 0 t) μ := by
    simpa only [Pi.neg_def, neg_zero] using gaussianReal_neg hlaw_pos
  have := nullSingletonClass_gaussianReal (μ := 0) ht.ne'
  have hle_lt_pos : μ {γ | η ≤ W t γ} = μ {γ | η < W t γ} := by
    have hnull : μ {γ | W t γ = η} = 0 :=
      (hlaw_pos.measure_eq (measurableSet_singleton η)).trans (measure_singleton η)
    refine measure_congr (ae_eq_set.mpr ⟨measure_mono_null (fun γ ⟨hle, hnot⟩ ↦ ?_) hnull,
      measure_mono_null (fun γ ⟨hlt, hnot⟩ ↦ ?_) measure_empty⟩)
    · simp only [mem_ofPred_eq, not_lt] at hle hnot; exact le_antisymm hnot hle
    · simp only [mem_ofPred_eq, not_le] at hlt hnot; linarith
  have hle_lt_neg : μ {γ | η ≤ (-W) t γ} = μ {γ | η < (-W) t γ} := by
    have hnull : μ {γ | (-W) t γ = η} = 0 :=
      (hlaw_neg.measure_eq (measurableSet_singleton η)).trans (measure_singleton η)
    refine measure_congr (ae_eq_set.mpr ⟨measure_mono_null (fun γ ⟨hle, hnot⟩ ↦ ?_) hnull,
      measure_mono_null (fun γ ⟨hlt, hnot⟩ ↦ ?_) measure_empty⟩)
    · simp only [mem_ofPred_eq, not_lt] at hle hnot; exact le_antisymm hnot hle
    · simp only [mem_ofPred_eq, not_le] at hlt hnot; linarith
  have htail1 := measure_lt_gaussianReal ht hlaw_pos hη.le
  have htail2 := measure_lt_gaussianReal ht hlaw_neg hη.le
  calc μ {γ | η < processRunningMax (fun s γ' ↦ |W s γ'|) t γ}
      ≤ μ ({γ | η ≤ processRunningMax W t γ} ∪ {γ | η ≤ processRunningMax (-W) t γ}) :=
          measure_mono hsub
    _ ≤ μ {γ | η ≤ processRunningMax W t γ} + μ {γ | η ≤ processRunningMax (-W) t γ} :=
          measure_union_le _ _
    _ = 2 * μ {γ | η < W t γ} + 2 * μ {γ | η < (-W) t γ} := by
          rw [href1, href2, hle_lt_pos, hle_lt_neg]
    _ ≤ 2 * ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-η ^ 2 / (2 * (t : ℝ)))) +
          2 * ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-η ^ 2 / (2 * (t : ℝ)))) := by
          gcongr
    _ = ENNReal.ofReal (2 * Real.exp (-η ^ 2 / (2 * (t : ℝ)))) := by
          rw [← two_mul, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring

/-- **Lemma `lem: beta gamma` (post-stopping Brownian kernel)**: for any Brownian path measure
`μ` on `C(ℝ≥0, ℝ)` with `γ 0 = 0` a.e., `ν ≥ 1`, `|y₀| = 2 ^ (ν - 1)`, `|a - 2 * g| ≤ γ₀`, and
`γ₀ / β₀ < 1 / (10 * C0 * log 2)`,
$$\mu\bigl(\{E_\nu \text{ occurs and } a_\nu - C_1 g \ge \beta_0\}\bigr)
  \le 2 \exp(-c_{\beta\gamma}\, 2^{2\nu} \beta_0).$$ -/
theorem prob_postEpochGain_sub_ge_le {μ : Measure C(ℝ≥0, ℝ)}
    (hB : IsBrownianReal (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) μ)
    (h0 : ∀ᵐ γ ∂μ, γ 0 = 0) {a g y₀ γ₀ β₀ : ℝ} {ν : ℕ} (hν : 1 ≤ ν)
    (hy₀ : |y₀| = (2 : ℝ) ^ (ν - 1)) (_hγ₀ : 0 < γ₀) (hβ₀ : 0 < β₀)
    (hdiff : |a - 2 * g| ≤ γ₀)
    (hratio : γ₀ / β₀ < 1 / (10 * C0 * Real.log 2)) :
    μ {γ | postExitTime a g y₀ ν γ ≠ ⊤ ∧ postEpochGain a g y₀ ν γ - C1 * g ≥ β₀} ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * β₀)) := by
  let b : ℝ := a - 2 * g
  let ev : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t γ ↦ γ t
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let tStarReal : ℝ := C0 * Real.log 2 / β₀
  have htStar_pos : 0 < tStarReal := div_pos (mul_pos C0_pos hlog2_pos) hβ₀
  let tStar : ℝ≥0 := tStarReal.toNNReal
  have htStar_coe : (tStar : ℝ) = tStarReal := Real.coe_toNNReal tStarReal htStar_pos.le
  have htStar_nn_pos : 0 < tStar := by rw [← NNReal.coe_pos, htStar_coe]; exact htStar_pos
  have hbtStar : |b * tStarReal| ≤ 1 / 10 := by
    have hmul : γ₀ * (C0 * Real.log 2) / β₀ < 1 / 10 := by
      have h1 := mul_lt_mul_of_pos_right hratio (mul_pos C0_pos hlog2_pos)
      have h2 : (1 / (10 * C0 * Real.log 2)) * (C0 * Real.log 2) = 1 / 10 := by
        field_simp [C0_pos.ne', hlog2_pos.ne']
      rw [h2] at h1
      linarith [show γ₀ / β₀ * (C0 * Real.log 2) = γ₀ * (C0 * Real.log 2) / β₀ by ring]
    rw [abs_mul, abs_of_pos htStar_pos]
    calc |b| * tStarReal ≤ γ₀ * tStarReal := mul_le_mul_of_nonneg_right hdiff htStar_pos.le
      _ = γ₀ * (C0 * Real.log 2) / β₀ := by dsimp only [tStarReal]; ring
      _ ≤ 1 / 10 := hmul.le
  let η : ℝ := (1 / 3 : ℝ) * (2 : ℝ) ^ ν
  have hη : 0 < η := by positivity
  have hy₀_lt : |y₀| < (2 : ℝ) ^ ν := by
    rw [hy₀]
    exact pow_lt_pow_right₀ (by norm_num) (Nat.sub_lt hν zero_lt_one)
  have hsub : {γ | postExitTime a g y₀ ν γ ≠ ⊤ ∧ postEpochGain a g y₀ ν γ - C1 * g ≥ β₀} ⊆
      {γ | η < processRunningMax (fun s γ' ↦ |ouNormalizedState b y₀ ev s γ'|) tStar γ} := by
    intro γ hγ
    simp only [mem_ofPred_eq] at hγ ⊢
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hγ.1
    obtain ⟨hd_pos, hlin_eq, hgain_eq⟩ := abs_linSol_at_postExitTime hν hy₀_lt γ hd.symm
    have hge_d : β₀ ≤ C0 * Real.log 2 / (d : ℝ) := by linarith [hγ.2, hgain_eq]
    have hd_le_real : (d : ℝ) ≤ tStarReal := by
      rw [le_div_iff₀ (NNReal.coe_pos.mpr hd_pos)] at hge_d
      dsimp only [tStarReal]
      rw [le_div_iff₀ hβ₀]
      linarith
    have hd_le : d ≤ tStar := by rw [← NNReal.coe_le_coe, htStar_coe]; exact hd_le_real
    have hbd_abs : |b * (d : ℝ)| ≤ 1 / 10 := by
      rw [abs_mul, abs_of_pos (NNReal.coe_pos.mpr hd_pos)]
      calc |b| * (d : ℝ) ≤ |b| * tStarReal := mul_le_mul_of_nonneg_left hd_le_real (abs_nonneg b)
        _ = |b * tStarReal| := by rw [abs_mul, abs_of_pos htStar_pos]
        _ ≤ 1 / 10 := hbtStar
    have hexp_ge : (9 / 10 : ℝ) ≤ Real.exp (-b * (d : ℝ)) := by
      have hlo : -(1 / 10 : ℝ) ≤ -b * (d : ℝ) := by
        have := (abs_le.mp hbd_abs).1
        have := (abs_le.mp hbd_abs).2
        linarith
      have hadd := Real.add_one_le_exp (-(1 / 10 : ℝ))
      exact (by linarith : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ))).trans
        (Real.exp_le_exp.mpr hlo)
    have hpow_nu : (2 : ℝ) ^ ν = 2 * (2 : ℝ) ^ (ν - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hν]
    have hOU_ge : (2 / 5 : ℝ) * (2 : ℝ) ^ ν ≤ |ouNormalizedState b y₀ ev d γ| := by
      rw [ouNormalizedState_def]
      have hrev : |Real.exp (-b * (d : ℝ)) * linSol b y₀ (fun s ↦ γ s - γ 0) d| - |y₀| ≤
          |Real.exp (-b * (d : ℝ)) * linSol b y₀ (fun s ↦ γ s - γ 0) d - y₀| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_mul, abs_of_pos (Real.exp_pos _), hlin_eq, hy₀] at hrev
      have hprod : (9 / 5 : ℝ) * (2 : ℝ) ^ (ν - 1) ≤ Real.exp (-b * (d : ℝ)) * (2 : ℝ) ^ ν := by
        rw [hpow_nu]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (ν - 1)]
      have h25 : (2 / 5 : ℝ) * (2 : ℝ) ^ ν = (4 / 5 : ℝ) * (2 : ℝ) ^ (ν - 1) := by
        rw [hpow_nu]; ring
      linarith
    have hOU_lt : η < |ouNormalizedState b y₀ ev d γ| := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ν := by positivity
      dsimp only [η]
      linarith
    exact hOU_lt.trans_le (le_processRunningMax_of_mem_Icc
      (X := fun s γ' ↦ |ouNormalizedState b y₀ ev s γ'|)
      (continuous_ouNormalizedState b y₀ γ.continuous).abs ⟨zero_le, hd_le⟩)
  have hη_sq : η ^ 2 = (1 / 9 : ℝ) * (2 : ℝ) ^ (2 * ν) := by
    dsimp only [η]; rw [mul_pow, ← pow_mul, mul_comm ν 2]; norm_num
  have hlog2_lt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  refine (measure_mono hsub).trans ?_
  by_cases hb0 : b = 0
  · have hlin_eq : (fun s γ' ↦ |ouNormalizedState b y₀ ev s γ'|) =
        fun s γ' ↦ |γ' s - γ' 0| := by
      ext s γ'
      rw [ouNormalizedState_eq, hb0, neg_zero, zero_mul, Real.exp_zero, one_mul, zero_mul,
        add_zero]
    rw [hlin_eq]
    refine (prob_runningMax_abs_sub_zero_le hB h0 htStar_nn_pos hη).trans ?_
    refine ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hexp : (1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * β₀ ≤ η ^ 2 / (2 * (tStar : ℝ)) := by
      rw [hη_sq, htStar_coe]
      dsimp only [tStarReal]
      rw [C0_def]
      have h1 : (1 / 9 : ℝ) * (2 : ℝ) ^ (2 * ν) / (2 * (4 * Real.log 2 / β₀)) =
          (2 : ℝ) ^ (2 * ν) * β₀ / (72 * Real.log 2) := by
        field_simp [hβ₀.ne', hlog2_pos.ne']; ring
      rw [h1, le_div_iff₀ (mul_pos (by norm_num) hlog2_pos)]
      calc (1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * β₀ * (72 * Real.log 2)
          = ((4 / 5 : ℝ) * Real.log 2) * ((2 : ℝ) ^ (2 * ν) * β₀) := by ring
        _ ≤ 1 * ((2 : ℝ) ^ (2 * ν) * β₀) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 : ℝ) ^ (2 * ν) * β₀ := one_mul _
    calc -η ^ 2 / (2 * (tStar : ℝ))
        = -(η ^ 2 / (2 * (tStar : ℝ))) := neg_div _ _
      _ ≤ -((1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * β₀) := neg_le_neg hexp
      _ = -(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * β₀ := by ring
  · have hmeas : ∀ s : ℝ≥0, Measurable (ev s) := fun s ↦ ContinuousMap.measurable_eval s
    have hcont_ev : ∀ γ : C(ℝ≥0, ℝ), Continuous (fun s ↦ ev s γ) := fun γ ↦ γ.continuous
    have hrefl := measure_lt_processRunningMax_abs_ouNormalizedState_le hB.toIsPreBrownianReal
      hmeas hcont_ev hb0 y₀ tStar hη
    have hlaw := ouNormalizedState_hasLaw hB.toIsPreBrownianReal (ae_of_all μ hcont_ev) hb0 y₀ tStar
    have hv_pos : 0 < ouVariance b tStar := ouVariance_pos_of_pos b htStar_nn_pos
    have htail := measure_lt_gaussianReal hv_pos hlaw hη.le
    have h4 : μ {γ | η < processRunningMax
          (fun s γ' ↦ |ouNormalizedState b y₀ ev s γ'|) tStar γ} ≤
        ENNReal.ofReal (2 * Real.exp (-η ^ 2 / (2 * (ouVariance b tStar : ℝ)))) := by
      calc μ _ ≤ 4 * μ {γ | η < ouNormalizedState b y₀ ev tStar γ} := hrefl
        _ ≤ 4 * ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-η ^ 2 / (2 * (ouVariance b tStar : ℝ)))) :=
            by gcongr
        _ = ENNReal.ofReal (2 * Real.exp (-η ^ 2 / (2 * (ouVariance b tStar : ℝ)))) := by
            rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    refine h4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by norm_num)))
    have hbtStar' : |b * (tStar : ℝ)| ≤ 1 / 10 := by rw [htStar_coe]; exact hbtStar
    have hv_ub := (ouVariance_bounds_of_abs_mul_le hb0 hbtStar').2
    have hv_pos_r : 0 < (ouVariance b tStar : ℝ) := NNReal.coe_pos.mpr hv_pos
    have hexp : (1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * β₀ ≤
        η ^ 2 / (2 * (ouVariance b tStar : ℝ)) := by
      rw [hη_sq, le_div_iff₀ (by positivity)]
      calc (1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * β₀ * (2 * (ouVariance b tStar : ℝ))
          ≤ (1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * β₀ * (2 * ((5 / 4 : ℝ) * (tStar : ℝ))) := by
            gcongr
        _ = (1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * β₀ *
              (2 * ((5 / 4 : ℝ) * (4 * Real.log 2 / β₀))) := by
            rw [htStar_coe]; dsimp only [tStarReal]; rw [C0_def]
        _ = (1 / 9 : ℝ) * (2 : ℝ) ^ (2 * ν) * Real.log 2 := by field_simp [hβ₀.ne']; ring
        _ ≤ (1 / 9 : ℝ) * (2 : ℝ) ^ (2 * ν) :=
            mul_le_of_le_one_right (by positivity) hlog2_lt.le
    calc -η ^ 2 / (2 * (ouVariance b tStar : ℝ))
        = -(η ^ 2 / (2 * (ouVariance b tStar : ℝ))) := neg_div _ _
      _ ≤ -((1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * β₀) := neg_le_neg hexp
      _ = -(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * β₀ := by ring

private lemma measurable_triple_proj :
    Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦ ((q.1.2.1, q.1.2.2), q.2)) :=
  (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd

private lemma measurableSet_betaGamma_S (T : ℝ≥0) (a : ℝ) (ν : ℕ) {β : ℝ → ℝ}
    (hβ_meas : Measurable β) :
    MeasurableSet {q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) |
      postExitTime a q.1.2.1 q.1.2.2 ν q.2 < ((T - q.1.1 : ℝ≥0) : WithTop ℝ≥0) ∧
        β q.1.2.1 ≤ postEpochGain a q.1.2.1 q.1.2.2 ν q.2 - C1 * q.1.2.1} := by
  have hm_exit : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      postExitTime a q.1.2.1 q.1.2.2 ν q.2) := by
    convert (measurable_postExitTime a ν).comp measurable_triple_proj
    dsimp only [Function.comp_def]
  have hm_rem : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      ((T - q.1.1 : ℝ≥0) : WithTop ℝ≥0)) :=
    WithTop.continuous_coe.measurable.comp (measurable_const.sub measurable_fst.fst)
  have hm_post : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      postEpochGain a q.1.2.1 q.1.2.2 ν q.2) := by
    convert (measurable_postEpochGain a ν).comp measurable_triple_proj
    dsimp only [Function.comp_def]
  have hm_gain : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      postEpochGain a q.1.2.1 q.1.2.2 ν q.2 - C1 * q.1.2.1) :=
    hm_post.sub (measurable_const.mul measurable_fst.snd.fst)
  have hm_β : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦ β q.1.2.1) :=
    hβ_meas.comp measurable_fst.snd.fst
  exact (measurableSet_lt hm_exit hm_rem).inter (measurableSet_le hm_β hm_gain)

/-- **Lemma `lem: beta gamma` (integrated event form)**: for any continuous filtered Brownian
space `(ℱ, W, P)`, `ν ≥ 1`, measurable `X ⊆ [0, ∞)`, `γ, β : ℝ → ℝ` with `Measurable β` and
`0 < γ x`, `0 < β x`, `|a - 2 * x| ≤ γ x`, `γ x / β x < 1 / (10 * C0 * log 2)` on `X`, let
`A = epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X` and `βStar = sInf (β '' X)`. Then
$$P\bigl(A \cap E_\nu \cap \{a_\nu - C_1 a_{\nu-1} \ge \beta(a_{\nu-1})\}\bigr)
  \le 2 \exp\bigl(-\tfrac{1}{90} 2^{2\nu} \beta^*\bigr) P(A).$$ -/
theorem measure_inter_epochGainVar_sub_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) {ν : ℕ} (hν : 1 ≤ ν)
    {X : Set ℝ} (hX_meas : MeasurableSet X) (γ β : ℝ → ℝ) (hβ_meas : Measurable β)
    (hγ_pos : ∀ x ∈ X, 0 < γ x) (hβ_pos : ∀ x ∈ X, 0 < β x)
    (hdiff : ∀ x ∈ X, |a - 2 * x| ≤ γ x)
    (hratio : ∀ x ∈ X, γ x / β x < 1 / (10 * C0 * Real.log 2)) :
    let A := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X
    P (A ∩ (epochOccurs T a W (ν + 1) ∩
        {ω | β (epochGainVar a W ν ω) ≤
          epochGainVar a W (ν + 1) ω - C1 * epochGainVar a W ν ω})) ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * sInf (β '' X))) *
        P A := by
  classical
  intro A
  by_cases hX_ne : X.Nonempty
  · have := (hW.hasLaw_eval 0).isProbabilityMeasure
    let τ := epochBoundedStop T a W ν
    have hτ : IsStoppingTime ℱ τ := isStoppingTime_epochBoundedStop hW.adapted hcont T a ν
    have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := ae_of_all P (epochBoundedStop_ne_top T a W ν)
    have hA_meas : MeasurableSet[hτ.measurableSpace] A :=
      measurableSet_epochOccurs_inter_gain_stopped hW.adapted hcont T a ν hX_meas
    let Z : Ω → ℝ≥0 × ℝ × ℝ := epochPreState T a W ν
    have hZ_meas : Measurable[hτ.measurableSpace] Z :=
      measurable_epochPreState hW.adapted hcont T a ν
    let S : Set ((ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ)) :=
      {q | postExitTime a q.1.2.1 q.1.2.2 ν q.2 < ((T - q.1.1 : ℝ≥0) : WithTop ℝ≥0) ∧
        β q.1.2.1 ≤ postEpochGain a q.1.2.1 q.1.2.2 ν q.2 - C1 * q.1.2.1}
    have hS_meas : MeasurableSet S := measurableSet_betaGamma_S T a ν hβ_meas
    have hbrown := isBrownianReal_eval_map_shiftedPath hW hcont hτ hτ_fin
    have hM : ∀ ω ∈ A, (P.map (shiftedPath W τ hcont)) {q | (Z ω, q) ∈ S} ≤
        ENNReal.ofReal (2 * Real.exp (-(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * sInf (β '' X))) := by
      intro ω hω
      obtain ⟨hocc, hgX⟩ := hω
      let g := epochGainVar a W ν ω
      let y₀ := epochStateInitPath a (fun s ↦ W s ω) ν
      have hy₀ : |y₀| = (2 : ℝ) ^ (ν - 1) := abs_epochStateInitPath_of_occurs_ge_one hcont hν hocc
      have hsub_ev : {q : C(ℝ≥0, ℝ) | (Z ω, q) ∈ S} ⊆
          {q : C(ℝ≥0, ℝ) | postExitTime a g y₀ ν q ≠ ⊤ ∧
            postEpochGain a g y₀ ν q - C1 * g ≥ β g} := by
        intro q hq
        simp only [mem_ofPred_eq, S, Z, epochPreState_def, hocc, ite_true] at hq
        exact ⟨ne_top_of_lt hq.1, hq.2⟩
      have hkern := prob_postEpochGain_sub_ge_le hbrown.2.2 hbrown.2.1 hν hy₀ (hγ_pos g hgX)
        (hβ_pos g hgX) (hdiff g hgX) (hratio g hgX)
      have hbdd_below : BddBelow (β '' X) := ⟨0, fun _ ⟨x, hx, heq⟩ ↦ heq ▸ (hβ_pos x hx).le⟩
      have hsInf_le : sInf (β '' X) ≤ β g := csInf_le hbdd_below ⟨g, hgX, rfl⟩
      have hexp_mono : Real.exp (-(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * β g) ≤
          Real.exp (-(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * sInf (β '' X)) := by
        refine Real.exp_le_exp.mpr ?_
        have hcoef : 0 ≤ (1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) := by positivity
        nlinarith
      exact (measure_mono hsub_ev).trans (hkern.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hexp_mono (by norm_num))))
    have hbound := measure_inter_le_mul_of_forall_stopped hW hcont hτ hτ_fin hZ_meas hA_meas hS_meas
      hM
    have heq_set : A ∩ (epochOccurs T a W (ν + 1) ∩
          {ω | β (epochGainVar a W ν ω) ≤
            epochGainVar a W (ν + 1) ω - C1 * epochGainVar a W ν ω}) =
        A ∩ {ω | (Z ω, shiftedPath W τ hcont ω) ∈ S} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hωA, hocc1, hge⟩ ↦ ⟨hωA, ?_⟩, fun ⟨hωA, hS⟩ ↦ ⟨hωA, ?_⟩⟩
      · have hocc0 : ω ∈ epochOccurs T a W ν := hωA.1
        have hZ_eq : (Z ω).1 = (τ ω).untopD 0 ∧ (Z ω).2.1 = epochGainVar a W ν ω ∧
            (Z ω).2.2 = epochStateInitPath a (fun s ↦ W s ω) ν := by
          simp [Z, τ, epochPreState_def, hocc0]
        simp only [S, mem_ofPred_eq, hZ_eq.1, hZ_eq.2.1, hZ_eq.2.2]
        refine ⟨(mem_epochOccurs_succ_iff_postExitTime hcont hocc0).mp hocc1, ?_⟩
        rwa [← epochGainVar_succ_eq_postEpochGain hcont hocc1]
      · have hocc0 : ω ∈ epochOccurs T a W ν := hωA.1
        have hZ_eq : (Z ω).1 = (τ ω).untopD 0 ∧ (Z ω).2.1 = epochGainVar a W ν ω ∧
            (Z ω).2.2 = epochStateInitPath a (fun s ↦ W s ω) ν := by
          simp [Z, τ, epochPreState_def, hocc0]
        simp only [S, mem_ofPred_eq, hZ_eq.1, hZ_eq.2.1, hZ_eq.2.2] at hS
        have hocc1 : ω ∈ epochOccurs T a W (ν + 1) :=
          (mem_epochOccurs_succ_iff_postExitTime hcont hocc0).mpr hS.1
        exact ⟨hocc1, by
          have h2 := hS.2
          dsimp only [τ] at h2
          rwa [epochGainVar_succ_eq_postEpochGain hcont hocc1]⟩
    rwa [heq_set]
  · have hX_eq : X = ∅ := not_nonempty_iff_eq_empty.mp hX_ne
    subst hX_eq
    simp [A]

/-- **Lemma `lem: beta gamma` (conditional probability form)**: under the hypotheses of
`measure_inter_epochGainVar_sub_ge_le`,
$$P\bigl(E_\nu \cap \{a_\nu - C_1 a_{\nu-1} \ge \beta(a_{\nu-1})\} \bigm|
    E_{\nu-1} \cap \{a_{\nu-1} \in X\}\bigr)
  \le 2 \exp\bigl(-\tfrac{1}{90} 2^{2\nu} \beta^*\bigr).$$ -/
theorem cond_epochGainVar_sub_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) {ν : ℕ} (hν : 1 ≤ ν)
    {X : Set ℝ} (hX_meas : MeasurableSet X) (γ β : ℝ → ℝ) (hβ_meas : Measurable β)
    (hγ_pos : ∀ x ∈ X, 0 < γ x) (hβ_pos : ∀ x ∈ X, 0 < β x)
    (hdiff : ∀ x ∈ X, |a - 2 * x| ≤ γ x)
    (hratio : ∀ x ∈ X, γ x / β x < 1 / (10 * C0 * Real.log 2)) :
    let A := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X
    P[epochOccurs T a W (ν + 1) ∩
        {ω | β (epochGainVar a W ν ω) ≤
          epochGainVar a W (ν + 1) ω - C1 * epochGainVar a W ν ω} | A] ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * sInf (β '' X))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hτ := isStoppingTime_epochBoundedStop hW.adapted hcont T a ν
  have hA_amb : MeasurableSet (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X) :=
    hτ.measurableSpace_le _
      (measurableSet_epochOccurs_inter_gain_stopped hW.adapted hcont T a ν hX_meas)
  exact cond_le_of_inter_le_mul hA_amb
    (measure_inter_epochGainVar_sub_ge_le hW hcont T a hν hX_meas γ β hβ_meas hγ_pos hβ_pos
      hdiff hratio)

end BetaGamma

/-! ### 4. Negative-Drift Epoch-Entry Bound (`lem: epoch nu large neg a`) -/

section EpochNuLargeNegA

/-- **Lemma `lem: epoch nu large neg a` (post-stopping Brownian kernel)**: for any Brownian path
measure `μ` on `C(ℝ≥0, ℝ)`, `rem ≤ T`, `ν ≥ 1`, `|y₀| = 2 ^ (ν - 1)`, and `0 < m < 2 * g - a < M`,
$$\mu\bigl(\{\mathrm{postExitTime} < \mathrm{rem}\}\bigr)
  \le 2 (1 + 10 T M) \exp\bigl(-\tfrac{1}{20} 2^{2\nu} m\bigr).$$ -/
theorem prob_postExitTime_lt_of_neg_drift_le {μ : Measure C(ℝ≥0, ℝ)}
    (hB : IsBrownianReal (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) μ)
    {T rem : ℝ≥0} (hrem_pos : 0 < rem) (hrem_le : rem ≤ T)
    {a g y₀ m M : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (hm_pos : 0 < m) (hm_lt : m < 2 * g - a)
    (hM_lt : 2 * g - a < M) (hy₀ : |y₀| = (2 : ℝ) ^ (ν - 1)) :
    μ {γ | postExitTime a g y₀ ν γ < (rem : WithTop ℝ≥0)} ≤
      ENNReal.ofReal (2 * (1 + 10 * (T : ℝ) * M) *
        Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m)) := by
  let b : ℝ := a - 2 * g
  let ev : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t γ ↦ γ t
  have hb_neg : b < 0 := by dsimp only [b]; linarith
  have hnegb_pos : 0 < -b := neg_pos.mpr hb_neg
  have hM_pos : 0 < M := hm_pos.trans (hm_lt.trans hM_lt)
  let Δt : ℝ := 1 / (10 * M)
  have hΔt_pos : 0 < Δt := div_pos one_pos (by positivity)
  let N : ℕ := Nat.floor ((rem : ℝ) / Δt)
  let β_pt (j : ℕ) : ℝ≥0 := ⟨min (((j : ℝ) + 1) * Δt) (rem : ℝ),
    le_min (by positivity) rem.coe_nonneg⟩
  have hβ_pos (j : ℕ) : 0 < β_pt j := by
    rw [← NNReal.coe_pos]
    exact lt_min (by positivity) (NNReal.coe_pos.mpr hrem_pos)
  have hβ_le_step (j : ℕ) : (β_pt j : ℝ) ≤ ((j : ℝ) + 1) * Δt := min_le_left _ _
  have hN_bound : (N : ℝ) ≤ 10 * (T : ℝ) * M := by
    have h1 : (N : ℝ) ≤ (rem : ℝ) / Δt := Nat.floor_le (by positivity)
    have h2 : (rem : ℝ) / Δt = 10 * (rem : ℝ) * M := by dsimp only [Δt]; field_simp
    have h3 : (rem : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hrem_le
    nlinarith
  have hcov : {γ | postExitTime a g y₀ ν γ < (rem : WithTop ℝ≥0)} ⊆
      ⋃ j ∈ Finset.range (N + 1),
        {γ | (1 / 4 : ℝ) * (2 : ℝ) ^ ν * Real.exp (-b * ((j : ℝ) * Δt)) <
          processRunningMax (fun s γ' ↦ |ouNormalizedState b y₀ ev s γ'|) (β_pt j) γ} := by
    intro γ hγ
    simp only [mem_ofPred_eq] at hγ
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hγ)
    have hd_lt_rem : d < rem := by rw [← hd, WithTop.coe_lt_coe] at hγ; exact hγ
    have hy₀_lt : |y₀| < (2 : ℝ) ^ ν := by
      rw [hy₀]; exact pow_lt_pow_right₀ (by norm_num) (Nat.sub_lt hν zero_lt_one)
    obtain ⟨_, hlin_eq, _⟩ := abs_linSol_at_postExitTime hν hy₀_lt γ hd.symm
    let j : ℕ := Nat.floor ((d : ℝ) / Δt)
    have hj_le_N : j ≤ N :=
      Nat.floor_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hd_lt_rem.le) hΔt_pos.le)
    have hj_mem : j ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_N)
    have hj_mul_le_d : (j : ℝ) * Δt ≤ (d : ℝ) := by
      have hfl := Nat.floor_le (div_nonneg d.coe_nonneg hΔt_pos.le)
      exact (le_div_iff₀ hΔt_pos).mp hfl
    have hd_lt_succ : (d : ℝ) < ((j : ℝ) + 1) * Δt := by
      have hfl := Nat.lt_floor_add_one ((d : ℝ) / Δt)
      exact (div_lt_iff₀ hΔt_pos).mp hfl
    have hd_le_β : d ≤ β_pt j := by
      rw [← NNReal.coe_le_coe]
      exact le_min hd_lt_succ.le hd_lt_rem.le
    have hexp_ge_one : 1 ≤ Real.exp (-b * ((j : ℝ) * Δt)) :=
      Real.one_le_exp (mul_nonneg hnegb_pos.le (by positivity))
    have hexp_ge : Real.exp (-b * ((j : ℝ) * Δt)) ≤ Real.exp (-b * (d : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj_mul_le_d hnegb_pos.le)
    have hOU_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ ν * Real.exp (-b * ((j : ℝ) * Δt)) ≤
        |ouNormalizedState b y₀ ev d γ| := by
      rw [ouNormalizedState_def]
      have hrev : |Real.exp (-b * (d : ℝ)) * linSol b y₀ (fun s ↦ γ s - γ 0) d| - |y₀| ≤
          |Real.exp (-b * (d : ℝ)) * linSol b y₀ (fun s ↦ γ s - γ 0) d - y₀| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_mul, abs_of_pos (Real.exp_pos _), hlin_eq, hy₀] at hrev
      have hpow_nu : (2 : ℝ) ^ ν = 2 * (2 : ℝ) ^ (ν - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hν]
      have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ ν = (2 : ℝ) ^ (ν - 1) := by rw [hpow_nu]; ring
      have h2 : (2 : ℝ) ^ ν * Real.exp (-b * (d : ℝ)) - (2 : ℝ) ^ (ν - 1) ≥
          (2 : ℝ) ^ (ν - 1) * Real.exp (-b * ((j : ℝ) * Δt)) := by
        rw [hpow_nu]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (ν - 1), hexp_ge_one, hexp_ge]
      rw [← h1] at h2
      linarith
    have hOU_lt : (1 / 4 : ℝ) * (2 : ℝ) ^ ν * Real.exp (-b * ((j : ℝ) * Δt)) <
        |ouNormalizedState b y₀ ev d γ| := by
      have hpow_pos : 0 < (2 : ℝ) ^ ν * Real.exp (-b * ((j : ℝ) * Δt)) := by positivity
      linarith
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨j, hj_mem, hOU_lt.trans_le (le_processRunningMax_of_mem_Icc
      (X := fun s γ' ↦ |ouNormalizedState b y₀ ev s γ'|)
      (continuous_ouNormalizedState b y₀ γ.continuous).abs ⟨zero_le, hd_le_β⟩)⟩
  have hterm (j : ℕ) :
      μ {γ | (1 / 4 : ℝ) * (2 : ℝ) ^ ν * Real.exp (-b * ((j : ℝ) * Δt)) <
          processRunningMax (fun s γ' ↦ |ouNormalizedState b y₀ ev s γ'|) (β_pt j) γ} ≤
        ENNReal.ofReal (2 * Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m)) := by
    let η : ℝ := (1 / 4 : ℝ) * (2 : ℝ) ^ ν * Real.exp (-b * ((j : ℝ) * Δt))
    have hη_pos : 0 < η := by positivity
    have hmeas : ∀ s : ℝ≥0, Measurable (ev s) := fun s ↦ ContinuousMap.measurable_eval s
    have hcont_ev : ∀ γ : C(ℝ≥0, ℝ), Continuous (fun s ↦ ev s γ) := fun γ ↦ γ.continuous
    have hrefl := measure_lt_processRunningMax_abs_ouNormalizedState_le hB.toIsPreBrownianReal
      hmeas hcont_ev hb_neg.ne y₀ (β_pt j) hη_pos
    have hlaw := ouNormalizedState_hasLaw hB.toIsPreBrownianReal (ae_of_all μ hcont_ev)
      hb_neg.ne y₀ (β_pt j)
    have hv_pos : 0 < ouVariance b (β_pt j) := ouVariance_pos_of_pos b (hβ_pos j)
    have htail := measure_lt_gaussianReal hv_pos hlaw hη_pos.le
    have h2_bound : μ {γ | η < processRunningMax
          (fun s γ' ↦ |ouNormalizedState b y₀ ev s γ'|) (β_pt j) γ} ≤
        ENNReal.ofReal (2 * Real.exp (-η ^ 2 / (2 * (ouVariance b (β_pt j) : ℝ)))) := by
      calc μ _ ≤ 4 * μ {γ | η < ouNormalizedState b y₀ ev (β_pt j) γ} := hrefl
        _ ≤ 4 * ENNReal.ofReal ((1 / 2 : ℝ) *
              Real.exp (-η ^ 2 / (2 * (ouVariance b (β_pt j) : ℝ)))) := by gcongr
        _ = ENNReal.ofReal (2 * Real.exp (-η ^ 2 / (2 * (ouVariance b (β_pt j) : ℝ)))) := by
            rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    refine h2_bound.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)))
    have hvar_eq : 2 * (ouVariance b (β_pt j) : ℝ) =
        (Real.exp (-2 * b * (β_pt j : ℝ)) - 1) / (-b) := by
      rw [coe_ouVariance_of_ne_zero hb_neg.ne]
      field_simp [hb_neg.ne]
      ring
    have hvar_lt : 2 * (ouVariance b (β_pt j) : ℝ) ≤
        Real.exp (-2 * b * (((j : ℝ) + 1) * Δt)) / (-b) := by
      rw [hvar_eq]
      refine div_le_div_of_nonneg_right ?_ hnegb_pos.le
      have hexp_le : Real.exp (-2 * b * (β_pt j : ℝ)) ≤
          Real.exp (-2 * b * (((j : ℝ) + 1) * Δt)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hβ_le_step j) (by linarith))
      linarith
    have hη_sq : η ^ 2 = (1 / 16 : ℝ) * (2 : ℝ) ^ (2 * ν) *
        Real.exp (-2 * b * ((j : ℝ) * Δt)) := by
      dsimp only [η]
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm ν 2, ← Real.exp_nat_mul]
      congr 1
      · norm_num
      · congr 1; ring
    have hexp_step : (4 / 5 : ℝ) ≤ Real.exp (2 * b * Δt) := by
      have harg : -(1 / 5 : ℝ) ≤ 2 * b * Δt := by
        have hM_neg : -M < b := by dsimp only [b]; linarith
        have h1 : 2 * (-M) * Δt ≤ 2 * b * Δt :=
          mul_le_mul_of_nonneg_right (by linarith) hΔt_pos.le
        have h2 : 2 * (-M) * Δt = -(1 / 5 : ℝ) := by
          dsimp only [Δt]; field_simp [hM_pos.ne']; ring
        linarith
      have hadd := Real.add_one_le_exp (-(1 / 5 : ℝ))
      exact (by linarith : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ))).trans
        (Real.exp_le_exp.mpr harg)
    have hnegb_gt : m < -b := by dsimp only [b]; linarith
    have hv_pos_r : 0 < 2 * (ouVariance b (β_pt j) : ℝ) := by
      have := NNReal.coe_pos.mpr hv_pos; linarith
    have hexp_ratio : (1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m ≤
        η ^ 2 / (2 * (ouVariance b (β_pt j) : ℝ)) := by
      rw [le_div_iff₀ hv_pos_r]
      calc (1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m * (2 * (ouVariance b (β_pt j) : ℝ))
          ≤ (1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * (-b) *
              (Real.exp (-2 * b * (((j : ℝ) + 1) * Δt)) / (-b)) := by
            refine mul_le_mul ?_ hvar_lt hv_pos_r.le (by positivity)
            exact mul_le_mul_of_nonneg_left hnegb_gt.le (by positivity)
        _ = (1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) *
              Real.exp (-2 * b * (((j : ℝ) + 1) * Δt)) := by
            field_simp [hb_neg.ne]
        _ ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (2 * ν) * Real.exp (2 * b * Δt) *
              Real.exp (-2 * b * (((j : ℝ) + 1) * Δt)) := by
            have hcoef : (1 / 20 : ℝ) ≤ (1 / 16 : ℝ) * Real.exp (2 * b * Δt) := by linarith
            calc (1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) *
                  Real.exp (-2 * b * (((j : ℝ) + 1) * Δt))
                ≤ ((1 / 16 : ℝ) * Real.exp (2 * b * Δt)) * (2 : ℝ) ^ (2 * ν) *
                    Real.exp (-2 * b * (((j : ℝ) + 1) * Δt)) := by
                  gcongr
              _ = _ := by ring
        _ = η ^ 2 := by
            rw [hη_sq, mul_assoc ((1 / 16 : ℝ) * (2 : ℝ) ^ (2 * ν)), ← Real.exp_add]
            congr 1; congr 1; ring
    calc -η ^ 2 / (2 * (ouVariance b (β_pt j) : ℝ))
        = -(η ^ 2 / (2 * (ouVariance b (β_pt j) : ℝ))) := neg_div _ _
      _ ≤ -((1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m) := neg_le_neg hexp_ratio
      _ = -(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m := by ring
  calc μ {γ | postExitTime a g y₀ ν γ < (rem : WithTop ℝ≥0)}
      ≤ μ (⋃ j ∈ Finset.range (N + 1),
          {γ | (1 / 4 : ℝ) * (2 : ℝ) ^ ν * Real.exp (-b * ((j : ℝ) * Δt)) <
            processRunningMax (fun s γ' ↦ |ouNormalizedState b y₀ ev s γ'|) (β_pt j) γ}) :=
          measure_mono hcov
    _ ≤ ∑ j ∈ Finset.range (N + 1),
          μ {γ | (1 / 4 : ℝ) * (2 : ℝ) ^ ν * Real.exp (-b * ((j : ℝ) * Δt)) <
            processRunningMax (fun s γ' ↦ |ouNormalizedState b y₀ ev s γ'|) (β_pt j) γ} :=
          measure_biUnion_finset_le (μ := μ) _ _
    _ ≤ ∑ _ ∈ Finset.range (N + 1),
          ENNReal.ofReal (2 * Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ((N + 1 : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (2 * Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal (((N : ℝ) + 1) *
          (2 * Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m))) := by
          rw [← ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one,
            ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 * (1 + 10 * (T : ℝ) * M) *
          Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ((N : ℝ) + 1) * (2 * Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m))
              ≤ (10 * (T : ℝ) * M + 1) *
                  (2 * Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m)) := by gcongr
            _ = _ := by ring

private lemma measurableSet_negDrift_S (T : ℝ≥0) (a : ℝ) (ν : ℕ) :
    MeasurableSet {q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) |
      postExitTime a q.1.2.1 q.1.2.2 ν q.2 < ((T - q.1.1 : ℝ≥0) : WithTop ℝ≥0)} := by
  have hm_exit : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      postExitTime a q.1.2.1 q.1.2.2 ν q.2) := by
    convert (measurable_postExitTime a ν).comp measurable_triple_proj
    dsimp only [Function.comp_def]
  have hm_rem : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      ((T - q.1.1 : ℝ≥0) : WithTop ℝ≥0)) :=
    WithTop.continuous_coe.measurable.comp (measurable_const.sub measurable_fst.fst)
  exact measurableSet_lt hm_exit hm_rem

/-- **Lemma `lem: epoch nu large neg a` (sharp repaired integrated form)**: for all `0 < m < M`,
`ν ≥ 1`, and measurable `X ⊆ [0, ∞)` such that `m < 2 * x - a < M` for all `x ∈ X`,
$$P\bigl(E_{\nu-1} \cap \{a_{\nu-1} \in X\} \cap E_\nu\bigr)
  \le C(T)\,(1 + M)\,\exp\bigl(-\tfrac{1}{20} 2^{2\nu} m\bigr)\,
    P\bigl(E_{\nu-1} \cap \{a_{\nu-1} \in X\}\bigr)$$
with `C(T) = 2 * (1 + 10 * T)`. -/
theorem measure_inter_epochOccurs_of_neg_drift_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) {ν : ℕ} (hν : 1 ≤ ν) {m M : ℝ} (hm_pos : 0 < m)
    {X : Set ℝ} (hX_meas : MeasurableSet X)
    (hX_bdd : ∀ x ∈ X, m < 2 * x - a ∧ 2 * x - a < M) :
    let A := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X
    P (A ∩ epochOccurs T a W (ν + 1)) ≤
      ENNReal.ofReal (2 * (1 + 10 * (T : ℝ)) * (1 + M) *
        Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m)) * P A := by
  classical
  intro A
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := epochBoundedStop T a W ν
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_epochBoundedStop hW.adapted hcont T a ν
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := ae_of_all P (epochBoundedStop_ne_top T a W ν)
  have hA_meas : MeasurableSet[hτ.measurableSpace] A :=
    measurableSet_epochOccurs_inter_gain_stopped hW.adapted hcont T a ν hX_meas
  let Z : Ω → ℝ≥0 × ℝ × ℝ := epochPreState T a W ν
  have hZ_meas : Measurable[hτ.measurableSpace] Z :=
    measurable_epochPreState hW.adapted hcont T a ν
  let S : Set ((ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ)) :=
    {q | postExitTime a q.1.2.1 q.1.2.2 ν q.2 < ((T - q.1.1 : ℝ≥0) : WithTop ℝ≥0)}
  have hS_meas : MeasurableSet S := measurableSet_negDrift_S T a ν
  have hbrown := isBrownianReal_eval_map_shiftedPath hW hcont hτ hτ_fin
  have hM : ∀ ω ∈ A, (P.map (shiftedPath W τ hcont)) {q | (Z ω, q) ∈ S} ≤
      ENNReal.ofReal (2 * (1 + 10 * (T : ℝ)) * (1 + M) *
        Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m)) := by
    intro ω hω
    obtain ⟨hocc, hgX⟩ := hω
    let u : ℝ≥0 := (τ ω).untopD 0
    have huT : u < T := (untopD_epochBoundedStop_lt_iff T a W ν ω).mpr hocc
    have hrem_pos : 0 < T - u := tsub_pos_of_lt huT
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
    have hkern := prob_postExitTime_lt_of_neg_drift_le hbrown.2.2 hrem_pos tsub_le_self hν
      hm_pos (hX_bdd _ hgX).1 (hX_bdd _ hgX).2 hy₀
    refine hkern.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
    have hM_pos : 0 < M := hm_pos.trans ((hX_bdd _ hgX).1.trans (hX_bdd _ hgX).2)
    nlinarith [T.coe_nonneg]
  have hbound :=
    measure_inter_le_mul_of_forall_stopped hW hcont hτ hτ_fin hZ_meas hA_meas hS_meas hM
  have heq_set : A ∩ epochOccurs T a W (ν + 1) = A ∩ {ω | (Z ω, shiftedPath W τ hcont ω) ∈ S} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hωA, hocc1⟩
      have hocc0 : ω ∈ epochOccurs T a W ν := hωA.1
      have hZ_eq : (Z ω).1 = (τ ω).untopD 0 ∧ (Z ω).2.1 = epochGainVar a W ν ω ∧
          (Z ω).2.2 = epochStateInitPath a (fun s ↦ W s ω) ν := by
        simp [Z, τ, epochPreState_def, hocc0]
      refine ⟨hωA, ?_⟩
      simp only [S, mem_ofPred_eq, hZ_eq.1, hZ_eq.2.1, hZ_eq.2.2]
      exact (mem_epochOccurs_succ_iff_postExitTime hcont hocc0).mp hocc1
    · rintro ⟨hωA, hS⟩
      have hocc0 : ω ∈ epochOccurs T a W ν := hωA.1
      have hZ_eq : (Z ω).1 = (τ ω).untopD 0 ∧ (Z ω).2.1 = epochGainVar a W ν ω ∧
          (Z ω).2.2 = epochStateInitPath a (fun s ↦ W s ω) ν := by
        simp [Z, τ, epochPreState_def, hocc0]
      simp only [S, mem_ofPred_eq, hZ_eq.1, hZ_eq.2.1, hZ_eq.2.2] at hS
      exact ⟨hωA, (mem_epochOccurs_succ_iff_postExitTime hcont hocc0).mpr hS⟩
  rwa [heq_set]

/-- **Lemma `lem: epoch nu large neg a` when `1 ≤ M`**: under `1 ≤ M`, `1 + M ≤ 2 * M`,
recovering the linear factor `M` of ``. -/
theorem measure_inter_epochOccurs_of_neg_drift_le_of_one_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) {ν : ℕ} (hν : 1 ≤ ν) {m M : ℝ} (hm_pos : 0 < m) (hM_one : 1 ≤ M)
    {X : Set ℝ} (hX_meas : MeasurableSet X)
    (hX_bdd : ∀ x ∈ X, m < 2 * x - a ∧ 2 * x - a < M) :
    let A := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X
    P (A ∩ epochOccurs T a W (ν + 1)) ≤
      ENNReal.ofReal (4 * (1 + 10 * (T : ℝ)) * M *
        Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m)) * P A := by
  refine (measure_inter_epochOccurs_of_neg_drift_le hW hcont T a hν hm_pos hX_meas hX_bdd).trans ?_
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
  have h1M : 1 + M ≤ 2 * M := by linarith
  have hfac : 2 * (1 + 10 * (T : ℝ)) * (1 + M) ≤ 4 * (1 + 10 * (T : ℝ)) * M := by
    have hT_nn : 0 ≤ 2 * (1 + 10 * (T : ℝ)) := by positivity
    calc 2 * (1 + 10 * (T : ℝ)) * (1 + M)
        ≤ 2 * (1 + 10 * (T : ℝ)) * (2 * M) := mul_le_mul_of_nonneg_left h1M hT_nn
      _ = 4 * (1 + 10 * (T : ℝ)) * M := by ring
  exact mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le

/-- **Lemma `lem: epoch nu large neg a` (conditional probability form)**: conditional upper bound
on `P[E_\nu | E_{\nu-1} ∩ {a_{\nu-1} ∈ X}]`. -/
theorem cond_epochOccurs_of_neg_drift_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) {ν : ℕ} (hν : 1 ≤ ν) {m M : ℝ} (hm_pos : 0 < m)
    {X : Set ℝ} (hX_meas : MeasurableSet X)
    (hX_bdd : ∀ x ∈ X, m < 2 * x - a ∧ 2 * x - a < M) :
    let A := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X
    P[epochOccurs T a W (ν + 1) | A] ≤
      ENNReal.ofReal (2 * (1 + 10 * (T : ℝ)) * (1 + M) *
        Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hτ := isStoppingTime_epochBoundedStop hW.adapted hcont T a ν
  have hA_amb : MeasurableSet (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X) :=
    hτ.measurableSpace_le _
      (measurableSet_epochOccurs_inter_gain_stopped hW.adapted hcont T a ν hX_meas)
  exact cond_le_of_inter_le_mul hA_amb
    (measure_inter_epochOccurs_of_neg_drift_le hW hcont T a hν hm_pos hX_meas hX_bdd)

end EpochNuLargeNegA

end Papers.arxiv_2109_06350

end
