module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09989.Probabilistic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Moments.Azuma

/-!
# Exponential Consistency of Probabilistic Sampling Rules (Theorem 4.1 & Appendix B)

Formalizes the Azuma–Hoeffding exponential concentration bounds for centered empirical sampling
frequencies (`\eqref{azuma}`), the visit stopping times `\tau_n^D` (`\eqref{tau}`), Lemmas B.1
and B.2, and Theorem 4.1 of Aristomenis Tsopelakos and Georgios Fellouris, *Sequential anomaly
detection under sampling constraints* (`arXiv:2111.09989`), under standard Lean axioms.

## Main declarations

* **Centered sampling frequency & Azuma–Hoeffding (`\eqref{azuma}`)**: `centeredSampleFreq`,
  `centeredSampleFreq_def`, `sampleFreq_sub_centeredSampleFreq`,
  `measureReal_abs_centeredSampleFreq_ge_le`, `isExpDecaying_abs_centeredSampleFreq_ge`,
  `isExpDecaying_max_abs_centeredSampleFreq_ge`.
* **Visit stopping times (`\eqref{tau}`) & Lemma B.1**:
  `visitCount`, `visitStopTime`, `visitStopTime_le_imp`, `lemma_B1_stop_le`, `lemma_B1_stop`,
  `lemma_B1_fixed_le`, `lemma_B1_fixed`.
* **Lemma B.2 & Theorem 4.1**:
  `ProbabilisticConsCond`, `lemma_B2`, `theorem_4_1_lt`, `theorem_4_1_eq`, `theorem_4_1`.

## Source correspondence

* `arxiv.tex`:
  - Section 4, Theorem 4.1 (`\label{theo:prob_cons}`, lines 418–429).
  - Appendix B (lines 1429–1585): `\eqref{tau}`, Lemma B.1,
    `\eqref{azuma}`, Lemma B.2, and proof of Theorem 4.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_09989

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom
/-! ### Centered sampling frequencies and Azuma–Hoeffding exponential decay -/

section AzumaFreq

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [mΩ : MeasurableSpace Ω]

private lemma measureReal_mono' {μ : Measure Ω} [IsFiniteMeasure μ] {s t : Set Ω} (h : s ⊆ t) :
    μ.real s ≤ μ.real t :=
  measureReal_mono h (measure_ne_top μ t)

private lemma measureReal_union_le' {μ : Measure Ω} [IsFiniteMeasure μ] (s t : Set Ω) :
    μ.real (s ∪ t) ≤ μ.real s + μ.real t := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s, measure_ne_top μ t⟩)
    (measure_union_le s t)

private lemma measureReal_biUnion_finset_le' {ι : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)
    (measure_biUnion_finset_le s f)

/-- Centered empirical sampling frequency
`\tilde{\pi}_i^R(n) = (1 / n) ∑_{m = 1}^n (1_{i ∈ R(m)} - c_i^R(Δ_{m - 1}^R))`. -/
noncomputable def centeredSampleFreq (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ)
    (i : Fin prob.M) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 n,
    ((if i ∈ R m ω then (1 : ℝ) else 0) -
      samplingMarginal q (paperDecisionRule prob S R (m - 1) ω) i)

/-- Definitional unfolding of `centeredSampleFreq`. -/
theorem centeredSampleFreq_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ)
    (i : Fin prob.M) (n : ℕ) (ω : Ω) :
    centeredSampleFreq prob S R q i n ω =
      (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 n,
        ((if i ∈ R m ω then (1 : ℝ) else 0) -
          samplingMarginal q (paperDecisionRule prob S R (m - 1) ω) i) := by rfl

/-- Decomposition `\pi_i^R(n) - \tilde{\pi}_i^R(n) = (1 / n) ∑_{m = 1}^n c_i^R(Δ_{m - 1}^R)`. -/
theorem sampleFreq_sub_centeredSampleFreq (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ)
    (i : Fin prob.M) (n : ℕ) (ω : Ω) :
    sampleFreq R i n ω - centeredSampleFreq prob S R q i n ω =
      (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 n,
        samplingMarginal q (paperDecisionRule prob S R (m - 1) ω) i := by
  rw [sampleFreq_def, sampleCount_def, centeredSampleFreq_def, Finset.sum_sub_distrib,
    Nat.cast_sum]
  have hcast : (∑ m ∈ Finset.Icc 1 n, (Nat.cast (if i ∈ R m ω then (1 : ℕ) else 0) : ℝ)) =
      ∑ m ∈ Finset.Icc 1 n, if i ∈ R m ω then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  rw [hcast, div_eq_mul_inv, one_div]
  ring

private lemma condExp_sampleDiff_eq_zero {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (k : ℕ) (i : Fin prob.M) :
    (S.meas A)[fun ω ↦ (if i ∈ R (k + 1) ω then (1 : ℝ) else 0) -
        samplingMarginal q (paperDecisionRule prob S R k ω) i |
      samplingSigma prob S R k] =ᵐ[S.meas A] 0 := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hsig_le : samplingSigma prob S R k ≤ mΩ :=
    samplingSigma_le prob S hprob.isSamplingRule k
  have hmeas_ind : Measurable[mΩ] (fun ω ↦ if i ∈ R (k + 1) ω then (1 : ℝ) else 0) := by
    have hR := (hprob.isSamplingRule.measurable_succ k).mono
      (samplingSigma_le prob S hprob.isSamplingRule (k + 1)) le_rfl
    exact measurable_const.ite (hR (MeasurableSet.of_discrete (s := {B | i ∈ B}))) measurable_const
  have hint_ind : Integrable (fun ω ↦ if i ∈ R (k + 1) ω then (1 : ℝ) else 0) (S.meas A) :=
    Integrable.of_bound hmeas_ind.aestronglyMeasurable 1 <|
      Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; split_ifs <;> norm_num
  have hmeas_c_sig : Measurable[samplingSigma prob S R k]
      (fun ω ↦ samplingMarginal q (paperDecisionRule prob S R k ω) i) :=
    (measurable_of_finite fun D ↦ samplingMarginal q D i).comp
      (measurable_paperDecisionRule prob S R k)
  have hmeas_c : Measurable[mΩ]
      (fun ω ↦ samplingMarginal q (paperDecisionRule prob S R k ω) i) :=
    hmeas_c_sig.mono hsig_le le_rfl
  have hint_c : Integrable (fun ω ↦ samplingMarginal q (paperDecisionRule prob S R k ω) i)
      (S.meas A) :=
    Integrable.of_bound hmeas_c.aestronglyMeasurable 1 <|
      Filter.Eventually.of_forall fun ω ↦ by
        have hD := paperDecisionRule_mem_admissibleSets prob S R k ω
        rw [Real.norm_eq_abs, abs_of_nonneg (samplingMarginal_nonneg (hprob.nonneg hD) i)]
        exact samplingMarginal_le_one (hprob.nonneg hD) (hprob.sum_eq_one hD) i
  have hind_eq : (fun ω ↦ if i ∈ R (k + 1) ω then (1 : ℝ) else 0) =
      Set.indicator {ω | i ∈ R (k + 1) ω} (fun _ ↦ (1 : ℝ)) := by
    funext ω; by_cases h : i ∈ R (k + 1) ω <;> simp [Set.indicator, h]
  have hce1 := condExp_indicator_mem_eq_of_isProbabilisticRule hprob hA k i
  have hce2 : (S.meas A)[fun ω ↦ samplingMarginal q (paperDecisionRule prob S R k ω) i |
      samplingSigma prob S R k] =
      fun ω ↦ samplingMarginal q (paperDecisionRule prob S R k ω) i :=
    condExp_of_stronglyMeasurable hsig_le hmeas_c_sig.stronglyMeasurable hint_c
  filter_upwards [condExp_sub hint_ind hint_c (samplingSigma prob S R k), hce1] with ω hsub h1
  change (S.meas A)[(fun ω ↦ if i ∈ R (k + 1) ω then (1 : ℝ) else 0) -
      (fun ω ↦ samplingMarginal q (paperDecisionRule prob S R k ω) i) |
    samplingSigma prob S R k] ω = (0 : Ω → ℝ) ω
  rw [hsub, Pi.sub_apply, hind_eq, h1, hce2, sub_self, Pi.zero_apply]

/-- **Azuma–Hoeffding concentration bound** for centered empirical sampling frequencies:
for `n ≥ 1` and `ε ≥ 0`, `P_A(|π̃_i^R(n)| ≥ ε) ≤ 2 * exp (-(ε^2 / 2) * n)`. -/
theorem measureReal_abs_centeredSampleFreq_ge_le {prob : AnomalyProblem 𝕊}
    {S : AnomalySpace prob Ω} {R : ℕ → Ω → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (i : Fin prob.M) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (S.meas A).real {ω | ε ≤ |centeredSampleFreq prob S R q i n ω|} ≤
      2 * Real.exp (-(ε ^ 2 / 2) * (n : ℝ)) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun k ↦ samplingSigma prob S R (k + 1)
      mono' := fun a b hab ↦ samplingSigma_mono prob S R (Nat.add_le_add_right hab 1)
      le' := fun k ↦ samplingSigma_le prob S hprob.isSamplingRule (k + 1) }
  let Y : ℕ → Ω → ℝ := fun k ω ↦
    (if i ∈ R (k + 1) ω then (1 : ℝ) else 0) -
      samplingMarginal q (paperDecisionRule prob S R k ω) i
  have h_adapted : StronglyAdapted ℱ Y := fun k ↦ by
    have hR : Measurable[samplingSigma prob S R (k + 1)] (R (k + 1)) :=
      hprob.isSamplingRule.measurable_succ k
    have h1 : Measurable[samplingSigma prob S R (k + 1)]
        (fun ω ↦ if i ∈ R (k + 1) ω then (1 : ℝ) else 0) :=
      measurable_const.ite (hR (MeasurableSet.of_discrete (s := {B | i ∈ B}))) measurable_const
    have h2 : Measurable[samplingSigma prob S R (k + 1)]
        (fun ω ↦ samplingMarginal q (paperDecisionRule prob S R k ω) i) :=
      ((measurable_of_finite fun D ↦ samplingMarginal q D i).comp
        (measurable_paperDecisionRule prob S R k)).mono
        (samplingSigma_mono prob S R (Nat.le_succ k)) le_rfl
    exact (h1.sub h2).stronglyMeasurable
  have hbound : ∀ k < n, ∀ᵐ ω ∂(S.meas A), |Y k ω| ≤ ((1 : ℝ≥0) : ℝ) := fun k _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      have hD := paperDecisionRule_mem_admissibleSets prob S R k ω
      have hc0 := samplingMarginal_nonneg (hprob.nonneg hD) i
      have hc1 := samplingMarginal_le_one (hprob.nonneg hD) (hprob.sum_eq_one hD) i
      dsimp only [Y]; rw [NNReal.coe_one, abs_le]
      split_ifs <;> constructor <;> linarith
  have hmean0 : ∫ ω, Y 0 ω ∂(S.meas A) = 0 := by
    have hce0 := condExp_sampleDiff_eq_zero hprob hA 0 i
    rw [← integral_condExp (samplingSigma_le prob S hprob.isSamplingRule 0),
      integral_congr_ae hce0]
    simp only [Pi.zero_apply, integral_zero]
  have hmean : ∀ k < n - 1, (S.meas A)[Y (k + 1) | ℱ k] =ᵐ[S.meas A] 0 := fun k _ ↦
    condExp_sampleDiff_eq_zero hprob hA (k + 1) i
  have hsum_eq : ∀ ω, ∑ k ∈ Finset.range n, Y k ω =
      ∑ m ∈ Finset.Icc 1 n,
        ((if i ∈ R m ω then (1 : ℝ) else 0) -
          samplingMarginal q (paperDecisionRule prob S R (m - 1) ω) i) := fun ω ↦ by
    refine Finset.sum_nbij (fun k ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro _ _ _ _ hab
      exact Nat.succ_injective hab
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro k _; simp [Y]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hset_eq : {ω | ε ≤ |centeredSampleFreq prob S R q i n ω|} =
      {ω | (n : ℝ) * ε ≤ |∑ k ∈ Finset.range n, Y k ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, centeredSampleFreq_def, ← hsum_eq ω, one_div, inv_mul_eq_div,
      abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos, mul_comm]
  have haz := TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences
    (μ := S.meas A) (b := fun _ ↦ (1 : ℝ≥0)) h_adapted n hbound hmean0 hmean
    (mul_nonneg hn_pos.le hε)
  rw [hset_eq]
  refine haz.trans_eq ?_
  congr 2
  simp only [NNReal.coe_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  field_simp

/-- Single-time exponential decay for centered empirical sampling frequencies: for every `ε > 0`,
`P_A(|π̃_i^R(n)| ≥ ε)` is exponentially decaying in `n`. -/
theorem isExpDecaying_abs_centeredSampleFreq_ge {prob : AnomalyProblem 𝕊}
    {S : AnomalySpace prob Ω} {R : ℕ → Ω → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (i : Fin prob.M) {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real {ω | ε ≤ |centeredSampleFreq prob S R q i n ω|}) :=
  ⟨2, by positivity, ε ^ 2 / 2, by positivity,
    fun _ hn ↦ measureReal_abs_centeredSampleFreq_ge_le hprob hA i hn hε.le⟩

/-- Maximal Azuma–Hoeffding exponential decay (`\eqref{azuma}`): for every `ε > 0`,
`P_A(∃ m ∈ [⌈n / 2⌉, n], |π̃_i^R(m)| ≥ ε)` is exponentially decaying in `n`. -/
theorem isExpDecaying_max_abs_centeredSampleFreq_ge {prob : AnomalyProblem 𝕊}
    {S : AnomalySpace prob Ω} {R : ℕ → Ω → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (i : Fin prob.M) {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | ∃ m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n,
        ε ≤ |centeredSampleFreq prob S R q i m ω|}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine (isExpDecaying_nat_mul_exp (C := 2) (d := ε ^ 2 / 4) (by positivity)).mono
    fun n hn ↦ ?_
  have hsub : {ω | ∃ m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n,
      ε ≤ |centeredSampleFreq prob S R q i m ω|} ⊆
      ⋃ m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n,
        {ω | ε ≤ |centeredSampleFreq prob S R q i m ω|} := by
    intro ω ⟨m, hm, hge⟩
    exact Set.mem_biUnion hm hge
  have hceil_pos : 1 ≤ Nat.ceil ((n : ℝ) / 2) :=
    Nat.ceil_pos.mpr (by positivity)
  have hcard_le : (Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n).card ≤ n := by
    calc (Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n).card
        ≤ (Finset.Icc 1 n).card := Finset.card_le_card (Finset.Icc_subset_Icc_left hceil_pos)
      _ = n := by simp
  calc (S.meas A).real {ω | ∃ m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n,
          ε ≤ |centeredSampleFreq prob S R q i m ω|}
      ≤ (S.meas A).real (⋃ m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n,
          {ω | ε ≤ |centeredSampleFreq prob S R q i m ω|}) :=
        measureReal_mono' hsub
    _ ≤ ∑ m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n,
          (S.meas A).real {ω | ε ≤ |centeredSampleFreq prob S R q i m ω|} :=
        measureReal_biUnion_finset_le' _ _
    _ ≤ ∑ _m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n,
          2 * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm1 : 1 ≤ m := hceil_pos.trans (Finset.mem_Icc.mp hm).1
        have hm_half : (n : ℝ) / 2 ≤ (m : ℝ) :=
          (Nat.le_ceil ((n : ℝ) / 2)).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1)
        refine (measureReal_abs_centeredSampleFreq_ge_le hprob hA i hm1 hε.le).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [sq_nonneg ε]
    _ = ((Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n).card : ℝ) *
          (2 * Real.exp (-(ε ^ 2 / 4) * (n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (2 * Real.exp (-(ε ^ 2 / 4) * (n : ℝ))) := by
        gcongr
    _ = 2 * (n : ℝ) * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) := by ring

end AzumaFreq

/-! ### Visit stopping times `\tau_n^D` and Lemma B.1 -/

section VisitTime

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- Number of steps `u ∈ [⌈n / 2⌉, m]` at which `Δ_{u - 1}^R = D`. -/
noncomputable def visitCount (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (D : Finset (Fin prob.M)) (n m : ℕ) (ω : Ω) : ℕ :=
  ∑ u ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) m,
    if paperDecisionRule prob S R (u - 1) ω = D then 1 else 0

/-- Definitional unfolding of `visitCount`. -/
theorem visitCount_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (D : Finset (Fin prob.M)) (n m : ℕ) (ω : Ω) :
    visitCount prob S R D n m ω =
      ∑ u ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) m,
        if paperDecisionRule prob S R (u - 1) ω = D then 1 else 0 := by rfl

/-- First time `m ≥ ⌈n / 2⌉` at which `D` has been estimated at least `2 * ζ * m` times since
`⌈n / 2⌉` (`\eqref{tau}`), valued in `WithTop ℕ`. -/
noncomputable def visitStopTime (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (ζ : ℝ) (D : Finset (Fin prob.M)) (n : ℕ) (ω : Ω) :
    WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ m : ℕ, Nat.ceil ((n : ℝ) / 2) ≤ m ∧ t = (m : WithTop ℕ) ∧
    2 * ζ * (m : ℝ) ≤ (visitCount prob S R D n m ω : ℝ)}

/-- Definitional unfolding of `visitStopTime`. -/
theorem visitStopTime_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (ζ : ℝ) (D : Finset (Fin prob.M)) (n : ℕ) (ω : Ω) :
    visitStopTime prob S R ζ D n ω =
      sInf {t : WithTop ℕ | ∃ m : ℕ, Nat.ceil ((n : ℝ) / 2) ≤ m ∧ t = (m : WithTop ℕ) ∧
        2 * ζ * (m : ℝ) ≤ (visitCount prob S R D n m ω : ℝ)} := by rfl

/-- Characterization of `visitStopTime ≤ n` when `ζ > 0` and `1 ≤ n`: the stopping value
`m = (τ_n^D).untopA` satisfies `⌈n / 2⌉ ≤ m ≤ n`, `2 * ζ * m ≤ visitCount D n m ω`, and
`Δ_{m - 1}^R = D`. -/
theorem visitStopTime_le_imp {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {ζ : ℝ} (hζ : 0 < ζ) (D : Finset (Fin prob.M))
    {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hle : visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ)) :
    let m := (visitStopTime prob S R ζ D n ω).untopA
    visitStopTime prob S R ζ D n ω = (m : WithTop ℕ) ∧
    Nat.ceil ((n : ℝ) / 2) ≤ m ∧ m ≤ n ∧
    2 * ζ * (m : ℝ) ≤ (visitCount prob S R D n m ω : ℝ) ∧
    paperDecisionRule prob S R (m - 1) ω = D := by
  classical
  let P : ℕ → Prop := fun m ↦ Nat.ceil ((n : ℝ) / 2) ≤ m ∧
    2 * ζ * (m : ℝ) ≤ (visitCount prob S R D n m ω : ℝ)
  have hne : {t : WithTop ℕ | ∃ m : ℕ, P m ∧ t = (m : WithTop ℕ)}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have heq_set : {t : WithTop ℕ | ∃ m : ℕ, Nat.ceil ((n : ℝ) / 2) ≤ m ∧ t = (m : WithTop ℕ) ∧
        2 * ζ * (m : ℝ) ≤ (visitCount prob S R D n m ω : ℝ)} = ∅ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ⟨m, h1, h2, h3⟩
      have : t ∈ ({t : WithTop ℕ | ∃ m : ℕ, P m ∧ t = (m : WithTop ℕ)} : Set (WithTop ℕ)) :=
        ⟨m, ⟨h1, h3⟩, h2⟩
      rw [hempty] at this
      exact this
    rw [visitStopTime_def, heq_set, WithTop.sInf_empty] at hle
    exact (WithTop.coe_lt_top n).not_ge hle
  have hex : ∃ m : ℕ, P m := by rcases hne with ⟨_, m, hm, _⟩; exact ⟨m, hm⟩
  let m₀ := Nat.find hex
  have hm₀ : P m₀ := Nat.find_spec hex
  have htau_eq : visitStopTime prob S R ζ D n ω = (m₀ : WithTop ℕ) := by
    rw [visitStopTime_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, fun t _ ↦ bot_le⟩ ⟨m₀, hm₀.1, rfl, hm₀.2⟩
    · refine le_sInf fun t ht ↦ ?_
      rcases ht with ⟨m, h1, rfl, h2⟩
      exact WithTop.coe_le_coe.mpr (Nat.find_min' hex ⟨h1, h2⟩)
  have huntop : (visitStopTime prob S R ζ D n ω).untopA = m₀ := by rw [htau_eq]; rfl
  have hm₀_le_n : m₀ ≤ n := by rw [htau_eq] at hle; exact WithTop.coe_le_coe.mp hle
  have hceil_pos : 1 ≤ Nat.ceil ((n : ℝ) / 2) := Nat.ceil_pos.mpr (by positivity)
  have hdec_eq : paperDecisionRule prob S R (m₀ - 1) ω = D := by
    rcases hm₀.1.eq_or_lt with hEq | hLt
    · have hpos : (0 : ℝ) < (visitCount prob S R D n m₀ ω : ℝ) := by
        have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by
          have : 1 ≤ m₀ := hceil_pos.trans hm₀.1; positivity
        exact lt_of_lt_of_le (by positivity) hm₀.2
      rw [visitCount_def, ← hEq, Finset.Icc_self, Finset.sum_singleton, hEq] at hpos
      by_contra hneD
      simp [hneD] at hpos
    · have hprev_ge : Nat.ceil ((n : ℝ) / 2) ≤ m₀ - 1 := by omega
      have hnot : ¬ P (m₀ - 1) := Nat.find_min hex (Nat.sub_lt (by omega) one_pos)
      have hprev_lt : (visitCount prob S R D n (m₀ - 1) ω : ℝ) < 2 * ζ * ((m₀ - 1 : ℕ) : ℝ) := by
        by_contra hge
        exact hnot ⟨hprev_ge, le_of_not_gt hge⟩
      have hlt_real : (visitCount prob S R D n (m₀ - 1) ω : ℝ) <
          (visitCount prob S R D n m₀ ω : ℝ) := by
        have hstep : ((m₀ - 1 : ℕ) : ℝ) < (m₀ : ℝ) := Nat.cast_lt.mpr (by omega)
        nlinarith [hm₀.2]
      have hcount_succ : visitCount prob S R D n m₀ ω =
          visitCount prob S R D n (m₀ - 1) ω +
            if paperDecisionRule prob S R (m₀ - 1) ω = D then 1 else 0 := by
        have hm_eq : m₀ - 1 + 1 = m₀ := by omega
        conv_lhs => rw [← hm_eq, visitCount_def, Finset.sum_Icc_succ_top (by omega)]
        simp only [visitCount_def, hm_eq]
      rw [hcount_succ, Nat.cast_add] at hlt_real
      by_contra hneD
      simp [hneD] at hlt_real
  exact ⟨by rw [huntop]; exact htau_eq,
    huntop ▸ hm₀.1, huntop ▸ hm₀_le_n, huntop ▸ hm₀.2, huntop ▸ hdec_eq⟩

private lemma lemma_B1_common {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A D : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets)
    {i : Fin prob.M} (hc : 0 < samplingMarginal q D i) {ζ : ℝ} (hζ : 0 < ζ)
    {ρ : ℝ} (hρ : ρ < samplingMarginal q D i * ζ)
    (σ : ℕ → Ω → ℕ)
    (hσ : ∀ n ω, 1 ≤ n → visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) →
      (visitStopTime prob S R ζ D n ω).untopA ≤ σ n ω ∧ σ n ω ≤ n) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧ sampleFreq R i (σ n ω) ω ≤ ρ}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  let ε : ℝ := samplingMarginal q D i * ζ - ρ
  have hε : 0 < ε := sub_pos.mpr hρ
  refine (isExpDecaying_max_abs_centeredSampleFreq_ge hprob hA i hε).mono fun n hn ↦ ?_
  refine measureReal_mono' fun ω ⟨htau, hfreq⟩ ↦ ?_
  have himp := visitStopTime_le_imp hζ D hn htau
  dsimp only at himp
  obtain ⟨_, hm_lo, _, hvisit, _⟩ := himp
  obtain ⟨hm_le_s, hs_le_n⟩ := hσ n ω hn htau
  let m := (visitStopTime prob S R ζ D n ω).untopA
  let s := σ n ω
  have hs_mem : s ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n :=
    Finset.mem_Icc.mpr ⟨hm_lo.trans hm_le_s, hs_le_n⟩
  have hceil_pos : 1 ≤ Nat.ceil ((n : ℝ) / 2) := Nat.ceil_pos.mpr (by positivity)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : 1 ≤ s := hceil_pos.trans (hm_lo.trans hm_le_s); positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsub_icc : Finset.Icc (Nat.ceil ((n : ℝ) / 2)) m ⊆ Finset.Icc 1 s :=
    Finset.Icc_subset_Icc hceil_pos hm_le_s
  have hsum_ge : samplingMarginal q D i * (visitCount prob S R D n m ω : ℝ) ≤
      ∑ u ∈ Finset.Icc 1 s, samplingMarginal q (paperDecisionRule prob S R (u - 1) ω) i := by
    calc samplingMarginal q D i * (visitCount prob S R D n m ω : ℝ)
        = ∑ u ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) m,
            if paperDecisionRule prob S R (u - 1) ω = D then samplingMarginal q D i else 0 := by
          rw [visitCount_def, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          split_ifs <;> simp
      _ ≤ ∑ u ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) m,
            samplingMarginal q (paperDecisionRule prob S R (u - 1) ω) i := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          split_ifs with hEq
          · rw [hEq]
          · exact samplingMarginal_nonneg
              (hprob.nonneg (paperDecisionRule_mem_admissibleSets prob S R (u - 1) ω)) i
      _ ≤ ∑ u ∈ Finset.Icc 1 s,
            samplingMarginal q (paperDecisionRule prob S R (u - 1) ω) i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun u _ _ ↦
            samplingMarginal_nonneg
              (hprob.nonneg (paperDecisionRule_mem_admissibleSets prob S R (u - 1) ω)) i
  have hdiff_ge : samplingMarginal q D i * ζ ≤
      sampleFreq R i s ω - centeredSampleFreq prob S R q i s ω := by
    rw [sampleFreq_sub_centeredSampleFreq]
    have hinv : 1 / (n : ℝ) ≤ 1 / (s : ℝ) :=
      one_div_le_one_div_of_le hs_pos (Nat.cast_le.mpr hs_le_n)
    have hsum_nn : 0 ≤ ∑ u ∈ Finset.Icc 1 s,
        samplingMarginal q (paperDecisionRule prob S R (u - 1) ω) i :=
      Finset.sum_nonneg fun u _ ↦
        samplingMarginal_nonneg
          (hprob.nonneg (paperDecisionRule_mem_admissibleSets prob S R (u - 1) ω)) i
    have hm_half : (n : ℝ) / 2 ≤ (m : ℝ) :=
      (Nat.le_ceil ((n : ℝ) / 2)).trans (Nat.cast_le.mpr hm_lo)
    calc samplingMarginal q D i * ζ
        = (1 / (n : ℝ)) * (samplingMarginal q D i * (2 * ζ * ((n : ℝ) / 2))) := by
          field_simp
      _ ≤ (1 / (n : ℝ)) * (samplingMarginal q D i * (2 * ζ * (m : ℝ))) := by
          gcongr
      _ ≤ (1 / (n : ℝ)) * (samplingMarginal q D i * (visitCount prob S R D n m ω : ℝ)) := by
          gcongr
      _ ≤ (1 / (n : ℝ)) * ∑ u ∈ Finset.Icc 1 s,
            samplingMarginal q (paperDecisionRule prob S R (u - 1) ω) i := by
          gcongr
      _ ≤ (1 / (s : ℝ)) * ∑ u ∈ Finset.Icc 1 s,
            samplingMarginal q (paperDecisionRule prob S R (u - 1) ω) i :=
          mul_le_mul_of_nonneg_right hinv hsum_nn
  refine ⟨s, hs_mem, ?_⟩
  have hneg : centeredSampleFreq prob S R q i s ω ≤ -ε := by
    dsimp only [ε]; linarith
  exact (le_neg.mpr hneg).trans (neg_le_abs _)

/-- **Lemma B.1** (`\label{lem:prob_consi_lem0}`, stopped time, non-strict): if `c_i(D) > 0`,
`ζ > 0`, and `ρ < c_i(D) * ζ`, then `P_A(τ_n^D ≤ n, π_i(τ_n^D) ≤ ρ)` is exponentially decaying. -/
theorem lemma_B1_stop_le {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A D : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets)
    {i : Fin prob.M} (hc : 0 < samplingMarginal q D i) {ζ : ℝ} (hζ : 0 < ζ)
    {ρ : ℝ} (hρ : ρ < samplingMarginal q D i * ζ) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧
        sampleFreq R i (visitStopTime prob S R ζ D n ω).untopA ω ≤ ρ}) :=
  lemma_B1_common hprob hA hc hζ hρ (fun n ω ↦ (visitStopTime prob S R ζ D n ω).untopA)
    fun _ _ hn htau ↦ ⟨le_rfl, (visitStopTime_le_imp hζ D hn htau).2.2.1⟩

/-- **Lemma B.1** (`\label{lem:prob_consi_lem0}`, stopped time): if `c_i(D) > 0`, `ζ > 0`, and
`ρ < c_i(D) * ζ`, then `P_A(τ_n^D ≤ n, π_i(τ_n^D) < ρ)` is exponentially decaying. -/
theorem lemma_B1_stop {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A D : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets)
    {i : Fin prob.M} (hc : 0 < samplingMarginal q D i) {ζ : ℝ} (hζ : 0 < ζ)
    {ρ : ℝ} (hρ : ρ < samplingMarginal q D i * ζ) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧
        sampleFreq R i (visitStopTime prob S R ζ D n ω).untopA ω < ρ}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  exact (lemma_B1_stop_le hprob hA hc hζ hρ).mono fun _ _ ↦
    measureReal_mono' fun _ ⟨h1, h2⟩ ↦ ⟨h1, le_of_lt h2⟩

/-- **Lemma B.1** (`\label{lem:prob_consi_lem0}`, fixed horizon, non-strict): if `c_i(D) > 0`,
`ζ > 0`, and `ρ < c_i(D) * ζ`, then `P_A(τ_n^D ≤ n, π_i(n) ≤ ρ)` is exponentially decaying. -/
theorem lemma_B1_fixed_le {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A D : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets)
    {i : Fin prob.M} (hc : 0 < samplingMarginal q D i) {ζ : ℝ} (hζ : 0 < ζ)
    {ρ : ℝ} (hρ : ρ < samplingMarginal q D i * ζ) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧ sampleFreq R i n ω ≤ ρ}) :=
  lemma_B1_common hprob hA hc hζ hρ (fun n _ ↦ n)
    fun _ _ hn htau ↦ ⟨(visitStopTime_le_imp hζ D hn htau).2.2.1, le_rfl⟩

/-- **Lemma B.1** (`\label{lem:prob_consi_lem0}`, fixed horizon): if `c_i(D) > 0`, `ζ > 0`, and
`ρ < c_i(D) * ζ`, then `P_A(τ_n^D ≤ n, π_i(n) < ρ)` is exponentially decaying. -/
theorem lemma_B1_fixed {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A D : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets)
    {i : Fin prob.M} (hc : 0 < samplingMarginal q D i) {ζ : ℝ} (hζ : 0 < ζ)
    {ρ : ℝ} (hρ : ρ < samplingMarginal q D i * ζ) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧ sampleFreq R i n ω < ρ}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  exact (lemma_B1_fixed_le hprob hA hc hζ hρ).mono fun _ _ ↦
    measureReal_mono' fun _ ⟨h1, h2⟩ ↦ ⟨h1, le_of_lt h2⟩

end VisitTime

/-! ### Lemma B.2 and Theorem 4.1 -/

section Theorem41

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- Positivity condition of Theorem 4.1 on the marginal sampling
probabilities `c_i^R(D)`:
* when `l = u`, for every admissible `D`, either `c_i(D) > 0` for all `i ∈ D` or `c_j(D) > 0`
  for all `j ∉ D`;
* when `l < u`, for every admissible `D`, `c_i(D) > 0` for all `i ∈ D` whenever `|D| > l` and
  `c_j(D) > 0` for all `j ∉ D` whenever `|D| < u`. -/
def ProbabilisticConsCond (prob : AnomalyProblem 𝕊)
    (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ) : Prop :=
  if prob.l = prob.u then
    ∀ D ∈ prob.admissibleSets,
      (∀ i ∈ D, 0 < samplingMarginal q D i) ∨ (∀ j ∉ D, 0 < samplingMarginal q D j)
  else
    ∀ D ∈ prob.admissibleSets,
      (prob.l < D.card → ∀ i ∈ D, 0 < samplingMarginal q D i) ∧
      (D.card < prob.u → ∀ j ∉ D, 0 < samplingMarginal q D j)

/-- Definitional unfolding of `ProbabilisticConsCond`. -/
theorem probabilisticConsCond_def (prob : AnomalyProblem 𝕊)
    (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ) :
    ProbabilisticConsCond prob q =
      (if prob.l = prob.u then
        ∀ D ∈ prob.admissibleSets,
          (∀ i ∈ D, 0 < samplingMarginal q D i) ∨ (∀ j ∉ D, 0 < samplingMarginal q D j)
      else
        ∀ D ∈ prob.admissibleSets,
          (prob.l < D.card → ∀ i ∈ D, 0 < samplingMarginal q D i) ∧
          (D.card < prob.u → ∀ j ∉ D, 0 < samplingMarginal q D j)) := by rfl

omit [MeasurableSpace Ω] in
private lemma sampleFreq_pred_ge_half {M : ℕ} {R : ℕ → Ω → Finset (Fin M)} {j : Fin M}
    {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : Nat.ceil (2 / ρ) + 2 ≤ m) {ω : Ω}
    (hfreq : ρ ≤ sampleFreq R j m ω) :
    ρ / 2 ≤ sampleFreq R j (m - 1) ω := by
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 1 ≤ m - 1 := by omega
    positivity
  have hcount_step : sampleCount R j m ω ≤ sampleCount R j (m - 1) ω + 1 := by
    have hm_eq : m - 1 + 1 = m := by omega
    conv_lhs => rw [← hm_eq, sampleCount_succ]
    split_ifs <;> omega
  have hfreq_mul : ρ * (m : ℝ) ≤ (sampleCount R j m ω : ℝ) := by
    rw [sampleFreq_def, le_div_iff₀ hm_pos] at hfreq
    exact hfreq
  have hcount_prev : ρ * (m : ℝ) - 1 ≤ (sampleCount R j (m - 1) ω : ℝ) := by
    have hcast : (sampleCount R j m ω : ℝ) ≤ (sampleCount R j (m - 1) ω : ℝ) + 1 := by
      exact_mod_cast hcount_step
    linarith
  have h2_le : 2 / ρ ≤ (m : ℝ) :=
    (Nat.le_ceil (2 / ρ)).trans (Nat.cast_le.mpr (by omega))
  have h2_le_mul : 2 ≤ (m : ℝ) * ρ := (div_le_iff₀ hρ).mp h2_le
  have hprev_le_m : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
  rw [sampleFreq_def, le_div_iff₀ hm1_pos]
  nlinarith

private lemma isExpDecaying_sum_Icc_half_pred {a : ℕ → ℝ} (ha : IsExpDecaying a) :
    IsExpDecaying (fun n ↦ ∑ m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n, a (m - 1)) := by
  rcases ha with ⟨c, hc, d, hd, hbd⟩
  refine isExpDecaying_of_eventually_le
    (isExpDecaying_nat_mul_exp (C := c) (d := d / 4) (by positivity)) ?_
  rw [eventually_atTop]
  refine ⟨4, fun n hn4 ↦ ?_⟩
  have hceil_ge2 : 2 ≤ Nat.ceil ((n : ℝ) / 2) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    exact Nat.cast_le.mp <| (show (2 : ℝ) ≤ (n : ℝ) / 2 by linarith).trans (Nat.le_ceil _)
  have hcard_le : (Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n).card ≤ n := by
    calc (Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n).card
        ≤ (Finset.Icc 1 n).card :=
          Finset.card_le_card (Finset.Icc_subset_Icc_left (by omega))
      _ = n := by simp
  calc ∑ m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n, a (m - 1)
      ≤ ∑ _m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n,
          c * Real.exp (-(d / 4) * (n : ℝ)) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_lo := (Finset.mem_Icc.mp hm).1
        have hm2 : 2 ≤ m := hceil_ge2.trans hm_lo
        have hm1 : 1 ≤ m - 1 := by omega
        have hm_half : (n : ℝ) / 2 ≤ (m : ℝ) :=
          (Nat.le_ceil ((n : ℝ) / 2)).trans (Nat.cast_le.mpr hm_lo)
        have hm_sub_ge : (n : ℝ) / 4 ≤ ((m - 1 : ℕ) : ℝ) := by
          have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          linarith
        refine (hbd (m - 1) hm1).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
        nlinarith
    _ = ((Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n).card : ℝ) *
          (c * Real.exp (-(d / 4) * (n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (c * Real.exp (-(d / 4) * (n : ℝ))) := by
        gcongr
    _ = c * (n : ℝ) * Real.exp (-(d / 4) * (n : ℝ)) := by ring

private lemma isExpDecaying_pred_shift_freq {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    {j : Fin prob.M} {ρ : ℝ} (hρ : 0 < ρ) {E : ℕ → Ω → Prop}
    (hdec : IsExpDecaying fun k ↦ (S.meas A).real {ω | E k ω ∧ ρ / 2 ≤ sampleFreq R j k ω}) :
    IsExpDecaying (fun n ↦ ∑ m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n,
      (S.meas A).real {ω | E (m - 1) ω ∧ ρ ≤ sampleFreq R j m ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  let N₀ := Nat.ceil (2 / ρ) + 2
  refine isExpDecaying_of_eventually_le (isExpDecaying_sum_Icc_half_pred hdec) ?_
  rw [eventually_atTop]
  refine ⟨2 * N₀, fun n hn ↦ Finset.sum_le_sum fun m hm ↦ measureReal_mono' fun ω ⟨hE, hfr⟩ ↦ ?_⟩
  have hm_ge : N₀ ≤ m := by
    have h1 : (N₀ : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 * N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact Nat.cast_le.mp <| h1.trans <| (Nat.le_ceil ((n : ℝ) / 2)).trans <|
      Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1
  exact ⟨hE, sampleFreq_pred_ge_half hρ hm_ge hfr⟩

/-- **Lemma B.2**: for `A, D ∈ 𝒫_{l, u}` with `|D| ∈ {l, u}`
and `D ≠ A`, if `R` is a probabilistic sampling rule satisfying the positivity condition of
Theorem 4.1, then `P_A(τ_n^D ≤ n)` is exponentially decaying for every `ζ > 0`. -/
theorem lemma_B2 {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) (hcond : ProbabilisticConsCond prob q)
    {A D : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hD : D ∈ prob.admissibleSets)
    (hD_bdy : D.card = prob.l ∨ D.card = prob.u) (hDA : D ≠ A) {ζ : ℝ} (hζ : 0 < ζ) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ)}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  by_cases hlu : prob.l = prob.u
  · rw [probabilisticConsCond_def, ite_eq_left_iff.mpr fun h ↦ absurd hlu h] at hcond
    have hAcard : A.card = prob.l := le_antisymm (hlu ▸ hA.2) hA.1
    have hDcard : D.card = prob.l := le_antisymm (hlu ▸ hD.2) hD.1
    have hex_j : ∃ j ∈ D, j ∉ A := by
      by_contra hno; push Not at hno
      exact hDA (Finset.eq_of_subset_of_card_le hno (hAcard.trans hDcard.symm).le)
    have hex_i : ∃ i ∈ A, i ∉ D := by
      by_contra hno; push Not at hno
      exact hDA.symm (Finset.eq_of_subset_of_card_le hno (hDcard.trans hAcard.symm).le)
    obtain ⟨j₀, hj₀D, hj₀A⟩ := hex_j
    obtain ⟨i₀, hi₀A, hi₀D⟩ := hex_i
    rcases hcond D hD with hposD | hposDc
    · have hc : 0 < samplingMarginal q D j₀ := hposD j₀ hj₀D
      let ρ : ℝ := samplingMarginal q D j₀ * ζ / 2
      have hρ : 0 < ρ := by positivity
      have hρ_lt : ρ < samplingMarginal q D j₀ * ζ := half_lt_self (mul_pos hc hζ)
      have h1 := lemma_B1_stop hprob hA hc hζ hρ_lt
      have h2 := isExpDecaying_pred_shift_freq hA hρ
        (isExpDecaying_pairLLR_le_zero_of_freq_null prob S hprob.isSamplingRule hA hi₀A hj₀A
          (half_pos hρ))
      refine (h1.add h2).mono fun n hn ↦ ?_
      have hsub : {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ)} ⊆
          {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧
            sampleFreq R j₀ (visitStopTime prob S R ζ D n ω).untopA ω < ρ} ∪
          ⋃ m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n,
            {ω | pairLLR prob S R i₀ j₀ (m - 1) ω ≤ 0 ∧ ρ ≤ sampleFreq R j₀ m ω} := by
        intro ω htau
        by_cases hlt : sampleFreq R j₀ (visitStopTime prob S R ζ D n ω).untopA ω < ρ
        · exact Or.inl ⟨htau, hlt⟩
        · right
          have himp := visitStopTime_le_imp hζ D hn htau
          dsimp only at himp
          obtain ⟨_, hm_lo, hm_hi, _, hdec⟩ := himp
          refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩) ⟨?_, not_lt.mp hlt⟩
          rw [paperDecisionRule_eq_topK_of_eq prob S R hlu] at hdec
          rw [pairLLR_def]
          exact sub_nonpos.mpr (le_of_mem_topK_of_notMem (hdec.symm ▸ hj₀D) (hdec.symm ▸ hi₀D))
      calc (S.meas A).real {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ)}
          ≤ (S.meas A).real _ := measureReal_mono' hsub
        _ ≤ _ + _ := measureReal_union_le' _ _
        _ ≤ _ + _ := add_le_add le_rfl (measureReal_biUnion_finset_le' _ _)
    · have hc : 0 < samplingMarginal q D i₀ := hposDc i₀ hi₀D
      let ρ : ℝ := samplingMarginal q D i₀ * ζ / 2
      have hρ : 0 < ρ := by positivity
      have hρ_lt : ρ < samplingMarginal q D i₀ * ζ := half_lt_self (mul_pos hc hζ)
      have h1 := lemma_B1_stop hprob hA hc hζ hρ_lt
      have h2 := isExpDecaying_pred_shift_freq hA hρ
        (isExpDecaying_pairLLR_le_zero_of_freq_anom prob S hprob.isSamplingRule hA hi₀A hj₀A
          (half_pos hρ))
      refine (h1.add h2).mono fun n hn ↦ ?_
      have hsub : {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ)} ⊆
          {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧
            sampleFreq R i₀ (visitStopTime prob S R ζ D n ω).untopA ω < ρ} ∪
          ⋃ m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n,
            {ω | pairLLR prob S R i₀ j₀ (m - 1) ω ≤ 0 ∧ ρ ≤ sampleFreq R i₀ m ω} := by
        intro ω htau
        by_cases hlt : sampleFreq R i₀ (visitStopTime prob S R ζ D n ω).untopA ω < ρ
        · exact Or.inl ⟨htau, hlt⟩
        · right
          have himp := visitStopTime_le_imp hζ D hn htau
          dsimp only at himp
          obtain ⟨_, hm_lo, hm_hi, _, hdec⟩ := himp
          refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩) ⟨?_, not_lt.mp hlt⟩
          rw [paperDecisionRule_eq_topK_of_eq prob S R hlu] at hdec
          rw [pairLLR_def]
          exact sub_nonpos.mpr (le_of_mem_topK_of_notMem (hdec.symm ▸ hj₀D) (hdec.symm ▸ hi₀D))
      calc (S.meas A).real {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ)}
          ≤ (S.meas A).real _ := measureReal_mono' hsub
        _ ≤ _ + _ := measureReal_union_le' _ _
        _ ≤ _ + _ := add_le_add le_rfl (measureReal_biUnion_finset_le' _ _)
  · rw [probabilisticConsCond_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu] at hcond
    have hlt : prob.l < prob.u := lt_of_le_of_ne prob.hl_le hlu
    rcases hD_bdy with hDl | hDu
    · have hex_i : ∃ i ∈ A, i ∉ D := by
        by_contra hno; push Not at hno
        exact hDA.symm (Finset.eq_of_subset_of_card_le hno (hDl ▸ hA.1))
      obtain ⟨i₀, hi₀A, hi₀D⟩ := hex_i
      have hc : 0 < samplingMarginal q D i₀ := (hcond D hD).2 (hDl ▸ hlt) i₀ hi₀D
      let ρ : ℝ := samplingMarginal q D i₀ * ζ / 2
      have hρ : 0 < ρ := by positivity
      have hρ_lt : ρ < samplingMarginal q D i₀ * ζ := half_lt_self (mul_pos hc hζ)
      have h1 := lemma_B1_stop hprob hA hc hζ hρ_lt
      have h2 := isExpDecaying_pred_shift_freq hA hρ
        (isExpDecaying_localLLR_anom_le_zero prob S hprob.isSamplingRule hA hi₀A (half_pos hρ))
      refine (h1.add h2).mono fun n hn ↦ ?_
      have hsub : {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ)} ⊆
          {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧
            sampleFreq R i₀ (visitStopTime prob S R ζ D n ω).untopA ω < ρ} ∪
          ⋃ m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n,
            {ω | localLLR prob S R i₀ (m - 1) ω ≤ 0 ∧ ρ ≤ sampleFreq R i₀ m ω} := by
        intro ω htau
        by_cases hlt' : sampleFreq R i₀ (visitStopTime prob S R ζ D n ω).untopA ω < ρ
        · exact Or.inl ⟨htau, hlt'⟩
        · right
          have himp := visitStopTime_le_imp hζ D hn htau
          dsimp only at himp
          obtain ⟨_, hm_lo, hm_hi, _, hdec⟩ := himp
          refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩) ⟨?_, not_lt.mp hlt'⟩
          rw [paperDecisionRule_def] at hdec
          exact nonpos_of_notMem_clampedTopK_of_card_eq_l hlt hdec hDl hi₀D
      calc (S.meas A).real {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ)}
          ≤ (S.meas A).real _ := measureReal_mono' hsub
        _ ≤ _ + _ := measureReal_union_le' _ _
        _ ≤ _ + _ := add_le_add le_rfl (measureReal_biUnion_finset_le' _ _)
    · have hex_j : ∃ j ∈ D, j ∉ A := by
        by_contra hno; push Not at hno
        exact hDA (Finset.eq_of_subset_of_card_le hno (hDu ▸ hA.2))
      obtain ⟨j₀, hj₀D, hj₀A⟩ := hex_j
      have hc : 0 < samplingMarginal q D j₀ := (hcond D hD).1 (hDu ▸ hlt) j₀ hj₀D
      let ρ : ℝ := samplingMarginal q D j₀ * ζ / 2
      have hρ : 0 < ρ := by positivity
      have hρ_lt : ρ < samplingMarginal q D j₀ * ζ := half_lt_self (mul_pos hc hζ)
      have h1 := lemma_B1_stop hprob hA hc hζ hρ_lt
      have h2 := isExpDecaying_pred_shift_freq hA hρ
        (isExpDecaying_localLLR_null_ge_zero prob S hprob.isSamplingRule hA hj₀A (half_pos hρ))
      refine (h1.add h2).mono fun n hn ↦ ?_
      have hsub : {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ)} ⊆
          {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧
            sampleFreq R j₀ (visitStopTime prob S R ζ D n ω).untopA ω < ρ} ∪
          ⋃ m ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n,
            {ω | 0 ≤ localLLR prob S R j₀ (m - 1) ω ∧ ρ ≤ sampleFreq R j₀ m ω} := by
        intro ω htau
        by_cases hlt' : sampleFreq R j₀ (visitStopTime prob S R ζ D n ω).untopA ω < ρ
        · exact Or.inl ⟨htau, hlt'⟩
        · right
          have himp := visitStopTime_le_imp hζ D hn htau
          dsimp only at himp
          obtain ⟨_, hm_lo, hm_hi, _, hdec⟩ := himp
          refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩) ⟨?_, not_lt.mp hlt'⟩
          rw [paperDecisionRule_def] at hdec
          exact (pos_of_mem_clampedTopK_of_card_eq_u hlt hdec hDu hj₀D).le
      calc (S.meas A).real {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ)}
          ≤ (S.meas A).real _ := measureReal_mono' hsub
        _ ≤ _ + _ := measureReal_union_le' _ _
        _ ≤ _ + _ := add_le_add le_rfl (measureReal_biUnion_finset_le' _ _)

private lemma exists_visitStopTime_le (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    ∃ D ∈ admissibleFinset prob,
      visitStopTime prob S R (1 / (4 * ((admissibleFinset prob).card : ℝ))) D n ω ≤
        (n : WithTop ℕ) := by
  let C : ℕ := (admissibleFinset prob).card
  have hC_pos : 0 < C := Finset.card_pos.mpr (nonempty_admissibleFinset prob)
  have hceil_le : Nat.ceil ((n : ℝ) / 2) ≤ n := Nat.ceil_le.mpr (by linarith)
  have hsum_counts : ∑ D ∈ admissibleFinset prob, visitCount prob S R D n n ω =
      n + 1 - Nat.ceil ((n : ℝ) / 2) := by
    simp_rw [visitCount_def]
    rw [Finset.sum_comm]
    have hinner : ∀ u ∈ Finset.Icc (Nat.ceil ((n : ℝ) / 2)) n,
        ∑ D ∈ admissibleFinset prob,
          (if paperDecisionRule prob S R (u - 1) ω = D then 1 else 0) = 1 := fun u _ ↦ by
      have hmem : paperDecisionRule prob S R (u - 1) ω ∈ admissibleFinset prob :=
        (mem_admissibleFinset_iff prob _).mpr (paperDecisionRule_mem_admissibleSets prob S R _ ω)
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  have hgt_half : (n : ℝ) / 2 < ((n + 1 - Nat.ceil ((n : ℝ) / 2) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)]
  have hex : ∃ D ∈ admissibleFinset prob,
      2 * (1 / (4 * (C : ℝ))) * (n : ℝ) ≤ (visitCount prob S R D n n ω : ℝ) := by
    by_contra hno; push Not at hno
    have hsum_lt : (∑ D ∈ admissibleFinset prob, (visitCount prob S R D n n ω : ℝ)) <
        ∑ _D ∈ admissibleFinset prob, (2 * (1 / (4 * (C : ℝ))) * (n : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (nonempty_admissibleFinset prob) hno
    rw [← Nat.cast_sum, hsum_counts, Finset.sum_const, nsmul_eq_mul] at hsum_lt
    have hC_ne : (C : ℝ) ≠ 0 := by positivity
    have hrhs : (C : ℝ) * (2 * (1 / (4 * (C : ℝ))) * (n : ℝ)) = (n : ℝ) / 2 := by
      field_simp; ring
    linarith
  obtain ⟨D, hD, hcount⟩ := hex
  refine ⟨D, hD, ?_⟩
  rw [visitStopTime_def]
  exact csInf_le ⟨0, fun _ _ ↦ bot_le⟩ ⟨n, hceil_le, rfl, hcount⟩

private lemma exists_uniform_pos_rho (prob : AnomalyProblem 𝕊)
    (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ ρ > (0 : ℝ), ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M,
      0 < samplingMarginal q D i → ρ < samplingMarginal q D i * ζ := by
  classical
  let posPairs := (admissibleFinset prob ×ˢ (Finset.univ : Finset (Fin prob.M))).filter
    fun p : Finset (Fin prob.M) × Fin prob.M ↦ 0 < samplingMarginal q p.1 p.2
  by_cases hne : posPairs.Nonempty
  · let m := posPairs.inf' hne fun p ↦ samplingMarginal q p.1 p.2
    have hm_pos : 0 < m :=
      (Finset.lt_inf'_iff hne).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
    refine ⟨m * ζ / 2, by positivity, fun D hD i hc ↦ ?_⟩
    have hmem : (D, i) ∈ posPairs :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(mem_admissibleFinset_iff prob D).mpr hD, Finset.mem_univ i⟩, hc⟩
    have hm_le : m ≤ samplingMarginal q D i := Finset.inf'_le _ hmem
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨ζ / 2, by positivity, fun D hD i hc ↦ ?_⟩
    have hmem : (D, i) ∈ posPairs :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(mem_admissibleFinset_iff prob D).mpr hD, Finset.mem_univ i⟩, hc⟩
    rw [hne] at hmem
    exact (Finset.notMem_empty _ hmem).elim

/-- **Theorem 4.1 (`l < u` case)**: when `l < u`, a probabilistic
sampling rule `R` is exponentially consistent if `c_i^R(D) > 0` for every `i ∈ D` whenever
`|D| > l` and for every `j ∉ D` whenever `|D| < u`. -/
theorem theorem_4_1_lt {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) (hlu : prob.l < prob.u)
    (hcond : ∀ D ∈ prob.admissibleSets,
      (prob.l < D.card → ∀ i ∈ D, 0 < samplingMarginal q D i) ∧
      (D.card < prob.u → ∀ j ∉ D, 0 < samplingMarginal q D j)) :
    IsExpConsistent prob S R := by
  have hpc : ProbabilisticConsCond prob q := by
    rw [probabilisticConsCond_def, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hlu)]
    exact hcond
  let ζ : ℝ := 1 / (4 * ((admissibleFinset prob).card : ℝ))
  have hζ : 0 < ζ := by
    have : 0 < (admissibleFinset prob).card := Finset.card_pos.mpr (nonempty_admissibleFinset prob)
    positivity
  obtain ⟨ρ, hρ, hρ_lt⟩ := exists_uniform_pos_rho prob q hζ
  rw [isExpConsistent_def]
  intro A hA
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine theorem_3_1_lt prob S hprob.isSamplingRule hA hlu ⟨ρ, hρ, ?_, ?_⟩
  · intro hAl i hiA
    have hterm : ∀ D ∈ admissibleFinset prob,
        IsExpDecaying fun n ↦ (S.meas A).real
          {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧ sampleFreq R i n ω < ρ} := by
      intro D hD'
      have hD : D ∈ prob.admissibleSets := (mem_admissibleFinset_iff prob D).mp hD'
      by_cases hc : 0 < samplingMarginal q D i
      · exact lemma_B1_fixed hprob hA hc hζ (hρ_lt D hD i hc)
      · have hbdy_ne : (D.card = prob.l ∨ D.card = prob.u) ∧ D ≠ A := by
          by_cases hiD : i ∈ D
          · have hDl : D.card = prob.l :=
              le_antisymm (not_lt.mp fun hgt ↦ hc ((hcond D hD).1 hgt i hiD)) hD.1
            exact ⟨Or.inl hDl, fun hEq ↦ by rw [hEq] at hDl; omega⟩
          · have hDu : D.card = prob.u :=
              le_antisymm hD.2 (not_lt.mp fun hlt' ↦ hc ((hcond D hD).2 hlt' i hiD))
            exact ⟨Or.inr hDu, fun hEq ↦ hiD (hEq ▸ hiA)⟩
        exact (lemma_B2 hprob hpc hA hD hbdy_ne.1 hbdy_ne.2 hζ).mono fun _ _ ↦
          measureReal_mono' fun _ h ↦ h.1
    refine (isExpDecaying_finset_sum (admissibleFinset prob) hterm).mono fun n hn ↦ ?_
    have hsub : {ω | sampleFreq R i n ω < ρ} ⊆
        ⋃ D ∈ admissibleFinset prob,
          {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧ sampleFreq R i n ω < ρ} := by
      intro ω hfr
      obtain ⟨D, hD, htau⟩ := exists_visitStopTime_le prob S R hn ω
      exact Set.mem_biUnion hD ⟨htau, hfr⟩
    exact (measureReal_mono' hsub).trans (measureReal_biUnion_finset_le' _ _)
  · intro hAu j hjA
    have hterm : ∀ D ∈ admissibleFinset prob,
        IsExpDecaying fun n ↦ (S.meas A).real
          {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧ sampleFreq R j n ω < ρ} := by
      intro D hD'
      have hD : D ∈ prob.admissibleSets := (mem_admissibleFinset_iff prob D).mp hD'
      by_cases hc : 0 < samplingMarginal q D j
      · exact lemma_B1_fixed hprob hA hc hζ (hρ_lt D hD j hc)
      · have hbdy_ne : (D.card = prob.l ∨ D.card = prob.u) ∧ D ≠ A := by
          by_cases hjD : j ∈ D
          · have hDl : D.card = prob.l :=
              le_antisymm (not_lt.mp fun hgt ↦ hc ((hcond D hD).1 hgt j hjD)) hD.1
            exact ⟨Or.inl hDl, fun hEq ↦ hjA (hEq ▸ hjD)⟩
          · have hDu : D.card = prob.u :=
              le_antisymm hD.2 (not_lt.mp fun hlt' ↦ hc ((hcond D hD).2 hlt' j hjD))
            exact ⟨Or.inr hDu, fun hEq ↦ by rw [hEq] at hDu; omega⟩
        exact (lemma_B2 hprob hpc hA hD hbdy_ne.1 hbdy_ne.2 hζ).mono fun _ _ ↦
          measureReal_mono' fun _ h ↦ h.1
    refine (isExpDecaying_finset_sum (admissibleFinset prob) hterm).mono fun n hn ↦ ?_
    have hsub : {ω | sampleFreq R j n ω < ρ} ⊆
        ⋃ D ∈ admissibleFinset prob,
          {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧ sampleFreq R j n ω < ρ} := by
      intro ω hfr
      obtain ⟨D, hD, htau⟩ := exists_visitStopTime_le prob S R hn ω
      exact Set.mem_biUnion hD ⟨htau, hfr⟩
    exact (measureReal_mono' hsub).trans (measureReal_biUnion_finset_le' _ _)

/-- **Theorem 4.1 (`l = u` case)**: when `l = u`, a probabilistic
sampling rule `R` is exponentially consistent if for every admissible `D`, either `c_i^R(D) > 0`
for every `i ∈ D` or `c_j^R(D) > 0` for every `j ∉ D`. -/
theorem theorem_4_1_eq {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) (hlu : prob.l = prob.u)
    (hcond : ∀ D ∈ prob.admissibleSets,
      (∀ i ∈ D, 0 < samplingMarginal q D i) ∨ (∀ j ∉ D, 0 < samplingMarginal q D j)) :
    IsExpConsistent prob S R := by
  have hpc : ProbabilisticConsCond prob q := by
    rw [probabilisticConsCond_def, ite_eq_left_iff.mpr fun h ↦ absurd hlu h]
    exact hcond
  let ζ : ℝ := 1 / (4 * ((admissibleFinset prob).card : ℝ))
  have hζ : 0 < ζ := by
    have : 0 < (admissibleFinset prob).card := Finset.card_pos.mpr (nonempty_admissibleFinset prob)
    positivity
  obtain ⟨ρ, hρ, hρ_lt⟩ := exists_uniform_pos_rho prob q hζ
  rw [isExpConsistent_def]
  intro A hA
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hfreq_of_pos : ∀ i : Fin prob.M, 0 < samplingMarginal q A i →
      IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ} := fun i hcA ↦ by
    have hterm : ∀ D ∈ admissibleFinset prob,
        IsExpDecaying fun n ↦ (S.meas A).real
          {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧ sampleFreq R i n ω < ρ} := by
      intro D hD'
      have hD : D ∈ prob.admissibleSets := (mem_admissibleFinset_iff prob D).mp hD'
      by_cases hDA : D = A
      · subst hDA
        exact lemma_B1_fixed hprob hA hcA hζ (hρ_lt D hD i hcA)
      · have hDl : D.card = prob.l := le_antisymm (hlu ▸ hD.2) hD.1
        exact (lemma_B2 hprob hpc hA hD (Or.inl hDl) hDA hζ).mono fun _ _ ↦
          measureReal_mono' fun _ h ↦ h.1
    refine (isExpDecaying_finset_sum (admissibleFinset prob) hterm).mono fun n hn ↦ ?_
    have hsub : {ω | sampleFreq R i n ω < ρ} ⊆
        ⋃ D ∈ admissibleFinset prob,
          {ω | visitStopTime prob S R ζ D n ω ≤ (n : WithTop ℕ) ∧ sampleFreq R i n ω < ρ} := by
      intro ω hfr
      obtain ⟨D, hD, htau⟩ := exists_visitStopTime_le prob S R hn ω
      exact Set.mem_biUnion hD ⟨htau, hfr⟩
    exact (measureReal_mono' hsub).trans (measureReal_biUnion_finset_le' _ _)
  refine theorem_3_1_eq prob S hprob.isSamplingRule hA hlu ⟨ρ, hρ, ?_⟩
  rcases hcond A hA with hAnom | hNull
  · exact Or.inl fun i hi ↦ hfreq_of_pos i (hAnom i hi)
  · exact Or.inr fun j hj ↦ hfreq_of_pos j (hNull j hj)

/-- **Theorem 4.1**: combined exponential consistency theorem for
probabilistic sampling rules, dispatching between `l = u` and `l < u`. -/
theorem theorem_4_1 {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) (hcond : ProbabilisticConsCond prob q) :
    IsExpConsistent prob S R := by
  by_cases hlu : prob.l = prob.u
  · rw [probabilisticConsCond_def, ite_eq_left_iff.mpr fun h ↦ absurd hlu h] at hcond
    exact theorem_4_1_eq hprob hlu hcond
  · rw [probabilisticConsCond_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu] at hcond
    exact theorem_4_1_lt hprob (lt_of_le_of_ne prob.hl_le hlu) hcond

end Theorem41

end Papers.arxiv_2111_09989
