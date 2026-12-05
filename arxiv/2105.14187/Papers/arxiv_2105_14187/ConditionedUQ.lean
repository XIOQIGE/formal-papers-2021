module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mirasierra, Martina Mammarella,
   Fabrizio Dabbene, Teodoro Alamo, "Prediction error quantification through probabilistic
   scaling -- EXTENDED VERSION", arXiv:2105.14187, https://arxiv.org/abs/2105.14187. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14187.ProbabilisticMax

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Conditioned Uncertainty Quantification

This module formalizes Section 3 (`Conditioned uncertainty quantification`) of Mirasierra,
Mammarella, Dabbene, and Alamo (`arXiv:2105.14187`):

1. **Conditional Markov bound (`Section 3`)**:
   For fixed $x$ with conditional second moment $\sigma^2(x) = \int (y - T(x))^2 \, dP_y > 0$
   (`conditionalErrorVariance`) and conditional standard deviation $\sigma(x) = \sqrt{\sigma^2(x)}$
   (`conditionalErrorStd`), Markov's inequality yields
   $P_y\{(y - T(x))^2 \ge \xi \sigma^2(x)\} \le \xi^{-1}$ ($\xi > 0$) and
   $P_y\{|y - T(x)| \ge \sigma(x) / \sqrt{\varepsilon}\} \le \varepsilon$.
2. **Normalized residual and scaling implication**:
   For $\hat{\sigma} : E \to (0, \infty)$ and $\gamma(x, y) = |y - T(x)| / \hat{\sigma}(x)$,
   $\mathrm{Pr}_{\mathbb{W}}\{\gamma > \bar{\gamma}\} \le \varepsilon$ is equivalent to
   $\mathrm{Pr}_{\mathbb{W}}\{|y - T(x)| > \bar{\gamma}\hat{\sigma}(x)\} \le \varepsilon$.
3. **Conditioned probabilistic bound (`Algorithm 2` and `Corollary 2`)**:
   For $N \ge \frac{7.47}{\varepsilon} \ln \frac{1}{\delta}$ and $r = \lfloor \varepsilon N / 2
   \rfloor$,
   $\bar{\gamma} = \mathrm{max}^{(r)}\{|y_i - T(x_i)| / \hat{\sigma}(x_i)\}_{i=1}^N$ satisfies
   $\mathrm{Pr}_{\mathbb{W}}\{|y - T(x)| > \bar{\gamma}\hat{\sigma}(x)\} \le \varepsilon$ and
   $\mathrm{Pr}_{\mathbb{W}}\{|y - T(x)| \le \bar{\gamma}\hat{\sigma}(x)\} \ge 1 - \varepsilon$ with
   probability at least $1 - \delta$, witnessed on a non-degenerate model.
4. **Multiplicative scale invariance (`Remark 2`)**:
   Scaling $\hat{\sigma}(x)$ by $\xi > 0$ scales $\bar{\gamma}$ by $\xi^{-1}$ and leaves
   $\bar{\gamma}\hat{\sigma}(x)$ unchanged.

## Main declarations

- `conditionalErrorVariance`, `conditionalErrorStd`, `markov_sq_error_bound`,
  `markov_abs_error_bound`: conditional second moment, std, and Markov bounds (`Section 3`).
- `normalizedResidual`, `normalizedResidual_gt_iff_of_pos`,
  `prob_abs_error_gt_mul_le_of_normalizedResidual`: normalized residual and tail equivalence.
- `conditionedScalingFactor`, `conditionedProbabilisticBound`, `corollary_B`, `corollary_B_ge`,
  `corollary_B_of_le_exp`, `exists_nondegenerate_corollary_B_witness`: Algorithm 2, Corollary 2,
  and non-degenerate witness.
- `conditionedScalingFactor_const_mul_of_pos`, `conditionedProbabilisticBound_const_mul_of_pos`:
  Remark 2 multiplicative scale invariance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace Papers.arxiv_2105_14187

/-! ### Conditional Markov inequality bounds -/

section MarkovBound

/-- Conditional prediction error variance $\sigma^2(x) = \int (y - t)^2 \, dP_y$ at prediction
value `t = T(x)` under conditional response law `P_y`. -/
noncomputable def conditionalErrorVariance (P_y : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ y : ℝ, (y - t) ^ 2 ∂P_y

/-- Definitional unfolding of `conditionalErrorVariance`. -/
lemma conditionalErrorVariance_def (P_y : Measure ℝ) (t : ℝ) :
    conditionalErrorVariance P_y t = ∫ y : ℝ, (y - t) ^ 2 ∂P_y :=
  rfl

/-- Conditional prediction error standard deviation $\sigma(x) = \sqrt{\sigma^2(x)}$. -/
noncomputable def conditionalErrorStd (P_y : Measure ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (conditionalErrorVariance P_y t)

/-- Definitional unfolding of `conditionalErrorStd`. -/
lemma conditionalErrorStd_def (P_y : Measure ℝ) (t : ℝ) :
    conditionalErrorStd P_y t = Real.sqrt (conditionalErrorVariance P_y t) :=
  rfl

/-- **Conditional Markov squared-error bound**: for `0 < conditionalErrorVariance P_y t` and
`0 < ξ`, `P_y.real {y | ξ * conditionalErrorVariance P_y t ≤ (y - t) ^ 2} ≤ 1 / ξ`. -/
theorem markov_sq_error_bound {P_y : Measure ℝ}
    {t ξ : ℝ} (hξ : 0 < ξ)
    (hint : Integrable (fun y : ℝ ↦ (y - t) ^ 2) P_y)
    (hvar : 0 < conditionalErrorVariance P_y t) :
    P_y.real {y : ℝ | ξ * conditionalErrorVariance P_y t ≤ (y - t) ^ 2} ≤ 1 / ξ := by
  have hpos : 0 < ξ * conditionalErrorVariance P_y t := mul_pos hξ hvar
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun y : ℝ ↦ sq_nonneg (y - t)) hint
    (ξ * conditionalErrorVariance P_y t)
  rw [← conditionalErrorVariance_def] at hmarkov
  have hdiv :
      P_y.real {y : ℝ | ξ * conditionalErrorVariance P_y t ≤ (y - t) ^ 2} ≤
        conditionalErrorVariance P_y t / (ξ * conditionalErrorVariance P_y t) :=
    (le_div_iff₀' hpos).mpr hmarkov
  have hcancel :
      conditionalErrorVariance P_y t / (ξ * conditionalErrorVariance P_y t) = 1 / ξ := by
    field_simp [hvar.ne', hξ.ne']
  rwa [hcancel] at hdiv

/-- **Conditional Markov absolute-error bound**: for `0 < ε` and
`0 < conditionalErrorVariance P_y t`,
`P_y.real {y | conditionalErrorStd P_y t / Real.sqrt ε ≤ |y - t|} ≤ ε`. -/
theorem markov_abs_error_bound {P_y : Measure ℝ} [IsFiniteMeasure P_y]
    {t ε : ℝ} (hε0 : 0 < ε)
    (hint : Integrable (fun y : ℝ ↦ (y - t) ^ 2) P_y)
    (hvar : 0 < conditionalErrorVariance P_y t) :
    P_y.real {y : ℝ | conditionalErrorStd P_y t / Real.sqrt ε ≤ |y - t|} ≤ ε := by
  have hsub :
      {y : ℝ | conditionalErrorStd P_y t / Real.sqrt ε ≤ |y - t|} ⊆
        {y : ℝ | (1 / ε) * conditionalErrorVariance P_y t ≤ (y - t) ^ 2} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    have hnn : 0 ≤ conditionalErrorStd P_y t / Real.sqrt ε := by
      rw [conditionalErrorStd_def]; positivity
    have hsq : (conditionalErrorStd P_y t / Real.sqrt ε) ^ 2 ≤ |y - t| ^ 2 :=
      pow_le_pow_left₀ hnn hy 2
    have hsq_eq :
        (conditionalErrorStd P_y t / Real.sqrt ε) ^ 2 =
          (1 / ε) * conditionalErrorVariance P_y t := by
      rw [conditionalErrorStd_def, div_pow, Real.sq_sqrt hvar.le, Real.sq_sqrt hε0.le]; ring
    rw [hsq_eq, sq_abs] at hsq
    exact hsq
  have hmarkov := markov_sq_error_bound (P_y := P_y) (t := t) (one_div_pos.mpr hε0) hint hvar
  rw [one_div_one_div ε] at hmarkov
  exact (measureReal_mono hsub).trans hmarkov

end MarkovBound

/-! ### Normalized residual and Algorithm 2 / Corollary 2 -/

section AlgorithmB

/-- Normalized prediction residual $\gamma(x, y) = |y - T(x)| / \hat{\sigma}(x)$. -/
noncomputable def normalizedResidual {E : Type*} (T σ_hat : E → ℝ) (w : E × ℝ) : ℝ :=
  |w.2 - T w.1| / σ_hat w.1

/-- Definitional unfolding of `normalizedResidual`. -/
lemma normalizedResidual_def {E : Type*} (T σ_hat : E → ℝ) (w : E × ℝ) :
    normalizedResidual T σ_hat w = |w.2 - T w.1| / σ_hat w.1 :=
  rfl

/-- For `0 < σ_hat w.1`, `γ_bar < normalizedResidual T σ_hat w` is equivalent to
`γ_bar * σ_hat w.1 < |w.2 - T w.1|`. -/
theorem normalizedResidual_gt_iff_of_pos {E : Type*} {T σ_hat : E → ℝ} {w : E × ℝ}
    (hσ : 0 < σ_hat w.1) (γ_bar : ℝ) :
    γ_bar < normalizedResidual T σ_hat w ↔ γ_bar * σ_hat w.1 < |w.2 - T w.1| := by
  rw [normalizedResidual_def, lt_div_iff₀ hσ]

/-- Scaling implication from Section 3: if `σ_hat x > 0` everywhere, then
`P_W.real {w | γ_bar < normalizedResidual T σ_hat w} ≤ ε` implies
`P_W.real {w | γ_bar * σ_hat w.1 < |w.2 - T w.1|} ≤ ε`. -/
theorem prob_abs_error_gt_mul_le_of_normalizedResidual {E : Type*} [MeasurableSpace E]
    {P_W : Measure (E × ℝ)} {T σ_hat : E → ℝ} (hσ : ∀ x : E, 0 < σ_hat x)
    {γ_bar ε : ℝ}
    (hbound : P_W.real {w : E × ℝ | γ_bar < normalizedResidual T σ_hat w} ≤ ε) :
    P_W.real {w : E × ℝ | γ_bar * σ_hat w.1 < |w.2 - T w.1|} ≤ ε := by
  have heq :
      {w : E × ℝ | γ_bar * σ_hat w.1 < |w.2 - T w.1|} =
        {w : E × ℝ | γ_bar < normalizedResidual T σ_hat w} := by
    ext w; exact (normalizedResidual_gt_iff_of_pos (hσ w.1) γ_bar).symm
  rwa [heq]

/-- Output $\bar{\gamma} = \mathrm{max}^{(r)}\{|y_i - T(x_i)| / \hat{\sigma}(x_i)\}_{i=1}^N$ of
**Algorithm 2** (`Conditioned Probabilistic Bound on Error`). -/
noncomputable def conditionedScalingFactor {E : Type*} (T σ_hat : E → ℝ) (r N : ℕ)
    (samples : Fin N → E × ℝ) : ℝ :=
  generalizedMax r (fun i : Fin N ↦ normalizedResidual T σ_hat (samples i))

/-- Definitional unfolding of `conditionedScalingFactor`. -/
lemma conditionedScalingFactor_def {E : Type*} (T σ_hat : E → ℝ) (r N : ℕ)
    (samples : Fin N → E × ℝ) :
    conditionedScalingFactor T σ_hat r N samples =
      generalizedMax r (fun i : Fin N ↦ normalizedResidual T σ_hat (samples i)) :=
  rfl

/-- Conditioned upper bound $\bar{\gamma} \hat{\sigma}(x)$ produced by **Algorithm 2**. -/
noncomputable def conditionedProbabilisticBound {E : Type*} (T σ_hat : E → ℝ) (r N : ℕ)
    (samples : Fin N → E × ℝ) (x : E) : ℝ :=
  conditionedScalingFactor T σ_hat r N samples * σ_hat x

/-- Definitional unfolding of `conditionedProbabilisticBound`. -/
lemma conditionedProbabilisticBound_def {E : Type*} (T σ_hat : E → ℝ) (r N : ℕ)
    (samples : Fin N → E × ℝ) (x : E) :
    conditionedProbabilisticBound T σ_hat r N samples x =
      conditionedScalingFactor T σ_hat r N samples * σ_hat x :=
  rfl

/-- **Corollary 2**: given measurable `T, σ_hat : E → ℝ` with `∀ x, 0 < σ_hat x`,
probability levels `ε, δ ∈ (0, 1)`, `N ≥ sampleComplexityBound ε δ`, and `r = sampleRank ε N` with
`1 ≤ r`, for `N` i.i.d. samples `W : Fin N → Ω → E × ℝ` with law `P_W`, the output
`γ_bar ω = conditionedScalingFactor T σ_hat r N (fun i ↦ W i ω)` satisfies
`P_W.real {w | γ_bar ω * σ_hat w.1 < |w.2 - T w.1|} ≤ ε` with probability at least `1 - δ`. -/
theorem corollary_B {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W]
    {T σ_hat : E → ℝ} (hT : Measurable T) (hσ_meas : Measurable σ_hat)
    (hσ : ∀ x : E, 0 < σ_hat x)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N : ℕ} (hN : sampleComplexityBound ε δ ≤ (N : ℝ))
    (hr1 : 1 ≤ sampleRank ε N)
    {W : Fin N → Ω → E × ℝ} (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    P.real {ω : Ω | ε < P_W.real
        {w : E × ℝ |
          conditionedScalingFactor T σ_hat (sampleRank ε N) N (fun i ↦ W i ω) * σ_hat w.1 <
            |w.2 - T w.1|}} ≤ δ := by
  let γ : E × ℝ → ℝ := normalizedResidual T σ_hat
  have hγ_meas : Measurable γ :=
    (measurable_snd.sub (hT.comp measurable_fst)).norm.div (hσ_meas.comp measurable_fst)
  let μ : Measure ℝ := P_W.map γ
  have : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply_of_aemeasurable hγ_meas.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let Q : Fin N → Ω → ℝ := fun i ω ↦ γ (W i ω)
  have hQ_indep : iIndepFun Q P := hW_indep.comp (fun _ ↦ γ) (fun _ ↦ hγ_meas)
  have hQ_law : ∀ i : Fin N, HasLaw (Q i) μ P := fun i ↦
    ⟨hγ_meas.comp_aemeasurable (hW_law i).aemeasurable, by
      change Measure.map (γ ∘ W i) P = μ
      rw [← AEMeasurable.map_map_of_aemeasurable hγ_meas.aemeasurable (hW_law i).aemeasurable,
        (hW_law i).map_eq]⟩
  have hrN : sampleRank ε N ≤ N := by
    rw [sampleRank_def]; exact Nat.floor_le_of_le (by nlinarith)
  have hbin : binomialCdf (sampleRank ε N - 1) N ε ≤ δ :=
    lemma_complexity_bound_mitad_epsilon hε0 hε1 hδ0 hδ1 hN
  have hprop := property_generalizedMax (μ := μ) hε0 hε1 hr1 hrN hbin hQ_indep hQ_law
  have hevent :
      {ω : Ω | ε < P_W.real
          {w : E × ℝ |
            conditionedScalingFactor T σ_hat (sampleRank ε N) N (fun i ↦ W i ω) * σ_hat w.1 <
              |w.2 - T w.1|}} =
        {ω : Ω | ε < μ.real (Set.Ioi (generalizedMax (sampleRank ε N) fun i ↦ Q i ω))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, μ, conditionedScalingFactor_def, Q, γ]
    rw [map_measureReal_apply hγ_meas measurableSet_Ioi]
    have hset :
        {w : E × ℝ |
          generalizedMax (sampleRank ε N) (fun i ↦ normalizedResidual T σ_hat (W i ω)) *
            σ_hat w.1 < |w.2 - T w.1|} =
          normalizedResidual T σ_hat ⁻¹'
            Set.Ioi (generalizedMax (sampleRank ε N)
              fun i ↦ normalizedResidual T σ_hat (W i ω)) := by
      ext w; exact (normalizedResidual_gt_iff_of_pos (hσ w.1) _).symm
    rw [hset]
  rw [hevent]
  exact hprop

/-- Positive `1 - δ` / `1 - ε` form of **Corollary 2**: both the tail exceedance
probability `≤ ε` and the coverage probability `≥ 1 - ε` hold with confidence at least `1 - δ`. -/
theorem corollary_B_ge {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W]
    {T σ_hat : E → ℝ} (hT : Measurable T) (hσ_meas : Measurable σ_hat)
    (hσ : ∀ x : E, 0 < σ_hat x)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N : ℕ} (hN : sampleComplexityBound ε δ ≤ (N : ℝ))
    (hr1 : 1 ≤ sampleRank ε N)
    {W : Fin N → Ω → E × ℝ} (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    1 - δ ≤ P.real {ω : Ω | P_W.real
        {w : E × ℝ |
          conditionedScalingFactor T σ_hat (sampleRank ε N) N (fun i ↦ W i ω) * σ_hat w.1 <
            |w.2 - T w.1|} ≤ ε} ∧
      1 - δ ≤ P.real {ω : Ω | 1 - ε ≤ P_W.real
        {w : E × ℝ |
          |w.2 - T w.1| ≤
            conditionedScalingFactor T σ_hat (sampleRank ε N) N (fun i ↦ W i ω) * σ_hat w.1}} := by
  let γ : E × ℝ → ℝ := normalizedResidual T σ_hat
  let c : Ω → ℝ := fun ω ↦ conditionedScalingFactor T σ_hat (sampleRank ε N) N (fun i ↦ W i ω)
  have hγ_meas : Measurable γ :=
    (measurable_snd.sub (hT.comp measurable_fst)).norm.div (hσ_meas.comp measurable_fst)
  let bad : Set Ω := {ω : Ω | ε < P_W.real {w : E × ℝ | c ω * σ_hat w.1 < |w.2 - T w.1|}}
  have hbad_le : P.real bad ≤ δ :=
    corollary_B hT hσ_meas hσ hε0 hε1 hδ0 hδ1 hN hr1 hW_indep hW_law
  have hcompl_eq :
      {ω : Ω | P_W.real {w : E × ℝ | c ω * σ_hat w.1 < |w.2 - T w.1|} ≤ ε} = badᶜ := by
    ext ω; simp [bad]
  have htail_anti : Antitone (fun t : ℝ ↦ (P_W.map γ).real (Set.Ioi t)) :=
    fun _ _ h ↦ measureReal_mono (Set.Ioi_subset_Ioi h)
  have hc_ae : AEMeasurable c P :=
    ((measurable_generalizedMax N (sampleRank ε N)).comp
      (Measurable.of_eval fun i ↦ hγ_meas.comp (measurable_pi_apply i))).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hW_law i).aemeasurable)
  have hpre_eq : (fun ω : Ω ↦ (P_W.map γ).real (Set.Ioi (c ω))) ⁻¹' Set.Iic ε = badᶜ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, ← hcompl_eq, Set.mem_ofPred_eq]
    rw [map_measureReal_apply hγ_meas measurableSet_Ioi]
    have hset : γ ⁻¹' Set.Ioi (c ω) = {w : E × ℝ | c ω * σ_hat w.1 < |w.2 - T w.1|} := by
      ext w; exact normalizedResidual_gt_iff_of_pos (hσ w.1) _
    rw [hset]
  have hnull : NullMeasurableSet badᶜ P := by
    rw [← hpre_eq]
    exact (htail_anti.measurable.comp_aemeasurable hc_ae).nullMeasurable measurableSet_Iic
  have hsum_P : P.real bad + P.real badᶜ = 1 := by
    have h := congrArg ENNReal.toReal (measure_add_measure_compl₀ hnull.of_compl)
    rw [ENNReal.toReal_add (measure_ne_top P bad) (measure_ne_top P badᶜ), measure_univ,
      ENNReal.toReal_one] at h
    exact h
  have h1 : 1 - δ ≤ P.real badᶜ := by linarith
  have hcov_eq :
      {ω : Ω | 1 - ε ≤ P_W.real {w : E × ℝ | |w.2 - T w.1| ≤ c ω * σ_hat w.1}} = badᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← hcompl_eq]
    let A : Set (E × ℝ) := {w : E × ℝ | c ω * σ_hat w.1 < |w.2 - T w.1|}
    have hA_eq : A = γ ⁻¹' Set.Ioi (c ω) := by
      ext w; exact (normalizedResidual_gt_iff_of_pos (hσ w.1) _).symm
    have hAc : Aᶜ = {w : E × ℝ | |w.2 - T w.1| ≤ c ω * σ_hat w.1} := by ext w; simp [A]
    have hsum_W : P_W.real A + P_W.real Aᶜ = 1 := by
      have h := congrArg ENNReal.toReal
        (measure_add_measure_compl (μ := P_W) (hA_eq ▸ hγ_meas measurableSet_Ioi))
      rw [ENNReal.toReal_add (measure_ne_top P_W A) (measure_ne_top P_W Aᶜ), measure_univ,
        ENNReal.toReal_one] at h
      exact h
    rw [← hAc]
    change 1 - ε ≤ P_W.real Aᶜ ↔ P_W.real A ≤ ε
    constructor <;> intro h <;> linarith
  rw [hcompl_eq, hcov_eq]
  exact ⟨h1, h1⟩

/-- Unconditional-rank variant of **Corollary 2** when `δ ≤ Real.exp (-2 / 7.47)`. -/
theorem corollary_B_of_le_exp {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W]
    {T σ_hat : E → ℝ} (hT : Measurable T) (hσ_meas : Measurable σ_hat)
    (hσ : ∀ x : E, 0 < σ_hat x)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ_small : δ ≤ Real.exp (-2 / 7.47))
    {N : ℕ} (hN : sampleComplexityBound ε δ ≤ (N : ℝ))
    {W : Fin N → Ω → E × ℝ} (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    P.real {ω : Ω | ε < P_W.real
        {w : E × ℝ |
          conditionedScalingFactor T σ_hat (sampleRank ε N) N (fun i ↦ W i ω) * σ_hat w.1 <
            |w.2 - T w.1|}} ≤ δ := by
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ_small (Real.exp_lt_one_iff.mpr (by norm_num))
  have hr1 : 1 ≤ sampleRank ε N := (one_le_sampleRank_of_le_exp hε0 hε1 hδ0 hδ_small hN).1
  exact corollary_B hT hσ_meas hσ hε0 hε1 hδ0 hδ1 hN hr1 hW_indep hW_law

/-! ### Multiplicative scale invariance (`Remark 2`) -/

section ScaleInvariance

/-- **Remark 2**, part 1: scaling the positive error estimator
`σ_hat` by `ξ > 0` scales `conditionedScalingFactor` by `ξ⁻¹`. -/
theorem conditionedScalingFactor_const_mul_of_pos {E : Type*} (T σ_hat : E → ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) (r N : ℕ) (samples : Fin N → E × ℝ) :
    conditionedScalingFactor T (fun x ↦ ξ * σ_hat x) r N samples =
      ξ⁻¹ * conditionedScalingFactor T σ_hat r N samples := by
  rw [conditionedScalingFactor_def, conditionedScalingFactor_def]
  have hfun :
      (fun i : Fin N ↦ normalizedResidual T (fun x ↦ ξ * σ_hat x) (samples i)) =
        fun i : Fin N ↦ ξ⁻¹ * normalizedResidual T σ_hat (samples i) := by
    ext i; simp only [normalizedResidual_def]; field_simp [hξ.ne']
  rw [hfun]
  exact generalizedMax_const_mul_of_pos (inv_pos.mpr hξ) r _

/-- **Remark 2**, part 2: the conditioned probabilistic bound
`x ↦ conditionedProbabilisticBound T σ_hat r N samples x` is invariant under replacing
`σ_hat` by `fun x ↦ ξ * σ_hat x` for any `ξ > 0`. -/
theorem conditionedProbabilisticBound_const_mul_of_pos {E : Type*} (T σ_hat : E → ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) (r N : ℕ) (samples : Fin N → E × ℝ) (x : E) :
    conditionedProbabilisticBound T (fun z ↦ ξ * σ_hat z) r N samples x =
      conditionedProbabilisticBound T σ_hat r N samples x := by
  rw [conditionedProbabilisticBound_def, conditionedProbabilisticBound_def,
    conditionedScalingFactor_const_mul_of_pos T σ_hat hξ r N samples]
  field_simp [hξ.ne']

end ScaleInvariance

end AlgorithmB

/-! ### Non-degenerate joint-hypothesis witness for Corollary 2 -/

/-- Concrete non-degenerate joint-hypothesis witness for **Corollary 2 (`corollary_B_ge`)** using
a two-point probability measure `P_W` on `ℝ × ℝ`, the non-constant predictor `example1Predictor`,
the heteroscedastic scale estimator `x ↦ √(7x² + 3)`, and `ε = 0.05`, `δ = 10⁻⁶`, `N = 2065`. -/
theorem exists_nondegenerate_corollary_B_witness :
    ∃ (P_W : Measure (ℝ × ℝ)) (T σ_hat : ℝ → ℝ) (ε δ : ℝ) (N : ℕ),
      IsProbabilityMeasure P_W ∧ Measurable T ∧ Measurable σ_hat ∧
      (∀ x : ℝ, 0 < σ_hat x) ∧ (∃ x₁ x₂ : ℝ, σ_hat x₁ ≠ σ_hat x₂) ∧
      (∃ w₁ w₂ : ℝ × ℝ, w₁ ≠ w₂ ∧ 0 < P_W.real {w₁} ∧ 0 < P_W.real {w₂}) ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      sampleComplexityBound ε δ ≤ (N : ℝ) ∧ 1 ≤ sampleRank ε N ∧
      let P : Measure (Fin N → ℝ × ℝ) := Measure.pi fun _ : Fin N ↦ P_W
      let W : Fin N → (Fin N → ℝ × ℝ) → ℝ × ℝ := fun i ω ↦ ω i
      IsProbabilityMeasure P ∧ iIndepFun W P ∧ (∀ i : Fin N, HasLaw (W i) P_W P) ∧
      1 - δ ≤ P.real {ω : Fin N → ℝ × ℝ | P_W.real {w : ℝ × ℝ |
          conditionedScalingFactor T σ_hat (sampleRank ε N) N (fun i ↦ W i ω) * σ_hat w.1 <
            |w.2 - T w.1|} ≤ ε} ∧
      1 - δ ≤ P.real {ω : Fin N → ℝ × ℝ | 1 - ε ≤ P_W.real {w : ℝ × ℝ |
          |w.2 - T w.1| ≤
            conditionedScalingFactor T σ_hat (sampleRank ε N) N (fun i ↦ W i ω) * σ_hat w.1}} := by
  let P_W : Measure (ℝ × ℝ) :=
    (1 / 2 : ENNReal) • Measure.dirac ((0 : ℝ), (1 : ℝ)) +
      (1 / 2 : ENNReal) • Measure.dirac ((1 : ℝ), (-1 : ℝ))
  let T : ℝ → ℝ := example1Predictor
  let σ_hat : ℝ → ℝ := fun x : ℝ ↦ Real.sqrt (7 * x ^ 2 + 3)
  let ε : ℝ := 0.05
  let δ : ℝ := (10 : ℝ) ^ (-6 : ℝ)
  let N : ℕ := 2065
  have hPW : IsProbabilityMeasure P_W := ⟨by
    simp only [P_W, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hT : Measurable T := by
    change Measurable (fun x : ℝ ↦ 10 * x + 10 * Real.sin (4 * x) + 5)
    fun_prop
  have hσ_meas : Measurable σ_hat := by dsimp [σ_hat]; fun_prop
  have hσ : ∀ x : ℝ, 0 < σ_hat x := fun x ↦ Real.sqrt_pos.mpr (by positivity)
  have hσ_nonconst : ∃ x₁ x₂ : ℝ, σ_hat x₁ ≠ σ_hat x₂ := by
    refine ⟨0, 1, fun h ↦ ?_⟩
    have hsq := congrArg (fun z : ℝ ↦ z ^ 2) h
    simp only [σ_hat] at hsq
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have hne12 : ((0 : ℝ), (1 : ℝ)) ≠ ((1 : ℝ), (-1 : ℝ)) := by simp
  have hPW_nondeg : ∃ w₁ w₂ : ℝ × ℝ, w₁ ≠ w₂ ∧ 0 < P_W.real {w₁} ∧ 0 < P_W.real {w₂} := by
    refine ⟨((0 : ℝ), (1 : ℝ)), ((1 : ℝ), (-1 : ℝ)), hne12, ?_, ?_⟩
    · have h1 : P_W {((0 : ℝ), (1 : ℝ))} = 1 / 2 := by
        simp [P_W, Measure.dirac_apply' _ (measurableSet_singleton _), hne12.symm]
      rw [measureReal_def, h1]; norm_num
    · have h2 : P_W {((1 : ℝ), (-1 : ℝ))} = 1 / 2 := by
        simp [P_W, Measure.dirac_apply' _ (measurableSet_singleton _), hne12]
      rw [measureReal_def, h2]; norm_num
  have hε0 : 0 < ε := by norm_num [ε]
  have hε1 : ε < 1 := by norm_num [ε]
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by change (10 : ℝ) ^ (-6 : ℝ) < 1; norm_num
  have hN : sampleComplexityBound ε δ ≤ (N : ℝ) := example1_sample_params.1
  have hr1 : 1 ≤ sampleRank ε N := by
    have hr : sampleRank ε N = 51 := example1_sample_params.2
    omega
  let P : Measure (Fin N → ℝ × ℝ) := Measure.pi fun _ : Fin N ↦ P_W
  let W : Fin N → (Fin N → ℝ × ℝ) → ℝ × ℝ := fun i ω ↦ ω i
  have hP : IsProbabilityMeasure P := inferInstance
  have hW_indep : iIndepFun W P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hW_law : ∀ i : Fin N, HasLaw (W i) P_W P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin N ↦ P_W) i).map_eq⟩
  have hcor := corollary_B_ge hT hσ_meas hσ hε0 hε1 hδ0 hδ1 hN hr1 hW_indep hW_law
  exact ⟨P_W, T, σ_hat, ε, δ, N, hPW, hT, hσ_meas, hσ, hσ_nonconst, hPW_nondeg,
    hε0, hε1, hδ0, hδ1, hN, hr1, hP, hW_indep, hW_law, hcor.1, hcor.2⟩

end Papers.arxiv_2105_14187
