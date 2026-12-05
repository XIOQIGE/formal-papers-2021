module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rukuang Huang, "A Phase Transition
   Phenomenon for Ruin Probabilities in a Network of Agents and Objects", arXiv:2104.05041,
   https://arxiv.org/abs/2104.05041. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05041.NormalMixture
public import Papers.arxiv_2104_05041.PoissonSuperposition
public import Papers.arxiv_2104_05041.StochasticBlockModel
public import Papers.arxiv_2104_05041.UnivariateRuin

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Summative Ruin Probability Formula for Proportional Weights (Theorem 2.1)

Formalizes Theorem 2.1 (`\eqref{ruinexpression}`, `model_setting.tex`, lines 82–96), the regime
dichotomy `Ψ^Q(u) = 1 ↔ ℙ(P^Q ≥ 1) = 1` (`introduction.tex`, line 26), the zero-regime identity
`ℙ(P^Q < 1) = 0 → log Ψ^Q(u) = 0` (`explain_phase_transition.tex`, line 1), and a concrete joint
non-vacuity witness for Theorems 2.1 and 3.1 of Rukuang Huang, *A Phase Transition Phenomenon for
Ruin Probabilities in a Network of Agents and Objects* (`arXiv:2104.05041`):

1. **Conditional summative ruin probability (`cond_summativeRuinProb_eq`)**:
   Given a fixed bipartite graph realisation `G`, when `0 < r^Q` and `0 < ∑_{i ∈ Q} u^{(i)}`,
   the conditional ruin probability equals `1` if `P^Q(G) ≥ 1`, and
   `P^Q(G) * exp(-((1 - P^Q(G)) / r^Q) ∑_{i ∈ Q} u^{(i)})` if `P^Q(G) < 1`.
2. **Theorem 2.1 (`summativeRuinProb_eq`, `summativeRuinProb_eq_cond`, `\eqref{ruinexpression}`)**:
   Integrating over the stochastic block model network law yields both the set-integral form
   `Ψ^Q(u) = ∫_{P^Q < 1} P^Q exp(-((1 - P^Q) / r^Q) ∑_{i ∈ Q} u^{(i)}) dℙ + ℙ(P^Q ≥ 1)` and the
   conditional-expectation form
   `Ψ^Q(u) = ℙ(P^Q < 1) 𝔼[P^Q exp(-((1 - P^Q) / r^Q) ∑_{i ∈ Q} u^{(i)}) | P^Q < 1] + ℙ(P^Q ≥ 1)`.
3. **Regime dichotomy & zero-regime corollary (`summativeRuinProb_lt_one_of_prob_lt_one_pos`,
   `summativeRuinProb_eq_one_iff`, `log_summativeRuinProb_eq_zero_of_prob_lt_one_eq_zero`)**:
   `Ψ^Q(u) < 1` whenever `ℙ(P^Q < 1) > 0`, `Ψ^Q(u) = 1 ↔ ℙ(P^Q ≥ 1) = 1`, and
   `ℙ(P^Q < 1) = 0 → log Ψ^Q(u) = 0`.
4. **Joint non-vacuity (`joint_main_theorems_nonvacuous`)**:
   Concrete heterogeneous `K = 2, L = 2, q = 2, d = 2` SBM witness simultaneously satisfying all
   hypotheses of Theorems 2.1 and 3.1.

## Main declarations

* `Papers.arxiv_2104_05041.cond_summativeRuinProb_eq`: conditional summative ruin probability
  given the network realisation `G`.
* `Papers.arxiv_2104_05041.summativeRuinProb_eq`,
  `Papers.arxiv_2104_05041.summativeRuinProb_eq_cond`: Theorem 2.1 (`\eqref{ruinexpression}`)
  in set-integral and conditional-expectation forms.
* `Papers.arxiv_2104_05041.summativeRuinProb_lt_one_of_prob_lt_one_pos`,
  `Papers.arxiv_2104_05041.summativeRuinProb_eq_one_iff`: strict `< 1` regime and `= 1`
  characterization (`introduction.tex`, line 26).
* `Papers.arxiv_2104_05041.log_summativeRuinProb_eq_zero_of_prob_lt_one_eq_zero`:
  `ℙ(P^Q < 1) = 0 → log Ψ^Q(u) = 0`.
* `Papers.arxiv_2104_05041.joint_main_theorems_nonvacuous`: joint non-vacuity witness for
  Theorems 2.1 and 3.1.

## Source correspondence

* `model_setting.tex`: Theorem 2.1 (`\eqref{ruinexpression}`,
  `\eqref{ruinparameter}`, lines 82–96).
* `introduction.tex`: `Ψ^Q(u) = 1 ↔ ℙ(P^Q ≥ 1) = 1` (line 26).
* `explain_phase_transition.tex`: `ℙ(P^Q < 1) = 0 → log Ψ^Q(u) = 0`
  (line 1).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2104_05041

private lemma ae_pos_and_epoch_atTop_stepMeasure {lam : ℝ} (hlam : 0 < lam)
    (μU : Measure ℝ) [IsProbabilityMeasure μU] :
    ∀ᵐ z ∂stepMeasure lam μU,
      (∀ k : ℕ, 0 < (z k).1) ∧ Tendsto (seqEpoch z) atTop atTop := by
  have _ := isProbabilityMeasure_stepMeasure hlam μU
  have hae_pair := ae_validPair_stepMeasure hlam hlam μU
  rw [ae_iff] at hae_pair ⊢
  have hsub : {s : ℕ → ℝ × ℝ | ¬((∀ k : ℕ, 0 < (s k).1) ∧
      Tendsto (seqEpoch s) atTop atTop)} ×ˢ Set.univ ⊆
      {st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ) | ¬ValidPair st} :=
    fun _ hst hv ↦ hst.1 ⟨hv.1, hv.2.2.1⟩
  have hprod_zero := measure_mono_null hsub hae_pair
  rwa [Measure.prod_prod, measure_univ, mul_one] at hprod_zero

private lemma weakRuin_iff_exists_stepWalk {c u : ℝ} (hc : 0 < c) {z : ℕ → ℝ × ℝ}
    (hpos : ∀ k : ℕ, 0 < (z k).1) (hinf : Tendsto (seqEpoch z) atTop atTop) :
    (∃ t : ℝ, 0 ≤ t ∧ u ≤ stepCompoundSum z t - c * t) ↔
      (∃ n : ℕ, u ≤ stepWalk c z n) := by
  have hstrict : StrictMono (stepEpoch z) := strictMono_nat_of_lt_succ fun n ↦ by
    simp only [stepEpoch_def, Finset.sum_range_succ, lt_add_iff_pos_right]
    exact hpos n
  have hwalk_eq : ∀ n : ℕ,
      stepWalk c z n = (∑ k ∈ Finset.range n, (z k).2) - c * stepEpoch z n := fun n ↦ by
    simp only [stepWalk_def, stepEpoch_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  constructor
  · rintro ⟨t, ht, hle⟩
    have hSne : {n : ℕ | stepEpoch z n ≤ t}.Nonempty := ⟨0, by simp [stepEpoch_def, ht]⟩
    have hSbdd : BddAbove {n : ℕ | stepEpoch z n ≤ t} := bddAbove_seqEpoch_le hinf t
    refine ⟨stepCount z t, ?_⟩
    rw [hwalk_eq]
    have hct : c * stepEpoch z (stepCount z t) ≤ c * t :=
      mul_le_mul_of_nonneg_left (Set.mem_ofPred_eq.mp (Nat.sSup_mem hSne hSbdd)) hc.le
    rw [stepCompoundSum_def] at hle
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨stepEpoch z n, Finset.sum_nonneg fun m _ ↦ (hpos m).le, ?_⟩
    have hcnt : stepCount z (stepEpoch z n) = n :=
      le_antisymm
        (csSup_le ⟨n, Set.mem_ofPred_eq.mpr le_rfl⟩ fun _ hm ↦
          hstrict.le_iff_le.mp (Set.mem_ofPred_eq.mp hm))
        (le_csSup ⟨n, fun _ hm ↦ hstrict.le_iff_le.mp (Set.mem_ofPred_eq.mp hm)⟩
          (Set.mem_ofPred_eq.mpr le_rfl))
    rw [stepCompoundSum_def, hcnt, ← hwalk_eq n]
    exact hn

/-- Conditional summative ruin probability given a fixed bipartite graph realisation `G`:
when `0 < r^Q` and `0 < ∑_{i ∈ Q} u^{(i)}`, it equals `1` if `P^Q(G) ≥ 1`, and
`P^Q(G) * exp(-((1 - P^Q(G)) / r^Q) ∑_{i ∈ Q} u^{(i)})` if `P^Q(G) < 1`. -/
theorem cond_summativeRuinProb_eq (params : RiskParams) {rQ : ℝ} (hrQ : 0 < rQ)
    (Q : Finset (Fin params.q)) (G : Fin params.q → Fin params.d → Bool)
    {u : Fin params.q → ℝ} (hu : 0 < ∑ i ∈ Q, u i) :
    (riskProcessMeasure params).real
      {ω : RiskOmega params.d |
        ∃ t : ℝ, 0 ≤ t ∧ 0 ≤ ∑ i ∈ Q, (agentPortfolioProcess params rQ Q G ω i t - u i)} =
      if networkPKParam params Q G < 1 then
        networkPKParam params Q G *
          Real.exp (-((1 - networkPKParam params Q G) / rQ) * ∑ i ∈ Q, u i)
      else 1 := by
  have _ : IsProbabilityMeasure (expMeasure rQ⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hrQ)
  let S : Finset (Fin params.d) := Finset.univ.filter fun j : Fin params.d ↦ ∃ i ∈ Q, G i j = true
  have hsum_port : ∀ (ω : RiskOmega params.d) (t : ℝ),
      ∑ i ∈ Q, (agentPortfolioProcess params rQ Q G ω i t - u i) =
        (∑ j ∈ S, seqCompoundSum (scaledObjectSeq params rQ ω j) t) -
          (rQ * ∑ j : Fin params.d, groupEdgeInd Q G j * params.c j / params.mu j) * t -
          ∑ i ∈ Q, u i := by
    intro ω t
    rw [Finset.sum_sub_distrib]
    congr 1
    simp only [agentPortfolioProcess_def]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_group_weightedAdj_eq]
    have hrewrite :
        (∑ j : Fin params.d,
          (groupEdgeInd Q G j * rQ / params.mu j) * objectRiskProcess params ω j t) =
        ∑ j : Fin params.d,
          if ∃ i ∈ Q, G i j = true then
            seqCompoundSum (scaledObjectSeq params rQ ω j) t -
              (rQ * (groupEdgeInd Q G j * params.c j / params.mu j)) * t
          else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : ∃ i ∈ Q, G i j = true
      · have h1 : groupEdgeInd Q G j = 1 := (groupEdgeInd_eq_one_iff Q G j).mpr hj
        simp only [hj, ↓reduceIte, h1, one_mul, objectRiskProcess_def, seqCompoundSum_def,
          seqCount_def, seqEpoch_def, objectPoissonCount_def, objectArrivalEpoch_def,
          scaledObjectSeq_def, mul_sub, Finset.mul_sum]
        congr 1
        · rw [← Finset.Ico_add_one_right_eq_Icc,
            ← Finset.sum_Ico_add' (fun i ↦ (rQ / params.mu j) * (ω j (i - 1)).2) 0 _ 1]
          simp
        · ring
      · have h0 : groupEdgeInd Q G j = 0 := by
          rw [groupEdgeInd_eq_zero_iff]; push Not at hj
          exact fun i hi ↦ Bool.eq_false_iff.mpr (hj i hi)
        simp [hj, h0]
    rw [hrewrite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : ∃ i ∈ Q, G i j = true
    · have h1 : groupEdgeInd Q G j = 1 := (groupEdgeInd_eq_one_iff Q G j).mpr hj
      simp [hj, h1]
    · have h0 : groupEdgeInd Q G j = 0 := by
        rw [groupEdgeInd_eq_zero_iff]; push Not at hj
        exact fun i hi ↦ Bool.eq_false_iff.mpr (hj i hi)
      simp [hj, h0]
  by_cases hS : S.Nonempty
  · obtain ⟨mergeS, hmergeS_meas, _, hmergeS_law, hmergeS_ae⟩ := exists_finset_merge params hrQ S hS
    let lamS : ℝ := (S.card : ℝ) * params.lam
    let cS : ℝ := rQ * ∑ j : Fin params.d, groupEdgeInd Q G j * params.c j / params.mu j
    have hlamS : 0 < lamS := mul_pos (Nat.cast_pos.mpr hS.card_pos) params.hlam
    have hrQ_inv : 0 < rQ⁻¹ := inv_pos.mpr hrQ
    have hScard_eq : (S.card : ℝ) = ∑ j : Fin params.d, groupEdgeInd Q G j := by
      simp [S, groupEdgeInd_def, Finset.sum_boole]
    have hcS : 0 < cS := by
      obtain ⟨j₀, hj₀⟩ := hS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
      have h1 : groupEdgeInd Q G j₀ = 1 := (groupEdgeInd_eq_one_iff Q G j₀).mpr hj₀
      refine mul_pos hrQ ?_
      calc (0 : ℝ) < groupEdgeInd Q G j₀ * params.c j₀ / params.mu j₀ := by
            rw [h1, one_mul]; exact div_pos (params.hc j₀) (params.hmu j₀)
        _ ≤ ∑ j : Fin params.d, groupEdgeInd Q G j * params.c j / params.mu j :=
            Finset.single_le_sum (fun j _ ↦ div_nonneg
              (mul_nonneg (groupEdgeInd_nonneg Q G j) (params.hc j).le) (params.hmu j).le)
              (Finset.mem_univ j₀)
    have hload_eq : lamS / (rQ⁻¹ * cS) = networkPKParam params Q G := by
      dsimp only [lamS, cS]
      rw [hScard_eq, networkPKParam_def]
      field_simp [hrQ.ne']
    let Φ : RiskOmega params.d → ℕ → ℝ × ℝ := fun ω ↦ mergeS (scaledObjectSeq params rQ ω)
    have hΦ_meas : Measurable Φ :=
      hmergeS_meas.comp (measurable_pi_iff.mpr (measurable_scaledObjectSeq params rQ))
    have hΦ_law : (riskProcessMeasure params).map Φ = stepMeasure lamS (expMeasure rQ⁻¹) :=
      hmergeS_law
    let E_step : Set (ℕ → ℝ × ℝ) :=
      {z : ℕ → ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ ∑ i ∈ Q, u i ≤ stepCompoundSum z t - cS * t}
    let E_walk : Set (ℕ → ℝ × ℝ) :=
      {z : ℕ → ℝ × ℝ | ∃ n : ℕ, ∑ i ∈ Q, u i ≤ stepWalk cS z n}
    have hE_walk_meas : MeasurableSet E_walk := by
      rw [show E_walk = ⋃ n : ℕ, {z : ℕ → ℝ × ℝ | ∑ i ∈ Q, u i ≤ stepWalk cS z n} by
        ext z; simp [E_walk]]
      refine MeasurableSet.iUnion fun n ↦ measurableSet_le measurable_const ?_
      exact Finset.measurable_sum _ fun k _ ↦
        (measurable_pi_apply k).snd.sub ((measurable_pi_apply k).fst.const_mul cS)
    have hstep_ae : E_step =ᵐ[stepMeasure lamS (expMeasure rQ⁻¹)] E_walk := by
      filter_upwards [ae_pos_and_epoch_atTop_stepMeasure hlamS (expMeasure rQ⁻¹)] with z h
      exact weakRuin_iff_exists_stepWalk hcS h.1 h.2
    have hpre_ae : Φ ⁻¹' E_step =ᵐ[riskProcessMeasure params] Φ ⁻¹' E_walk := by
      have h : ∀ᵐ z ∂(riskProcessMeasure params).map Φ, z ∈ E_step ↔ z ∈ E_walk :=
        hΦ_law.symm ▸ hstep_ae
      exact ae_of_ae_map hΦ_meas.aemeasurable h
    have hev_ae :
        {ω : RiskOmega params.d |
          ∃ t : ℝ, 0 ≤ t ∧ 0 ≤ ∑ i ∈ Q, (agentPortfolioProcess params rQ Q G ω i t - u i)}
          =ᵐ[riskProcessMeasure params] Φ ⁻¹' E_step := by
      filter_upwards [hmergeS_ae] with ω hsum
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_step]
      simp_rw [hsum_port, hsum]
      have hcs_eq : ∀ t, seqCompoundSum (Φ ω) t = stepCompoundSum (Φ ω) t := fun t ↦ by
        simp only [seqCompoundSum_def, stepCompoundSum_def, seqCount_def, stepCount_def,
          seqEpoch_def, stepEpoch_def]
      constructor <;> rintro ⟨t, ht, hle⟩ <;> refine ⟨t, ht, ?_⟩ <;>
        dsimp only [cS, Φ] at * <;> rw [← hcs_eq t] at * <;> linarith
    have hprob_eq : (riskProcessMeasure params).real
        {ω : RiskOmega params.d |
          ∃ t : ℝ, 0 ≤ t ∧ 0 ≤ ∑ i ∈ Q, (agentPortfolioProcess params rQ Q G ω i t - u i)} =
        (Measure.infinitePi fun _ : ℕ ↦ (expMeasure lamS).prod (expMeasure rQ⁻¹)).real E_step := by
      rw [measureReal_congr (hev_ae.trans hpre_ae), measureReal_def,
        ← Measure.map_apply hΦ_meas hE_walk_meas, hΦ_law, ← measureReal_def,
        measureReal_congr hstep_ae.symm, stepMeasure_def]
    rw [hprob_eq]
    by_cases hlt : networkPKParam params Q G < 1
    · simp only [hlt, ↓reduceIte]
      have h_lam_lt : lamS < rQ⁻¹ * cS :=
        (div_lt_one (mul_pos hrQ_inv hcS)).mp (hload_eq.trans_lt hlt)
      rw [expStep_weakRuinProb_eq_of_lt hlamS hrQ_inv hcS h_lam_lt hu, hload_eq]
      congr 2
      ring
    · simp only [hlt, ↓reduceIte]
      have h_ge : rQ⁻¹ * cS ≤ lamS :=
        (one_le_div (mul_pos hrQ_inv hcS)).mp (hload_eq ▸ not_lt.mp hlt)
      exact expStep_weakRuinProb_eq_one_of_le hlamS hrQ_inv hcS h_ge hu.le
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hall_zero : ∀ j : Fin params.d, groupEdgeInd Q G j = 0 := by
      intro j
      rw [groupEdgeInd_eq_zero_iff]
      intro i hi
      by_contra hG
      have htrue : G i j = true := Bool.not_eq_false _ |>.mp hG
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hi, htrue⟩
      rw [hS] at hjS
      exact Finset.notMem_empty j hjS
    have hpk0 : networkPKParam params Q G = 0 := by simp [networkPKParam_def, hall_zero]
    have hpk_lt : networkPKParam params Q G < 1 := by linarith
    simp only [hpk_lt, ↓reduceIte]; rw [hpk0, zero_mul]
    have hemp : {ω : RiskOmega params.d |
        ∃ t : ℝ, 0 ≤ t ∧ 0 ≤ ∑ i ∈ Q, (agentPortfolioProcess params rQ Q G ω i t - u i)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t _
      rw [hsum_port, hS]
      simp [hall_zero]
      linarith
    rw [hemp, measureReal_empty]

/-- **Theorem 2.1 (`\eqref{ruinexpression}`)** (`model_setting.tex`, lines 82–96):
under proportional weights with `0 < r^Q` and `0 < ∑_{i ∈ Q} u^{(i)}`,
`Ψ^Q(u) = ∫_{P^Q < 1} P^Q exp(-((1 - P^Q) / r^Q) ∑_{i ∈ Q} u^{(i)}) dℙ + ℙ(P^Q ≥ 1)`. -/
theorem summativeRuinProb_eq (params : RiskParams) {rQ : ℝ} (hrQ : 0 < rQ)
    (Q : Finset (Fin params.q)) {u : Fin params.q → ℝ} (hu : 0 < ∑ i ∈ Q, u i) :
    summativeRuinProb params rQ Q u =
      (∫ ω in {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1},
        networkPKParam params Q ω.2.2 *
          Real.exp (-((1 - networkPKParam params Q ω.2.2) / rQ) * ∑ i ∈ Q, u i)
        ∂sbmJointMeasure params) +
      (sbmJointMeasure params).real {ω : SBMOmega params | 1 ≤ networkPKParam params Q ω.2.2} := by
  let E : Set (JointOmega params) := summativeRuinEvent params rQ Q u
  have hmeas_epoch : ∀ (j : Fin params.d) (k : ℕ),
      Measurable fun ω₂ : RiskOmega params.d ↦ objectArrivalEpoch ω₂ j k := fun j k ↦
    Finset.measurable_sum _ fun m _ ↦ ((measurable_pi_apply m).comp (measurable_pi_apply j)).fst
  have hmeas_count_at : ∀ (j : Fin params.d) {τ : RiskOmega params.d → ℝ},
      Measurable τ → Measurable fun ω₂ : RiskOmega params.d ↦ objectPoissonCount ω₂ j (τ ω₂) := by
    intro j τ hτ
    refine measurable_to_countable' fun n ↦ ?_
    suffices hge : ∀ m : ℕ,
        MeasurableSet {ω₂ : RiskOmega params.d | m ≤ objectPoissonCount ω₂ j (τ ω₂)} by
      have heq : {ω₂ : RiskOmega params.d | objectPoissonCount ω₂ j (τ ω₂) = n} =
          {ω₂ | n ≤ objectPoissonCount ω₂ j (τ ω₂)} \
            {ω₂ | n + 1 ≤ objectPoissonCount ω₂ j (τ ω₂)} := by
        ext ω₂; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
      change MeasurableSet {ω₂ : RiskOmega params.d | objectPoissonCount ω₂ j (τ ω₂) = n}
      rw [heq]; exact (hge n).diff (hge (n + 1))
    intro m
    cases m with
    | zero => simp
    | succ m' =>
        have hset : {ω₂ : RiskOmega params.d | m' + 1 ≤ objectPoissonCount ω₂ j (τ ω₂)} =
            (⋃ M : ℕ, ⋂ (k : ℕ) (_ : M ≤ k),
              {ω₂ : RiskOmega params.d | τ ω₂ < objectArrivalEpoch ω₂ j k}) ∩
            (⋃ r : ℕ, ⋃ (_ : m' + 1 ≤ r),
              {ω₂ : RiskOmega params.d | objectArrivalEpoch ω₂ j r ≤ τ ω₂}) := by
          ext ω₂
          simp only [objectPoissonCount_def, Set.mem_ofPred_eq, Set.mem_inter_iff,
            Set.mem_iUnion, Set.mem_iInter]
          constructor
          · intro hle
            have hbdd : BddAbove {k : ℕ | objectArrivalEpoch ω₂ j k ≤ τ ω₂} := by
              by_contra hnot
              rw [Nat.sSup_of_not_bddAbove hnot] at hle
              omega
            have hne : {k : ℕ | objectArrivalEpoch ω₂ j k ≤ τ ω₂}.Nonempty := by
              by_contra hemp
              have hemp' := Set.not_nonempty_iff_eq_empty.mp hemp
              simp [hemp'] at hle
            rcases hbdd with ⟨M, hM⟩
            refine ⟨⟨M + 1, fun k hk ↦ ?_⟩,
              sSup {k : ℕ | objectArrivalEpoch ω₂ j k ≤ τ ω₂}, hle, Nat.sSup_mem hne ⟨M, hM⟩⟩
            by_contra! hle_k
            have := hM hle_k
            omega
          · rintro ⟨⟨M, hM⟩, r, hr_ge, hr_mem⟩
            have hbdd : BddAbove {k : ℕ | objectArrivalEpoch ω₂ j k ≤ τ ω₂} := by
              refine ⟨M, fun k hk ↦ ?_⟩
              by_contra! hgt
              exact not_lt_of_ge hk (hM k hgt.le)
            exact hr_ge.trans (le_csSup hbdd hr_mem)
        rw [hset]
        refine (MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun k ↦
          MeasurableSet.iInter fun _ ↦ measurableSet_lt hτ (hmeas_epoch j k)).inter
          (MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦
            measurableSet_le (hmeas_epoch j r) hτ)
  have hmeas_port_at : ∀ (G : Fin params.q → Fin params.d → Bool) {τ : RiskOmega params.d → ℝ},
      Measurable τ → Measurable fun ω₂ : RiskOmega params.d ↦
        ∑ i ∈ Q, (agentPortfolioProcess params rQ Q G ω₂ i (τ ω₂) - u i) := by
    intro G τ hτ
    refine Finset.measurable_sum Q fun i _ ↦ Measurable.sub ?_ measurable_const
    refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.const_mul ?_ _
    refine Measurable.sub ?_ (measurable_const.mul hτ)
    refine measurable_of_Ioi fun a ↦ ?_
    have heq : (fun ω₂ : RiskOmega params.d ↦
        ∑ k ∈ Finset.Icc 1 (objectPoissonCount ω₂ j (τ ω₂)), (ω₂ j (k - 1)).2) ⁻¹' Set.Ioi a =
        ⋃ n : ℕ, ({ω₂ : RiskOmega params.d | objectPoissonCount ω₂ j (τ ω₂) = n} ∩
          {ω₂ : RiskOmega params.d | a < ∑ k ∈ Finset.Icc 1 n, (ω₂ j (k - 1)).2}) := by
      ext ω₂
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨objectPoissonCount ω₂ j (τ ω₂), rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩
    rw [heq]
    refine MeasurableSet.iUnion fun n ↦
      (hmeas_count_at j hτ (measurableSet_singleton n)).inter
        (measurableSet_lt measurable_const
          (Finset.measurable_sum _ fun k _ ↦
            ((measurable_pi_apply (k - 1)).comp (measurable_pi_apply j)).snd))
  let V : Set (RiskOmega params.d) :=
    {ω₂ : RiskOmega params.d | ∀ j : Fin params.d,
      (∀ k : ℕ, 0 < (ω₂ j k).1) ∧ Tendsto (objectArrivalEpoch ω₂ j) atTop atTop}
  have hV_ae : ∀ᵐ ω₂ ∂riskProcessMeasure params, ω₂ ∈ V := by
    dsimp only [V, Set.mem_ofPred_eq]
    rw [ae_all_iff]
    intro j
    have : IsProbabilityMeasure (expMeasure rQ⁻¹) :=
      isProbabilityMeasure_expMeasure (inv_pos.mpr hrQ)
    have hae_step := ae_pos_and_epoch_atTop_stepMeasure params.hlam (expMeasure rQ⁻¹)
    rw [← map_scaledObjectSeq_eq params hrQ j] at hae_step
    exact ae_of_ae_map (measurable_scaledObjectSeq params rQ j).aemeasurable hae_step
  let timeOf : Option (Fin params.d × ℕ) → RiskOmega params.d → ℝ
    | none, _ => 0
    | some (j, k), ω₂ => objectArrivalEpoch ω₂ j k
  have hmeas_timeOf : ∀ p : Option (Fin params.d × ℕ), Measurable (timeOf p)
    | none => measurable_const
    | some (j, k) => hmeas_epoch j k
  let approxSlice (ω₁ : SBMOmega params) : Set (RiskOmega params.d) :=
    ⋃ p : Option (Fin params.d × ℕ),
      {ω₂ : RiskOmega params.d |
        0 ≤ timeOf p ω₂ ∧
        0 ≤ ∑ i ∈ Q, (agentPortfolioProcess params rQ Q ω₁.2.2 ω₂ i (timeOf p ω₂) - u i)}
  have happrox_meas : ∀ ω₁ : SBMOmega params, MeasurableSet (approxSlice ω₁) := fun ω₁ ↦
    MeasurableSet.iUnion fun p ↦
      (measurableSet_le measurable_const (hmeas_timeOf p)).inter
        (measurableSet_le measurable_const (hmeas_port_at ω₁.2.2 (hmeas_timeOf p)))
  have hslice_ae : ∀ ω₁ : SBMOmega params,
      Prod.mk ω₁ ⁻¹' E =ᵐ[riskProcessMeasure params] approxSlice ω₁ := by
    intro ω₁
    filter_upwards [hV_ae] with ω₂ hV
    simp only [E, summativeRuinEvent_def, Set.mem_preimage, Set.mem_ofPred_eq,
      approxSlice, Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht, hle⟩
      let cand : Finset (Option (Fin params.d × ℕ)) :=
        insert none ((Finset.univ.biUnion fun j : Fin params.d ↦
          (Finset.range (objectPoissonCount ω₂ j t + 1)).image fun k ↦ some (j, k)).filter
            fun p ↦ timeOf p ω₂ ≤ t)
      have hcand_ne : cand.Nonempty := ⟨none, Finset.mem_insert_self _ _⟩
      obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := Finset.exists_max_image cand (fun p ↦ timeOf p ω₂) hcand_ne
      have hp₀_nonneg : 0 ≤ timeOf p₀ ω₂ := by
        have h0 := hp₀_max none (Finset.mem_insert_self _ _)
        simpa [timeOf] using h0
      have hp₀_le_t : timeOf p₀ ω₂ ≤ t := by
        rcases Finset.mem_insert.mp hp₀_mem with rfl | hp₀_f
        · exact ht
        · exact (Finset.mem_filter.mp hp₀_f).2
      have hcount_eq : ∀ j : Fin params.d,
          objectPoissonCount ω₂ j (timeOf p₀ ω₂) = objectPoissonCount ω₂ j t := by
        intro j
        have hset_eq : {k : ℕ | objectArrivalEpoch ω₂ j k ≤ timeOf p₀ ω₂} =
            {k : ℕ | objectArrivalEpoch ω₂ j k ≤ t} := by
          ext k
          simp only [Set.mem_ofPred_eq]
          refine ⟨fun h ↦ h.trans hp₀_le_t, fun hk ↦ ?_⟩
          have hbdd : BddAbove {m : ℕ | objectArrivalEpoch ω₂ j m ≤ t} :=
            bddAbove_seqEpoch_le (hV j).2 t
          have hk_le : k ≤ objectPoissonCount ω₂ j t := le_csSup hbdd hk
          have hsome_mem : some (j, k) ∈ cand := Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
              Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩⟩, hk⟩)
          exact hp₀_max (some (j, k)) hsome_mem
        simp only [objectPoissonCount_def, hset_eq]
      refine ⟨p₀, hp₀_nonneg, hle.trans ?_⟩
      refine Finset.sum_le_sum fun i _ ↦ sub_le_sub_right ?_ _
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
      · simp only [objectRiskProcess_def, hcount_eq j]
        refine sub_le_sub_left ?_ _
        exact mul_le_mul_of_nonneg_left hp₀_le_t (params.hc j).le
      · refine mul_nonneg (edgeInd_nonneg _ _ _) ?_
        rw [propWeight_def]
        exact div_nonneg (mul_nonneg (groupEdgeInd_nonneg _ _ _) hrQ.le)
          (mul_nonneg (Finset.sum_nonneg fun k _ ↦ edgeInd_nonneg _ _ _) (params.hmu j).le)
    · rintro ⟨p, hp_nonneg, hle⟩
      exact ⟨timeOf p ω₂, hp_nonneg, hle⟩
  let E_approx : Set (JointOmega params) :=
    ⋃ ω₁ : SBMOmega params, ({ω₁} ×ˢ approxSlice ω₁)
  have hE_approx_meas : MeasurableSet E_approx :=
    MeasurableSet.iUnion fun ω₁ ↦ MeasurableSet.of_discrete.prod (happrox_meas ω₁)
  have hE_ae_approx : E =ᵐ[jointMeasure params] E_approx := by
    have hunion_E : E = ⋃ ω₁ : SBMOmega params, ({ω₁} ×ˢ (Prod.mk ω₁ ⁻¹' E)) := by
      ext ⟨ω₁, ω₂⟩; simp
    rw [hunion_E]
    refine EventuallyEqSet.countable_iUnion fun ω₁ ↦ ?_
    have hdiff_sub : symmDiff ({ω₁} ×ˢ (Prod.mk ω₁ ⁻¹' E)) ({ω₁} ×ˢ approxSlice ω₁) ⊆
        Set.univ ×ˢ symmDiff (Prod.mk ω₁ ⁻¹' E) (approxSlice ω₁) := by
      rintro ⟨x, y⟩ (⟨⟨_, hy1⟩, hnot⟩ | ⟨⟨rfl, hy2⟩, hnot⟩)
      · exact ⟨trivial, Or.inl ⟨hy1, fun hy2 ↦ hnot ⟨‹x = ω₁›, hy2⟩⟩⟩
      · exact ⟨trivial, Or.inr ⟨hy2, fun hy1 ↦ hnot ⟨rfl, hy1⟩⟩⟩
    have hnull_box : (jointMeasure params)
        (Set.univ ×ˢ symmDiff (Prod.mk ω₁ ⁻¹' E) (approxSlice ω₁)) = 0 := by
      rw [jointMeasure_def, Measure.prod_prod, Set.symmDiff_def,
        measure_union_null (ae_eq_set.mp (hslice_ae ω₁)).1 (ae_eq_set.mp (hslice_ae ω₁)).2,
        mul_zero]
    rw [ae_eq_set]
    exact ⟨measure_mono_null (Set.subset_union_left.trans hdiff_sub) hnull_box,
      measure_mono_null (Set.subset_union_right.trans hdiff_sub) hnull_box⟩
  have hE_prob : summativeRuinProb params rQ Q u =
      ∑ ω₁ : SBMOmega params,
        (sbmJointMeasure params).real {ω₁} *
          (riskProcessMeasure params).real (Prod.mk ω₁ ⁻¹' E) := by
    rw [summativeRuinProb_def, measureReal_def, measure_congr hE_ae_approx,
      measure_iUnion (fun a b hab ↦ Set.disjoint_left.mpr fun p hp1 hp2 ↦
        hab ((Set.mem_singleton_iff.mp (Set.mem_prod.mp hp1).1).symm.trans
          (Set.mem_singleton_iff.mp (Set.mem_prod.mp hp2).1)))
        (fun ω₁ ↦ MeasurableSet.of_discrete.prod (happrox_meas ω₁)),
      ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), tsum_fintype]
    refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
    rw [jointMeasure_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, measureReal_congr (hslice_ae ω₁)]
  rw [hE_prob]
  have hcond_eval : ∀ ω₁ : SBMOmega params,
      (riskProcessMeasure params).real (Prod.mk ω₁ ⁻¹' E) =
        if networkPKParam params Q ω₁.2.2 < 1 then
          networkPKParam params Q ω₁.2.2 *
            Real.exp (-((1 - networkPKParam params Q ω₁.2.2) / rQ) * ∑ i ∈ Q, u i)
        else 1 := fun ω₁ ↦ cond_summativeRuinProb_eq params hrQ Q ω₁.2.2 hu
  simp_rw [hcond_eval]
  have hint_lt : (∫ ω : SBMOmega params in {ω | networkPKParam params Q ω.2.2 < 1},
      networkPKParam params Q ω.2.2 *
        Real.exp (-((1 - networkPKParam params Q ω.2.2) / rQ) * ∑ i ∈ Q, u i)
      ∂sbmJointMeasure params) =
      ∑ ω₁ ∈ Finset.univ.filter (fun ω : SBMOmega params ↦ networkPKParam params Q ω.2.2 < 1),
        (sbmJointMeasure params).real {ω₁} *
          (networkPKParam params Q ω₁.2.2 *
            Real.exp (-((1 - networkPKParam params Q ω₁.2.2) / rQ) * ∑ i ∈ Q, u i)) := by
    rw [← integral_indicator MeasurableSet.of_discrete, integral_fintype]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, smul_eq_mul, mul_ite, mul_zero]
      rw [← Finset.sum_filter]
    · exact Integrable.of_finite
  have hprob_ge : (sbmJointMeasure params).real
      {ω : SBMOmega params | 1 ≤ networkPKParam params Q ω.2.2} =
      ∑ ω₁ ∈ Finset.univ.filter (fun ω : SBMOmega params ↦ 1 ≤ networkPKParam params Q ω.2.2),
        (sbmJointMeasure params).real {ω₁} := by
    rw [← integral_indicator_one MeasurableSet.of_discrete, integral_fintype]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [← Finset.sum_filter]
    · exact Integrable.of_finite
  rw [hint_lt, hprob_ge]
  have hsplit : (∑ ω₁ : SBMOmega params,
      (sbmJointMeasure params).real {ω₁} *
        if networkPKParam params Q ω₁.2.2 < 1 then
          networkPKParam params Q ω₁.2.2 *
            Real.exp (-((1 - networkPKParam params Q ω₁.2.2) / rQ) * ∑ i ∈ Q, u i)
        else 1) =
      (∑ ω₁ ∈ Finset.univ.filter (fun ω : SBMOmega params ↦ networkPKParam params Q ω.2.2 < 1),
        (sbmJointMeasure params).real {ω₁} *
          (networkPKParam params Q ω₁.2.2 *
            Real.exp (-((1 - networkPKParam params Q ω₁.2.2) / rQ) * ∑ i ∈ Q, u i))) +
      (∑ ω₁ ∈ Finset.univ.filter (fun ω : SBMOmega params ↦ 1 ≤ networkPKParam params Q ω.2.2),
        (sbmJointMeasure params).real {ω₁}) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun ω : SBMOmega params ↦ networkPKParam params Q ω.2.2 < 1)]
    congr 1
    · refine Finset.sum_congr rfl fun ω₁ hω₁ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω₁
      simp [hω₁]
    · have hfilter_eq :
          Finset.univ.filter (fun ω : SBMOmega params ↦ ¬networkPKParam params Q ω.2.2 < 1) =
          Finset.univ.filter (fun ω : SBMOmega params ↦ 1 ≤ networkPKParam params Q ω.2.2) := by
        ext ω; simp
      rw [hfilter_eq]
      refine Finset.sum_congr rfl fun ω₁ hω₁ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω₁
      simp [not_lt.mpr hω₁]
  rw [hsplit]

/-- **Theorem 2.1 (`\eqref{ruinexpression}`, conditional-expectation form)**
(`model_setting.tex`, lines 82–96): under proportional weights with `0 < r^Q` and
`0 < ∑_{i ∈ Q} u^{(i)}`,
`Ψ^Q(u) = ℙ(P^Q < 1) 𝔼[P^Q exp(-((1 - P^Q) / r^Q) ∑_{i ∈ Q} u^{(i)}) | P^Q < 1] + ℙ(P^Q ≥ 1)`. -/
theorem summativeRuinProb_eq_cond (params : RiskParams) {rQ : ℝ} (hrQ : 0 < rQ)
    (Q : Finset (Fin params.q)) {u : Fin params.q → ℝ} (hu : 0 < ∑ i ∈ Q, u i) :
    summativeRuinProb params rQ Q u =
      (sbmJointMeasure params).real
        {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1} *
        (∫ ω, networkPKParam params Q ω.2.2 *
          Real.exp (-((1 - networkPKParam params Q ω.2.2) / rQ) * ∑ i ∈ Q, u i)
          ∂(sbmJointMeasure params)[|
            {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1}]) +
      (sbmJointMeasure params).real
        {ω : SBMOmega params | 1 ≤ networkPKParam params Q ω.2.2} := by
  rw [summativeRuinProb_eq params hrQ Q hu]
  congr 1
  set A : Set (SBMOmega params) := {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1}
  set μ : Measure (SBMOmega params) := sbmJointMeasure params
  by_cases hA : μ A = 0
  · rw [measureReal_def, hA, ENNReal.toReal_zero, zero_mul,
      Measure.restrict_eq_zero.mpr hA, integral_zero_measure]
  · rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← mul_assoc, mul_inv_cancel₀, one_mul]
    exact ENNReal.toReal_ne_zero.mpr ⟨hA, measure_ne_top μ A⟩

/-- **Strict `< 1` regime (`introduction.tex`, line 26)**:
whenever `0 < ℙ(P^Q < 1)`, the summative ruin probability satisfies `Ψ^Q(u) < 1`. -/
theorem summativeRuinProb_lt_one_of_prob_lt_one_pos (params : RiskParams) {rQ : ℝ} (hrQ : 0 < rQ)
    (Q : Finset (Fin params.q)) {u : Fin params.q → ℝ} (hu : 0 < ∑ i ∈ Q, u i)
    (hpos : 0 < (sbmJointMeasure params).real
      {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1}) :
    summativeRuinProb params rQ Q u < 1 := by
  rw [summativeRuinProb_eq params hrQ Q hu]
  set A : Set (SBMOmega params) := {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1}
  set f : SBMOmega params → ℝ := fun ω ↦
    networkPKParam params Q ω.2.2 *
      Real.exp (-((1 - networkPKParam params Q ω.2.2) / rQ) * ∑ i ∈ Q, u i)
  have hf_lt_one : ∀ ω ∈ A, f ω < 1 := by
    intro ω hω
    have hP_nn : 0 ≤ networkPKParam params Q ω.2.2 := networkPKParam_nonneg params Q ω.2.2
    have hP_lt : networkPKParam params Q ω.2.2 < 1 := hω
    have hexp_le : Real.exp (-((1 - networkPKParam params Q ω.2.2) / rQ) * ∑ i ∈ Q, u i) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h1 : 0 < (1 - networkPKParam params Q ω.2.2) / rQ := div_pos (sub_pos.mpr hP_lt) hrQ
      nlinarith
    calc f ω ≤ networkPKParam params Q ω.2.2 * 1 := mul_le_mul_of_nonneg_left hexp_le hP_nn
      _ < 1 := by linarith
  have hint_eq : (∫ ω in A, f ω ∂sbmJointMeasure params) =
      ∑ ω ∈ Finset.univ.filter (fun ω : SBMOmega params ↦ ω ∈ A),
        (sbmJointMeasure params).real {ω} * f ω := by
    rw [← integral_indicator MeasurableSet.of_discrete, integral_fintype Integrable.of_finite]
    simp only [Set.indicator_apply, smul_eq_mul, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
  have hprobA_eq : (sbmJointMeasure params).real A =
      ∑ ω ∈ Finset.univ.filter (fun ω : SBMOmega params ↦ ω ∈ A),
        (sbmJointMeasure params).real {ω} := by
    rw [← integral_indicator_one MeasurableSet.of_discrete, integral_fintype Integrable.of_finite]
    simp only [Set.indicator_apply, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
  have hex_pos : ∃ ω₀ ∈ Finset.univ.filter (fun ω : SBMOmega params ↦ ω ∈ A),
      0 < (sbmJointMeasure params).real {ω₀} := by
    by_contra hall
    push Not at hall
    have hle0 : (sbmJointMeasure params).real A ≤ 0 := by
      rw [hprobA_eq]
      exact Finset.sum_nonpos hall
    linarith
  obtain ⟨ω₀, hω₀_mem, hω₀_pos⟩ := hex_pos
  have hint_lt : (∫ ω in A, f ω ∂sbmJointMeasure params) < (sbmJointMeasure params).real A := by
    rw [hint_eq, hprobA_eq]
    refine Finset.sum_lt_sum (fun ω hω ↦ ?_) ⟨ω₀, hω₀_mem, ?_⟩
    · have hωA : ω ∈ A := (Finset.mem_filter.mp hω).2
      calc (sbmJointMeasure params).real {ω} * f ω
          ≤ (sbmJointMeasure params).real {ω} * 1 :=
            mul_le_mul_of_nonneg_left (hf_lt_one ω hωA).le measureReal_nonneg
        _ = (sbmJointMeasure params).real {ω} := mul_one _
    · have hω₀A : ω₀ ∈ A := (Finset.mem_filter.mp hω₀_mem).2
      calc (sbmJointMeasure params).real {ω₀} * f ω₀
          < (sbmJointMeasure params).real {ω₀} * 1 :=
            mul_lt_mul_of_pos_left (hf_lt_one ω₀ hω₀A) hω₀_pos
        _ = (sbmJointMeasure params).real {ω₀} := mul_one _
  have hcompl : {ω : SBMOmega params | 1 ≤ networkPKParam params Q ω.2.2} = Aᶜ := by
    ext ω; simp [A]
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  linarith

/-- **Regime dichotomy (`introduction.tex`, line 26)**:
`Ψ^Q(u) = 1` if and only if `ℙ(P^Q ≥ 1) = 1`. -/
theorem summativeRuinProb_eq_one_iff (params : RiskParams) {rQ : ℝ} (hrQ : 0 < rQ)
    (Q : Finset (Fin params.q)) {u : Fin params.q → ℝ} (hu : 0 < ∑ i ∈ Q, u i) :
    summativeRuinProb params rQ Q u = 1 ↔
      (sbmJointMeasure params).real
        {ω : SBMOmega params | 1 ≤ networkPKParam params Q ω.2.2} = 1 := by
  have hcompl : {ω : SBMOmega params | 1 ≤ networkPKParam params Q ω.2.2} =
      {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1}ᶜ := by
    ext ω; simp
  constructor
  · intro h1
    rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    by_contra hne
    have hpos : 0 < (sbmJointMeasure params).real
        {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1} := by
      have hnn : 0 ≤ (sbmJointMeasure params).real
          {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1} := measureReal_nonneg
      rcases hnn.eq_or_lt with h0 | hlt
      · exact absurd (by linarith) hne
      · exact hlt
    exact (summativeRuinProb_lt_one_of_prob_lt_one_pos params hrQ Q hu hpos).ne h1
  · intro hge1
    have hzero : (sbmJointMeasure params).real
        {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1} = 0 := by
      rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hge1
      linarith
    rw [summativeRuinProb_eq params hrQ Q hu, hge1]
    have hnull : (sbmJointMeasure params)
        {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1} = 0 := by
      rwa [measureReal_eq_zero_iff] at hzero
    rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure, zero_add]

/-- **Zero-regime corollary (`explain_phase_transition.tex`, line 1)**:
if `ℙ(P^Q < 1) = 0`, then `Ψ^Q(u) = 1` and `log Ψ^Q(u) = 0`. -/
theorem log_summativeRuinProb_eq_zero_of_prob_lt_one_eq_zero (params : RiskParams)
    {rQ : ℝ} (hrQ : 0 < rQ) (Q : Finset (Fin params.q))
    {u : Fin params.q → ℝ} (hu : 0 < ∑ i ∈ Q, u i)
    (hzero : (sbmJointMeasure params).real
      {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1} = 0) :
    Real.log (summativeRuinProb params rQ Q u) = 0 := by
  have hge1 : (sbmJointMeasure params).real
      {ω : SBMOmega params | 1 ≤ networkPKParam params Q ω.2.2} = 1 := by
    have hcompl : {ω : SBMOmega params | 1 ≤ networkPKParam params Q ω.2.2} =
        {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1}ᶜ := by
      ext ω; simp
    rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete, hzero, sub_zero]
  rw [(summativeRuinProb_eq_one_iff params hrQ Q hu).mpr hge1, Real.log_one]

section NonVacuity

/-- **Joint intended-domain non-vacuity witness**: a heterogeneous `K = 2, L = 2` stochastic block
model with `q = 2` agents, `d = 2` objects, `Q = {0, 1}`, distinct community edge probabilities
`p_{00} = p_{11} = 1/2` and `p_{01} = p_{10} = 1/4`, and heterogeneous object load ratios
`ξ = (1/2, 2)` simultaneously satisfies all hypotheses of Theorems 2.1 and 3.1, with
`σ^2(c) > 0` for every configuration `c`, `0 < ℙ(P^Q < 1) < 1`, and `0 < ψ^Q(1)`. -/
theorem joint_main_theorems_nonvacuous :
    ∃ (params : RiskParams) (Q : Finset (Fin params.q)),
      Q.Nonempty ∧
      (∀ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
        0 < configVar params Q c) ∧
      0 < (sbmJointMeasure params).real
        {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1} ∧
      0 < (sbmJointMeasure params).real
        {ω : SBMOmega params | 1 ≤ networkPKParam params Q ω.2.2} ∧
      0 < summativeRuinProb params 1 Q (fun _ ↦ 1) := by
  let params : RiskParams := {
    q := 2
    d := 2
    K := 2
    L := 2
    lam := 1
    hlam := zero_lt_one
    c := ![1 / 2, 2]
    hc := fun j ↦ by fin_cases j <;> norm_num
    mu := ![1, 1]
    hmu := fun j ↦ by fin_cases j <;> norm_num
    w := ![1 / 2, 1 / 2]
    hw_nonneg := fun k ↦ by fin_cases k <;> norm_num
    hw_sum := by simp [Fin.sum_univ_two]; norm_num
    v := ![1 / 2, 1 / 2]
    hv_nonneg := fun l ↦ by fin_cases l <;> norm_num
    hv_sum := by simp [Fin.sum_univ_two]; norm_num
    p := fun k l ↦ if k = l then 1 / 2 else 1 / 4
    hp_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
    hp_le_one := fun _ _ ↦ by split_ifs <;> norm_num
  }
  let Q : Finset (Fin params.q) := Finset.univ
  have hp_pos : ∀ k l, 0 < params.p k l := fun k l ↦ by
    dsimp only [params]; split_ifs <;> norm_num
  have hp_lt_one : ∀ k l, params.p k l < 1 := fun k l ↦ by
    dsimp only [params]; split_ifs <;> norm_num
  have hpmf_pos : ∀ ω : SBMOmega params, 0 < sbmJointPMF params ω := by
    intro ⟨s, t, g⟩
    dsimp only [params] at s t
    rw [sbmJointPMF_def]
    refine mul_pos (mul_pos ?_ ?_) ?_
    · refine Finset.prod_pos fun i _ ↦ ?_
      dsimp only [params]
      rcases Fin.exists_fin_two.mp ⟨s i, rfl⟩ with h | h <;> simp [h]
    · refine Finset.prod_pos fun j _ ↦ ?_
      dsimp only [params]
      rcases Fin.exists_fin_two.mp ⟨t j, rfl⟩ with h | h <;> simp [h]
    · refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_
      cases h : g i j
      · simp [bernWeight_def, h, sub_pos.mpr (hp_lt_one _ _)]
      · simp [bernWeight_def, h, hp_pos]
  have hpos_of_mem : ∀ {A : Set (SBMOmega params)} {ω : SBMOmega params},
      ω ∈ A → 0 < (sbmJointMeasure params).real A := fun {A ω} hω ↦ by
    rw [sbmJointMeasure_real_apply]
    calc (0 : ℝ) < sbmJointPMF params ω := hpmf_pos ω
      _ = A.indicator (sbmJointPMF params) ω := (Set.indicator_of_mem hω _).symm
      _ ≤ ∑ ω' : SBMOmega params, A.indicator (sbmJointPMF params) ω' :=
          Finset.single_le_sum (fun ω' _ ↦ Set.indicator_nonneg (fun x _ ↦ (hpmf_pos x).le) ω')
            (Finset.mem_univ ω)
  have hpos_ge : 0 < (sbmJointMeasure params).real
      {ω : SBMOmega params | 1 ≤ networkPKParam params Q ω.2.2} :=
    hpos_of_mem (ω := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ j ↦ j = 0⟩) (by
      rw [Set.mem_ofPred_eq, networkPKParam_eq_sum_invObjectLoadRatio]
      simp [Q, groupEdgeInd_def, invObjectLoadRatio_def, params])
  refine ⟨params, Q, Finset.univ_nonempty, ?_, ?_, hpos_ge, ?_⟩
  · intro c
    rw [configVar_def]
    refine Finset.sum_pos (fun j _ ↦ ?_) ⟨(0 : Fin 2), Finset.mem_univ _⟩
    have hξ2 : 0 < (invObjectLoadRatio params j - 1) ^ 2 := by
      fin_cases j
      · simp [invObjectLoadRatio_def, params]; norm_num
      · simp [invObjectLoadRatio_def, params]
    have hpj_pos : 0 < condGroupEdgeProb params Q c j := by
      rw [condGroupEdgeProb_def, sub_pos]
      have hcard : Fintype.card Q = 2 := by simp [Q, params]
      calc (∏ i : Q, (1 - params.p (c.1 i) (c.2 j)))
          ≤ ∏ _i : Q, (3 / 4 : ℝ) := by
            gcongr with i _
            · exact fun i _ ↦ (sub_pos.mpr (hp_lt_one _ _)).le
            · dsimp only [params]; split_ifs <;> norm_num
        _ = (3 / 4 : ℝ) ^ 2 := by rw [Finset.prod_const, Finset.card_univ, hcard]
        _ < 1 := by norm_num
    have hpj_lt1 : condGroupEdgeProb params Q c j < 1 := by
      rw [condGroupEdgeProb_def]
      have hprod_pos : (0 : ℝ) < ∏ i : Q, (1 - params.p (c.1 i) (c.2 j)) :=
        Finset.prod_pos fun i _ ↦ sub_pos.mpr (hp_lt_one _ _)
      linarith
    exact mul_pos (mul_pos hξ2 hpj_pos) (sub_pos.mpr hpj_lt1)
  · exact hpos_of_mem (ω := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ j ↦ j = 1⟩) (by
      rw [Set.mem_ofPred_eq, networkPKParam_eq_sum_invObjectLoadRatio]
      simp [Q, groupEdgeInd_def, invObjectLoadRatio_def, params]; norm_num)
  · rw [summativeRuinProb_eq params zero_lt_one Q (by simp [Q]; norm_num)]
    have hint_nonneg : 0 ≤ ∫ ω in {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1},
        networkPKParam params Q ω.2.2 *
          Real.exp (-((1 - networkPKParam params Q ω.2.2) / 1) * ∑ i ∈ Q, (1 : ℝ))
        ∂sbmJointMeasure params :=
      MeasureTheory.integral_nonneg fun ω ↦
        mul_nonneg (networkPKParam_nonneg params Q ω.2.2) (Real.exp_nonneg _)
    linarith

end NonVacuity

end Papers.arxiv_2104_05041
