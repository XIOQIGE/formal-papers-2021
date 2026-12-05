module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Koppel, Amrit Singh Bedi, Bhargav
   Ganguly, Vaneet Aggarwal, "Convergence Rates of Average-Reward Multi-agent Reinforcement
   Learning via Randomized Linear Programming", arXiv:2110.12929,
   https://arxiv.org/abs/2110.12929. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_12929.SampleComplexity

/-!
# Concrete Non-Degenerate Intended-Domain Joint Witness

Constructs an explicit non-degenerate 3-agent (`ι = Fin 3`), 2-state (`S = Fin 2`), binary-action
(`A _ = Bool`) multi-agent MDP `witnessMDP` with heterogeneous local step rewards `witnessRewards`
and time-varying periodic communication network `Matrix.lazyPeriodicFinThree` (`B = 2`, `η = 1/2`),
proving joint satisfaction of every standing hypothesis (`IsPeriodicNetwork`, `IsErgodicMDP`,
`IsFastMixingMDP`, `IsLocalStepRewards`) and instantiating `duality_gap_rate`,
`rmapd_convergence_in_probability`, and `mrmapd_sample_complexity`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2110_12929

section WitnessConstruction

/-- Concrete 3-agent, 2-state, binary-action controlled MDP transition kernel whose transition
probabilities depend nontrivially on states and joint actions while remaining in `[3 / 8, 5 / 8]`.
-/
noncomputable def witnessMDP : Fin 2 → JointAction (fun _ : Fin 3 ↦ Bool) → Fin 2 → ℝ :=
  fun s a s' ↦
    if (a 0 && a 1) || a 2 then
      if s = 0 then (if s' = 0 then 3 / 8 else 5 / 8)
      else (if s' = 0 then 5 / 8 else 3 / 8)
    else
      if s = 0 then (if s' = 0 then 1 / 2 else 1 / 2)
      else (if s' = 0 then 3 / 8 else 5 / 8)

/-- Concrete heterogeneous local step rewards `rStep : Fin 3 → Fin 2 → (Fin 3 → Bool) → Fin 2 → ℝ`
varying strictly across agents, actions, and state transitions within `[0, 3 / 4] ⊆ [0, 1]`. -/
noncomputable def witnessRewards :
    Fin 3 → Fin 2 → JointAction (fun _ : Fin 3 ↦ Bool) → Fin 2 → ℝ :=
  fun i s a s' ↦
    (i.1 : ℝ) / 8 + (if a i then 1 / 4 else 0) + (if s = s' then 1 / 4 else 0)

/-- Definitional unfolding of `witnessMDP`. -/
lemma witnessMDP_def (s : Fin 2) (a : JointAction (fun _ : Fin 3 ↦ Bool)) (s' : Fin 2) :
    witnessMDP s a s' =
      if (a 0 && a 1) || a 2 then
        if s = 0 then (if s' = 0 then 3 / 8 else 5 / 8)
        else (if s' = 0 then 5 / 8 else 3 / 8)
      else
        if s = 0 then (if s' = 0 then 1 / 2 else 1 / 2)
        else (if s' = 0 then 3 / 8 else 5 / 8) := rfl

/-- Definitional unfolding of `witnessRewards`. -/
lemma witnessRewards_def (i : Fin 3) (s : Fin 2) (a : JointAction (fun _ : Fin 3 ↦ Bool))
    (s' : Fin 2) :
    witnessRewards i s a s' =
      (i.1 : ℝ) / 8 + (if a i then 1 / 4 else 0) + (if s = s' then 1 / 4 else 0) := rfl

lemma witnessMDP_mem_Icc (s : Fin 2) (a : JointAction (fun _ : Fin 3 ↦ Bool)) (s' : Fin 2) :
    witnessMDP s a s' ∈ Set.Icc (3 / 8 : ℝ) (5 / 8 : ℝ) := by
  dsimp only [witnessMDP]
  split_ifs <;> constructor <;> norm_num

lemma isMDPTransitionKernel_witnessMDP : IsMDPTransitionKernel witnessMDP := by
  rw [isMDPTransitionKernel_iff]
  refine fun a ↦ ⟨fun s s' ↦ le_trans (by norm_num) (witnessMDP_mem_Icc s a s').1, fun s ↦ ?_⟩
  rw [Fin.sum_univ_two]
  dsimp only [witnessMDP]
  cases h : ((a 0 && a 1) || a 2) <;> fin_cases s <;> norm_num [h]

lemma isLocalStepRewards_witnessRewards : IsLocalStepRewards witnessRewards := by
  intro i s a s'
  have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) / 8 := by positivity
  have hi1 : (i.1 : ℝ) / 8 ≤ 1 / 4 := by
    have : (i.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    linarith
  have ha0 : (0 : ℝ) ≤ if a i then (1 / 4 : ℝ) else 0 := by split_ifs <;> norm_num
  have ha1 : (if a i then (1 / 4 : ℝ) else 0) ≤ (1 / 4 : ℝ) := by split_ifs <;> norm_num
  have hs0 : (0 : ℝ) ≤ if s = s' then (1 / 4 : ℝ) else 0 := by split_ifs <;> norm_num
  have hs1 : (if s = s' then (1 / 4 : ℝ) else 0) ≤ (1 / 4 : ℝ) := by split_ifs <;> norm_num
  dsimp only [witnessRewards]
  exact ⟨by linarith, by linarith⟩

/-- Non-degeneracy: `witnessMDP` depends on the joint action and `witnessRewards` varies across
agents, actions, and transitions. -/
theorem witness_nontrivial :
    witnessMDP 0 (fun _ ↦ true) 0 ≠ witnessMDP 0 (fun _ ↦ false) 0 ∧
      witnessRewards 0 0 (fun _ ↦ false) 1 ≠ witnessRewards 2 0 (fun _ ↦ true) 0 := by
  constructor
  · norm_num [witnessMDP]
  · norm_num [witnessRewards]

private lemma witnessPolicyMatrix_bounds
    {π : Matrix (Fin 2) (JointAction (fun _ : Fin 3 ↦ Bool)) ℝ} (hπ : IsStochasticMatrix π)
    (s s' : Fin 2) :
    3 / 8 ≤ mdpPolicyTransitionMatrix witnessMDP π s s' ∧
      mdpPolicyTransitionMatrix witnessMDP π s s' ≤ 5 / 8 := by
  rw [mdpPolicyTransitionMatrix_apply]
  have hrow := hπ.row_sum s
  have hlo : (3 / 8 : ℝ) * ∑ a, π s a ≤ ∑ a, witnessMDP s a s' * π s a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_right (witnessMDP_mem_Icc s a s').1 (hπ.nonneg s a)
  have hhi : ∑ a, witnessMDP s a s' * π s a ≤ (5 / 8 : ℝ) * ∑ a, π s a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_right (witnessMDP_mem_Icc s a s').2 (hπ.nonneg s a)
  rw [hrow, mul_one] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- `witnessMDP` is a unichain MDP. -/
theorem isUnichainMDP_witnessMDP : IsUnichainMDP witnessMDP := by
  rw [isUnichainMDP_iff]
  refine ⟨isMDPTransitionKernel_witnessMDP, fun d ↦ ?_⟩
  let hd := isStochasticMatrix_deterministicPolicyMatrix d
  let M := mdpPolicyTransitionMatrix witnessMDP (deterministicPolicyMatrix d)
  have hM : IsStochasticMatrix M :=
    isStochasticMatrix_mdpPolicyTransitionMatrix isMDPTransitionKernel_witnessMDP hd
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hM]
  refine ⟨0, fun s ↦ ⟨1, ?_⟩⟩
  rw [pow_one]
  exact lt_of_lt_of_le (by norm_num) (witnessPolicyMatrix_bounds hd s 0).1

private lemma witness_policyStationary_eq
    {π : Matrix (Fin 2) (JointAction (fun _ : Fin 3 ↦ Bool)) ℝ} (hπ : IsStochasticMatrix π) :
    let hPπ := isUnichainMDP_witnessMDP.isUnichain_stochastic hπ
    let p := mdpPolicyTransitionMatrix witnessMDP π 0 1
    let q := mdpPolicyTransitionMatrix witnessMDP π 1 0
    policyStationary hPπ = fun s ↦ if s = 0 then q / (p + q) else p / (p + q) := by
  intro hPπ p q
  let M := mdpPolicyTransitionMatrix witnessMDP π
  have hM : IsStochasticMatrix M :=
    isStochasticMatrix_mdpPolicyTransitionMatrix isMDPTransitionKernel_witnessMDP hπ
  have hp_bd := witnessPolicyMatrix_bounds hπ 0 1
  have hq_bd := witnessPolicyMatrix_bounds hπ 1 0
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hpq_pos : 0 < p + q := by linarith
  have hrow0 : M 0 0 + p = 1 := by simpa [Fin.sum_univ_two] using hM.row_sum 0
  have hrow1 : q + M 1 1 = 1 := by simpa [Fin.sum_univ_two] using hM.row_sum 1
  let ξ : Fin 2 → ℝ := fun s ↦ if s = 0 then q / (p + q) else p / (p + q)
  have hξ_prob : IsProbDist ξ := by
    rw [isProbDist_iff]
    refine ⟨fun s ↦ ?_, ?_⟩
    · fin_cases s <;> simp only [ξ] <;> positivity
    · rw [Fin.sum_univ_two]
      simp only [ξ, ↓reduceIte, Fin.isValue]
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne, ↓reduceIte]
      field_simp [hpq_pos.ne']
      ring
  have hξ_stat : IsStationaryMeasure M ξ := by
    rw [isStationaryMeasure_iff]
    ext j
    fin_cases j <;>
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ξ, ↓reduceIte, Fin.isValue]
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne, ↓reduceIte]
      change q / (p + q) * M 0 0 + p / (p + q) * q = q / (p + q)
      have hM00 : M 0 0 = 1 - p := by linarith
      rw [hM00]; field_simp [hpq_pos.ne']; ring
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne, ↓reduceIte]
      change q / (p + q) * p + p / (p + q) * M 1 1 = p / (p + q)
      have hM11 : M 1 1 = 1 - q := by linarith
      rw [hM11]; field_simp [hpq_pos.ne']; ring
  exact (eq_policyStationary hPπ hξ_prob hξ_stat).symm

/-- `witnessMDP` is `4`-ergodic (`IsErgodicMDP witnessMDP 4`). -/
theorem isErgodicMDP_witnessMDP : IsErgodicMDP witnessMDP 4 := by
  refine ⟨isUnichainMDP_witnessMDP, by norm_num, fun π hπ s ↦ ?_⟩
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  rw [hsqrt4, hcard, witness_policyStationary_eq hπ]
  have hp_bd := witnessPolicyMatrix_bounds hπ 0 1
  have hq_bd := witnessPolicyMatrix_bounds hπ 1 0
  have hpq_pos : 0 < mdpPolicyTransitionMatrix witnessMDP π 0 1 +
      mdpPolicyTransitionMatrix witnessMDP π 1 0 := by linarith
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hpq_pos]; linarith
    · rw [div_le_div_iff₀ hpq_pos (by norm_num)]; linarith
  · simp only [hs, ↓reduceIte]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hpq_pos]; linarith
    · rw [div_le_div_iff₀ hpq_pos (by norm_num)]; linarith

/-- `witnessMDP` is `1`-fast-mixing (`IsFastMixingMDP witnessMDP 1`). -/
theorem isFastMixingMDP_witnessMDP : IsFastMixingMDP witnessMDP 1 := by
  refine ⟨isUnichainMDP_witnessMDP, le_rfl, fun π hπ ↦ ⟨1, le_rfl, le_rfl, fun s ↦ ?_⟩⟩
  let M := mdpPolicyTransitionMatrix witnessMDP π
  have hM : IsStochasticMatrix M :=
    isStochasticMatrix_mdpPolicyTransitionMatrix isMDPTransitionKernel_witnessMDP hπ
  have hp_bd := witnessPolicyMatrix_bounds hπ 0 1
  have hq_bd := witnessPolicyMatrix_bounds hπ 1 0
  let p := M 0 1
  let q := M 1 0
  have hpq_pos : 0 < p + q := by linarith
  have hrow0 : M 0 0 = 1 - p := by
    have := hM.row_sum 0; rw [Fin.sum_univ_two] at this; linarith
  have hrow1 : M 1 1 = 1 - q := by
    have := hM.row_sum 1; rw [Fin.sum_univ_two] at this; linarith
  rw [pow_one, witness_policyStationary_eq hπ, tvDistVec_apply, Fin.sum_univ_two]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, hne, Fin.isValue]
  have hpq_diff : |1 - p - q| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  fin_cases s
  · have hd0 : M 0 0 - q / (p + q) = p * (1 - p - q) / (p + q) := by
      rw [hrow0]; field_simp [hpq_pos.ne']; ring
    have hd1 : p - p / (p + q) = -(p * (1 - p - q) / (p + q)) := by
      field_simp [hpq_pos.ne']; ring
    change 1 / 2 * (|M 0 0 - q / (p + q)| + |p - p / (p + q)|) ≤ 1 / 4
    rw [hd0, hd1, abs_neg]
    have habs : |p * (1 - p - q) / (p + q)| = (p / (p + q)) * |1 - p - q| := by
      rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < p), abs_of_pos hpq_pos]
      ring
    rw [habs]
    have hpr : p / (p + q) ≤ 1 := (div_le_one hpq_pos).mpr (by linarith)
    nlinarith [abs_nonneg (1 - p - q)]
  · have hd0 : q - q / (p + q) = -(q * (1 - p - q) / (p + q)) := by
      field_simp [hpq_pos.ne']; ring
    have hd1 : M 1 1 - p / (p + q) = q * (1 - p - q) / (p + q) := by
      rw [hrow1]; field_simp [hpq_pos.ne']; ring
    change 1 / 2 * (|q - q / (p + q)| + |M 1 1 - p / (p + q)|) ≤ 1 / 4
    rw [hd0, hd1, abs_neg]
    have habs : |q * (1 - p - q) / (p + q)| = (q / (p + q)) * |1 - p - q| := by
      rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < q), abs_of_pos hpq_pos]
      ring
    rw [habs]
    have hqr : q / (p + q) ≤ 1 := (div_le_one hpq_pos).mpr (by linarith)
    nlinarith [abs_nonneg (1 - p - q)]

/-- Joint non-vacuity of all standing assumptions on `(Matrix.lazyPeriodicFinThree, witnessMDP,
witnessRewards)`. -/
theorem witness_joint_hypotheses :
    IsPeriodicNetwork Matrix.lazyPeriodicFinThree 2 (1 / 2) ∧
      IsErgodicMDP witnessMDP 4 ∧
      IsFastMixingMDP witnessMDP 1 ∧
      IsLocalStepRewards witnessRewards :=
  ⟨isPeriodicNetwork_lazyPeriodicFinThree, isErgodicMDP_witnessMDP,
    isFastMixingMDP_witnessMDP, isLocalStepRewards_witnessRewards⟩

end WitnessConstruction

section MainTheoremInstantiations

/-- Joint instantiation of **Theorem 1** (`duality_gap_rate`) on `Matrix.lazyPeriodicFinThree`,
`witnessMDP`, and `witnessRewards` for any `T ≥ 1`. -/
theorem witness_duality_gap_rate {T : ℕ} (hT : 0 < T) :
    let β := rmapdBeta (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) 2 (1 / 2) 1 T
    let α := rmapdAlpha (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) 2 (1 / 2) 1 T
    let hU := isErgodicMDP_witnessMDP.isUnichain
    let law := rmapdLaw witnessMDP hU.isMDPTransitionKernel witnessRewards
      isPeriodicNetwork_lazyPeriodicFinThree isErgodicMDP_witnessMDP.one_lt_tau 1 α β
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, dualityGapFn witnessMDP hU witnessRewards Matrix.lazyPeriodicFinThree
          4 1 α β t ω ∂law ≤
      8 * shiftParam 1 * Real.sqrt (Real.sqrt (Fintype.card (Fin 3) : ℝ) *
        rmapdInitBound (ι := Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) *
        (Fintype.card (Fin 2) : ℝ) *
        (Fintype.card (JointAction (fun _ : Fin 3 ↦ Bool)) : ℝ) *
        networkConst (Fin 3) 2 (1 / 2) / (T : ℝ)) :=
  duality_gap_rate isLocalStepRewards_witnessRewards isPeriodicNetwork_lazyPeriodicFinThree
    isErgodicMDP_witnessMDP isFastMixingMDP_witnessMDP hT

/-- Joint instantiation of **Lemma 2** (`rmapd_convergence_in_probability`) on the witness. -/
theorem witness_rmapd_convergence_in_probability {ε : ℝ} (hε : 0 < ε)
    {T : ℕ} (hT_ge : rmapdSampleCount (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) 2 (1 / 2) 4 1 ε ≤ T) :
    let hU := isErgodicMDP_witnessMDP.isUnichain
    let hτ := isErgodicMDP_witnessMDP.one_lt_tau
    let β := rmapdBeta (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) 2 (1 / 2) 1 T
    let α := rmapdAlpha (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) 2 (1 / 2) 1 T
    let hT := lt_of_lt_of_le (one_le_rmapdSampleCount (ι := Fin 3) (S := Fin 2)
      (A := fun _ : Fin 3 ↦ Bool) isPeriodicNetwork_lazyPeriodicFinThree.one_le
      isPeriodicNetwork_lazyPeriodicFinThree.eta_pos
      isPeriodicNetwork_lazyPeriodicFinThree.eta_lt_one hτ 1 hε) hT_ge
    let law := rmapdLaw witnessMDP hU.isMDPTransitionKernel witnessRewards
      isPeriodicNetwork_lazyPeriodicFinThree hτ 1 α β
    (2 / 3 : ℝ) ≤ law.real {ω | optAvgReward hU witnessRewards - ε ≤
      policyAvgReward witnessRewards (hU.isUnichain_stochastic
        (isStochasticMatrix_rmapdOutputPolicy hT witnessRewards
          isPeriodicNetwork_lazyPeriodicFinThree hτ 1 α β ω))} :=
  rmapd_convergence_in_probability isLocalStepRewards_witnessRewards
    isPeriodicNetwork_lazyPeriodicFinThree isErgodicMDP_witnessMDP
    isFastMixingMDP_witnessMDP hε hT_ge

/-- Joint instantiation of **Theorem 2** (`mrmapd_sample_complexity`) on the witness for arbitrary
precision `ε > 0` and confidence parameter `δ ∈ (0, 1]`. -/
theorem witness_mrmapd_sample_complexity {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    let hU := isErgodicMDP_witnessMDP.isUnichain
    let hτ := isErgodicMDP_witnessMDP.one_lt_tau
    let hP := hU.isMDPTransitionKernel
    let K := mrmapdTrials δ
    let T := rmapdSampleCount (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) 2 (1 / 2) 4 1 (ε / 3)
    let β := rmapdBeta (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) 2 (1 / 2) 1 T
    let α := rmapdAlpha (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) 2 (1 / 2) 1 T
    let hK := one_le_mrmapdTrials hδ
    let hT := one_le_rmapdSampleCount (ι := Fin 3) (S := Fin 2)
      (A := fun _ : Fin 3 ↦ Bool) isPeriodicNetwork_lazyPeriodicFinThree.one_le
      isPeriodicNetwork_lazyPeriodicFinThree.eta_pos
      isPeriodicNetwork_lazyPeriodicFinThree.eta_lt_one hτ 1
      (div_pos hε (by norm_num : (0 : ℝ) < 3))
    let N₀ := burnInSteps 1 (ε / 3)
    let N_eval := evalSampleCount 1 (ε / 3) (mrmapdEvalDelta δ K)
    let law := mrmapdLaw hP witnessRewards isPeriodicNetwork_lazyPeriodicFinThree hτ 1 α β hT K
    (1 - δ : ℝ) ≤ law.real {x | optAvgReward hU witnessRewards - ε ≤
        policyAvgReward witnessRewards (hU.isUnichain_stochastic
          (isStochasticMatrix_mrmapdOutputPolicy witnessRewards
            isPeriodicNetwork_lazyPeriodicFinThree hτ 1 α β hT N₀ N_eval hK x))} ∧
      (mrmapdTotalSamples (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) 2 (1 / 2) 4 1 ε δ : ℝ) ≤
        (Real.log (2 / δ) / Real.log 3 + 1) *
          (5184 * 4 ^ 2 * (shiftParam 1) ^ 2 * Real.sqrt (Fintype.card (Fin 3) : ℝ) *
            rmapdInitBound (Fin 2) (fun _ : Fin 3 ↦ Bool) * (Fintype.card (Fin 2) : ℝ) *
            (Fintype.card (JointAction (fun _ : Fin 3 ↦ Bool)) : ℝ) *
            networkConst (Fin 3) 2 (1 / 2) / ε ^ 2 +
            ((1 : ℕ) : ℝ) * (Real.log (6 / ε + 1) / Real.log 2 + 1) +
            162 * (((1 : ℕ) : ℝ) + 1) * Real.log (4 * (K : ℝ) / δ) / ε ^ 2 + 3) :=
  mrmapd_sample_complexity isLocalStepRewards_witnessRewards isPeriodicNetwork_lazyPeriodicFinThree
    isErgodicMDP_witnessMDP isFastMixingMDP_witnessMDP hε hδ

/-- Concrete parameter-free instantiation of **Theorem 2** (`mrmapd_sample_complexity`) on the
3-agent witness at `ε = 1 / 2` and `δ = 1 / 4`. -/
theorem witness_mrmapd_sample_complexity_concrete :
    let hU := isErgodicMDP_witnessMDP.isUnichain
    let hτ := isErgodicMDP_witnessMDP.one_lt_tau
    let hP := hU.isMDPTransitionKernel
    let K := mrmapdTrials (1 / 4)
    let T := rmapdSampleCount (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) 2 (1 / 2) 4 1 ((1 / 2) / 3)
    let β := rmapdBeta (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) 2 (1 / 2) 1 T
    let α := rmapdAlpha (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) 2 (1 / 2) 1 T
    let hδ : (1 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let hK := one_le_mrmapdTrials hδ
    let hT := one_le_rmapdSampleCount (ι := Fin 3) (S := Fin 2)
      (A := fun _ : Fin 3 ↦ Bool) isPeriodicNetwork_lazyPeriodicFinThree.one_le
      isPeriodicNetwork_lazyPeriodicFinThree.eta_pos
      isPeriodicNetwork_lazyPeriodicFinThree.eta_lt_one hτ 1 (by norm_num : (0 : ℝ) < (1 / 2) / 3)
    let N₀ := burnInSteps 1 ((1 / 2) / 3)
    let N_eval := evalSampleCount 1 ((1 / 2) / 3) (mrmapdEvalDelta (1 / 4) K)
    let law := mrmapdLaw hP witnessRewards isPeriodicNetwork_lazyPeriodicFinThree hτ 1 α β hT K
    (3 / 4 : ℝ) ≤ law.real {x | optAvgReward hU witnessRewards - 1 / 2 ≤
        policyAvgReward witnessRewards (hU.isUnichain_stochastic
          (isStochasticMatrix_mrmapdOutputPolicy witnessRewards
            isPeriodicNetwork_lazyPeriodicFinThree hτ 1 α β hT N₀ N_eval hK x))} := by
  have h := (witness_mrmapd_sample_complexity (ε := 1 / 2) (δ := 1 / 4) (by norm_num)
    ⟨by norm_num, by norm_num⟩).1
  norm_num at h ⊢
  exact h

end MainTheoremInstantiations

end Papers.arxiv_2110_12929
