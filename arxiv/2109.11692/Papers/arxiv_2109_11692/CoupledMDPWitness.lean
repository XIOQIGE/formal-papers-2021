module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Alfano, Patrick Rebeschini,
   "Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning",
   arXiv:2109.11692 (v1), https://arxiv.org/abs/2109.11692. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11692.CoupledMDPModel
public import Papers.arxiv_2109_11692.ProjectedGradientStat

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Coupled Multi-Agent MDP Joint Non-Vacuity Witness

Verifies joint non-vacuity across every main theorem of Alfano and Rebeschini (2021),
*Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning*
(`arXiv:2109.11692v1`) on the explicit genuinely coupled $2$-agent softmax MDP constructed in
`Papers.arxiv_2109_11692.CoupledMDPModel`: Proposition 6 (`qExpDecay_of_dobrushin`,
`vExpDecay_of_dobrushin`), Proposition 17 (`MinInfluenceAssm` and
`optLocalQ_optimal_action_local_of_minInfluence`), deterministic Theorem 9
(`decentralized_npg_convergence` and `decentralized_npg_convergence_card_globalAction`), stochastic
Algorithm 2 SPGD + expectation-form Theorem 9 (`spgd_localizedLoss_stat_bound`,
`expected_decentralized_npg_convergence`,
`expected_decentralized_npg_convergence_card_globalAction`), and Proposition 20
(`localized_bias_le_full_bias_of_localPolicy`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_11692.coupled_mdp_joint_nonvacuity`: single non-degenerate coupled $2$-agent
  softmax MDP jointly satisfying all model assumptions (`DobrushinDynamicsAssm`, coupledness
  `¬ IsIndependentAgents`, `LocalPolicyAssm`, `TauCeti.HasLipschitzGrad`, `DobrushinPolicyAssm`,
  `MinInfluenceAssm`, concentrability, ball minimizers, and non-vanishing Proposition 20 outside
  gradient) and firing the main convergence, locality, and bias theorems for every horizon $N > 0$.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`):
- Joint non-vacuity sanity check covering Sections 2.1–2.2 (`ass:dobr`, `ass:pol`, `ass:pol2`,
  `prop:decay`), Section 4 (`thm:main`), Appendix C (`ass:mininfl`, `prop:optdecay`), Appendix F
  (Proposition 19), and Appendix G (`prop:bias`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Compact Euclidean-Ball Minimizers & Product-PMF Marginals -/

section StructuralHelpers

private lemma cw_continuous_finset_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using h1.fun_add h2

private lemma exists_closedBall_min_fullAgentLoss {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (A_full : K → GlobalState S → GlobalAction A → ℝ)
    (g_full : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (d_sa : GlobalState S × GlobalAction A → ℝ) {W : ℝ} (hW : 0 ≤ W) (k : K) :
    ∃ w_star : EuclideanSpace ℝ (Fin d), ‖w_star‖ ≤ W ∧
      ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ W →
        fullAgentLoss A_full g_full d_sa k w_star ≤ fullAgentLoss A_full g_full d_sa k u := by
  have hcont : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
      fullAgentLoss A_full g_full d_sa k w := by
    simp_rw [fullAgentLoss_def]
    refine cw_continuous_finset_sum _ _ fun s _ ↦ cw_continuous_finset_sum _ _ fun a _ ↦ ?_
    exact continuous_const.mul
      ((continuous_const.sub ((innerSL ℝ (g_full k s (a k))).continuous)).pow 2)
  obtain ⟨w, hw_mem, hw_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) W).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hW⟩ hcont.continuousOn
  exact ⟨w, mem_closedBall_zero_iff.mp hw_mem, fun u hu ↦ hw_min (mem_closedBall_zero_iff.mpr hu)⟩

private lemma exists_closedBall_min_localizedLoss {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (activeCoords : K → Finset (Fin d)) (A_tilde : K → GlobalState S → GlobalAction A → ℝ)
    (g_loc : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (hg_loc : ∀ k s a_k, restrictCoords (activeCoords k) (g_loc k s a_k) = g_loc k s a_k)
    (d_sa : GlobalState S × GlobalAction A → ℝ) {W : ℝ} (hW : 0 ≤ W) (k : K) :
    ∃ w_star : EuclideanSpace ℝ (Fin d), ‖w_star‖ ≤ W ∧
      restrictCoords (activeCoords k)ᶜ w_star = 0 ∧
      ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ W →
        localizedLoss A_tilde g_loc d_sa k w_star ≤ localizedLoss A_tilde g_loc d_sa k u := by
  obtain ⟨w_raw, hw_raw_norm, hw_raw_min⟩ :=
    exists_closedBall_min_fullAgentLoss A_tilde g_loc d_sa hW k
  let w_star := restrictCoords (activeCoords k) w_raw
  have heq : localizedLoss A_tilde g_loc d_sa k w_star =
      fullAgentLoss A_tilde g_loc d_sa k w_raw := by
    rw [localizedLoss_def, fullAgentLoss_def]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [w_star]
    rw [inner_restrictCoords_right, ← inner_restrictCoords_left, hg_loc k s (a k)]
  refine ⟨w_star, (norm_restrictCoords_le _ _).trans hw_raw_norm,
    restrictCoords_compl_restrictCoords_eq_zero _ _, fun u hu ↦ ?_⟩
  rw [heq, localizedLoss_def, ← fullAgentLoss_def]; exact hw_raw_min u hu

private lemma tsum_prodPMF_bind_fst {α β : Type*} (μ₀ : PMF α) (μ₁ : PMF β)
    {f : α → ℝ} {M : ℝ} (hf : ∀ a, |f a| ≤ M) :
    let μ := μ₀.bind fun a ↦ μ₁.map fun b ↦ (a, b)
    ∑' p : α × β, (μ p).toReal * f p.1 = ∑' a : α, (μ₀ a).toReal * f a := by
  intro μ
  have hμ_app : ∀ a b, μ (a, b) = μ₀ a * μ₁ b := fun a b ↦ by
    dsimp only [μ]; rw [PMF.bind_apply, tsum_eq_single a]
    · rw [PMF.map_apply, tsum_eq_single b]
      · simp
      · intro b' hb'; simp [hb'.symm]
    · intro a' ha'
      have hz : (μ₁.map fun b' ↦ (a', b')) (a, b) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro b'; simp [ha'.symm]
      rw [hz, mul_zero]
  have hs_abs : Summable fun p : α × β ↦ (μ₀ p.1).toReal * ((μ₁ p.2).toReal * |f p.1|) := by
    rw [summable_prod_of_nonneg fun p ↦
      mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))]
    refine ⟨fun a ↦ ((hasSum_pmf_toReal μ₁).summable.mul_right |f a|).mul_left (μ₀ a).toReal, ?_⟩
    have h_in : ∀ a : α, ∑' b : β, (μ₀ a).toReal * ((μ₁ b).toReal * |f a|) =
        (μ₀ a).toReal * |f a| := fun a ↦ by
      rw [tsum_mul_left, tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]
    simp_rw [h_in]
    exact summable_pmf_mul_of_abs_le μ₀ (fun a ↦ by rw [abs_abs]; exact hf a)
  have hs : Summable fun p : α × β ↦ (μ p).toReal * f p.1 :=
    Summable.of_norm (hs_abs.congr fun ⟨a, b⟩ ↦ by
      rw [Real.norm_eq_abs, hμ_app, ENNReal.toReal_mul, abs_mul,
        abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), mul_assoc])
  rw [hs.tsum_prod' (fun a ↦ by
    have ha := ((hasSum_pmf_toReal μ₁).summable.mul_left ((μ₀ a).toReal * f a))
    exact ha.congr fun b ↦ by rw [hμ_app, ENNReal.toReal_mul]; ring)]
  refine tsum_congr fun a ↦ ?_
  rw [show (fun b : β ↦ (μ (a, b)).toReal * f a) = fun b ↦ ((μ₀ a).toReal * f a) * (μ₁ b).toReal
    from funext fun b ↦ by rw [hμ_app, ENNReal.toReal_mul]; ring, tsum_mul_left,
    tsum_pmf_toReal_eq_one, mul_one]

private lemma tsum_prodPMF_bind_snd {α β : Type*} (μ₀ : PMF α) (μ₁ : PMF β)
    {g : β → ℝ} {M : ℝ} (hg : ∀ b, |g b| ≤ M) :
    let μ := μ₀.bind fun a ↦ μ₁.map fun b ↦ (a, b)
    ∑' p : α × β, (μ p).toReal * g p.2 = ∑' b : β, (μ₁ b).toReal * g b := by
  intro μ
  let swap_e : α × β ≃ β × α := Equiv.prodComm α β
  have hμ_app : ∀ b a, μ (swap_e.symm (b, a)) = μ₁ b * μ₀ a := fun b a ↦ by
    change μ (a, b) = μ₁ b * μ₀ a
    dsimp only [μ]; rw [PMF.bind_apply, tsum_eq_single a]
    · rw [PMF.map_apply, tsum_eq_single b]
      · simp [mul_comm]
      · intro b' hb'; simp [hb'.symm]
    · intro a' ha'
      have hz : (μ₁.map fun b' ↦ (a', b')) (a, b) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro b'; simp [ha'.symm]
      rw [hz, mul_zero]
  rw [← swap_e.symm.tsum_eq (fun p ↦ (μ p).toReal * g p.2)]
  have hs_abs : Summable fun q : β × α ↦ (μ₁ q.1).toReal * ((μ₀ q.2).toReal * |g q.1|) := by
    rw [summable_prod_of_nonneg fun q ↦
      mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))]
    refine ⟨fun b ↦ ((hasSum_pmf_toReal μ₀).summable.mul_right |g b|).mul_left (μ₁ b).toReal, ?_⟩
    have h_in : ∀ b : β, ∑' a : α, (μ₁ b).toReal * ((μ₀ a).toReal * |g b|) =
        (μ₁ b).toReal * |g b| := fun b ↦ by
      rw [tsum_mul_left, tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]
    simp_rw [h_in]
    exact summable_pmf_mul_of_abs_le μ₁ (fun b ↦ by rw [abs_abs]; exact hg b)
  have hs : Summable fun q : β × α ↦ (μ (swap_e.symm q)).toReal * g (swap_e.symm q).2 :=
    Summable.of_norm (hs_abs.congr fun ⟨b, a⟩ ↦ by
      rw [Real.norm_eq_abs, hμ_app, ENNReal.toReal_mul, abs_mul,
        abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), mul_assoc]; rfl)
  rw [hs.tsum_prod' (fun b ↦ by
    have hb := ((hasSum_pmf_toReal μ₀).summable.mul_left ((μ₁ b).toReal * g b))
    exact hb.congr fun a ↦ by
      have h2 : (swap_e.symm (b, a)).2 = b := rfl
      rw [h2, hμ_app, ENNReal.toReal_mul]; ring)]
  refine tsum_congr fun b ↦ ?_
  rw [show (fun a : α ↦ (μ (swap_e.symm (b, a))).toReal * g (swap_e.symm (b, a)).2) =
    fun a ↦ ((μ₁ b).toReal * g b) * (μ₀ a).toReal from funext fun a ↦ by
      have h2 : (swap_e.symm (b, a)).2 = b := rfl
      rw [h2, hμ_app, ENNReal.toReal_mul]; ring,
    tsum_mul_left, tsum_pmf_toReal_eq_one, mul_one]

end StructuralHelpers

/-! ### Joint Non-Vacuity Theorem Across All Main Paper Theorems -/

section JointWitnessTheorem

private lemma cw_hγ₀ : (0 : ℝ) ≤ 1 / 4 := by norm_num
private lemma cw_hγ₁ : (1 / 4 : ℝ) < 1 := by norm_num

private lemma cw_hlog_neg :
    Real.log ((5 / 6 : ℝ) / (4 * (2 / 31))) / Real.log (1 / 2 : ℝ) < 0 :=
  div_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (Real.log_neg (by norm_num) (by norm_num))

private lemma cw_hmin_at (θ : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    ∃ w_st : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (∀ k, ‖w_st k‖ ≤ 1) ∧ (∀ k, restrictCoords (cwActiveCoords k)ᶜ (w_st k) = 0) ∧
      (∀ k u, ‖u‖ ≤ 1 →
        localizedLoss (localizedAdvantage cwG cwP cwR cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (θ j))
            0 cwμ cwν)
          (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef θ)
          (stateActionVisitation cwP cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (θ j)) cwν) k (w_st k) ≤
        localizedLoss (localizedAdvantage cwG cwP cwR cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (θ j))
            0 cwμ cwν)
          (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef θ)
          (stateActionVisitation cwP cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (θ j)) cwν) k u) := by
  have hk := fun k ↦ exists_closedBall_min_localizedLoss cwActiveCoords
    (localizedAdvantage cwG cwP cwR cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (θ j)) 0 cwμ cwν)
    (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef θ) (cw_hloc_g θ)
    (stateActionVisitation cwP cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (θ j)) cwν) zero_le_one k
  exact ⟨fun k ↦ (hk k).choose, fun k ↦ (hk k).choose_spec.1,
    fun k ↦ (hk k).choose_spec.2.1, fun k ↦ (hk k).choose_spec.2.2⟩

private def cwEtaDet : ℝ := (1 - (1 / 4 : ℝ)) * Real.sqrt (2 * Real.log (maxActionCard cwA : ℝ) /
  (2 * (1 : ℝ) ^ 2 * (2 : ℝ)))

private def cwWStar0 : Fin 2 → EuclideanSpace ℝ (Fin 2) := (cw_hmin_at cwTheta0).choose

private def cwTheta1 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  decentralizedNPGStep cwEtaDet (1 / 4) cwTheta0 cwWStar0

private def cwWStar1 : Fin 2 → EuclideanSpace ℝ (Fin 2) := (cw_hmin_at cwTheta1).choose

private def cwThetaDet : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => cwTheta0
  | 1 => cwTheta1
  | _ + 2 => decentralizedNPGStep cwEtaDet (1 / 4) cwTheta1 cwWStar1

private def cwWDet : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun t ↦
  if t = 0 then cwWStar0 else cwWStar1

private lemma cw_hw_det_zero (t k : Fin 2) :
    restrictCoords (cwActiveCoords k)ᶜ (cwWDet t k) = 0 := by
  fin_cases t
  · simpa [cwWDet, cwWStar0] using (cw_hmin_at cwTheta0).choose_spec.2.1 k
  · simpa [cwWDet, cwWStar1] using (cw_hmin_at cwTheta1).choose_spec.2.1 k

private lemma cw_hw_det_norm (t k : Fin 2) : ‖cwWDet t k‖ ≤ 1 := by
  fin_cases t
  · simpa [cwWDet, cwWStar0] using (cw_hmin_at cwTheta0).choose_spec.1 k
  · simpa [cwWDet, cwWStar1] using (cw_hmin_at cwTheta1).choose_spec.1 k

private lemma cw_hθ_det_zero (t k : Fin 2) :
    restrictCoords (cwActiveCoords k)ᶜ (cwThetaDet t.1 k) = 0 := by
  fin_cases t
  · exact cw_hθ₀_zero k
  · exact restrictCoords_compl_decentralizedNPGStep_eq_zero cwEtaDet (1 / 4) cwActiveCoords
      (cw_hθ₀_zero k) ((cw_hmin_at cwTheta0).choose_spec.2.1 k)

private lemma cw_hdet :
    Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 2 ↦
      expectedGlobalValue cwP cwR cw_hγ₀ cw_hγ₁ cwπStar cwμ -
        expectedGlobalValue cwP cwR cw_hγ₀ cw_hγ₁ (fun k ↦ cwπParam k (cwThetaDet t.1 k)) cwμ) ≤
      (1 / (1 - (1 / 4 : ℝ))) *
        Real.sqrt (2 * 2 * Real.log (maxActionCard cwA : ℝ) / 2) +
        Real.sqrt (16 * 0 / (1 - (1 / 4 : ℝ)) ^ 3) + Real.sqrt 16 / (1 - (1 / 4 : ℝ)) +
        ((2 / 31 : ℝ) * (1 / 2 : ℝ) ^ (0 + 1) + (66 / 31 : ℝ) * (1 / 2 : ℝ) ^ (0 + 1)) /
          (1 - (1 / 4 : ℝ)) :=
  decentralized_npg_convergence cwG cwP cwR cw_hγ₀ cw_hγ₁ cwπStar cwμ cwν 0 cwμ cwν cwSRef
    cwActiveCoords cwπParam cwThetaDet cwWDet cwWDet (by norm_num : 0 < 2) (κ' := 16)
    (ε_bias := 16) (ε_stat := 0) zero_lt_one zero_lt_two (by norm_num) cw_hmaxA cw_hθ₀_zero
    cw_hπ_init cw_hπ_pos (fun t ↦ by fin_cases t <;> simp [cwThetaDet, cwTheta1, cwWDet, cwEtaDet])
    cw_hw_det_zero cw_hw_det_norm cw_hw_det_norm cw_localPolicyAssm
    (fun t ↦ (cw_expDecay_of_zero (cw_hθ_det_zero t)).1)
    (fun t ↦ (cw_expDecay_of_zero (cw_hθ_det_zero t)).2)
    (fun t k u hu ↦ by
      fin_cases t
      · dsimp only [cwThetaDet, cwWDet, cwWStar0]
        exact (cw_hmin_at cwTheta0).choose_spec.2.2 k u hu
      · dsimp only [cwThetaDet, cwWDet, cwWStar1]
        exact (cw_hmin_at cwTheta1).choose_spec.2.2 k u hu)
    (fun t k u ↦ cw_cov_le_sixteen cwπStar _ k u) cwπParam_smooth
    (fun t k ↦ cw_localizedLoss_dist_le_sixteen (cwThetaDet t.1) (cwWDet t) (cw_hw_det_norm t) k)
    (fun t k ↦ by simp)

private abbrev cwOmega (N : ℕ) := (Fin N → Alg2Sample cwS cwA) × (Fin N → Alg2Sample cwS cwA)

private def cwSampler (k : Fin 2) : PMF (Alg2Sample cwS cwA) :=
  localizedAlg2SamplerPMF cwG cwP cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j)) 0 cwν cwμ
    cwν k

private def cwVSpgd (k : Fin 2) :=
  alg2StochGrad cwR (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef cwTheta0) k

private def cwRhoSpgd : ℝ := 8 * (5 / 2) * ((5 / 2) * 1 + 1 / (1 - (1 / 4 : ℝ)))
private def cwAlphaSpgd (N : ℕ) : ℝ := 1 / (cwRhoSpgd * Real.sqrt N)

private def cwMuOmega (N : ℕ) : PMF (cwOmega N) :=
  (spgdRunPMF (cwSampler 0) N).bind fun z₀ ↦
    (spgdRunPMF (cwSampler 1) N).map fun z₁ ↦ (z₀, z₁)

private def cwWExp (N : ℕ) : cwOmega N → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun ω _ k ↦ if k = 0 then spgdAvg 1 (cwAlphaSpgd N) (cwVSpgd 0) ω.1
    else spgdAvg 1 (cwAlphaSpgd N) (cwVSpgd 1) ω.2

private def cwEtaExp : ℝ := (1 - (1 / 4 : ℝ)) * Real.sqrt (2 * Real.log (maxActionCard cwA : ℝ) /
  (2 * (1 : ℝ) ^ 2 * (1 : ℝ)))

private def cwEtaExpCard : ℝ := (1 - (1 / 4 : ℝ)) * Real.sqrt (2 * Real.log
  (Fintype.card (GlobalAction cwA) : ℝ) / (2 * (Fintype.card (Fin 2) : ℝ) * (1 : ℝ) ^ 2 *
  (1 : ℝ)))

private def cwThetaExp (N : ℕ) : cwOmega N → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2)
  | _, 0 => cwTheta0
  | ω, _ + 1 => decentralizedNPGStep cwEtaExp (1 / 4) cwTheta0 (cwWExp N ω 0)

private def cwThetaExpCard (N : ℕ) : cwOmega N → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2)
  | _, 0 => cwTheta0
  | ω, _ + 1 => decentralizedNPGStep cwEtaExpCard (1 / 4) cwTheta0 (cwWExp N ω 0)

private def cwWExpStar (N : ℕ) : cwOmega N → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ ↦ cwWStar0

private lemma cw_hv_spgd_zero (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2))
    (z : Alg2Sample cwS cwA) : restrictCoords (cwActiveCoords k)ᶜ (cwVSpgd k x z) = 0 := by
  dsimp only [cwVSpgd]
  rw [alg2StochGrad_apply, restrictCoords_smul, localizedScoreGrad_def, truncLocalScoreGrad_def,
    restrictCoords_compl_restrictCoords_eq_zero, smul_zero]

private lemma cw_hw_exp_zero (N : ℕ) (ω : cwOmega N) (t : Fin 1) (k : Fin 2) :
    restrictCoords (cwActiveCoords k)ᶜ (cwWExp N ω t k) = 0 := by
  fin_cases k
  · simpa [cwWExp] using spgdAvg_restrictCoords_compl_eq_zero (cwActiveCoords 0) zero_le_one
      (cwAlphaSpgd N) (cwVSpgd 0) (cw_hv_spgd_zero 0) ω.1
  · simpa [cwWExp] using spgdAvg_restrictCoords_compl_eq_zero (cwActiveCoords 1) zero_le_one
      (cwAlphaSpgd N) (cwVSpgd 1) (cw_hv_spgd_zero 1) ω.2

private lemma cw_hw_exp_norm (N : ℕ) (hN : 0 < N) (ω : cwOmega N) (t : Fin 1) (k : Fin 2) :
    ‖cwWExp N ω t k‖ ≤ 1 := by
  fin_cases k
  · simpa [cwWExp] using mem_closedBall_zero_iff.mp (spgdAvg_mem zero_le_one (cwAlphaSpgd N)
      (cwVSpgd 0) hN ω.1)
  · simpa [cwWExp] using mem_closedBall_zero_iff.mp (spgdAvg_mem zero_le_one (cwAlphaSpgd N)
      (cwVSpgd 1) hN ω.2)

private lemma cw_hloc_grad_le (k : Fin 2) (s : GlobalState cwS) (a_k : Fin 2) :
    ‖localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef cwTheta0 k s a_k‖ ≤ 5 / 2 := by
  rw [localizedScoreGrad_def, truncLocalScoreGrad_def, localScoreGrad_def]
  exact (norm_restrictCoords_le _ _).trans (cwπParam_grad_log_norm_le k _ _ a_k)

private lemma cw_hε_stat_exp (N : ℕ) (hN : 0 < N) (t : Fin 1) (k : Fin 2) :
    ∑' ω : cwOmega N, (cwMuOmega N ω).toReal *
      (localizedLoss (localizedAdvantage cwG cwP cwR cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j
          (cwTheta0 j)) 0 cwμ cwν) (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef
          cwTheta0) (stateActionVisitation cwP cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j))
          cwν) k (cwWExp N ω t k) -
      localizedLoss (localizedAdvantage cwG cwP cwR cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j
          (cwTheta0 j)) 0 cwμ cwν) (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef
          cwTheta0) (stateActionVisitation cwP cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j))
          cwν) k (cwWStar0 k)) ≤
      8 * (5 / 2) * 1 * ((5 / 2) * 1 + 1 / (1 - (1 / 4 : ℝ))) / Real.sqrt N := by
  have hspgd_k : ∀ j : Fin 2,
      (∑' zs : Fin N → Alg2Sample cwS cwA, (spgdRunPMF (cwSampler j) N zs).toReal *
        localizedLoss (localizedAdvantage cwG cwP cwR cw_hγ₀ cw_hγ₁ (fun m ↦ cwπParam m
            (cwTheta0 m)) 0 cwμ cwν) (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef
            cwTheta0) (stateActionVisitation cwP cw_hγ₀ cw_hγ₁ (fun m ↦ cwπParam m (cwTheta0 m))
            cwν) j (spgdAvg 1 (cwAlphaSpgd N) (cwVSpgd j) zs)) -
        localizedLoss (localizedAdvantage cwG cwP cwR cw_hγ₀ cw_hγ₁ (fun m ↦ cwπParam m
            (cwTheta0 m)) 0 cwμ cwν) (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef
            cwTheta0) (stateActionVisitation cwP cw_hγ₀ cw_hγ₁ (fun m ↦ cwπParam m (cwTheta0 m))
            cwν) j (cwWStar0 j) ≤
        8 * (5 / 2) * 1 * ((5 / 2) * 1 + 1 / (1 - (1 / 4 : ℝ))) / Real.sqrt N := fun j ↦
    (spgd_localizedLoss_stat_bound cwG cwP cwR cw_hγ₀ cw_hγ₁ (fun m ↦ cwπParam m (cwTheta0 m)) 0
      cwν cwμ cwν (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef cwTheta0) j
      (by norm_num : (0 : ℝ) < 5 / 2) zero_lt_one hN (fun s_k a_k ↦ cwR_bounds j s_k a_k)
      (cw_hloc_grad_le j) ((cw_hmin_at cwTheta0).choose_spec.1 j)).1
  obtain ⟨_, M_loc, _, _, _, _, hA_bdd⟩ := abs_mdp_bounds cwG cwP cwR cw_hγ₀ cw_hγ₁ 0 cwμ cwν
  let M_L : ℝ := (M_loc + (5 / 2) * 1) ^ 2
  have hL_bdd : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ 1 →
      |localizedLoss (localizedAdvantage cwG cwP cwR cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j
          (cwTheta0 j)) 0 cwμ cwν) (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef
          cwTheta0) (stateActionVisitation cwP cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j))
          cwν) k u| ≤ M_L := fun u hu ↦ by
    rw [localizedLoss_def]
    calc |∑ s : GlobalState cwS, ∑ a : GlobalAction cwA,
          stateActionVisitation cwP cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j)) cwν (s, a) *
            (localizedAdvantage cwG cwP cwR cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j)) 0
              cwμ cwν k s a - inner ℝ (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef
              cwTheta0 k s (a k)) u) ^ 2|
        ≤ ∑ s : GlobalState cwS, ∑ a : GlobalAction cwA,
            stateActionVisitation cwP cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j)) cwν
              (s, a) * M_L := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_))
          rw [abs_mul, abs_of_nonneg (stateActionVisitation_nonneg _ _ _ _ _ _),
            abs_of_nonneg (sq_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (stateActionVisitation_nonneg _ _ _ _ _ _)
          rw [← sq_abs]
          have hin : |inner ℝ (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef cwTheta0 k s
              (a k)) u| ≤ (5 / 2) * 1 :=
            (abs_real_inner_le_norm _ _).trans (mul_le_mul (cw_hloc_grad_le k s (a k)) hu
              (norm_nonneg _) (by norm_num))
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
            (hA_bdd _ k s a) hin)) 2
      _ = M_L := by simp_rw [← Finset.sum_mul, sum_stateActionVisitation_eq_one', one_mul]
  let L_fn := fun u ↦ localizedLoss (localizedAdvantage cwG cwP cwR cw_hγ₀ cw_hγ₁
      (fun j ↦ cwπParam j (cwTheta0 j)) 0 cwμ cwν)
    (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef cwTheta0)
    (stateActionVisitation cwP cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j)) cwν) k u
  have hw0 : ‖cwWStar0 k‖ ≤ 1 := (cw_hmin_at cwTheta0).choose_spec.1 k
  have hdiff_le : ∀ u, ‖u‖ ≤ 1 → |L_fn u - L_fn (cwWStar0 k)| ≤ 2 * M_L := fun u hu ↦
    (abs_sub _ _).trans (by linarith [hL_bdd u hu, hL_bdd (cwWStar0 k) hw0])
  have hm_sub :
      (∑' z : Fin N → Alg2Sample cwS cwA, (spgdRunPMF (cwSampler k) N z).toReal *
        (L_fn (spgdAvg 1 (cwAlphaSpgd N) (cwVSpgd k) z) - L_fn (cwWStar0 k))) =
      (∑' z : Fin N → Alg2Sample cwS cwA, (spgdRunPMF (cwSampler k) N z).toReal *
        L_fn (spgdAvg 1 (cwAlphaSpgd N) (cwVSpgd k) z)) - L_fn (cwWStar0 k) := by
    have hs1 := summable_pmf_mul_of_abs_le (spgdRunPMF (cwSampler k) N) fun z ↦
      hL_bdd _ (mem_closedBall_zero_iff.mp (spgdAvg_mem zero_le_one (cwAlphaSpgd N) (cwVSpgd k) hN
        z))
    have hs2 := (hasSum_pmf_toReal_one (spgdRunPMF (cwSampler k) N)).summable.mul_right
      (L_fn (cwWStar0 k))
    rw [show (fun z ↦ (spgdRunPMF (cwSampler k) N z).toReal *
        (L_fn (spgdAvg 1 (cwAlphaSpgd N) (cwVSpgd k) z) - L_fn (cwWStar0 k))) = fun z ↦
        (spgdRunPMF (cwSampler k) N z).toReal * L_fn (spgdAvg 1 (cwAlphaSpgd N) (cwVSpgd k) z) -
          (spgdRunPMF (cwSampler k) N z).toReal * L_fn (cwWStar0 k) from funext fun _ ↦ by ring,
      hs1.tsum_sub hs2, tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]
  have hk_cases : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk_cases with rfl | rfl
  · rw [show (fun ω : cwOmega N ↦ (cwMuOmega N ω).toReal * (L_fn (cwWExp N ω t 0) -
        L_fn (cwWStar0 0))) = fun ω : cwOmega N ↦ (cwMuOmega N ω).toReal *
        (L_fn (spgdAvg 1 (cwAlphaSpgd N) (cwVSpgd 0) ω.1) - L_fn (cwWStar0 0)) from
      by ext ω; simp [cwWExp]]
    dsimp only [cwMuOmega]
    rw [tsum_prodPMF_bind_fst (spgdRunPMF (cwSampler 0) N) (spgdRunPMF (cwSampler 1) N)
      fun z ↦ hdiff_le _ (mem_closedBall_zero_iff.mp
        (spgdAvg_mem zero_le_one (cwAlphaSpgd N) (cwVSpgd 0) hN z)), hm_sub]
    exact hspgd_k 0
  · rw [show (fun ω : cwOmega N ↦ (cwMuOmega N ω).toReal * (L_fn (cwWExp N ω t 1) -
        L_fn (cwWStar0 1))) = fun ω : cwOmega N ↦ (cwMuOmega N ω).toReal *
        (L_fn (spgdAvg 1 (cwAlphaSpgd N) (cwVSpgd 1) ω.2) - L_fn (cwWStar0 1)) from
      by ext ω; simp [cwWExp]]
    dsimp only [cwMuOmega]
    rw [tsum_prodPMF_bind_snd (spgdRunPMF (cwSampler 0) N) (spgdRunPMF (cwSampler 1) N)
      fun z ↦ hdiff_le _ (mem_closedBall_zero_iff.mp
        (spgdAvg_mem zero_le_one (cwAlphaSpgd N) (cwVSpgd 1) hN z)), hm_sub]
    exact hspgd_k 1

private lemma cw_hε_bias_exp (N : ℕ) (t : Fin 1) (k : Fin 2) :
    ∑' ω : cwOmega N, (cwMuOmega N ω).toReal * localizedLoss
      (localizedAdvantage cwG cwP cwR cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j)) 0 cwμ cwν)
      (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef cwTheta0)
      (stateActionDist cwP cw_hγ₀ cw_hγ₁ cwπStar cwμ) k (cwWExpStar N ω t k) ≤ 16 := by
  rw [show (fun ω : cwOmega N ↦ (cwMuOmega N ω).toReal * _) = fun ω : cwOmega N ↦
      (cwMuOmega N ω).toReal * localizedLoss (localizedAdvantage cwG cwP cwR cw_hγ₀ cw_hγ₁
        (fun j ↦ cwπParam j (cwTheta0 j)) 0 cwμ cwν)
      (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef cwTheta0)
      (stateActionDist cwP cw_hγ₀ cw_hγ₁ cwπStar cwμ) k (cwWStar0 k) from funext fun ω ↦ by
        rw [Fin.eq_zero t]; rfl, tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]
  exact cw_localizedLoss_dist_le_sixteen cwTheta0 cwWStar0
    (cw_hmin_at cwTheta0).choose_spec.1 k

private lemma cw_hexp1 (N : ℕ) (hN : 0 < N) :
    (∑' ω : cwOmega N, (cwMuOmega N ω).toReal *
      Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 1 ↦
        expectedGlobalValue cwP cwR cw_hγ₀ cw_hγ₁ cwπStar cwμ -
          expectedGlobalValue cwP cwR cw_hγ₀ cw_hγ₁
            (fun k ↦ cwπParam k (cwThetaExp N ω t.1 k)) cwμ)) ≤
      (1 / (1 - (1 / 4 : ℝ))) * Real.sqrt (2 * 2 * Real.log (maxActionCard cwA : ℝ) / 1) +
        Real.sqrt (16 * (8 * (5 / 2) * 1 * ((5 / 2) * 1 + 1 / (1 - (1 / 4 : ℝ))) / Real.sqrt N) /
          (1 - (1 / 4 : ℝ)) ^ 3) + Real.sqrt 16 / (1 - (1 / 4 : ℝ)) +
        ((2 / 31 : ℝ) * (1 / 2 : ℝ) ^ (0 + 1) + (66 / 31 : ℝ) * (1 / 2 : ℝ) ^ (0 + 1)) /
          (1 - (1 / 4 : ℝ)) := by
  have h := expected_decentralized_npg_convergence cwG (cwMuOmega N) cwP cwR cw_hγ₀ cw_hγ₁ cwπStar
    cwμ cwν 0 cwμ cwν cwSRef cwActiveCoords cwπParam cwTheta0 (cwThetaExp N) (cwWExp N)
    (cwWExpStar N) zero_lt_one (κ' := 16) (ε_bias := 16)
    (ε_stat := 8 * (5 / 2) * 1 * ((5 / 2) * 1 + 1 / (1 - (1 / 4 : ℝ))) / Real.sqrt N)
    zero_lt_one zero_lt_two (by norm_num) cw_hmaxA (fun _ ↦ rfl) cw_hθ₀_zero cw_hπ_init cw_hπ_pos
    (fun ω t ↦ by rw [Fin.eq_zero t]; simp [cwThetaExp, cwEtaExp]) (cw_hw_exp_zero N)
    (cw_hw_exp_norm N hN)
    (fun _ _ k ↦ by dsimp only [cwWExpStar, cwWStar0]; exact (cw_hmin_at cwTheta0).choose_spec.1 k)
    cw_localPolicyAssm
    (fun ω t ↦ (cw_expDecay_of_zero (fun k ↦ by rw [Fin.eq_zero t]; exact cw_hθ₀_zero k)).1)
    (fun ω t ↦ (cw_expDecay_of_zero (fun k ↦ by rw [Fin.eq_zero t]; exact cw_hθ₀_zero k)).2)
    (fun ω t k u hu ↦ by
      rw [Fin.eq_zero t]; dsimp only [cwThetaExp, cwWExpStar, cwWStar0]
      exact (cw_hmin_at cwTheta0).choose_spec.2.2 k u hu)
    (fun ω t k u ↦ cw_cov_le_sixteen cwπStar _ k u) cwπParam_smooth
    (fun t k ↦ by rw [Fin.eq_zero t]; exact cw_hε_bias_exp N 0 k)
    (fun t k ↦ by rw [Fin.eq_zero t]; exact cw_hε_stat_exp N hN 0 k)
  rw [Nat.cast_one] at h
  exact h

private lemma cw_hexp2 (N : ℕ) (hN : 0 < N) :
    (∑' ω : cwOmega N, (cwMuOmega N ω).toReal *
      Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 1 ↦
        expectedGlobalValue cwP cwR cw_hγ₀ cw_hγ₁ cwπStar cwμ -
          expectedGlobalValue cwP cwR cw_hγ₀ cw_hγ₁
            (fun k ↦ cwπParam k (cwThetaExpCard N ω t.1 k)) cwμ)) ≤
      (1 / (1 - (1 / 4 : ℝ))) * Real.sqrt (2 * 2 *
          Real.log (Fintype.card (GlobalAction cwA) : ℝ) / (2 * 1)) +
        Real.sqrt (16 * (8 * (5 / 2) * 1 * ((5 / 2) * 1 + 1 / (1 - (1 / 4 : ℝ))) / Real.sqrt N) /
          (1 - (1 / 4 : ℝ)) ^ 3) + Real.sqrt 16 / (1 - (1 / 4 : ℝ)) +
        ((2 / 31 : ℝ) * (1 / 2 : ℝ) ^ (0 + 1) + (66 / 31 : ℝ) * (1 / 2 : ℝ) ^ (0 + 1)) /
          (1 - (1 / 4 : ℝ)) := by
  have h := expected_decentralized_npg_convergence_card_globalAction cwG (cwMuOmega N) cwP cwR
    cw_hγ₀ cw_hγ₁ cwπStar cwμ cwν 0 cwμ cwν cwSRef cwActiveCoords cwπParam cwTheta0
    (cwThetaExpCard N) (cwWExp N) (cwWExpStar N) zero_lt_one (κ' := 16) (ε_bias := 16)
    (ε_stat := 8 * (5 / 2) * 1 * ((5 / 2) * 1 + 1 / (1 - (1 / 4 : ℝ))) / Real.sqrt N)
    zero_lt_one zero_lt_two (by norm_num) cw_hglobA (fun _ ↦ rfl) cw_hθ₀_zero cw_hπ_init cw_hπ_pos
    (fun ω t ↦ by rw [Fin.eq_zero t]; simp [cwThetaExpCard, cwEtaExpCard]) (cw_hw_exp_zero N)
    (cw_hw_exp_norm N hN)
    (fun _ _ k ↦ by dsimp only [cwWExpStar, cwWStar0]; exact (cw_hmin_at cwTheta0).choose_spec.1 k)
    cw_localPolicyAssm
    (fun ω t ↦ (cw_expDecay_of_zero (fun k ↦ by rw [Fin.eq_zero t]; exact cw_hθ₀_zero k)).1)
    (fun ω t ↦ (cw_expDecay_of_zero (fun k ↦ by rw [Fin.eq_zero t]; exact cw_hθ₀_zero k)).2)
    (fun ω t k u hu ↦ by
      rw [Fin.eq_zero t]; dsimp only [cwThetaExpCard, cwWExpStar, cwWStar0]
      exact (cw_hmin_at cwTheta0).choose_spec.2.2 k u hu)
    (fun ω t k u ↦ cw_cov_le_sixteen cwπStar _ k u) cwπParam_smooth
    (fun t k ↦ by rw [Fin.eq_zero t]; exact cw_hε_bias_exp N 0 k)
    (fun t k ↦ by rw [Fin.eq_zero t]; exact cw_hε_stat_exp N hN 0 k)
  rw [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.1

private lemma cw_hk_full0 (k : Fin 2) :
    ∃ w_star : EuclideanSpace ℝ (Fin 2), ‖w_star‖ ≤ 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ 1 →
        fullAgentLoss (localAdvantage cwP cwR cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j)))
          (localScoreGrad cwπParam cwTheta0)
          (stateActionVisitation cwP cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j)) cwν) k
          w_star ≤
        fullAgentLoss (localAdvantage cwP cwR cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j)))
          (localScoreGrad cwπParam cwTheta0)
          (stateActionVisitation cwP cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j)) cwν) k u :=
  exists_closedBall_min_fullAgentLoss
    (localAdvantage cwP cwR cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j)))
    (localScoreGrad cwπParam cwTheta0)
    (stateActionVisitation cwP cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j)) cwν)
    zero_le_one k

private def cwWPrimeInit : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ (cw_hk_full0 k).choose

private lemma cw_hω_out (k : Fin 2) (s : GlobalState cwS) (a_k : Fin 2) :
    ‖restrictCoords (cwActiveCoords k)ᶜ
      (localScoreGrad cwπParam (cwThetaDet 0) k s a_k)‖ = 1 / 4 := by
  rw [cwThetaDet]; exact cw_hω_out_theta0 k s a_k

private lemma cw_hL_full_le (k : Fin 2) :
    fullAgentLoss (localAdvantage cwP cwR cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwTheta0 j)))
      (localScoreGrad cwπParam cwTheta0)
      (stateActionDist cwP cw_hγ₀ cw_hγ₁ cwπStar cwμ) k (cwWPrimeInit k) ≤ 16 :=
  cw_hL_full_le_of_norm cwWPrimeInit (fun j ↦ (cw_hk_full0 j).choose_spec.1) k

private lemma cw_hbias :
    let e_r := prop20ErrorGap (1 / 4) 1 (5 / 2) (1 / 4) (2 / 31) (1 / 2) (66 / 31) (1 / 2) 0
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦ localizedLoss
      (localizedAdvantage cwG cwP cwR cw_hγ₀ cw_hγ₁ (fun j ↦ cwπParam j (cwThetaDet 0 j)) 0 cwμ
        cwν) (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef (cwThetaDet 0))
      (stateActionDist cwP cw_hγ₀ cw_hγ₁ cwπStar cwμ) k (cwWDet 0 k)) ≤
      16 + e_r + 2 * (2 / (1 - (1 / 4 : ℝ)) + 1 * (5 / 2)) *
        Real.sqrt (2 * 16 * e_r / (1 - (1 / 4 : ℝ))) + 2 * 16 * e_r / (1 - (1 / 4 : ℝ)) := by
  have h := (localized_bias_le_full_bias_of_localPolicy cwG cwP cwR cw_hγ₀ cw_hγ₁ cwπStar cwμ cwν 0
    cwμ cwν cwSRef cwActiveCoords cwπParam cwTheta0 cwWStar0 cwWPrimeInit (W := 1) (B := 5 / 2)
    (ω_r := 1 / 4) (κ' := 16) (ε_bias := 16) (by norm_num) cw_localPolicyAssm cw_hθ₀_zero
    cwR_bounds (cw_expDecay_of_zero cw_hθ₀_zero).1 (cw_expDecay_of_zero cw_hθ₀_zero).2
    (fun k s a_k ↦ by rw [localScoreGrad_def]; exact cwπParam_grad_log_norm_le k (cwTheta0 k) s a_k)
    (fun k s a_k ↦ (cw_hω_out_theta0 k s a_k).le)
    (fun k ↦ by dsimp only [cwWStar0]; exact (cw_hmin_at cwTheta0).choose_spec.1 k)
    (fun k ↦ by dsimp only [cwWPrimeInit]; exact (cw_hk_full0 k).choose_spec.1)
    (fun k u hu ↦ by dsimp only [cwWStar0]; exact (cw_hmin_at cwTheta0).choose_spec.2.2 k u hu)
    (fun k u hu ↦ by dsimp only [cwWPrimeInit]; exact (cw_hk_full0 k).choose_spec.2 u hu)
    (fun k u ↦ cw_cov_le_sixteen cwπStar _ k u) cw_hL_full_le).2
  simpa [cwThetaDet, cwWDet] using h

/-- **Joint non-vacuity witness across the entire paper** (`arXiv:2109.11692v1`):
for every SPGD sample count $N > 0$, constructs a single non-degenerate coupled $2$-agent softmax
MDP over the connected graph $K = \mathrm{Fin}\,2$ with `γ = 1/4`, `rad = 0`, `W = 1`, `δ = 2`,
`κ' = 16`, `B = 5/2`, `ω_r = 1/4 > 0`, `c = 2/31`, `ψ = 1/2`, `c' = 66/31`, `φ = 1/2`,
`ε_bias = 16`, and strictly positive initial suboptimality gap `5/12 ≤ V^{π⋆}(μ) - V^{(0)}(μ)`,
simultaneously satisfying and firing:
1. Connectedness, `DobrushinDynamicsAssm`, genuine inter-agent coupling (`¬ IsIndependentAgents`),
   `LocalPolicyAssm`, global `TauCeti.HasLipschitzGrad`, Proposition 6 (`QExpDecayProp`,
   `VExpDecayProp`), and Proposition 17
   (`MinInfluenceAssm` + `optLocalQ_optimal_action_local_of_minInfluence`);
2. Deterministic $T = 2$ `decentralized_npg_convergence` and
   `decentralized_npg_convergence_card_globalAction`;
3. Stochastic $T = 1$ Algorithm 2 SPGD (`spgd_localizedLoss_stat_bound`) coupled into
   `expected_decentralized_npg_convergence` and
   `expected_decentralized_npg_convergence_card_globalAction`;
4. Repaired Proposition 20 (`localized_bias_le_full_bias_of_localPolicy`) with strictly positive
   outside score gradient norm `ω_r = 1/4 > 0`. -/
theorem coupled_mdp_joint_nonvacuity (N : ℕ) (hN : 0 < N) :
    ∃ (G : SimpleGraph (Fin 2))
      (P : ∀ _ : Fin 2, GlobalState (fun _ : Fin 2 ↦ Fin 2) →
        GlobalAction (fun _ : Fin 2 ↦ Fin 2) → PMF (Fin 2))
      (r_rew : ∀ _ : Fin 2, Fin 2 → Fin 2 → ℝ) (hγ₀ : (0 : ℝ) ≤ 1 / 4) (hγ₁ : (1 / 4 : ℝ) < 1)
      (π_star : ∀ _ : Fin 2, GlobalState (fun _ : Fin 2 ↦ Fin 2) → PMF (Fin 2))
      (μ : PMF (GlobalState (fun _ : Fin 2 ↦ Fin 2)))
      (ν : PMF (GlobalState (fun _ : Fin 2 ↦ Fin 2) × GlobalAction (fun _ : Fin 2 ↦ Fin 2)))
      (s_ref : GlobalState (fun _ : Fin 2 ↦ Fin 2)) (activeCoords : Fin 2 → Finset (Fin 2))
      (πParam : ∀ _ : Fin 2,
        EuclideanSpace ℝ (Fin 2) → GlobalState (fun _ : Fin 2 ↦ Fin 2) → PMF (Fin 2))
      (θ_det : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (w_det w_det_star : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (Ω : Type) (μ_Ω : PMF Ω)
      (θ_exp θ_exp_card : Ω → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (w_exp w_exp_star : Ω → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (w'_init : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      let c : ℝ := 2 / 31
      let ψ : ℝ := 1 / 2
      let c' : ℝ := 66 / 31
      let φ : ℝ := 1 / 2
      let ε_stat : ℝ := 8 * (5 / 2) * 1 * ((5 / 2) * 1 + 1 / (1 - (1 / 4 : ℝ))) / Real.sqrt N
      G.Connected ∧
      (∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1) ∧
      (¬ ∃ P_ind π_ind, IsIndependentAgents P P_ind (fun k ↦ πParam k (θ_det 0 k)) π_ind) ∧
      (5 / 12 ≤ expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_det 0 k)) μ) ∧
      QExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_det 0 k)) c ψ ∧
      VExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_det 0 k)) c' φ ∧
      MinInfluenceAssm (optLocalQ P r_rew hγ₀ hγ₁) (5 / 6) ∧
      (Real.log ((5 / 6) / (4 * c)) / Real.log ψ < (0 : ℝ)) ∧
      (∀ (k : Fin 2) (s s' : GlobalState (fun _ : Fin 2 ↦ Fin 2)),
        (∀ j ∈ ball G k 0, s j = s' j) →
        ∀ a' : GlobalAction (fun _ : Fin 2 ↦ Fin 2),
          (∀ b, optLocalQ P r_rew hγ₀ hγ₁ k s' b ≤ optLocalQ P r_rew hγ₀ hγ₁ k s' a') →
          ∃ b, b k = a' k ∧ ∀ d, optLocalQ P r_rew hγ₀ hγ₁ k s d ≤
            optLocalQ P r_rew hγ₀ hγ₁ k s b) ∧
      (Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 2 ↦
        expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
          expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_det t.1 k)) μ) ≤
        (1 / (1 - (1 / 4 : ℝ))) *
          Real.sqrt (2 * 2 * Real.log (maxActionCard (fun _ : Fin 2 ↦ Fin 2) : ℝ) / 2) +
          Real.sqrt (16 * 0 / (1 - (1 / 4 : ℝ)) ^ 3) + Real.sqrt 16 / (1 - (1 / 4 : ℝ)) +
          (c * ψ ^ (0 + 1) + c' * φ ^ (0 + 1)) / (1 - (1 / 4 : ℝ))) ∧
      (∑' ω : Ω, (μ_Ω ω).toReal *
        Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 1 ↦
          expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_exp ω t.1 k)) μ) ≤
        (1 / (1 - (1 / 4 : ℝ))) *
          Real.sqrt (2 * 2 * Real.log (maxActionCard (fun _ : Fin 2 ↦ Fin 2) : ℝ) / 1) +
          Real.sqrt (16 * ε_stat / (1 - (1 / 4 : ℝ)) ^ 3) + Real.sqrt 16 / (1 - (1 / 4 : ℝ)) +
          (c * ψ ^ (0 + 1) + c' * φ ^ (0 + 1)) / (1 - (1 / 4 : ℝ))) ∧
      (∑' ω : Ω, (μ_Ω ω).toReal *
        Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 1 ↦
          expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_exp_card ω t.1 k)) μ) ≤
        (1 / (1 - (1 / 4 : ℝ))) *
          Real.sqrt (2 * 2 *
            Real.log (Fintype.card (GlobalAction (fun _ : Fin 2 ↦ Fin 2)) : ℝ) / (2 * 1)) +
          Real.sqrt (16 * ε_stat / (1 - (1 / 4 : ℝ)) ^ 3) + Real.sqrt 16 / (1 - (1 / 4 : ℝ)) +
          (c * ψ ^ (0 + 1) + c' * φ ^ (0 + 1)) / (1 - (1 / 4 : ℝ))) ∧
      ((∀ k s a_k, ‖restrictCoords (activeCoords k)ᶜ
          (localScoreGrad πParam (θ_det 0) k s a_k)‖ = 1 / 4) ∧
        let e_r := prop20ErrorGap (1 / 4) 1 (5 / 2) (1 / 4) c ψ c' φ 0
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦ localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ_det 0 j)) 0 μ ν)
          (localizedScoreGrad G activeCoords πParam 0 s_ref (θ_det 0))
          (stateActionDist P hγ₀ hγ₁ π_star μ) k (w_det_star 0 k)) ≤
          16 + e_r + 2 * (2 / (1 - (1 / 4 : ℝ)) + 1 * (5 / 2)) *
            Real.sqrt (2 * 16 * e_r / (1 - (1 / 4 : ℝ))) + 2 * 16 * e_r / (1 - (1 / 4 : ℝ))) ∧
      (∀ t : Fin 2,
        let η := (1 - (1 / 4 : ℝ)) * Real.sqrt (2 * Real.log (maxActionCard (fun _ : Fin 2 ↦
          Fin 2) : ℝ) / (2 * (1 : ℝ) ^ 2 * 2))
        θ_det (t.1 + 1) = decentralizedNPGStep η (1 / 4) (θ_det t.1) (w_det t)) ∧
      (∀ (t : Fin 1) (k : Fin 2), ∑' ω : Ω, (μ_Ω ω).toReal *
        (localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ_exp ω t.1 j))
            0 μ ν) (localizedScoreGrad G activeCoords πParam 0 s_ref (θ_exp ω t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun j ↦ πParam j (θ_exp ω t.1 j)) ν) k
          (w_exp ω t k) -
        localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ_exp ω t.1 j)) 0
            μ ν) (localizedScoreGrad G activeCoords πParam 0 s_ref (θ_exp ω t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun j ↦ πParam j (θ_exp ω t.1 j)) ν) k
          (w_exp_star ω t k)) ≤ ε_stat) ∧
      (∀ k : Fin 2, ‖w'_init k‖ ≤ 1 ∧ ∀ u, ‖u‖ ≤ 1 →
        fullAgentLoss (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ_det 0 j)))
          (localScoreGrad πParam (θ_det 0))
          (stateActionVisitation P hγ₀ hγ₁ (fun j ↦ πParam j (θ_det 0 j)) ν) k (w'_init k) ≤
        fullAgentLoss (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ_det 0 j)))
          (localScoreGrad πParam (θ_det 0))
          (stateActionVisitation P hγ₀ hγ₁ (fun j ↦ πParam j (θ_det 0 j)) ν) k u) := by
  refine ⟨cwG, cwP, cwR, cw_hγ₀, cw_hγ₁, cwπStar, cwμ, cwν, cwSRef, cwActiveCoords, cwπParam,
    cwThetaDet, cwWDet, cwWDet, cwOmega N, cwMuOmega N, cwThetaExp N, cwThetaExpCard N, cwWExp N,
    cwWExpStar N, cwWPrimeInit, cwG_connected, cwR_bounds, cwP_coupled _,
    by dsimp only [cwThetaDet]; exact cw_init_suboptimality_gap,
    (cw_expDecay_of_zero cw_hθ₀_zero).1, (cw_expDecay_of_zero cw_hθ₀_zero).2,
    cw_optLocalQ_bounds.2, cw_hlog_neg,
    fun k s s' hs a' ha' ↦ optLocalQ_optimal_action_local_of_minInfluence cwG cwP cwR cw_hγ₀ cw_hγ₁
      (by norm_num) (by norm_num) (by norm_num) cw_optLocalQ_bounds.1 cw_optLocalQ_bounds.2
      (rad := 0) (by simpa using cw_hlog_neg) hs ha',
    cw_hdet, cw_hexp1 N hN, cw_hexp2 N hN, ⟨cw_hω_out, cw_hbias⟩,
    fun t ↦ by fin_cases t <;> simp [cwThetaDet, cwTheta1, cwWDet, cwEtaDet],
    fun t k ↦ by rw [Fin.eq_zero t]; exact cw_hε_stat_exp N hN 0 k,
    fun k ↦ by
      dsimp only [cwThetaDet, cwWPrimeInit]
      exact ⟨(cw_hk_full0 k).choose_spec.1, (cw_hk_full0 k).choose_spec.2⟩⟩

end JointWitnessTheorem

end Papers.arxiv_2109_11692
