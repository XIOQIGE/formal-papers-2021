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

public import Papers.arxiv_2109_11692.IndependentAgentsLoss

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Dimension-Free NPG Convergence for Completely Independent Agents

Formalizes the single-agent NPG convergence reduction (`CentralizedNPG` specialized at `K := Unit`)
and the dimension-free independent-agent network convergence theorem from Section 3.1 Remark 8
and Appendix D of Alfano and Rebeschini (2021),
*Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning*
(`arXiv:2109.11692v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_11692.singleAgent_npg_time_avg_bound`,
  `Papers.arxiv_2109_11692.singleAgent_npg_agarwal_bound`: single-agent time-averaged and
  best-iterate NPG convergence guarantees derived directly from `centralized_npg_time_avg_bound`.
- `Papers.arxiv_2109_11692.independentAgents_npg_bound`: dimension-free aggregation inequality
  $\frac{1}{K} \sum_k (V_k^\star - V_k^{(t)}) \le \frac{1}{K} \sum_k B_k \le \max_k B_k$.
- `Papers.arxiv_2109_11692.independentAgents_npg_convergence`: dimension-free network NPG
  convergence rate over arbitrary initial distributions `ρ : PMF (GlobalState S)`.
- `Papers.arxiv_2109_11692.independentAgents_min_horizon_regret_le`: horizon minimum comparison
  against the worst agent's minimum-over-horizon regret.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`), Section 3.1
Remark 8 and Appendix D (`\label{app:indip}`, lines 713–729).

## Formalization Notes

Appendix D (`MARL_NPG.tex` lines 696, 714–728) assumes $\delta$-smoothness of $\pi_{\theta_k}$
rather than $\log \pi_{\theta_k}$ and writes a jump from
$\mathbb{E}[\min_{t<T} \max_k \{V_k^\star(\rho) - V_k^{(t)}(\rho)\}]$ to the per-agent Agarwal et
al. bound (`L714`), whereas swapping $\min_t$ and $\mathbb{E}$ requires bounding time averages
first (`singleAgent_npg_time_avg_bound` → `independentAgents_npg_convergence`). See
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

section IndependentAgentsConvergence

/-- **Section 3 (`\eqref{eq:agar}`, Appendix D `L714`, time-averaged single-agent NPG bound)**:
derived directly from `centralized_npg_time_avg_bound` by specializing to `K := Unit`. -/
theorem singleAgent_npg_time_avg_bound {S_k A_k E : Type*} [Fintype S_k] [Fintype A_k]
    [Nonempty A_k] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} {T : ℕ}
    (μ_Ω : PMF Ω) (P_k : S_k → A_k → PMF S_k) (r_k : S_k → A_k → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star_k : S_k → PMF A_k) (μ_k : PMF S_k) (ν_k : PMF (S_k × A_k))
    (πParam_k : E → S_k → PMF A_k) (θ_init : E) (θ_seq : Ω → ℕ → E)
    (w_seq w_star : Ω → Fin T → E)
    (hT : 0 < T) {W δ κ ε_bias ε_stat : ℝ} (hW : 0 < W) (hδ : 0 < δ) (hκ : 0 ≤ κ)
    (hA : 1 < Fintype.card A_k)
    (hθ_init : ∀ ω, θ_seq ω 0 = θ_init)
    (hπ_init : ∀ s_k, πParam_k θ_init s_k = ProbabilityTheory.uniformPMF A_k)
    (hπ_pos : ∀ (θ : E) (s_k : S_k) (a_k : A_k), πParam_k θ s_k a_k ≠ 0)
    (hθ_step : ∀ (ω : Ω) (t : Fin T),
      let η := (1 - γ) * Real.sqrt (2 * Real.log (Fintype.card A_k : ℝ) / (δ * W ^ 2 * (T : ℝ)))
      θ_seq ω (t.1 + 1) = centralizedNPGStep η γ (θ_seq ω t.1) (w_seq ω t))
    (hw_norm : ∀ (ω : Ω) (t : Fin T), ‖w_seq ω t‖ ≤ W)
    (hw_star_norm : ∀ (ω : Ω) (t : Fin T), ‖w_star ω t‖ ≤ W)
    (hw_star_opt : ∀ (ω : Ω) (t : Fin T) (u : E), ‖u‖ ≤ W →
      singleAgentLoss (singleAgentAdvantage P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)))
        (singleAgentScoreGrad πParam_k (θ_seq ω t.1))
        (singleAgentStateActionVisitation P_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) ν_k)
        (w_star ω t) ≤
      singleAgentLoss (singleAgentAdvantage P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)))
        (singleAgentScoreGrad πParam_k (θ_seq ω t.1))
        (singleAgentStateActionVisitation P_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) ν_k) u)
    (hcov : ∀ (ω : Ω) (t : Fin T) (w : E),
      singleAgentScoreCovQuad (singleAgentScoreGrad πParam_k (θ_seq ω t.1))
        (singleAgentStateActionDist P_k hγ₀ hγ₁ π_star_k μ_k) w ≤
      κ * singleAgentScoreCovQuad (singleAgentScoreGrad πParam_k (θ_seq ω t.1))
        (fun sa ↦ (ν_k sa).toReal) w)
    (hsmooth : ∀ (s_k : S_k) (a_k : A_k),
      TauCeti.HasLipschitzGrad δ (fun θ : E ↦ Real.log ((πParam_k θ s_k a_k).toReal))
        (gradient fun θ : E ↦ Real.log ((πParam_k θ s_k a_k).toReal)))
    (hε_bias : ∀ t : Fin T, ∑' ω : Ω, (μ_Ω ω).toReal *
      singleAgentLoss (singleAgentAdvantage P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)))
        (singleAgentScoreGrad πParam_k (θ_seq ω t.1))
        (singleAgentStateActionDist P_k hγ₀ hγ₁ π_star_k μ_k) (w_star ω t) ≤ ε_bias)
    (hε_stat : ∀ t : Fin T, ∑' ω : Ω, (μ_Ω ω).toReal * (
      singleAgentLoss (singleAgentAdvantage P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)))
        (singleAgentScoreGrad πParam_k (θ_seq ω t.1))
        (singleAgentStateActionVisitation P_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) ν_k)
        (w_seq ω t) -
      singleAgentLoss (singleAgentAdvantage P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)))
        (singleAgentScoreGrad πParam_k (θ_seq ω t.1))
        (singleAgentStateActionVisitation P_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) ν_k)
        (w_star ω t)) ≤ ε_stat) :
    ∑' ω : Ω, (μ_Ω ω).toReal * ((1 / (T : ℝ)) * ∑ t : Fin T,
      (expectedSingleAgentValue P_k r_k hγ₀ hγ₁ π_star_k μ_k -
        expectedSingleAgentValue P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) μ_k)) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (Fintype.card A_k : ℝ) / (T : ℝ)) +
        Real.sqrt (κ * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) := by
  let P₁ : ∀ _ : Unit, GlobalState (fun _ : Unit ↦ S_k) → GlobalAction (fun _ : Unit ↦ A_k) →
      PMF S_k := fun _ s a ↦ P_k (s ()) (a ())
  let r₁ : ∀ _ : Unit, S_k → A_k → ℝ := fun _ ↦ r_k
  let π_star₁ : ∀ _ : Unit, GlobalState (fun _ : Unit ↦ S_k) → PMF A_k := fun _ s ↦ π_star_k (s ())
  let μ₁ := μ_k.map (Equiv.funUnique Unit S_k).symm
  let ν₁ := ν_k.map ((Equiv.funUnique Unit S_k).symm.prodCongr (Equiv.funUnique Unit A_k).symm)
  let πParam₁ : E → ∀ _ : Unit, GlobalState (fun _ : Unit ↦ S_k) → PMF A_k :=
    fun θ _ s ↦ πParam_k θ (s ())
  have hcard : Fintype.card (GlobalAction (fun _ : Unit ↦ A_k)) = Fintype.card A_k := by
    rw [Fintype.card_pi, Fintype.prod_unique]
  have hπ_init₁ : ∀ s, globalPolicy (πParam₁ θ_init) s =
      ProbabilityTheory.uniformPMF (GlobalAction (fun _ : Unit ↦ A_k)) := fun s ↦ by
    ext a
    rw [globalPolicy_apply, Fintype.prod_unique, ProbabilityTheory.uniformPMF_apply, hcard]
    change πParam_k θ_init (s ()) (a ()) = (Fintype.card A_k : ℝ≥0∞)⁻¹
    rw [hπ_init (s ()), ProbabilityTheory.uniformPMF_apply]
  have hπ_pos₁ : ∀ (θ : E) (s : GlobalState (fun _ : Unit ↦ S_k))
      (a : GlobalAction (fun _ : Unit ↦ A_k)), globalPolicy (πParam₁ θ) s a ≠ 0 := fun θ s a ↦ by
    rw [globalPolicy_apply, Fintype.prod_unique]
    exact hπ_pos θ (s ()) (a ())
  have hgrad₁ : ∀ (θ : E) (s : GlobalState (fun _ : Unit ↦ S_k))
      (a : GlobalAction (fun _ : Unit ↦ A_k)),
      centralizedScoreGrad πParam₁ θ s a =
        singleAgentScoreGrad πParam_k θ (s ()) (a ()) := fun θ s a ↦ by
    rw [centralizedScoreGrad_def, singleAgentScoreGrad_def]
    congr 1; ext θ'
    rw [globalPolicy_toReal_apply, Fintype.prod_unique]
  have hν_map : ∀ s a, (ν₁ (s, a)).toReal = (ν_k (s (), a ())).toReal := fun s a ↦ by
    have heq : ((Equiv.funUnique Unit S_k).symm.prodCongr (Equiv.funUnique Unit A_k).symm)
        (s (), a ()) = (s, a) := by ext <;> rfl
    rw [PMF.map_apply, tsum_eq_single (s (), a ())]
    · simp [heq]
    · intro x hx
      exact ite_eq_right fun h ↦ hx (by
        ext <;> [exact congrFun (congrArg Prod.fst h.symm) ();
          exact congrFun (congrArg Prod.snd h.symm) ()])
  have hloss_vis : ∀ (θ : E) (u : E),
      centralizedLoss (globalAdvantage P₁ r₁ hγ₀ hγ₁ (πParam₁ θ)) (centralizedScoreGrad πParam₁ θ)
          (stateActionVisitation P₁ hγ₀ hγ₁ (πParam₁ θ) ν₁) u =
        singleAgentLoss (singleAgentAdvantage P_k r_k hγ₀ hγ₁ (πParam_k θ))
          (singleAgentScoreGrad πParam_k θ)
          (singleAgentStateActionVisitation P_k hγ₀ hγ₁ (πParam_k θ) ν_k) u := fun θ u ↦ by
    have ha_fn : globalAdvantage P₁ r₁ hγ₀ hγ₁ (πParam₁ θ) =
        fun s a ↦ singleAgentAdvantage P_k r_k hγ₀ hγ₁ (πParam_k θ) (s ()) (a ()) := by
      ext s a; exact unit_globalAdvantage_eq P_k r_k hγ₀ hγ₁ (πParam_k θ) s a
    have hg_fn : centralizedScoreGrad πParam₁ θ =
        fun s a ↦ singleAgentScoreGrad πParam_k θ (s ()) (a ()) := by
      ext s a; exact congrArg (·) (hgrad₁ θ s a)
    have hd_fn : stateActionVisitation P₁ hγ₀ hγ₁ (πParam₁ θ) ν₁ =
        fun sa ↦ singleAgentStateActionVisitation P_k hγ₀ hγ₁ (πParam_k θ) ν_k
          (sa.1 (), sa.2 ()) := by
      ext ⟨s, a⟩; exact unit_stateActionVisitation_eq P_k hγ₀ hγ₁ (πParam_k θ) ν_k s a
    rw [ha_fn, hg_fn, hd_fn, unit_centralizedLoss_eq]
  have hloss_dist : ∀ (θ : E) (u : E),
      centralizedLoss (globalAdvantage P₁ r₁ hγ₀ hγ₁ (πParam₁ θ)) (centralizedScoreGrad πParam₁ θ)
          (stateActionDist P₁ hγ₀ hγ₁ π_star₁ μ₁) u =
        singleAgentLoss (singleAgentAdvantage P_k r_k hγ₀ hγ₁ (πParam_k θ))
          (singleAgentScoreGrad πParam_k θ)
          (singleAgentStateActionDist P_k hγ₀ hγ₁ π_star_k μ_k) u := fun θ u ↦ by
    have ha_fn : globalAdvantage P₁ r₁ hγ₀ hγ₁ (πParam₁ θ) =
        fun s a ↦ singleAgentAdvantage P_k r_k hγ₀ hγ₁ (πParam_k θ) (s ()) (a ()) := by
      ext s a; exact unit_globalAdvantage_eq P_k r_k hγ₀ hγ₁ (πParam_k θ) s a
    have hg_fn : centralizedScoreGrad πParam₁ θ =
        fun s a ↦ singleAgentScoreGrad πParam_k θ (s ()) (a ()) := by
      ext s a; exact hgrad₁ θ s a
    have hd_fn : stateActionDist P₁ hγ₀ hγ₁ π_star₁ μ₁ =
        fun sa ↦ singleAgentStateActionDist P_k hγ₀ hγ₁ π_star_k μ_k (sa.1 (), sa.2 ()) := by
      ext ⟨s, a⟩; exact unit_stateActionDist_eq P_k hγ₀ hγ₁ π_star_k μ_k s a
    rw [ha_fn, hg_fn, hd_fn, unit_centralizedLoss_eq]
  have hcov₁ : ∀ (ω : Ω) (t : Fin T) (w : E),
      centralizedScoreCovQuad (centralizedScoreGrad πParam₁ (θ_seq ω t.1))
          (stateActionDist P₁ hγ₀ hγ₁ π_star₁ μ₁) w ≤
        κ * centralizedScoreCovQuad (centralizedScoreGrad πParam₁ (θ_seq ω t.1))
          (fun sa ↦ (ν₁ sa).toReal) w := fun ω t w ↦ by
    have hg_fn : centralizedScoreGrad πParam₁ (θ_seq ω t.1) =
        fun s a ↦ singleAgentScoreGrad πParam_k (θ_seq ω t.1) (s ()) (a ()) := by
      ext s a; exact hgrad₁ (θ_seq ω t.1) s a
    have hd_fn : stateActionDist P₁ hγ₀ hγ₁ π_star₁ μ₁ =
        fun sa ↦ singleAgentStateActionDist P_k hγ₀ hγ₁ π_star_k μ_k (sa.1 (), sa.2 ()) := by
      ext ⟨s, a⟩; exact unit_stateActionDist_eq P_k hγ₀ hγ₁ π_star_k μ_k s a
    have hnu_fn : (fun sa ↦ (ν₁ sa).toReal) = fun sa ↦ (ν_k (sa.1 (), sa.2 ())).toReal := by
      ext ⟨s, a⟩; exact hν_map s a
    rw [hg_fn, hd_fn, hnu_fn, unit_centralizedScoreCovQuad_eq,
      unit_centralizedScoreCovQuad_eq _ (fun sa ↦ (ν_k sa).toReal)]
    exact hcov ω t w
  have hsmooth₁ : ∀ (s : GlobalState (fun _ : Unit ↦ S_k))
      (a : GlobalAction (fun _ : Unit ↦ A_k)),
      TauCeti.HasLipschitzGrad δ
        (fun θ : E ↦ Real.log ((globalPolicy (πParam₁ θ) s a).toReal))
        (gradient fun θ : E ↦ Real.log ((globalPolicy (πParam₁ θ) s a).toReal)) := fun s a ↦ by
    have heq : (fun θ : E ↦ Real.log ((globalPolicy (πParam₁ θ) s a).toReal)) =
        fun θ : E ↦ Real.log ((πParam_k θ (s ()) (a ())).toReal) := by
      ext θ; rw [globalPolicy_toReal_apply, Fintype.prod_unique]
    rw [heq]; exact hsmooth (s ()) (a ())
  have hbase := centralized_npg_time_avg_bound (K := Unit) (S := fun _ ↦ S_k) (A := fun _ ↦ A_k)
    μ_Ω P₁ r₁ hγ₀ hγ₁ π_star₁ μ₁ ν₁ πParam₁ θ_init θ_seq w_seq w_star hT hW hδ hκ
    (hcard.symm ▸ hA) hθ_init hπ_init₁ hπ_pos₁
    (fun ω t ↦ by simpa [hcard] using hθ_step ω t) hw_norm hw_star_norm
    (fun ω t u hu ↦ by simpa only [hloss_vis] using hw_star_opt ω t u hu)
    hcov₁ hsmooth₁
    (fun t ↦ by simpa only [hloss_dist] using hε_bias t)
    (fun t ↦ by simpa only [hloss_vis] using hε_stat t)
  have hval_star : expectedGlobalValue P₁ r₁ hγ₀ hγ₁ π_star₁ μ₁ =
      expectedSingleAgentValue P_k r_k hγ₀ hγ₁ π_star_k μ_k :=
    unit_expectedGlobalValue_eq P_k r_k hγ₀ hγ₁ π_star_k μ_k
  have hval_t : ∀ θ : E, expectedGlobalValue P₁ r₁ hγ₀ hγ₁ (πParam₁ θ) μ₁ =
      expectedSingleAgentValue P_k r_k hγ₀ hγ₁ (πParam_k θ) μ_k := fun θ ↦
    unit_expectedGlobalValue_eq P_k r_k hγ₀ hγ₁ (πParam_k θ) μ_k
  simpa only [hval_star, hval_t, hcard] using hbase

/-- **Section 3 (`\eqref{eq:agar}`, Appendix D `L714`, Agarwal et al. Theorem 6.2)**: single-agent
best-iterate convergence guarantee derived directly from `singleAgent_npg_time_avg_bound` (and
`CentralizedNPG`). -/
theorem singleAgent_npg_agarwal_bound {S_k A_k E : Type*} [Fintype S_k] [Fintype A_k]
    [Nonempty A_k] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} {T : ℕ}
    (μ_Ω : PMF Ω) (P_k : S_k → A_k → PMF S_k) (r_k : S_k → A_k → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star_k : S_k → PMF A_k) (μ_k : PMF S_k) (ν_k : PMF (S_k × A_k))
    (πParam_k : E → S_k → PMF A_k) (θ_init : E) (θ_seq : Ω → ℕ → E)
    (w_seq w_star : Ω → Fin T → E)
    (hT : 0 < T) {W δ κ ε_bias ε_stat : ℝ} (hW : 0 < W) (hδ : 0 < δ) (hκ : 0 ≤ κ)
    (hA : 1 < Fintype.card A_k)
    (hθ_init : ∀ ω, θ_seq ω 0 = θ_init)
    (hπ_init : ∀ s_k, πParam_k θ_init s_k = ProbabilityTheory.uniformPMF A_k)
    (hπ_pos : ∀ (θ : E) (s_k : S_k) (a_k : A_k), πParam_k θ s_k a_k ≠ 0)
    (hθ_step : ∀ (ω : Ω) (t : Fin T),
      let η := (1 - γ) * Real.sqrt (2 * Real.log (Fintype.card A_k : ℝ) / (δ * W ^ 2 * (T : ℝ)))
      θ_seq ω (t.1 + 1) = centralizedNPGStep η γ (θ_seq ω t.1) (w_seq ω t))
    (hw_norm : ∀ (ω : Ω) (t : Fin T), ‖w_seq ω t‖ ≤ W)
    (hw_star_norm : ∀ (ω : Ω) (t : Fin T), ‖w_star ω t‖ ≤ W)
    (hw_star_opt : ∀ (ω : Ω) (t : Fin T) (u : E), ‖u‖ ≤ W →
      singleAgentLoss (singleAgentAdvantage P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)))
        (singleAgentScoreGrad πParam_k (θ_seq ω t.1))
        (singleAgentStateActionVisitation P_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) ν_k)
        (w_star ω t) ≤
      singleAgentLoss (singleAgentAdvantage P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)))
        (singleAgentScoreGrad πParam_k (θ_seq ω t.1))
        (singleAgentStateActionVisitation P_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) ν_k) u)
    (hcov : ∀ (ω : Ω) (t : Fin T) (w : E),
      singleAgentScoreCovQuad (singleAgentScoreGrad πParam_k (θ_seq ω t.1))
        (singleAgentStateActionDist P_k hγ₀ hγ₁ π_star_k μ_k) w ≤
      κ * singleAgentScoreCovQuad (singleAgentScoreGrad πParam_k (θ_seq ω t.1))
        (fun sa ↦ (ν_k sa).toReal) w)
    (hsmooth : ∀ (s_k : S_k) (a_k : A_k),
      TauCeti.HasLipschitzGrad δ (fun θ : E ↦ Real.log ((πParam_k θ s_k a_k).toReal))
        (gradient fun θ : E ↦ Real.log ((πParam_k θ s_k a_k).toReal)))
    (hε_bias : ∀ t : Fin T, ∑' ω : Ω, (μ_Ω ω).toReal *
      singleAgentLoss (singleAgentAdvantage P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)))
        (singleAgentScoreGrad πParam_k (θ_seq ω t.1))
        (singleAgentStateActionDist P_k hγ₀ hγ₁ π_star_k μ_k) (w_star ω t) ≤ ε_bias)
    (hε_stat : ∀ t : Fin T, ∑' ω : Ω, (μ_Ω ω).toReal * (
      singleAgentLoss (singleAgentAdvantage P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)))
        (singleAgentScoreGrad πParam_k (θ_seq ω t.1))
        (singleAgentStateActionVisitation P_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) ν_k)
        (w_seq ω t) -
      singleAgentLoss (singleAgentAdvantage P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)))
        (singleAgentScoreGrad πParam_k (θ_seq ω t.1))
        (singleAgentStateActionVisitation P_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) ν_k)
        (w_star ω t)) ≤ ε_stat) :
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
    ∑' ω : Ω, (μ_Ω ω).toReal * Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedSingleAgentValue P_k r_k hγ₀ hγ₁ π_star_k μ_k -
        expectedSingleAgentValue P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) μ_k) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (Fintype.card A_k : ℝ) / (T : ℝ)) +
        Real.sqrt (κ * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) := by
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let P₁ : ∀ _ : Unit, GlobalState (fun _ : Unit ↦ S_k) → GlobalAction (fun _ : Unit ↦ A_k) →
      PMF S_k := fun _ s a ↦ P_k (s ()) (a ())
  let r₁ : ∀ _ : Unit, S_k → A_k → ℝ := fun _ ↦ r_k
  let μ₁ := μ_k.map (Equiv.funUnique Unit S_k).symm
  let ν₁ := ν_k.map ((Equiv.funUnique Unit S_k).symm.prodCongr (Equiv.funUnique Unit A_k).symm)
  obtain ⟨M_V, _, _, _, hV_bdd, _, _⟩ := abs_mdp_bounds ⊥ P₁ r₁ hγ₀ hγ₁ 0 μ₁ ν₁
  have hV_single : ∀ π : S_k → PMF A_k, |expectedSingleAgentValue P_k r_k hγ₀ hγ₁ π μ_k| ≤ M_V :=
    fun π ↦ by
      rw [← unit_expectedGlobalValue_eq P_k r_k hγ₀ hγ₁ π μ_k]
      exact hV_bdd (fun _ s ↦ π (s ())) μ₁
  have hinf_le : ∀ ω : Ω, Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedSingleAgentValue P_k r_k hγ₀ hγ₁ π_star_k μ_k -
        expectedSingleAgentValue P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) μ_k) ≤
      (1 / (T : ℝ)) * ∑ t : Fin T, (expectedSingleAgentValue P_k r_k hγ₀ hγ₁ π_star_k μ_k -
        expectedSingleAgentValue P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) μ_k) := fun ω ↦ by
    set m := Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedSingleAgentValue P_k r_k hγ₀ hγ₁ π_star_k μ_k -
        expectedSingleAgentValue P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) μ_k)
    have hm : (T : ℝ) * m ≤ ∑ t : Fin T, (expectedSingleAgentValue P_k r_k hγ₀ hγ₁ π_star_k μ_k -
        expectedSingleAgentValue P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) μ_k) :=
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] : (T : ℝ) * m = ∑ _ : Fin T, m)
        |>.trans_le (Finset.sum_le_sum fun t _ ↦ Finset.inf'_le _ (Finset.mem_univ t))
    exact le_of_mul_le_mul_left (hm.trans_eq (by field_simp [hT_pos.ne'])) hT_pos
  have hinf_bdd : ∀ ω : Ω, |Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedSingleAgentValue P_k r_k hγ₀ hγ₁ π_star_k μ_k -
        expectedSingleAgentValue P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) μ_k)| ≤ 2 * M_V :=
    fun ω ↦ by
      obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun t : Fin T ↦
        expectedSingleAgentValue P_k r_k hγ₀ hγ₁ π_star_k μ_k -
          expectedSingleAgentValue P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) μ_k)
      rw [ht]
      exact (abs_sub _ _).trans (by
        linarith [hV_single π_star_k, hV_single (πParam_k (θ_seq ω t.1))])
  have hs_inf := summable_pmf_mul_of_abs_le μ_Ω hinf_bdd
  have hs_avg : Summable fun ω : Ω ↦ (μ_Ω ω).toReal * ((1 / (T : ℝ)) * ∑ t : Fin T,
      (expectedSingleAgentValue P_k r_k hγ₀ hγ₁ π_star_k μ_k -
        expectedSingleAgentValue P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) μ_k)) :=
    summable_pmf_mul_of_abs_le μ_Ω fun ω ↦ by
      rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hT_pos.le)]
      calc (1 / (T : ℝ)) * |∑ t : Fin T, _|
          ≤ (1 / (T : ℝ)) * ∑ t : Fin T, |expectedSingleAgentValue P_k r_k hγ₀ hγ₁ π_star_k μ_k -
              expectedSingleAgentValue P_k r_k hγ₀ hγ₁ (πParam_k (θ_seq ω t.1)) μ_k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (one_div_nonneg.mpr hT_pos.le)
        _ ≤ (1 / (T : ℝ)) * ∑ _t : Fin T, 2 * M_V := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
              (one_div_nonneg.mpr hT_pos.le)
            exact (abs_sub _ _).trans (by
              linarith [hV_single π_star_k, hV_single (πParam_k (θ_seq ω t.1))])
        _ = 2 * M_V := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hT_pos.ne']
  exact (hs_inf.tsum_le_tsum (fun ω ↦ mul_le_mul_of_nonneg_left (hinf_le ω) ENNReal.toReal_nonneg)
    hs_avg).trans (singleAgent_npg_time_avg_bound μ_Ω P_k r_k hγ₀ hγ₁ π_star_k μ_k ν_k πParam_k
      θ_init θ_seq w_seq w_star hT hW hδ hκ hA hθ_init hπ_init hπ_pos hθ_step hw_norm hw_star_norm
      hw_star_opt hcov hsmooth hε_bias hε_stat)

/-- **Appendix D, dimension-free regret aggregation**: if each agent
$k \in \mathcal{K}$ satisfies a bound $B_k$, then the network-averaged regret is bounded by
$\frac{1}{K} \sum_{k \in \mathcal{K}} B_k \le \max_{k \in \mathcal{K}} B_k$, which is
independent of $K$. -/
theorem independentAgents_npg_bound {K : Type*} [Fintype K] [Nonempty K]
    (V_star V_t B : K → ℝ)
    (hbound : ∀ k : K, V_star k - V_t k ≤ B k) :
    (1 / (Fintype.card K : ℝ)) * ∑ k : K, (V_star k - V_t k) ≤
        (1 / (Fintype.card K : ℝ)) * ∑ k : K, B k ∧
      (1 / (Fintype.card K : ℝ)) * ∑ k : K, (V_star k - V_t k) ≤
        Finset.univ.sup' Finset.univ_nonempty B := by
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have havg :
      (1 / (Fintype.card K : ℝ)) * ∑ k : K, (V_star k - V_t k) ≤
        (1 / (Fintype.card K : ℝ)) * ∑ k : K, B k :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hbound k) (by positivity)
  refine ⟨havg, havg.trans ?_⟩
  have hsum_le : ∑ k : K, B k ≤ (Fintype.card K : ℝ) * Finset.univ.sup' Finset.univ_nonempty B := by
    calc
      ∑ k : K, B k ≤ ∑ _k : K, Finset.univ.sup' Finset.univ_nonempty B :=
        Finset.sum_le_sum fun k _ ↦ Finset.le_sup' B (Finset.mem_univ k)
      _ = (Fintype.card K : ℝ) * Finset.univ.sup' Finset.univ_nonempty B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    (1 / (Fintype.card K : ℝ)) * ∑ k : K, B k
      ≤ (1 / (Fintype.card K : ℝ)) *
          ((Fintype.card K : ℝ) * Finset.univ.sup' Finset.univ_nonempty B) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = Finset.univ.sup' Finset.univ_nonempty B := by
        field_simp [hK.ne']

/-- **Section 3.1 Remark 8 & Appendix D**:
dimension-free global NPG convergence guarantee for completely independent agents over an arbitrary
global initial state distribution `ρ : PMF (GlobalState S)`, proved by combining
`independentAgents_expectedGlobalValue_eq` with `singleAgent_npg_time_avg_bound`. -/
theorem independentAgents_npg_convergence {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {E : K → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
    [∀ k, CompleteSpace (E k)] {Ω : Type*} {T : ℕ}
    (μ_Ω : PMF Ω) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (P_ind : ∀ k, S k → A k → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hP_ind : ∀ (k : K) (s : GlobalState S) (a : GlobalAction A), P k s a = P_ind k (s k) (a k))
    (π_star : ∀ k, GlobalState S → PMF (A k)) (π_ind_star : ∀ k, S k → PMF (A k))
    (hπ_star_ind : ∀ (k : K) (s : GlobalState S), π_star k s = π_ind_star k (s k))
    (ρ : PMF (GlobalState S)) (ν_ind : ∀ k, PMF (S k × A k))
    (πParam_ind : ∀ k, E k → S k → PMF (A k))
    (θ_init : ∀ k, E k) (θ_seq : Ω → ℕ → ∀ k, E k)
    (w_seq w_star : Ω → Fin T → ∀ k, E k)
    (hT : 0 < T) {W δ : ℝ} (hW : 0 < W) (hδ : 0 < δ)
    (κ ε_bias ε_stat : K → ℝ) (hκ : ∀ k, 0 ≤ κ k)
    (hA : ∀ k : K, 1 < Fintype.card (A k))
    (hθ_init : ∀ ω k, θ_seq ω 0 k = θ_init k)
    (hπ_init : ∀ k s_k, πParam_ind k (θ_init k) s_k = ProbabilityTheory.uniformPMF (A k))
    (hπ_pos : ∀ (k : K) (θ_k : E k) (s_k : S k) (a_k : A k), πParam_ind k θ_k s_k a_k ≠ 0)
    (hθ_step : ∀ (ω : Ω) (t : Fin T) (k : K),
      let η_k := (1 - γ) * Real.sqrt (2 * Real.log (Fintype.card (A k) : ℝ) /
        (δ * W ^ 2 * (T : ℝ)))
      θ_seq ω (t.1 + 1) k = centralizedNPGStep η_k γ (θ_seq ω t.1 k) (w_seq ω t k))
    (hw_norm : ∀ (ω : Ω) (t : Fin T) (k : K), ‖w_seq ω t k‖ ≤ W)
    (hw_star_norm : ∀ (ω : Ω) (t : Fin T) (k : K), ‖w_star ω t k‖ ≤ W)
    (hw_star_opt : ∀ (ω : Ω) (t : Fin T) (k : K) (u : E k), ‖u‖ ≤ W →
      singleAgentLoss (singleAgentAdvantage (P_ind k) (r k) hγ₀ hγ₁
          (πParam_ind k (θ_seq ω t.1 k)))
        (singleAgentScoreGrad (πParam_ind k) (θ_seq ω t.1 k))
        (singleAgentStateActionVisitation (P_ind k) hγ₀ hγ₁
          (πParam_ind k (θ_seq ω t.1 k)) (ν_ind k))
        (w_star ω t k) ≤
      singleAgentLoss (singleAgentAdvantage (P_ind k) (r k) hγ₀ hγ₁
          (πParam_ind k (θ_seq ω t.1 k)))
        (singleAgentScoreGrad (πParam_ind k) (θ_seq ω t.1 k))
        (singleAgentStateActionVisitation (P_ind k) hγ₀ hγ₁
          (πParam_ind k (θ_seq ω t.1 k)) (ν_ind k)) u)
    (hcov : ∀ (ω : Ω) (t : Fin T) (k : K) (w_k : E k),
      singleAgentScoreCovQuad (singleAgentScoreGrad (πParam_ind k) (θ_seq ω t.1 k))
        (singleAgentStateActionDist (P_ind k) hγ₀ hγ₁ (π_ind_star k) (ρ.map fun s ↦ s k)) w_k ≤
      κ k * singleAgentScoreCovQuad (singleAgentScoreGrad (πParam_ind k) (θ_seq ω t.1 k))
        (fun sa ↦ (ν_ind k sa).toReal) w_k)
    (hsmooth : ∀ (k : K) (s_k : S k) (a_k : A k),
      TauCeti.HasLipschitzGrad δ (fun θ_k : E k ↦ Real.log ((πParam_ind k θ_k s_k a_k).toReal))
        (gradient fun θ_k : E k ↦ Real.log ((πParam_ind k θ_k s_k a_k).toReal)))
    (hε_bias : ∀ (t : Fin T) (k : K), ∑' ω : Ω, (μ_Ω ω).toReal *
      singleAgentLoss (singleAgentAdvantage (P_ind k) (r k) hγ₀ hγ₁
          (πParam_ind k (θ_seq ω t.1 k)))
        (singleAgentScoreGrad (πParam_ind k) (θ_seq ω t.1 k))
        (singleAgentStateActionDist (P_ind k) hγ₀ hγ₁ (π_ind_star k) (ρ.map fun s ↦ s k))
        (w_star ω t k) ≤ ε_bias k)
    (hε_stat : ∀ (t : Fin T) (k : K), ∑' ω : Ω, (μ_Ω ω).toReal * (
      singleAgentLoss (singleAgentAdvantage (P_ind k) (r k) hγ₀ hγ₁
          (πParam_ind k (θ_seq ω t.1 k)))
        (singleAgentScoreGrad (πParam_ind k) (θ_seq ω t.1 k))
        (singleAgentStateActionVisitation (P_ind k) hγ₀ hγ₁
          (πParam_ind k (θ_seq ω t.1 k)) (ν_ind k))
        (w_seq ω t k) -
      singleAgentLoss (singleAgentAdvantage (P_ind k) (r k) hγ₀ hγ₁
          (πParam_ind k (θ_seq ω t.1 k)))
        (singleAgentScoreGrad (πParam_ind k) (θ_seq ω t.1 k))
        (singleAgentStateActionVisitation (P_ind k) hγ₀ hγ₁
          (πParam_ind k (θ_seq ω t.1 k)) (ν_ind k))
        (w_star ω t k)) ≤ ε_stat k) :
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
    let B : K → ℝ := fun k ↦
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (Fintype.card (A k) : ℝ) / (T : ℝ)) +
        Real.sqrt (κ k * ε_stat k / (1 - γ) ^ 3) + Real.sqrt (ε_bias k) / (1 - γ)
    ∑' ω : Ω, (μ_Ω ω).toReal * Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r hγ₀ hγ₁ π_star ρ -
        expectedGlobalValue P r hγ₀ hγ₁ (fun k s ↦ πParam_ind k (θ_seq ω t.1 k) (s k)) ρ) ≤
      (1 / (Fintype.card K : ℝ)) * ∑ k : K, B k ∧
    ∑' ω : Ω, (μ_Ω ω).toReal * Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r hγ₀ hγ₁ π_star ρ -
        expectedGlobalValue P r hγ₀ hγ₁ (fun k s ↦ πParam_ind k (θ_seq ω t.1 k) (s k)) ρ) ≤
      Finset.univ.sup' Finset.univ_nonempty B := by
  intro _ B
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let ρ_k : ∀ k, PMF (S k) := fun k ↦ ρ.map fun s ↦ s k
  let F_k : K → Ω → ℝ := fun k ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T,
    (expectedSingleAgentValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind_star k) (ρ_k k) -
      expectedSingleAgentValue (P_ind k) (r k) hγ₀ hγ₁ (πParam_ind k (θ_seq ω t.1 k)) (ρ_k k))
  let F_glob : Ω → ℝ := fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
    expectedGlobalValue P r hγ₀ hγ₁ π_star ρ -
      expectedGlobalValue P r hγ₀ hγ₁ (fun k s ↦ πParam_ind k (θ_seq ω t.1 k) (s k)) ρ)
  have hdecouple : ∀ (ω : Ω) (t : Fin T),
      expectedGlobalValue P r hγ₀ hγ₁ π_star ρ -
        expectedGlobalValue P r hγ₀ hγ₁ (fun k s ↦ πParam_ind k (θ_seq ω t.1 k) (s k)) ρ =
      (1 / (Fintype.card K : ℝ)) * ∑ k : K,
        (expectedSingleAgentValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind_star k) (ρ_k k) -
          expectedSingleAgentValue (P_ind k) (r k) hγ₀ hγ₁
            (πParam_ind k (θ_seq ω t.1 k)) (ρ_k k)) := fun ω t ↦ by
    have hs1 := independentAgents_expectedGlobalValue_eq
      (isIndependentAgents_iff.mpr ⟨hP_ind, hπ_star_ind⟩) r hγ₀ hγ₁ ρ
    have hs2 := independentAgents_expectedGlobalValue_eq
      (isIndependentAgents_iff.mpr (⟨hP_ind, fun _ _ ↦ rfl⟩ :
        (∀ (k : K) (s : GlobalState S) (a : GlobalAction A), P k s a = P_ind k (s k) (a k)) ∧
        (∀ (k : K) (s : GlobalState S),
          πParam_ind k (θ_seq ω t.1 k) (s k) = πParam_ind k (θ_seq ω t.1 k) (s k))))
      r hγ₀ hγ₁ ρ
    rw [hs1, hs2, ← mul_sub, ← Finset.sum_sub_distrib]
  have hF_le : ∀ ω : Ω, F_glob ω ≤ (1 / (Fintype.card K : ℝ)) * ∑ k : K, F_k k ω := fun ω ↦ by
    set m := F_glob ω
    have hm : (T : ℝ) * m ≤ ∑ t : Fin T, (expectedGlobalValue P r hγ₀ hγ₁ π_star ρ -
        expectedGlobalValue P r hγ₀ hγ₁ (fun k s ↦ πParam_ind k (θ_seq ω t.1 k) (s k)) ρ) :=
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] : (T : ℝ) * m = ∑ _ : Fin T, m)
        |>.trans_le (Finset.sum_le_sum fun t _ ↦ Finset.inf'_le _ (Finset.mem_univ t))
    have havg : m ≤ (1 / (T : ℝ)) * ∑ t : Fin T, (expectedGlobalValue P r hγ₀ hγ₁ π_star ρ -
        expectedGlobalValue P r hγ₀ hγ₁ (fun k s ↦ πParam_ind k (θ_seq ω t.1 k) (s k)) ρ) :=
      le_of_mul_le_mul_left (hm.trans_eq (by field_simp [hT_pos.ne'])) hT_pos
    refine havg.trans_eq ?_
    simp_rw [hdecouple ω, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [F_k, Finset.mul_sum]
    ring_nf
  have hk_bound : ∀ k : K, ∑' ω : Ω, (μ_Ω ω).toReal * F_k k ω ≤ B k := fun k ↦
    singleAgent_npg_time_avg_bound μ_Ω (P_ind k) (r k) hγ₀ hγ₁ (π_ind_star k) (ρ_k k) (ν_ind k)
      (πParam_ind k) (θ_init k) (fun ω t ↦ θ_seq ω t k) (fun ω t ↦ w_seq ω t k)
      (fun ω t ↦ w_star ω t k) hT hW hδ (hκ k) (hA k) (fun ω ↦ hθ_init ω k) (hπ_init k)
      (hπ_pos k) (fun ω t ↦ hθ_step ω t k) (fun ω t ↦ hw_norm ω t k)
      (fun ω t ↦ hw_star_norm ω t k) (fun ω t u hu ↦ hw_star_opt ω t k u hu)
      (fun ω t w_k ↦ hcov ω t k w_k) (hsmooth k) (fun t ↦ hε_bias t k) (fun t ↦ hε_stat t k)
  let ν_dummy : PMF (GlobalState S × GlobalAction A) :=
    ρ.bind fun s ↦ PMF.pure (s, fun k ↦ Classical.arbitrary (A k))
  obtain ⟨M_V, _, _, _, hV_bdd, _, _⟩ := abs_mdp_bounds ⊥ P r hγ₀ hγ₁ 0 ρ ν_dummy
  have hs_glob : Summable fun ω : Ω ↦ (μ_Ω ω).toReal * F_glob ω :=
    summable_pmf_mul_of_abs_le μ_Ω fun ω ↦ by
      obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun t : Fin T ↦
        expectedGlobalValue P r hγ₀ hγ₁ π_star ρ -
          expectedGlobalValue P r hγ₀ hγ₁ (fun k s ↦ πParam_ind k (θ_seq ω t.1 k) (s k)) ρ)
      change |Finset.univ.inf' Finset.univ_nonempty _| ≤ 2 * M_V
      rw [ht]
      exact (abs_sub _ _).trans (by
        linarith [hV_bdd π_star ρ, hV_bdd (fun k s ↦ πParam_ind k (θ_seq ω t.1 k) (s k)) ρ])
  have hs_k : ∀ k : K, Summable fun ω : Ω ↦ (μ_Ω ω).toReal * F_k k ω := fun k ↦ by
    let P₁ : ∀ _ : Unit, GlobalState (fun _ : Unit ↦ S k) → GlobalAction (fun _ : Unit ↦ A k) →
        PMF (S k) := fun _ s a ↦ P_ind k (s ()) (a ())
    let μ₁ := (ρ_k k).map (Equiv.funUnique Unit (S k)).symm
    let ν₁ := (ν_ind k).map
      ((Equiv.funUnique Unit (S k)).symm.prodCongr (Equiv.funUnique Unit (A k)).symm)
    obtain ⟨M_Vk, _, _, _, hVk_bdd, _, _⟩ := abs_mdp_bounds ⊥ P₁ (fun _ ↦ r k) hγ₀ hγ₁ 0 μ₁ ν₁
    have hbound : ∀ ω : Ω, |F_k k ω| ≤ 2 * M_Vk := fun ω ↦ by
      dsimp only [F_k]
      rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hT_pos.le)]
      calc (1 / (T : ℝ)) * |∑ t : Fin T, _|
          ≤ (1 / (T : ℝ)) * ∑ t : Fin T,
              |expectedSingleAgentValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind_star k) (ρ_k k) -
                expectedSingleAgentValue (P_ind k) (r k) hγ₀ hγ₁
                  (πParam_ind k (θ_seq ω t.1 k)) (ρ_k k)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (one_div_nonneg.mpr hT_pos.le)
        _ ≤ (1 / (T : ℝ)) * ∑ _t : Fin T, 2 * M_Vk := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
              (one_div_nonneg.mpr hT_pos.le)
            have hb1 : |expectedSingleAgentValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind_star k) (ρ_k k)| ≤
                M_Vk := by
              rw [← unit_expectedGlobalValue_eq (P_ind k) (r k) hγ₀ hγ₁ (π_ind_star k) (ρ_k k)]
              exact hVk_bdd (fun _ s ↦ π_ind_star k (s ())) μ₁
            have hb2 : |expectedSingleAgentValue (P_ind k) (r k) hγ₀ hγ₁
                (πParam_ind k (θ_seq ω t.1 k)) (ρ_k k)| ≤ M_Vk := by
              rw [← unit_expectedGlobalValue_eq (P_ind k) (r k) hγ₀ hγ₁
                (πParam_ind k (θ_seq ω t.1 k)) (ρ_k k)]
              exact hVk_bdd (fun _ s ↦ πParam_ind k (θ_seq ω t.1 k) (s ())) μ₁
            exact (abs_sub _ _).trans (by linarith)
        _ = 2 * M_Vk := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hT_pos.ne']
    exact summable_pmf_mul_of_abs_le μ_Ω hbound
  have hs_rhs : Summable fun ω : Ω ↦
      (μ_Ω ω).toReal * ((1 / (Fintype.card K : ℝ)) * ∑ k : K, F_k k ω) := by
    have heq : (fun ω : Ω ↦ (μ_Ω ω).toReal * ((1 / (Fintype.card K : ℝ)) * ∑ k : K, F_k k ω)) =
        fun ω ↦ (1 / (Fintype.card K : ℝ)) * ∑ k : K, (μ_Ω ω).toReal * F_k k ω := by
      ext ω; rw [mul_left_comm, Finset.mul_sum]
    rw [heq]
    exact (summable_sum fun k _ ↦ hs_k k).mul_left (1 / (Fintype.card K : ℝ))
  have hts_le : ∑' ω : Ω, (μ_Ω ω).toReal * F_glob ω ≤
      (1 / (Fintype.card K : ℝ)) * ∑ k : K, ∑' ω : Ω, (μ_Ω ω).toReal * F_k k ω := by
    calc ∑' ω : Ω, (μ_Ω ω).toReal * F_glob ω
        ≤ ∑' ω : Ω, (μ_Ω ω).toReal * ((1 / (Fintype.card K : ℝ)) * ∑ k : K, F_k k ω) :=
          hs_glob.tsum_le_tsum (fun ω ↦ mul_le_mul_of_nonneg_left (hF_le ω) ENNReal.toReal_nonneg)
            hs_rhs
      _ = ∑' ω : Ω, (1 / (Fintype.card K : ℝ)) * ∑ k : K, (μ_Ω ω).toReal * F_k k ω := by
          refine tsum_congr fun ω ↦ ?_; rw [mul_left_comm, Finset.mul_sum]
      _ = (1 / (Fintype.card K : ℝ)) * ∑' ω : Ω, ∑ k : K, (μ_Ω ω).toReal * F_k k ω :=
          tsum_mul_left
      _ = (1 / (Fintype.card K : ℝ)) * ∑ k : K, ∑' ω : Ω, (μ_Ω ω).toReal * F_k k ω := by
          congr 1; exact Summable.tsum_finsetSum fun k _ ↦ hs_k k
  have hagg := independentAgents_npg_bound (fun k ↦ ∑' ω : Ω, (μ_Ω ω).toReal * F_k k ω)
    (fun _ ↦ 0) B (fun k ↦ by simpa only [sub_zero] using hk_bound k)
  simp only [sub_zero] at hagg
  exact ⟨hts_le.trans hagg.1, hts_le.trans hagg.2⟩

/-- Minimum-over-horizon regret bound for independent agents under an arbitrary global initial
distribution `ρ : PMF (GlobalState S)` (Appendix D, final display of `\label{app:indip}`). -/
theorem independentAgents_min_horizon_regret_le {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    {P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)}
    {P_ind : ∀ k, S k → A k → PMF (S k)}
    {π_star : ∀ k, GlobalState S → PMF (A k)}
    {π_ind_star : ∀ k, S k → PMF (A k)}
    (hind_star : IsIndependentAgents P P_ind π_star π_ind_star)
    {π_seq : ℕ → ∀ k, GlobalState S → PMF (A k)}
    {π_ind_seq : ℕ → ∀ k, S k → PMF (A k)}
    (hind_seq : ∀ t, IsIndependentAgents P P_ind (π_seq t) (π_ind_seq t))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : PMF (GlobalState S)) {T : ℕ} (hT : (Finset.range T).Nonempty) :
    Finset.inf' (Finset.range T) hT (fun t ↦
      expectedGlobalValue P r hγ₀ hγ₁ π_star ρ -
        expectedGlobalValue P r hγ₀ hγ₁ (π_seq t) ρ) ≤
      Finset.inf' (Finset.range T) hT (fun t ↦
        Finset.univ.sup' Finset.univ_nonempty fun k : K ↦
          expectedSingleAgentValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind_star k) (ρ.map fun s ↦ s k) -
            expectedSingleAgentValue (P_ind k) (r k) hγ₀ hγ₁
              (π_ind_seq t k) (ρ.map fun s ↦ s k)) := by
  let Δ : ℕ → K → ℝ := fun t k ↦
    expectedSingleAgentValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind_star k) (ρ.map fun s ↦ s k) -
      expectedSingleAgentValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind_seq t k) (ρ.map fun s ↦ s k)
  have hrewrite : ∀ t : ℕ,
      expectedGlobalValue P r hγ₀ hγ₁ π_star ρ -
        expectedGlobalValue P r hγ₀ hγ₁ (π_seq t) ρ =
      (1 / (Fintype.card K : ℝ)) * ∑ k : K, Δ t k := fun t ↦ by
    rw [independentAgents_expectedGlobalValue_eq hind_star r hγ₀ hγ₁ ρ,
      independentAgents_expectedGlobalValue_eq (hind_seq t) r hγ₀ hγ₁ ρ,
      ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [hrewrite]
  refine Finset.le_inf' hT _ fun t ht ↦ ?_
  have hle_sup : (1 / (Fintype.card K : ℝ)) * ∑ k : K, Δ t k ≤
      Finset.univ.sup' Finset.univ_nonempty (Δ t) := by
    simpa using (independentAgents_npg_bound (Δ t) (fun _ ↦ 0) (Δ t) (fun _ ↦ by simp)).2
  exact (Finset.inf'_le (fun s ↦ (1 / (Fintype.card K : ℝ)) * ∑ k : K, Δ s k) ht).trans hle_sup

end IndependentAgentsConvergence

end Papers.arxiv_2109_11692
