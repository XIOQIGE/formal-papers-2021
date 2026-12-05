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

public import Papers.arxiv_2109_11692.ErrorDecomposition

import Papers.arxiv_2109_11692.SamplerStatisticalError

/-!
# Theorem 9: Dimension-Free Decentralized Natural Policy Gradient Convergence

Formalizes Section 4 (`\label{main}`, Algorithm 1 `\label{alg:npg}`, Theorem 9 `\label{thm:main}`,
`\eqref{eq:thm}`) of Alfano and Rebeschini (2021), *Dimension-Free Rates for Natural Policy Gradient
in Multi-Agent Reinforcement Learning* (`arXiv:2109.11692v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_11692.decentralized_npg_convergence`: deterministic trajectory form of
  Theorem 9 (`\eqref{eq:thm}`) with step size
  $\eta = (1 - \gamma)\sqrt{2 \log \max_{k \in \mathcal{K}} |\mathcal{A}_k| / (\delta W^2 T)}$.
- `Papers.arxiv_2109_11692.decentralized_npg_convergence_card_globalAction`: deterministic
  trajectory form establishing both the sharp $\frac{\log |\mathcal{A}|}{K}$ rate and
  `\eqref{eq:thm}` under the $(1 - \gamma)$-scaled step size
  $\eta = (1 - \gamma)\sqrt{2 \log |\mathcal{A}| / (\delta K W^2 T)}$.
- `Papers.arxiv_2109_11692.expected_decentralized_npg_convergence`,
  `Papers.arxiv_2109_11692.expected_decentralized_npg_convergence_card_globalAction`:
  expectation-averaged convergence guarantees over stochastic update sequences $\omega \sim
  \mu_\Omega$.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`), Section 4
(`\label{main}`, `\eqref{eq:thm}`), combining the modified
regret lemma (`RegretLemma.lean`) with the three-term error decomposition
(`ErrorDecomposition.lean`) and expectation-averaging envelope (`SharedMDPBounds.lean`).

## Formalization Notes

Theorem 9 in `MARL_NPG.tex` omits the $(1 - \gamma)$ factor in $\eta$; see
`ConvergenceErratum.lean` (`thm9_unscaled_stepsize_counterexample`) and
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Section 4: Theorem 9 Decentralized NPG Convergence (Deterministic & Expectation Forms) -/

section Theorem9

private lemma sum_norm_sq_le_card_mul_sq {K : Type*} [Fintype K] {d : ℕ}
    (w : K → EuclideanSpace ℝ (Fin d)) {W : ℝ} (hw : ∀ k : K, ‖w k‖ ≤ W) :
    ∑ k : K, ‖w k‖ ^ 2 ≤ (Fintype.card K : ℝ) * W ^ 2 :=
  calc ∑ k : K, ‖w k‖ ^ 2 ≤ ∑ _k : K, W ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw k) 2
    _ = (Fintype.card K : ℝ) * W ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)]
variable {A : K → Type*} [∀ k, Fintype (A k)]

private lemma card_globalAction_rate_le [Nonempty K] [∀ k, Nonempty (A k)]
    {T : ℕ} (hT : 0 < T) {γ W δ : ℝ} (hγ₁ : γ < 1) (hW : 0 ≤ W) (hδ : 0 ≤ δ) :
    (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) /
        ((Fintype.card K : ℝ) * (T : ℝ))) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlog := (discreteKLDiv_uniform_le_log_card
    (ProbabilityTheory.uniformPMF (GlobalAction A))).2
  have hden : 0 < (Fintype.card K : ℝ) * (T : ℝ) := by positivity
  have hrad : 2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) /
        ((Fintype.card K : ℝ) * (T : ℝ)) ≤
      2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ) :=
    calc 2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) / ((Fintype.card K : ℝ) * (T : ℝ))
        ≤ 2 * δ * ((Fintype.card K : ℝ) * Real.log (maxActionCard A : ℝ)) /
            ((Fintype.card K : ℝ) * (T : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) hden.le
      _ = 2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ) := by field_simp [hK.ne', hT_pos.ne']
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (div_nonneg hW h1γ.le)

/-- **Section 4 (`\label{thm:main}`, `\eqref{eq:thm}`, deterministic trajectory form,
$\max_{k \in \mathcal{K}} |\mathcal{A}_k|$ step size)** — Dimension-free convergence guarantee for
Algorithm `\ref{alg:npg}` with step size
$\eta = (1 - \gamma)\sqrt{\frac{2 \log \max_{k \in \mathcal{K}} |\mathcal{A}_k|}{\delta W^2 T}}$,
deriving gradient truncation and $s_{N^r_k}$-locality directly from `LocalPolicyAssm` and
`restrictCoords`. -/
theorem decentralized_npg_convergence [Nonempty K] [∀ k, Nonempty (A k)]
    (G : SimpleGraph K) {d T : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (ν : PMF (GlobalState S × GlobalAction A))
    (rad : ℕ) (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (s_ref : GlobalState S) (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ_seq : ℕ → K → EuclideanSpace ℝ (Fin d))
    (w_seq w_star : Fin T → K → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) {W δ κ' c ψ c' φ ε_bias ε_stat : ℝ}
    (hW : 0 < W) (hδ : 0 < δ) (hκ' : 0 ≤ κ')
    (hA : 1 < maxActionCard A)
    (hθ₀ : ∀ k : K, restrictCoords (activeCoords k)ᶜ (θ_seq 0 k) = 0)
    (hπ_init : ∀ s, globalPolicy (fun k ↦ πParam k (θ_seq 0 k)) s =
      ProbabilityTheory.uniformPMF (GlobalAction A))
    (hπ_pos : ∀ (k : K) (θ_k : EuclideanSpace ℝ (Fin d)) (s : GlobalState S) (a_k : A k),
      πParam k θ_k s a_k ≠ 0)
    (hθ_step : ∀ t : Fin T,
      let η := (1 - γ) * Real.sqrt (2 * Real.log (maxActionCard A : ℝ) / (δ * W ^ 2 * (T : ℝ)))
      θ_seq (t.1 + 1) = decentralizedNPGStep η γ (θ_seq t.1) (w_seq t))
    (hw_zero : ∀ (t : Fin T) (k : K), restrictCoords (activeCoords k)ᶜ (w_seq t k) = 0)
    (hw_norm : ∀ (t : Fin T) (k : K), ‖w_seq t k‖ ≤ W)
    (hw_star_norm : ∀ (t : Fin T) (k : K), ‖w_star t k‖ ≤ W)
    (hlocalPol : LocalPolicyAssm G πParam
      (fun k θ_k s a_k ↦ restrictCoords (activeCoords k)
        (gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) θ_k))
      (fun k θ_k ↦ restrictCoords (activeCoords k)ᶜ θ_k = 0) rad)
    (hQ : ∀ t : Fin T, QExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) c ψ)
    (hV : ∀ t : Fin T, VExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) c' φ)
    (hopt : ∀ (t : Fin T) (k : K) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ ≤ W →
      localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k (w_star t k) ≤
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k u)
    (hcov : ∀ (t : Fin T) (k : K) (u : EuclideanSpace ℝ (Fin d)),
      localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) k u ≤
        κ' * localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (fun sa ↦ (ν sa).toReal) k u)
    (hsmooth : ∀ (s : GlobalState S) (a : GlobalAction A),
      TauCeti.HasLipschitzGrad δ
        (fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))
        (gradient fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal)))
    (hε_bias : ∀ (t : Fin T) (k : K),
      localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) k (w_star t k) ≤ ε_bias)
    (hε_stat : ∀ (t : Fin T) (k : K),
      localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k (w_seq t k) -
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k (w_star t k) ≤
        ε_stat) :
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
    Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) μ) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ)) +
        Real.sqrt (κ' * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) +
        (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) / (1 - γ) :=
  decentralized_regret_combine G P r_rew hγ₀ hγ₁ π_star μ ν rad μ_ref ν_ref s_ref
    activeCoords πParam θ_seq w_seq w_star hT hκ' hθ₀ hθ_step hw_zero hw_norm hw_star_norm
    hlocalPol hQ hV hopt hcov hε_bias hε_stat
    (npg_regret_lemma P r_rew hγ₀ hγ₁ π_star μ πParam θ_seq w_seq hT hW hδ hA hπ_init hπ_pos
      hθ_step (fun t ↦ sum_norm_sq_le_card_mul_sq (w_seq t) (hw_norm t)) hsmooth)

/-- **Section 4 (`\label{thm:main}`, `\eqref{eq:thm}`, deterministic form, repaired
$|\mathcal{A}|$-based step size)** — Establishes both the sharp $\frac{\log |\mathcal{A}|}{K}$
rate and Theorem 9 `\eqref{eq:thm}` under the $(1 - \gamma)$-scaled step size
$\eta = (1 - \gamma)\sqrt{\frac{2 \log |\mathcal{A}|}{\delta K W^2 T}}$. -/
theorem decentralized_npg_convergence_card_globalAction [Nonempty K] [∀ k, Nonempty (A k)]
    (G : SimpleGraph K) {d T : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (ν : PMF (GlobalState S × GlobalAction A))
    (rad : ℕ) (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (s_ref : GlobalState S) (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ_seq : ℕ → K → EuclideanSpace ℝ (Fin d))
    (w_seq w_star : Fin T → K → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) {W δ κ' c ψ c' φ ε_bias ε_stat : ℝ}
    (hW : 0 < W) (hδ : 0 < δ) (hκ' : 0 ≤ κ')
    (hA : 1 < Fintype.card (GlobalAction A))
    (hθ₀ : ∀ k : K, restrictCoords (activeCoords k)ᶜ (θ_seq 0 k) = 0)
    (hπ_init : ∀ s, globalPolicy (fun k ↦ πParam k (θ_seq 0 k)) s =
      ProbabilityTheory.uniformPMF (GlobalAction A))
    (hπ_pos : ∀ (k : K) (θ_k : EuclideanSpace ℝ (Fin d)) (s : GlobalState S) (a_k : A k),
      πParam k θ_k s a_k ≠ 0)
    (hθ_step : ∀ t : Fin T,
      let η := (1 - γ) * Real.sqrt (2 * Real.log (Fintype.card (GlobalAction A) : ℝ) /
        (δ * (Fintype.card K : ℝ) * W ^ 2 * (T : ℝ)))
      θ_seq (t.1 + 1) = decentralizedNPGStep η γ (θ_seq t.1) (w_seq t))
    (hw_zero : ∀ (t : Fin T) (k : K), restrictCoords (activeCoords k)ᶜ (w_seq t k) = 0)
    (hw_norm : ∀ (t : Fin T) (k : K), ‖w_seq t k‖ ≤ W)
    (hw_star_norm : ∀ (t : Fin T) (k : K), ‖w_star t k‖ ≤ W)
    (hlocalPol : LocalPolicyAssm G πParam
      (fun k θ_k s a_k ↦ restrictCoords (activeCoords k)
        (gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) θ_k))
      (fun k θ_k ↦ restrictCoords (activeCoords k)ᶜ θ_k = 0) rad)
    (hQ : ∀ t : Fin T, QExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) c ψ)
    (hV : ∀ t : Fin T, VExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) c' φ)
    (hopt : ∀ (t : Fin T) (k : K) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ ≤ W →
      localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k (w_star t k) ≤
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k u)
    (hcov : ∀ (t : Fin T) (k : K) (u : EuclideanSpace ℝ (Fin d)),
      localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) k u ≤
        κ' * localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (fun sa ↦ (ν sa).toReal) k u)
    (hsmooth : ∀ (s : GlobalState S) (a : GlobalAction A),
      TauCeti.HasLipschitzGrad δ
        (fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))
        (gradient fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal)))
    (hε_bias : ∀ (t : Fin T) (k : K),
      localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) k (w_star t k) ≤ ε_bias)
    (hε_stat : ∀ (t : Fin T) (k : K),
      localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k (w_seq t k) -
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k (w_star t k) ≤
        ε_stat) :
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
    Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) μ) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) /
        ((Fintype.card K : ℝ) * (T : ℝ))) +
        Real.sqrt (κ' * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) +
        (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) / (1 - γ) ∧
    (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) /
        ((Fintype.card K : ℝ) * (T : ℝ))) +
        Real.sqrt (κ' * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) +
        (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) / (1 - γ) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ)) +
        Real.sqrt (κ' * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) +
        (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) / (1 - γ) := by
  have hreg := npg_regret_lemma_card_globalAction P r_rew hγ₀ hγ₁ π_star μ πParam θ_seq w_seq
    hT hW hδ hA hπ_init hπ_pos hθ_step
    (fun t ↦ sum_norm_sq_le_card_mul_sq (w_seq t) (hw_norm t)) hsmooth
  refine ⟨decentralized_regret_combine G P r_rew hγ₀ hγ₁ π_star μ ν rad μ_ref ν_ref s_ref
    activeCoords πParam θ_seq w_seq w_star hT hκ' hθ₀ hθ_step hw_zero hw_norm hw_star_norm
    hlocalPol hQ hV hopt hcov hε_bias hε_stat hreg.1, ?_⟩
  linarith [card_globalAction_rate_le (A := A) hT hγ₁ hW.le hδ.le]

private theorem expected_decentralized_npg_of_eta [Nonempty K] [∀ k, Nonempty (A k)]
    (G : SimpleGraph K) {Ω : Type*} {d T : ℕ} [Nonempty (Fin T)] (μ_Ω : PMF Ω)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (ν : PMF (GlobalState S × GlobalAction A))
    (rad : ℕ) (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (s_ref : GlobalState S) (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ_init : K → EuclideanSpace ℝ (Fin d))
    (θ_seq : Ω → ℕ → K → EuclideanSpace ℝ (Fin d))
    (w_seq w_star : Ω → Fin T → K → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) {W δ η κ' c ψ c' φ ε_bias ε_stat L_rate : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hκ' : 0 ≤ κ')
    (hθ_init : ∀ ω, θ_seq ω 0 = θ_init)
    (hθ₀ : ∀ k : K, restrictCoords (activeCoords k)ᶜ (θ_init k) = 0)
    (hθ_step : ∀ (ω : Ω) (t : Fin T),
      θ_seq ω (t.1 + 1) = decentralizedNPGStep η γ (θ_seq ω t.1) (w_seq ω t))
    (hw_zero : ∀ (ω : Ω) (t : Fin T) (k : K), restrictCoords (activeCoords k)ᶜ (w_seq ω t k) = 0)
    (hw_norm : ∀ (ω : Ω) (t : Fin T) (k : K), ‖w_seq ω t k‖ ≤ W)
    (hw_star_norm : ∀ (ω : Ω) (t : Fin T) (k : K), ‖w_star ω t k‖ ≤ W)
    (hlocalPol : LocalPolicyAssm G πParam
      (fun k θ_k s a_k ↦ restrictCoords (activeCoords k)
        (gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) θ_k))
      (fun k θ_k ↦ restrictCoords (activeCoords k)ᶜ θ_k = 0) rad)
    (hQ : ∀ (ω : Ω) (t : Fin T),
      QExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) c ψ)
    (hV : ∀ (ω : Ω) (t : Fin T),
      VExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) c' φ)
    (hopt : ∀ (ω : Ω) (t : Fin T) (k : K) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ ≤ W →
      localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁
          (fun k ↦ πParam k (θ_seq ω t.1 k)) rad μ_ref ν_ref)
        (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
        (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) ν) k (w_star ω t k) ≤
      localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁
          (fun k ↦ πParam k (θ_seq ω t.1 k)) rad μ_ref ν_ref)
        (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
        (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) ν) k u)
    (hcov : ∀ (ω : Ω) (t : Fin T) (k : K) (u : EuclideanSpace ℝ (Fin d)),
      localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) k u ≤
        κ' * localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
          (fun sa ↦ (ν sa).toReal) k u)
    (hπ_pos : ∀ (k : K) (θ_k : EuclideanSpace ℝ (Fin d)) (s : GlobalState S) (a_k : A k),
      πParam k θ_k s a_k ≠ 0)
    (hsmooth : ∀ (s : GlobalState S) (a : GlobalAction A),
      TauCeti.HasLipschitzGrad δ
        (fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))
        (gradient fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal)))
    (hε_bias : ∀ (t : Fin T) (k : K), ∑' ω : Ω, (μ_Ω ω).toReal * localizedLoss
      (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) rad μ_ref ν_ref)
      (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
      (stateActionDist P hγ₀ hγ₁ π_star μ) k (w_star ω t k) ≤ ε_bias)
    (hε_stat : ∀ (t : Fin T) (k : K), ∑' ω : Ω, (μ_Ω ω).toReal *
      (localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁
          (fun k ↦ πParam k (θ_seq ω t.1 k)) rad μ_ref ν_ref)
        (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
        (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) ν) k (w_seq ω t k) -
      localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁
          (fun k ↦ πParam k (θ_seq ω t.1 k)) rad μ_ref ν_ref)
        (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
        (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) ν) k
        (w_star ω t k)) ≤ ε_stat)
    (hreg_ω : ∀ ω : Ω,
      Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
        expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
          expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) μ) ≤
      L_rate + (1 / ((T : ℝ) * (1 - γ))) * ∑ t : Fin T,
        npgErrTerm P r_rew hγ₀ hγ₁ (stateActionDist P hγ₀ hγ₁ π_star μ)
          (fun k ↦ πParam k (θ_seq ω t.1 k)) (localScoreGrad πParam (θ_seq ω t.1))
          (w_seq ω t)) :
    ∑' ω : Ω, (μ_Ω ω).toReal *
        Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
          expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) μ) ≤
      L_rate + Real.sqrt (κ' * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) +
        (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  set η_eff := η / (1 - γ)
  have hη_eff : 0 ≤ η_eff := div_nonneg hη h1γ.le
  have hθ_bdd : ∀ (ω : Ω) (t : Fin T),
      ‖WithLp.toLp 2 (θ_seq ω t.1) - WithLp.toLp 2 θ_init‖ ≤
        (T : ℝ) * (η_eff * (Real.sqrt (Fintype.card K : ℝ) * W)) := fun ω t ↦ by
    have hind : ∀ n ≤ T, ‖WithLp.toLp 2 (θ_seq ω n) - WithLp.toLp 2 θ_init‖ ≤
        (n : ℝ) * (η_eff * (Real.sqrt (Fintype.card K : ℝ) * W)) := fun n hn ↦ by
      induction n with
      | zero => simp [hθ_init ω]
      | succ n ih =>
        have hnT : n < T := Nat.lt_of_succ_le hn
        let tn : Fin T := ⟨n, hnT⟩
        have hstep_sq : ‖WithLp.toLp 2 (θ_seq ω (n + 1)) - WithLp.toLp 2 (θ_seq ω n)‖ ≤
            η_eff * (Real.sqrt (Fintype.card K : ℝ) * W) := by
          have hW_nn : 0 ≤ W := (norm_nonneg _).trans (hw_norm ω tn (Classical.arbitrary K))
          rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2]
          calc ∑ k : K, ‖θ_seq ω (n + 1) k - θ_seq ω n k‖ ^ 2
              = ∑ k : K, ‖η_eff • w_seq ω tn k‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
                  rw [congrFun (hθ_step ω tn) k, decentralizedNPGStep_def, add_sub_cancel_left]
            _ = η_eff ^ 2 * ∑ k : K, ‖w_seq ω tn k‖ ^ 2 := by
                  simp_rw [norm_smul, Real.norm_of_nonneg hη_eff, mul_pow, ← Finset.mul_sum]
            _ ≤ η_eff ^ 2 * ((Fintype.card K : ℝ) * W ^ 2) :=
                  mul_le_mul_of_nonneg_left
                    (sum_norm_sq_le_card_mul_sq (w_seq ω tn) (hw_norm ω tn)) (sq_nonneg _)
            _ = (η_eff * (Real.sqrt (Fintype.card K : ℝ) * W)) ^ 2 := by
                  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        calc ‖WithLp.toLp 2 (θ_seq ω (n + 1)) - WithLp.toLp 2 θ_init‖
            = ‖(WithLp.toLp 2 (θ_seq ω n) - WithLp.toLp 2 θ_init) +
                (WithLp.toLp 2 (θ_seq ω (n + 1)) - WithLp.toLp 2 (θ_seq ω n))‖ := by
                congr 1; abel
          _ ≤ ‖WithLp.toLp 2 (θ_seq ω n) - WithLp.toLp 2 θ_init‖ +
                ‖WithLp.toLp 2 (θ_seq ω (n + 1)) - WithLp.toLp 2 (θ_seq ω n)‖ := norm_add_le _ _
          _ ≤ (n : ℝ) * (η_eff * (Real.sqrt (Fintype.card K : ℝ) * W)) +
                η_eff * (Real.sqrt (Fintype.card K : ℝ) * W) :=
              add_le_add (ih (Nat.le_of_lt hnT)) hstep_sq
          _ = ((n + 1 : ℕ) : ℝ) * (η_eff * (Real.sqrt (Fintype.card K : ℝ) * W)) := by
              push_cast; ring
    exact (hind t.1 t.2.le).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t.2.le)
      (mul_nonneg hη_eff (mul_nonneg (Real.sqrt_nonneg _)
        ((norm_nonneg _).trans (hw_norm ω t (Classical.arbitrary K))))))
  have hθ_zero : ∀ (ω : Ω) (t : Fin T) (k : K),
      restrictCoords (activeCoords k)ᶜ (θ_seq ω t.1 k) = 0 := fun ω t k ↦
    restrictCoords_compl_iterates_eq_zero η γ activeCoords (θ_seq ω) (w_seq ω)
      (fun j ↦ by rw [hθ_init ω]; exact hθ₀ j) (hθ_step ω) (hw_zero ω) t.1 t.2.le k
  obtain ⟨M_V, M_loc, _, _, hV_bdd, _, hA_loc_bdd⟩ :=
    abs_mdp_bounds G P r_rew hγ₀ hγ₁ rad μ_ref ν_ref
  let a_arb : GlobalAction A := Classical.arbitrary _
  let gradGlob : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) →
      GlobalState S → GlobalAction A → PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) :=
    fun θ s a ↦ gradient (fun θ' : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
      Real.log ((globalPolicy (fun k ↦ πParam k (θ'.ofLp k)) s a).toReal)) θ
  let G_max : ℝ := ∑ s : GlobalState S, ∑ a : GlobalAction A,
    ‖gradGlob (WithLp.toLp 2 θ_init) s a‖
  have hgrad_bdd : ∀ (ω : Ω) (t : Fin T) (k : K) (s : GlobalState S) (a_k : A k),
      ‖localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1) k s a_k‖ ≤
        δ * ((T : ℝ) * (η_eff * (Real.sqrt (Fintype.card K : ℝ) * W))) + G_max :=
    fun ω t k s a_k ↦ by
      let s' := ProbabilityTheory.spliceConfig (ball G k rad) s s_ref
      let a : GlobalAction A := fun j ↦ if hj : j = k then hj ▸ a_k else a_arb j
      have ha_k : a k = a_k := by simp [a]
      have hdiff : DifferentiableAt ℝ
          (fun θ' : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
            Real.log ((globalPolicy (fun k ↦ πParam k (θ'.ofLp k)) s' a).toReal))
          (WithLp.toLp 2 (θ_seq ω t.1)) :=
        ((hsmooth s' a).hasFDerivAt (WithLp.toLp 2 (θ_seq ω t.1))).differentiableAt
      have hcoord := gradient_log_globalPolicy_ofLp_eq πParam (θ_seq ω t.1) s' a
        (fun j θ_j ↦ hπ_pos j θ_j s' (a j)) hdiff k
      rw [ha_k] at hcoord
      have hlip := (hsmooth s' a).lipschitz
        (WithLp.toLp 2 (θ_seq ω t.1)) (WithLp.toLp 2 θ_init)
      have h0 : ‖gradGlob (WithLp.toLp 2 θ_init) s' a‖ ≤ G_max :=
        (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)).trans
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ s'))
      calc ‖localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1) k s a_k‖
          ≤ ‖localScoreGrad πParam (θ_seq ω t.1) k s' a_k‖ := by
              rw [localizedScoreGrad_def, truncLocalScoreGrad_def]; exact norm_restrictCoords_le _ _
        _ = ‖(gradGlob (WithLp.toLp 2 (θ_seq ω t.1)) s' a).ofLp k‖ := by rw [hcoord]
        _ ≤ ‖gradGlob (WithLp.toLp 2 (θ_seq ω t.1)) s' a‖ := PiLp.norm_apply_le _ k
        _ = ‖(gradGlob (WithLp.toLp 2 (θ_seq ω t.1)) s' a - gradGlob (WithLp.toLp 2 θ_init) s' a) +
              gradGlob (WithLp.toLp 2 θ_init) s' a‖ := by rw [sub_add_cancel]
        _ ≤ ‖gradGlob (WithLp.toLp 2 (θ_seq ω t.1)) s' a - gradGlob (WithLp.toLp 2 θ_init) s' a‖ +
              ‖gradGlob (WithLp.toLp 2 θ_init) s' a‖ := norm_add_le _ _
        _ ≤ δ * ‖WithLp.toLp 2 (θ_seq ω t.1) - WithLp.toLp 2 θ_init‖ + G_max :=
              add_le_add hlip h0
        _ ≤ δ * ((T : ℝ) * (η_eff * (Real.sqrt (Fintype.card K : ℝ) * W))) + G_max :=
              add_le_add_left (mul_le_mul_of_nonneg_left (hθ_bdd ω t) hδ) G_max
  let B_grad : ℝ := δ * ((T : ℝ) * (η_eff * (Real.sqrt (Fintype.card K : ℝ) * W))) + G_max
  let B_loss : ℝ := (M_loc + B_grad * W) ^ 2
  have hloss_bdd : ∀ (dist_sa : GlobalState S × GlobalAction A → ℝ),
      (∀ sa, 0 ≤ dist_sa sa) → (∑ s : GlobalState S, ∑ a : GlobalAction A, dist_sa (s, a) = 1) →
      ∀ (ω : Ω) (t : Fin T) (k : K) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ ≤ W →
      localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k))
        rad μ_ref ν_ref) (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
        dist_sa k u ≤ B_loss := fun dist_sa hdn hds ω t k u hu ↦ by
    rw [localizedLoss_def]
    calc _ ≤ ∑ s : GlobalState S, ∑ a : GlobalAction A, dist_sa (s, a) * B_loss :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (by
              have hi : |inner ℝ (localizedScoreGrad G activeCoords πParam rad s_ref
                  (θ_seq ω t.1) k s (a k)) u| ≤ B_grad * W :=
                (abs_real_inner_le_norm _ _).trans (mul_le_mul (hgrad_bdd ω t k s (a k)) hu
                  (norm_nonneg _) ((norm_nonneg _).trans (hgrad_bdd ω t k s (a k))))
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _)
                ((abs_sub _ _).trans (add_le_add (hA_loc_bdd _ k s a) hi)) 2) (hdn (s, a))
      _ = B_loss := by simp_rw [← Finset.sum_mul]; rw [hds, one_mul]
  let F : Ω → ℝ := fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
    expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
      expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) μ)
  let L_b : Ω → Fin T → K → ℝ := fun ω t k ↦
    localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k))
      rad μ_ref ν_ref) (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
      (stateActionDist P hγ₀ hγ₁ π_star μ) k (w_star ω t k)
  let L_s : Ω → Fin T → K → ℝ := fun ω t k ↦
    localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k))
      rad μ_ref ν_ref) (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
      (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) ν) k (w_seq ω t k) -
    localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k))
      rad μ_ref ν_ref) (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
      (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) ν) k (w_star ω t k)
  have hF_bdd : ∀ ω, |F ω| ≤ 2 * M_V := fun ω ↦ by
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) μ)
    change |Finset.univ.inf' Finset.univ_nonempty _| ≤ 2 * M_V; rw [ht]
    exact (abs_sub _ _).trans (by
      linarith [hV_bdd π_star μ, hV_bdd (fun k ↦ πParam k (θ_seq ω t.1 k)) μ])
  have hLb_nn : ∀ ω t k, 0 ≤ L_b ω t k := fun ω t k ↦ by
    dsimp only [L_b]; rw [localizedLoss_def]
    exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (stateActionDist_nonneg P hγ₀ hγ₁ π_star μ (s, a)) (sq_nonneg _)
  have hLs_nn : ∀ ω t k, 0 ≤ L_s ω t k := fun ω t k ↦
    sub_nonneg.mpr (hopt ω t k (w_seq ω t k) (hw_norm ω t k))
  have hLb_bdd : ∀ ω t k, L_b ω t k ≤ B_loss := fun ω t k ↦
    hloss_bdd _ (stateActionDist_nonneg P hγ₀ hγ₁ π_star μ)
      (sum_stateActionDist_eq_one P hγ₀ hγ₁ π_star μ) ω t k (w_star ω t k) (hw_star_norm ω t k)
  have hLs_bdd : ∀ ω t k, L_s ω t k ≤ B_loss := fun ω t k ↦ by
    set π_ω := fun j ↦ πParam j (θ_seq ω t.1 j)
    have h1 := hloss_bdd (stateActionVisitation P hγ₀ hγ₁ π_ω ν)
      (stateActionVisitation_nonneg P hγ₀ hγ₁ π_ω ν)
      (sum_stateActionVisitation_eq_one' P hγ₀ hγ₁ π_ω ν) ω t k (w_seq ω t k) (hw_norm ω t k)
    have h2 : 0 ≤ localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ π_ω rad μ_ref ν_ref)
        (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
        (stateActionVisitation P hγ₀ hγ₁ π_ω ν) k (w_star ω t k) := by
      rw [localizedLoss_def]
      exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
        mul_nonneg (stateActionVisitation_nonneg P hγ₀ hγ₁ π_ω ν (s, a)) (sq_nonneg _)
    dsimp only [L_s, π_ω] at h1 h2 ⊢; linarith
  have htraj : ∀ ω : Ω, F ω ≤ L_rate + (1 / ((T : ℝ) * (1 - γ))) * ∑ t : Fin T,
      ((c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) + (1 / (Fintype.card K : ℝ)) * ∑ k : K,
        (Real.sqrt (L_b ω t k) + Real.sqrt ((κ' / (1 - γ)) * L_s ω t k))) := fun ω ↦ by
    have herr_sum : ∑ t : Fin T, npgErrTerm P r_rew hγ₀ hγ₁ (stateActionDist P hγ₀ hγ₁ π_star μ)
          (fun k ↦ πParam k (θ_seq ω t.1 k)) (localScoreGrad πParam (θ_seq ω t.1)) (w_seq ω t) ≤
        ∑ t : Fin T, ((c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) + (1 / (Fintype.card K : ℝ)) *
          ∑ k : K, (Real.sqrt (L_b ω t k) + Real.sqrt ((κ' / (1 - γ)) * L_s ω t k))) :=
      Finset.sum_le_sum fun t _ ↦ (npgErrTerm_bound_step G P r_rew hγ₀ hγ₁ π_star μ ν rad μ_ref
        ν_ref s_ref activeCoords πParam (θ_seq ω t.1) (w_seq ω t) (w_star ω t) hκ' (hθ_zero ω t)
        (hw_zero ω t) (hw_norm ω t) (hw_star_norm ω t) hlocalPol (hQ ω t) (hV ω t) (hopt ω t)
        (hcov ω t)).trans_eq (by simp_rw [Finset.sum_add_distrib, mul_add]; ring)
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    exact (hreg_ω ω).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left herr_sum (by positivity)) L_rate)
  exact tsum_pmf_regret_envelope μ_Ω hT h1γ hκ' F L_b L_s hF_bdd hLb_nn hLs_nn hLb_bdd hLs_bdd
    htraj hε_bias hε_stat

/-- **Section 4 (`\label{thm:main}`, `\eqref{eq:thm}`, expectation-averaged form,
$\max_{k \in \mathcal{K}} |\mathcal{A}_k|$ step size)** — Dimension-free convergence guarantee in
expectation over stochastic update sequences $\omega \sim \mu_\Omega$ with step size
$\eta = (1 - \gamma)\sqrt{\frac{2 \log \max_{k \in \mathcal{K}} |\mathcal{A}_k|}{\delta W^2 T}}$. -/
theorem expected_decentralized_npg_convergence [Nonempty K] [∀ k, Nonempty (A k)]
    (G : SimpleGraph K) {Ω : Type*} {d T : ℕ} (μ_Ω : PMF Ω)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (ν : PMF (GlobalState S × GlobalAction A))
    (rad : ℕ) (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (s_ref : GlobalState S) (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ_init : K → EuclideanSpace ℝ (Fin d))
    (θ_seq : Ω → ℕ → K → EuclideanSpace ℝ (Fin d))
    (w_seq w_star : Ω → Fin T → K → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) {W δ κ' c ψ c' φ ε_bias ε_stat : ℝ}
    (hW : 0 < W) (hδ : 0 < δ) (hκ' : 0 ≤ κ')
    (hA : 1 < maxActionCard A)
    (hθ_init : ∀ ω, θ_seq ω 0 = θ_init)
    (hθ₀ : ∀ k : K, restrictCoords (activeCoords k)ᶜ (θ_init k) = 0)
    (hπ_init : ∀ s, globalPolicy (fun k ↦ πParam k (θ_init k)) s =
      ProbabilityTheory.uniformPMF (GlobalAction A))
    (hπ_pos : ∀ (k : K) (θ_k : EuclideanSpace ℝ (Fin d)) (s : GlobalState S) (a_k : A k),
      πParam k θ_k s a_k ≠ 0)
    (hθ_step : ∀ (ω : Ω) (t : Fin T),
      let η := (1 - γ) * Real.sqrt (2 * Real.log (maxActionCard A : ℝ) / (δ * W ^ 2 * (T : ℝ)))
      θ_seq ω (t.1 + 1) = decentralizedNPGStep η γ (θ_seq ω t.1) (w_seq ω t))
    (hw_zero : ∀ (ω : Ω) (t : Fin T) (k : K), restrictCoords (activeCoords k)ᶜ (w_seq ω t k) = 0)
    (hw_norm : ∀ (ω : Ω) (t : Fin T) (k : K), ‖w_seq ω t k‖ ≤ W)
    (hw_star_norm : ∀ (ω : Ω) (t : Fin T) (k : K), ‖w_star ω t k‖ ≤ W)
    (hlocalPol : LocalPolicyAssm G πParam
      (fun k θ_k s a_k ↦ restrictCoords (activeCoords k)
        (gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) θ_k))
      (fun k θ_k ↦ restrictCoords (activeCoords k)ᶜ θ_k = 0) rad)
    (hQ : ∀ (ω : Ω) (t : Fin T),
      QExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) c ψ)
    (hV : ∀ (ω : Ω) (t : Fin T),
      VExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) c' φ)
    (hopt : ∀ (ω : Ω) (t : Fin T) (k : K) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ ≤ W →
      localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) rad
            μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) ν) k
          (w_star ω t k) ≤
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) rad
            μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) ν) k u)
    (hcov : ∀ (ω : Ω) (t : Fin T) (k : K) (u : EuclideanSpace ℝ (Fin d)),
      localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) k u ≤
        κ' * localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
          (fun sa ↦ (ν sa).toReal) k u)
    (hsmooth : ∀ (s : GlobalState S) (a : GlobalAction A),
      TauCeti.HasLipschitzGrad δ
        (fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))
        (gradient fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal)))
    (hε_bias : ∀ (t : Fin T) (k : K),
      ∑' ω : Ω, (μ_Ω ω).toReal *
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) rad
            μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) k (w_star ω t k) ≤ ε_bias)
    (hε_stat : ∀ (t : Fin T) (k : K),
      ∑' ω : Ω, (μ_Ω ω).toReal *
        (localizedLoss
            (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) rad
              μ_ref ν_ref)
            (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
            (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) ν) k
            (w_seq ω t k) -
          localizedLoss
            (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) rad
              μ_ref ν_ref)
            (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
            (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) ν) k
            (w_star ω t k)) ≤ ε_stat) :
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
    ∑' ω : Ω, (μ_Ω ω).toReal *
        Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
          expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) μ) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ)) +
        Real.sqrt (κ' * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) +
        (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) / (1 - γ) := by
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
  let η := (1 - γ) * Real.sqrt (2 * Real.log (maxActionCard A : ℝ) / (δ * W ^ 2 * (T : ℝ)))
  have hη : 0 ≤ η := mul_nonneg (sub_nonneg.mpr hγ₁.le) (Real.sqrt_nonneg _)
  exact expected_decentralized_npg_of_eta G μ_Ω P r_rew hγ₀ hγ₁ π_star μ ν rad μ_ref ν_ref
    s_ref activeCoords πParam θ_init θ_seq w_seq w_star hT hδ.le hη hκ' hθ_init hθ₀ hθ_step
    hw_zero hw_norm hw_star_norm hlocalPol hQ hV hopt hcov hπ_pos hsmooth hε_bias hε_stat
    fun ω ↦ npg_regret_lemma P r_rew hγ₀ hγ₁ π_star μ πParam (θ_seq ω) (w_seq ω) hT hW hδ hA
      (fun s ↦ by rw [hθ_init ω]; exact hπ_init s) hπ_pos (hθ_step ω)
      (fun t ↦ sum_norm_sq_le_card_mul_sq (w_seq ω t) (hw_norm ω t)) hsmooth

/-- **Section 4 (`\label{thm:main}`, `\eqref{eq:thm}`, expectation-averaged form, repaired
$|\mathcal{A}|$-based step size)** — Establishes both the sharp $\frac{\log |\mathcal{A}|}{K}$
rate and Theorem 9 `\eqref{eq:thm}` in expectation over $\omega \sim \mu_\Omega$ under the
$(1 - \gamma)$-scaled step size
$\eta = (1 - \gamma)\sqrt{\frac{2 \log |\mathcal{A}|}{\delta K W^2 T}}$. -/
theorem expected_decentralized_npg_convergence_card_globalAction
    [Nonempty K] [∀ k, Nonempty (A k)]
    (G : SimpleGraph K) {Ω : Type*} {d T : ℕ} (μ_Ω : PMF Ω)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (ν : PMF (GlobalState S × GlobalAction A))
    (rad : ℕ) (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (s_ref : GlobalState S) (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ_init : K → EuclideanSpace ℝ (Fin d))
    (θ_seq : Ω → ℕ → K → EuclideanSpace ℝ (Fin d))
    (w_seq w_star : Ω → Fin T → K → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) {W δ κ' c ψ c' φ ε_bias ε_stat : ℝ}
    (hW : 0 < W) (hδ : 0 < δ) (hκ' : 0 ≤ κ')
    (hA : 1 < Fintype.card (GlobalAction A))
    (hθ_init : ∀ ω, θ_seq ω 0 = θ_init)
    (hθ₀ : ∀ k : K, restrictCoords (activeCoords k)ᶜ (θ_init k) = 0)
    (hπ_init : ∀ s, globalPolicy (fun k ↦ πParam k (θ_init k)) s =
      ProbabilityTheory.uniformPMF (GlobalAction A))
    (hπ_pos : ∀ (k : K) (θ_k : EuclideanSpace ℝ (Fin d)) (s : GlobalState S) (a_k : A k),
      πParam k θ_k s a_k ≠ 0)
    (hθ_step : ∀ (ω : Ω) (t : Fin T),
      let η := (1 - γ) * Real.sqrt (2 * Real.log (Fintype.card (GlobalAction A) : ℝ) /
        (δ * (Fintype.card K : ℝ) * W ^ 2 * (T : ℝ)))
      θ_seq ω (t.1 + 1) = decentralizedNPGStep η γ (θ_seq ω t.1) (w_seq ω t))
    (hw_zero : ∀ (ω : Ω) (t : Fin T) (k : K), restrictCoords (activeCoords k)ᶜ (w_seq ω t k) = 0)
    (hw_norm : ∀ (ω : Ω) (t : Fin T) (k : K), ‖w_seq ω t k‖ ≤ W)
    (hw_star_norm : ∀ (ω : Ω) (t : Fin T) (k : K), ‖w_star ω t k‖ ≤ W)
    (hlocalPol : LocalPolicyAssm G πParam
      (fun k θ_k s a_k ↦ restrictCoords (activeCoords k)
        (gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) θ_k))
      (fun k θ_k ↦ restrictCoords (activeCoords k)ᶜ θ_k = 0) rad)
    (hQ : ∀ (ω : Ω) (t : Fin T),
      QExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) c ψ)
    (hV : ∀ (ω : Ω) (t : Fin T),
      VExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) c' φ)
    (hopt : ∀ (ω : Ω) (t : Fin T) (k : K) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ ≤ W →
      localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) rad
            μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) ν) k
          (w_star ω t k) ≤
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) rad
            μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) ν) k u)
    (hcov : ∀ (ω : Ω) (t : Fin T) (k : K) (u : EuclideanSpace ℝ (Fin d)),
      localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) k u ≤
        κ' * localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
          (fun sa ↦ (ν sa).toReal) k u)
    (hsmooth : ∀ (s : GlobalState S) (a : GlobalAction A),
      TauCeti.HasLipschitzGrad δ
        (fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))
        (gradient fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal)))
    (hε_bias : ∀ (t : Fin T) (k : K),
      ∑' ω : Ω, (μ_Ω ω).toReal *
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) rad
            μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) k (w_star ω t k) ≤ ε_bias)
    (hε_stat : ∀ (t : Fin T) (k : K),
      ∑' ω : Ω, (μ_Ω ω).toReal *
        (localizedLoss
            (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) rad
              μ_ref ν_ref)
            (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
            (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) ν) k
            (w_seq ω t k) -
          localizedLoss
            (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) rad
              μ_ref ν_ref)
            (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq ω t.1))
            (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) ν) k
            (w_star ω t k)) ≤ ε_stat) :
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
    ∑' ω : Ω, (μ_Ω ω).toReal *
        Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
          expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq ω t.1 k)) μ) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) /
        ((Fintype.card K : ℝ) * (T : ℝ))) +
        Real.sqrt (κ' * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) +
        (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) / (1 - γ) ∧
    (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) /
        ((Fintype.card K : ℝ) * (T : ℝ))) +
        Real.sqrt (κ' * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) +
        (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) / (1 - γ) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ)) +
        Real.sqrt (κ' * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) +
        (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) / (1 - γ) := by
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
  let η := (1 - γ) * Real.sqrt (2 * Real.log (Fintype.card (GlobalAction A) : ℝ) /
    (δ * (Fintype.card K : ℝ) * W ^ 2 * (T : ℝ)))
  have hη : 0 ≤ η := mul_nonneg (sub_nonneg.mpr hγ₁.le) (Real.sqrt_nonneg _)
  have hmain := expected_decentralized_npg_of_eta G μ_Ω P r_rew hγ₀ hγ₁ π_star μ ν rad μ_ref ν_ref
    s_ref activeCoords πParam θ_init θ_seq w_seq w_star hT hδ.le hη hκ' hθ_init hθ₀ hθ_step
    hw_zero hw_norm hw_star_norm hlocalPol hQ hV hopt hcov hπ_pos hsmooth hε_bias hε_stat
    fun ω ↦ (npg_regret_lemma_card_globalAction P r_rew hγ₀ hγ₁ π_star μ πParam (θ_seq ω)
      (w_seq ω) hT hW hδ hA (fun s ↦ by rw [hθ_init ω]; exact hπ_init s) hπ_pos (hθ_step ω)
      (fun t ↦ sum_norm_sq_le_card_mul_sq (w_seq ω t) (hw_norm ω t)) hsmooth).1
  refine ⟨hmain, ?_⟩
  linarith [card_globalAction_rate_le (A := A) hT hγ₁ hW.le hδ.le]

end Theorem9

end Papers.arxiv_2109_11692
