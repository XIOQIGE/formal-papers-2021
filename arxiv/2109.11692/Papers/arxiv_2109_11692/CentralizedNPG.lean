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

public import Papers.arxiv_2109_11692.RegretLemma
public import Papers.arxiv_2109_11692.SharedMDPBounds

import Papers.arxiv_2109_11692.SamplerStatisticalError
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Centralized Natural Policy Gradient and Multi-Agent Regret Bounds

Formalizes Section 3 (`\label{NPG}`, `\eqref{eq:agar}`, `\eqref{eq:gua}`) of Alfano and Rebeschini
(2021), *Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning*
(`arXiv:2109.11692v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_11692.centralizedScoreGrad`,
  `Papers.arxiv_2109_11692.centralizedScoreCovQuad`,
  `Papers.arxiv_2109_11692.centralizedNPGStep`: centralized log-policy score gradient,
  score-covariance quadratic form $\Sigma_\nu^\theta$, and $(1 - \gamma)$-rescaled NPG update.
- `Papers.arxiv_2109_11692.centralizedScoreCovQuad_sub_le_centralizedLoss_sub`,
  `Papers.arxiv_2109_11692.centralizedScoreCovQuad_le_of_div_le`,
  `Papers.arxiv_2109_11692.one_sub_mul_centralizedScoreCovQuad_le`: first-order ball optimality
  and concentrability / visitation lower-bound inequalities.
- `Papers.arxiv_2109_11692.centralized_npg_time_avg_bound`,
  `Papers.arxiv_2109_11692.centralized_npg_agarwal_bound`: Section 3 (`\eqref{eq:agar}`)
  centralized NPG time-averaged and best-iterate convergence guarantees with radius $W$.
- `Papers.arxiv_2109_11692.centralized_marl_npg_bound`: Section 3.1 (`\eqref{eq:gua}`)
  multi-agent centralized NPG convergence bound with radius $\sqrt{K}\,W$ exhibiting the linear
  $K$ factor.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`), Section 3
(`\label{NPG}`, `\eqref{eq:npg_update2}`, `\eqref{eq:agar}`, `\eqref{eq:gua}`).

## Formalization Notes

In Section 3 (`\eqref{eq:npg_update2}`, `\eqref{eq:agar}`, `\eqref{eq:gua}`, lines 326–362 of
`MARL_NPG.tex`), pairing `\eqref{eq:npg_update2}`
($\theta^{(t+1)} = \theta^{(t)} + \frac{\eta}{1 - \gamma} w^\star$) with unscaled
$\eta = \sqrt{2 \log |\mathcal{A}| / (\delta W^2 T)}$ (or
$\sqrt{2 \log |\mathcal{A}| / (\delta K W^2 T)}$) divides by $(1 - \gamma)$ a second time relative
to Appendix E.1 (`Lemma 18`); `CentralizedNPG.lean` formalizes the $(1 - \gamma)$-scaled step size
$\eta = (1 - \gamma)\sqrt{\dots}$, and `ConvergenceErratum.lean`
(`centralized_npg_unscaled_stepsize_counterexample`) refutes the unscaled formula. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Least-Squares Optimality, Concentrability, and Centralized NPG (Section 3) -/

section CentralizedNPG

/-- Centralized global score gradient $\nabla_\theta \log \pi_\theta(a \mid s)$ on a real Hilbert
parameter space $E$ (Section 3). -/
def centralizedScoreGrad {K : Type*} [Fintype K]
    {S : K → Type*} {A : K → Type*} [∀ k, Fintype (A k)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (πParam : E → ∀ k, GlobalState S → PMF (A k)) (θ : E)
    (s : GlobalState S) (a : GlobalAction A) : E :=
  gradient (fun θ' : E ↦ Real.log ((globalPolicy (πParam θ') s a).toReal)) θ

/-- Definitional unfolding of `centralizedScoreGrad`. -/
lemma centralizedScoreGrad_def {K : Type*} [Fintype K]
    {S : K → Type*} {A : K → Type*} [∀ k, Fintype (A k)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (πParam : E → ∀ k, GlobalState S → PMF (A k)) (θ : E)
    (s : GlobalState S) (a : GlobalAction A) :
    centralizedScoreGrad πParam θ s a =
      gradient (fun θ' : E ↦ Real.log ((globalPolicy (πParam θ') s a).toReal)) θ := by rfl

/-- Pointwise evaluation of `centralizedScoreGrad`. -/
@[simp, grind =]
lemma centralizedScoreGrad_apply {K : Type*} [Fintype K]
    {S : K → Type*} {A : K → Type*} [∀ k, Fintype (A k)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (πParam : E → ∀ k, GlobalState S → PMF (A k)) (θ : E)
    (s : GlobalState S) (a : GlobalAction A) :
    centralizedScoreGrad πParam θ s a =
      gradient (fun θ' : E ↦ Real.log ((globalPolicy (πParam θ') s a).toReal)) θ := by rfl

/-- Quadratic form $w^\top \Sigma_\nu^\theta w = \mathbb{E}_{s, a \sim \nu}
[\langle \nabla_\theta \log \pi_\theta(a \mid s), w \rangle^2]$ associated with the centralized
score covariance operator $\Sigma_\nu^\theta$ in Section 3. -/
def centralizedScoreCovQuad {K : Type*} {S : K → Type*} {A : K → Type*} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype (GlobalState S)]
    [Fintype (GlobalAction A)] (gradLogGlob : GlobalState S → GlobalAction A → E)
    (dist_sa : GlobalState S × GlobalAction A → ℝ) (w : E) : ℝ :=
  ∑ s : GlobalState S, ∑ a : GlobalAction A, dist_sa (s, a) * (inner ℝ (gradLogGlob s a) w) ^ 2

/-- Definitional unfolding of `centralizedScoreCovQuad`. -/
lemma centralizedScoreCovQuad_def {K : Type*} {S : K → Type*} {A : K → Type*} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype (GlobalState S)]
    [Fintype (GlobalAction A)] (gradLogGlob : GlobalState S → GlobalAction A → E)
    (dist_sa : GlobalState S × GlobalAction A → ℝ) (w : E) :
    centralizedScoreCovQuad gradLogGlob dist_sa w =
      ∑ s : GlobalState S, ∑ a : GlobalAction A,
        dist_sa (s, a) * (inner ℝ (gradLogGlob s a) w) ^ 2 := by rfl

/-- Centralized Natural Policy Gradient parameter update step (Section 3, `\eqref{eq:npg_update2}`):
$\theta^{(t+1)} = \theta^{(t)} + \frac{\eta}{1 - \gamma} w^{(t)}$. -/
def centralizedNPGStep {E : Type*} [AddCommGroup E] [Module ℝ E] (η γ : ℝ) (θ w : E) : E :=
  θ + (η / (1 - γ)) • w

/-- Definitional unfolding of `centralizedNPGStep`. -/
lemma centralizedNPGStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (η γ : ℝ) (θ w : E) :
    centralizedNPGStep η γ θ w = θ + (η / (1 - γ)) • w := by rfl

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)]
variable {A : K → Type*} [∀ k, Fintype (A k)]

/-- First-order ball optimality inequality for `centralizedLoss`: if $w_\star$ minimizes
`centralizedLoss A_glob gradLogGlob dist_sa` over $\{u \in E : \|u\| \le R\}$ and $\|w\| \le R$,
then $(w_\star - w)^\top \Sigma_{\mathrm{dist}} (w_\star - w) \le L(w) - L(w_\star)$. -/
lemma centralizedScoreCovQuad_sub_le_centralizedLoss_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A_glob : GlobalState S → GlobalAction A → ℝ)
    (gradLogGlob : GlobalState S → GlobalAction A → E)
    (dist_sa : GlobalState S × GlobalAction A → ℝ)
    {R : ℝ} {w w_star : E} (hw : ‖w‖ ≤ R) (hw_star : ‖w_star‖ ≤ R)
    (hopt : ∀ u : E, ‖u‖ ≤ R → centralizedLoss A_glob gradLogGlob dist_sa w_star ≤
      centralizedLoss A_glob gradLogGlob dist_sa u) :
    centralizedScoreCovQuad gradLogGlob dist_sa (w_star - w) ≤
      centralizedLoss A_glob gradLogGlob dist_sa w -
        centralizedLoss A_glob gradLogGlob dist_sa w_star := by
  set Δ : E := w - w_star
  set L₁ : ℝ := ∑ s : GlobalState S, ∑ a : GlobalAction A, dist_sa (s, a) *
    (-2 * (A_glob s a - inner ℝ (gradLogGlob s a) w_star) * inner ℝ (gradLogGlob s a) Δ)
  set Q : ℝ := centralizedScoreCovQuad gradLogGlob dist_sa Δ
  have hpoly : ∀ τ : ℝ, centralizedLoss A_glob gradLogGlob dist_sa (w_star + τ • Δ) -
      centralizedLoss A_glob gradLogGlob dist_sa w_star = τ * L₁ + τ ^ 2 * Q := fun τ ↦ by
    simp only [centralizedLoss_def, centralizedScoreCovQuad_def, L₁, Q, ← Finset.sum_sub_distrib]
    have hpt : ∀ s a, dist_sa (s, a) * ((A_glob s a - inner ℝ (gradLogGlob s a) (w_star + τ • Δ)) ^
        2 - (A_glob s a - inner ℝ (gradLogGlob s a) w_star) ^ 2) =
        τ * (dist_sa (s, a) * (-2 * (A_glob s a - inner ℝ (gradLogGlob s a) w_star) *
          inner ℝ (gradLogGlob s a) Δ)) +
          τ ^ 2 * (dist_sa (s, a) * (inner ℝ (gradLogGlob s a) Δ) ^ 2) := fun s a ↦ by
      rw [inner_add_right, inner_smul_right]; ring
    simp_rw [← mul_sub, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfeas : ∀ τ : ℝ, 0 < τ → τ < 1 → 0 ≤ L₁ + τ * Q := fun τ hτ₀ hτ₁ ↦ by
    have hcomb : w_star + τ • Δ = (1 - τ) • w_star + τ • w := by dsimp only [Δ]; module
    have hnorm : ‖w_star + τ • Δ‖ ≤ R := by
      rw [hcomb]
      calc ‖(1 - τ) • w_star + τ • w‖ ≤ ‖(1 - τ) • w_star‖ + ‖τ • w‖ := norm_add_le _ _
        _ = (1 - τ) * ‖w_star‖ + τ * ‖w‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg hτ₀.le]
        _ ≤ (1 - τ) * R + τ * R := add_le_add
            (mul_le_mul_of_nonneg_left hw_star (by linarith)) (mul_le_mul_of_nonneg_left hw hτ₀.le)
        _ = R := by ring
    exact nonneg_of_mul_nonneg_right (by linarith [hpoly τ, hopt _ hnorm]) hτ₀
  have hL₁ : 0 ≤ L₁ := by
    by_contra hlt; push Not at hlt
    rcases le_or_gt Q 0 with hQ | hQ
    · have := hfeas (1 / 2) (by norm_num) (by norm_num); nlinarith
    · set τ₀ := min (1 / 2) ((-L₁) / (2 * Q))
      have hm := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) ((-L₁) / (2 * Q))) hQ.le
      rw [show ((-L₁) / (2 * Q)) * Q = (-L₁) / 2 from by field_simp [hQ.ne']] at hm
      linarith [hfeas τ₀ (lt_min (by norm_num) (div_pos (by linarith) (by positivity)))
        (lt_of_le_of_lt (min_le_left _ _) (by norm_num))]
  have hat1 := hpoly 1
  rw [show w_star + (1 : ℝ) • Δ = w by simp [Δ], one_mul, one_pow, one_mul] at hat1
  have hQ_symm : centralizedScoreCovQuad gradLogGlob dist_sa (w_star - w) = Q := by
    simp only [centralizedScoreCovQuad_def, Q, Δ]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show w_star - w = -(w - w_star) by abel, inner_neg_right, neg_sq]
  linarith

omit [Fintype K] [DecidableEq K] [(k : K) → Fintype (S k)] [(k : K) → Fintype (A k)] in
/-- Guarded ratio concentrability implies multiplicative score-covariance concentrability without
division-by-zero degeneracy. -/
lemma centralizedScoreCovQuad_le_of_div_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype (GlobalState S)] [Fintype (GlobalAction A)]
    (gradLogGlob : GlobalState S → GlobalAction A → E)
    {d_star ν_dist : GlobalState S × GlobalAction A → ℝ} (hν_nonneg : ∀ sa, 0 ≤ ν_dist sa)
    {κ : ℝ} (hker : ∀ w : E, centralizedScoreCovQuad gradLogGlob ν_dist w = 0 →
      centralizedScoreCovQuad gradLogGlob d_star w = 0)
    (hdiv : ∀ w : E, centralizedScoreCovQuad gradLogGlob ν_dist w ≠ 0 →
      centralizedScoreCovQuad gradLogGlob d_star w /
        centralizedScoreCovQuad gradLogGlob ν_dist w ≤ κ) (w : E) :
    centralizedScoreCovQuad gradLogGlob d_star w ≤
      κ * centralizedScoreCovQuad gradLogGlob ν_dist w := by
  by_cases hz : centralizedScoreCovQuad gradLogGlob ν_dist w = 0
  · rw [hker w hz, hz, mul_zero]
  · have hnn : 0 ≤ centralizedScoreCovQuad gradLogGlob ν_dist w :=
      Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg (hν_nonneg _) (sq_nonneg _)
    exact (div_le_iff₀ (lt_of_le_of_ne hnn (Ne.symm hz))).mp (hdiv w hz)

/-- Visitation lower bound $(1 - \gamma)\, w^\top \Sigma_\nu^\theta w \le
w^\top \Sigma_{d^\pi_\nu}^\theta w$ for centralized score-covariance quadratic forms. -/
lemma one_sub_mul_centralizedScoreCovQuad_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A))
    (gradLogGlob : GlobalState S → GlobalAction A → E) (w : E) :
    (1 - γ) * centralizedScoreCovQuad gradLogGlob (fun sa ↦ (ν sa).toReal) w ≤
      centralizedScoreCovQuad gradLogGlob (stateActionVisitation P hγ₀ hγ₁ π ν) w := by
  simp only [centralizedScoreCovQuad_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (one_sub_mul_le_stateActionVisitation P hγ₀ hγ₁ π ν (s, a)) (sq_nonneg _)

private theorem centralized_npg_trajectory_time_avg [Nonempty K] [∀ k, Nonempty (A k)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)) (r : ∀ k, S k → A k → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π_star : ∀ k, GlobalState S → PMF (A k))
    (μ : PMF (GlobalState S)) (ν : PMF (GlobalState S × GlobalAction A))
    (πParam : E → ∀ k, GlobalState S → PMF (A k)) (θ_seq : ℕ → E) (w_seq w_star : Fin T → E)
    (hT : 0 < T) {W δ κ : ℝ} (hW : 0 < W) (hδ : 0 < δ) (hκ : 0 ≤ κ)
    (hA : 1 < Fintype.card (GlobalAction A))
    (hπ_init : ∀ s, globalPolicy (πParam (θ_seq 0)) s =
      ProbabilityTheory.uniformPMF (GlobalAction A))
    (hπ_pos : ∀ (θ : E) (s : GlobalState S) (a : GlobalAction A), globalPolicy (πParam θ) s a ≠ 0)
    (hθ_step : ∀ t : Fin T, let η := (1 - γ) * Real.sqrt (2 * Real.log
      (Fintype.card (GlobalAction A) : ℝ) / (δ * W ^ 2 * (T : ℝ)))
      θ_seq (t.1 + 1) = centralizedNPGStep η γ (θ_seq t.1) (w_seq t))
    (hw_norm : ∀ t : Fin T, ‖w_seq t‖ ≤ W) (hw_star_norm : ∀ t : Fin T, ‖w_star t‖ ≤ W)
    (hw_star_opt : ∀ (t : Fin T) (u : E), ‖u‖ ≤ W →
      centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq t.1)))
        (centralizedScoreGrad πParam (θ_seq t.1))
        (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq t.1)) ν) (w_star t) ≤
      centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq t.1)))
        (centralizedScoreGrad πParam (θ_seq t.1))
        (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq t.1)) ν) u)
    (hcov : ∀ (t : Fin T) (w : E), centralizedScoreCovQuad
      (centralizedScoreGrad πParam (θ_seq t.1)) (stateActionDist P hγ₀ hγ₁ π_star μ) w ≤
      κ * centralizedScoreCovQuad (centralizedScoreGrad πParam (θ_seq t.1))
        (fun sa ↦ (ν sa).toReal) w)
    (hsmooth : ∀ (s : GlobalState S) (a : GlobalAction A),
      TauCeti.HasLipschitzGrad δ (fun θ : E ↦ Real.log ((globalPolicy (πParam θ) s a).toReal))
        (gradient fun θ : E ↦ Real.log ((globalPolicy (πParam θ) s a).toReal))) :
    (1 / (T : ℝ)) * ∑ t : Fin T,
        (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
          expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq t.1)) μ) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) / (T : ℝ)) +
        (1 / ((T : ℝ) * (1 - γ))) * ∑ t : Fin T, (Real.sqrt (centralizedLoss
          (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq t.1)))
          (centralizedScoreGrad πParam (θ_seq t.1)) (stateActionDist P hγ₀ hγ₁ π_star μ)
          (w_star t)) + Real.sqrt ((κ / (1 - γ)) * (centralizedLoss
          (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq t.1)))
          (centralizedScoreGrad πParam (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq t.1)) ν) (w_seq t) -
          centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq t.1)))
          (centralizedScoreGrad πParam (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq t.1)) ν) (w_star t)))) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set L_A := Real.log (Fintype.card (GlobalAction A) : ℝ)
  have hLA_pos : 0 < L_A := Real.log_pos (by exact_mod_cast hA)
  set η_eff := Real.sqrt (2 * L_A / (δ * W ^ 2 * (T : ℝ)))
  have hη_eff : 0 < η_eff := Real.sqrt_pos.mpr (by positivity)
  set d_star := stateActionDist P hγ₀ hγ₁ π_star μ
  have hd_nn := stateActionDist_nonneg P hγ₀ hγ₁ π_star μ
  have hd_sum := sum_stateActionDist_eq_one P hγ₀ hγ₁ π_star μ
  let termErr : Fin T → ℝ := fun t ↦
    Real.sqrt (centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq t.1)))
      (centralizedScoreGrad πParam (θ_seq t.1)) d_star (w_star t)) +
    Real.sqrt ((κ / (1 - γ)) * (centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq t.1)))
      (centralizedScoreGrad πParam (θ_seq t.1)) (stateActionVisitation P hγ₀ hγ₁
      (πParam (θ_seq t.1)) ν) (w_seq t) - centralizedLoss (globalAdvantage P r hγ₀ hγ₁
      (πParam (θ_seq t.1))) (centralizedScoreGrad πParam (θ_seq t.1))
      (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq t.1)) ν) (w_star t)))
  have hstep : ∀ t : Fin T, expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
      expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq t.1)) μ ≤ (1 / (η_eff * (1 - γ))) *
      ∑ s, stateVisitation P hγ₀ hγ₁ π_star μ s *
        (InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
            (fun a ↦ (globalPolicy (πParam (θ_seq t.1)) s a).toReal) -
          InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
            (fun a ↦ (globalPolicy (πParam (θ_seq (t.1 + 1))) s a).toReal)) +
        δ * W ^ 2 * η_eff / (2 * (1 - γ)) + (1 / (1 - γ)) * termErr t := fun t ↦ by
    set π_t := πParam (θ_seq t.1); set g_t := centralizedScoreGrad πParam (θ_seq t.1)
    set d_t := stateActionVisitation P hγ₀ hγ₁ π_t ν
    have hlog_ge : ∀ s a, Real.log ((globalPolicy (πParam (θ_seq (t.1 + 1))) s a).toReal /
        (globalPolicy π_t s a).toReal) ≥ η_eff * inner ℝ (g_t s a) (w_seq t) -
        (δ / 2) * η_eff ^ 2 * ‖w_seq t‖ ^ 2 := fun s a ↦ by
      have hp₁ := ENNReal.toReal_pos (hπ_pos (θ_seq (t.1 + 1)) s a)
        ((globalPolicy (πParam (θ_seq (t.1 + 1))) s).apply_ne_top a)
      have hp₀ := ENNReal.toReal_pos (hπ_pos (θ_seq t.1) s a)
        ((globalPolicy π_t s).apply_ne_top a)
      rw [Real.log_div hp₁.ne' hp₀.ne']
      have hq := hasLipschitzGrad_ge_add_inner_sub_half_norm_sq (hsmooth s a)
        (θ_seq t.1) (θ_seq (t.1 + 1))
      have hdiff : θ_seq (t.1 + 1) - θ_seq t.1 = η_eff • w_seq t := by
        rw [hθ_step t, centralizedNPGStep_def, add_sub_cancel_left]
        congr 1; exact mul_div_cancel_left₀ η_eff h1γ.ne'
      rw [hdiff, inner_smul_right, norm_smul, Real.norm_of_nonneg hη_eff.le, mul_pow,
        ← centralizedScoreGrad_def] at hq
      linarith
    have hsum_ineq := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ Finset.sum_le_sum
      fun a (_ : a ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_left (hlog_ge s a) (hd_nn (s, a))
    have hlhs : ∑ s, ∑ a, d_star (s, a) * Real.log ((globalPolicy (πParam (θ_seq (t.1 + 1))) s
        a).toReal / (globalPolicy π_t s a).toReal) = ∑ s, stateVisitation P hγ₀ hγ₁ π_star μ s *
        (InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
            (fun a ↦ (globalPolicy π_t s a).toReal) -
          InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
            (fun a ↦ (globalPolicy (πParam (θ_seq (t.1 + 1))) s a).toReal)) :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [discreteKLDiv_sub_discreteKLDiv_eq (globalPolicy π_star s) (globalPolicy π_t s)
          (globalPolicy (πParam (θ_seq (t.1 + 1))) s)
          (hπ_pos (θ_seq t.1) s) (hπ_pos (θ_seq (t.1 + 1)) s), Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by simp only [d_star, stateActionDist_apply]; ring
    set err_c := ∑ s, ∑ a, d_star (s, a) * (globalAdvantage P r hγ₀ hγ₁ π_t s a -
      inner ℝ (g_t s a) (w_seq t))
    have herr : err_c ≤ termErr t := by
      have hdec : err_c = (∑ s, ∑ a, d_star (s, a) * (globalAdvantage P r hγ₀ hγ₁ π_t s a -
          inner ℝ (g_t s a) (w_star t))) + (∑ s, ∑ a, d_star (s, a) *
          inner ℝ (g_t s a) (w_star t - w_seq t)) := by
        dsimp only [err_c]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [inner_sub_right]; ring
      have hb₁ : ∑ s, ∑ a, d_star (s, a) * (globalAdvantage P r hγ₀ hγ₁ π_t s a -
          inner ℝ (g_t s a) (w_star t)) ≤ Real.sqrt (centralizedLoss
          (globalAdvantage P r hγ₀ hγ₁ π_t) g_t d_star (w_star t)) := by
        rw [centralizedLoss_def]; exact sum_dist_mul_le_sqrt_sum_sq hd_nn hd_sum _
      have hb₂_cs : ∑ s, ∑ a, d_star (s, a) * inner ℝ (g_t s a) (w_star t - w_seq t) ≤
          Real.sqrt (centralizedScoreCovQuad g_t d_star (w_star t - w_seq t)) := by
        rw [centralizedScoreCovQuad_def]; exact sum_dist_mul_le_sqrt_sum_sq hd_nn hd_sum _
      have hdiv := (le_div_iff₀' h1γ).mpr ((one_sub_mul_centralizedScoreCovQuad_le P hγ₀ hγ₁ π_t ν
        g_t (w_star t - w_seq t)).trans (centralizedScoreCovQuad_sub_le_centralizedLoss_sub
        (globalAdvantage P r hγ₀ hγ₁ π_t) g_t d_t (hw_norm t) (hw_star_norm t) (hw_star_opt t)))
      have hb₂ : centralizedScoreCovQuad g_t d_star (w_star t - w_seq t) ≤ (κ / (1 - γ)) *
          (centralizedLoss (globalAdvantage P r hγ₀ hγ₁ π_t) g_t d_t (w_seq t) -
            centralizedLoss (globalAdvantage P r hγ₀ hγ₁ π_t) g_t d_t (w_star t)) :=
        ((hcov t (w_star t - w_seq t)).trans
          (mul_le_mul_of_nonneg_left hdiv hκ)).trans_eq (by ring)
      rw [hdec]; exact add_le_add hb₁ (hb₂_cs.trans (Real.sqrt_le_sqrt hb₂))
    have hrhs : ∑ s, ∑ a, d_star (s, a) * (η_eff * inner ℝ (g_t s a) (w_seq t) -
        (δ / 2) * η_eff ^ 2 * ‖w_seq t‖ ^ 2) = η_eff * (1 - γ) * (expectedGlobalValue P r hγ₀
        hγ₁ π_star μ - expectedGlobalValue P r hγ₀ hγ₁ π_t μ) - η_eff * err_c -
        (δ / 2) * η_eff ^ 2 * ‖w_seq t‖ ^ 2 := by
      have hpdl := expectedGlobalValue_sub_eq_advantage P r hγ₀ hγ₁ π_star π_t μ
      have hsp : ∀ s a, d_star (s, a) * (η_eff * inner ℝ (g_t s a) (w_seq t) - (δ / 2) * η_eff ^
          2 * ‖w_seq t‖ ^ 2) = η_eff * (d_star (s, a) * globalAdvantage P r hγ₀ hγ₁ π_t s a) -
          η_eff * (d_star (s, a) * (globalAdvantage P r hγ₀ hγ₁ π_t s a - inner ℝ (g_t s a)
          (w_seq t))) - d_star (s, a) * ((δ / 2) * η_eff ^ 2 * ‖w_seq t‖ ^ 2) := fun _ _ ↦ by ring
      simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hconst_sum : ∑ s : GlobalState S, ∑ a : GlobalAction A,
          d_star (s, a) * ((δ / 2) * η_eff ^ 2 * ‖w_seq t‖ ^ 2) =
          (δ / 2) * η_eff ^ 2 * ‖w_seq t‖ ^ 2 := by
        simp_rw [← Finset.sum_mul]; rw [hd_sum, one_mul]
      have hadv : ∑ s, ∑ a, d_star (s, a) * globalAdvantage P r hγ₀ hγ₁ π_t s a = (1 - γ) *
          (expectedGlobalValue P r hγ₀ hγ₁ π_star μ - expectedGlobalValue P r hγ₀ hγ₁ π_t μ) := by
        rw [hpdl]; exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by
          simp [d_star, stateActionDist_apply, mul_assoc]
      rw [hconst_sum, hadv]; dsimp only [err_c]; ring
    have hqle : (δ / 2) * η_eff ^ 2 * ‖w_seq t‖ ^ 2 ≤ (δ / 2) * η_eff ^ 2 * W ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw_norm t) 2) (by positivity)
    rw [hlhs, hrhs] at hsum_ineq
    refine le_of_mul_le_mul_left ?_ (mul_pos hη_eff h1γ)
    have hem := mul_le_mul_of_nonneg_left herr hη_eff.le
    calc η_eff * (1 - γ) * (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
          expectedGlobalValue P r hγ₀ hγ₁ π_t μ) ≤ ∑ s, stateVisitation P hγ₀ hγ₁ π_star μ s *
          (InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
              (fun a ↦ (globalPolicy π_t s a).toReal) -
            InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
              (fun a ↦ (globalPolicy (πParam (θ_seq (t.1 + 1))) s a).toReal)) +
          (δ / 2) * η_eff ^ 2 * W ^ 2 + η_eff * termErr t := by linarith
      _ = η_eff * (1 - γ) * ((1 / (η_eff * (1 - γ))) * ∑ s, stateVisitation P hγ₀ hγ₁ π_star μ
            s * (InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
                (fun a ↦ (globalPolicy π_t s a).toReal) -
              InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
                (fun a ↦ (globalPolicy (πParam (θ_seq (t.1 + 1))) s a).toReal)) +
            δ * W ^ 2 * η_eff / (2 * (1 - γ)) + (1 / (1 - γ)) * termErr t) := by
          field_simp [hη_eff.ne', h1γ.ne']
  have htele : ∑ t : Fin T, ∑ s, stateVisitation P hγ₀ hγ₁ π_star μ s *
      (InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
          (fun a ↦ (globalPolicy (πParam (θ_seq t.1)) s a).toReal) -
        InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
          (fun a ↦ (globalPolicy (πParam (θ_seq (t.1 + 1))) s a).toReal)) ≤ L_A := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ s, stateVisitation P hγ₀ hγ₁ π_star μ s * L_A := Finset.sum_le_sum fun s _ ↦ by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ((sum_discreteKLDiv_sub_le (globalPolicy π_star s)
              (fun t ↦ globalPolicy (πParam (θ_seq t)) s) T fun t _ a ↦ hπ_pos (θ_seq t) s
              a).trans ?_) (stateVisitation_nonneg P hγ₀ hγ₁ π_star μ s)
            rw [hπ_init s]; exact (discreteKLDiv_uniform_le_log_card (globalPolicy π_star s)).1
      _ = L_A := by rw [← Finset.sum_mul, sum_stateVisitation_eq_one P hγ₀ hγ₁ π_star μ, one_mul]
  have hbal : L_A / (η_eff * (T : ℝ) * (1 - γ)) + δ * W ^ 2 * η_eff / (2 * (1 - γ)) =
      (W / (1 - γ)) * Real.sqrt (2 * δ * L_A / (T : ℝ)) := by
    have hsq : η_eff ^ 2 = 2 * L_A / (δ * W ^ 2 * (T : ℝ)) := Real.sq_sqrt (by positivity)
    have ht₁ : L_A / (η_eff * (T : ℝ) * (1 - γ)) = δ * W ^ 2 * η_eff / (2 * (1 - γ)) := by
      have hL : L_A = (δ * W ^ 2 * (T : ℝ) / 2) * η_eff ^ 2 := by
        rw [hsq]; field_simp [hδ.ne', hW.ne', hT_pos.ne']
      rw [hL]; field_simp [hη_eff.ne', hT_pos.ne', h1γ.ne']
    rw [ht₁, ← two_mul, show 2 * (δ * W ^ 2 * η_eff / (2 * (1 - γ))) =
        (δ * W ^ 2 / (1 - γ)) * η_eff by field_simp [h1γ.ne'],
      ← Real.sqrt_sq (by positivity : 0 ≤ (δ * W ^ 2 / (1 - γ)) * η_eff), ← Real.sqrt_sq
        (by positivity : 0 ≤ (W / (1 - γ)) * Real.sqrt (2 * δ * L_A / (T : ℝ)))]
    congr 1; rw [mul_pow, hsq, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [h1γ.ne', hT_pos.ne']
  calc (1 / (T : ℝ)) * ∑ t : Fin T, (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
          expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq t.1)) μ)
      ≤ (1 / (T : ℝ)) * ∑ t : Fin T, ((1 / (η_eff * (1 - γ))) * ∑ s, stateVisitation P hγ₀ hγ₁
          π_star μ s * (InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
              (fun a ↦ (globalPolicy (πParam (θ_seq t.1)) s a).toReal) -
            InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
              (fun a ↦ (globalPolicy (πParam (θ_seq (t.1 + 1))) s a).toReal)) +
          δ * W ^ 2 * η_eff / (2 * (1 - γ)) + (1 / (1 - γ)) * termErr t) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hstep t)
          (one_div_nonneg.mpr hT_pos.le)
    _ ≤ L_A / (η_eff * (T : ℝ) * (1 - γ)) + δ * W ^ 2 * η_eff / (2 * (1 - γ)) +
          (1 / ((T : ℝ) * (1 - γ))) * ∑ t : Fin T, termErr t := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_add]
        have hkl : (1 / (T : ℝ)) * ∑ t : Fin T, (1 / (η_eff * (1 - γ))) *
              ∑ s : GlobalState S, stateVisitation P hγ₀ hγ₁ π_star μ s *
                (InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
                    (fun a ↦ (globalPolicy (πParam (θ_seq t.1)) s a).toReal) -
                  InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
                    (fun a ↦ (globalPolicy (πParam (θ_seq (t.1 + 1))) s a).toReal)) ≤
            L_A / (η_eff * (T : ℝ) * (1 - γ)) := by
          rw [← Finset.mul_sum]
          refine (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htele (one_div_nonneg.mpr (mul_nonneg hη_eff.le h1γ.le)))
            (one_div_nonneg.mpr hT_pos.le)).trans_eq ?_
          field_simp [hT_pos.ne', hη_eff.ne', h1γ.ne']
        have hconst : (1 / (T : ℝ)) * ((T : ℝ) * (δ * W ^ 2 * η_eff / (2 * (1 - γ)))) =
            δ * W ^ 2 * η_eff / (2 * (1 - γ)) := by field_simp [hT_pos.ne']
        have herr : (1 / (T : ℝ)) * ∑ t : Fin T, (1 / (1 - γ)) * termErr t =
            (1 / ((T : ℝ) * (1 - γ))) * ∑ t : Fin T, termErr t := by
          rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_one_div]
        linarith
    _ = _ := by rw [hbal]

/-- **Section 3 (`\eqref{eq:agar}`, Agarwal et al. Theorem 6.2, time-averaged form)** —
Expectation of the time-averaged suboptimality gap for centralized Natural Policy Gradient with
$(1 - \gamma)$-scaled step size
$\eta = (1 - \gamma) \sqrt{\frac{2 \log |\mathcal{A}|}{\delta W^2 T}}$ over stochastic update
sequences $\omega \sim \mu_\Omega$. -/
theorem centralized_npg_time_avg_bound [Nonempty K] [∀ k, Nonempty (A k)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Type*} {T : ℕ}
    (μ_Ω : PMF Ω) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (ν : PMF (GlobalState S × GlobalAction A)) (πParam : E → ∀ k, GlobalState S → PMF (A k))
    (θ_init : E) (θ_seq : Ω → ℕ → E) (w_seq w_star : Ω → Fin T → E)
    (hT : 0 < T) {W δ κ ε_bias ε_stat : ℝ} (hW : 0 < W) (hδ : 0 < δ) (hκ : 0 ≤ κ)
    (hA : 1 < Fintype.card (GlobalAction A))
    (hθ_init : ∀ ω, θ_seq ω 0 = θ_init)
    (hπ_init : ∀ s, globalPolicy (πParam θ_init) s =
      ProbabilityTheory.uniformPMF (GlobalAction A))
    (hπ_pos : ∀ (θ : E) (s : GlobalState S) (a : GlobalAction A), globalPolicy (πParam θ) s a ≠ 0)
    (hθ_step : ∀ (ω : Ω) (t : Fin T), let η := (1 - γ) * Real.sqrt (2 * Real.log
      (Fintype.card (GlobalAction A) : ℝ) / (δ * W ^ 2 * (T : ℝ)))
      θ_seq ω (t.1 + 1) = centralizedNPGStep η γ (θ_seq ω t.1) (w_seq ω t))
    (hw_norm : ∀ (ω : Ω) (t : Fin T), ‖w_seq ω t‖ ≤ W)
    (hw_star_norm : ∀ (ω : Ω) (t : Fin T), ‖w_star ω t‖ ≤ W)
    (hw_star_opt : ∀ (ω : Ω) (t : Fin T) (u : E), ‖u‖ ≤ W →
      centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
        (centralizedScoreGrad πParam (θ_seq ω t.1))
        (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) (w_star ω t) ≤
      centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
        (centralizedScoreGrad πParam (θ_seq ω t.1))
        (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) u)
    (hcov : ∀ (ω : Ω) (t : Fin T) (w : E), centralizedScoreCovQuad
      (centralizedScoreGrad πParam (θ_seq ω t.1)) (stateActionDist P hγ₀ hγ₁ π_star μ) w ≤
      κ * centralizedScoreCovQuad (centralizedScoreGrad πParam (θ_seq ω t.1))
        (fun sa ↦ (ν sa).toReal) w)
    (hsmooth : ∀ (s : GlobalState S) (a : GlobalAction A),
      TauCeti.HasLipschitzGrad δ (fun θ : E ↦ Real.log ((globalPolicy (πParam θ) s a).toReal))
        (gradient fun θ : E ↦ Real.log ((globalPolicy (πParam θ) s a).toReal)))
    (hε_bias : ∀ t : Fin T, ∑' ω : Ω, (μ_Ω ω).toReal * centralizedLoss
      (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
      (centralizedScoreGrad πParam (θ_seq ω t.1)) (stateActionDist P hγ₀ hγ₁ π_star μ)
      (w_star ω t) ≤ ε_bias)
    (hε_stat : ∀ t : Fin T, ∑' ω : Ω, (μ_Ω ω).toReal * (centralizedLoss
      (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
      (centralizedScoreGrad πParam (θ_seq ω t.1))
      (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) (w_seq ω t) -
      centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
      (centralizedScoreGrad πParam (θ_seq ω t.1))
      (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) (w_star ω t)) ≤ ε_stat) :
    ∑' ω : Ω, (μ_Ω ω).toReal * ((1 / (T : ℝ)) * ∑ t : Fin T,
      (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ)) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) / (T : ℝ)) +
        Real.sqrt (κ * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set η_eff := Real.sqrt (2 * Real.log (Fintype.card (GlobalAction A) : ℝ) / (δ * W ^ 2 * (T : ℝ)))
  have hη_eff : 0 ≤ η_eff := Real.sqrt_nonneg _
  have hθ_bdd : ∀ (ω : Ω) (t : Fin T), ‖θ_seq ω t.1 - θ_init‖ ≤ (T : ℝ) * (η_eff * W) :=
    fun ω t ↦ by
      have hind : ∀ n ≤ T, ‖θ_seq ω n - θ_init‖ ≤ (n : ℝ) * (η_eff * W) := fun n hn ↦ by
        induction n with
        | zero => simp [hθ_init ω]
        | succ n ih =>
          have hnT : n < T := Nat.lt_of_succ_le hn
          let tn : Fin T := ⟨n, hnT⟩
          have hstep := hθ_step ω tn; dsimp only at hstep
          have hdiff : θ_seq ω (n + 1) - θ_seq ω n = η_eff • w_seq ω tn := by
            rw [hstep, centralizedNPGStep_def, add_sub_cancel_left]
            congr 1; exact mul_div_cancel_left₀ η_eff h1γ.ne'
          have hstep_norm : ‖η_eff • w_seq ω tn‖ ≤ η_eff * W := by
            rw [norm_smul, Real.norm_of_nonneg hη_eff]
            exact mul_le_mul_of_nonneg_left (hw_norm ω tn) hη_eff
          calc ‖θ_seq ω (n + 1) - θ_init‖ = ‖(θ_seq ω n - θ_init) + η_eff • w_seq ω tn‖ := by
                congr 1; rw [← hdiff]; abel
            _ ≤ ‖θ_seq ω n - θ_init‖ + ‖η_eff • w_seq ω tn‖ := norm_add_le _ _
            _ ≤ (n : ℝ) * (η_eff * W) + η_eff * W := add_le_add (ih (Nat.le_of_lt hnT)) hstep_norm
            _ = ((n + 1 : ℕ) : ℝ) * (η_eff * W) := by push_cast; ring
      exact (hind t.1 t.2.le).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t.2.le) (by positivity))
  obtain ⟨M_V, M_A, _, _, hV_bdd, hA_bdd, _⟩ :=
    abs_mdp_bounds ⊥ P r hγ₀ hγ₁ 0 μ ν
  let G_max : ℝ := ∑ s, ∑ a, ‖centralizedScoreGrad πParam θ_init s a‖
  have hgrad_bdd : ∀ ω (t : Fin T) s a,
      ‖centralizedScoreGrad πParam (θ_seq ω t.1) s a‖ ≤ δ * ((T : ℝ) * (η_eff * W)) + G_max :=
    fun ω t s a ↦ by
      have hlip := (hsmooth s a).lipschitz (θ_seq ω t.1) θ_init
      have h0 : ‖centralizedScoreGrad πParam θ_init s a‖ ≤ G_max :=
        (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)).trans
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ s))
      calc ‖centralizedScoreGrad πParam (θ_seq ω t.1) s a‖
          = ‖(centralizedScoreGrad πParam (θ_seq ω t.1) s a -
              centralizedScoreGrad πParam θ_init s a) +
              centralizedScoreGrad πParam θ_init s a‖ := by rw [sub_add_cancel]
        _ ≤ ‖centralizedScoreGrad πParam (θ_seq ω t.1) s a -
              centralizedScoreGrad πParam θ_init s a‖ + ‖centralizedScoreGrad πParam θ_init s a‖ :=
              norm_add_le _ _
        _ ≤ δ * ‖θ_seq ω t.1 - θ_init‖ + G_max := by
            rw [← centralizedScoreGrad_def, ← centralizedScoreGrad_def] at hlip
            exact add_le_add hlip h0
        _ ≤ δ * ((T : ℝ) * (η_eff * W)) + G_max :=
            add_le_add_left (mul_le_mul_of_nonneg_left (hθ_bdd ω t) hδ.le) G_max
  let B_loss : ℝ := (M_A + (δ * ((T : ℝ) * (η_eff * W)) + G_max) * W) ^ 2
  have hloss_bdd : ∀ dist_sa : GlobalState S × GlobalAction A → ℝ, (∀ sa, 0 ≤ dist_sa sa) →
      (∑ s, ∑ a, dist_sa (s, a) = 1) → ∀ ω (t : Fin T) w, ‖w‖ ≤ W →
      centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
        (centralizedScoreGrad πParam (θ_seq ω t.1)) dist_sa w ≤ B_loss :=
    fun dist_sa hdn hds ω t w hw ↦ by
      rw [centralizedLoss_def]
      calc _ ≤ ∑ s, ∑ a, dist_sa (s, a) * B_loss := Finset.sum_le_sum fun s _ ↦
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by
              have hi : |inner ℝ (centralizedScoreGrad πParam (θ_seq ω t.1) s a) w| ≤
                  (δ * ((T : ℝ) * (η_eff * W)) + G_max) * W :=
                (abs_real_inner_le_norm _ _).trans
                  (mul_le_mul (hgrad_bdd ω t s a) hw (norm_nonneg _) (by positivity))
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
                ((abs_sub _ _).trans (add_le_add (hA_bdd _ s a) hi)) 2) (hdn (s, a))
        _ = B_loss := by simp_rw [← Finset.sum_mul]; rw [hds, one_mul]
  let F : Ω → ℝ := fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T,
    (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
      expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ)
  let L_b : Ω → Fin T → Unit → ℝ := fun ω t _ ↦ centralizedLoss (globalAdvantage P r hγ₀ hγ₁
    (πParam (θ_seq ω t.1))) (centralizedScoreGrad πParam (θ_seq ω t.1))
    (stateActionDist P hγ₀ hγ₁ π_star μ) (w_star ω t)
  let L_s : Ω → Fin T → Unit → ℝ := fun ω t _ ↦ centralizedLoss (globalAdvantage P r hγ₀ hγ₁
      (πParam (θ_seq ω t.1))) (centralizedScoreGrad πParam (θ_seq ω t.1))
      (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) (w_seq ω t) -
    centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
      (centralizedScoreGrad πParam (θ_seq ω t.1))
      (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) (w_star ω t)
  have hF_bdd : ∀ ω, |F ω| ≤ 2 * M_V := fun ω ↦ by
    dsimp only [F]
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hT_pos.le)]
    calc (1 / (T : ℝ)) * |∑ t : Fin T, (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
          expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ)|
        ≤ (1 / (T : ℝ)) * ∑ t : Fin T, |expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hT_pos.le)
      _ ≤ (1 / (T : ℝ)) * ∑ _t : Fin T, 2 * M_V := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
            (one_div_nonneg.mpr hT_pos.le)
          exact (abs_sub _ _).trans (by
            linarith [hV_bdd π_star μ, hV_bdd (πParam (θ_seq ω t.1)) μ])
      _ = 2 * M_V := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hT_pos.ne']
  have hLb_nn : ∀ ω t k, 0 ≤ L_b ω t k := fun ω t _ ↦ by
    dsimp only [L_b]; rw [centralizedLoss_def]
    exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (stateActionDist_nonneg P hγ₀ hγ₁ π_star μ (s, a)) (sq_nonneg _)
  have hLs_nn : ∀ ω t k, 0 ≤ L_s ω t k := fun ω t _ ↦
    sub_nonneg.mpr (hw_star_opt ω t (w_seq ω t) (hw_norm ω t))
  have hLb_bdd : ∀ ω t k, L_b ω t k ≤ B_loss := fun ω t _ ↦
    hloss_bdd _ (stateActionDist_nonneg P hγ₀ hγ₁ π_star μ)
      (sum_stateActionDist_eq_one P hγ₀ hγ₁ π_star μ) ω t (w_star ω t) (hw_star_norm ω t)
  have hLs_bdd : ∀ ω t k, L_s ω t k ≤ B_loss := fun ω t _ ↦ by
    have h1 := hloss_bdd (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν)
      (stateActionVisitation_nonneg P hγ₀ hγ₁ _ ν)
      (sum_stateActionVisitation_eq_one' P hγ₀ hγ₁ _ ν) ω t (w_seq ω t) (hw_norm ω t)
    have h2 : 0 ≤ centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
        (centralizedScoreGrad πParam (θ_seq ω t.1))
        (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) (w_star ω t) := by
      rw [centralizedLoss_def]
      exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
        mul_nonneg (stateActionVisitation_nonneg P hγ₀ hγ₁ _ ν (s, a)) (sq_nonneg _)
    dsimp only [L_s]; linarith
  have htraj : ∀ ω : Ω, F ω ≤ (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log
      (Fintype.card (GlobalAction A) : ℝ) / (T : ℝ)) + (1 / ((T : ℝ) * (1 - γ))) * ∑ t : Fin T,
      (0 + (1 / (Fintype.card Unit : ℝ)) * ∑ k : Unit, (Real.sqrt (L_b ω t k) +
      Real.sqrt ((κ / (1 - γ)) * L_s ω t k))) := fun ω ↦ by
    have hbase := centralized_npg_trajectory_time_avg P r hγ₀ hγ₁ π_star μ ν πParam
      (θ_seq ω) (w_seq ω) (w_star ω) hT hW hδ hκ hA (fun s ↦ by rw [hθ_init ω]; exact hπ_init s)
      hπ_pos (hθ_step ω) (hw_norm ω) (hw_star_norm ω) (hw_star_opt ω) (hcov ω) hsmooth
    simpa only [F, L_b, L_s, Fintype.card_unit, Nat.cast_one, div_one, one_mul, zero_add,
      Finset.univ_unique, Finset.sum_singleton] using hbase
  have henv := tsum_pmf_regret_envelope μ_Ω hT h1γ hκ F L_b L_s hF_bdd hLb_nn hLs_nn hLb_bdd
    hLs_bdd htraj (fun t _ ↦ hε_bias t) (fun t _ ↦ hε_stat t)
  simpa only [F, zero_div, add_zero] using henv

/-- **Section 3 (`\eqref{eq:agar}`, Agarwal et al. Theorem 6.2)** — Expectation-averaged
convergence guarantee for centralized Natural Policy Gradient with $(1 - \gamma)$-scaled step size
$\eta = (1 - \gamma) \sqrt{\frac{2 \log |\mathcal{A}|}{\delta W^2 T}}$ over stochastic update
sequences $\omega \sim \mu_\Omega$. -/
theorem centralized_npg_agarwal_bound [Nonempty K] [∀ k, Nonempty (A k)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Type*} {T : ℕ}
    (μ_Ω : PMF Ω) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (ν : PMF (GlobalState S × GlobalAction A)) (πParam : E → ∀ k, GlobalState S → PMF (A k))
    (θ_init : E) (θ_seq : Ω → ℕ → E) (w_seq w_star : Ω → Fin T → E)
    (hT : 0 < T) {W δ κ ε_bias ε_stat : ℝ} (hW : 0 < W) (hδ : 0 < δ) (hκ : 0 ≤ κ)
    (hA : 1 < Fintype.card (GlobalAction A))
    (hθ_init : ∀ ω, θ_seq ω 0 = θ_init)
    (hπ_init : ∀ s, globalPolicy (πParam θ_init) s =
      ProbabilityTheory.uniformPMF (GlobalAction A))
    (hπ_pos : ∀ (θ : E) (s : GlobalState S) (a : GlobalAction A), globalPolicy (πParam θ) s a ≠ 0)
    (hθ_step : ∀ (ω : Ω) (t : Fin T), let η := (1 - γ) * Real.sqrt (2 * Real.log
      (Fintype.card (GlobalAction A) : ℝ) / (δ * W ^ 2 * (T : ℝ)))
      θ_seq ω (t.1 + 1) = centralizedNPGStep η γ (θ_seq ω t.1) (w_seq ω t))
    (hw_norm : ∀ (ω : Ω) (t : Fin T), ‖w_seq ω t‖ ≤ W)
    (hw_star_norm : ∀ (ω : Ω) (t : Fin T), ‖w_star ω t‖ ≤ W)
    (hw_star_opt : ∀ (ω : Ω) (t : Fin T) (u : E), ‖u‖ ≤ W →
      centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
        (centralizedScoreGrad πParam (θ_seq ω t.1))
        (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) (w_star ω t) ≤
      centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
        (centralizedScoreGrad πParam (θ_seq ω t.1))
        (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) u)
    (hcov : ∀ (ω : Ω) (t : Fin T) (w : E), centralizedScoreCovQuad
      (centralizedScoreGrad πParam (θ_seq ω t.1)) (stateActionDist P hγ₀ hγ₁ π_star μ) w ≤
      κ * centralizedScoreCovQuad (centralizedScoreGrad πParam (θ_seq ω t.1))
        (fun sa ↦ (ν sa).toReal) w)
    (hsmooth : ∀ (s : GlobalState S) (a : GlobalAction A),
      TauCeti.HasLipschitzGrad δ (fun θ : E ↦ Real.log ((globalPolicy (πParam θ) s a).toReal))
        (gradient fun θ : E ↦ Real.log ((globalPolicy (πParam θ) s a).toReal)))
    (hε_bias : ∀ t : Fin T, ∑' ω : Ω, (μ_Ω ω).toReal * centralizedLoss
      (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
      (centralizedScoreGrad πParam (θ_seq ω t.1)) (stateActionDist P hγ₀ hγ₁ π_star μ)
      (w_star ω t) ≤ ε_bias)
    (hε_stat : ∀ t : Fin T, ∑' ω : Ω, (μ_Ω ω).toReal * (centralizedLoss
      (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
      (centralizedScoreGrad πParam (θ_seq ω t.1))
      (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) (w_seq ω t) -
      centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
      (centralizedScoreGrad πParam (θ_seq ω t.1))
      (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) (w_star ω t)) ≤ ε_stat) :
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
    ∑' ω : Ω, (μ_Ω ω).toReal * Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) / (T : ℝ)) +
        Real.sqrt (κ * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) := by
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  obtain ⟨M_V, _, _, _, hV_bdd, _, _⟩ := abs_mdp_bounds ⊥ P r hγ₀ hγ₁ 0 μ ν
  have hinf_le : ∀ ω : Ω, Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ) ≤
      (1 / (T : ℝ)) * ∑ t : Fin T, (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ) := fun ω ↦ by
    set m := Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ)
    have hm : (T : ℝ) * m ≤ ∑ t : Fin T, (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ) :=
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] : (T : ℝ) * m = ∑ _ : Fin T, m)
        |>.trans_le (Finset.sum_le_sum fun t _ ↦ Finset.inf'_le _ (Finset.mem_univ t))
    exact le_of_mul_le_mul_left (hm.trans_eq (by field_simp [hT_pos.ne'])) hT_pos
  have hinf_bdd : ∀ ω : Ω, |Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ)| ≤ 2 * M_V := fun ω ↦ by
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ)
    rw [ht]
    exact (abs_sub _ _).trans (by linarith [hV_bdd π_star μ, hV_bdd (πParam (θ_seq ω t.1)) μ])
  have hs_inf : Summable fun ω : Ω ↦ (μ_Ω ω).toReal * Finset.univ.inf' Finset.univ_nonempty
      (fun t : Fin T ↦ expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ) :=
    summable_pmf_mul_of_abs_le μ_Ω hinf_bdd
  have hs_avg : Summable fun ω : Ω ↦ (μ_Ω ω).toReal * ((1 / (T : ℝ)) * ∑ t : Fin T,
      (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ)) :=
    summable_pmf_mul_of_abs_le μ_Ω fun ω ↦ by
      rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hT_pos.le)]
      calc (1 / (T : ℝ)) * |∑ t : Fin T, _|
          ≤ (1 / (T : ℝ)) * ∑ t : Fin T, |expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
              expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (one_div_nonneg.mpr hT_pos.le)
        _ ≤ (1 / (T : ℝ)) * ∑ _t : Fin T, 2 * M_V := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
              (one_div_nonneg.mpr hT_pos.le)
            exact (abs_sub _ _).trans (by
              linarith [hV_bdd π_star μ, hV_bdd (πParam (θ_seq ω t.1)) μ])
        _ = 2 * M_V := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hT_pos.ne']
  have hts_le := hs_inf.tsum_le_tsum
    (fun ω ↦ mul_le_mul_of_nonneg_left (hinf_le ω) ENNReal.toReal_nonneg) hs_avg
  exact hts_le.trans (centralized_npg_time_avg_bound μ_Ω P r hγ₀ hγ₁ π_star μ ν πParam θ_init
    θ_seq w_seq w_star hT hW hδ hκ hA hθ_init hπ_init hπ_pos hθ_step hw_norm hw_star_norm
    hw_star_opt hcov hsmooth hε_bias hε_stat)

/-- **Section 3.1 (`\eqref{eq:gua}`)** — Multi-agent centralized NPG convergence bound with ball
radius $\sqrt{K}\,W$ (`\eqref{eq:min}`), exhibiting the linear factor $K$ in the iteration-rate
term $\frac{W K}{1 - \gamma} \sqrt{\frac{2 \delta \log \max_{k \in \mathcal{K}} |\mathcal{A}_k|}
{T}}$. -/
theorem centralized_marl_npg_bound [Nonempty K] [∀ k, Nonempty (A k)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Type*} {T : ℕ}
    (μ_Ω : PMF Ω) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (ν : PMF (GlobalState S × GlobalAction A)) (πParam : E → ∀ k, GlobalState S → PMF (A k))
    (θ_init : E) (θ_seq : Ω → ℕ → E) (w_seq w_star : Ω → Fin T → E)
    (hT : 0 < T) {W δ κ ε_bias ε_stat : ℝ} (hW : 0 < W) (hδ : 0 < δ) (hκ : 0 ≤ κ)
    (hA : 1 < Fintype.card (GlobalAction A)) (hθ_init : ∀ ω, θ_seq ω 0 = θ_init)
    (hπ_init : ∀ s, globalPolicy (πParam θ_init) s =
      ProbabilityTheory.uniformPMF (GlobalAction A))
    (hπ_pos : ∀ (θ : E) (s : GlobalState S) (a : GlobalAction A), globalPolicy (πParam θ) s a ≠ 0)
    (hθ_step : ∀ (ω : Ω) (t : Fin T), let η := (1 - γ) * Real.sqrt (2 * Real.log
      (Fintype.card (GlobalAction A) : ℝ) / (δ * (Fintype.card K : ℝ) * W ^ 2 * (T : ℝ)))
      θ_seq ω (t.1 + 1) = centralizedNPGStep η γ (θ_seq ω t.1) (w_seq ω t))
    (hw_norm : ∀ (ω : Ω) (t : Fin T), ‖w_seq ω t‖ ≤ Real.sqrt (Fintype.card K : ℝ) * W)
    (hw_star_norm : ∀ (ω : Ω) (t : Fin T), ‖w_star ω t‖ ≤ Real.sqrt (Fintype.card K : ℝ) * W)
    (hw_star_opt : ∀ (ω : Ω) (t : Fin T) (u : E), ‖u‖ ≤ Real.sqrt (Fintype.card K : ℝ) * W →
      centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
        (centralizedScoreGrad πParam (θ_seq ω t.1))
        (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) (w_star ω t) ≤
      centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
        (centralizedScoreGrad πParam (θ_seq ω t.1))
        (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) u)
    (hcov : ∀ (ω : Ω) (t : Fin T) (w : E), centralizedScoreCovQuad
      (centralizedScoreGrad πParam (θ_seq ω t.1)) (stateActionDist P hγ₀ hγ₁ π_star μ) w ≤
      κ * centralizedScoreCovQuad (centralizedScoreGrad πParam (θ_seq ω t.1))
        (fun sa ↦ (ν sa).toReal) w)
    (hsmooth : ∀ (s : GlobalState S) (a : GlobalAction A),
      TauCeti.HasLipschitzGrad δ (fun θ : E ↦ Real.log ((globalPolicy (πParam θ) s a).toReal))
        (gradient fun θ : E ↦ Real.log ((globalPolicy (πParam θ) s a).toReal)))
    (hε_bias : ∀ t : Fin T, ∑' ω : Ω, (μ_Ω ω).toReal * centralizedLoss
      (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
      (centralizedScoreGrad πParam (θ_seq ω t.1)) (stateActionDist P hγ₀ hγ₁ π_star μ)
      (w_star ω t) ≤ ε_bias)
    (hε_stat : ∀ t : Fin T, ∑' ω : Ω, (μ_Ω ω).toReal * (centralizedLoss
      (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
      (centralizedScoreGrad πParam (θ_seq ω t.1))
      (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) (w_seq ω t) -
      centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)))
      (centralizedScoreGrad πParam (θ_seq ω t.1))
      (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq ω t.1)) ν) (w_star ω t)) ≤ ε_stat) :
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
    ∑' ω : Ω, (μ_Ω ω).toReal * Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (πParam (θ_seq ω t.1)) μ) ≤
      (W * (Fintype.card K : ℝ) / (1 - γ)) *
        Real.sqrt (2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ)) +
        Real.sqrt (κ * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set W_K : ℝ := Real.sqrt (Fintype.card K : ℝ) * W
  have hW_K : 0 < W_K := mul_pos (Real.sqrt_pos.mpr hK) hW
  have hW_K_sq : W_K ^ 2 = (Fintype.card K : ℝ) * W ^ 2 := by
    dsimp only [W_K]; rw [mul_pow, Real.sq_sqrt hK.le]
  have hbase := centralized_npg_agarwal_bound μ_Ω P r hγ₀ hγ₁ π_star μ ν πParam θ_init θ_seq
    w_seq w_star hT hW_K hδ hκ hA hθ_init hπ_init hπ_pos
    (fun ω t ↦ by simpa only [hW_K_sq, mul_assoc] using hθ_step ω t)
    hw_norm hw_star_norm hw_star_opt hcov hsmooth hε_bias hε_stat
  have hlog := (discreteKLDiv_uniform_le_log_card
    (ProbabilityTheory.uniformPMF (GlobalAction A))).2
  have hsqrt : Real.sqrt (2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) / (T : ℝ)) ≤
      Real.sqrt (Fintype.card K : ℝ) * Real.sqrt (2 * δ * Real.log (maxActionCard A : ℝ) /
        (T : ℝ)) := by
    rw [← Real.sqrt_mul hK.le]
    exact Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog
      (by positivity)) hT_pos.le).trans_eq (by ring))
  have hsqK := Real.mul_self_sqrt hK.le
  have hlead : (W_K / (1 - γ)) * Real.sqrt (2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) /
      (T : ℝ)) ≤ (W * (Fintype.card K : ℝ) / (1 - γ)) *
      Real.sqrt (2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ)) := by
    calc (W_K / (1 - γ)) *
          Real.sqrt (2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) / (T : ℝ))
        ≤ (W_K / (1 - γ)) * (Real.sqrt (Fintype.card K : ℝ) *
            Real.sqrt (2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt (div_nonneg hW_K.le h1γ.le)
      _ = (W * (Real.sqrt (Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ)) / (1 - γ)) *
            Real.sqrt (2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ)) := by
          dsimp only [W_K]; ring
      _ = (W * (Fintype.card K : ℝ) / (1 - γ)) *
            Real.sqrt (2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ)) := by
          rw [hsqK]
  linarith

end CentralizedNPG

end Papers.arxiv_2109_11692
