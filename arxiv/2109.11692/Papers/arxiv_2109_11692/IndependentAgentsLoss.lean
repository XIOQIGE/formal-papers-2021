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

public import Papers.arxiv_2109_11692.CentralizedNPG
public import Papers.arxiv_2109_11692.IndependentAgents

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Independent-Agent NPG Loss Gradient Decoupling and Single-Agent Reductions

Formalizes the NPG least-squares block gradient decoupling and single-agent `K := Unit` MDP
equivalences used in Appendix D of Alfano and Rebeschini (2021),
*Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning*
(`arXiv:2109.11692v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_11692.globalNPGBlockLossGrad`, `gradient_centralizedLoss_ofLp_eq`,
  `singleAgentNPGLossGrad`, `independentAgents_loss_grad_eq`: derives the $k$-th parameter block
  gradient of `centralizedLoss` directly from `globalAdvantage`, `centralizedScoreGrad`, and
  `globalPolicy`, and proves its decoupling under independent dynamics and general differentiable
  positive factored policies.
- `Papers.arxiv_2109_11692.singleAgentScoreGrad`, `singleAgentVisitation`,
  `singleAgentStateActionDist`, `singleAgentStateActionVisitation`, `singleAgentLoss`,
  `singleAgentScoreCovQuad`: single-agent NPG score, visitation, loss, and Fisher covariance forms.
- `unit_globalTrans_eq`, `unit_globalPolicy_eq`, `unit_localValue_eq`, `unit_stateOccupancy_eq`,
  `unit_expectedGlobalValue_eq`, `unit_globalAdvantage_eq`, `unit_stateActionDist_eq`,
  `unit_stateActionVisitation_eq`, `unit_centralizedLoss_eq`, `unit_centralizedScoreCovQuad_eq`:
  exact specialization bridges between `CentralizedNPG` (`K := Unit`) and single-agent MDPs.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`), Appendix D
(`\label{app:indip}`, lines 699–712).

## Formalization Notes

Appendix D (`MARL_NPG.tex` lines 707–720) writes $\nabla_{\theta_k} L(w)$ for the $k$-th update
block gradient $-\frac{1}{2}\nabla_{w_k} L(w)$ and carries the $\frac{1}{K}$ reward scaling in
the decoupled gradient identity while omitting it in $L_k$; `gradient_centralizedLoss_ofLp_eq`
and `independentAgents_loss_grad_eq` capture the exact factors. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

section IndependentAgentsLoss

/-- $k$-th parameter block gradient of the global NPG least-squares objective `centralizedLoss`,
expressed directly in terms of `globalAdvantage`, `centralizedScoreGrad`, and `globalPolicy`
(Appendix D, first display of `\label{app:indip}`). -/
def globalNPGBlockLossGrad {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (πParam : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) →
      ∀ k, GlobalState S → PMF (A k))
    (θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)))
    (d_S : GlobalState S → ℝ)
    (w : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d))) (k : K) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ s : GlobalState S, ∑ a : GlobalAction A,
    (d_S s * (globalPolicy (πParam θ) s a).toReal *
      (globalAdvantage P r hγ₀ hγ₁ (πParam θ) s a -
        inner ℝ (centralizedScoreGrad πParam θ s a) w)) •
      (centralizedScoreGrad πParam θ s a).ofLp k

/-- The $k$-th block of the exact Hilbert-space gradient of `centralizedLoss` equals
`-2 • globalNPGBlockLossGrad`. -/
lemma gradient_centralizedLoss_ofLp_eq {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (πParam : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) →
      ∀ k, GlobalState S → PMF (A k))
    (θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)))
    (d_S : GlobalState S → ℝ)
    (w : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d))) (k : K) :
    (gradient (fun w' : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
        centralizedLoss (globalAdvantage P r hγ₀ hγ₁ (πParam θ))
          (centralizedScoreGrad πParam θ)
          (fun sa ↦ d_S sa.1 * (globalPolicy (πParam θ) sa.1 sa.2).toReal) w') w).ofLp k =
      (-2 : ℝ) • globalNPGBlockLossGrad P r hγ₀ hγ₁ πParam θ d_S w k := by
  let E := PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d))
  let A_g := globalAdvantage P r hγ₀ hγ₁ (πParam θ)
  let g := centralizedScoreGrad πParam θ
  let dist_sa : GlobalState S × GlobalAction A → ℝ :=
    fun sa ↦ d_S sa.1 * (globalPolicy (πParam θ) sa.1 sa.2).toReal
  let G_full : E :=
    ∑ s : GlobalState S, ∑ a : GlobalAction A,
      ((-2 : ℝ) * dist_sa (s, a) * (A_g s a - inner ℝ (g s a) w)) • g s a
  have hterm : ∀ s a, HasFDerivAt
      (fun w' : E ↦ dist_sa (s, a) * (A_g s a - inner ℝ (g s a) w') ^ 2)
      (InnerProductSpace.toDual ℝ E
        (((-2 : ℝ) * dist_sa (s, a) * (A_g s a - inner ℝ (g s a) w)) • g s a) : E →L[ℝ] ℝ) w :=
    fun s a ↦ by
      let lin : E →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E (g s a) : E →L[ℝ] ℝ)
      have hlin' : HasFDerivAt (fun w' : E ↦ inner ℝ (g s a) w') lin w := by
        rw [show (fun w' : E ↦ inner ℝ (g s a) w') = lin from by
          ext w'; simp [lin, InnerProductSpace.toDual_apply_apply]]
        exact lin.hasFDerivAt
      have hlin : HasFDerivAt (fun w' : E ↦ A_g s a - inner ℝ (g s a) w') (-lin) w := by
        simpa only [zero_sub] using (hasFDerivAt_const (A_g s a) w).fun_sub hlin'
      have hsq : HasFDerivAt (fun w' : E ↦ (A_g s a - inner ℝ (g s a) w') ^ 2)
          ((2 * (A_g s a - inner ℝ (g s a) w)) • (-lin)) w := by
        simpa [nsmul_eq_mul] using hlin.pow 2
      have hmul : HasFDerivAt (fun w' : E ↦ dist_sa (s, a) * (A_g s a - inner ℝ (g s a) w') ^ 2)
          (dist_sa (s, a) • ((2 * (A_g s a - inner ℝ (g s a) w)) • (-lin))) w :=
        hsq.const_mul (dist_sa (s, a))
      have hdual : dist_sa (s, a) • ((2 * (A_g s a - inner ℝ (g s a) w)) • (-lin)) =
          (InnerProductSpace.toDual ℝ E
            (((-2 : ℝ) * dist_sa (s, a) * (A_g s a - inner ℝ (g s a) w)) • g s a) :
            E →L[ℝ] ℝ) := by
        ext v
        simp only [lin, smul_apply, neg_apply, smul_eq_mul,
          InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
        ring
      rwa [hdual] at hmul
  have hsum_fderiv : HasFDerivAt (fun w' : E ↦ centralizedLoss A_g g dist_sa w')
      (InnerProductSpace.toDual ℝ E G_full : E →L[ℝ] ℝ) w := by
    have hs : HasFDerivAt (fun w' : E ↦
        ∑ s : GlobalState S, ∑ a : GlobalAction A,
          dist_sa (s, a) * (A_g s a - inner ℝ (g s a) w') ^ 2)
        (∑ s : GlobalState S, ∑ a : GlobalAction A,
          (InnerProductSpace.toDual ℝ E
            (((-2 : ℝ) * dist_sa (s, a) * (A_g s a - inner ℝ (g s a) w)) • g s a) :
            E →L[ℝ] ℝ)) w :=
      HasFDerivAt.fun_sum fun s _ ↦ HasFDerivAt.fun_sum fun a _ ↦ hterm s a
    have hfn : (fun w' : E ↦ ∑ s : GlobalState S, ∑ a : GlobalAction A,
        dist_sa (s, a) * (A_g s a - inner ℝ (g s a) w') ^ 2) =
        fun w' ↦ centralizedLoss A_g g dist_sa w' := by
      ext w'; simp only [centralizedLoss_def]
    have hdual : (∑ s : GlobalState S, ∑ a : GlobalAction A,
        (InnerProductSpace.toDual ℝ E
          (((-2 : ℝ) * dist_sa (s, a) * (A_g s a - inner ℝ (g s a) w)) • g s a) :
          E →L[ℝ] ℝ)) =
        (InnerProductSpace.toDual ℝ E G_full : E →L[ℝ] ℝ) := by
      ext v
      simp [G_full, InnerProductSpace.toDual_apply_apply]
    rwa [hfn, hdual] at hs
  rw [← hasGradientAt_iff_hasFDerivAt] at hsum_fderiv
  rw [show gradient (fun w' ↦ centralizedLoss A_g g dist_sa w') w = G_full from
    hsum_fderiv.gradient]
  dsimp only [G_full, A_g, g, dist_sa]
  rw [WithLp.ofLp_sum, Finset.sum_apply, globalNPGBlockLossGrad, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_smul]
  congr 1
  ring

/-- Single-agent NPG regression loss gradient for agent $k$ (with the $1 / K$ reward scaling
factor, Appendix D, last line of the gradient identity). -/
def singleAgentNPGLossGrad {S_k A_k : Type*} [Fintype S_k] [Fintype A_k] {d : ℕ}
    (K_card : ℕ)
    (A_k_fn : S_k → A_k → ℝ)
    (g_k : S_k → A_k → EuclideanSpace ℝ (Fin d))
    (d_S_k : S_k → ℝ)
    (π_k : S_k → PMF A_k)
    (w_k : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ s_k : S_k, ∑ a_k : A_k,
    (d_S_k s_k * (π_k s_k a_k).toReal *
      ((1 / (K_card : ℝ)) * A_k_fn s_k a_k - inner ℝ (g_k s_k a_k) w_k)) •
      g_k s_k a_k

/-- Single-agent log-policy score gradient $\nabla_{\theta_k} \log \pi_k(a_k \mid s_k)$ on a
real Hilbert parameter space `E`. -/
def singleAgentScoreGrad {S_k A_k E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (πParam_k : E → S_k → PMF A_k) (θ_k : E) (s_k : S_k) (a_k : A_k) : E :=
  gradient (fun θ' : E ↦ Real.log ((πParam_k θ' s_k a_k).toReal)) θ_k

/-- Definitional unfolding of `singleAgentScoreGrad`. -/
lemma singleAgentScoreGrad_def {S_k A_k E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (πParam_k : E → S_k → PMF A_k) (θ_k : E) (s_k : S_k) (a_k : A_k) :
    singleAgentScoreGrad πParam_k θ_k s_k a_k =
      gradient (fun θ' : E ↦ Real.log ((πParam_k θ' s_k a_k).toReal)) θ_k := by rfl

/-- Single-agent discounted state visitation weights $d^{\pi_k}_{\rho_k}(s_k)$. -/
def singleAgentVisitation {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_k : S_k → PMF A_k) (ρ_k : PMF S_k) (s_k : S_k) : ℝ :=
  (1 - γ) * ProbabilityTheory.stateOccupancy P_k hγ₀ hγ₁
    (fun s' ↦ (ρ_k s').toReal) π_k s_k

/-- Single-agent state-action distribution $d^{\pi_k}_{\rho_k}(s_k, a_k) =
d^{\pi_k}_{\rho_k}(s_k)\,\pi_k(a_k \mid s_k)$. -/
def singleAgentStateActionDist {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_k : S_k → PMF A_k) (ρ_k : PMF S_k) (sa : S_k × A_k) : ℝ :=
  singleAgentVisitation P_k hγ₀ hγ₁ π_k ρ_k sa.1 * (π_k sa.1 sa.2).toReal

/-- Single-agent discounted state-action visitation weights $d^{\pi_k}_{\nu_k}(s_k, a_k)$. -/
def singleAgentStateActionVisitation {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_k : S_k → PMF A_k) (ν_k : PMF (S_k × A_k)) (sa : S_k × A_k) : ℝ :=
  let μ₁ : S_k → ℝ := fun s' ↦
    ∑ s_k : S_k, ∑ a_k : A_k, (ν_k (s_k, a_k)).toReal * (P_k s_k a_k s').toReal
  (1 - γ) * ((ν_k sa).toReal +
    γ * ProbabilityTheory.stateOccupancy P_k hγ₀ hγ₁ μ₁ π_k sa.1 * (π_k sa.1 sa.2).toReal)

/-- Single-agent NPG least-squares regression loss $L_k(w_k, \theta_k, d_k)$. -/
def singleAgentLoss {S_k A_k E : Type*} [Fintype S_k] [Fintype A_k]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A_k_fn : S_k → A_k → ℝ) (g_k : S_k → A_k → E)
    (dist_sa : S_k × A_k → ℝ) (w_k : E) : ℝ :=
  ∑ s_k : S_k, ∑ a_k : A_k, dist_sa (s_k, a_k) * (A_k_fn s_k a_k - inner ℝ (g_k s_k a_k) w_k) ^ 2

/-- Definitional unfolding of `singleAgentLoss`. -/
lemma singleAgentLoss_def {S_k A_k E : Type*} [Fintype S_k] [Fintype A_k]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A_k_fn : S_k → A_k → ℝ) (g_k : S_k → A_k → E)
    (dist_sa : S_k × A_k → ℝ) (w_k : E) :
    singleAgentLoss A_k_fn g_k dist_sa w_k =
      ∑ s_k : S_k, ∑ a_k : A_k,
        dist_sa (s_k, a_k) * (A_k_fn s_k a_k - inner ℝ (g_k s_k a_k) w_k) ^ 2 := by rfl

/-- Single-agent score covariance quadratic form $w_k^\top \Sigma_{d, k}^{\theta_k} w_k$. -/
def singleAgentScoreCovQuad {S_k A_k E : Type*} [Fintype S_k] [Fintype A_k]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g_k : S_k → A_k → E) (dist_sa : S_k × A_k → ℝ) (w_k : E) : ℝ :=
  ∑ s_k : S_k, ∑ a_k : A_k, dist_sa (s_k, a_k) * (inner ℝ (g_k s_k a_k) w_k) ^ 2

/-- Definitional unfolding of `singleAgentScoreCovQuad`. -/
lemma singleAgentScoreCovQuad_def {S_k A_k E : Type*} [Fintype S_k] [Fintype A_k]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g_k : S_k → A_k → E) (dist_sa : S_k × A_k → ℝ) (w_k : E) :
    singleAgentScoreCovQuad g_k dist_sa w_k =
      ∑ s_k : S_k, ∑ a_k : A_k, dist_sa (s_k, a_k) * (inner ℝ (g_k s_k a_k) w_k) ^ 2 := by rfl

private lemma blockLossGrad_sum_eq_singleAgent {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (A_ind : ∀ k, S k → A k → ℝ)
    (g_ind : ∀ k, S k → A k → EuclideanSpace ℝ (Fin d))
    (d_S : GlobalState S → ℝ)
    (π_ind : ∀ k, S k → PMF (A k))
    (hscore : ∀ (j : K) (s_j : S j), ∑ a_j : A j, (π_ind j s_j a_j).toReal • g_ind j s_j a_j = 0)
    (w : K → EuclideanSpace ℝ (Fin d)) (k : K) :
    (∑ s : GlobalState S, ∑ a : GlobalAction A,
      (d_S s * (∏ i : K, (π_ind i (s i) (a i)).toReal) *
        ((1 / (Fintype.card K : ℝ)) * ∑ j : K, A_ind j (s j) (a j) -
          ∑ j : K, inner ℝ (g_ind j (s j) (a j)) (w j))) • g_ind k (s k) (a k)) =
      singleAgentNPGLossGrad (Fintype.card K) (A_ind k) (g_ind k)
        (marginalStateWeight d_S k) (π_ind k) (w k) := by
  classical
  let c : ∀ j, S j → A j → ℝ := fun j s_j a_j ↦
    (1 / (Fintype.card K : ℝ)) * A_ind j s_j a_j - inner ℝ (g_ind j s_j a_j) (w j)
  have hdiff_sum : ∀ (s : GlobalState S) (a : GlobalAction A),
      (1 / (Fintype.card K : ℝ)) * ∑ j : K, A_ind j (s j) (a j) -
        ∑ j : K, inner ℝ (g_ind j (s j) (a j)) (w j) =
      ∑ j : K, c j (s j) (a j) := fun s a ↦ by
    simp only [c, Finset.mul_sum, Finset.sum_sub_distrib]
  simp_rw [hdiff_sum, Finset.mul_sum, Finset.sum_smul]
  have hreord :
      (∑ s : GlobalState S, ∑ a : GlobalAction A, ∑ j : K,
        (d_S s * (∏ i : K, (π_ind i (s i) (a i)).toReal) * c j (s j) (a j)) •
          g_ind k (s k) (a k)) =
      ∑ j : K, ∑ s : GlobalState S, ∑ a : GlobalAction A,
        (d_S s * (∏ i : K, (π_ind i (s i) (a i)).toReal) * c j (s j) (a j)) •
          g_ind k (s k) (a k) := by
    have h1 :
        (∑ s : GlobalState S, ∑ a : GlobalAction A, ∑ j : K,
          (d_S s * (∏ i : K, (π_ind i (s i) (a i)).toReal) * c j (s j) (a j)) •
            g_ind k (s k) (a k)) =
        ∑ a : GlobalAction A, ∑ j : K, ∑ s : GlobalState S,
          (d_S s * (∏ i : K, (π_ind i (s i) (a i)).toReal) * c j (s j) (a j)) •
            g_ind k (s k) (a k) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hreord, Finset.sum_eq_single k]
  · have hinner : ∀ s : GlobalState S,
        ∑ a : GlobalAction A,
            (d_S s * (∏ i : K, (π_ind i (s i) (a i)).toReal) * c k (s k) (a k)) •
              g_ind k (s k) (a k) =
          d_S s • ∑ a_k : A k,
            ((π_ind k (s k) a_k).toReal * c k (s k) a_k) • g_ind k (s k) a_k := fun s ↦ by
      have hterm : ∀ a : GlobalAction A,
          (d_S s * (∏ i : K, (π_ind i (s i) (a i)).toReal) * c k (s k) (a k)) •
            g_ind k (s k) (a k) =
          d_S s • ((ProbabilityTheory.prodPMF (fun i ↦ π_ind i (s i)) a).toReal •
            (c k (s k) (a k) • g_ind k (s k) (a k))) := fun a ↦ by
        rw [ProbabilityTheory.toReal_prodPMF_apply, mul_assoc, mul_smul, mul_smul]
      simp_rw [hterm, ← Finset.smul_sum]
      rw [sum_prodPMF_smul_eval (fun i ↦ π_ind i (s i)) k
        (fun a_k ↦ c k (s k) a_k • g_ind k (s k) a_k)]
      simp_rw [mul_smul]
    simp_rw [hinner]
    rw [singleAgentNPGLossGrad]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a_k _ ↦ ?_
    have hstate : ∀ s_k : S k,
        marginalStateWeight d_S k s_k •
            (((π_ind k s_k a_k).toReal * c k s_k a_k) • g_ind k s_k a_k) =
          ∑ s : GlobalState S,
            if s k = s_k then
              d_S s • (((π_ind k (s k) a_k).toReal * c k (s k) a_k) • g_ind k (s k) a_k)
            else 0 := fun s_k ↦ by
      rw [marginalStateWeight_def, Finset.sum_smul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hsk
      · subst hsk; rfl
      · simp
    calc
      ∑ s : GlobalState S,
          d_S s • (((π_ind k (s k) a_k).toReal * c k (s k) a_k) • g_ind k (s k) a_k)
        = ∑ s : GlobalState S, ∑ s_k : S k,
            if s k = s_k then
              d_S s • (((π_ind k (s k) a_k).toReal * c k (s k) a_k) • g_ind k (s k) a_k)
            else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp
      _ = ∑ s_k : S k, ∑ s : GlobalState S,
            if s k = s_k then
              d_S s • (((π_ind k (s k) a_k).toReal * c k (s k) a_k) • g_ind k (s k) a_k)
            else 0 := Finset.sum_comm
      _ = ∑ s_k : S k,
            (marginalStateWeight d_S k s_k * (π_ind k s_k a_k).toReal * c k s_k a_k) •
              g_ind k s_k a_k := by
          refine Finset.sum_congr rfl fun s_k _ ↦ ?_
          rw [← hstate s_k, ← mul_smul, mul_assoc]
  · intro j _ hjk
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    let e := splitCoordEquiv A k
    rw [← Equiv.sum_comp e (fun a ↦
        (d_S s * (∏ i : K, (π_ind i (s i) (a i)).toReal) * c j (s j) (a j)) •
          g_ind k (s k) (a k)),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hfactor : ∀ a_k : A k,
        (d_S s * (∏ i : K, (π_ind i (s i) (e (a_k, z) i)).toReal) *
            c j (s j) (e (a_k, z) j)) •
          g_ind k (s k) (e (a_k, z) k) =
        (d_S s * (∏ i : {i // i ≠ k}, (π_ind i.1 (s i.1) (z i)).toReal) *
            c j (s j) (z ⟨j, hjk⟩)) •
          ((π_ind k (s k) a_k).toReal • g_ind k (s k) a_k) := fun a_k ↦ by
      have hek : e (a_k, z) k = a_k := splitCoordEquiv_apply_self A k a_k z
      have hej : e (a_k, z) j = z ⟨j, hjk⟩ := splitCoordEquiv_apply_of_ne A hjk a_k z
      have hprod : (∏ i : K, (π_ind i (s i) (e (a_k, z) i)).toReal) =
          (π_ind k (s k) a_k).toReal *
            ∏ i : {i // i ≠ k}, (π_ind i.1 (s i.1) (z i)).toReal := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hek]
        congr 1
        refine Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ _ i₂ _ h ↦ congrArg Subtype.val h)
          (fun i _ ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)
          (fun i hi ↦ ?_)
        have hne : i ≠ k := (Finset.mem_erase.mp hi).1
        rw [splitCoordEquiv_apply_of_ne A hne a_k z]
      rw [hek, hej, hprod, ← mul_smul]
      congr 1
      ring
    simp_rw [hfactor, ← Finset.smul_sum, hscore k (s k), smul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- **Appendix D, NPG loss gradient decoupling**: deriving
`globalNPGBlockLossGrad` directly from `globalAdvantage`, `centralizedScoreGrad`, and
`globalPolicy` under independent dynamics and differentiable positive factored local policies, the
$k$-th block gradient of the global NPG regression loss equals `singleAgentNPGLossGrad` for
agent $k$. -/
theorem independentAgents_loss_grad_eq {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (P_ind : ∀ k, S k → A k → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hP_ind : ∀ (k : K) (s : GlobalState S) (a : GlobalAction A), P k s a = P_ind k (s k) (a k))
    (πParam_ind : ∀ k, EuclideanSpace ℝ (Fin d) → S k → PMF (A k))
    (θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)))
    (hpos : ∀ (j : K) (u : EuclideanSpace ℝ (Fin d)) (s_j : S j) (a_j : A j),
      πParam_ind j u s_j a_j ≠ 0)
    (hdiff : ∀ (j : K) (s_j : S j) (a_j : A j),
      DifferentiableAt ℝ (fun u ↦ Real.log ((πParam_ind j u s_j a_j).toReal)) (θ.ofLp j))
    (d_S : GlobalState S → ℝ)
    (w : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d))) (k : K) :
    let πGlobParam : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) →
        ∀ j, GlobalState S → PMF (A j) :=
      fun θ' j s ↦ πParam_ind j (θ'.ofLp j) (s j)
    globalNPGBlockLossGrad P r hγ₀ hγ₁ πGlobParam θ d_S w k =
      singleAgentNPGLossGrad (Fintype.card K)
        (singleAgentAdvantage (P_ind k) (r k) hγ₀ hγ₁ (πParam_ind k (θ.ofLp k)))
        (singleAgentScoreGrad (πParam_ind k) (θ.ofLp k))
        (marginalStateWeight d_S k) (πParam_ind k (θ.ofLp k)) (w.ofLp k) := by
  intro πGlobParam
  let πLocal : ∀ j, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A j) :=
    fun j u s ↦ πParam_ind j u (s j)
  let π_ind : ∀ j, S j → PMF (A j) := fun j ↦ πParam_ind j (θ.ofLp j)
  have hind : IsIndependentAgents P P_ind (πGlobParam θ) π_ind :=
    isIndependentAgents_iff.mpr ⟨hP_ind, fun _ _ ↦ rfl⟩
  have hscore : ∀ (j : K) (s_j : S j),
      ∑ a_j : A j, (π_ind j s_j a_j).toReal •
        singleAgentScoreGrad (πParam_ind j) (θ.ofLp j) s_j a_j = 0 := fun j s_j ↦
    differentiable_log_expected_score_eq_zero (fun u ↦ πParam_ind j u s_j) (θ.ofLp j)
      (fun u a_j ↦ hpos j u s_j a_j) (fun a_j ↦ hdiff j s_j a_j)
  have hgrad_coord : ∀ (s : GlobalState S) (a : GlobalAction A) (j : K),
      (centralizedScoreGrad πGlobParam θ s a).ofLp j =
        singleAgentScoreGrad (πParam_ind j) (θ.ofLp j) (s j) (a j) := fun s a j ↦ by
    have hdiff_glob : DifferentiableAt ℝ
        (fun θ' : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun i ↦ πLocal i (θ'.ofLp i)) s a).toReal))
        (WithLp.toLp 2 θ.ofLp) := by
      have heq : (fun θ' : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun i ↦ πLocal i (θ'.ofLp i)) s a).toReal)) =
          fun θ' ↦ ∑ i : K, Real.log ((πParam_ind i (θ'.ofLp i) (s i) (a i)).toReal) := by
        ext θ'
        exact log_globalPolicy_toReal_eq_sum πLocal (fun i ↦ θ'.ofLp i) s a
          (fun i ↦ hpos i (θ'.ofLp i) (s i) (a i))
      rw [heq]
      refine DifferentiableAt.fun_sum fun i _ ↦ ?_
      change DifferentiableAt ℝ ((fun u ↦ Real.log ((πParam_ind i u (s i) (a i)).toReal)) ∘
          ⇑(PiLp.proj (𝕜 := ℝ) 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) i))
        (WithLp.toLp 2 θ.ofLp)
      exact (hdiff i (s i) (a i)).comp (WithLp.toLp 2 θ.ofLp)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) i).differentiableAt
    have hcoord := gradient_log_globalPolicy_ofLp_eq πLocal θ.ofLp s a
      (fun i u ↦ hpos i u (s i) (a i)) hdiff_glob j
    simpa only [centralizedScoreGrad_def, localScoreGrad_def, singleAgentScoreGrad_def, πGlobParam,
      πLocal, WithLp.toLp_ofLp] using hcoord
  have hinner : ∀ (s : GlobalState S) (a : GlobalAction A),
      inner ℝ (centralizedScoreGrad πGlobParam θ s a) w =
        ∑ j : K, inner ℝ (singleAgentScoreGrad (πParam_ind j) (θ.ofLp j) (s j) (a j))
          (w.ofLp j) := fun s a ↦ by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hgrad_coord s a j]
  have hadv : ∀ (s : GlobalState S) (a : GlobalAction A),
      globalAdvantage P r hγ₀ hγ₁ (πGlobParam θ) s a =
        (1 / (Fintype.card K : ℝ)) * ∑ j : K,
          singleAgentAdvantage (P_ind j) (r j) hγ₀ hγ₁ (π_ind j) (s j) (a j) := fun s a ↦ by
    rw [globalAdvantage_def]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ independentAgents_localAdvantage_eq hind r hγ₀ hγ₁ j s a
  have hpol : ∀ (s : GlobalState S) (a : GlobalAction A),
      (globalPolicy (πGlobParam θ) s a).toReal = ∏ i : K, (π_ind i (s i) (a i)).toReal :=
    fun s a ↦ by rw [globalPolicy_toReal_apply]
  rw [globalNPGBlockLossGrad]
  have hrewrite :
      (∑ s : GlobalState S, ∑ a : GlobalAction A,
        (d_S s * (globalPolicy (πGlobParam θ) s a).toReal *
          (globalAdvantage P r hγ₀ hγ₁ (πGlobParam θ) s a -
            inner ℝ (centralizedScoreGrad πGlobParam θ s a) w)) •
          (centralizedScoreGrad πGlobParam θ s a).ofLp k) =
      ∑ s : GlobalState S, ∑ a : GlobalAction A,
        (d_S s * (∏ i : K, (π_ind i (s i) (a i)).toReal) *
          ((1 / (Fintype.card K : ℝ)) * ∑ j : K,
              singleAgentAdvantage (P_ind j) (r j) hγ₀ hγ₁ (π_ind j) (s j) (a j) -
            ∑ j : K, inner ℝ (singleAgentScoreGrad (πParam_ind j) (θ.ofLp j) (s j) (a j))
              (w.ofLp j))) •
          singleAgentScoreGrad (πParam_ind k) (θ.ofLp k) (s k) (a k) := by
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hpol s a, hadv s a, hinner s a, hgrad_coord s a k]
  rw [hrewrite]
  exact blockLossGrad_sum_eq_singleAgent
    (fun j ↦ singleAgentAdvantage (P_ind j) (r j) hγ₀ hγ₁ (π_ind j))
    (fun j ↦ singleAgentScoreGrad (πParam_ind j) (θ.ofLp j)) d_S π_ind hscore w.ofLp k

end IndependentAgentsLoss

section SingleAgentFromCentralized

/-- Global transition kernel for `K := Unit` reduces to pushforward along `Equiv.funUnique`. -/
lemma unit_globalTrans_eq {S_k A_k : Type*} [Fintype S_k]
    (P_k : S_k → A_k → PMF S_k) (s : GlobalState (fun _ : Unit ↦ S_k))
    (a : GlobalAction (fun _ : Unit ↦ A_k)) :
    globalTrans (fun _ : Unit ↦ fun s' a' ↦ P_k (s' ()) (a' ())) s a =
      (P_k (s ()) (a ())).map (Equiv.funUnique Unit S_k).symm := by
  ext s'
  rw [globalTrans_apply, Fintype.prod_unique, PMF.map_apply, tsum_eq_single (s' ())]
  · have heq : (Equiv.funUnique Unit S_k).symm (s' ()) = s' := by ext u; rfl
    simp [heq]
  · intro x hx
    exact ite_eq_right fun h ↦ hx (by simpa using congrFun h.symm ())

/-- Global policy for `K := Unit` reduces to pushforward along `Equiv.funUnique`. -/
lemma unit_globalPolicy_eq {S_k A_k : Type*} [Fintype A_k]
    (π_k : S_k → PMF A_k) (s : GlobalState (fun _ : Unit ↦ S_k)) :
    globalPolicy (fun _ : Unit ↦ fun s' ↦ π_k (s' ())) s =
      (π_k (s ())).map (Equiv.funUnique Unit A_k).symm := by
  ext a
  rw [globalPolicy_apply, Fintype.prod_unique, PMF.map_apply, tsum_eq_single (a ())]
  · have heq : (Equiv.funUnique Unit A_k).symm (a ()) = a := by ext u; rfl
    simp [heq]
  · intro x hx
    exact ite_eq_right fun h ↦ hx (by simpa using congrFun h.symm ())

/-- `localValue` for `K := Unit` agrees with single-agent `ProbabilityTheory.randPolicyValue`. -/
lemma unit_localValue_eq {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) (r_k : S_k → A_k → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π_k : S_k → PMF A_k)
    (s : GlobalState (fun _ : Unit ↦ S_k)) :
    localValue (fun _ : Unit ↦ fun s' a' ↦ P_k (s' ()) (a' ())) (fun _ ↦ r_k)
        hγ₀ hγ₁ (fun _ s' ↦ π_k (s' ())) () s =
      ProbabilityTheory.randPolicyValue P_k r_k hγ₀ hγ₁ π_k (s ()) := by
  let P₁ : ∀ _ : Unit, GlobalState (fun _ : Unit ↦ S_k) → GlobalAction (fun _ : Unit ↦ A_k) →
      PMF S_k := fun _ s' a' ↦ P_k (s' ()) (a' ())
  let π₁ : ∀ _ : Unit, GlobalState (fun _ : Unit ↦ S_k) → PMF A_k := fun _ s' ↦ π_k (s' ())
  let v_k := ProbabilityTheory.randPolicyValue P_k r_k hγ₀ hγ₁ π_k
  have hfp : ProbabilityTheory.randPolicyBellmanOp (globalTrans P₁)
      (fun s' a' ↦ r_k (s' ()) (a' ())) γ (globalPolicy π₁) (fun s' ↦ v_k (s' ())) =
      fun s' ↦ v_k (s' ()) := by
    ext s'
    rw [randPolicyBellmanOp_apply]
    have hb : ∀ a' : GlobalAction (fun _ : Unit ↦ A_k),
        ProbabilityTheory.bellmanActionVal (globalTrans P₁)
            (fun s'' a'' ↦ r_k (s'' ()) (a'' ())) γ (fun s'' ↦ v_k (s'' ())) s' a' =
          ProbabilityTheory.bellmanActionVal P_k r_k γ v_k (s' ()) (a' ()) := fun a' ↦ by
      rw [bellmanActionVal_def, bellmanActionVal_def,
        ← Equiv.sum_comp (Equiv.funUnique Unit S_k).symm
          (fun u ↦ (globalTrans P₁ s' a' u).toReal * v_k (u ()))]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hs : (Equiv.funUnique Unit S_k).symm y () = y := rfl
      rw [hs, globalTrans_toReal_apply, Fintype.prod_unique, hs]
    simp_rw [hb]
    rw [← Equiv.sum_comp (Equiv.funUnique Unit A_k).symm
      (fun a' ↦ (globalPolicy π₁ s' a').toReal *
        ProbabilityTheory.bellmanActionVal P_k r_k γ v_k (s' ()) (a' ()))]
    have hsum : ∑ y : A_k, (globalPolicy π₁ s' ((Equiv.funUnique Unit A_k).symm y)).toReal *
          ProbabilityTheory.bellmanActionVal P_k r_k γ v_k (s' ())
            ((Equiv.funUnique Unit A_k).symm y ()) =
        ∑ y : A_k, (π_k (s' ()) y).toReal *
          ProbabilityTheory.bellmanActionVal P_k r_k γ v_k (s' ()) y := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have ha : (Equiv.funUnique Unit A_k).symm y () = y := rfl
      rw [ha, globalPolicy_toReal_apply, Fintype.prod_unique, ha]
    rw [hsum]
    have hfp_k := congr_fun
      (ProbabilityTheory.randPolicyBellmanOp_randPolicyValue P_k r_k hγ₀ hγ₁ π_k) (s' ())
    rwa [randPolicyBellmanOp_apply] at hfp_k
  rw [localValue_apply]
  exact (congr_fun (ProbabilityTheory.randPolicyValue_unique (globalTrans P₁)
    (fun s' a' ↦ r_k (s' ()) (a' ())) hγ₀ hγ₁ (globalPolicy π₁) hfp) s).symm

/-- `stateOccupancy` for `K := Unit` agrees with single-agent `stateOccupancy`. -/
lemma unit_stateOccupancy_eq {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : S_k → ℝ) (π_k : S_k → PMF A_k) (s : GlobalState (fun _ : Unit ↦ S_k)) :
    ProbabilityTheory.stateOccupancy
        (globalTrans (fun _ : Unit ↦ fun s' a' ↦ P_k (s' ()) (a' ()))) hγ₀ hγ₁
        (fun s' ↦ μ (s' ())) (globalPolicy (fun _ : Unit ↦ fun s' ↦ π_k (s' ()))) s =
      ProbabilityTheory.stateOccupancy P_k hγ₀ hγ₁ μ π_k (s ()) := by
  let P₁ : ∀ _ : Unit, GlobalState (fun _ : Unit ↦ S_k) → GlobalAction (fun _ : Unit ↦ A_k) →
      PMF S_k := fun _ s' a' ↦ P_k (s' ()) (a' ())
  let π₁ : ∀ _ : Unit, GlobalState (fun _ : Unit ↦ S_k) → PMF A_k := fun _ s' ↦ π_k (s' ())
  let occ_k := ProbabilityTheory.stateOccupancy P_k hγ₀ hγ₁ μ π_k
  have hfp : ProbabilityTheory.occupancyAdjointOp (globalTrans P₁) γ (fun s' ↦ μ (s' ()))
      (globalPolicy π₁) (fun s' ↦ occ_k (s' ())) = fun s' ↦ occ_k (s' ()) := by
    ext s'
    rw [ProbabilityTheory.occupancyAdjointOp_apply]
    rw [← Equiv.sum_comp (Equiv.funUnique Unit S_k).symm]
    have hinner : ∑ y : S_k, ∑ a : GlobalAction (fun _ : Unit ↦ A_k),
        occ_k ((Equiv.funUnique Unit S_k).symm y ()) *
          (globalPolicy π₁ ((Equiv.funUnique Unit S_k).symm y) a).toReal *
          (globalTrans P₁ ((Equiv.funUnique Unit S_k).symm y) a s').toReal =
        ∑ y : S_k, ∑ a_k : A_k, occ_k y * (π_k y a_k).toReal * (P_k y a_k (s' ())).toReal := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Equiv.sum_comp (Equiv.funUnique Unit A_k).symm]
      refine Finset.sum_congr rfl fun a_k _ ↦ ?_
      have hy : (Equiv.funUnique Unit S_k).symm y () = y := rfl
      have ha : (Equiv.funUnique Unit A_k).symm a_k () = a_k := rfl
      rw [hy, globalPolicy_toReal_apply, globalTrans_toReal_apply, Fintype.prod_unique,
        Fintype.prod_unique]
      simp [P₁, π₁, ha]
    rw [hinner]
    have hfp_k := congr_fun (ProbabilityTheory.occupancyAdjointOp_stateOccupancy P_k hγ₀ hγ₁ μ π_k)
      (s' ())
    rwa [ProbabilityTheory.occupancyAdjointOp_apply] at hfp_k
  exact (congr_fun (ProbabilityTheory.stateOccupancy_unique (globalTrans P₁) hγ₀ hγ₁
    (fun s' ↦ μ (s' ())) (globalPolicy π₁) hfp) s).symm

/-- `expectedGlobalValue` for `K := Unit` agrees with `expectedSingleAgentValue`. -/
lemma unit_expectedGlobalValue_eq {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) (r_k : S_k → A_k → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π_k : S_k → PMF A_k) (μ_k : PMF S_k) :
    expectedGlobalValue (fun _ : Unit ↦ fun s' a' ↦ P_k (s' ()) (a' ())) (fun _ ↦ r_k)
        hγ₀ hγ₁ (fun _ s' ↦ π_k (s' ())) (μ_k.map (Equiv.funUnique Unit S_k).symm) =
      expectedSingleAgentValue P_k r_k hγ₀ hγ₁ π_k μ_k := by
  rw [expectedGlobalValue_def, expectedSingleAgentValue_def,
    ← Equiv.sum_comp (Equiv.funUnique Unit S_k).symm]
  refine Finset.sum_congr rfl fun s_k _ ↦ ?_
  have hs : (Equiv.funUnique Unit S_k).symm s_k () = s_k := rfl
  have hmap : ((μ_k.map (Equiv.funUnique Unit S_k).symm)
      ((Equiv.funUnique Unit S_k).symm s_k)).toReal = (μ_k s_k).toReal := by
    rw [PMF.map_apply, tsum_eq_single s_k]
    · simp
    · intro x hx
      exact ite_eq_right fun h ↦ hx ((Equiv.funUnique Unit S_k).symm.injective h.symm)
  rw [hmap, globalValue_def, Fintype.card_unit, Nat.cast_one, div_one, one_mul,
    Fintype.sum_unique, unit_localValue_eq, hs]

/-- `globalAdvantage` for `K := Unit` agrees with `singleAgentAdvantage`. -/
lemma unit_globalAdvantage_eq {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) (r_k : S_k → A_k → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π_k : S_k → PMF A_k)
    (s : GlobalState (fun _ : Unit ↦ S_k)) (a : GlobalAction (fun _ : Unit ↦ A_k)) :
    globalAdvantage (fun _ : Unit ↦ fun s' a' ↦ P_k (s' ()) (a' ())) (fun _ ↦ r_k)
        hγ₀ hγ₁ (fun _ s' ↦ π_k (s' ())) s a =
      singleAgentAdvantage P_k r_k hγ₀ hγ₁ π_k (s ()) (a ()) := by
  rw [globalAdvantage_def, Fintype.card_unit, Nat.cast_one, div_one, one_mul,
    Fintype.sum_unique, localAdvantage_def, singleAgentAdvantage_def, localQ_eq_add_sum,
    singleAgentQ_def, bellmanActionVal_def, unit_localValue_eq]
  congr 1
  congr 1
  congr 1
  rw [← Equiv.sum_comp (Equiv.funUnique Unit S_k).symm]
  refine Finset.sum_congr rfl fun s_k _ ↦ ?_
  have hs : (Equiv.funUnique Unit S_k).symm s_k () = s_k := rfl
  rw [globalTrans_toReal_apply, Fintype.prod_unique, unit_localValue_eq, hs]

/-- `stateActionDist` for `K := Unit` agrees with `singleAgentStateActionDist`. -/
lemma unit_stateActionDist_eq {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_k : S_k → PMF A_k) (μ_k : PMF S_k)
    (s : GlobalState (fun _ : Unit ↦ S_k)) (a : GlobalAction (fun _ : Unit ↦ A_k)) :
    stateActionDist (fun _ : Unit ↦ fun s' a' ↦ P_k (s' ()) (a' ())) hγ₀ hγ₁
        (fun _ s' ↦ π_k (s' ())) (μ_k.map (Equiv.funUnique Unit S_k).symm) (s, a) =
      singleAgentStateActionDist P_k hγ₀ hγ₁ π_k μ_k (s (), a ()) := by
  have hμ : (fun s' : GlobalState (fun _ : Unit ↦ S_k) ↦
      ((μ_k.map (Equiv.funUnique Unit S_k).symm) s').toReal) =
      fun s' ↦ (μ_k (s' ())).toReal := by
    ext s'
    have hs' : (Equiv.funUnique Unit S_k).symm (s' ()) = s' := by ext u; rfl
    rw [PMF.map_apply, tsum_eq_single (s' ())]
    · simp [hs']
    · intro x hx
      exact ite_eq_right fun h ↦ hx (by simpa using congrFun h.symm ())
  rw [stateActionDist_apply, stateVisitation_def]
  dsimp only
  rw [hμ]
  erw [unit_stateOccupancy_eq P_k hγ₀ hγ₁ (fun s_k ↦ (μ_k s_k).toReal) π_k s]
  rw [singleAgentStateActionDist, singleAgentVisitation, globalPolicy_toReal_apply,
    Fintype.prod_unique]

/-- `stateActionVisitation` for `K := Unit` agrees with `singleAgentStateActionVisitation`. -/
lemma unit_stateActionVisitation_eq {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_k : S_k → PMF A_k) (ν_k : PMF (S_k × A_k))
    (s : GlobalState (fun _ : Unit ↦ S_k)) (a : GlobalAction (fun _ : Unit ↦ A_k)) :
    stateActionVisitation (fun _ : Unit ↦ fun s' a' ↦ P_k (s' ()) (a' ())) hγ₀ hγ₁
        (fun _ s' ↦ π_k (s' ()))
        (ν_k.map ((Equiv.funUnique Unit S_k).symm.prodCongr (Equiv.funUnique Unit A_k).symm))
        (s, a) =
      singleAgentStateActionVisitation P_k hγ₀ hγ₁ π_k ν_k (s (), a ()) := by
  let eSA := (Equiv.funUnique Unit S_k).symm.prodCongr (Equiv.funUnique Unit A_k).symm
  have hν_map : ∀ u v, ((ν_k.map eSA) (u, v)).toReal = (ν_k (u (), v ())).toReal := fun u v ↦ by
    have heq : eSA (u (), v ()) = (u, v) := by ext <;> rfl
    rw [PMF.map_apply, tsum_eq_single (u (), v ())]
    · simp [heq]
    · intro x hx
      exact ite_eq_right fun h ↦ hx (by
        ext <;> [exact congrFun (congrArg Prod.fst h.symm) ();
          exact congrFun (congrArg Prod.snd h.symm) ()])
  have hμ₁ : (fun s' : GlobalState (fun _ : Unit ↦ S_k) ↦
      ∑ u : GlobalState (fun _ : Unit ↦ S_k), ∑ v : GlobalAction (fun _ : Unit ↦ A_k),
        ((ν_k.map eSA) (u, v)).toReal *
          (globalTrans (fun _ : Unit ↦ fun x y ↦ P_k (x ()) (y ())) u v s').toReal) =
      fun s' ↦ ∑ s_k : S_k, ∑ a_k : A_k,
        (ν_k (s_k, a_k)).toReal * (P_k s_k a_k (s' ())).toReal := by
    ext s'
    rw [← Equiv.sum_comp (Equiv.funUnique Unit S_k).symm]
    refine Finset.sum_congr rfl fun s_k _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.funUnique Unit A_k).symm]
    refine Finset.sum_congr rfl fun a_k _ ↦ ?_
    have hs : (Equiv.funUnique Unit S_k).symm s_k () = s_k := rfl
    have ha : (Equiv.funUnique Unit A_k).symm a_k () = a_k := rfl
    rw [hν_map, hs, ha, globalTrans_toReal_apply, Fintype.prod_unique]
    simp [hs, ha]
  rw [stateActionVisitation_def]
  dsimp only
  rw [hμ₁]
  erw [unit_stateOccupancy_eq P_k hγ₀ hγ₁
    (fun s_k ↦ ∑ s_k0, ∑ a_k0, (ν_k (s_k0, a_k0)).toReal * (P_k s_k0 a_k0 s_k).toReal) π_k s]
  rw [hν_map, singleAgentStateActionVisitation, globalPolicy_toReal_apply, Fintype.prod_unique]

/-- `centralizedLoss` for `K := Unit` agrees with `singleAgentLoss`. -/
lemma unit_centralizedLoss_eq {S_k A_k E : Type*} [Fintype S_k] [Fintype A_k]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A_fn : S_k → A_k → ℝ) (g_fn : S_k → A_k → E) (d_fn : S_k × A_k → ℝ) (w : E) :
    centralizedLoss (K := Unit) (S := fun _ ↦ S_k) (A := fun _ ↦ A_k)
        (fun s a ↦ A_fn (s ()) (a ())) (fun s a ↦ g_fn (s ()) (a ()))
        (fun sa ↦ d_fn (sa.1 (), sa.2 ())) w =
      singleAgentLoss A_fn g_fn d_fn w := by
  rw [centralizedLoss_def, singleAgentLoss_def, ← Equiv.sum_comp (Equiv.funUnique Unit S_k).symm]
  refine Finset.sum_congr rfl fun s_k _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.funUnique Unit A_k).symm]
  rfl

/-- `centralizedScoreCovQuad` for `K := Unit` agrees with `singleAgentScoreCovQuad`. -/
lemma unit_centralizedScoreCovQuad_eq {S_k A_k E : Type*} [Fintype S_k] [Fintype A_k]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g_fn : S_k → A_k → E) (d_fn : S_k × A_k → ℝ) (w : E) :
    centralizedScoreCovQuad (K := Unit) (S := fun _ ↦ S_k) (A := fun _ ↦ A_k)
        (fun s a ↦ g_fn (s ()) (a ())) (fun sa ↦ d_fn (sa.1 (), sa.2 ())) w =
      singleAgentScoreCovQuad g_fn d_fn w := by
  rw [centralizedScoreCovQuad_def, singleAgentScoreCovQuad_def,
    ← Equiv.sum_comp (Equiv.funUnique Unit S_k).symm]
  refine Finset.sum_congr rfl fun s_k _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.funUnique Unit A_k).symm]
  rfl

end SingleAgentFromCentralized

end Papers.arxiv_2109_11692
