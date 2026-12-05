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
import Papers.arxiv_2109_11692.SoftmaxPolicy
import Papers.arxiv_2109_11692.ValueDecay
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bias Analysis: Proposition 20 and Missing-Log Counterexample

Formalizes Appendix G (`\label{app:bias}`, Proposition 20 `\label{prop:bias}`) of Alfano and
Rebeschini (2021), *Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement
Learning* (`arXiv:2109.11692v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_11692.prop20ErrorGap`: Proposition 20 error gap $e_r$.
- `Papers.arxiv_2109_11692.hasGradientAt_log_softmaxLocalPolicy`,
  `Papers.arxiv_2109_11692.gradient_log_softmaxLocalPolicy_eq`,
  `Papers.arxiv_2109_11692.gradient_softmaxLocalPolicy_toReal_eq`: exact softmax log-probability
  and un-logged probability gradients.
- `Papers.arxiv_2109_11692.abs_localizedLoss_sub_fullAgentLoss_le`,
  `Papers.arxiv_2109_11692.localizedScoreCovQuad_trunc_sub_le`,
  `Papers.arxiv_2109_11692.localized_bias_le_full_bias`,
  `Papers.arxiv_2109_11692.localized_bias_le_full_bias_of_localPolicy`,
  `Papers.arxiv_2109_11692.localized_bias_le_full_bias_of_hierarchicalSoftmax`: repaired
  Proposition 20 localized-bias bound under the log-policy tail gradient bound $\omega_r$.
- `Papers.arxiv_2109_11692.prop20_missing_log_counterexample`: genuine softmax MDP
  counterexample refuting the un-logged statement of Proposition 20.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`):
- Appendix G (`\label{app:bias}`, Proposition 20 `\label{prop:bias}`).

## Formalization Notes

Proposition 20 (`\label{prop:bias}`, line 931 of `MARL_NPG.tex`) writes the tail gradient bound
$\|\nabla_{(\theta_k)_{N^r_{-k}}} \pi_\theta(a_k \mid s)\|_2 \le \omega_r$ without $\log$,
while the proof uses the $\log$-probability score gradient
$\nabla_{(\theta_k)_{N^r_{-k}}} \log \pi_{\theta_k}(a_k \mid s)$; see
`prop20_missing_log_counterexample` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

section BiasAnalysisDefs

/-- Error gap $e_r$ in Proposition 20. -/
def prop20ErrorGap (γ W B ω_r c ψ c' φ : ℝ) (rad : ℕ) : ℝ :=
  (4 / (1 - γ) + 2 * W * B) * W * ω_r +
    (4 / (1 - γ) + 2 * W * B) * (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1))

/-- Definitional unfolding of `prop20ErrorGap`. -/
lemma prop20ErrorGap_def (γ W B ω_r c ψ c' φ : ℝ) (rad : ℕ) :
    prop20ErrorGap γ W B ω_r c ψ c' φ rad = (4 / (1 - γ) + 2 * W * B) * W * ω_r +
      (4 / (1 - γ) + 2 * W * B) * (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) := by rfl

/-- Nonnegativity of `prop20ErrorGap` under nonnegative parameters and `γ < 1`. -/
lemma prop20ErrorGap_nonneg {γ W B ω_r c ψ c' φ : ℝ} (hγ₁ : γ < 1) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hω : 0 ≤ ω_r) (hc : 0 ≤ c) (hψ : 0 ≤ ψ) (hc' : 0 ≤ c') (hφ : 0 ≤ φ) (rad : ℕ) :
    0 ≤ prop20ErrorGap γ W B ω_r c ψ c' φ rad := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; rw [prop20ErrorGap_def]; positivity

section SoftmaxGrad
variable {K : Type*} {S : K → Type*} {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
  {d : ℕ}

/-- Exact gradient of `θ' ↦ Real.log ((softmaxLocalPolicy f ... k s a_k).toReal)`. -/
lemma hasGradientAt_log_softmaxLocalPolicy
    (f : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → A k → ℝ)
    (g : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (k : K) (θ_k : EuclideanSpace ℝ (Fin d)) (s : GlobalState S)
    (hf : ∀ b : A k, HasGradientAt (fun θ' ↦ f k θ' s b) (g k θ_k s b) θ_k) (a_k : A k) :
    HasGradientAt (fun θ' ↦ Real.log ((softmaxLocalPolicy f (fun _ ↦ θ') k s a_k).toReal))
      (g k θ_k s a_k - ∑ a' : A k,
        (softmaxLocalPolicy f (fun _ ↦ θ_k) k s a').toReal • g k θ_k s a') θ_k := by
  have hZ : ∀ θ', 0 < ∑ b : A k, Real.exp (f k θ' s b) := fun _ ↦
    Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hfun : (fun θ' ↦ Real.log ((softmaxLocalPolicy f (fun _ ↦ θ') k s a_k).toReal)) =
      fun θ' ↦ f k θ' s a_k - Real.log (∑ b : A k, Real.exp (f k θ' s b)) := by
    ext θ'; rw [softmaxLocalPolicy_toReal_apply, Real.log_div (Real.exp_pos _).ne' (hZ θ').ne',
      Real.log_exp]
  have hs := HasFDerivAt.sum fun b (_ : b ∈ Finset.univ) ↦ (hf b).hasFDerivAt.exp
  rw [show (∑ b : A k, fun θ' ↦ Real.exp (f k θ' s b)) =
    fun θ' ↦ ∑ b : A k, Real.exp (f k θ' s b) from by ext θ'; simp] at hs
  have hlog := hs.log (hZ θ_k).ne'
  have hdual : (∑ b : A k, Real.exp (f k θ_k s b))⁻¹ • ∑ b : A k, Real.exp (f k θ_k s b) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (g k θ_k s b) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (∑ b : A k, (softmaxLocalPolicy f (fun _ ↦ θ_k) k s b).toReal • g k θ_k s b) := by
    rw [Finset.smul_sum, map_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_smul, ← map_smul, softmaxLocalPolicy_toReal_apply, div_eq_inv_mul]
  rw [hdual] at hlog; rw [hfun, hasGradientAt_iff_hasFDerivAt, map_sub]
  exact (hf a_k).hasFDerivAt.sub hlog

/-- Gradient formula for `Real.log ((softmaxLocalPolicy f ... k s a_k).toReal)`. -/
lemma gradient_log_softmaxLocalPolicy_eq
    (f : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → A k → ℝ)
    (g : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (k : K) (θ_k : EuclideanSpace ℝ (Fin d)) (s : GlobalState S)
    (hf : ∀ b : A k, HasGradientAt (fun θ' ↦ f k θ' s b) (g k θ_k s b) θ_k) (a_k : A k) :
    gradient (fun θ' ↦ Real.log ((softmaxLocalPolicy f (fun _ ↦ θ') k s a_k).toReal)) θ_k =
      g k θ_k s a_k - ∑ a' : A k,
        (softmaxLocalPolicy f (fun _ ↦ θ_k) k s a').toReal • g k θ_k s a' :=
  (hasGradientAt_log_softmaxLocalPolicy f g k θ_k s hf a_k).gradient

/-- Un-logged probability gradient formula for `(softmaxLocalPolicy f ... k s a_k).toReal`. -/
lemma gradient_softmaxLocalPolicy_toReal_eq
    (f : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → A k → ℝ)
    (g : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (k : K) (θ_k : EuclideanSpace ℝ (Fin d)) (s : GlobalState S)
    (hf : ∀ b : A k, HasGradientAt (fun θ' ↦ f k θ' s b) (g k θ_k s b) θ_k) (a_k : A k) :
    gradient (fun θ' ↦ (softmaxLocalPolicy f (fun _ ↦ θ') k s a_k).toReal) θ_k =
      (softmaxLocalPolicy f (fun _ ↦ θ_k) k s a_k).toReal • (g k θ_k s a_k - ∑ a' : A k,
        (softmaxLocalPolicy f (fun _ ↦ θ_k) k s a').toReal • g k θ_k s a') := by
  have hp : ∀ θ', 0 < (softmaxLocalPolicy f (fun _ ↦ θ') k s a_k).toReal := fun θ' ↦
    ENNReal.toReal_pos (softmaxLocalPolicy_ne_zero f _ k s a_k)
      ((softmaxLocalPolicy f (fun _ ↦ θ') k s).apply_ne_top a_k)
  have hg := (hasGradientAt_log_softmaxLocalPolicy f g k θ_k s hf a_k).hasFDerivAt.exp
  rw [Real.exp_log (hp θ_k), ← map_smul, ← hasGradientAt_iff_hasFDerivAt] at hg
  rw [show (fun θ' ↦ (softmaxLocalPolicy f (fun _ ↦ θ') k s a_k).toReal) = fun θ' ↦
    Real.exp (Real.log ((softmaxLocalPolicy f (fun _ ↦ θ') k s a_k).toReal)) from
      funext fun θ' ↦ (Real.exp_log (hp θ')).symm]; exact hg.gradient

end SoftmaxGrad
end BiasAnalysisDefs

/-! ### Appendix G: Loss Perturbation, Minimizer Stability & Prop 20 -/

section Proposition20

private lemma nonempty_of_sum_eq_one {S' A' : Type*} [Fintype S'] [Fintype A']
    {d : S' × A' → ℝ} (hd : ∑ s : S', ∑ a : A', d (s, a) = 1) : Nonempty S' ∧ Nonempty A' :=
  ⟨by by_contra h; have := not_nonempty_iff.mp h; simp at hd,
   by by_contra h; have := not_nonempty_iff.mp h; simp at hd⟩

private lemma sum_pmf_mul_le {α : Type*} [Fintype α] (μ : PMF α) {g : α → ℝ} {M : ℝ}
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ M) : 0 ≤ (∑ x, (μ x).toReal * g x) ∧ ∑ x, (μ x).toReal * g x ≤ M :=
  ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg x).1,
    (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hg x).2
      ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])⟩

private lemma abs_localAdv_and_locAdv_le {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ) (μ_ref : PMF (GlobalState S))
    (ν_ref : PMF (GlobalState S × GlobalAction A)) (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧
      r_rew k s_k a_k ≤ 1) (k : K) (s : GlobalState S) (a : GlobalAction A) :
    |localAdvantage P r_rew hγ₀ hγ₁ π k s a| ≤ 1 / (1 - γ) ∧
      |localizedAdvantage G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref k s a| ≤ 1 / (1 - γ) := by
  have hQ := fun s' a' ↦ localQ_nonneg_and_le P r_rew hγ₀ hγ₁ hr π k s' a'
  have hV := fun s' ↦ localValue_nonneg_and_le P r_rew hγ₀ hγ₁ hr π k s'
  have hlQ := sum_pmf_mul_le ν_ref fun sa' ↦ hQ (ProbabilityTheory.spliceConfig (ball G k rad)
    s sa'.1) (ProbabilityTheory.spliceConfig (ball G k rad) a sa'.2)
  have hlV := sum_pmf_mul_le μ_ref fun s' ↦ hV (ProbabilityTheory.spliceConfig (ball G k rad) s s')
  rw [localAdvantage_def, localizedAdvantage_def, localizedQ_def, localizedValue_def, abs_le,
    abs_le]; exact ⟨⟨by linarith [(hQ s a).1, (hV s).2], by linarith [(hQ s a).2, (hV s).1]⟩,
    ⟨by linarith, by linarith⟩⟩

private lemma abs_loss_sub_aux {S' A' : Type*} [Fintype S'] [Fintype A'] {d : ℕ}
    (I : Finset (Fin d)) (A₁ A₂ : S' → A' → ℝ) (g : S' → A' → EuclideanSpace ℝ (Fin d))
    (dist_sa : S' × A' → ℝ) (w : EuclideanSpace ℝ (Fin d)) {M W B ω_r E_A : ℝ}
    (hB : 0 ≤ B) (hω₀ : 0 ≤ ω_r) (hd_nn : ∀ sa, 0 ≤ dist_sa sa)
    (hd_sum : ∑ s : S', ∑ a : A', dist_sa (s, a) = 1) (hA₁ : ∀ s a, |A₁ s a| ≤ M)
    (hA₂ : ∀ s a, |A₂ s a| ≤ M) (hAdiff : ∀ s a, |A₁ s a - A₂ s a| ≤ E_A) (hw : ‖w‖ ≤ W)
    (hg : ∀ s a, ‖g s a‖ ≤ B) (hω : ∀ s a, ‖restrictCoords Iᶜ (g s a)‖ ≤ ω_r) :
    |∑ s : S', ∑ a : A', dist_sa (s, a) * (A₁ s a - inner ℝ (restrictCoords I (g s a))
          (restrictCoords I w)) ^ 2 -
        ∑ s : S', ∑ a : A', dist_sa (s, a) * (A₂ s a - inner ℝ (g s a) w) ^ 2| ≤
      (2 * (M + W * B)) * (W * ω_r + E_A) := by
  obtain ⟨⟨s₀⟩, ⟨a₀⟩⟩ := nonempty_of_sum_eq_one hd_sum
  have hM : 0 ≤ M := (abs_nonneg _).trans (hA₁ s₀ a₀); have hW : 0 ≤ W := (norm_nonneg w).trans hw
  have hpt : ∀ s a, |(A₁ s a - inner ℝ (restrictCoords I (g s a)) (restrictCoords I w)) ^ 2 -
        (A₂ s a - inner ℝ (g s a) w) ^ 2| ≤ (2 * (M + W * B)) * (W * ω_r + E_A) := fun s a ↦ by
    have h1 : |inner ℝ (restrictCoords I (g s a)) (restrictCoords I w)| ≤ W * B :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul ((norm_restrictCoords_le _ _).trans (hg s a))
        ((norm_restrictCoords_le _ _).trans hw) (norm_nonneg _) hB).trans_eq (mul_comm _ _))
    have h2 : |inner ℝ (g s a) w| ≤ W * B := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hg s a) hw (norm_nonneg _) hB).trans_eq (mul_comm _ _))
    have hd : |inner ℝ (g s a) w - inner ℝ (restrictCoords I (g s a)) (restrictCoords I w)| ≤
        W * ω_r := by
      rw [show inner ℝ (g s a) w - inner ℝ (restrictCoords I (g s a)) (restrictCoords I w) =
        inner ℝ (restrictCoords Iᶜ (g s a)) (restrictCoords Iᶜ w) by
        linarith only [inner_eq_restrictCoords_add_compl I (g s a) w]]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hω s a)
        ((norm_restrictCoords_le _ _).trans hw) (norm_nonneg _) hω₀).trans_eq (mul_comm _ _))
    have hD : |(A₁ s a - inner ℝ (restrictCoords I (g s a)) (restrictCoords I w)) -
        (A₂ s a - inner ℝ (g s a) w)| ≤ W * ω_r + E_A := by
      rw [show ∀ x y u v : ℝ, (x - y) - (u - v) = (x - u) + (v - y) by intros; ring]
      exact (abs_add_le _ _).trans (by linarith only [hAdiff s a, hd])
    rw [sq_sub_sq, abs_mul]; refine mul_le_mul ((abs_add_le _ _).trans ?_) hD (abs_nonneg _)
      (by positivity)
    linarith only [(abs_sub _ _).trans (add_le_add (hA₁ s a) h1),
      (abs_sub _ _).trans (add_le_add (hA₂ s a) h2)]
  have hs_bd : ∀ s : S', |∑ a : A', dist_sa (s, a) * (A₁ s a - inner ℝ (restrictCoords I (g s a))
      (restrictCoords I w)) ^ 2 - ∑ a : A', dist_sa (s, a) * (A₂ s a - inner ℝ (g s a) w) ^ 2| ≤
      ∑ a : A', dist_sa (s, a) * ((2 * (M + W * B)) * (W * ω_r + E_A)) := fun s ↦ by
    rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hd_nn (s, a))]
    exact mul_le_mul_of_nonneg_left (hpt s a) (hd_nn (s, a))
  rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun s _ ↦ hs_bd s).trans_eq ?_)
  simp_rw [← Finset.sum_mul]; rw [hd_sum, one_mul]

private lemma bias_expand_aux {S' A' : Type*} [Fintype S'] [Fintype A'] {d : ℕ}
    (A₁ : S' → A' → ℝ) (g₁ : S' → A' → EuclideanSpace ℝ (Fin d)) (d_star : S' × A' → ℝ)
    (u₀ w_star : EuclideanSpace ℝ (Fin d)) {M W B cov_bd eps1 : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hB : 0 ≤ B) (hd_nn : ∀ sa, 0 ≤ d_star sa) (hd_sum : ∑ s : S', ∑ a : A', d_star (s, a) = 1)
    (hA₁ : ∀ s a, |A₁ s a| ≤ M) (hg₁ : ∀ s a, ‖g₁ s a‖ ≤ B) (hu₀ : ‖u₀‖ ≤ W)
    (hterm1 : ∑ s : S', ∑ a : A', d_star (s, a) * (A₁ s a - inner ℝ (g₁ s a) u₀) ^ 2 ≤ eps1)
    (hcov : ∑ s : S', ∑ a : A', d_star (s, a) * (inner ℝ (g₁ s a) (u₀ - w_star)) ^ 2 ≤ cov_bd) :
    ∑ s : S', ∑ a : A', d_star (s, a) * (A₁ s a - inner ℝ (g₁ s a) w_star) ^ 2 ≤
      eps1 + 2 * (M + W * B) * Real.sqrt cov_bd + cov_bd := by
  have hexp : ∑ s : S', ∑ a : A', d_star (s, a) * (A₁ s a - inner ℝ (g₁ s a) w_star) ^ 2 =
      (∑ s : S', ∑ a : A', d_star (s, a) * (A₁ s a - inner ℝ (g₁ s a) u₀) ^ 2) + 2 * (∑ s : S',
        ∑ a : A', d_star (s, a) * ((A₁ s a - inner ℝ (g₁ s a) u₀) * inner ℝ (g₁ s a)
          (u₀ - w_star))) + ∑ s : S', ∑ a : A', d_star (s, a) * (inner ℝ (g₁ s a)
            (u₀ - w_star)) ^ 2 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show A₁ s a - inner ℝ (g₁ s a) w_star = (A₁ s a - inner ℝ (g₁ s a) u₀) +
      inner ℝ (g₁ s a) (u₀ - w_star) by rw [inner_sub_right]; abel]; ring
  have hcoef : ∀ s a, |A₁ s a - inner ℝ (g₁ s a) u₀| ≤ M + W * B := fun s a ↦ (abs_sub _ _).trans
    (add_le_add (hA₁ s a) ((abs_real_inner_le_norm _ _).trans ((mul_le_mul (hg₁ s a) hu₀
      (norm_nonneg _) hB).trans_eq (mul_comm _ _))))
  have hcross : ∑ s : S', ∑ a : A', d_star (s, a) * ((A₁ s a - inner ℝ (g₁ s a) u₀) *
      inner ℝ (g₁ s a) (u₀ - w_star)) ≤ (M + W * B) * ∑ s : S', ∑ a : A', d_star (s, a) *
      |inner ℝ (g₁ s a) (u₀ - w_star)| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ (mul_le_mul_of_nonneg_left (((le_abs_self _).trans_eq
      (abs_mul _ _)).trans (mul_le_mul_of_nonneg_right (hcoef s a) (abs_nonneg _)))
      (hd_nn (s, a))).trans_eq (by ring)
  have hcs := (sum_dist_mul_le_sqrt_sum_sq hd_nn hd_sum fun s a ↦ |inner ℝ (g₁ s a) (u₀ -
    w_star)|).trans (Real.sqrt_le_sqrt (by simpa only [sq_abs] using hcov))
  rw [hexp]; linarith only [hterm1, hcov, mul_le_mul_of_nonneg_left (hcross.trans
    (mul_le_mul_of_nonneg_left hcs (add_nonneg hM (mul_nonneg hW hB)))) zero_le_two]

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]

/-- **Appendix G, Step 1**: pointwise difference between localized loss on
`(w)_{N^r_k}` and full-agent loss on `w` is at most `prop20ErrorGap`. -/
lemma abs_localizedLoss_sub_fullAgentLoss_le {d : ℕ} (G : SimpleGraph K)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)) (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (rad : ℕ) (μ_ref : PMF (GlobalState S))
    (ν_ref : PMF (GlobalState S × GlobalAction A)) (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ : K → EuclideanSpace ℝ (Fin d)) (dist_sa : GlobalState S × GlobalAction A → ℝ)
    (hd_nonneg : ∀ sa, 0 ≤ dist_sa sa) (hd_sum : ∑ s, ∑ a, dist_sa (s, a) = 1) (k : K)
    (w : EuclideanSpace ℝ (Fin d)) {W B ω_r c ψ c' φ : ℝ}
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (hQ : QExpDecayProp G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) c ψ)
    (hV : VExpDecayProp G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) c' φ) (hw : ‖w‖ ≤ W)
    (hg : ∀ s a_k, ‖localScoreGrad πParam θ k s a_k‖ ≤ B)
    (hω : ∀ s a_k, ‖restrictCoords (activeCoords k)ᶜ (localScoreGrad πParam θ k s a_k)‖ ≤ ω_r) :
    |localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad μ_ref ν_ref)
        (truncLocalScoreGrad activeCoords πParam θ) dist_sa k (restrictCoords (activeCoords k) w) -
      fullAgentLoss (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)))
        (localScoreGrad πParam θ) dist_sa k w| ≤ prop20ErrorGap γ W B ω_r c ψ c' φ rad := by
  obtain ⟨⟨s₀⟩, ⟨a₀⟩⟩ := nonempty_of_sum_eq_one hd_sum
  have h12γ : 1 / (1 - γ) ≤ 2 / (1 - γ) :=
    (le_add_of_nonneg_left (one_div_nonneg.mpr (sub_pos.mpr hγ₁).le)).trans_eq (by ring_nf)
  have hA₁ : ∀ s a, |localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad μ_ref
      ν_ref k s a| ≤ 2 / (1 - γ) := fun s a ↦
    (abs_localAdv_and_locAdv_le G P r_rew hγ₀ hγ₁ _ rad μ_ref ν_ref hr k s a).2.trans h12γ
  have hA₂ : ∀ s a, |localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) k s a| ≤
      2 / (1 - γ) := fun s a ↦
    (abs_localAdv_and_locAdv_le G P r_rew hγ₀ hγ₁ _ rad μ_ref ν_ref hr k s a).1.trans h12γ
  have hAdiff : ∀ s a, |localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad μ_ref
      ν_ref k s a - localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) k s a| ≤
      c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1) := fun s a ↦ by
    rw [abs_sub_comm]
    exact term2_localization_bound G P r_rew hγ₀ hγ₁ _ rad μ_ref ν_ref hQ hV k s a
  rw [localizedLoss_def, fullAgentLoss_def]; simp_rw [truncLocalScoreGrad_def]
  refine (abs_loss_sub_aux (activeCoords k) _ _ (fun s a ↦ localScoreGrad πParam θ k s (a k))
    dist_sa w (M := 2 / (1 - γ)) (W := W) (B := B) (ω_r := ω_r) (E_A := c * ψ ^ (rad + 1) + c' *
    φ ^ (rad + 1)) ((norm_nonneg _).trans (hg s₀ (a₀ k))) ((norm_nonneg _).trans (hω s₀ (a₀ k)))
    hd_nonneg hd_sum hA₁ hA₂ hAdiff hw
    (fun s a ↦ hg s (a k)) (fun s a ↦ hω s (a k))).trans_eq (by rw [prop20ErrorGap_def]; ring)

/-- Companion to `abs_localizedLoss_sub_fullAgentLoss_le` using `localizedScoreGrad`. -/
lemma abs_localizedLoss_localizedScoreGrad_sub_fullAgentLoss_le {d : ℕ} (G : SimpleGraph K)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)) (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (rad : ℕ) (μ_ref : PMF (GlobalState S))
    (ν_ref : PMF (GlobalState S × GlobalAction A)) (s_ref : GlobalState S)
    (activeCoords : K → Finset (Fin d)) (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S →
      PMF (A k)) (θ : K → EuclideanSpace ℝ (Fin d)) (dist_sa : GlobalState S × GlobalAction A → ℝ)
    (hd_nonneg : ∀ sa, 0 ≤ dist_sa sa) (hd_sum : ∑ s, ∑ a, dist_sa (s, a) = 1) (k : K)
    (w : EuclideanSpace ℝ (Fin d)) {W B ω_r c ψ c' φ : ℝ}
    (hlocalPol : LocalPolicyAssm G πParam (fun k θ_k s a_k ↦ restrictCoords (activeCoords k)
      (gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) θ_k))
      (fun k θ_k ↦ restrictCoords (activeCoords k)ᶜ θ_k = 0) rad)
    (hθ_zero : restrictCoords (activeCoords k)ᶜ (θ k) = 0)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (hQ : QExpDecayProp G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) c ψ)
    (hV : VExpDecayProp G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) c' φ) (hw : ‖w‖ ≤ W)
    (hg : ∀ s a_k, ‖localScoreGrad πParam θ k s a_k‖ ≤ B)
    (hω : ∀ s a_k, ‖restrictCoords (activeCoords k)ᶜ (localScoreGrad πParam θ k s a_k)‖ ≤ ω_r) :
    |localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad μ_ref ν_ref)
        (localizedScoreGrad G activeCoords πParam rad s_ref θ) dist_sa k
        (restrictCoords (activeCoords k) w) -
      fullAgentLoss (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)))
        (localScoreGrad πParam θ) dist_sa k w| ≤ prop20ErrorGap γ W B ω_r c ψ c' φ rad := by
  rw [show localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad μ_ref
      ν_ref) (localizedScoreGrad G activeCoords πParam rad s_ref θ) dist_sa k (restrictCoords
      (activeCoords k) w) = localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j
      (θ j)) rad μ_ref ν_ref) (truncLocalScoreGrad activeCoords πParam θ) dist_sa k (restrictCoords
      (activeCoords k) w) from by
    simp only [localizedLoss_def]; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl
      fun a _ ↦ by rw [localizedScoreGrad_eq_truncLocalScoreGrad G activeCoords πParam rad s_ref θ
        hlocalPol hθ_zero s (a k)]]
  exact abs_localizedLoss_sub_fullAgentLoss_le G P r_rew hγ₀ hγ₁ rad μ_ref ν_ref activeCoords
    πParam θ dist_sa hd_nonneg hd_sum k w hr hQ hV hw hg hω

/-- **Appendix G, Step 2**: covariance-quadratic distance between
`(w'_⋆)_{N^r_k}` and localized minimizer `w_⋆`. -/
lemma localizedScoreCovQuad_trunc_sub_le {d : ℕ} (G : SimpleGraph K)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)) (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (rad : ℕ) (μ_ref : PMF (GlobalState S))
    (ν_ref : PMF (GlobalState S × GlobalAction A)) (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ : K → EuclideanSpace ℝ (Fin d)) (d_t : GlobalState S × GlobalAction A → ℝ)
    (hd_nonneg : ∀ sa, 0 ≤ d_t sa) (hd_sum : ∑ s, ∑ a, d_t (s, a) = 1) (k : K)
    (w_star w'_star : EuclideanSpace ℝ (Fin d)) {W B ω_r c ψ c' φ : ℝ}
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (hQ : QExpDecayProp G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) c ψ)
    (hV : VExpDecayProp G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) c' φ)
    (hg : ∀ s a_k, ‖localScoreGrad πParam θ k s a_k‖ ≤ B)
    (hω : ∀ s a_k, ‖restrictCoords (activeCoords k)ᶜ (localScoreGrad πParam θ k s a_k)‖ ≤ ω_r)
    (hw_star : ‖w_star‖ ≤ W) (hw'_star : ‖w'_star‖ ≤ W)
    (hopt : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ W → localizedLoss (localizedAdvantage G P r_rew
      hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad μ_ref ν_ref) (truncLocalScoreGrad activeCoords πParam θ)
      d_t k w_star ≤ localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j))
      rad μ_ref ν_ref) (truncLocalScoreGrad activeCoords πParam θ) d_t k u)
    (hopt' : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ W → fullAgentLoss (localAdvantage P r_rew hγ₀ hγ₁
      (fun j ↦ πParam j (θ j))) (localScoreGrad πParam θ) d_t k w'_star ≤ fullAgentLoss
      (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j))) (localScoreGrad πParam θ) d_t k u) :
    localScoreCovQuad (truncLocalScoreGrad activeCoords πParam θ) d_t k
        (restrictCoords (activeCoords k) w'_star - w_star) ≤
      2 * prop20ErrorGap γ W B ω_r c ψ c' φ rad := by
  have hw_tr := (norm_restrictCoords_le (activeCoords k) w_star).trans hw_star
  have hw'_tr := (norm_restrictCoords_le (activeCoords k) w'_star).trans hw'_star
  have hsymm : localScoreCovQuad (truncLocalScoreGrad activeCoords πParam θ) d_t k
      (restrictCoords (activeCoords k) w'_star - w_star) = localScoreCovQuad (truncLocalScoreGrad
      activeCoords πParam θ) d_t k (w_star - restrictCoords (activeCoords k) w'_star) := by
    simp only [localScoreCovQuad_def]; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl
      fun a _ ↦ by rw [show restrictCoords (activeCoords k) w'_star - w_star = -(w_star -
        restrictCoords (activeCoords k) w'_star) by abel, inner_neg_right, neg_sq]
  have hq := localScoreCovQuad_sub_le_localizedLoss_sub (localizedAdvantage G P r_rew hγ₀ hγ₁
    (fun j ↦ πParam j (θ j)) rad μ_ref ν_ref) (truncLocalScoreGrad activeCoords πParam θ) d_t k
    hw'_tr hw_star hopt
  have h1 := (abs_le.mp (abs_localizedLoss_sub_fullAgentLoss_le G P r_rew hγ₀ hγ₁ rad μ_ref ν_ref
    activeCoords πParam θ d_t hd_nonneg hd_sum k w'_star hr hQ hV hw'_star hg hω)).2
  have h3 := (abs_le.mp (abs_localizedLoss_sub_fullAgentLoss_le G P r_rew hγ₀ hγ₁ rad μ_ref ν_ref
    activeCoords πParam θ d_t hd_nonneg hd_sum k (restrictCoords (activeCoords k) w_star) hr hQ hV
    hw_tr hg hω)).1
  have hw_idem : localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad
      μ_ref ν_ref) (truncLocalScoreGrad activeCoords πParam θ) d_t k (restrictCoords
      (activeCoords k) (restrictCoords (activeCoords k) w_star)) = localizedLoss (localizedAdvantage
      G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad μ_ref ν_ref) (truncLocalScoreGrad
      activeCoords πParam θ) d_t k w_star := by
    simp only [localizedLoss_def, truncLocalScoreGrad_def]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [restrictCoords_idem, ← inner_restrictCoords_left]
  rw [hw_idem] at h3
  rw [hsymm]; linarith only [hq, h1, hopt' (restrictCoords (activeCoords k) w_star) hw_tr, h3]

/-- **Repaired Proposition 20 (`\label{prop:bias}`, Appendix G)**: bounds localized bias by full
approximation bias plus $e_r$ error terms under the logarithmic score-gradient bound `ω_r`. -/
theorem localized_bias_le_full_bias [Nonempty K] {d : ℕ} (G : SimpleGraph K)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)) (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π_star : ∀ k, GlobalState S → PMF (A k))
    (μ : PMF (GlobalState S)) (ν : PMF (GlobalState S × GlobalAction A)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (activeCoords : K → Finset (Fin d)) (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S →
      PMF (A k)) (θ w_star w'_star : K → EuclideanSpace ℝ (Fin d)) {W B ω_r κ' c ψ c' φ ε_bias : ℝ}
    (hκ' : 0 ≤ κ') (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (hQ : QExpDecayProp G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) c ψ)
    (hV : VExpDecayProp G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) c' φ)
    (hg : ∀ k s a_k, ‖localScoreGrad πParam θ k s a_k‖ ≤ B)
    (hω : ∀ k s a_k, ‖restrictCoords (activeCoords k)ᶜ (localScoreGrad πParam θ k s a_k)‖ ≤ ω_r)
    (hw_star_norm : ∀ k : K, ‖w_star k‖ ≤ W) (hw'_star_norm : ∀ k : K, ‖w'_star k‖ ≤ W)
    (hopt : ∀ k u, ‖u‖ ≤ W → localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j
      (θ j)) rad μ_ref ν_ref) (truncLocalScoreGrad activeCoords πParam θ) (stateActionVisitation P
      hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) ν) k (w_star k) ≤ localizedLoss (localizedAdvantage G P r_rew
      hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad μ_ref ν_ref) (truncLocalScoreGrad activeCoords πParam θ)
      (stateActionVisitation P hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) ν) k u)
    (hopt' : ∀ k u, ‖u‖ ≤ W → fullAgentLoss (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j
      (θ j))) (localScoreGrad πParam θ) (stateActionVisitation P hγ₀ hγ₁ (fun j ↦ πParam j (θ j))
      ν) k (w'_star k) ≤ fullAgentLoss (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)))
      (localScoreGrad πParam θ) (stateActionVisitation P hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) ν) k u)
    (hcov : ∀ k u, localScoreCovQuad (truncLocalScoreGrad activeCoords πParam θ) (stateActionDist P
      hγ₀ hγ₁ π_star μ) k u ≤ κ' * localScoreCovQuad (truncLocalScoreGrad activeCoords πParam θ)
      (fun sa ↦ (ν sa).toReal) k u)
    (hε_bias : ∀ k : K, fullAgentLoss (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)))
      (localScoreGrad πParam θ) (stateActionDist P hγ₀ hγ₁ π_star μ) k (w'_star k) ≤ ε_bias) :
    let e_r := prop20ErrorGap γ W B ω_r c ψ c' φ rad
    let rhs := ε_bias + e_r + 2 * (2 / (1 - γ) + W * B) * Real.sqrt (2 * κ' * e_r / (1 - γ)) +
      2 * κ' * e_r / (1 - γ)
    (∀ k : K, localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad
        μ_ref ν_ref) (truncLocalScoreGrad activeCoords πParam θ) (stateActionDist P hγ₀ hγ₁ π_star
        μ) k (w_star k) ≤ rhs) ∧ Finset.univ.sup' Finset.univ_nonempty (fun k : K ↦ localizedLoss
      (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad μ_ref ν_ref)
      (truncLocalScoreGrad activeCoords πParam θ) (stateActionDist P hγ₀ hγ₁ π_star μ) k
      (w_star k)) ≤ rhs := by
  intro e_r rhs; have hk0 : K := Classical.arbitrary K
  have hd_nn := stateActionDist_nonneg P hγ₀ hγ₁ π_star μ
  have hd_sum := sum_stateActionDist_eq_one P hγ₀ hγ₁ π_star μ
  have hdt_nn := stateActionVisitation_nonneg P hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) ν
  have hdt_sum := sum_stateActionVisitation_eq_one' P hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) ν
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h12γ : 1 / (1 - γ) ≤ 2 / (1 - γ) :=
    (le_add_of_nonneg_left (one_div_nonneg.mpr h1γ.le)).trans_eq (by ring_nf)
  have hW : 0 ≤ W := (norm_nonneg (w_star hk0)).trans (hw_star_norm hk0)
  obtain ⟨⟨s₀⟩, ⟨a₀⟩⟩ := nonempty_of_sum_eq_one hd_sum
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg hk0 s₀ (a₀ hk0))
  have hpoint : ∀ k : K, localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j
      (θ j)) rad μ_ref ν_ref) (truncLocalScoreGrad activeCoords πParam θ) (stateActionDist P hγ₀ hγ₁
      π_star μ) k (w_star k) ≤ rhs := fun k ↦ by
    have hab := abs_localizedLoss_sub_fullAgentLoss_le G P r_rew hγ₀ hγ₁ rad μ_ref ν_ref
      activeCoords πParam θ (stateActionDist P hγ₀ hγ₁ π_star μ) hd_nn hd_sum k (w'_star k) hr hQ
      hV (hw'_star_norm k) (hg k) (hω k)
    have hterm1 : localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad
        μ_ref ν_ref) (truncLocalScoreGrad activeCoords πParam θ) (stateActionDist P hγ₀ hγ₁ π_star
        μ) k (restrictCoords (activeCoords k) (w'_star k)) ≤ ε_bias + e_r :=
      (sub_le_iff_le_add'.mp (abs_le.mp hab).2).trans (add_le_add_left (hε_bias k) e_r)
    have h2 := one_sub_mul_centralizedScoreCovQuad_le P hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) ν
      (fun s a ↦ truncLocalScoreGrad activeCoords πParam θ k s (a k))
      (restrictCoords (activeCoords k) (w'_star k) - w_star k)
    have h3 := localizedScoreCovQuad_trunc_sub_le G P r_rew hγ₀ hγ₁ rad μ_ref ν_ref activeCoords
      πParam θ (stateActionVisitation P hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) ν) hdt_nn hdt_sum k
      (w_star k) (w'_star k) hr hQ hV (hg k) (hω k) (hw_star_norm k) (hw'_star_norm k) (hopt k)
      (hopt' k)
    simp_rw [centralizedScoreCovQuad_def] at h2; rw [localScoreCovQuad_def] at h3
    have hcov_nu : localScoreCovQuad (truncLocalScoreGrad activeCoords πParam θ)
        (fun sa ↦ (ν sa).toReal) k (restrictCoords (activeCoords k) (w'_star k) - w_star k) ≤
        2 * e_r / (1 - γ) := by
      rw [le_div_iff₀' h1γ, localScoreCovQuad_def]; exact h2.trans h3
    have hcov_diff : localScoreCovQuad (truncLocalScoreGrad activeCoords πParam θ) (stateActionDist
        P hγ₀ hγ₁ π_star μ) k (restrictCoords (activeCoords k) (w'_star k) - w_star k) ≤
        2 * κ' * e_r / (1 - γ) :=
      ((hcov k _).trans (mul_le_mul_of_nonneg_left hcov_nu hκ')).trans_eq (by ring)
    rw [localizedLoss_def] at hterm1 ⊢; rw [localScoreCovQuad_def] at hcov_diff; dsimp [rhs, e_r]
    have hg_trunc : ∀ (s : GlobalState S) (a : GlobalAction A),
        ‖truncLocalScoreGrad activeCoords πParam θ k s (a k)‖ ≤ B := fun s a ↦ by
      rw [truncLocalScoreGrad_def]; exact (norm_restrictCoords_le _ _).trans (hg k s (a k))
    exact bias_expand_aux
      (fun s a ↦ localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad μ_ref ν_ref
        k s a)
      (fun s a ↦ truncLocalScoreGrad activeCoords πParam θ k s (a k))
      (stateActionDist P hγ₀ hγ₁ π_star μ)
      (restrictCoords (activeCoords k) (w'_star k)) (w_star k)
      (M := 2 / (1 - γ)) (by positivity) hW hB hd_nn hd_sum
      (fun s a ↦ (abs_localAdv_and_locAdv_le G P r_rew hγ₀ hγ₁ _ rad μ_ref ν_ref hr k s a).2.trans
        h12γ)
      hg_trunc ((norm_restrictCoords_le _ _).trans (hw'_star_norm k)) hterm1 hcov_diff
  exact ⟨hpoint, Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ hpoint k⟩

/-- Specialization of `localized_bias_le_full_bias` expressed with `localizedScoreGrad`. -/
theorem localized_bias_le_full_bias_of_localPolicy [Nonempty K] {d : ℕ} (G : SimpleGraph K)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)) (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π_star : ∀ k, GlobalState S → PMF (A k))
    (μ : PMF (GlobalState S)) (ν : PMF (GlobalState S × GlobalAction A)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (s_ref : GlobalState S) (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ w_star w'_star : K → EuclideanSpace ℝ (Fin d)) {W B ω_r κ' c ψ c' φ ε_bias : ℝ}
    (hκ' : 0 ≤ κ') (hlocalPol : LocalPolicyAssm G πParam (fun k θ_k s a_k ↦ restrictCoords
      (activeCoords k) (gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) θ_k))
      (fun k θ_k ↦ restrictCoords (activeCoords k)ᶜ θ_k = 0) rad)
    (hθ_zero : ∀ k : K, restrictCoords (activeCoords k)ᶜ (θ k) = 0)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (hQ : QExpDecayProp G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) c ψ)
    (hV : VExpDecayProp G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) c' φ)
    (hg : ∀ k s a_k, ‖localScoreGrad πParam θ k s a_k‖ ≤ B)
    (hω : ∀ k s a_k, ‖restrictCoords (activeCoords k)ᶜ (localScoreGrad πParam θ k s a_k)‖ ≤ ω_r)
    (hw_star_norm : ∀ k : K, ‖w_star k‖ ≤ W) (hw'_star_norm : ∀ k : K, ‖w'_star k‖ ≤ W)
    (hopt : ∀ k u, ‖u‖ ≤ W → localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j
      (θ j)) rad μ_ref ν_ref) (localizedScoreGrad G activeCoords πParam rad s_ref θ)
      (stateActionVisitation P hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) ν) k (w_star k) ≤ localizedLoss
      (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad μ_ref ν_ref)
      (localizedScoreGrad G activeCoords πParam rad s_ref θ) (stateActionVisitation P hγ₀ hγ₁
      (fun j ↦ πParam j (θ j)) ν) k u)
    (hopt' : ∀ k u, ‖u‖ ≤ W → fullAgentLoss (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j
      (θ j))) (localScoreGrad πParam θ) (stateActionVisitation P hγ₀ hγ₁ (fun j ↦ πParam j (θ j))
      ν) k (w'_star k) ≤ fullAgentLoss (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)))
      (localScoreGrad πParam θ) (stateActionVisitation P hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) ν) k u)
    (hcov : ∀ k u, localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref θ)
      (stateActionDist P hγ₀ hγ₁ π_star μ) k u ≤ κ' * localScoreCovQuad (localizedScoreGrad G
      activeCoords πParam rad s_ref θ) (fun sa ↦ (ν sa).toReal) k u)
    (hε_bias : ∀ k : K, fullAgentLoss (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)))
      (localScoreGrad πParam θ) (stateActionDist P hγ₀ hγ₁ π_star μ) k (w'_star k) ≤ ε_bias) :
    let e_r := prop20ErrorGap γ W B ω_r c ψ c' φ rad
    let rhs := ε_bias + e_r + 2 * (2 / (1 - γ) + W * B) * Real.sqrt (2 * κ' * e_r / (1 - γ)) +
      2 * κ' * e_r / (1 - γ)
    (∀ k : K, localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad
        μ_ref ν_ref) (localizedScoreGrad G activeCoords πParam rad s_ref θ)
      (stateActionDist P hγ₀ hγ₁ π_star μ) k (w_star k) ≤ rhs) ∧ Finset.univ.sup'
      Finset.univ_nonempty (fun k : K ↦ localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁
        (fun j ↦ πParam j (θ j)) rad μ_ref ν_ref) (localizedScoreGrad G activeCoords πParam rad
        s_ref θ) (stateActionDist P hγ₀ hγ₁ π_star μ) k (w_star k)) ≤ rhs := by
  have hloc_eq : localizedScoreGrad G activeCoords πParam rad s_ref θ =
      truncLocalScoreGrad activeCoords πParam θ := by
    ext k s a_k i
    rw [localizedScoreGrad_eq_truncLocalScoreGrad G activeCoords πParam rad s_ref θ hlocalPol
      (hθ_zero k) s a_k]
  rw [hloc_eq] at hopt hcov ⊢; exact localized_bias_le_full_bias G P r_rew hγ₀ hγ₁ π_star μ ν rad
    μ_ref ν_ref activeCoords πParam θ w_star w'_star hκ' hr hQ hV hg hω hw_star_norm hw'_star_norm
    hopt hopt' hcov hε_bias

/-- **Appendix G, hierarchical softmax instantiation**: combines
`hierarchicalSoftmax_outside_gradLog_norm_le` with `localized_bias_le_full_bias`. -/
theorem localized_bias_le_full_bias_of_hierarchicalSoftmax [Nonempty K] [∀ k, Nonempty (A k)]
    {d : ℕ} (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (ν : PMF (GlobalState S × GlobalAction A)) (r_max rad : ℕ) (α : ℕ → ℝ) (hα : ∀ r', 0 ≤ α r')
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (activeCoords : K → Finset (Fin d)) (f_comp : ∀ k, ℕ → EuclideanSpace ℝ (Fin d) →
      GlobalState S → A k → ℝ) (g_comp : ∀ k, ℕ → EuclideanSpace ℝ (Fin d) → GlobalState S →
      A k → EuclideanSpace ℝ (Fin d)) (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S →
      PMF (A k)) (hπParam : ∀ k θ_k s, πParam k θ_k s = softmaxLocalPolicy (fun j θ'_j s' a_j ↦
      ∑ r' ∈ Finset.range (r_max + 1), α r' * f_comp j r' θ'_j s' a_j) (fun _ ↦ θ_k) k s)
    (θ w_star w'_star : K → EuclideanSpace ℝ (Fin d)) {W G_max κ' c ψ c' φ ε_bias : ℝ}
    (hκ' : 0 ≤ κ') (hf_grad : ∀ (k : K) (r' : ℕ) (s : GlobalState S) (b : A k),
      HasGradientAt (fun θ' ↦ f_comp k r' θ' s b) (g_comp k r' (θ k) s b) (θ k))
    (hzero_in : ∀ k r', r' ≤ rad → ∀ θ_k s a_k, restrictCoords (activeCoords k)ᶜ
      (g_comp k r' θ_k s a_k) = 0) (hnorm : ∀ k r' θ_k s a_k, ‖g_comp k r' θ_k s a_k‖ ≤ G_max)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (hQ : QExpDecayProp G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) c ψ)
    (hV : VExpDecayProp G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) c' φ)
    (hw_star_norm : ∀ k : K, ‖w_star k‖ ≤ W) (hw'_star_norm : ∀ k : K, ‖w'_star k‖ ≤ W)
    (hopt : ∀ k u, ‖u‖ ≤ W → localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j
      (θ j)) rad μ_ref ν_ref) (truncLocalScoreGrad activeCoords πParam θ) (stateActionVisitation P
      hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) ν) k (w_star k) ≤ localizedLoss (localizedAdvantage G P r_rew
      hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad μ_ref ν_ref) (truncLocalScoreGrad activeCoords πParam θ)
      (stateActionVisitation P hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) ν) k u)
    (hopt' : ∀ k u, ‖u‖ ≤ W → fullAgentLoss (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j
      (θ j))) (localScoreGrad πParam θ) (stateActionVisitation P hγ₀ hγ₁ (fun j ↦ πParam j (θ j))
      ν) k (w'_star k) ≤ fullAgentLoss (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)))
      (localScoreGrad πParam θ) (stateActionVisitation P hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) ν) k u)
    (hcov : ∀ k u, localScoreCovQuad (truncLocalScoreGrad activeCoords πParam θ) (stateActionDist P
      hγ₀ hγ₁ π_star μ) k u ≤ κ' * localScoreCovQuad (truncLocalScoreGrad activeCoords πParam θ)
      (fun sa ↦ (ν sa).toReal) k u)
    (hε_bias : ∀ k : K, fullAgentLoss (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)))
      (localScoreGrad πParam θ) (stateActionDist P hγ₀ hγ₁ π_star μ) k (w'_star k) ≤ ε_bias) :
    let B := 2 * G_max * ∑ r' ∈ Finset.range (r_max + 1), α r'
    let ω_r := 2 * G_max * ∑ r' ∈ Finset.Ioc rad r_max, α r'
    let e_r := prop20ErrorGap γ W B ω_r c ψ c' φ rad
    let rhs := ε_bias + e_r + 2 * (2 / (1 - γ) + W * B) * Real.sqrt (2 * κ' * e_r / (1 - γ)) +
      2 * κ' * e_r / (1 - γ)
    (∀ k : K, localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad
        μ_ref ν_ref) (truncLocalScoreGrad activeCoords πParam θ) (stateActionDist P hγ₀ hγ₁ π_star
        μ) k (w_star k) ≤ rhs) ∧ Finset.univ.sup' Finset.univ_nonempty (fun k : K ↦ localizedLoss
      (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) rad μ_ref ν_ref)
      (truncLocalScoreGrad activeCoords πParam θ) (stateActionDist P hγ₀ hγ₁ π_star μ) k
      (w_star k)) ≤ rhs := by
  let fS : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → A k → ℝ := fun k θ_k s a_k ↦
    ∑ r' ∈ Finset.range (r_max + 1), α r' * f_comp k r' θ_k s a_k
  let gS : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → A k → EuclideanSpace ℝ (Fin d) :=
    fun k θ_k s a_k ↦ ∑ r' ∈ Finset.range (r_max + 1), α r' • g_comp k r' θ_k s a_k
  have hf_sum : ∀ k s b, HasGradientAt (fun θ' ↦ fS k θ' s b) (gS k (θ k) s b) (θ k) :=
    fun k s b ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hs := HasFDerivAt.sum fun r' (_ : r' ∈ Finset.range (r_max + 1)) ↦ by
        have hfd := (hf_grad k r' s b).hasFDerivAt.const_mul (α r'); rwa [← map_smul] at hfd
      rwa [show (∑ r' ∈ Finset.range (r_max + 1), fun θ' ↦ α r' * f_comp k r' θ' s b) =
        fun θ' ↦ fS k θ' s b from by ext θ'; simp [fS], show (∑ r' ∈ Finset.range (r_max + 1),
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (α r' • g_comp k r' (θ k) s b)) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gS k (θ k) s b) from by
        simp only [gS, map_sum]] at hs
  have hgrad : ∀ k s a_k, localScoreGrad πParam θ k s a_k =
      hierarchicalGradLogVec r_max α f_comp g_comp k (θ k) s a_k := fun k s a_k ↦ by
    have hfun : (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) = fun θ' ↦
        Real.log ((softmaxLocalPolicy fS (fun _ ↦ θ') k s a_k).toReal) := by ext θ'; rw [hπParam]
    rw [localScoreGrad_def, hfun, gradient_log_softmaxLocalPolicy_eq fS gS k (θ k) s (hf_sum k s)
      a_k, hierarchicalGradLogVec_def]; simp only [softmaxLocalPolicy_def, fS, gS]
  have hg_bdd : ∀ k s a_k, ‖localScoreGrad πParam θ k s a_k‖ ≤
      2 * G_max * ∑ r' ∈ Finset.range (r_max + 1), α r' := fun k s a_k ↦ by
    rw [hgrad k s a_k, hierarchicalGradLogVec_def]
    have hgS : ∀ b : A k, ‖∑ r' ∈ Finset.range (r_max + 1), α r' • g_comp k r' (θ k) s b‖ ≤
        G_max * ∑ r' ∈ Finset.range (r_max + 1), α r' := fun b ↦
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun r' ↦ α r' * G_max) fun r' _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hα r')]
        exact mul_le_mul_of_nonneg_left (hnorm k r' (θ k) s b) (hα r')).trans_eq
          (by rw [← Finset.sum_mul, mul_comm]))
    set p := ProbabilityTheory.gibbsPMF 1 (fun b ↦ fS k (θ k) s b)
    calc ‖_ - ∑ a' : A k, (p a').toReal • _‖ ≤ ‖_‖ + ‖∑ a' : A k, (p a').toReal • _‖ :=
          norm_sub_le _ _
      _ ≤ G_max * ∑ r' ∈ Finset.range (r_max + 1), α r' + ∑ a' : A k, (p a').toReal *
            (G_max * ∑ r' ∈ Finset.range (r_max + 1), α r') :=
          add_le_add (hgS a_k) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a' _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hgS a') ENNReal.toReal_nonneg))
      _ = 2 * G_max * ∑ r' ∈ Finset.range (r_max + 1), α r' := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]; ring
  exact localized_bias_le_full_bias G P r_rew hγ₀ hγ₁ π_star μ ν rad μ_ref ν_ref activeCoords
    πParam θ w_star w'_star hκ' hr hQ hV hg_bdd
    (fun k s a_k ↦ by
      rw [hgrad k s a_k]
      exact hierarchicalSoftmax_outside_gradLog_norm_le r_max rad α hα activeCoords f_comp g_comp
        hzero_in hnorm k (θ k) s a_k)
    hw_star_norm hw'_star_norm hopt hopt' hcov hε_bias

end Proposition20

/-! ### Proposition 20 Missing-Log Erratum Counterexample -/

section Prop20Counterexample

private lemma sum_fin2_fun (g : (Fin 2 → Fin 2) → ℝ) : (∑ a : Fin 2 → Fin 2, g a) =
    g (fun _ ↦ 0) + g (fun i ↦ if i = 0 then 0 else 1) + g (fun i ↦ if i = 0 then 1 else 0) +
      g (fun _ ↦ 1) := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 := ⟨fun a ↦ (a 0, a 1), fun p i ↦ if i = 0 then p.1
    else p.2, fun a ↦ funext fun i ↦ by fin_cases i <;> rfl, fun _ ↦ Prod.ext rfl rfl⟩
  rw [Fintype.sum_equiv e g (fun p ↦ g (e.symm p)) fun a ↦ congrArg g
    (e.symm_apply_apply a).symm, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]; simp [e]; ring

/-- **Proposition 20 missing-$\log$ erratum counterexample**:
refutes the un-logged gradient version at `K = Fin 2`, `rad = 0`, `γ = 0`, `W = B = κ' = 1`,
`ω_r = Real.exp (-10)`, `ε_bias = 0`. -/
theorem prop20_missing_log_counterexample :
    ∃ (P : ∀ _ : Fin 2, GlobalState (fun _ : Fin 2 ↦ Unit) → GlobalAction (fun _ : Fin 2 ↦ Fin 2)
        → PMF Unit) (r_rew : ∀ _ : Fin 2, Unit → Fin 2 → ℝ) (hγ₀ : (0 : ℝ) ≤ 0) (hγ₁ : (0 : ℝ) < 1)
      (π_star : ∀ _ : Fin 2, GlobalState (fun _ : Fin 2 ↦ Unit) → PMF (Fin 2)) (μ μ_ref : PMF
        (GlobalState (fun _ : Fin 2 ↦ Unit))) (ν ν_ref : PMF (GlobalState (fun _ : Fin 2 ↦ Unit) ×
        GlobalAction (fun _ : Fin 2 ↦ Fin 2))) (s_ref : GlobalState (fun _ : Fin 2 ↦ Unit))
      (activeCoords : Fin 2 → Finset (Fin 2)) (πParam : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 2) →
        GlobalState (fun _ : Fin 2 ↦ Unit) → PMF (Fin 2))
      (θ w_star w'_star : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      let π := fun j ↦ πParam j (θ j)
      let A_tilde := localizedAdvantage (⊤ : SimpleGraph (Fin 2)) P r_rew hγ₀ hγ₁ π 0 μ_ref ν_ref
      let g_loc := localizedScoreGrad (⊤ : SimpleGraph (Fin 2)) activeCoords πParam 0 s_ref θ
      let d_t := stateActionVisitation P hγ₀ hγ₁ π ν
      let d_star := stateActionDist P hγ₀ hγ₁ π_star μ
      let A_loc := localAdvantage P r_rew hγ₀ hγ₁ π
      let g_full := localScoreGrad πParam θ
      (∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1) ∧
      (∀ k : Fin 2, restrictCoords (activeCoords k)ᶜ (θ k) = 0) ∧
      LocalPolicyAssm (⊤ : SimpleGraph (Fin 2)) πParam (fun k θ_k s a_k ↦ restrictCoords
        (activeCoords k) (gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) θ_k))
        (fun k θ_k ↦ restrictCoords (activeCoords k)ᶜ θ_k = 0) 0 ∧
      QExpDecayProp (⊤ : SimpleGraph (Fin 2)) P r_rew hγ₀ hγ₁ π 0 0 ∧
      VExpDecayProp (⊤ : SimpleGraph (Fin 2)) P r_rew hγ₀ hγ₁ π 0 0 ∧
      (∀ k s a_k, ‖g_full k s a_k‖ ≤ 1) ∧ (∀ k s a_k, ‖restrictCoords (activeCoords k)ᶜ
        (gradient (fun θ' ↦ (πParam k θ' s a_k).toReal) (θ k))‖ ≤ Real.exp (-10)) ∧
      (∀ k, ‖w_star k‖ ≤ 1) ∧ (∀ k, ‖w'_star k‖ ≤ 1) ∧
      (∀ (k : Fin 2) u, ‖u‖ ≤ 1 → localizedLoss A_tilde g_loc d_t k (w_star k) ≤
        localizedLoss A_tilde g_loc d_t k u) ∧
      (∀ (k : Fin 2) u, ‖u‖ ≤ 1 → fullAgentLoss A_loc g_full d_t k (w'_star k) ≤
        fullAgentLoss A_loc g_full d_t k u) ∧
      (∀ (k : Fin 2) u, localScoreCovQuad g_loc d_star k u ≤
        1 * localScoreCovQuad g_loc (fun sa ↦ (ν sa).toReal) k u) ∧
      (∀ k : Fin 2, fullAgentLoss A_loc g_full d_star k (w'_star k) ≤ 0) ∧
      (let e_r := prop20ErrorGap 0 1 1 (Real.exp (-10)) 0 0 0 0 0
       0 + e_r + 2 * (2 / (1 - 0) + 1 * 1) * Real.sqrt (2 * 1 * e_r / (1 - 0)) + 2 * 1 * e_r /
         (1 - 0) < localizedLoss A_tilde g_loc d_star 0 (w_star 0)) := by
  let S : Fin 2 → Type := fun _ ↦ Unit; let A : Fin 2 → Type := fun _ ↦ Fin 2
  let P : ∀ _ : Fin 2, GlobalState S → GlobalAction A → PMF Unit := fun _ _ _ ↦ PMF.pure ()
  let r_rew : ∀ _ : Fin 2, Unit → Fin 2 → ℝ := fun _ _ a_k ↦ if a_k = 1 then 1 else 0
  let π_star : ∀ _ : Fin 2, GlobalState S → PMF (Fin 2) := fun _ _ ↦ PMF.pure 1
  let μ : PMF (GlobalState S) := PMF.pure (fun _ ↦ ())
  let ν : PMF (GlobalState S × GlobalAction A) := PMF.pure (fun _ ↦ (), fun _ ↦ 1)
  let s_ref : GlobalState S := fun _ ↦ (); let activeCoords : Fin 2 → Finset (Fin 2) := fun _ ↦ {0}
  let f : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 2) → GlobalState S → Fin 2 → ℝ :=
    fun _ θ_k _ a_k ↦ if a_k = 1 then -10 + θ_k.ofLp 1 else 0
  let πParam : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 2) → GlobalState S → PMF (Fin 2) :=
    fun k θ_k s ↦ softmaxLocalPolicy f (fun _ ↦ θ_k) k s
  let θ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0; let w_star := θ
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let w'_star : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₁
  refine ⟨P, r_rew, le_rfl, zero_lt_one, π_star, μ, μ, ν, ν, s_ref, activeCoords, πParam, θ,
    w_star, w'_star, ?_⟩
  have hFin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have he₁_norm : ‖e₁‖ = 1 := by rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
  have he₁_zero : restrictCoords {0} e₁ = 0 := by ext i; fin_cases i <;> simp [e₁]
  have he₁_compl : restrictCoords ({0} : Finset (Fin 2))ᶜ e₁ = e₁ := by
    ext i; fin_cases i <;> simp [e₁]
  let g_f : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 2) → GlobalState S → Fin 2 →
      EuclideanSpace ℝ (Fin 2) := fun _ _ _ b ↦ if b = 1 then e₁ else 0
  have hf_grad : ∀ k s b, HasGradientAt (fun θ' ↦ f k θ' s b) (g_f k (θ k) s b) (θ k) := by
    intro k s b; rcases hFin2 b with rfl | rfl
    · simpa [f, g_f] using hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hasFDerivAt_const 0 _)
    · have hfn : (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ f k θ' s 1) = fun θ' ↦ -10 +
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁ θ' := by
        ext θ'; simp [f, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
          e₁]
      change HasGradientAt (fun θ' ↦ f k θ' s 1) (g_f k (θ k) s 1) (θ k)
      rw [hfn, hasGradientAt_iff_hasFDerivAt]; simpa [g_f] using
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁).hasFDerivAt.const_add (-10)
  let Z : ℝ := 1 + Real.exp (-10); let p₀ : ℝ := 1 / Z; let p₁ : ℝ := Real.exp (-10) / Z
  have hZ : 0 < Z := add_pos one_pos (Real.exp_pos _)
  have hp₀ : 0 < p₀ := div_pos one_pos hZ; have hp₁ : 0 < p₁ := div_pos (Real.exp_pos _) hZ
  have hps : p₀ + p₁ = 1 := by dsimp only [p₀, p₁, Z]; field_simp [hZ.ne']
  have hp₁_lt : p₁ < 1 := by linarith
  have hp₁_le : p₁ ≤ Real.exp (-10) :=
    div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-10)])
  have hpv : ∀ k s, (softmaxLocalPolicy f (fun _ ↦ θ k) k s 0).toReal = p₀ ∧
      (softmaxLocalPolicy f (fun _ ↦ θ k) k s 1).toReal = p₁ := fun k s ↦ by
    have hZeq : ∑ b : Fin 2, Real.exp (f k (θ k) s b) = Z := by
      rw [Fin.sum_univ_two]; simp [f, θ, Z]
    constructor <;> rw [softmaxLocalPolicy_toReal_apply, hZeq] <;> simp [f, θ, p₀, p₁]
  have hlg : ∀ k s a_k, localScoreGrad πParam θ k s a_k = (if a_k = 1 then 1 - p₁ else -p₁) • e₁ :=
    fun k s a_k ↦ by
      rw [localScoreGrad_def]
      have h := gradient_log_softmaxLocalPolicy_eq f g_f k (θ k) s (hf_grad k s) a_k
      change gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) (θ k) = _ at h
      rcases hFin2 a_k with rfl | rfl <;> rw [h, Fin.sum_univ_two, (hpv k s).1, (hpv k s).2] <;>
        simp [g_f]; module
  have hpg : ∀ k s a_k, gradient (fun θ' ↦ (πParam k θ' s a_k).toReal) (θ k) =
      (if a_k = 1 then p₁ * (1 - p₁) else -(p₀ * p₁)) • e₁ := fun k s a_k ↦ by
    have h := gradient_softmaxLocalPolicy_toReal_eq f g_f k (θ k) s (hf_grad k s) a_k
    change gradient (fun θ' ↦ (πParam k θ' s a_k).toReal) (θ k) = _ at h
    rcases hFin2 a_k with rfl | rfl <;> rw [h, Fin.sum_univ_two, (hpv k s).1, (hpv k s).2]
    · simp [g_f, smul_smul]
    · simp only [g_f, ↓reduceIte, Fin.reduceEq, smul_zero, zero_add]
      rw [smul_sub, smul_smul, ← sub_smul]; congr 1; ring
  have hlp : LocalPolicyAssm (⊤ : SimpleGraph (Fin 2)) πParam (fun k θ_k s a_k ↦
      restrictCoords (activeCoords k) (gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal))
        θ_k)) (fun k θ_k ↦ restrictCoords (activeCoords k)ᶜ θ_k = 0) 0 := by
    rw [localPolicyAssm_def]; refine ⟨fun _ _ _ s s' _ ↦ ?_, fun _ _ _ s s' _ _ ↦ ?_⟩ <;>
      rw [show s = s' from funext fun _ ↦ rfl]
  have hls0 : ∀ k s a_k, localizedScoreGrad (⊤ : SimpleGraph (Fin 2)) activeCoords πParam 0 s_ref
      θ k s a_k = 0 := fun k s a_k ↦ by
    rw [localizedScoreGrad_eq_truncLocalScoreGrad _ _ _ _ _ _ hlp (by simp [θ]),
      truncLocalScoreGrad_def, hlg k s a_k, restrictCoords_smul]; simp [activeCoords, he₁_zero]
  have hQ : ∀ (π : ∀ j, GlobalState S → PMF (Fin 2)) k s a, localQ P r_rew le_rfl zero_lt_one π
      k s a = r_rew k (s k) (a k) := fun _ _ _ _ ↦ by rw [localQ_eq_add_sum, zero_mul, add_zero]
  have hV : ∀ k s, localValue P r_rew le_rfl zero_lt_one (fun j ↦ πParam j (θ j)) k s = p₁ :=
    fun k s ↦ by
      rw [localValue_eq_sum_localQ]; simp_rw [hQ, globalPolicy_toReal_apply, Fin.prod_univ_two]
      have hv0 := hpv 0 s; have hv1 := hpv 1 s; rw [sum_fin2_fun]
      fin_cases k <;> simp [r_rew, πParam, hv0.1, hv0.2, hv1.1, hv1.2] <;> nlinarith [hps]
  have hAt : ∀ k s a, localizedAdvantage (⊤ : SimpleGraph (Fin 2)) P r_rew le_rfl zero_lt_one
      (fun j ↦ πParam j (θ j)) 0 μ ν k s a = (if a k = 1 then 1 else 0) - p₁ := fun k s a ↦ by
    rw [localizedAdvantage_def, localizedQ_def, localizedValue_def]
    have hsp : ∀ sa' : GlobalState S × GlobalAction A, localQ P r_rew le_rfl zero_lt_one
        (fun j ↦ πParam j (θ j)) k (ProbabilityTheory.spliceConfig (ball (⊤ : SimpleGraph (Fin 2))
          k 0) s sa'.1) (ProbabilityTheory.spliceConfig (ball (⊤ : SimpleGraph (Fin 2)) k 0) a
          sa'.2) = if a k = 1 then 1 else 0 := fun sa' ↦ by
      simp_rw [hQ, ProbabilityTheory.spliceConfig_of_mem (self_mem_ball _ k 0)]; rfl
    simp_rw [hsp, hV, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hdt : ∀ sa, stateActionVisitation P le_rfl zero_lt_one (fun j ↦ πParam j (θ j)) ν sa =
      (ν sa).toReal := fun _ ↦ by rw [stateActionVisitation_def]; ring
  have hds : ∀ sa, stateActionDist P le_rfl zero_lt_one π_star μ sa = (ν sa).toReal :=
    fun ⟨s, a⟩ ↦ by
    have hfl := ProbabilityTheory.stateOccupancy_flow_eq (globalTrans P) le_rfl zero_lt_one
      (fun s' ↦ (μ s').toReal) (globalPolicy π_star) s
    rw [zero_mul, sub_zero] at hfl; rw [stateActionDist_apply, stateVisitation_def, hfl, sub_zero,
      one_mul, globalPolicy_toReal_apply]; have hs1 : s = fun _ ↦ () := funext fun _ ↦ rfl
    rw [show (μ s).toReal = 1 by simp [μ, hs1], one_mul]; by_cases ha : a = fun _ ↦ 1
    · subst ha; simp [π_star, ν, hs1]
    · obtain ⟨i, hi⟩ : ∃ i : Fin 2, a i ≠ 1 := by by_contra h; push Not at h; exact ha (funext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [π_star, hi])]
      simp [ν, show (s, a) ≠ (fun _ ↦ (), fun _ ↦ 1) from fun h ↦ ha (congrArg Prod.snd h)]
  have hfull : ∀ k, fullAgentLoss (localAdvantage P r_rew le_rfl zero_lt_one (fun j ↦ πParam j
      (θ j))) (localScoreGrad πParam θ) (fun sa ↦ (ν sa).toReal) k (w'_star k) = 0 := fun k ↦ by
    rw [fullAgentLoss_def]; refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hsa : (s, a) = (fun _ ↦ (), fun _ ↦ 1)
    · have hak : a k = 1 := congrFun (congrArg Prod.snd hsa) k
      rw [localAdvantage_def, hQ, hV, hlg k s (a k), hak]; simp only [r_rew, ↓reduceIte]
      rw [show inner ℝ ((1 - p₁) • e₁) (w'_star k) = 1 - p₁ by rw [real_inner_smul_left, show
        inner ℝ e₁ (w'_star k) = ‖e₁‖ ^ 2 from real_inner_self_eq_norm_sq e₁, he₁_norm]; ring,
        sub_self, zero_pow two_ne_zero, mul_zero]
    · simp [ν, hsa]
  refine ⟨fun k _ a_k ↦ by fin_cases a_k <;> norm_num [r_rew], fun k ↦ by simp [θ], hlp,
    by rw [qExpDecayProp_def]; intro k rad s s' a a' _ ha; rw [hQ, hQ, ha k (self_mem_ball _ k rad)]
       simp, by rw [vExpDecayProp_def]; intro k _ s s' _; rw [hV, hV]; simp, ?_, ?_,
    fun k ↦ by simp [w_star, θ], fun k ↦ by simp [w'_star, he₁_norm],
    fun k u _ ↦ by simp only [localizedLoss_def, hls0, inner_zero_left]; exact le_rfl,
    fun k u _ ↦ by
      rw [show stateActionVisitation P le_rfl zero_lt_one (fun j ↦ πParam j (θ j)) ν =
        fun sa ↦ (ν sa).toReal from funext hdt, hfull k, fullAgentLoss_def]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _),
    fun k u ↦ by simp only [localScoreCovQuad_def, hls0, inner_zero_left]; simp,
    fun k ↦ by rw [show stateActionDist P le_rfl zero_lt_one π_star μ =
      fun sa ↦ (ν sa).toReal from funext hds, hfull k], ?_⟩
  · intro k s a_k; rw [hlg, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs]
    rcases hFin2 a_k with rfl | rfl <;> simp only [Fin.reduceEq, ↓reduceIte]
    · rw [abs_neg, abs_of_pos hp₁]; linarith
    · rw [abs_of_pos (sub_pos.mpr hp₁_lt)]; linarith
  · intro k s a_k; rw [hpg, restrictCoords_smul, he₁_compl, norm_smul, he₁_norm, mul_one,
      Real.norm_eq_abs]; rcases hFin2 a_k with rfl | rfl <;> simp only [Fin.reduceEq, ↓reduceIte]
    · rw [abs_neg, abs_of_pos (mul_pos hp₀ hp₁)]; nlinarith
    · rw [abs_of_pos (mul_pos hp₁ (sub_pos.mpr hp₁_lt))]; nlinarith
  · have hsing : ∀ s (a : GlobalAction A), (ν (s, a)).toReal * ((if a 0 = 1 then 1 else 0) - p₁) ^ 2
        = if a = (fun _ ↦ 1) then (1 - p₁) ^ 2 else 0 := fun s a ↦ by
      have hs1 : s = fun _ ↦ () := funext fun _ ↦ rfl
      by_cases ha : a = fun _ ↦ 1
      · simp [ν, hs1, ha]
      · simp [ν, hs1, ha]
    have hsu : (Finset.univ : Finset (GlobalState S)) = {fun _ ↦ ()} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact funext fun _ ↦ rfl
    have hloss : localizedLoss (localizedAdvantage (⊤ : SimpleGraph (Fin 2)) P r_rew le_rfl
          zero_lt_one (fun j ↦ πParam j (θ j)) 0 μ ν) (localizedScoreGrad
          (⊤ : SimpleGraph (Fin 2)) activeCoords πParam 0 s_ref θ)
        (stateActionDist P le_rfl zero_lt_one π_star μ) 0 (w_star 0) = (1 - p₁) ^ 2 := by
      rw [localizedLoss_def]; simp_rw [hls0, inner_zero_left, sub_zero, hds, hAt, hsing, hsu,
        Finset.sum_singleton, Finset.sum_ite_eq']; simp
    have hexp10 : (1024 : ℝ) < Real.exp 10 := by
      have hp := pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] :
        (2 : ℝ) < Real.exp 1) zero_le_two (by norm_num : 10 ≠ 0)
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hp
      linarith [show (2 : ℝ) ^ 10 = 1024 by norm_num]
    have hexp_neg10 : Real.exp (-10) < 1 / 1024 := by
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]; exact hexp10
    have hsqrt_lt : Real.sqrt (12 * Real.exp (-10)) < 1 / 8 := by
      rw [Real.sqrt_lt' (by norm_num)]; nlinarith
    have hp₀_gt : (1024 : ℝ) / 1025 < 1 - p₁ := by
      rw [show 1 - p₁ = 1 / (1 + Real.exp (-10)) by dsimp only [p₁, Z]; field_simp [hZ.ne']; ring]
      exact (div_lt_div_iff₀ (by norm_num) hZ).mpr (by dsimp only [Z]; linarith)
    rw [hloss, show prop20ErrorGap 0 1 1 (Real.exp (-10)) 0 0 0 0 0 = 6 * Real.exp (-10) by
      rw [prop20ErrorGap_def]; ring]
    calc 0 + 6 * Real.exp (-10) + 2 * (2 / (1 - 0) + 1 * 1) * Real.sqrt (2 * 1 * (6 *
          Real.exp (-10)) / (1 - 0)) + 2 * 1 * (6 * Real.exp (-10)) / (1 - 0)
        = 18 * Real.exp (-10) + 6 * Real.sqrt (12 * Real.exp (-10)) := by ring_nf
      _ < (1024 / 1025 : ℝ) ^ 2 := by nlinarith
      _ < (1 - p₁) ^ 2 := pow_lt_pow_left₀ hp₀_gt (by norm_num) two_ne_zero

end Prop20Counterexample

end Papers.arxiv_2109_11692
