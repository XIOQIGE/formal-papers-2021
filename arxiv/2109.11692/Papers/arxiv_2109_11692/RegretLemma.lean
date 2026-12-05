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

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Decision.OnlineRegret.Hedge
public import Papers.arxiv_2109_11692.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Performance Difference, Smooth Score Geometry, and Modified NPG Regret Lemma

Formalizes the foundational regret analysis of Section 3, Section 4, and Appendix E.1 (`Lemma 18`)
of Alfano and Rebeschini (2021), *Dimension-Free Rates for Natural Policy Gradient in Multi-Agent
Reinforcement Learning* (`arXiv:2109.11692v1`), proved under standard Lean axioms:

- **Visitation Normalization and Performance Difference Lemma** (`stateVisitation_nonneg`,
  `sum_stateVisitation_eq_one`, `stateActionDist`, `stateActionDist_nonneg`,
  `sum_stateActionDist_eq_one`, `expectedGlobalValue_sub_eq_advantage`): expresses
  $(1 - \gamma)(V^{\pi^\star}(\mu) - V^\pi(\mu))$ as the expected global advantage
  $\mathbb{E}_{(s, a) \sim d^\star}[A^\pi(s, a)]$.
- **Finite-Action KL Divergence and Uniform Initialization** (`discreteKLDiv_pmf_eq_toReal_klDiv`,
  `discreteKLDiv_sub_discreteKLDiv_eq`, `sum_discreteKLDiv_sub_le`, `maxActionCard`,
  `globalPolicy_uniformPMF`, `discreteKLDiv_uniform_le_log_card`): connects
  `InformationTheory.discreteKLDiv` to `InformationTheory.klDiv`, telescopes consecutive NPG
  updates, and bounds the KL divergence from `ProbabilityTheory.uniformPMF` by
  $\log |\mathcal{A}| \le K \log \max_{k \in \mathcal{K}} |\mathcal{A}_k|$.
- **Hilbert-Space $\delta$-Smoothness and Separable Product Smoothness**
  (`hasLipschitzGrad_of_differentiable_lipschitzGradient`,
  `hasLipschitzGrad_ge_add_inner_sub_half_norm_sq`, `gradient_sum_of_local`,
  `hasLipschitzGrad_sum_of_local`, `localScoreGrad`, `gradient_log_globalPolicy_ofLp_eq`,
  `hasLipschitzGrad_log_globalPolicy_of_local`, `log_globalPolicy_decentralizedNPGStep_ge`): proves
  the quadratic lower bound for `TauCeti.HasLipschitzGrad`, preservation of the smoothness constant
  $\delta$ across $\ell^2$ products of agent parameter spaces, and the one-step log-policy lower
  bound along `decentralizedNPGStep`.
- **Modified NPG Regret Lemma** (`npgErrTerm`, `npg_regret_lemma_of_pos`, `npg_regret_lemma`,
  `npg_regret_lemma_card_globalAction`): proves Appendix E.1 `Lemma 18` from genuine
  `TauCeti.HasLipschitzGrad` of $\theta \mapsto \log \pi_\theta(a \mid s)$ and
  `decentralizedNPGStep` iterates.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`):
- Section 3 and Section 4:
  `stateActionDist`, `ProbabilityTheory.uniformPMF`, `InformationTheory.discreteKLDiv`,
  `maxActionCard`, `log_globalPolicy_decentralizedNPGStep_ge`.
- Appendix E.1 (`\label{app:main}`, `Lemma 18`):
  `expectedGlobalValue_sub_eq_advantage`, `discreteKLDiv_uniform_le_log_card`, `npgErrTerm`,
  `npg_regret_lemma_of_pos`, `npg_regret_lemma`, `npg_regret_lemma_card_globalAction`.

## Formalization Notes

In `Section 3` (`\eqref{eq:npg_update2}`, `\eqref{eq:agar}`, `\eqref{eq:gua}`, line 339) and
`Theorem 9` (`\label{thm:main}`, line 415), the unscaled step size
$\eta = \sqrt{2 \log |\mathcal{A}| / (\delta K W^2 T)}$ substituted into `\eqref{eq:npg_update2}` /
Algorithm 1's update $\theta^{(t+1)}_k = \theta^{(t)}_k + \frac{\eta}{1 - \gamma} w^{(t)}_k$
produces an effective step $\eta / (1 - \gamma)$ rather than $\eta$ (compare Appendix E.1 lines
749–750, which treat $\eta$ itself as the parameter displacement
$\theta^{(t+1)} - \theta^{(t)} = \eta w^{(t)}$). Scaling $\eta$ by $(1 - \gamma)$ restores both
Section 3 and `Lemma 18` (`npg_regret_lemma`, `npg_regret_lemma_card_globalAction`); see
`CentralizedNPG.lean`, `DecentralizedConvergence.lean`, `ConvergenceErratum.lean`, and
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Visitation Normalization and Performance Difference Lemma -/

section PerformanceDifference

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)]
variable {A : K → Type*} [∀ k, Fintype (A k)]

/-- Discounted state visitation weights are pointwise nonnegative. -/
lemma stateVisitation_nonneg (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (ρ : PMF (GlobalState S))
    (s : GlobalState S) :
    0 ≤ stateVisitation P hγ₀ hγ₁ π ρ s := by
  rw [stateVisitation_def]
  exact mul_nonneg (sub_nonneg.mpr hγ₁.le)
    (ProbabilityTheory.stateOccupancy_nonneg (globalTrans P) hγ₀ hγ₁
      (fun _ ↦ ENNReal.toReal_nonneg) (globalPolicy π) s)

/-- Discounted state visitation weights sum to $1$ over the global state space. -/
lemma sum_stateVisitation_eq_one (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (ρ : PMF (GlobalState S)) :
    ∑ s : GlobalState S, stateVisitation P hγ₀ hγ₁ π ρ s = 1 := by
  set occ := ProbabilityTheory.stateOccupancy (globalTrans P) hγ₀ hγ₁
    (fun s' ↦ (ρ s').toReal) (globalPolicy π)
  have hsum_flow : ∑ s' : GlobalState S,
      (occ s' - γ * ∑ s : GlobalState S, ∑ a : GlobalAction A,
        occ s * (globalPolicy π s a).toReal * (globalTrans P s a s').toReal) =
      ∑ s' : GlobalState S, (ρ s').toReal :=
    Finset.sum_congr rfl fun s' _ ↦
      ProbabilityTheory.stateOccupancy_flow_eq (globalTrans P) hγ₀ hγ₁
        (fun s ↦ (ρ s).toReal) (globalPolicy π) s'
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, PMF.sum_toReal_eq_one] at hsum_flow
  have htriple : ∑ s' : GlobalState S, ∑ s : GlobalState S, ∑ a : GlobalAction A,
      occ s * (globalPolicy π s a).toReal * (globalTrans P s a s').toReal =
      ∑ s : GlobalState S, occ s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  rw [htriple] at hsum_flow
  calc
    ∑ s : GlobalState S, stateVisitation P hγ₀ hγ₁ π ρ s
      = (1 - γ) * ∑ s : GlobalState S, occ s := by
        simp_rw [stateVisitation_def, ← Finset.mul_sum]; rfl
    _ = ∑ s : GlobalState S, occ s - γ * ∑ s : GlobalState S, occ s := by ring
    _ = 1 := hsum_flow

/-- Discounted state-action occupancy distribution $d^\pi_\rho(s, a) = d^\pi_\rho(s)\,\pi(a \mid s)$
induced by `stateVisitation` and factored policy `globalPolicy` (denoted $d^\star$ when
$\pi = \pi^\star$ and $\rho = \mu$ in Sections 3–4). -/
def stateActionDist (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (ρ : PMF (GlobalState S))
    (sa : GlobalState S × GlobalAction A) : ℝ :=
  stateVisitation P hγ₀ hγ₁ π ρ sa.1 * (globalPolicy π sa.1 sa.2).toReal

/-- Pointwise evaluation of `stateActionDist`. -/
@[simp, grind =]
lemma stateActionDist_apply (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (ρ : PMF (GlobalState S))
    (sa : GlobalState S × GlobalAction A) :
    stateActionDist P hγ₀ hγ₁ π ρ sa =
      stateVisitation P hγ₀ hγ₁ π ρ sa.1 * (globalPolicy π sa.1 sa.2).toReal := by
  rfl

/-- State-action visitation weights `stateActionDist` are pointwise nonnegative. -/
lemma stateActionDist_nonneg (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (ρ : PMF (GlobalState S))
    (sa : GlobalState S × GlobalAction A) :
    0 ≤ stateActionDist P hγ₀ hγ₁ π ρ sa :=
  mul_nonneg (stateVisitation_nonneg P hγ₀ hγ₁ π ρ sa.1) ENNReal.toReal_nonneg

/-- State-action visitation weights `stateActionDist` sum to $1$. -/
lemma sum_stateActionDist_eq_one (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (ρ : PMF (GlobalState S)) :
    ∑ s : GlobalState S, ∑ a : GlobalAction A,
      stateActionDist P hγ₀ hγ₁ π ρ (s, a) = 1 := by
  simp only [stateActionDist_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  exact sum_stateVisitation_eq_one P hγ₀ hγ₁ π ρ

/-- Performance difference lemma for factored multi-agent policies:
$(1 - \gamma)(V^{\pi^\star}(\mu) - V^\pi(\mu)) =
\sum_{s, a} d^{\pi^\star}_\mu(s)\,\pi^\star(a \mid s)\,A^\pi(s, a)$. -/
theorem expectedGlobalValue_sub_eq_advantage
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star π : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S)) :
    (1 - γ) * (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
      expectedGlobalValue P r hγ₀ hγ₁ π μ) =
      ∑ s : GlobalState S, ∑ a : GlobalAction A,
        stateVisitation P hγ₀ hγ₁ π_star μ s * (globalPolicy π_star s a).toReal *
          globalAdvantage P r hγ₀ hγ₁ π s a := by
  set occ_star := ProbabilityTheory.stateOccupancy (globalTrans P) hγ₀ hγ₁
    (fun s ↦ (μ s).toReal) (globalPolicy π_star)
  have hagent : ∀ k : K,
      ∑ s : GlobalState S, (μ s).toReal *
        (localValue P r hγ₀ hγ₁ π_star k s - localValue P r hγ₀ hγ₁ π k s) =
      ∑ s : GlobalState S, ∑ a : GlobalAction A,
        occ_star s * (globalPolicy π_star s a).toReal * localAdvantage P r hγ₀ hγ₁ π k s a := by
    intro k
    have hv_star := ProbabilityTheory.sum_policyOccupancyFlow_mul_reward
      (globalTrans P) (fun s' a' ↦ r k (s' k) (a' k)) hγ₀ hγ₁
      (fun s ↦ (μ s).toReal) (globalPolicy π_star)
    set vπ := localValue P r hγ₀ hγ₁ π k
    have hv_pi : ∑ s' : GlobalState S, (μ s').toReal * vπ s' =
        ∑ s : GlobalState S, ∑ a : GlobalAction A,
          occ_star s * (globalPolicy π_star s a).toReal *
            (vπ s - γ * ∑ s' : GlobalState S, (globalTrans P s a s').toReal * vπ s') := by
      have hflow : ∀ s', (μ s').toReal * vπ s' =
          (occ_star s' - γ * ∑ s : GlobalState S, ∑ a : GlobalAction A,
            occ_star s * (globalPolicy π_star s a).toReal *
              (globalTrans P s a s').toReal) * vπ s' := fun s' ↦ by
        rw [ProbabilityTheory.stateOccupancy_flow_eq (globalTrans P) hγ₀ hγ₁
          (fun s ↦ (μ s).toReal) (globalPolicy π_star) s']
      simp_rw [hflow, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ s' : GlobalState S, occ_star s' * vπ s' =
          ∑ s : GlobalState S, ∑ a : GlobalAction A,
            occ_star s * (globalPolicy π_star s a).toReal * vπ s :=
        Finset.sum_congr rfl fun s _ ↦ by
          have h1s : ∑ a : GlobalAction A,
              occ_star s * (globalPolicy π_star s a).toReal * vπ s =
              occ_star s * (∑ a : GlobalAction A, (globalPolicy π_star s a).toReal) * vπ s := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [h1s, PMF.sum_toReal_eq_one, mul_one]
      have h2 : ∑ s' : GlobalState S,
          (γ * ∑ s : GlobalState S, ∑ a : GlobalAction A,
            occ_star s * (globalPolicy π_star s a).toReal *
              (globalTrans P s a s').toReal) * vπ s' =
          ∑ s : GlobalState S, ∑ a : GlobalAction A,
            occ_star s * (globalPolicy π_star s a).toReal *
              (γ * ∑ s' : GlobalState S, (globalTrans P s a s').toReal * vπ s') := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        exact Finset.sum_congr rfl fun s' _ ↦ by ring
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hdiff_mu : ∑ s : GlobalState S, (μ s).toReal *
        (localValue P r hγ₀ hγ₁ π_star k s - vπ s) =
        ∑ s : GlobalState S, (μ s).toReal * localValue P r hγ₀ hγ₁ π_star k s -
          ∑ s : GlobalState S, (μ s).toReal * vπ s := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hdiff_mu]
    simp_rw [localValue_apply]
    rw [← hv_star, hv_pi, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ProbabilityTheory.policyOccupancyFlow_apply, localAdvantage_def, localQ_def,
      ProbabilityTheory.bellmanActionVal_def]
    ring
  have hval : expectedGlobalValue P r hγ₀ hγ₁ π_star μ - expectedGlobalValue P r hγ₀ hγ₁ π μ =
      (1 / (Fintype.card K : ℝ)) * ∑ k : K,
        ∑ s : GlobalState S, (μ s).toReal *
          (localValue P r hγ₀ hγ₁ π_star k s - localValue P r hγ₀ hγ₁ π k s) := by
    simp_rw [expectedGlobalValue_def, globalValue_def, ← Finset.sum_sub_distrib, ← mul_sub,
      ← mul_assoc, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hval, ← mul_assoc]
  simp_rw [hagent, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [stateVisitation_def, globalAdvantage_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end PerformanceDifference

/-! ### Finite-Action KL Divergence, Telescoping, and Uniform Initialization -/

section ActionKLAndTelescoping

/-- Every element receives nonzero mass under `ProbabilityTheory.uniformPMF`. -/
lemma uniformPMF_ne_zero {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    ProbabilityTheory.uniformPMF α a ≠ 0 := by
  rw [ProbabilityTheory.uniformPMF_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Nonnegativity of `InformationTheory.discreteKLDiv` for PMFs when `q` has full support. -/
lemma discreteKLDiv_pmf_nonneg {α : Type*} [Fintype α] (p q : PMF α) (hq : ∀ a, q a ≠ 0) :
    0 ≤ InformationTheory.discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal) :=
  InformationTheory.discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one p) (PMF.sum_toReal_eq_one q)
    fun a hqa ↦ absurd hqa (ENNReal.toReal_pos (hq a) (q.apply_ne_top a)).ne'

/-- Agreement between `InformationTheory.discreteKLDiv` and
`(InformationTheory.klDiv p.toMeasure q.toMeasure).toReal` when `q` has full support on a
discrete measurable finite space. -/
theorem discreteKLDiv_pmf_eq_toReal_klDiv {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) (hq : ∀ a, q a ≠ 0) :
    InformationTheory.discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal) =
      (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal := by
  have hac : p.toMeasure ≪ q.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ ?_
    have hs : s = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro a ha
      have hle := measure_mono (μ := q.toMeasure) (Set.singleton_subset_iff.mpr ha)
      rw [hqs, nonpos_iff_eq_zero,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)] at hle
      exact hq a hle
    simp [hs]
  rw [InformationTheory.toReal_klDiv_eq_integral_klFun hac,
    MeasureTheory.integral_fintype Integrable.of_finite]
  have hrn : ∀ a : α,
      (p.toMeasure.rnDeriv q.toMeasure a).toReal = (p a).toReal / (q a).toReal := fun a ↦ by
    have hset := Measure.setLIntegral_rnDeriv hac {a}
    rw [MeasureTheory.lintegral_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)] at hset
    have hreal := congrArg ENNReal.toReal hset
    rw [ENNReal.toReal_mul] at hreal
    exact eq_div_of_mul_eq (ENNReal.toReal_pos (hq a) (q.apply_ne_top a)).ne' hreal
  have hsum : ∑ a : α,
      (q.toMeasure.real {a}) • InformationTheory.klFun (p.toMeasure.rnDeriv q.toMeasure a).toReal =
      ∑ a : α, (q a).toReal * InformationTheory.klFun ((p a).toReal / (q a).toReal) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
        smul_eq_mul, hrn a]
  rw [hsum]
  have hterm : ∀ a : α,
      (q a).toReal * InformationTheory.klFun ((p a).toReal / (q a).toReal) =
        (p a).toReal * Real.log ((p a).toReal / (q a).toReal) +
          ((q a).toReal - (p a).toReal) := fun a ↦ by
    have hq_pos : 0 < (q a).toReal := ENNReal.toReal_pos (hq a) (q.apply_ne_top a)
    rw [InformationTheory.klFun_apply]
    field_simp [hq_pos.ne']
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one,
    sub_self, add_zero, InformationTheory.discreteKLDiv_eq_sum]

/-- One-step KL divergence difference identity:
$D_{\mathrm{KL}}(p \,\|\, q) - D_{\mathrm{KL}}(p \,\|\, q') =
\sum_a p(a) \log \frac{q'(a)}{q(a)}$. -/
lemma discreteKLDiv_sub_discreteKLDiv_eq {α : Type*} [Fintype α]
    (p q q' : PMF α) (hq : ∀ a, q a ≠ 0) (hq' : ∀ a, q' a ≠ 0) :
    InformationTheory.discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal) -
      InformationTheory.discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q' a).toReal) =
      ∑ a : α, (p a).toReal * Real.log ((q' a).toReal / (q a).toReal) := by
  rw [InformationTheory.discreteKLDiv_eq_sum, InformationTheory.discreteKLDiv_eq_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hp : p a = 0
  · simp [hp]
  · have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hp (p.apply_ne_top a)
    have hq_pos : 0 < (q a).toReal := ENNReal.toReal_pos (hq a) (q.apply_ne_top a)
    have hq'_pos : 0 < (q' a).toReal := ENNReal.toReal_pos (hq' a) (q'.apply_ne_top a)
    rw [← mul_sub, Real.log_div hp_pos.ne' hq_pos.ne', Real.log_div hp_pos.ne' hq'_pos.ne',
      Real.log_div hq'_pos.ne' hq_pos.ne']
    ring

/-- Telescoping bound on consecutive KL divergence differences over $T$ iterations. -/
lemma sum_discreteKLDiv_sub_le {α : Type*} [Fintype α]
    (p : PMF α) (q_seq : ℕ → PMF α) (T : ℕ) (hq : ∀ t ≤ T, ∀ a, q_seq t a ≠ 0) :
    ∑ t : Fin T,
        (InformationTheory.discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q_seq t.1 a).toReal) -
          InformationTheory.discreteKLDiv
            (fun a ↦ (p a).toReal) (fun a ↦ (q_seq (t.1 + 1) a).toReal)) ≤
      InformationTheory.discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q_seq 0 a).toReal) := by
  rw [Fin.sum_univ_eq_sum_range (fun t ↦
      InformationTheory.discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q_seq t a).toReal) -
        InformationTheory.discreteKLDiv
          (fun a ↦ (p a).toReal) (fun a ↦ (q_seq (t + 1) a).toReal)),
    Finset.sum_range_sub' (fun t ↦
      InformationTheory.discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q_seq t a).toReal)) T]
  linarith [discreteKLDiv_pmf_nonneg p (q_seq T) (hq T le_rfl)]

/-- Maximum local action-space cardinality $\max_{k \in \mathcal{K}} |\mathcal{A}_k|$. -/
def maxActionCard {K : Type*} [Fintype K] [Nonempty K]
    (A : K → Type*) [∀ k, Fintype (A k)] : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ Fintype.card (A k))

/-- Definitional unfolding of `maxActionCard`. -/
lemma maxActionCard_def {K : Type*} [Fintype K] [Nonempty K]
    (A : K → Type*) [∀ k, Fintype (A k)] :
    maxActionCard A =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ Fintype.card (A k)) := by rfl

/-- When every agent has a nonempty action space, `1 ≤ maxActionCard A`. -/
lemma one_le_maxActionCard {K : Type*} [Fintype K] [Nonempty K]
    (A : K → Type*) [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] :
    1 ≤ maxActionCard A := by
  rw [maxActionCard_def]
  obtain ⟨k₀⟩ := ‹Nonempty K›
  exact (Nat.succ_le_of_lt Fintype.card_pos).trans
    (Finset.le_sup' (fun k ↦ Fintype.card (A k)) (Finset.mem_univ k₀))

/-- Product of local uniform policies equals `ProbabilityTheory.uniformPMF (GlobalAction A)`. -/
lemma globalPolicy_uniformPMF {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (s : GlobalState S) :
    globalPolicy (fun k _ ↦ ProbabilityTheory.uniformPMF (A k)) s =
      ProbabilityTheory.uniformPMF (GlobalAction A) := by
  ext a
  simp only [globalPolicy_apply, ProbabilityTheory.uniformPMF_apply, Fintype.card_pi, Nat.cast_prod]
  exact (ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)).symm

/-- Single-type uniform KL bound $D_{\mathrm{KL}}(p \,\|\, \mathrm{Unif}(\alpha)) \le
\log |\alpha|$. -/
theorem discreteKLDiv_uniform_le_log_card_of_fintype {α : Type*} [Fintype α] [Nonempty α]
    (p : PMF α) :
    InformationTheory.discreteKLDiv (fun a ↦ (p a).toReal)
        (fun a ↦ (ProbabilityTheory.uniformPMF α a).toReal) ≤
      Real.log (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ a : α,
      (p a).toReal * Real.log ((p a).toReal / (ProbabilityTheory.uniformPMF α a).toReal) ≤
        (p a).toReal * Real.log (Fintype.card α : ℝ) := fun a ↦ by
    by_cases hp : p a = 0
    · simp [hp]
    · have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hp (p.apply_ne_top a)
      have hp_le_one : (p a).toReal ≤ 1 :=
        (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)).trans_eq
          (PMF.sum_toReal_eq_one p)
      have hunif : (ProbabilityTheory.uniformPMF α a).toReal = (Fintype.card α : ℝ)⁻¹ :=
        ProbabilityTheory.toReal_uniformPMF_apply a
      rw [hunif, div_inv_eq_mul, Real.log_mul hp_pos.ne' hcard_pos.ne']
      have hlog_nonpos : Real.log (p a).toReal ≤ 0 := Real.log_nonpos hp_pos.le hp_le_one
      nlinarith
  calc
    InformationTheory.discreteKLDiv (fun a ↦ (p a).toReal)
        (fun a ↦ (ProbabilityTheory.uniformPMF α a).toReal)
      ≤ ∑ a : α, (p a).toReal * Real.log (Fintype.card α : ℝ) := by
        rw [InformationTheory.discreteKLDiv_eq_sum]
        exact Finset.sum_le_sum fun a _ ↦ hterm a
    _ = Real.log (Fintype.card α : ℝ) := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Uniform policy initialization bound:
$D_{\mathrm{KL}}(p \,\|\, \mathrm{Unif}(\mathcal{A})) \le \log |\mathcal{A}| \le
K \log \max_{k \in \mathcal{K}} |\mathcal{A}_k|$. -/
theorem discreteKLDiv_uniform_le_log_card {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (p : PMF (GlobalAction A)) :
    InformationTheory.discreteKLDiv (fun a ↦ (p a).toReal)
          (fun a ↦ (ProbabilityTheory.uniformPMF (GlobalAction A) a).toReal) ≤
        Real.log (Fintype.card (GlobalAction A) : ℝ) ∧
      Real.log (Fintype.card (GlobalAction A) : ℝ) ≤
        (Fintype.card K : ℝ) * Real.log (maxActionCard A : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card (GlobalAction A) :=
    Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨discreteKLDiv_uniform_le_log_card_of_fintype p, ?_⟩
  have hprod_nat : Fintype.card (GlobalAction A) ≤ maxActionCard A ^ Fintype.card K := by
    rw [Fintype.card_pi, maxActionCard_def]
    calc
      ∏ k : K, Fintype.card (A k)
        ≤ ∏ _k : K, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Fintype.card (A j)) :=
          Finset.prod_le_prod fun k _ ↦
            Finset.le_sup' (fun j ↦ Fintype.card (A j)) (Finset.mem_univ k)
      _ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Fintype.card (A j)) ^
            Fintype.card K := by
          rw [Finset.prod_const, Finset.card_univ]
  have hprod_le : (Fintype.card (GlobalAction A) : ℝ) ≤
      (maxActionCard A : ℝ) ^ Fintype.card K := by exact_mod_cast hprod_nat
  calc
    Real.log (Fintype.card (GlobalAction A) : ℝ)
      ≤ Real.log ((maxActionCard A : ℝ) ^ Fintype.card K) :=
        Real.log_le_log hcard_pos hprod_le
    _ = (Fintype.card K : ℝ) * Real.log (maxActionCard A : ℝ) := Real.log_pow _ _

end ActionKLAndTelescoping

/-! ### Hilbert-Space Smoothness and Separable Multi-Agent Score Smoothness -/

section SmoothnessAndSeparableScore

/-- Converts differentiability plus gradient Lipschitz continuity on a real Hilbert space into
`TauCeti.HasLipschitzGrad δ f (gradient f)`. -/
lemma hasLipschitzGrad_of_differentiable_lipschitzGradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiff : Differentiable ℝ f)
    (hlip : ∀ θ θ' : E, ‖gradient f θ - gradient f θ'‖ ≤ δ * ‖θ - θ'‖) :
    TauCeti.HasLipschitzGrad δ f (gradient f) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hδ, fun x ↦ ?_, hlip⟩
  have hg := (hdiff x).hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at hg
  convert hg using 1
  ext v
  simp

/-- Quadratic lower bound for a `TauCeti.HasLipschitzGrad` function on a real inner product space:
$f(\theta') \ge f(\theta) + \langle g(\theta), \theta' - \theta \rangle -
\frac{\delta}{2} \|\theta' - \theta\|^2$. -/
theorem hasLipschitzGrad_ge_add_inner_sub_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} {δ : ℝ}
    (hf : TauCeti.HasLipschitzGrad δ f g) (θ θ' : E) :
    f θ' ≥ f θ + inner ℝ (g θ) (θ' - θ) - (δ / 2) * ‖θ' - θ‖ ^ 2 := by
  have habs := (abs_le.mp (hf.abs_sub_sub_inner_le θ θ')).1
  linarith

private lemma hasGradientAt_sum_of_local {K : Type*} [Fintype K] {d : ℕ}
    {g : K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ k, Differentiable ℝ (g k))
    (θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d))) :
    HasGradientAt (fun θ' : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
        ∑ j : K, g j (θ'.ofLp j))
      (WithLp.toLp 2 fun j : K ↦ gradient (g j) (θ.ofLp j)) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord : ∀ j : K,
      HasFDerivAt (fun θ' : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦ g j (θ'.ofLp j))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
            (gradient (g j) (θ.ofLp j))).comp
          (PiLp.proj 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) j)) θ := fun j ↦ by
    have hgj := ((hg j) (θ.ofLp j)).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hgj
    exact hgj.comp θ (PiLp.proj 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) j).hasFDerivAt
  have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j
  have hfn : (∑ j : K, fun θ' : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
      g j (θ'.ofLp j)) = fun θ' ↦ ∑ j : K, g j (θ'.ofLp j) := by
    ext θ'; simp
  have hclm :
      (∑ j : K, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (gradient (g j) (θ.ofLp j))).comp
        (PiLp.proj 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) j)) =
      InnerProductSpace.toDual ℝ (PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)))
        (WithLp.toLp 2 fun j : K ↦ gradient (g j) (θ.ofLp j)) := by
    ext v
    simp [PiLp.inner_apply]
  rwa [hfn, hclm] at hsum

/-- Coordinatewise gradient formula for a separable sum
$F(\theta) = \sum_{j \in \mathcal{K}} g_j(\theta_j)$ on the $\ell^2$ product space
`PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d))`. -/
lemma gradient_sum_of_local {K : Type*} [Fintype K] {d : ℕ}
    {g : K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ k, Differentiable ℝ (g k))
    (θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d))) (k : K) :
    (gradient (fun θ' : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
      ∑ j : K, g j (θ'.ofLp j)) θ).ofLp k =
      gradient (g k) (θ.ofLp k) := by
  rw [(hasGradientAt_sum_of_local hg θ).gradient]

/-- Separable sums $F(\theta) = \sum_{k \in \mathcal{K}} g_k(\theta_k)$ on the $\ell^2$ product
space `PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d))` preserve the per-agent smoothness constant
$\delta$ without incurring any dimension or agent-count factor. -/
theorem hasLipschitzGrad_sum_of_local {K : Type*} [Fintype K] {d : ℕ}
    {g : K → EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ k : K, TauCeti.HasLipschitzGrad δ (g k) (gradient (g k))) :
    TauCeti.HasLipschitzGrad δ
      (fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦ ∑ k : K, g k (θ.ofLp k))
      (gradient fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
        ∑ k : K, g k (θ.ofLp k)) := by
  have hdiff : ∀ k, Differentiable ℝ (g k) :=
    fun k θ_k ↦ ((hg k).hasFDerivAt θ_k).differentiableAt
  have hlip : ∀ k (u v : EuclideanSpace ℝ (Fin d)),
      ‖gradient (g k) u - gradient (g k) v‖ ≤ δ * ‖u - v‖ :=
    fun k ↦ (hg k).lipschitz
  refine hasLipschitzGrad_of_differentiable_lipschitzGradient hδ
    (fun θ ↦ (hasGradientAt_sum_of_local hdiff θ).differentiableAt) fun θ θ' ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _)),
    mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [PiLp.sub_apply, gradient_sum_of_local hdiff θ k, gradient_sum_of_local hdiff θ' k,
    ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hlip k (θ.ofLp k) (θ'.ofLp k)) 2

/-- Local score gradient $\nabla_{\theta_k} \log \pi_{\theta_k}(a_k \mid s)$ of agent $k$'s
parameterized policy with respect to $\theta_k \in \mathbb{R}^d$. -/
def localScoreGrad {K : Type*} {S : K → Type*} {A : K → Type*} {d : ℕ}
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ : K → EuclideanSpace ℝ (Fin d)) (k : K) (s : GlobalState S) (a_k : A k) :
    EuclideanSpace ℝ (Fin d) :=
  gradient (fun θ_k ↦ Real.log ((πParam k θ_k s a_k).toReal)) (θ k)

/-- Definitional unfolding of `localScoreGrad`. -/
lemma localScoreGrad_def {K : Type*} {S : K → Type*} {A : K → Type*} {d : ℕ}
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ : K → EuclideanSpace ℝ (Fin d)) (k : K) (s : GlobalState S) (a_k : A k) :
    localScoreGrad πParam θ k s a_k =
      gradient (fun θ_k ↦ Real.log ((πParam k θ_k s a_k).toReal)) (θ k) := by rfl

/-- Pointwise evaluation of `localScoreGrad`. -/
@[simp, grind =]
lemma localScoreGrad_apply {K : Type*} {S : K → Type*} {A : K → Type*} {d : ℕ}
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ : K → EuclideanSpace ℝ (Fin d)) (k : K) (s : GlobalState S) (a_k : A k) :
    localScoreGrad πParam θ k s a_k =
      gradient (fun θ_k ↦ Real.log ((πParam k θ_k s a_k).toReal)) (θ k) := by rfl

/-- When every local policy assigns nonzero mass to $(s, a_j)$, the log-likelihood of the
factored global policy decomposes additively over agents:
$\log \pi_\theta(a \mid s) = \sum_{j \in \mathcal{K}} \log \pi_{\theta_j}(a_j \mid s)$. -/
lemma log_globalPolicy_toReal_eq_sum {K : Type*} [Fintype K]
    {S : K → Type*} {A : K → Type*} [∀ k, Fintype (A k)] {Θ : K → Type*}
    (πParam : ∀ k, Θ k → GlobalState S → PMF (A k))
    (θ : ∀ k, Θ k) (s : GlobalState S) (a : GlobalAction A)
    (hpos : ∀ j : K, πParam j (θ j) s (a j) ≠ 0) :
    Real.log ((globalPolicy (fun j ↦ πParam j (θ j)) s a).toReal) =
      ∑ j : K, Real.log ((πParam j (θ j) s (a j)).toReal) := by
  rw [globalPolicy_toReal_apply]
  exact Real.log_prod fun j _ ↦
    (ENNReal.toReal_pos (hpos j) ((πParam j (θ j) s).apply_ne_top (a j))).ne'

/-- Every joint action receives nonzero probability under `globalPolicy` whenever each agent's
local policy assigns nonzero probability to its component action. -/
lemma globalPolicy_ne_zero_of_local {K : Type*} [Fintype K]
    {S : K → Type*} {A : K → Type*} [∀ k, Fintype (A k)]
    (π : ∀ k, GlobalState S → PMF (A k)) (s : GlobalState S) (a : GlobalAction A)
    (hpos : ∀ j : K, π j s (a j) ≠ 0) :
    globalPolicy π s a ≠ 0 := by
  rw [globalPolicy_apply]
  exact (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpos j)

/-- For any positive factored policy $\pi_\theta(a \mid s) = \prod_{j \in \mathcal{K}}
\pi_{\theta_j}(a_j \mid s)$ whose global log-likelihood is differentiable at $\theta$, the $k$-th
coordinate block of the global gradient $\nabla_\theta \log \pi_\theta(a \mid s)$ equals the local
score gradient `localScoreGrad πParam θ k s (a k)`. -/
lemma gradient_log_globalPolicy_ofLp_eq {K : Type*} [Fintype K]
    {S : K → Type*} {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ : K → EuclideanSpace ℝ (Fin d)) (s : GlobalState S) (a : GlobalAction A)
    (hpos : ∀ (j : K) (θ_j : EuclideanSpace ℝ (Fin d)), πParam j θ_j s (a j) ≠ 0)
    (hdiff : DifferentiableAt ℝ
      (fun θ' : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
        Real.log ((globalPolicy (fun j ↦ πParam j (θ'.ofLp j)) s a).toReal))
      (WithLp.toLp 2 θ))
    (k : K) :
    (gradient (fun θ' : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
        Real.log ((globalPolicy (fun j ↦ πParam j (θ'.ofLp j)) s a).toReal))
      (WithLp.toLp 2 θ)).ofLp k =
      localScoreGrad πParam θ k s (a k) := by
  classical
  set F : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) → ℝ := fun θ' ↦
    Real.log ((globalPolicy (fun j ↦ πParam j (θ'.ofLp j)) s a).toReal)
  let inclLI : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ]
      PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun j : K ↦ if j = k then v else 0
      map_add' := fun u v ↦ by
        ext j
        by_cases hj : j = k <;> simp [hj]
      map_smul' := fun c v ↦ by
        ext j
        by_cases hj : j = k <;> simp [hj]
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
        have hite : ∀ j : K, ‖if j = k then v else 0‖ ^ 2 = if j = k then ‖v‖ ^ 2 else 0 :=
          fun j ↦ by by_cases hj : j = k <;> simp [hj]
        simp [hite] }
  let incl : EuclideanSpace ℝ (Fin d) →L[ℝ]
      PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) :=
    inclLI.toContinuousLinearMap
  let emb : EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) :=
    fun u ↦ WithLp.toLp 2 θ + incl (u - θ k)
  have hemb_deriv : HasFDerivAt emb incl (θ k) := by
    have hsub_id : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ u - θ k)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (θ k) :=
      (hasFDerivAt_id (θ k)).sub_const (θ k)
    have hincl_u : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ incl (u - θ k)) incl (θ k) := by
      have hc := incl.hasFDerivAt.comp (θ k) hsub_id
      rwa [ContinuousLinearMap.comp_id] at hc
    exact hincl_u.const_add (WithLp.toLp 2 θ)
  have hemb_at : emb (θ k) = WithLp.toLp 2 θ := by simp [emb]
  have hF_fderiv : HasFDerivAt F
      (InnerProductSpace.toDual ℝ (PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)))
        (gradient F (WithLp.toLp 2 θ))) (emb (θ k)) := by
    rw [hemb_at, ← hasGradientAt_iff_hasFDerivAt]
    exact hdiff.hasGradientAt
  have hcomp : HasFDerivAt (fun u ↦ F (emb u))
      ((InnerProductSpace.toDual ℝ (PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)))
          (gradient F (WithLp.toLp 2 θ))).comp incl) (θ k) :=
    hF_fderiv.comp (θ k) hemb_deriv
  have hclm :
      (InnerProductSpace.toDual ℝ (PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)))
          (gradient F (WithLp.toLp 2 θ))).comp incl =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          ((gradient F (WithLp.toLp 2 θ)).ofLp k) := by
    ext v
    change inner ℝ (gradient F (WithLp.toLp 2 θ)) (incl v) =
      inner ℝ ((gradient F (WithLp.toLp 2 θ)).ofLp k) v
    rw [PiLp.inner_apply]
    have hsingle : ∀ j : K,
        inner ℝ ((gradient F (WithLp.toLp 2 θ)).ofLp j) (if j = k then v else 0) =
          if j = k then inner ℝ ((gradient F (WithLp.toLp 2 θ)).ofLp k) v else 0 := fun j ↦ by
      by_cases hj : j = k <;> simp [hj]
    simp [incl, inclLI, hsingle]
  rw [hclm] at hcomp
  let C : ℝ := ∑ j ∈ Finset.univ.erase k, Real.log ((πParam j (θ j) s (a j)).toReal)
  have hfun_eq : (fun u : EuclideanSpace ℝ (Fin d) ↦ F (emb u) - C) =
      fun u ↦ Real.log ((πParam k u s (a k)).toReal) := by
    ext u
    have hemb_coord : ∀ j : K, (emb u).ofLp j = if j = k then u else θ j := fun j ↦ by
      by_cases hj : j = k <;> simp [emb, incl, inclLI, hj]
    have hsum : F (emb u) = ∑ j : K, Real.log ((πParam j ((emb u).ofLp j) s (a j)).toReal) :=
      log_globalPolicy_toReal_eq_sum πParam (fun j ↦ (emb u).ofLp j) s a fun j ↦ hpos j _
    rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have herase : ∑ j ∈ Finset.univ.erase k,
        Real.log ((πParam j ((emb u).ofLp j) s (a j)).toReal) = C :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hne : j ≠ k := (Finset.mem_erase.mp hj).1
        simp [hemb_coord j, hne]
    simp [hemb_coord k, herase]
  have hlocal_fderiv : HasFDerivAt (fun u ↦ F (emb u) - C)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((gradient F (WithLp.toLp 2 θ)).ofLp k)) (θ k) := by
    have hsub := hcomp.sub (hasFDerivAt_const C (θ k))
    rwa [sub_zero] at hsub
  rw [hfun_eq, ← hasGradientAt_iff_hasFDerivAt] at hlocal_fderiv
  rw [localScoreGrad_def, hlocal_fderiv.gradient]

/-- Per-agent $\delta$-smoothness of $\theta_k \mapsto \log \pi_{\theta_k}(a_k \mid s)$ implies
global $\delta$-smoothness of $\theta \mapsto \log \pi_\theta(a \mid s)$ on
`PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d))` with the same smoothness constant $\delta$. -/
theorem hasLipschitzGrad_log_globalPolicy_of_local {K : Type*} [Fintype K]
    {S : K → Type*} {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (s : GlobalState S) (a : GlobalAction A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpos : ∀ (j : K) (θ_j : EuclideanSpace ℝ (Fin d)), πParam j θ_j s (a j) ≠ 0)
    (hloc : ∀ k : K, TauCeti.HasLipschitzGrad δ
      (fun θ_k ↦ Real.log ((πParam k θ_k s (a k)).toReal))
      (gradient fun θ_k ↦ Real.log ((πParam k θ_k s (a k)).toReal))) :
    TauCeti.HasLipschitzGrad δ
      (fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
        Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))
      (gradient fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
        Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal)) := by
  have hfun : (fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
      Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal)) =
      fun θ ↦ ∑ k : K, Real.log ((πParam k (θ.ofLp k) s (a k)).toReal) := by
    ext θ
    exact log_globalPolicy_toReal_eq_sum πParam (fun k ↦ θ.ofLp k) s a fun j ↦ hpos j _
  rw [hfun]
  exact hasLipschitzGrad_sum_of_local hδ hloc

/-- Parameter difference for one step of `decentralizedNPGStep`. -/
lemma decentralizedNPGStep_sub {K : Type*} {d : ℕ} (η γ : ℝ)
    (θ w : K → EuclideanSpace ℝ (Fin d)) (k : K) :
    decentralizedNPGStep η γ θ w k - θ k = (η / (1 - γ)) • w k := by
  rw [decentralizedNPGStep_def, add_sub_cancel_left]

/-- Squared global parameter step norm under `decentralizedNPGStep`. -/
lemma sum_norm_decentralizedNPGStep_sub_sq {K : Type*} [Fintype K] {d : ℕ} (η γ : ℝ)
    (θ w : K → EuclideanSpace ℝ (Fin d)) :
    ∑ k : K, ‖decentralizedNPGStep η γ θ w k - θ k‖ ^ 2 =
      (η / (1 - γ)) ^ 2 * ∑ k : K, ‖w k‖ ^ 2 := by
  simp only [decentralizedNPGStep_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]

/-- Exact one-step log-policy ratio quadratic lower bound along `decentralizedNPGStep` derived
from global `TauCeti.HasLipschitzGrad` of $\theta \mapsto \log \pi_\theta(a \mid s)$ on
`PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d))`. -/
theorem log_globalPolicy_decentralizedNPGStep_ge {K : Type*} [Fintype K]
    {S : K → Type*} {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (η γ : ℝ) (θ w : K → EuclideanSpace ℝ (Fin d))
    (s : GlobalState S) (a : GlobalAction A) {δ : ℝ}
    (hpos : ∀ (j : K) (θ_j : EuclideanSpace ℝ (Fin d)), πParam j θ_j s (a j) ≠ 0)
    (hsmooth : TauCeti.HasLipschitzGrad δ
      (fun θ' : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
        Real.log ((globalPolicy (fun j ↦ πParam j (θ'.ofLp j)) s a).toReal))
      (gradient fun θ' : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
        Real.log ((globalPolicy (fun j ↦ πParam j (θ'.ofLp j)) s a).toReal))) :
    Real.log ((globalPolicy (fun k ↦ πParam k (decentralizedNPGStep η γ θ w k)) s a).toReal /
        (globalPolicy (fun k ↦ πParam k (θ k)) s a).toReal) ≥
      (η / (1 - γ)) * (∑ k : K, inner ℝ (localScoreGrad πParam θ k s (a k)) (w k)) -
        (δ / 2) * (η / (1 - γ)) ^ 2 * (∑ k : K, ‖w k‖ ^ 2) := by
  set F : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) → ℝ := fun θ' ↦
    Real.log ((globalPolicy (fun j ↦ πParam j (θ'.ofLp j)) s a).toReal)
  let θ_lp : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 θ
  let θ'_lp : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) :=
    WithLp.toLp 2 (decentralizedNPGStep η γ θ w)
  have h1_ne : globalPolicy (fun k ↦ πParam k (θ k)) s a ≠ 0 :=
    globalPolicy_ne_zero_of_local _ s a fun j ↦ hpos j _
  have h2_ne : globalPolicy (fun k ↦ πParam k (decentralizedNPGStep η γ θ w k)) s a ≠ 0 :=
    globalPolicy_ne_zero_of_local _ s a fun j ↦ hpos j _
  have h1_pos : 0 < (globalPolicy (fun k ↦ πParam k (θ k)) s a).toReal :=
    ENNReal.toReal_pos h1_ne ((globalPolicy _ s).apply_ne_top a)
  have h2_pos :
      0 < (globalPolicy (fun k ↦ πParam k (decentralizedNPGStep η γ θ w k)) s a).toReal :=
    ENNReal.toReal_pos h2_ne ((globalPolicy _ s).apply_ne_top a)
  have hquad := hasLipschitzGrad_ge_add_inner_sub_half_norm_sq hsmooth θ_lp θ'_lp
  have hdiff : DifferentiableAt ℝ F θ_lp := (hsmooth.hasFDerivAt θ_lp).differentiableAt
  have hinner : inner ℝ (gradient F θ_lp) (θ'_lp - θ_lp) =
      (η / (1 - γ)) * ∑ k : K, inner ℝ (localScoreGrad πParam θ k s (a k)) (w k) := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PiLp.sub_apply, gradient_log_globalPolicy_ofLp_eq πParam θ s a hpos hdiff k]
    change inner ℝ (localScoreGrad πParam θ k s (a k))
      (decentralizedNPGStep η γ θ w k - θ k) = _
    rw [decentralizedNPGStep_sub, inner_smul_right]
  have hnorm : ‖θ'_lp - θ_lp‖ ^ 2 = (η / (1 - γ)) ^ 2 * ∑ k : K, ‖w k‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact sum_norm_decentralizedNPGStep_sub_sq η γ θ w
  have hlog : Real.log
      ((globalPolicy (fun k ↦ πParam k (decentralizedNPGStep η γ θ w k)) s a).toReal /
        (globalPolicy (fun k ↦ πParam k (θ k)) s a).toReal) = F θ'_lp - F θ_lp :=
    Real.log_div h2_pos.ne' h1_pos.ne'
  rw [hlog]
  rw [hinner, hnorm] at hquad
  linarith

/-- Per-agent local $\delta$-smoothness specialization of
`log_globalPolicy_decentralizedNPGStep_ge`. -/
theorem log_globalPolicy_decentralizedNPGStep_ge_of_local
    {K : Type*} [Fintype K]
    {S : K → Type*} {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (η γ : ℝ) (θ w : K → EuclideanSpace ℝ (Fin d))
    (s : GlobalState S) (a : GlobalAction A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpos : ∀ (j : K) (θ_j : EuclideanSpace ℝ (Fin d)), πParam j θ_j s (a j) ≠ 0)
    (hloc : ∀ k : K, TauCeti.HasLipschitzGrad δ
      (fun θ_k ↦ Real.log ((πParam k θ_k s (a k)).toReal))
      (gradient fun θ_k ↦ Real.log ((πParam k θ_k s (a k)).toReal))) :
    Real.log ((globalPolicy (fun k ↦ πParam k (decentralizedNPGStep η γ θ w k)) s a).toReal /
        (globalPolicy (fun k ↦ πParam k (θ k)) s a).toReal) ≥
      (η / (1 - γ)) * (∑ k : K, inner ℝ (localScoreGrad πParam θ k s (a k)) (w k)) -
        (δ / 2) * (η / (1 - γ)) ^ 2 * (∑ k : K, ‖w k‖ ^ 2) :=
  log_globalPolicy_decentralizedNPGStep_ge πParam η γ θ w s a hpos
    (hasLipschitzGrad_log_globalPolicy_of_local πParam s a hδ hpos hloc)

end SmoothnessAndSeparableScore

/-! ### Modified NPG Regret Lemma (Appendix E.1, Lemma 18) -/

section NPGRegret

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)]
variable {A : K → Type*} [∀ k, Fintype (A k)]

/-- Per-iteration NPG approximation error $\mathrm{err}_t =
\mathbb{E}_{(s, a) \sim d^\star}[A^{(t)}(s, a) -
\frac{1}{K} \sum_{k \in \mathcal{K}} \langle g_k^{(t)}(s, a_k), w_k^{(t)} \rangle]$. -/
def npgErrTerm {d : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (d_star : GlobalState S × GlobalAction A → ℝ)
    (π_t : ∀ k, GlobalState S → PMF (A k))
    (gradLogFull_t : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (w_t : K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ s : GlobalState S, ∑ a : GlobalAction A,
    d_star (s, a) *
      (globalAdvantage P r hγ₀ hγ₁ π_t s a -
        (1 / (Fintype.card K : ℝ)) * ∑ k : K, inner ℝ (gradLogFull_t k s (a k)) (w_t k))

/-- Definitional unfolding of `npgErrTerm`. -/
lemma npgErrTerm_def {d : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (d_star : GlobalState S × GlobalAction A → ℝ)
    (π_t : ∀ k, GlobalState S → PMF (A k))
    (gradLogFull_t : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (w_t : K → EuclideanSpace ℝ (Fin d)) :
    npgErrTerm P r hγ₀ hγ₁ d_star π_t gradLogFull_t w_t =
      ∑ s : GlobalState S, ∑ a : GlobalAction A,
        d_star (s, a) *
          (globalAdvantage P r hγ₀ hγ₁ π_t s a -
            (1 / (Fintype.card K : ℝ)) * ∑ k : K, inner ℝ (gradLogFull_t k s (a k)) (w_t k)) := by
  rfl

private theorem npg_regret_lemma_card_of_pos [Nonempty K] [∀ k, Nonempty (A k)] {d T : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ_seq : ℕ → K → EuclideanSpace ℝ (Fin d))
    (w_seq : Fin T → K → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) {W δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hπ_init : ∀ s, globalPolicy (fun k ↦ πParam k (θ_seq 0 k)) s =
      ProbabilityTheory.uniformPMF (GlobalAction A))
    (hπ_pos : ∀ (k : K) (θ_k : EuclideanSpace ℝ (Fin d)) (s : GlobalState S) (a_k : A k),
      πParam k θ_k s a_k ≠ 0)
    (hθ_step : ∀ t : Fin T, θ_seq (t.1 + 1) = decentralizedNPGStep η γ (θ_seq t.1) (w_seq t))
    (hw_norm : ∀ t : Fin T, ∑ k : K, ‖w_seq t k‖ ^ 2 ≤ (Fintype.card K : ℝ) * W ^ 2)
    (hsmooth : ∀ (s : GlobalState S) (a : GlobalAction A),
      TauCeti.HasLipschitzGrad δ
        (fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))
        (gradient fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))) :
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
    Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) μ) ≤
      Real.log (Fintype.card (GlobalAction A) : ℝ) /
          ((η / (1 - γ)) * (Fintype.card K : ℝ) * (T : ℝ) * (1 - γ)) +
        δ * W ^ 2 * (η / (1 - γ)) / (2 * (1 - γ)) +
        (1 / ((T : ℝ) * (1 - γ))) *
          ∑ t : Fin T, npgErrTerm P r hγ₀ hγ₁ (stateActionDist P hγ₀ hγ₁ π_star μ)
            (fun k ↦ πParam k (θ_seq t.1 k))
            (localScoreGrad πParam (θ_seq t.1)) (w_seq t) := by
  set d_star := stateActionDist P hγ₀ hγ₁ π_star μ
  set π_seq : ℕ → ∀ k, GlobalState S → PMF (A k) := fun t k ↦ πParam k (θ_seq t k)
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set η_eff := η / (1 - γ)
  have hη_eff : 0 < η_eff := div_pos hη h1γ
  have hpol_pos : ∀ (t : ℕ) (s : GlobalState S) (a : GlobalAction A),
      globalPolicy (π_seq t) s a ≠ 0 :=
    fun t s a ↦ globalPolicy_ne_zero_of_local (π_seq t) s a fun j ↦ hπ_pos j (θ_seq t j) s (a j)
  have hstep : ∀ t : Fin T,
      expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (π_seq t.1) μ ≤
      (1 / (η_eff * (Fintype.card K : ℝ) * (1 - γ))) *
        ∑ s : GlobalState S, stateVisitation P hγ₀ hγ₁ π_star μ s *
          (InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
              (fun a ↦ (globalPolicy (π_seq t.1) s a).toReal) -
            InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
              (fun a ↦ (globalPolicy (π_seq (t.1 + 1)) s a).toReal)) +
        δ * W ^ 2 * η_eff / (2 * (1 - γ)) +
        (1 / (1 - γ)) * npgErrTerm P r hγ₀ hγ₁ d_star (π_seq t.1)
          (localScoreGrad πParam (θ_seq t.1)) (w_seq t) := by
    intro t
    have hlog_ge : ∀ (s : GlobalState S) (a : GlobalAction A),
        Real.log ((globalPolicy (π_seq (t.1 + 1)) s a).toReal /
          (globalPolicy (π_seq t.1) s a).toReal) ≥
          η_eff * (∑ k : K, inner ℝ (localScoreGrad πParam (θ_seq t.1) k s (a k)) (w_seq t k)) -
            (δ / 2) * η_eff ^ 2 * (∑ k : K, ‖w_seq t k‖ ^ 2) := fun s a ↦ by
      dsimp only [π_seq]
      rw [hθ_step t]
      exact log_globalPolicy_decentralizedNPGStep_ge πParam η γ (θ_seq t.1) (w_seq t) s a
        (fun j θ_j ↦ hπ_pos j θ_j s (a j)) (hsmooth s a)
    have hsum_ineq :
        ∑ s : GlobalState S, ∑ a : GlobalAction A,
          d_star (s, a) *
            (η_eff * (∑ k : K, inner ℝ (localScoreGrad πParam (θ_seq t.1) k s (a k)) (w_seq t k)) -
              (δ / 2) * η_eff ^ 2 * (∑ k : K, ‖w_seq t k‖ ^ 2)) ≤
        ∑ s : GlobalState S, ∑ a : GlobalAction A,
          d_star (s, a) *
            Real.log ((globalPolicy (π_seq (t.1 + 1)) s a).toReal /
              (globalPolicy (π_seq t.1) s a).toReal) :=
      Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (hlog_ge s a)
          (stateActionDist_nonneg P hγ₀ hγ₁ π_star μ (s, a))
    have hlhs_kl :
        ∑ s : GlobalState S, ∑ a : GlobalAction A,
          d_star (s, a) *
            Real.log ((globalPolicy (π_seq (t.1 + 1)) s a).toReal /
              (globalPolicy (π_seq t.1) s a).toReal) =
        ∑ s : GlobalState S, stateVisitation P hγ₀ hγ₁ π_star μ s *
          (InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
              (fun a ↦ (globalPolicy (π_seq t.1) s a).toReal) -
            InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
              (fun a ↦ (globalPolicy (π_seq (t.1 + 1)) s a).toReal)) :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [discreteKLDiv_sub_discreteKLDiv_eq _ _ _ (hpol_pos t.1 s) (hpol_pos (t.1 + 1) s),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by simp only [d_star, stateActionDist_apply]; ring
    have hrhs_expand :
        ∑ s : GlobalState S, ∑ a : GlobalAction A,
          d_star (s, a) *
            (η_eff * (∑ k : K, inner ℝ (localScoreGrad πParam (θ_seq t.1) k s (a k)) (w_seq t k)) -
              (δ / 2) * η_eff ^ 2 * (∑ k : K, ‖w_seq t k‖ ^ 2)) =
        η_eff * (Fintype.card K : ℝ) * (1 - γ) *
          (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r hγ₀ hγ₁ (π_seq t.1) μ) -
          η_eff * (Fintype.card K : ℝ) *
            npgErrTerm P r hγ₀ hγ₁ d_star (π_seq t.1)
              (localScoreGrad πParam (θ_seq t.1)) (w_seq t) -
          (δ / 2) * η_eff ^ 2 * (∑ k : K, ‖w_seq t k‖ ^ 2) := by
      have hsplit : ∀ s a,
          d_star (s, a) *
            (η_eff * (∑ k : K, inner ℝ (localScoreGrad πParam (θ_seq t.1) k s (a k)) (w_seq t k)) -
              (δ / 2) * η_eff ^ 2 * (∑ k : K, ‖w_seq t k‖ ^ 2)) =
          η_eff * (Fintype.card K : ℝ) *
            (d_star (s, a) *
              ((1 / (Fintype.card K : ℝ)) *
                ∑ k : K, inner ℝ (localScoreGrad πParam (θ_seq t.1) k s (a k)) (w_seq t k))) -
            d_star (s, a) * ((δ / 2) * η_eff ^ 2 * (∑ k : K, ‖w_seq t k‖ ^ 2)) := fun s a ↦ by
        field_simp [hK.ne']
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hd_one : ∑ s : GlobalState S, ∑ a : GlobalAction A, d_star (s, a) = 1 :=
        sum_stateActionDist_eq_one P hγ₀ hγ₁ π_star μ
      rw [hd_one, one_mul]
      have herr_id :
          ∑ s : GlobalState S, ∑ a : GlobalAction A,
            d_star (s, a) *
              ((1 / (Fintype.card K : ℝ)) *
                ∑ k : K, inner ℝ (localScoreGrad πParam (θ_seq t.1) k s (a k)) (w_seq t k)) =
          (1 - γ) * (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r hγ₀ hγ₁ (π_seq t.1) μ) -
            npgErrTerm P r hγ₀ hγ₁ d_star (π_seq t.1)
              (localScoreGrad πParam (θ_seq t.1)) (w_seq t) := by
        rw [expectedGlobalValue_sub_eq_advantage P r hγ₀ hγ₁ π_star (π_seq t.1) μ,
          npgErrTerm_def]
        simp_rw [d_star, stateActionDist_apply, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [herr_id]; ring
    have hnorm_bound :
        (δ / 2) * η_eff ^ 2 * (∑ k : K, ‖w_seq t k‖ ^ 2) ≤
          (δ / 2) * η_eff ^ 2 * ((Fintype.card K : ℝ) * W ^ 2) :=
      mul_le_mul_of_nonneg_left (hw_norm t) (by positivity)
    rw [hlhs_kl, hrhs_expand] at hsum_ineq
    have hdenom : 0 < η_eff * (Fintype.card K : ℝ) * (1 - γ) := by positivity
    refine le_of_mul_le_mul_left ?_ hdenom
    calc
      η_eff * (Fintype.card K : ℝ) * (1 - γ) *
          (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r hγ₀ hγ₁ (π_seq t.1) μ)
        ≤ ∑ s : GlobalState S, stateVisitation P hγ₀ hγ₁ π_star μ s *
            (InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
                (fun a ↦ (globalPolicy (π_seq t.1) s a).toReal) -
              InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
                (fun a ↦ (globalPolicy (π_seq (t.1 + 1)) s a).toReal)) +
            η_eff * (Fintype.card K : ℝ) *
              npgErrTerm P r hγ₀ hγ₁ d_star (π_seq t.1)
                (localScoreGrad πParam (θ_seq t.1)) (w_seq t) +
            (δ / 2) * η_eff ^ 2 * ((Fintype.card K : ℝ) * W ^ 2) := by linarith
      _ = η_eff * (Fintype.card K : ℝ) * (1 - γ) *
            ((1 / (η_eff * (Fintype.card K : ℝ) * (1 - γ))) *
              ∑ s : GlobalState S, stateVisitation P hγ₀ hγ₁ π_star μ s *
                (InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
                    (fun a ↦ (globalPolicy (π_seq t.1) s a).toReal) -
                  InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
                    (fun a ↦ (globalPolicy (π_seq (t.1 + 1)) s a).toReal)) +
              δ * W ^ 2 * η_eff / (2 * (1 - γ)) +
              (1 / (1 - γ)) *
                npgErrTerm P r hγ₀ hγ₁ d_star (π_seq t.1)
                  (localScoreGrad πParam (θ_seq t.1)) (w_seq t)) := by
          field_simp [hη_eff.ne', hK.ne', h1γ.ne']; ring
  have hinf_le_avg :
      Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
        expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
          expectedGlobalValue P r hγ₀ hγ₁ (π_seq t.1) μ) ≤
      (1 / (T : ℝ)) * ∑ t : Fin T,
        (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
          expectedGlobalValue P r hγ₀ hγ₁ (π_seq t.1) μ) := by
    let m := Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (π_seq t.1) μ)
    have hm_sum : (T : ℝ) * m ≤ ∑ t : Fin T,
        (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
          expectedGlobalValue P r hγ₀ hγ₁ (π_seq t.1) μ) := by
      calc
        (T : ℝ) * m = ∑ _t : Fin T, m := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ t : Fin T, (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
              expectedGlobalValue P r hγ₀ hγ₁ (π_seq t.1) μ) :=
          Finset.sum_le_sum fun t _ ↦ Finset.inf'_le _ (Finset.mem_univ t)
    refine le_of_mul_le_mul_left ?_ hT_pos
    calc
      (T : ℝ) * m ≤ ∑ t : Fin T,
          (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r hγ₀ hγ₁ (π_seq t.1) μ) := hm_sum
      _ = (T : ℝ) * ((1 / (T : ℝ)) * ∑ t : Fin T,
          (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r hγ₀ hγ₁ (π_seq t.1) μ)) := by
          field_simp [hT_pos.ne']
  have hkl_avg :
      (1 / (T : ℝ)) * ∑ t : Fin T,
        (1 / (η_eff * (Fintype.card K : ℝ) * (1 - γ))) *
          ∑ s : GlobalState S, stateVisitation P hγ₀ hγ₁ π_star μ s *
            (InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
                (fun a ↦ (globalPolicy (π_seq t.1) s a).toReal) -
              InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
                (fun a ↦ (globalPolicy (π_seq (t.1 + 1)) s a).toReal)) ≤
      Real.log (Fintype.card (GlobalAction A) : ℝ) /
        (η_eff * (Fintype.card K : ℝ) * (T : ℝ) * (1 - γ)) := by
    have htele : ∑ t : Fin T, ∑ s : GlobalState S,
        stateVisitation P hγ₀ hγ₁ π_star μ s *
          (InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
              (fun a ↦ (globalPolicy (π_seq t.1) s a).toReal) -
            InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
              (fun a ↦ (globalPolicy (π_seq (t.1 + 1)) s a).toReal)) ≤
        Real.log (Fintype.card (GlobalAction A) : ℝ) := by
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ s : GlobalState S, stateVisitation P hγ₀ hγ₁ π_star μ s *
              Real.log (Fintype.card (GlobalAction A) : ℝ) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (stateVisitation_nonneg P hγ₀ hγ₁ π_star μ s)
            refine (sum_discreteKLDiv_sub_le (globalPolicy π_star s)
              (fun t ↦ globalPolicy (π_seq t) s) T (fun t _ a ↦ hpol_pos t s a)).trans ?_
            rw [show π_seq 0 = fun k ↦ πParam k (θ_seq 0 k) from rfl, hπ_init s]
            exact (discreteKLDiv_uniform_le_log_card (globalPolicy π_star s)).1
        _ = Real.log (Fintype.card (GlobalAction A) : ℝ) := by
            rw [← Finset.sum_mul, sum_stateVisitation_eq_one P hγ₀ hγ₁ π_star μ, one_mul]
    rw [← Finset.mul_sum]
    calc
      _ ≤ (1 / (T : ℝ)) * ((1 / (η_eff * (Fintype.card K : ℝ) * (1 - γ))) *
            Real.log (Fintype.card (GlobalAction A) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htele (by positivity)) (by positivity)
      _ = Real.log (Fintype.card (GlobalAction A) : ℝ) /
            (η_eff * (Fintype.card K : ℝ) * (T : ℝ) * (1 - γ)) := by
          field_simp [hT_pos.ne', hη_eff.ne', hK.ne', h1γ.ne']
  calc
    _ ≤ (1 / (T : ℝ)) * ∑ t : Fin T,
          (expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r hγ₀ hγ₁ (π_seq t.1) μ) := hinf_le_avg
    _ ≤ (1 / (T : ℝ)) * ∑ t : Fin T,
          ((1 / (η_eff * (Fintype.card K : ℝ) * (1 - γ))) *
            ∑ s : GlobalState S, stateVisitation P hγ₀ hγ₁ π_star μ s *
              (InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
                  (fun a ↦ (globalPolicy (π_seq t.1) s a).toReal) -
                InformationTheory.discreteKLDiv (fun a ↦ (globalPolicy π_star s a).toReal)
                  (fun a ↦ (globalPolicy (π_seq (t.1 + 1)) s a).toReal)) +
            δ * W ^ 2 * η_eff / (2 * (1 - γ)) +
            (1 / (1 - γ)) *
              npgErrTerm P r hγ₀ hγ₁ d_star (π_seq t.1)
                (localScoreGrad πParam (θ_seq t.1)) (w_seq t)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hstep t) (by positivity)
    _ ≤ Real.log (Fintype.card (GlobalAction A) : ℝ) /
          (η_eff * (Fintype.card K : ℝ) * (T : ℝ) * (1 - γ)) +
          δ * W ^ 2 * η_eff / (2 * (1 - γ)) +
          (1 / ((T : ℝ) * (1 - γ))) *
            ∑ t : Fin T, npgErrTerm P r hγ₀ hγ₁ d_star (π_seq t.1)
              (localScoreGrad πParam (θ_seq t.1)) (w_seq t) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_add]
        have hconst : (1 / (T : ℝ)) * ((T : ℝ) * (δ * W ^ 2 * η_eff / (2 * (1 - γ)))) =
            δ * W ^ 2 * η_eff / (2 * (1 - γ)) := by field_simp [hT_pos.ne']
        have herr_scale :
            (1 / (T : ℝ)) * (∑ t : Fin T, (1 / (1 - γ)) *
              npgErrTerm P r hγ₀ hγ₁ d_star (π_seq t.1)
                (localScoreGrad πParam (θ_seq t.1)) (w_seq t)) =
            (1 / ((T : ℝ) * (1 - γ))) *
              ∑ t : Fin T, npgErrTerm P r hγ₀ hγ₁ d_star (π_seq t.1)
                (localScoreGrad πParam (θ_seq t.1)) (w_seq t) := by
          rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_one_div]
        linarith [hkl_avg]

/-- **Appendix E.1 (`Lemma 18`, arbitrary positive step size)** — Modified NPG Regret Lemma along
`decentralizedNPGStep` iterates under genuine `TauCeti.HasLipschitzGrad` of the global log-policy
$\theta \mapsto \log \pi_\theta(a \mid s)$ for any positive learning rate $\eta > 0$. -/
theorem npg_regret_lemma_of_pos [Nonempty K] [∀ k, Nonempty (A k)] {d T : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ_seq : ℕ → K → EuclideanSpace ℝ (Fin d))
    (w_seq : Fin T → K → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) {W δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hπ_init : ∀ s, globalPolicy (fun k ↦ πParam k (θ_seq 0 k)) s =
      ProbabilityTheory.uniformPMF (GlobalAction A))
    (hπ_pos : ∀ (k : K) (θ_k : EuclideanSpace ℝ (Fin d)) (s : GlobalState S) (a_k : A k),
      πParam k θ_k s a_k ≠ 0)
    (hθ_step : ∀ t : Fin T, θ_seq (t.1 + 1) = decentralizedNPGStep η γ (θ_seq t.1) (w_seq t))
    (hw_norm : ∀ t : Fin T, ∑ k : K, ‖w_seq t k‖ ^ 2 ≤ (Fintype.card K : ℝ) * W ^ 2)
    (hsmooth : ∀ (s : GlobalState S) (a : GlobalAction A),
      TauCeti.HasLipschitzGrad δ
        (fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))
        (gradient fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))) :
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
    Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) μ) ≤
      Real.log (maxActionCard A : ℝ) / ((η / (1 - γ)) * (T : ℝ) * (1 - γ)) +
        δ * W ^ 2 * (η / (1 - γ)) / (2 * (1 - γ)) + (1 / ((T : ℝ) * (1 - γ))) * ∑ t : Fin T,
          npgErrTerm P r hγ₀ hγ₁ (stateActionDist P hγ₀ hγ₁ π_star μ)
            (fun k ↦ πParam k (θ_seq t.1 k)) (localScoreGrad πParam (θ_seq t.1)) (w_seq t) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hη_eff : 0 < η / (1 - γ) := div_pos hη h1γ
  have hbase := npg_regret_lemma_card_of_pos P r hγ₀ hγ₁ π_star μ πParam θ_seq w_seq
    hT hδ hη hπ_init hπ_pos hθ_step hw_norm hsmooth
  dsimp only at hbase
  have hcard_le :
      Real.log (Fintype.card (GlobalAction A) : ℝ) /
        ((η / (1 - γ)) * (Fintype.card K : ℝ) * (T : ℝ) * (1 - γ)) ≤
      Real.log (maxActionCard A : ℝ) / ((η / (1 - γ)) * (T : ℝ) * (1 - γ)) := by
    have hlog :=
      (discreteKLDiv_uniform_le_log_card (ProbabilityTheory.uniformPMF (GlobalAction A))).2
    have hden1 : 0 < (η / (1 - γ)) * (Fintype.card K : ℝ) * (T : ℝ) * (1 - γ) := by positivity
    calc
      Real.log (Fintype.card (GlobalAction A) : ℝ) /
          ((η / (1 - γ)) * (Fintype.card K : ℝ) * (T : ℝ) * (1 - γ))
        ≤ ((Fintype.card K : ℝ) * Real.log (maxActionCard A : ℝ)) /
            ((η / (1 - γ)) * (Fintype.card K : ℝ) * (T : ℝ) * (1 - γ)) :=
          div_le_div_of_nonneg_right hlog hden1.le
      _ = Real.log (maxActionCard A : ℝ) / ((η / (1 - γ)) * (T : ℝ) * (1 - γ)) := by
          field_simp [hη_eff.ne', hK.ne', hT_pos.ne', h1γ.ne']
  linarith

private lemma opt_stepsize_balance {L M δ W T_real one_sub_γ : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hδ : 0 < δ) (hW : 0 < W) (hT : 0 < T_real) (h1γ : 0 < one_sub_γ) :
    let η_eff := Real.sqrt (2 * L / (δ * M * W ^ 2 * T_real))
    L / (η_eff * M * T_real * one_sub_γ) + δ * W ^ 2 * η_eff / (2 * one_sub_γ) =
      (W / one_sub_γ) * Real.sqrt (2 * δ * L / (M * T_real)) := by
  intro η_eff
  have hη_pos : 0 < η_eff := Real.sqrt_pos.mpr (by positivity)
  have hsq : η_eff ^ 2 = 2 * L / (δ * M * W ^ 2 * T_real) := Real.sq_sqrt (by positivity)
  have ht1 : L / (η_eff * M * T_real * one_sub_γ) = δ * W ^ 2 * η_eff / (2 * one_sub_γ) := by
    have hL_eq : L = (δ * M * W ^ 2 * T_real / 2) * η_eff ^ 2 := by
      rw [hsq]; field_simp [hδ.ne', hM.ne', hW.ne', hT.ne']
    rw [hL_eq]; field_simp [hη_pos.ne', hM.ne', hT.ne', h1γ.ne']
  rw [ht1, ← two_mul]
  have htwos : 2 * (δ * W ^ 2 * η_eff / (2 * one_sub_γ)) =
      (δ * W ^ 2 / one_sub_γ) * η_eff := by field_simp [h1γ.ne']
  rw [htwos, ← Real.sqrt_sq (by positivity : 0 ≤ (δ * W ^ 2 / one_sub_γ) * η_eff),
    ← Real.sqrt_sq (by positivity : 0 ≤ (W / one_sub_γ) * Real.sqrt (2 * δ * L / (M * T_real)))]
  congr 1
  rw [mul_pow, hsq, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [h1γ.ne', hM.ne', hT.ne']

/-- **Appendix E.1 (`Lemma 18`, $\max_{k \in \mathcal{K}} |\mathcal{A}_k|$ step size)** — Modified
NPG Regret Lemma with step size
$\eta = (1 - \gamma)\sqrt{\frac{2 \log \max_{k \in \mathcal{K}} |\mathcal{A}_k|}{\delta W^2 T}}$:
$\min_{t < T} (V^{\pi^\star}(\mu) - V^{(t)}(\mu)) \le
\frac{W}{1 - \gamma}\sqrt{\frac{2 \delta \log \max_{k \in \mathcal{K}} |\mathcal{A}_k|}{T}} +
\frac{1}{T(1 - \gamma)} \sum_{t=0}^{T-1} \mathrm{err}_t$. -/
theorem npg_regret_lemma [Nonempty K] [∀ k, Nonempty (A k)] {d T : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ_seq : ℕ → K → EuclideanSpace ℝ (Fin d))
    (w_seq : Fin T → K → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) {W δ : ℝ} (hW : 0 < W) (hδ : 0 < δ)
    (hA : 1 < maxActionCard A)
    (hπ_init : ∀ s, globalPolicy (fun k ↦ πParam k (θ_seq 0 k)) s =
      ProbabilityTheory.uniformPMF (GlobalAction A))
    (hπ_pos : ∀ (k : K) (θ_k : EuclideanSpace ℝ (Fin d)) (s : GlobalState S) (a_k : A k),
      πParam k θ_k s a_k ≠ 0)
    (hθ_step : ∀ t : Fin T,
      let η := (1 - γ) * Real.sqrt (2 * Real.log (maxActionCard A : ℝ) / (δ * W ^ 2 * (T : ℝ)))
      θ_seq (t.1 + 1) = decentralizedNPGStep η γ (θ_seq t.1) (w_seq t))
    (hw_norm : ∀ t : Fin T, ∑ k : K, ‖w_seq t k‖ ^ 2 ≤ (Fintype.card K : ℝ) * W ^ 2)
    (hsmooth : ∀ (s : GlobalState S) (a : GlobalAction A),
      TauCeti.HasLipschitzGrad δ
        (fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))
        (gradient fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))) :
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
    Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) μ) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ)) +
        (1 / ((T : ℝ) * (1 - γ))) *
          ∑ t : Fin T, npgErrTerm P r hγ₀ hγ₁ (stateActionDist P hγ₀ hγ₁ π_star μ)
            (fun k ↦ πParam k (θ_seq t.1 k)) (localScoreGrad πParam (θ_seq t.1)) (w_seq t) := by
  have hL_pos : 0 < Real.log (maxActionCard A : ℝ) := Real.log_pos (by exact_mod_cast hA)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  set η_eff := Real.sqrt (2 * Real.log (maxActionCard A : ℝ) / (δ * W ^ 2 * (T : ℝ)))
  have hη_eff_pos : 0 < η_eff := Real.sqrt_pos.mpr (by positivity)
  have hbase := npg_regret_lemma_of_pos P r hγ₀ hγ₁ π_star μ πParam θ_seq w_seq
    hT hδ.le (mul_pos h1γ hη_eff_pos) hπ_init hπ_pos hθ_step hw_norm hsmooth
  dsimp only at hbase
  rw [mul_div_cancel_left₀ η_eff h1γ.ne'] at hbase
  have hbal := opt_stepsize_balance hL_pos zero_lt_one hδ hW (Nat.cast_pos.mpr hT) h1γ
  simp only [mul_one, one_mul] at hbal
  linarith

/-- **Appendix E.1 (`Lemma 18`, repaired $|\mathcal{A}|$-based step size)** — Modified NPG Regret
Lemma for the $(1 - \gamma)$-scaled paper step size
$\eta = (1 - \gamma)\sqrt{\frac{2 \log |\mathcal{A}|}{\delta K W^2 T}}$ when $|\mathcal{A}| > 1$,
establishing both the sharp $\frac{\log |\mathcal{A}|}{K}$ rate and the `Lemma 18` bound in terms
of $\log \max_{k \in \mathcal{K}} |\mathcal{A}_k|$. -/
theorem npg_regret_lemma_card_globalAction [Nonempty K] [∀ k, Nonempty (A k)] {d T : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ_seq : ℕ → K → EuclideanSpace ℝ (Fin d))
    (w_seq : Fin T → K → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) {W δ : ℝ} (hW : 0 < W) (hδ : 0 < δ)
    (hA : 1 < Fintype.card (GlobalAction A))
    (hπ_init : ∀ s, globalPolicy (fun k ↦ πParam k (θ_seq 0 k)) s =
      ProbabilityTheory.uniformPMF (GlobalAction A))
    (hπ_pos : ∀ (k : K) (θ_k : EuclideanSpace ℝ (Fin d)) (s : GlobalState S) (a_k : A k),
      πParam k θ_k s a_k ≠ 0)
    (hθ_step : ∀ t : Fin T,
      let η := (1 - γ) * Real.sqrt (2 * Real.log (Fintype.card (GlobalAction A) : ℝ) /
        (δ * (Fintype.card K : ℝ) * W ^ 2 * (T : ℝ)))
      θ_seq (t.1 + 1) = decentralizedNPGStep η γ (θ_seq t.1) (w_seq t))
    (hw_norm : ∀ t : Fin T, ∑ k : K, ‖w_seq t k‖ ^ 2 ≤ (Fintype.card K : ℝ) * W ^ 2)
    (hsmooth : ∀ (s : GlobalState S) (a : GlobalAction A),
      TauCeti.HasLipschitzGrad δ
        (fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))
        (gradient fun θ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d)) ↦
          Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))) :
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
    Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) μ) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) /
        ((Fintype.card K : ℝ) * (T : ℝ))) + (1 / ((T : ℝ) * (1 - γ))) *
          ∑ t : Fin T, npgErrTerm P r hγ₀ hγ₁ (stateActionDist P hγ₀ hγ₁ π_star μ)
            (fun k ↦ πParam k (θ_seq t.1 k)) (localScoreGrad πParam (θ_seq t.1)) (w_seq t) ∧
    (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (Fintype.card (GlobalAction A) : ℝ) /
      ((Fintype.card K : ℝ) * (T : ℝ))) + (1 / ((T : ℝ) * (1 - γ))) *
        ∑ t : Fin T, npgErrTerm P r hγ₀ hγ₁ (stateActionDist P hγ₀ hγ₁ π_star μ)
          (fun k ↦ πParam k (θ_seq t.1 k)) (localScoreGrad πParam (θ_seq t.1)) (w_seq t) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ)) +
        (1 / ((T : ℝ) * (1 - γ))) * ∑ t : Fin T,
          npgErrTerm P r hγ₀ hγ₁ (stateActionDist P hγ₀ hγ₁ π_star μ)
            (fun k ↦ πParam k (θ_seq t.1 k)) (localScoreGrad πParam (θ_seq t.1)) (w_seq t) := by
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set L := Real.log (Fintype.card (GlobalAction A) : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast hA)
  set η_eff := Real.sqrt (2 * L / (δ * (Fintype.card K : ℝ) * W ^ 2 * (T : ℝ)))
  have hη_eff_pos : 0 < η_eff := Real.sqrt_pos.mpr (by positivity)
  have hbase := npg_regret_lemma_card_of_pos P r hγ₀ hγ₁ π_star μ πParam θ_seq w_seq
    hT hδ.le (mul_pos h1γ hη_eff_pos) hπ_init hπ_pos hθ_step hw_norm hsmooth
  dsimp only at hbase
  rw [mul_div_cancel_left₀ η_eff h1γ.ne'] at hbase
  have hbal := opt_stepsize_balance hL_pos hK hδ hW hT_pos h1γ
  refine ⟨by dsimp only at hbal; linarith, ?_⟩
  have hrad : 2 * δ * L / ((Fintype.card K : ℝ) * (T : ℝ)) ≤
      2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ) := by
    have hlog :=
      (discreteKLDiv_uniform_le_log_card (ProbabilityTheory.uniformPMF (GlobalAction A))).2
    have hden : 0 < (Fintype.card K : ℝ) * (T : ℝ) := by positivity
    calc
      2 * δ * L / ((Fintype.card K : ℝ) * (T : ℝ))
        ≤ 2 * δ * ((Fintype.card K : ℝ) * Real.log (maxActionCard A : ℝ)) /
            ((Fintype.card K : ℝ) * (T : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog (by positivity)) hden.le
      _ = 2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ) := by
          field_simp [hK.ne', hT_pos.ne']
  have hmul : (W / (1 - γ)) * Real.sqrt (2 * δ * L / ((Fintype.card K : ℝ) * (T : ℝ))) ≤
      (W / (1 - γ)) * Real.sqrt (2 * δ * Real.log (maxActionCard A : ℝ) / (T : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (div_nonneg hW.le h1γ.le)
  linarith

end NPGRegret

end Papers.arxiv_2109_11692
