module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin M. Smith and Margaret P. Chapman,
   "On Exponential Utility and Conditional Value-at-Risk as Risk-Averse Performance Criteria",
   arXiv:2108.01771 (v2, 2023), https://arxiv.org/abs/2108.01771.
   Original paper copyright (c) 2021 Kevin M. Smith and Margaret P. Chapman, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2108_01771.CVaROptimalControl

import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Order.Compact

/-!
# CVaR DP Verification (Theorem 1 Part 2), Remark 4 Deployment, and Upper Bound

This module completes the theoretical CVaR-optimal control analysis of Section III-B2 and III-B3
and the Supplementary Material Proof of Theorem 1 Part 2 in Smith and Chapman (`arXiv:2108.01771`):

1. **Conditional Tail Excess Expectation $\phi_t^\pi$ and Theorem 1 Part 2** (`supp_material.tex`
   lines 105–120, `main.tex` lines 381–383):
   defines `ControlSystemModel.augPhiFromEnd` ($\phi_{N-k}^\pi$), proves its base value at $t = N$,
   its one-step law-of-iterated-expectations recursion, lower-bound optimality $J_{N-k} \le
   \phi_{N-k}^\pi$ for all $\pi \in \Pi$, and attainment by the Borel-measurable selector policy
   $\pi^* = (\kappa_0, \dots, \kappa_{N-1})$, establishing
   $J_0(x, s) = J^*(x, s) = E_{x, s}^{\pi^*}(\max\{Z' - s, 0\})$ for all $(x, s) \in S \times
   \mathbb{R}$ (and in particular on $S \times \mathcal{Z}$).
2. **Outer Minimizer Attainment $s_{\alpha, x}^* \in [0, \bar{a}]$ and Remark 4 Policy Deployment**
   (`main.tex` lines 354–402, Eq. (12)):
   proves continuity of $s \mapsto s + \alpha^{-1} J_0(x, s)$, extracts $s_{\alpha, x}^* \in
   [0, \bar{a}]$ attaining $W_\alpha^*(x)$ and $J_\alpha^*(x)$, proves optimality of $\pi^*$
   deployed from $(x, s_{\alpha, x}^*)$ (and of `shiftAugPolicy (-sStar) π*` from $(x, 0)$),
   proves almost-sure forward invariance of realized thresholds $S_t \in \mathcal{Z} =
   [-\bar{a}, \bar{a}]$, and shows invariance under restricting policies to $S \times \mathcal{Z}$.
3. **Upper-Bound Method on $S$ (`main.tex` Section III-B3, Eq. (16), lines 405–417)**:
   proves both the bounded-below extended-real inequality and the bounded real inequality
   $J_\alpha^*(x) \le \inf_{\mu \in \Pi'} \mathrm{CVaR}_{\alpha, x}^\mu(Z) \le
   \underline{b} + \alpha^{-1} J'(x)$.
4. **Concrete Domain-Boundary Counterexample on $S \times [-\bar{a}, \bar{a}]$**:
   constructs an explicit `Assumption2` model (`cvarStateSetExitModel`) showing that transitioning
   from $(x, -\bar{a}) \in S \times \mathcal{Z}$ leaves $\mathcal{Z}$ with probability $1$,
   explaining why Algorithm 2 and Eq. (42) require real-valued thresholds
   $S \times \mathbb{R}$ when $s$ is unrestricted in $\mathcal{Z}$.

## Main declarations

* `Papers.arxiv_2108_01771.ControlSystemModel.augPhiFromEnd`,
  `Papers.arxiv_2108_01771.augPhiFromEnd_succ`,
  `Papers.arxiv_2108_01771.cvarDPFromEnd_le_augPhiFromEnd`: $\phi_t^\pi$ recursion and lower
  bound.
* `Papers.arxiv_2108_01771.augMarkovPolicy`,
  `Papers.arxiv_2108_01771.cvarTheorem1`: complete **Theorem 1** (Parts 1 & 2) under
  `Assumption2` with continuous `c` and `c_N`.
* `Papers.arxiv_2108_01771.exists_cvarThresholdMinimizer_and_remark4_optimal`: attained
  $s_{\alpha, x}^* \in [0, \bar{a}]$, Remark 4 optimality, and a.s. $S_t \in \mathcal{Z}$
  invariance.
* `Papers.arxiv_2108_01771.ControlSystemModel.optimalCVaRValueEReal_le_markov_le_riskNeutral`,
  `Papers.arxiv_2108_01771.ControlSystemModel.optimalCVaRValue_le_markov_le_riskNeutral`,
  `Papers.arxiv_2108_01771.ControlSystemModel.optimalCVaRValue_le_riskNeutral`: Section III-B3
  upper-bound inequality Eq. (16).
* `Papers.arxiv_2108_01771.cvarStateSetExitModel`,
  `Papers.arxiv_2108_01771.cvarStateSetExitModel_augTrajMeasure_exit`: counterexample for the
  $S \times [-\bar{a}, \bar{a}]$ domain restriction.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2108_01771

/-! ## Section III-B2 & Supplementary Material: Theorem 1 Part 2 Verification -/

section Theorem1Part2

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- Policy tail exceedance expectation `\phi_{N-k}^\pi(x, s) := E_{x, s}^\pi(\max\{Y_{N-k} - s,
0\})` under `augTrajFromEndKernel` (`supp_material.tex` lines 102, 113–116). -/
noncomputable def ControlSystemModel.augPhiFromEnd (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    (k : ℕ) (hk : k ≤ M.horizon) (x : S) (s : ℝ) : ℝ :=
  ∫ ω, max (M.augTailCostToGo k ω - s) 0 ∂(augTrajFromEndKernel M π hπ k hk (x, s))

@[grind =]
theorem ControlSystemModel.augPhiFromEnd_def (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    (k : ℕ) (hk : k ≤ M.horizon) (x : S) (s : ℝ) :
    M.augPhiFromEnd π hπ k hk x s =
      ∫ ω, max (M.augTailCostToGo k ω - s) 0 ∂(augTrajFromEndKernel M π hπ k hk (x, s)) := by rfl

/-- Base condition `\phi_N^\pi(x, s) = \max\{c_N'(x) - s, 0\}` (`main.tex` line 372). -/
@[simp]
theorem ControlSystemModel.augPhiFromEnd_zero (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    (hk : 0 ≤ M.horizon) (x : S) (s : ℝ) :
    M.augPhiFromEnd π hπ 0 hk x s = max (M.translatedTerminalCost x - s) 0 := by
  have hg0 : Measurable (fun ω : AugTrajectory S A 0 ↦ max (M.augTailCostToGo 0 ω - s) 0) :=
    ((M.measurable_augTailCostToGo 0).sub measurable_const).max measurable_const
  rw [augPhiFromEnd_def, integral_augTrajFromEndKernel_zero M π hπ hg0 x s]
  simp [augTailCostToGo_def, augToTrajectory_def, tailTranslatedCost_def]

/-- At `k = M.horizon`, `\phi_0^\pi(x, s) = E_{x, s}^\pi(\max\{Z' - s, 0\})`
(`main.tex` lines 381–383). -/
theorem ControlSystemModel.augPhiFromEnd_horizon (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) (s : ℝ) :
    M.augPhiFromEnd π hπ M.horizon le_rfl x s =
      ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0 ∂(augTrajMeasure M π hπ x s) := by rfl

private lemma integrable_max_augTailCostToGo_sub (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    (k : ℕ) (hk : k ≤ M.horizon) (x : S) (s : ℝ) :
    Integrable (fun ω : AugTrajectory S A k ↦ max (M.augTailCostToGo k ω - s) 0)
      (augTrajFromEndKernel M π hπ k hk (x, s)) := by
  have hm : Measurable (fun ω : AugTrajectory S A k ↦ max (M.augTailCostToGo k ω - s) 0) :=
    ((M.measurable_augTailCostToGo k).sub measurable_const).max measurable_const
  refine Integrable.of_mem_Icc (max (-s) 0)
    (max ((dBar - M.costLowerBound) * ((k : ℝ) + 1) - s) 0) hm.aemeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hb := M.tailTranslatedCost_bounds hM k (augToTrajectory k ω)
  rw [ControlSystemModel.augTailCostToGo_def]
  exact ⟨max_le_max_right 0 (by linarith [hb.1]), max_le_max_right 0 (by linarith [hb.2])⟩

/-- Slab bounds for `\phi_{N-k}^\pi(x, s)` under `M.HasUpperCostBound dBar`. -/
theorem ControlSystemModel.augPhiFromEnd_bounds (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    (k : ℕ) (hk : k ≤ M.horizon) (x : S) (s : ℝ) :
    max (-s) 0 ≤ M.augPhiFromEnd π hπ k hk x s ∧
      M.augPhiFromEnd π hπ k hk x s ≤ max (((k : ℝ) + 1) * (dBar - M.costLowerBound) - s) 0 := by
  have hint := integrable_max_augTailCostToGo_sub M hM π hπ k hk x s
  have h_lo : max (-s) 0 ≤ M.augPhiFromEnd π hπ k hk x s := by
    calc max (-s) 0
        = ∫ _ω, max (-s) 0 ∂(augTrajFromEndKernel M π hπ k hk (x, s)) := by simp [integral_const]
      _ ≤ M.augPhiFromEnd π hπ k hk x s := by
          refine integral_mono (integrable_const _) hint fun ω ↦ ?_
          have hb := M.tailTranslatedCost_bounds hM k (augToTrajectory k ω)
          rw [ControlSystemModel.augTailCostToGo_def]
          exact max_le_max_right 0 (by linarith [hb.1])
  have h_hi : M.augPhiFromEnd π hπ k hk x s ≤
      max (((k : ℝ) + 1) * (dBar - M.costLowerBound) - s) 0 := by
    calc M.augPhiFromEnd π hπ k hk x s
        ≤ ∫ _ω, max (((k : ℝ) + 1) * (dBar - M.costLowerBound) - s) 0
            ∂(augTrajFromEndKernel M π hπ k hk (x, s)) := by
          refine integral_mono hint (integrable_const _) fun ω ↦ ?_
          have hb := M.tailTranslatedCost_bounds hM k (augToTrajectory k ω)
          rw [ControlSystemModel.augTailCostToGo_def]
          exact max_le_max_right 0 (by linarith [hb.2])
      _ = max (((k : ℝ) + 1) * (dBar - M.costLowerBound) - s) 0 := by simp [integral_const]
  exact ⟨h_lo, h_hi⟩

/-- Joint Borel measurability of `(x, s) ↦ M.augPhiFromEnd π hπ k hk x s` on `S × ℝ`. -/
theorem ControlSystemModel.measurable_augPhiFromEnd (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    (k : ℕ) (hk : k ≤ M.horizon) :
    Measurable (fun q : S × ℝ ↦ M.augPhiFromEnd π hπ k hk q.1 q.2) := by
  let G : (S × ℝ) → AugTrajectory S A k → ℝ := fun q ω ↦ max (M.augTailCostToGo k ω - q.2) 0
  have hG : StronglyMeasurable (Function.uncurry G) :=
    (((M.measurable_augTailCostToGo k).comp measurable_snd).sub
      (measurable_snd.comp measurable_fst)).max measurable_const |>.stronglyMeasurable
  exact hG.integral_kernel_prod_right.measurable

/-- One-step recursion for `\phi_{N-(k+1)}^\pi` (`main.tex` line 373). -/
theorem augPhiFromEnd_succ (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    {k : ℕ} (hk : k + 1 ≤ M.horizon) (x : S) (s : ℝ) :
    M.augPhiFromEnd π hπ (k + 1) hk x s =
      ∫ u, ∫ w, M.augPhiFromEnd π hπ k (Nat.le_of_succ_le hk)
          (M.dynamics x u w) (s - M.translatedStageCost x u)
        ∂(M.disturbanceKernel (x, u)) ∂(π (M.horizon - (k + 1)) (x, s)) := by
  let g : AugTrajectory S A (k + 1) → ℝ := fun ω ↦ max (M.augTailCostToGo (k + 1) ω - s) 0
  have hg_meas : Measurable g :=
    ((M.measurable_augTailCostToGo (k + 1)).sub measurable_const).max measurable_const
  have hg_bdd : ∃ C : ℝ, ∀ ω, |g ω| ≤ C := by
    refine ⟨max ((dBar - M.costLowerBound) * (((k + 1 : ℕ) : ℝ) + 1) - s) 0, fun ω ↦ ?_⟩
    have hb := M.tailTranslatedCost_bounds hM (k + 1) (augToTrajectory (k + 1) ω)
    dsimp only [g]
    rw [ControlSystemModel.augTailCostToGo_def]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le_max_right 0 (by linarith [hb.2])
  rw [ControlSystemModel.augPhiFromEnd_def,
    integral_augTrajFromEndKernel_succ M π hπ hk hg_meas hg_bdd x s]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  have h_eq : (fun ω' : AugTrajectory S A k ↦
      g ((augTrajSuccEquiv S A k).symm ((x, s, u), ω'))) =
      fun ω' : AugTrajectory S A k ↦
        max (M.augTailCostToGo k ω' - (s - M.translatedStageCost x u)) 0 := by
    ext ω'
    dsimp only [g]
    rw [M.augTailCostToGo_succ]
    ring_nf
  rw [h_eq]
  rfl

/-- **Theorem 1 Part 2 Lower Bound** (`main.tex` lines 381–383): under `M.HasUpperCostBound
dBar` and measurable DP iterates, `J_{N-k}(x, s) ≤ \phi_{N-k}^\pi(x, s)` for every policy
`π ∈ Π` and every `(x, s) ∈ S × ℝ`. -/
theorem cvarDPFromEnd_le_augPhiFromEnd (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) :
    ∀ {k : ℕ} (hk : k ≤ M.horizon),
      (∀ j < k, ∀ r : ℝ, Measurable (fun y : S ↦ M.cvarDPFromEnd j y r)) →
      (∀ j < k, ∀ y : S, ∀ r : ℝ,
        max (-r) 0 ≤ M.cvarDPFromEnd j y r ∧
          M.cvarDPFromEnd j y r ≤ max (((j : ℝ) + 1) * (dBar - M.costLowerBound) - r) 0) →
      ∀ x : S, ∀ s : ℝ, M.cvarDPFromEnd k x s ≤ M.augPhiFromEnd π hπ k hk x s
  | 0, hk, _, _, x, s => by
    rw [ControlSystemModel.cvarDPFromEnd_zero, M.augPhiFromEnd_zero]
  | k + 1, hk, hMeas, hBnds, x, s => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    have ht : M.horizon - (k + 1) < M.horizon := by omega
    have h_ih := cvarDPFromEnd_le_augPhiFromEnd M hM π hπ hk_le
      (fun j hj ↦ hMeas j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hBnds j (Nat.lt_succ_of_lt hj))
    have h_k_meas : ∀ r : ℝ, Measurable (fun y : S ↦ M.cvarDPFromEnd k y r) :=
      hMeas k (Nat.lt_succ_self k)
    have h_k_bnds := hBnds k (Nat.lt_succ_self k)
    have h_phi_meas : Measurable (fun q : S × ℝ ↦ M.augPhiFromEnd π hπ k hk_le q.1 q.2) :=
      M.measurable_augPhiFromEnd π hπ k hk_le
    let hi_bound : ℝ := max ((((k + 1 : ℕ) : ℝ) + 1) * (dBar - M.costLowerBound) - s) 0
    have h_step_le : ∀ u : A,
        M.cvarStepOp (M.cvarDPFromEnd k) x s u ≤
          ∫ w, M.augPhiFromEnd π hπ k hk_le (M.dynamics x u w) (s - M.translatedStageCost x u)
            ∂(M.disturbanceKernel (x, u)) := fun u ↦ by
      let r : ℝ := s - M.translatedStageCost x u
      have hm1 : Measurable (fun w : D ↦ M.cvarDPFromEnd k (M.dynamics x u w) r) :=
        (h_k_meas r).comp (M.measurable_dynamics_right x u)
      have hm2 : Measurable (fun w : D ↦ M.augPhiFromEnd π hπ k hk_le (M.dynamics x u w) r) :=
        h_phi_meas.comp ((M.measurable_dynamics_right x u).prodMk measurable_const)
      have hi1 : Integrable (fun w : D ↦ M.cvarDPFromEnd k (M.dynamics x u w) r)
          (M.disturbanceKernel (x, u)) :=
        Integrable.of_mem_Icc (max (-r) 0)
          (max (((k : ℝ) + 1) * (dBar - M.costLowerBound) - r) 0)
          hm1.aemeasurable (Eventually.of_forall fun w ↦ h_k_bnds _ r)
      have hi2 : Integrable (fun w : D ↦ M.augPhiFromEnd π hπ k hk_le (M.dynamics x u w) r)
          (M.disturbanceKernel (x, u)) :=
        Integrable.of_mem_Icc (max (-r) 0)
          (max (((k : ℝ) + 1) * (dBar - M.costLowerBound) - r) 0)
          hm2.aemeasurable (Eventually.of_forall fun w ↦ M.augPhiFromEnd_bounds hM π hπ k hk_le _ r)
      exact integral_mono hi1 hi2 fun w ↦ h_ih (M.dynamics x u w) r
    have h_bdd : BddBelow (Set.range (M.cvarStepOp (M.cvarDPFromEnd k) x s)) := by
      refine ⟨max (-s) 0, ?_⟩
      rintro _ ⟨u, rfl⟩
      let r : ℝ := s - M.translatedStageCost x u
      have hm1 : Measurable (fun w : D ↦ M.cvarDPFromEnd k (M.dynamics x u w) r) :=
        (h_k_meas r).comp (M.measurable_dynamics_right x u)
      have hi1 : Integrable (fun w : D ↦ M.cvarDPFromEnd k (M.dynamics x u w) r)
          (M.disturbanceKernel (x, u)) :=
        Integrable.of_mem_Icc (max (-r) 0)
          (max (((k : ℝ) + 1) * (dBar - M.costLowerBound) - r) 0)
          hm1.aemeasurable (Eventually.of_forall fun w ↦ h_k_bnds _ r)
      have h_lo_r : max (-s) 0 ≤ max (-r) 0 :=
        max_le_max_right 0 (by dsimp only [r]; linarith [M.translatedStageCost_nonneg x u])
      calc max (-s) 0 ≤ max (-r) 0 := h_lo_r
        _ = ∫ _w : D, max (-r) 0 ∂(M.disturbanceKernel (x, u)) := by simp [integral_const]
        _ ≤ M.cvarStepOp (M.cvarDPFromEnd k) x s u :=
            integral_mono (integrable_const _) hi1 fun w ↦ (h_k_bnds _ r).1
    have h_pt_le : ∀ u : A, M.cvarDPFromEnd (k + 1) x s ≤
        ∫ w, M.augPhiFromEnd π hπ k hk_le (M.dynamics x u w) (s - M.translatedStageCost x u)
          ∂(M.disturbanceKernel (x, u)) := fun u ↦
      (ciInf_le h_bdd u).trans (h_step_le u)
    have h_outer_meas : Measurable (fun u : A ↦
        ∫ w, M.augPhiFromEnd π hπ k hk_le (M.dynamics x u w) (s - M.translatedStageCost x u)
          ∂(M.disturbanceKernel (x, u))) := by
      let G : A → D → ℝ := fun u w ↦
        M.augPhiFromEnd π hπ k hk_le (M.dynamics x u w) (s - M.translatedStageCost x u)
      have hG_meas : Measurable (Function.uncurry G) := by
        have h_dyn : Measurable (fun q : A × D ↦ M.dynamics x q.1 q.2) :=
          M.measurable_dynamics.comp
            (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
        have h_s : Measurable (fun q : A × D ↦ s - M.translatedStageCost x q.1) :=
          measurable_const.sub
            (M.measurable_translatedStageCost.comp (measurable_const.prodMk measurable_fst))
        exact h_phi_meas.comp (h_dyn.prodMk h_s)
      let K_dist : Kernel A D :=
        M.disturbanceKernel.comap (fun u : A ↦ (x, u)) (measurable_const.prodMk measurable_id)
      exact hG_meas.stronglyMeasurable.integral_kernel_prod_right (κ := K_dist) |>.measurable
    have h_outer_bnds : ∀ u : A,
        max (-s) 0 ≤
          ∫ w, M.augPhiFromEnd π hπ k hk_le (M.dynamics x u w) (s - M.translatedStageCost x u)
            ∂(M.disturbanceKernel (x, u)) ∧
          ∫ w, M.augPhiFromEnd π hπ k hk_le (M.dynamics x u w) (s - M.translatedStageCost x u)
            ∂(M.disturbanceKernel (x, u)) ≤ hi_bound := fun u ↦ by
      let r : ℝ := s - M.translatedStageCost x u
      have hm2 : Measurable (fun w : D ↦ M.augPhiFromEnd π hπ k hk_le (M.dynamics x u w) r) :=
        h_phi_meas.comp ((M.measurable_dynamics_right x u).prodMk measurable_const)
      have hi2 : Integrable (fun w : D ↦ M.augPhiFromEnd π hπ k hk_le (M.dynamics x u w) r)
          (M.disturbanceKernel (x, u)) :=
        Integrable.of_mem_Icc (max (-r) 0)
          (max (((k : ℝ) + 1) * (dBar - M.costLowerBound) - r) 0)
          hm2.aemeasurable (Eventually.of_forall fun w ↦ M.augPhiFromEnd_bounds hM π hπ k hk_le _ r)
      have h_lo_r : max (-s) 0 ≤ max (-r) 0 :=
        max_le_max_right 0 (by dsimp only [r]; linarith [M.translatedStageCost_nonneg x u])
      have h_hi_r : max (((k : ℝ) + 1) * (dBar - M.costLowerBound) - r) 0 ≤ hi_bound := by
        refine max_le_max_right 0 ?_
        dsimp only [r, hi_bound]
        push_cast
        linarith [M.translatedStageCost_le hM x u]
      refine ⟨?_, ?_⟩
      · calc max (-s) 0 ≤ max (-r) 0 := h_lo_r
          _ = ∫ _w : D, max (-r) 0 ∂(M.disturbanceKernel (x, u)) := by simp [integral_const]
          _ ≤ ∫ w, M.augPhiFromEnd π hπ k hk_le (M.dynamics x u w) r
                ∂(M.disturbanceKernel (x, u)) :=
              integral_mono (integrable_const _) hi2 fun w ↦
                (M.augPhiFromEnd_bounds hM π hπ k hk_le _ r).1
      · calc ∫ w, M.augPhiFromEnd π hπ k hk_le (M.dynamics x u w) r
              ∂(M.disturbanceKernel (x, u))
            ≤ ∫ _w : D, max (((k : ℝ) + 1) * (dBar - M.costLowerBound) - r) 0
                ∂(M.disturbanceKernel (x, u)) :=
              integral_mono hi2 (integrable_const _) fun w ↦
                (M.augPhiFromEnd_bounds hM π hπ k hk_le _ r).2
          _ = max (((k : ℝ) + 1) * (dBar - M.costLowerBound) - r) 0 := by simp [integral_const]
          _ ≤ hi_bound := h_hi_r
    have : IsMarkovKernel (π (M.horizon - (k + 1))) := hπ _ ht
    have h_outer_int : Integrable (fun u : A ↦
        ∫ w, M.augPhiFromEnd π hπ k hk_le (M.dynamics x u w) (s - M.translatedStageCost x u)
          ∂(M.disturbanceKernel (x, u))) (π (M.horizon - (k + 1)) (x, s)) :=
      Integrable.of_mem_Icc (max (-s) 0) hi_bound h_outer_meas.aemeasurable
        (Eventually.of_forall h_outer_bnds)
    rw [augPhiFromEnd_succ M hM π hπ hk x s]
    calc M.cvarDPFromEnd (k + 1) x s
        = ∫ _u : A, M.cvarDPFromEnd (k + 1) x s ∂(π (M.horizon - (k + 1)) (x, s)) := by
          simp [integral_const]
      _ ≤ ∫ u, ∫ w, M.augPhiFromEnd π hπ k hk_le (M.dynamics x u w)
            (s - M.translatedStageCost x u) ∂(M.disturbanceKernel (x, u))
            ∂(π (M.horizon - (k + 1)) (x, s)) :=
          integral_mono (integrable_const _) h_outer_int h_pt_le

/-- Deterministic Borel-measurable augmented policy constructed from selector functions
`\kappa_t : S × \mathbb{R} \to A` (`main.tex` line 382). -/
noncomputable def augMarkovPolicy (M : ControlSystemModel S A D) [Nonempty A]
    (κ : ℕ → S × ℝ → A) (hκ : ∀ t < M.horizon, Measurable (κ t)) : AugPolicy S A :=
  fun t ↦
    if ht : t < M.horizon then Kernel.deterministic (κ t) (hκ t ht)
    else Kernel.const (S × ℝ) (Measure.dirac (Classical.arbitrary A))

/-- `augMarkovPolicy` belongs to the measurable augmented policy class `\Pi`. -/
theorem isMeasurableAugPolicy_augMarkovPolicy (M : ControlSystemModel S A D) [Nonempty A]
    (κ : ℕ → S × ℝ → A) (hκ : ∀ t < M.horizon, Measurable (κ t)) :
    IsMeasurableAugPolicy M.horizon (augMarkovPolicy M κ hκ) := by
  intro t (ht : t < M.horizon)
  simp only [augMarkovPolicy, ht, ↓reduceDIte]
  infer_instance

/-- Evaluation of `augMarkovPolicy M κ hκ t` for `t < M.horizon`. -/
theorem augMarkovPolicy_apply_of_lt (M : ControlSystemModel S A D) [Nonempty A]
    (κ : ℕ → S × ℝ → A) (hκ : ∀ t < M.horizon, Measurable (κ t))
    {t : ℕ} (ht : t < M.horizon) (x : S) (s : ℝ) :
    augMarkovPolicy M κ hκ t (x, s) = Measure.dirac (κ t (x, s)) := by
  simp only [augMarkovPolicy, (ht : t < M.horizon), ↓reduceDIte]
  exact Kernel.deterministic_apply (hκ t ht) (x, s)

/-- Under a Bellman selector `\kappa_t`, the policy value `\phi_{N-k}^{\pi^*}` equals
`M.cvarDPFromEnd k` identically on `S × \mathbb{R}` (`main.tex` lines 381–383). -/
theorem augPhiFromEnd_augMarkovPolicy_eq_cvarDPFromEnd (M : ControlSystemModel S A D)
    [Nonempty A] [MeasurableSingletonClass A]
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    (κ : ℕ → S × ℝ → A) (hκ : ∀ t < M.horizon, Measurable (κ t))
    (hsel : ∀ t < M.horizon, ∀ x : S, ∀ s : ℝ,
      M.cvarDPValue t x s = M.cvarDPActionValue t x s (κ t (x, s))) :
    ∀ {k : ℕ} (hk : k ≤ M.horizon) (x : S) (s : ℝ),
      M.augPhiFromEnd (augMarkovPolicy M κ hκ)
          (isMeasurableAugPolicy_augMarkovPolicy M κ hκ) k hk x s =
        M.cvarDPFromEnd k x s
  | 0, hk, x, s => M.augPhiFromEnd_zero _ _ hk x s
  | k + 1, hk, x, s => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    have ht : M.horizon - (k + 1) < M.horizon := by omega
    have h_ih := augPhiFromEnd_augMarkovPolicy_eq_cvarDPFromEnd M hM κ hκ hsel hk_le
    rw [augPhiFromEnd_succ M hM _ _ hk x s,
      augMarkovPolicy_apply_of_lt M κ hκ ht x s, integral_dirac]
    have h_congr : (fun w : D ↦ M.augPhiFromEnd (augMarkovPolicy M κ hκ)
          (isMeasurableAugPolicy_augMarkovPolicy M κ hκ) k hk_le
          (M.dynamics x (κ (M.horizon - (k + 1)) (x, s)) w)
          (s - M.translatedStageCost x (κ (M.horizon - (k + 1)) (x, s)))) =
        fun w : D ↦ M.cvarDPFromEnd k
          (M.dynamics x (κ (M.horizon - (k + 1)) (x, s)) w)
          (s - M.translatedStageCost x (κ (M.horizon - (k + 1)) (x, s))) :=
      funext fun w ↦ h_ih _ _
    rw [h_congr]
    have hstep := hsel (M.horizon - (k + 1)) ht x s
    have hsub1 : M.horizon - (M.horizon - (k + 1)) = k + 1 := by omega
    have hsub2 : M.horizon - (M.horizon - (k + 1) + 1) = k := by omega
    have hval : M.cvarDPValue (M.horizon - (k + 1) + 1) = M.cvarDPFromEnd k := by
      ext y r
      simp [ControlSystemModel.cvarDPValue_def, hsub2]
    simp only [ControlSystemModel.cvarDPValue_def, ControlSystemModel.cvarDPActionValue_def,
      hsub1, hval] at hstep
    change M.cvarStepOp (M.cvarDPFromEnd k) x s (κ (M.horizon - (k + 1)) (x, s)) =
      M.cvarDPFromEnd (k + 1) x s
    exact hstep.symm

/-- **Complete Theorem 1 (Analysis of Algorithm 2)** (`main.tex` lines 381–383,
`supp_material.tex` lines 105–120): under Assumption 2 with continuous `c` and `c_N`:
1. Every `J_t` is jointly continuous on `S × \mathbb{R}` and bounded on `S × \mathcal{Z}`;
2. For every `t < N`, there exists a Borel-measurable selector `\kappa_t : S × \mathbb{R} \to A`
   attaining `J_t(x, s) = v_{t+1}(x, s, \kappa_t(x, s))` for all `(x, s) \in S × \mathbb{R}`;
3. Setting `\pi^* := (\kappa_0, \dots, \kappa_{N-1}) \in \Pi`, for every `(x, s) \in S ×
   \mathbb{R}` (and hence every `(x, s) \in S × \mathcal{Z}`),
   `J_0(x, s) = J^*(x, s) = E_{x, s}^{\pi^*}(\max\{Z' - s, 0\})`. -/
theorem cvarTheorem1 (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost) :
    (∀ t : ℕ, Continuous (Function.uncurry (M.cvarDPValue t)) ∧
      ∀ x : S, ∀ s ∈ M.cvarStateSet dBar,
        0 ≤ M.cvarDPValue t x s ∧ M.cvarDPValue t x s ≤ 2 * M.cumCostSpan dBar) ∧
    ∃ (κ : ℕ → S × ℝ → A) (hκ : ∀ t : ℕ, Measurable (κ t)),
      (∀ t < M.horizon, ∀ x : S, ∀ s : ℝ,
        M.cvarDPValue t x s = M.cvarDPActionValue t x s (κ t (x, s))) ∧
      let πStar := augMarkovPolicy M κ (fun t _ ↦ hκ t)
      let hπStar := isMeasurableAugPolicy_augMarkovPolicy M κ (fun t _ ↦ hκ t)
      ∀ x : S, ∀ s : ℝ,
        M.cvarDPValue 0 x s = M.cvarInnerValue x s ∧
          M.cvarInnerValue x s =
            ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0
              ∂(augTrajMeasure M πStar hπStar x s) := by
  have hPart1 := fun t ↦ cvarDPValue_continuous_and_boundedOn_cvarStateSet M hAssump
    hc_cont hcN_cont t
  obtain ⟨κ, hκ, hsel⟩ := exists_cvarDP_selector_of_assumption2 M hAssump hc_cont hcN_cont
  have hAll := cvarDPFromEnd_continuous_and_bounds M hAssump hc_cont hcN_cont
  have hMeas : ∀ j < M.horizon, ∀ r : ℝ, Measurable (fun y : S ↦ M.cvarDPFromEnd j y r) :=
    fun j _ r ↦ ((hAll j).1.comp (continuous_id.prodMk continuous_const)).measurable
  have hBnds : ∀ j < M.horizon, ∀ y : S, ∀ r : ℝ,
      max (-r) 0 ≤ M.cvarDPFromEnd j y r ∧
        M.cvarDPFromEnd j y r ≤ max (((j : ℝ) + 1) * (dBar - M.costLowerBound) - r) 0 :=
    fun j _ y r ↦ (hAll j).2 y r
  refine ⟨hPart1, κ, hκ, hsel, fun x s ↦ ?_⟩
  let πStar := augMarkovPolicy M κ (fun t _ ↦ hκ t)
  let hπStar := isMeasurableAugPolicy_augMarkovPolicy M κ (fun t _ ↦ hκ t)
  have h_eq_star : M.cvarDPValue 0 x s =
      ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0 ∂(augTrajMeasure M πStar hπStar x s) := by
    rw [ControlSystemModel.cvarDPValue_def, Nat.sub_zero,
      ← augPhiFromEnd_augMarkovPolicy_eq_cvarDPFromEnd M hAssump.hasUpperCostBound
        κ (fun t _ ↦ hκ t) hsel le_rfl x s]
    rfl
  have h_le_inner : M.cvarDPValue 0 x s ≤ M.cvarInnerValue x s := by
    rw [ControlSystemModel.cvarInnerValue_def, ControlSystemModel.cvarInnerValueAt_def]
    refine le_ciInf fun p ↦ ?_
    exact cvarDPFromEnd_le_augPhiFromEnd M hAssump.hasUpperCostBound p.1 p.2 le_rfl
      hMeas hBnds x s
  have h_inner_le : M.cvarInnerValue x s ≤
      ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0 ∂(augTrajMeasure M πStar hπStar x s) := by
    rw [ControlSystemModel.cvarInnerValue_def, ControlSystemModel.cvarInnerValueAt_def]
    have h_bdd : BddBelow (Set.range fun p :
          {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π} ↦
          ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0 ∂(augTrajMeasure M p.1 p.2 x s)) :=
      ⟨0, by rintro _ ⟨p, rfl⟩; exact integral_nonneg fun _ ↦ le_max_right _ _⟩
    exact ciInf_le h_bdd ⟨πStar, hπStar⟩
  have h_inner_eq : M.cvarDPValue 0 x s = M.cvarInnerValue x s :=
    le_antisymm h_le_inner (h_inner_le.trans_eq h_eq_star.symm)
  exact ⟨h_inner_eq, h_inner_eq.symm.trans h_eq_star⟩

end Theorem1Part2

/-! ## Section III-B2: Outer Minimizer Attainment and Remark 4 Policy Deployment -/

section Remark4AndInvariance

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- Consistency of realized augmented thresholds `S_t` along an augmented trajectory
starting at `s₀`. -/
private def IsValidThresholdSeq (M : ControlSystemModel S A D) :
    {k : ℕ} → ℝ → AugTrajectory S A k → Prop
  | 0, s₀, ω => ω.2.2 = s₀
  | k + 1, s₀, ω =>
      (∀ t : Fin (k + 1),
        (ω.1 t).2.1 = s₀ - ∑ j : Fin (k + 1),
          if (j : ℕ) < (t : ℕ) then M.translatedStageCost (ω.1 j).1 (ω.1 j).2.2 else 0) ∧
      ω.2.2 = s₀ - ∑ j : Fin (k + 1), M.translatedStageCost (ω.1 j).1 (ω.1 j).2.2

private lemma measurableSet_isValidThresholdSeq (M : ControlSystemModel S A D) :
    ∀ (k : ℕ) (s₀ : ℝ), MeasurableSet {ω : AugTrajectory S A k | IsValidThresholdSeq M s₀ ω}
  | 0, s₀ => measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
  | k + 1, s₀ => by
    have h1 : ∀ t : Fin (k + 1), MeasurableSet {ω : AugTrajectory S A (k + 1) |
        (ω.1 t).2.1 = s₀ - ∑ j : Fin (k + 1),
          if (j : ℕ) < (t : ℕ) then M.translatedStageCost (ω.1 j).1 (ω.1 j).2.2 else 0} := by
      intro t
      have hm_lhs : Measurable (fun ω : AugTrajectory S A (k + 1) ↦ (ω.1 t).2.1) :=
        ((measurable_pi_apply t).comp measurable_fst).snd.fst
      have hm_rhs : Measurable (fun ω : AugTrajectory S A (k + 1) ↦ s₀ - ∑ j : Fin (k + 1),
          if (j : ℕ) < (t : ℕ) then M.translatedStageCost (ω.1 j).1 (ω.1 j).2.2 else 0) := by
        refine measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
        by_cases hj : (j : ℕ) < (t : ℕ)
        · simp only [hj, ↓reduceIte]
          have hjt : Measurable (fun ω : AugTrajectory S A (k + 1) ↦ ω.1 j) :=
            (measurable_pi_apply j).comp measurable_fst
          exact M.measurable_translatedStageCost.comp (hjt.fst.prodMk hjt.snd.snd)
        · simp only [hj, ↓reduceIte, measurable_const]
      exact measurableSet_eq_fun hm_lhs hm_rhs
    have h2 : MeasurableSet {ω : AugTrajectory S A (k + 1) |
        ω.2.2 = s₀ - ∑ j : Fin (k + 1), M.translatedStageCost (ω.1 j).1 (ω.1 j).2.2} := by
      have hm_lhs : Measurable (fun ω : AugTrajectory S A (k + 1) ↦ ω.2.2) :=
        measurable_snd.comp measurable_snd
      have hm_rhs : Measurable (fun ω : AugTrajectory S A (k + 1) ↦
          s₀ - ∑ j : Fin (k + 1), M.translatedStageCost (ω.1 j).1 (ω.1 j).2.2) := by
        refine measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
        have hjt : Measurable (fun ω : AugTrajectory S A (k + 1) ↦ ω.1 j) :=
          (measurable_pi_apply j).comp measurable_fst
        exact M.measurable_translatedStageCost.comp (hjt.fst.prodMk hjt.snd.snd)
      exact measurableSet_eq_fun hm_lhs hm_rhs
    have hset : {ω : AugTrajectory S A (k + 1) | IsValidThresholdSeq M s₀ ω} =
        (⋂ t : Fin (k + 1), {ω : AugTrajectory S A (k + 1) |
          (ω.1 t).2.1 = s₀ - ∑ j : Fin (k + 1),
            if (j : ℕ) < (t : ℕ) then M.translatedStageCost (ω.1 j).1 (ω.1 j).2.2 else 0}) ∩
        {ω : AugTrajectory S A (k + 1) |
          ω.2.2 = s₀ - ∑ j : Fin (k + 1), M.translatedStageCost (ω.1 j).1 (ω.1 j).2.2} := by
      ext ω
      dsimp only [IsValidThresholdSeq]
      simp [Set.mem_iInter]
    rw [hset]
    exact (MeasurableSet.iInter h1).inter h2

private lemma isValidThresholdSeq_succ (M : ControlSystemModel S A D) (k : ℕ)
    (x : S) (s₀ : ℝ) (u : A) {ω' : AugTrajectory S A k}
    (hω' : IsValidThresholdSeq M (s₀ - M.translatedStageCost x u) ω') :
    IsValidThresholdSeq M s₀ ((augTrajSuccEquiv S A k).symm ((x, s₀, u), ω')) := by
  cases k with
  | zero =>
    dsimp only [IsValidThresholdSeq] at hω' ⊢
    refine ⟨fun t ↦ ?_, ?_⟩
    · fin_cases t
      simp [augTrajSuccEquiv_symm_apply]
    · rw [Fin.sum_univ_one]
      simp only [augTrajSuccEquiv_symm_apply, Fin.cons_zero]
      exact hω'
  | succ m =>
    dsimp only [IsValidThresholdSeq] at hω' ⊢
    refine ⟨fun t ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun i ↦ ?_) t
      · simp [augTrajSuccEquiv_symm_apply]
      · rw [Fin.sum_univ_succ]
        have hi := hω'.1 i
        simp only [augTrajSuccEquiv_symm_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
          Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Nat.succ_lt_succ_iff] at hi ⊢
        linarith
    · rw [Fin.sum_univ_succ]
      have h2 := hω'.2
      simp only [augTrajSuccEquiv_symm_apply, Fin.cons_zero, Fin.cons_succ] at h2 ⊢
      linarith

private lemma augTrajFromEndKernel_ae_validThresholdSeq (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) :
    ∀ {k : ℕ} (hk : k ≤ M.horizon) (x : S) (s₀ : ℝ),
      ∀ᵐ ω ∂(augTrajFromEndKernel M π hπ k hk (x, s₀)), IsValidThresholdSeq M s₀ ω
  | 0, hk, x, s₀ => by
    dsimp only [augTrajFromEndKernel, augTrajFromEndBundle]
    rw [Kernel.deterministic_apply, ae_dirac_iff (measurableSet_isValidThresholdSeq M 0 s₀)]
    rfl
  | k + 1, hk, x, s₀ => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    let V : Set (AugTrajectory S A (k + 1)) := {ω | IsValidThresholdSeq M s₀ ω}
    have hV : MeasurableSet V := measurableSet_isValidThresholdSeq M (k + 1) s₀
    have h_ae : (augTrajFromEndKernel M π hπ (k + 1) hk (x, s₀)) Vᶜ = 0 := by
      let g : AugTrajectory S A (k + 1) → ℝ≥0∞ := Vᶜ.indicator (fun _ ↦ 1)
      have hg : Measurable g := measurable_const.indicator hV.compl
      rw [← lintegral_indicator_one hV.compl]
      change ∫⁻ ω, g ω ∂(augTrajFromEndKernel M π hπ (k + 1) hk (x, s₀)) = 0
      rw [lintegral_augTrajFromEndKernel_succ M π hπ hk hg]
      have h_inner_zero : ∀ (u : A) (w : D),
          ∫⁻ ω', g ((augTrajSuccEquiv S A k).symm ((x, s₀, u), ω'))
            ∂(augTrajFromEndKernel M π hπ k hk_le
              (M.dynamics x u w, s₀ - M.translatedStageCost x u)) = 0 := fun u w ↦ by
        have h_ae_k := augTrajFromEndKernel_ae_validThresholdSeq M π hπ hk_le
          (M.dynamics x u w) (s₀ - M.translatedStageCost x u)
        refine lintegral_eq_zero_of_ae_eq_zero (h_ae_k.mono fun ω' hω' ↦ ?_)
        have hmem : (augTrajSuccEquiv S A k).symm ((x, s₀, u), ω') ∈ V :=
          isValidThresholdSeq_succ M k x s₀ u hω'
        change Vᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞))
          ((augTrajSuccEquiv S A k).symm ((x, s₀, u), ω')) = 0
        exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) _
      have h_mid : ∀ u : A,
          (∫⁻ w, ∫⁻ ω', g ((augTrajSuccEquiv S A k).symm ((x, s₀, u), ω'))
            ∂(augTrajFromEndKernel M π hπ k hk_le
              (M.dynamics x u w, s₀ - M.translatedStageCost x u))
            ∂(M.disturbanceKernel (x, u))) = 0 := fun u ↦ by
        have hfun : (fun w : D ↦ ∫⁻ ω', g ((augTrajSuccEquiv S A k).symm ((x, s₀, u), ω'))
            ∂(augTrajFromEndKernel M π hπ k hk_le
              (M.dynamics x u w, s₀ - M.translatedStageCost x u))) = fun _ ↦ (0 : ℝ≥0∞) :=
          funext (h_inner_zero u)
        rw [hfun, lintegral_zero]
      have hfun2 : (fun u : A ↦ ∫⁻ w, ∫⁻ ω', g ((augTrajSuccEquiv S A k).symm ((x, s₀, u), ω'))
          ∂(augTrajFromEndKernel M π hπ k hk_le
            (M.dynamics x u w, s₀ - M.translatedStageCost x u))
          ∂(M.disturbanceKernel (x, u))) = fun _ ↦ (0 : ℝ≥0∞) :=
        funext h_mid
      change ∫⁻ u, (∫⁻ w, ∫⁻ ω', g ((augTrajSuccEquiv S A k).symm ((x, s₀, u), ω'))
          ∂(augTrajFromEndKernel M π hπ k hk_le
            (M.dynamics x u w, s₀ - M.translatedStageCost x u))
          ∂(M.disturbanceKernel (x, u))) ∂(π (M.horizon - (k + 1)) (x, s₀)) = 0
      rw [hfun2, lintegral_zero]
    exact ae_iff.mpr h_ae

private lemma isValidThresholdSeq_mem_cvarStateSet (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) [Nonempty S] {s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Icc 0 (M.cumCostSpan dBar)) :
    ∀ {k : ℕ} (_hk : k ≤ M.horizon) (ω : AugTrajectory S A k),
      IsValidThresholdSeq M s₀ ω →
      (∀ t : Fin k, (ω.1 t).2.1 ∈ M.cvarStateSet dBar) ∧ ω.2.2 ∈ M.cvarStateSet dBar
  | 0, _, ω, hω => by
    refine ⟨fun t ↦ Fin.elim0 t, ?_⟩
    dsimp only [IsValidThresholdSeq] at hω
    rw [hω, ControlSystemModel.cvarStateSet_def]
    exact ⟨(neg_nonpos.mpr (M.cumCostSpan_nonneg hM)).trans hs₀.1, hs₀.2⟩
  | m + 1, hm, ω, hω => by
    dsimp only [IsValidThresholdSeq] at hω
    refine ⟨fun t ↦ ?_, ?_⟩
    · rw [hω.1 t]
      have h_eq : (∑ j : Fin (m + 1), if (j : ℕ) < (t : ℕ) then
            M.translatedStageCost (ω.1 j).1 (ω.1 j).2.2 else 0) =
          ∑ i : Fin t.1, M.translatedStageCost
            (ω.1 ⟨i.1, Nat.lt_trans i.isLt t.isLt⟩).1
            (ω.1 ⟨i.1, Nat.lt_trans i.isLt t.isLt⟩).2.2 := by
        let f : Fin (m + 1) → ℝ := fun j ↦ M.translatedStageCost (ω.1 j).1 (ω.1 j).2.2
        have h_ite : (∑ j : Fin (m + 1), if (j : ℕ) < (t : ℕ) then f j else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ (j : ℕ) < (t : ℕ)), f j := by
          rw [← Finset.sum_filter]
        rw [h_ite]
        refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          ?_ ?_ ?_ ?_
        · intro _ _
          exact Finset.mem_univ _
        · intro j₁ _ j₂ _ heq
          exact Fin.ext (Fin.mk.inj heq)
        · intro i _
          refine ⟨⟨i.1, Nat.lt_trans i.isLt t.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
        · intro j _
          rfl
      rw [h_eq]
      exact M.cvarState_mem_cvarStateSet_of_init_Icc hM hs₀
        (Nat.le_of_lt (Nat.lt_of_lt_of_le t.isLt hm))
        (fun i ↦ ((ω.1 ⟨i.1, Nat.lt_trans i.isLt t.isLt⟩).1,
          (ω.1 ⟨i.1, Nat.lt_trans i.isLt t.isLt⟩).2.2))
    · rw [hω.2]
      exact M.cvarState_mem_cvarStateSet_of_init_Icc hM hs₀ hm
        (fun t ↦ ((ω.1 t).1, (ω.1 t).2.2))

/-- **Almost-Sure Forward Invariance of $S_t \in \mathcal{Z}$** (`main.tex` lines 348, 395–400):
when initialized at `(x, s₀)` with `s₀ ∈ [0, \bar{a}]`, every realized coordinate `S_t` (for
`t < N`) and terminal coordinate `S_N` under `augTrajMeasure M π hπ x s₀` remains inside
`\mathcal{Z} = [-\bar{a}, \bar{a}]` almost surely. -/
theorem ae_mem_cvarStateSet_augTrajMeasure (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    (x : S) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc 0 (M.cumCostSpan dBar)) :
    ∀ᵐ ω ∂(augTrajMeasure M π hπ x s₀),
      (∀ t : Fin M.horizon, (ω.1 t).2.1 ∈ M.cvarStateSet dBar) ∧
        ω.2.2 ∈ M.cvarStateSet dBar := by
  let _ : Nonempty S := ⟨x⟩
  exact (augTrajFromEndKernel_ae_validThresholdSeq M π hπ le_rfl x s₀).mono fun ω hω ↦
    isValidThresholdSeq_mem_cvarStateSet M hM hs₀ le_rfl ω hω

/-- Agreement of augmented trajectory measures whenever policies agree on `S × \mathcal{Z}`:
if `π₁` and `π₂` coincide on `S × [-ā, ā]` for all `t < N`, then `P_{x, s₀}^{π₁} = P_{x, s₀}^{π₂}`
for every initial threshold `s₀ ∈ [0, ā]` (`main.tex` Remark 4). -/
private theorem augTrajFromEndKernel_eq_of_eqOn_cvarStateSet (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) [Nonempty S]
    (π₁ π₂ : AugPolicy S A) (hπ₁ : IsMeasurableAugPolicy M.horizon π₁)
    (hπ₂ : IsMeasurableAugPolicy M.horizon π₂)
    (heq : ∀ t < M.horizon, ∀ x : S, ∀ s ∈ M.cvarStateSet dBar,
      π₁ t (x, s) = π₂ t (x, s)) :
    ∀ {k : ℕ} (hk : k ≤ M.horizon) (x : S) {s : ℝ},
      ((k : ℝ) * (dBar - M.costLowerBound) - M.cumCostSpan dBar ≤ s ∧
        s ≤ M.cumCostSpan dBar) →
      augTrajFromEndKernel M π₁ hπ₁ k hk (x, s) =
        augTrajFromEndKernel M π₂ hπ₂ k hk (x, s)
  | 0, _, x, s, _ => by
    refine Measure.ext fun U hU ↦ ?_
    have hg : Measurable (U.indicator (1 : AugTrajectory S A 0 → ℝ≥0∞)) :=
      measurable_const.indicator hU
    rw [← lintegral_indicator_one hU, ← lintegral_indicator_one hU,
      lintegral_augTrajFromEndKernel_zero M π₁ hπ₁ hg x s,
      lintegral_augTrajFromEndKernel_zero M π₂ hπ₂ hg x s]
  | k + 1, hk, x, s, hs => by
    have hcd : 0 ≤ dBar - M.costLowerBound :=
      sub_nonneg.mpr (M.costLowerBound_le_of_hasUpperCostBound hM)
    have hlow : -M.cumCostSpan dBar ≤ s := by
      have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (dBar - M.costLowerBound) := by positivity
      linarith [hs.1]
    have hs_mem : s ∈ M.cvarStateSet dBar := ⟨hlow, hs.2⟩
    have ht : M.horizon - (k + 1) < M.horizon := by omega
    have hpi : π₁ (M.horizon - (k + 1)) (x, s) = π₂ (M.horizon - (k + 1)) (x, s) :=
      heq _ ht x s hs_mem
    refine Measure.ext fun U hU ↦ ?_
    have hg : Measurable (U.indicator (1 : AugTrajectory S A (k + 1) → ℝ≥0∞)) :=
      measurable_const.indicator hU
    rw [← lintegral_indicator_one hU, ← lintegral_indicator_one hU,
      lintegral_augTrajFromEndKernel_succ M π₁ hπ₁ hk hg x s,
      lintegral_augTrajFromEndKernel_succ M π₂ hπ₂ hk hg x s, hpi]
    refine lintegral_congr fun u ↦ lintegral_congr fun w ↦ ?_
    have hc_low : 0 ≤ M.translatedStageCost x u := M.translatedStageCost_nonneg x u
    have hc_up : M.translatedStageCost x u ≤ dBar - M.costLowerBound :=
      M.translatedStageCost_le hM x u
    have hs'_low : (k : ℝ) * (dBar - M.costLowerBound) - M.cumCostSpan dBar ≤
        s - M.translatedStageCost x u := by
      have h1 : (((k + 1 : ℕ) : ℝ) * (dBar - M.costLowerBound)) =
          (k : ℝ) * (dBar - M.costLowerBound) + (dBar - M.costLowerBound) := by
        push_cast; ring
      linarith [hs.1]
    have hs'_up : s - M.translatedStageCost x u ≤ M.cumCostSpan dBar := by linarith [hs.2]
    rw [augTrajFromEndKernel_eq_of_eqOn_cvarStateSet M hM π₁ π₂ hπ₁ hπ₂ heq
      (Nat.le_of_succ_le hk) (M.dynamics x u w) ⟨hs'_low, hs'_up⟩]

/-- Two measurable augmented policies that agree on `S × \mathcal{Z}` induce the exact same
trajectory measure `augTrajMeasure M π x s₀` whenever `s₀ ∈ [0, \bar{a}]`. -/
theorem augTrajMeasure_eq_of_eqOn_cvarStateSet (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    (π₁ π₂ : AugPolicy S A) (hπ₁ : IsMeasurableAugPolicy M.horizon π₁)
    (hπ₂ : IsMeasurableAugPolicy M.horizon π₂)
    (heq : ∀ t < M.horizon, ∀ x : S, ∀ s ∈ M.cvarStateSet dBar,
      π₁ t (x, s) = π₂ t (x, s))
    (x : S) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc 0 (M.cumCostSpan dBar)) :
    augTrajMeasure M π₁ hπ₁ x s₀ = augTrajMeasure M π₂ hπ₂ x s₀ := by
  let _ : Nonempty S := ⟨x⟩
  have hcd : 0 ≤ dBar - M.costLowerBound :=
    sub_nonneg.mpr (M.costLowerBound_le_of_hasUpperCostBound hM)
  have hs₀_low : (M.horizon : ℝ) * (dBar - M.costLowerBound) - M.cumCostSpan dBar ≤ s₀ := by
    rw [ControlSystemModel.cumCostSpan_def]
    linarith [hs₀.1]
  exact augTrajFromEndKernel_eq_of_eqOn_cvarStateSet M hM π₁ π₂ hπ₁ hπ₂ heq le_rfl x
    ⟨hs₀_low, hs₀.2⟩

/-- **Outer Minimizer Attainment and Remark 4 Policy Deployment** (`main.tex` lines 354–402,
Eq. (12)): under Assumption 2 with continuous `c` and `c_N`:
- for any `\alpha \in (0, 1]` and `x \in S`, there exists an attained threshold minimizer
  `s_{\alpha, x}^* \in [0, \bar{a}]` such that
  `W_\alpha^*(x) = s_{\alpha, x}^* + \alpha^{-1} J_0(x, s_{\alpha, x}^*)` and
  `J_\alpha^*(x) = \underline{b} + s_{\alpha, x}^* + \alpha^{-1} J_0(x, s_{\alpha, x}^*)`;
- deploying the Theorem 1 policy `\pi^*` from `(x, s_{\alpha, x}^*)` achieves
  `J_\alpha^*(x) = \mathrm{CVaR}_{\alpha, (x, s_{\alpha, x}^*)}^{\pi^*}(Z)` and keeps all
  realized augmented thresholds `S_t` in `\mathcal{Z} = [-\bar{a}, \bar{a}]` almost surely;
- equivalently, `shiftAugPolicy (-s_{\alpha, x}^*) \pi^*` achieves `J_\alpha^*(x)` from `(x, 0)`. -/
theorem exists_cvarThresholdMinimizer_and_remark4_optimal (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost) :
    ∃ (κ : ℕ → S × ℝ → A) (hκ : ∀ t : ℕ, Measurable (κ t)),
      let πStar := augMarkovPolicy M κ (fun t _ ↦ hκ t)
      let hπStar := isMeasurableAugPolicy_augMarkovPolicy M κ (fun t _ ↦ hκ t)
      ∀ {α : ℝ}, α ∈ Set.Ioc 0 1 → ∀ x : S,
        ∃ sStar ∈ Set.Icc 0 (M.cumCostSpan dBar),
          M.translatedOptimalCVaRValue α x = sStar + α⁻¹ * M.cvarDPValue 0 x sStar ∧
          M.optimalCVaRValue α x =
            M.cumCostLowerBound + sStar + α⁻¹ * M.cvarDPValue 0 x sStar ∧
          M.optimalCVaRValue α x = M.policyCVaRAt α πStar hπStar x sStar ∧
          M.optimalCVaRValue α x =
            M.cumCostLowerBound + M.policyTranslatedCVaRAt α πStar hπStar x sStar ∧
          M.optimalCVaRValue α x =
            M.policyCVaR α (shiftAugPolicy (-sStar) πStar)
              (isMeasurableAugPolicy_shiftAugPolicy (-sStar) hπStar) x ∧
          (∀ᵐ ω ∂(augTrajMeasure M πStar hπStar x sStar),
            (∀ t : Fin M.horizon, (ω.1 t).2.1 ∈ M.cvarStateSet dBar) ∧
              ω.2.2 ∈ M.cvarStateSet dBar) := by
  obtain ⟨hPart1, κ, hκ, _, hThm⟩ := cvarTheorem1 M hAssump hc_cont hcN_cont
  refine ⟨κ, hκ, ?_⟩
  dsimp only
  intro α hα x
  let _ : Nonempty S := ⟨x⟩
  let πStar : AugPolicy S A := augMarkovPolicy M κ (fun t _ ↦ hκ t)
  have hπStar : IsMeasurableAugPolicy M.horizon πStar :=
    isMeasurableAugPolicy_augMarkovPolicy M κ (fun t _ ↦ hκ t)
  have hM := hAssump.hasUpperCostBound
  have ha_nn : 0 ≤ M.cumCostSpan dBar := M.cumCostSpan_nonneg hM
  have hne : (Set.Icc 0 (M.cumCostSpan dBar)).Nonempty := ⟨0, le_rfl, ha_nn⟩
  let g : ℝ → ℝ := fun s ↦ s + α⁻¹ * M.cvarDPValue 0 x s
  have hg_cont : Continuous g :=
    continuous_id.add
      (continuous_const.mul ((hPart1 0).1.comp (continuous_const.prodMk continuous_id)))
  obtain ⟨sStar, hsStar_mem, hsStar_min⟩ := isCompact_Icc.exists_isMinOn hne hg_cont.continuousOn
  have hg_eq : ∀ s : ℝ, g s = s + α⁻¹ * M.cvarInnerValue x s := fun s ↦ by
    dsimp only [g]
    rw [(hThm x s).1]
  have hW_eq : M.translatedOptimalCVaRValue α x = g sStar := by
    rw [M.translatedOptimalCVaRValue_eq_sInf_Icc hα hM x]
    have him_eq : ((fun s : ℝ ↦ s + α⁻¹ * M.cvarInnerValue x s) '' Set.Icc 0 (M.cumCostSpan dBar)) =
        g '' Set.Icc 0 (M.cumCostSpan dBar) := by
      ext y; simp [hg_eq]
    rw [him_eq]
    refine le_antisymm (csInf_le ⟨g sStar, by rintro _ ⟨s, hs, rfl⟩; exact hsStar_min hs⟩
        ⟨sStar, hsStar_mem, rfl⟩)
      (le_csInf ⟨g sStar, sStar, hsStar_mem, rfl⟩ fun y hy ↦ by
        rcases hy with ⟨s, hs, rfl⟩
        exact hsStar_min hs)
  have hJ_eq : M.optimalCVaRValue α x =
      M.cumCostLowerBound + sStar + α⁻¹ * M.cvarDPValue 0 x sStar := by
    have hsub := M.translatedOptimalCVaRValue_eq_sub hα hM x
    dsimp only [g] at hW_eq
    linarith
  have hint_star : Integrable M.augTranslatedCumulativeCost
      (augTrajMeasure M πStar hπStar x sStar) :=
    Integrable.of_mem_Icc 0 (M.cumCostSpan dBar)
      M.measurable_augTranslatedCumulativeCost.aemeasurable
      (Eventually.of_forall fun ω ↦ M.augTranslatedCumulativeCost_bounds hM ω)
  have h_le_sStar : M.policyTranslatedCVaRAt α πStar hπStar x sStar ≤
      sStar + α⁻¹ * M.cvarDPValue 0 x sStar := by
    have h_obj := paperCVaR_le_paperCVaRObj hα hint_star sStar
    have hThm_s := hThm x sStar
    rw [ControlSystemModel.policyTranslatedCVaRAt_def]
    rw [paperCVaRObj_apply, ← hThm_s.2, ← hThm_s.1] at h_obj
    exact h_obj
  have h_ge_opt : M.optimalCVaRValue α x ≤ M.policyCVaRAt α πStar hπStar x sStar := by
    rw [M.optimalCVaRValue_eq_iInf_at hα hM x sStar]
    exact @ciInf_le ℝ {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π} _
      (fun p ↦ M.policyCVaRAt α p.1 p.2 x sStar)
      ⟨M.cumCostLowerBound, by
        rintro _ ⟨p, rfl⟩
        exact M.cumCostLowerBound_le_policyCVaRAt hα hM p.1 p.2 x sStar⟩
      ⟨πStar, hπStar⟩
  have h_pol_eq : M.policyCVaRAt α πStar hπStar x sStar =
      M.cumCostLowerBound + M.policyTranslatedCVaRAt α πStar hπStar x sStar :=
    M.policyCVaRAt_eq_add_policyTranslatedCVaRAt hα hM πStar hπStar x sStar
  have h_le_opt : M.policyCVaRAt α πStar hπStar x sStar ≤ M.optimalCVaRValue α x := by
    calc M.policyCVaRAt α πStar hπStar x sStar
        = M.cumCostLowerBound + M.policyTranslatedCVaRAt α πStar hπStar x sStar := h_pol_eq
      _ ≤ M.cumCostLowerBound + (sStar + α⁻¹ * M.cvarDPValue 0 x sStar) :=
          add_le_add_right h_le_sStar _
      _ = M.optimalCVaRValue α x := by
          rw [hJ_eq]
          ring
  have h_opt_at : M.optimalCVaRValue α x = M.policyCVaRAt α πStar hπStar x sStar :=
    le_antisymm h_ge_opt h_le_opt
  have h_opt_trans : M.optimalCVaRValue α x =
      M.cumCostLowerBound + M.policyTranslatedCVaRAt α πStar hπStar x sStar :=
    h_opt_at.trans h_pol_eq
  have h_shift_eq : M.policyCVaR α (shiftAugPolicy (-sStar) πStar)
        (isMeasurableAugPolicy_shiftAugPolicy (-sStar) hπStar) x =
      M.policyCVaRAt α πStar hπStar x sStar := by
    simpa [ControlSystemModel.policyCVaR_def, add_neg_cancel] using
      M.policyCVaRAt_shiftAugPolicy α (-sStar) πStar hπStar x sStar
  refine ⟨sStar, hsStar_mem, hW_eq, hJ_eq, h_opt_at, h_opt_trans, h_opt_at.trans h_shift_eq.symm,
    ae_mem_cvarStateSet_augTrajMeasure M hM πStar hπStar x hsStar_mem⟩

/-- **Policy Factoring Through `S × \mathcal{Z}`**: the Remark 4 optimal selector `κ` may be
replaced by its clamping `fun t (x, s) ↦ κ t (x, max (-ā) (min ā s))`, which depends only on the
restricted domain `S × \mathcal{Z}` while inducing the exact same trajectory measure and CVaR
optimality for every `sStar ∈ [0, ā]`. -/
theorem cvar_optimal_policy_factors_through_cvarStateSet (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost) :
    ∃ (κ : ℕ → S × ℝ → A) (hκ : ∀ t : ℕ, Measurable (κ t)),
      (∀ t : ℕ, ∀ x : S, ∀ s : ℝ,
        κ t (x, s) = κ t (x, max (-M.cumCostSpan dBar) (min (M.cumCostSpan dBar) s))) ∧
      let πStar := augMarkovPolicy M κ (fun t _ ↦ hκ t)
      let hπStar := isMeasurableAugPolicy_augMarkovPolicy M κ (fun t _ ↦ hκ t)
      ∀ {α : ℝ}, α ∈ Set.Ioc 0 1 → ∀ x : S,
        ∃ sStar ∈ Set.Icc 0 (M.cumCostSpan dBar),
          M.optimalCVaRValue α x = M.policyCVaRAt α πStar hπStar x sStar ∧
          (∀ᵐ ω ∂(augTrajMeasure M πStar hπStar x sStar),
            (∀ t : Fin M.horizon, (ω.1 t).2.1 ∈ M.cvarStateSet dBar) ∧
              ω.2.2 ∈ M.cvarStateSet dBar) := by
  obtain ⟨κ, hκ, hrem⟩ :=
    exists_cvarThresholdMinimizer_and_remark4_optimal M hAssump hc_cont hcN_cont
  let aBar : ℝ := M.cumCostSpan dBar
  let clampZ : S × ℝ → S × ℝ := fun q ↦ (q.1, max (-aBar) (min aBar q.2))
  have hclampZ_meas : Measurable clampZ :=
    measurable_fst.prodMk
      ((measurable_const.max (measurable_const.min measurable_snd)))
  let κRes : ℕ → S × ℝ → A := fun t q ↦ κ t (clampZ q)
  have hκRes_meas : ∀ t : ℕ, Measurable (κRes t) := fun t ↦ (hκ t).comp hclampZ_meas
  have hκRes_idem : ∀ t : ℕ, ∀ x : S, ∀ s : ℝ,
      κRes t (x, s) = κRes t (x, max (-aBar) (min aBar s)) := by
    intro t x s
    dsimp only [κRes, clampZ]
    have h_idem : max (-aBar) (min aBar (max (-aBar) (min aBar s))) =
        max (-aBar) (min aBar s) := by
      rcases le_total (-aBar) aBar with ha | ha
      · have h1 : -aBar ≤ max (-aBar) (min aBar s) := le_max_left _ _
        have h2 : max (-aBar) (min aBar s) ≤ aBar := max_le ha (min_le_left _ _)
        rw [min_eq_right h2, max_eq_right h1]
      · have hmin : min aBar s ≤ aBar := min_le_left _ _
        have hmax : max (-aBar) (min aBar s) = -aBar := max_eq_left (hmin.trans ha)
        rw [hmax, min_eq_left ha, max_eq_left ha]
    rw [h_idem]
  have hκRes_eqOn : ∀ t < M.horizon, ∀ x : S, ∀ s ∈ M.cvarStateSet dBar,
      κRes t (x, s) = κ t (x, s) := by
    intro t _ x s hs
    dsimp only [κRes, clampZ]
    have hs1 : -aBar ≤ s := hs.1
    have hs2 : s ≤ aBar := hs.2
    rw [min_eq_right hs2, max_eq_right hs1]
  refine ⟨κRes, hκRes_meas, hκRes_idem, ?_⟩
  dsimp only
  intro α hα x
  obtain ⟨sStar, hsStar_mem, _, _, h_at, _, _, h_inv⟩ := hrem hα x
  let πStar : AugPolicy S A := augMarkovPolicy M κ (fun t _ ↦ hκ t)
  let hπStar : IsMeasurableAugPolicy M.horizon πStar :=
    isMeasurableAugPolicy_augMarkovPolicy M κ (fun t _ ↦ hκ t)
  let πRes : AugPolicy S A := augMarkovPolicy M κRes (fun t _ ↦ hκRes_meas t)
  let hπRes : IsMeasurableAugPolicy M.horizon πRes :=
    isMeasurableAugPolicy_augMarkovPolicy M κRes (fun t _ ↦ hκRes_meas t)
  have h_policy_eq : ∀ t < M.horizon, ∀ y : S, ∀ s ∈ M.cvarStateSet dBar,
      πRes t (y, s) = πStar t (y, s) := by
    intro t ht y s hs
    rw [augMarkovPolicy_apply_of_lt M κRes _ ht y s,
      augMarkovPolicy_apply_of_lt M κ _ ht y s, hκRes_eqOn t ht y s hs]
  have h_meas_eq : augTrajMeasure M πRes hπRes x sStar =
      augTrajMeasure M πStar hπStar x sStar :=
    augTrajMeasure_eq_of_eqOn_cvarStateSet M hAssump.hasUpperCostBound πRes πStar hπRes hπStar
      h_policy_eq x hsStar_mem
  refine ⟨sStar, hsStar_mem, ?_, ?_⟩
  · rw [h_at, ControlSystemModel.policyCVaRAt_def, ControlSystemModel.policyCVaRAt_def,
      h_meas_eq]
  · rw [h_meas_eq]
    exact h_inv

end Remark4AndInvariance

/-! ## Section III-B3: Upper-Bound Method (Eq. (16)) -/

section UpperBoundMethod

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- Single-policy translated-expectation upper bound in `EReal` (`main.tex` lines 409–413)
requiring only bounded-below costs:
`\mathrm{CVaR}_{\alpha, x}^\mu(Z) \le \underline{b} + \alpha^{-1} E_x^\mu(Z')` (allowing
`+\infty` when `Z \notin L^1(P_x^\mu)`). -/
theorem paperCVaREReal_markov_le (M : ControlSystemModel S A D)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (μ : MarkovPolicy S A) (hμ : IsMeasurableMarkovPolicy M.horizon μ) (x : S) :
    paperCVaREReal (markovTrajMeasure M μ hμ x) α M.cumulativeCost ≤
      (M.cumCostLowerBound : EReal) +
        ((α⁻¹ : ℝ) : EReal) * (∫⁻ ω, ENNReal.ofReal (M.translatedCumulativeCost ω)
          ∂(markovTrajMeasure M μ hμ x) : ℝ≥0∞) := by
  let P := markovTrajMeasure M μ hμ x
  have hα_pos : (0 : ℝ) < α⁻¹ := inv_pos.mpr hα.1
  by_cases hint' : Integrable M.translatedCumulativeCost P
  · have hint : Integrable M.cumulativeCost P := by
      have heq : M.cumulativeCost =
          fun ω ↦ M.cumCostLowerBound + M.translatedCumulativeCost ω :=
        funext fun ω ↦ M.cumulativeCost_eq ω
      rw [heq]
      exact (integrable_const _).add hint'
    have h_eb : paperCVaREReal P α M.cumulativeCost =
        (paperCVaR P α M.cumulativeCost : EReal) :=
      paperCVaREReal_eq_coe α hint
    have h_ub := paperCVaR_le_add_inv_mul_integral_of_nonneg hα M.cumCostLowerBound hint'
      (Eventually.of_forall fun ω ↦ M.translatedCumulativeCost_nonneg ω)
      (funext fun ω ↦ M.cumulativeCost_eq ω)
    have h_lint : (∫⁻ ω, ENNReal.ofReal (M.translatedCumulativeCost ω) ∂P : ℝ≥0∞) =
        ENNReal.ofReal (∫ ω, M.translatedCumulativeCost ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hint'
        (Eventually.of_forall fun ω ↦ M.translatedCumulativeCost_nonneg ω)).symm
    have hI_nn : 0 ≤ ∫ ω, M.translatedCumulativeCost ω ∂P :=
      integral_nonneg fun ω ↦ M.translatedCumulativeCost_nonneg ω
    have h_coe : ((ENNReal.ofReal (∫ ω, M.translatedCumulativeCost ω ∂P) : ℝ≥0∞) : EReal) =
        ((∫ ω, M.translatedCumulativeCost ω ∂P : ℝ) : EReal) :=
      EReal.coe_ennreal_ofReal.trans (max_eq_left (EReal.coe_nonneg.mpr hI_nn))
    rw [h_eb, h_lint, h_coe, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact h_ub
  · have htop : ∫⁻ ω, ENNReal.ofReal (M.translatedCumulativeCost ω) ∂P = ⊤ := by
      by_contra hne
      have hlt : ∫⁻ ω, ‖M.translatedCumulativeCost ω‖ₑ ∂P < ⊤ := by
        have h_eq : (fun ω ↦ ‖M.translatedCumulativeCost ω‖ₑ) =
            fun ω ↦ ENNReal.ofReal (M.translatedCumulativeCost ω) :=
          funext fun ω ↦ Real.eNorm_of_nonneg (M.translatedCumulativeCost_nonneg ω)
        rw [h_eq]
        exact lt_top_iff_ne_top.mpr hne
      exact hint' ⟨M.measurable_translatedCumulativeCost.aestronglyMeasurable, hlt⟩
    rw [htop, EReal.coe_ennreal_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hα_pos),
      EReal.coe_add_top]
    exact le_top

private lemma paperCVaREReal_toAugPolicy_eq (M : ControlSystemModel S A D) [Nonempty A]
    (α : ℝ) (μ : MarkovPolicy S A) (hμ : IsMeasurableMarkovPolicy M.horizon μ) (x : S) :
    paperCVaREReal (augTrajMeasure M (toAugPolicy M μ hμ)
        (isMeasurableAugPolicy_toAugPolicy M μ hμ) x 0) α M.augCumulativeCost =
      paperCVaREReal (markovTrajMeasure M μ hμ x) α M.cumulativeCost := by
  classical
  let π := toAugPolicy M μ hμ
  have hπ := isMeasurableAugPolicy_toAugPolicy M μ hμ
  have hmap := map_augToTrajectory_augTrajMeasure_toAugPolicy M μ hμ x 0
  have hint_iff :
      Integrable M.augCumulativeCost (augTrajMeasure M π hπ x 0) ↔
        Integrable M.cumulativeCost (markovTrajMeasure M μ hμ x) := by
    rw [← hmap, integrable_map_measure M.measurable_cumulativeCost.aestronglyMeasurable
      (measurable_augToTrajectory M.horizon).aemeasurable]
    rfl
  have hobj :
      paperCVaRObj (augTrajMeasure M π hπ x 0) α M.augCumulativeCost =
        paperCVaRObj (markovTrajMeasure M μ hμ x) α M.cumulativeCost := by
    ext r
    simp only [paperCVaRObj_apply]
    have hg : Measurable (fun τ : Trajectory S A M.horizon ↦ max (M.cumulativeCost τ - r) 0) :=
      (M.measurable_cumulativeCost.sub measurable_const).max measurable_const
    simp_rw [ControlSystemModel.augCumulativeCost_def]
    rw [← hmap, integral_map (measurable_augToTrajectory M.horizon).aemeasurable
      hg.aestronglyMeasurable]
  by_cases hint : Integrable M.cumulativeCost (markovTrajMeasure M μ hμ x)
  · rw [paperCVaREReal_eq_coe α (hint_iff.mpr hint), paperCVaREReal_eq_coe α hint,
      paperCVaR_apply, paperCVaR_apply, hobj]
  · have hnot : ¬ Integrable M.augCumulativeCost (augTrajMeasure M π hπ x 0) :=
      mt hint_iff.mp hint
    have h1 : paperCVaREReal (augTrajMeasure M π hπ x 0) α M.augCumulativeCost = ⊤ :=
      paperCVaREReal_eq_top α hnot
    have h2 : paperCVaREReal (markovTrajMeasure M μ hμ x) α M.cumulativeCost = ⊤ :=
      paperCVaREReal_eq_top α hint
    exact h1.trans h2.symm

/-- Extended-real Upper-Bound Method inequality (Eq. (16), `main.tex` lines 408–416):
requiring only bounded-below costs,
`J_\alpha^*(x) \le \inf_{\mu \in \Pi'} \mathrm{CVaR}_{\alpha, x}^\mu(Z) \le
\underline{b} + \alpha^{-1} \inf_{\mu \in \Pi'} E_x^\mu(Z')` in `EReal`. -/
theorem ControlSystemModel.optimalCVaRValueEReal_le_markov_le_riskNeutral
    (M : ControlSystemModel S A D) [Nonempty A]
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (x : S) :
    M.optimalCVaRValueEReal α x ≤
        ⨅ μ : {μ : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon μ},
          paperCVaREReal (markovTrajMeasure M μ.1 μ.2 x) α M.cumulativeCost ∧
      (⨅ μ : {μ : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon μ},
          paperCVaREReal (markovTrajMeasure M μ.1 μ.2 x) α M.cumulativeCost) ≤
        (M.cumCostLowerBound : EReal) + ((α⁻¹ : ℝ) : EReal) *
          ⨅ μ : {μ : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon μ},
            ((∫⁻ ω, ENNReal.ofReal (M.translatedCumulativeCost ω)
              ∂(markovTrajMeasure M μ.1 μ.2 x) : ℝ≥0∞) : EReal) := by
  let PolM := {μ : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon μ}
  have h1 : M.optimalCVaRValueEReal α x ≤
      ⨅ μ : PolM, paperCVaREReal (markovTrajMeasure M μ.1 μ.2 x) α M.cumulativeCost := by
    refine le_iInf fun μ ↦ ?_
    rw [← paperCVaREReal_toAugPolicy_eq M α μ.1 μ.2 x]
    exact iInf_le (fun p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π} ↦
      paperCVaREReal (augTrajMeasure M p.1 p.2 x 0) α M.augCumulativeCost)
      ⟨toAugPolicy M μ.1 μ.2, isMeasurableAugPolicy_toAugPolicy M μ.1 μ.2⟩
  let g : PolM → EReal := fun μ ↦
    ((∫⁻ ω, ENNReal.ofReal (M.translatedCumulativeCost ω)
      ∂(markovTrajMeasure M μ.1 μ.2 x) : ℝ≥0∞) : EReal)
  let lhs : EReal := ⨅ μ : PolM, paperCVaREReal (markovTrajMeasure M μ.1 μ.2 x) α M.cumulativeCost
  have h2 : lhs ≤ (M.cumCostLowerBound : EReal) + ((α⁻¹ : ℝ) : EReal) * ⨅ μ : PolM, g μ := by
    by_cases htop : (⨅ μ : PolM, g μ) = ⊤
    · rw [htop, EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hα.1)), EReal.coe_add_top]
      exact le_top
    · have h0 : (0 : EReal) ≤ ⨅ μ : PolM, g μ := le_iInf fun μ ↦ EReal.coe_ennreal_nonneg _
      have h_ne_bot : (⨅ μ : PolM, g μ) ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) h0)
      let r : ℝ := (⨅ μ : PolM, g μ).toReal
      have hr_eq : (r : EReal) = ⨅ μ : PolM, g μ := EReal.coe_toReal htop h_ne_bot
      have h_eps : ∀ ε : ℝ, 0 < ε →
          lhs ≤ ((M.cumCostLowerBound + α⁻¹ * r + ε : ℝ) : EReal) := by
        intro ε hε
        have h_ae : 0 < α * ε := mul_pos hα.1 hε
        have h_ex : ∃ μ : PolM, g μ < ((r + α * ε : ℝ) : EReal) := by
          by_contra hall
          push Not at hall
          have hle : ((r + α * ε : ℝ) : EReal) ≤ ⨅ μ : PolM, g μ := le_iInf hall
          rw [← hr_eq, EReal.coe_le_coe_iff] at hle
          linarith
        obtain ⟨μ, hμ_lt⟩ := h_ex
        have h_ub := paperCVaREReal_markov_le M hα μ.1 μ.2 x
        have h_lhs_le : lhs ≤ paperCVaREReal (markovTrajMeasure M μ.1 μ.2 x) α M.cumulativeCost :=
          iInf_le (fun ν : PolM ↦
            paperCVaREReal (markovTrajMeasure M ν.1 ν.2 x) α M.cumulativeCost) μ
        have h_mul_le : ((α⁻¹ : ℝ) : EReal) * g μ ≤
            ((α⁻¹ : ℝ) : EReal) * ((r + α * ε : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left hμ_lt.le (EReal.coe_nonneg.mpr (inv_pos.mpr hα.1).le)
        have h_alg : M.cumCostLowerBound + α⁻¹ * (r + α * ε) =
            M.cumCostLowerBound + α⁻¹ * r + ε := by
          have hα_ne : α ≠ 0 := hα.1.ne'
          field_simp [hα_ne]
          ring
        calc lhs ≤ paperCVaREReal (markovTrajMeasure M μ.1 μ.2 x) α M.cumulativeCost := h_lhs_le
          _ ≤ (M.cumCostLowerBound : EReal) + ((α⁻¹ : ℝ) : EReal) * g μ := h_ub
          _ ≤ (M.cumCostLowerBound : EReal) +
                ((α⁻¹ : ℝ) : EReal) * ((r + α * ε : ℝ) : EReal) :=
              add_le_add_right h_mul_le _
          _ = ((M.cumCostLowerBound + α⁻¹ * r + ε : ℝ) : EReal) := by
              rw [← EReal.coe_mul, ← EReal.coe_add, h_alg]
      have h_lhs_low : (M.cumCostLowerBound : EReal) ≤ lhs :=
        le_iInf fun μ ↦ coe_le_paperCVaREReal hα M.cumCostLowerBound
          (fun ω ↦ M.cumCostLowerBound_le_cumulativeCost _)
      have h_lhs_lt_top : lhs < ⊤ :=
        (h_eps 1 zero_lt_one).trans_lt (EReal.coe_lt_top _)
      have h_lhs_ne_bot : lhs ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) h_lhs_low)
      have h_lhs_eq : (lhs.toReal : EReal) = lhs :=
        EReal.coe_toReal (ne_of_lt h_lhs_lt_top) h_lhs_ne_bot
      have h_le_target : lhs.toReal ≤ M.cumCostLowerBound + α⁻¹ * r := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [← EReal.coe_le_coe_iff, h_lhs_eq]
        exact h_eps ε hε
      rw [← hr_eq, ← EReal.coe_mul, ← EReal.coe_add, ← h_lhs_eq, EReal.coe_le_coe_iff]
      exact h_le_target
  exact ⟨h1, h2⟩

/-- Real-valued Upper-Bound Method inequality (Eq. (16), `main.tex` lines 414–418):
under `M.HasUpperCostBound dBar` and `[Nonempty A]`,
`J_\alpha^*(x) \le \inf_{\mu \in \Pi'} \mathrm{CVaR}_{\alpha, x}^\mu(Z) \le
\underline{b} + \alpha^{-1} J'(x)`. -/
theorem ControlSystemModel.optimalCVaRValue_le_markov_le_riskNeutral
    (M : ControlSystemModel S A D) [Nonempty A]
    {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1) (hM : M.HasUpperCostBound dBar) (x : S) :
    M.optimalCVaRValue α x ≤
        ⨅ μ : {μ : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon μ},
          paperCVaR (markovTrajMeasure M μ.1 μ.2 x) α M.cumulativeCost ∧
      (⨅ μ : {μ : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon μ},
          paperCVaR (markovTrajMeasure M μ.1 μ.2 x) α M.cumulativeCost) ≤
        M.cumCostLowerBound + α⁻¹ * M.riskNeutralTranslatedValue x := by
  let PolM := {μ : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon μ}
  have h1 : M.optimalCVaRValue α x ≤
      ⨅ μ : PolM, paperCVaR (markovTrajMeasure M μ.1 μ.2 x) α M.cumulativeCost :=
    le_ciInf fun μ ↦ M.optimalCVaRValue_le_markovCVaR hα hM μ.1 μ.2 x
  have h_bdd_cvar : BddBelow (Set.range fun μ : PolM ↦
      paperCVaR (markovTrajMeasure M μ.1 μ.2 x) α M.cumulativeCost) := by
    refine ⟨M.cumCostLowerBound, ?_⟩
    rintro _ ⟨μ, rfl⟩
    have hint : Integrable M.cumulativeCost (markovTrajMeasure M μ.1 μ.2 x) :=
      Integrable.of_mem_Icc M.cumCostLowerBound (((M.horizon : ℝ) + 1) * dBar)
        M.measurable_cumulativeCost.aemeasurable (Eventually.of_forall fun ω ↦
          ⟨M.cumCostLowerBound_le_cumulativeCost ω, M.cumulativeCost_le hM ω⟩)
    refine le_trans ?_ (integral_le_paperCVaR hα hint)
    calc M.cumCostLowerBound
        = ∫ _ω, M.cumCostLowerBound ∂(markovTrajMeasure M μ.1 μ.2 x) := by simp
      _ ≤ ∫ ω, M.cumulativeCost ω ∂(markovTrajMeasure M μ.1 μ.2 x) :=
          integral_mono (integrable_const _) hint M.cumCostLowerBound_le_cumulativeCost
  let lhs := ⨅ μ : PolM, paperCVaR (markovTrajMeasure M μ.1 μ.2 x) α M.cumulativeCost
  have h2_mul : α * (lhs - M.cumCostLowerBound) ≤ M.riskNeutralTranslatedValue x := by
    rw [M.riskNeutralTranslatedValue_def]
    refine le_ciInf fun μ ↦ ?_
    have hint' : Integrable M.translatedCumulativeCost (markovTrajMeasure M μ.1 μ.2 x) :=
      Integrable.of_mem_Icc 0 (M.cumCostSpan dBar)
        M.measurable_translatedCumulativeCost.aemeasurable
        (Eventually.of_forall fun ω ↦
          ⟨M.translatedCumulativeCost_nonneg ω, M.translatedCumulativeCost_le_cumCostSpan hM ω⟩)
    have h_ub := paperCVaR_le_add_inv_mul_integral_of_nonneg hα M.cumCostLowerBound hint'
      (Eventually.of_forall fun ω ↦ M.translatedCumulativeCost_nonneg ω)
      (funext fun ω ↦ M.cumulativeCost_eq ω)
    rw [integral_translatedCumulativeCost_eq_policyTranslatedExpectation M hM μ.2 x] at h_ub
    have h_ci : lhs ≤ paperCVaR (markovTrajMeasure M μ.1 μ.2 x) α M.cumulativeCost :=
      ciInf_le h_bdd_cvar μ
    have h_sub : lhs - M.cumCostLowerBound ≤ α⁻¹ * M.policyTranslatedExpectation μ.1 x := by
      linarith
    calc α * (lhs - M.cumCostLowerBound)
        ≤ α * (α⁻¹ * M.policyTranslatedExpectation μ.1 x) :=
          mul_le_mul_of_nonneg_left h_sub hα.1.le
      _ = M.policyTranslatedExpectation μ.1 x := mul_inv_cancel_left₀ hα.1.ne' _
  have h2 : lhs ≤ M.cumCostLowerBound + α⁻¹ * M.riskNeutralTranslatedValue x := by
    have h_sub : lhs - M.cumCostLowerBound ≤ α⁻¹ * M.riskNeutralTranslatedValue x := by
      calc lhs - M.cumCostLowerBound
          = α⁻¹ * (α * (lhs - M.cumCostLowerBound)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hα.1.ne', one_mul]
        _ ≤ α⁻¹ * M.riskNeutralTranslatedValue x :=
            mul_le_mul_of_nonneg_left h2_mul (inv_pos.mpr hα.1).le
    linarith
  exact ⟨h1, h2⟩

/-- Direct Section III-B3 upper bound (Eq. (16), `main.tex` line 414):
`J_\alpha^*(x) \le \underline{b} + \alpha^{-1} J'(x)`. -/
theorem ControlSystemModel.optimalCVaRValue_le_riskNeutral
    (M : ControlSystemModel S A D) [Nonempty A]
    {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1) (hM : M.HasUpperCostBound dBar) (x : S) :
    M.optimalCVaRValue α x ≤ M.cumCostLowerBound + α⁻¹ * M.riskNeutralTranslatedValue x :=
  let h := M.optimalCVaRValue_le_markov_le_riskNeutral hα hM x
  h.1.trans h.2

end UpperBoundMethod

/-! ## Concrete `S × [-\bar{a}, \bar{a}]` Domain-Boundary Counterexample
(`README.md#formalization-notes`) -/

section DomainBoundaryCounterexample

/-- Concrete horizon-1 `ControlSystemModel` on `S = ℝ`, compact `A = [0, 1]`, and `D = ℝ`
satisfying `Assumption2` and sharp cost bounds `dLow = 0 ≤ c, c_N ≤ 1 = dBar`: stage cost
is identically `1`, terminal cost is identically `0`, so `\bar{a} = 2` and `\mathcal{Z} = [-2, 2]`,
yet every transition from `(x, s)` with `s ∈ [-2, -1)` (for example `(x, -\bar{a}) = (x, -2)`)
exits `\mathcal{Z}` deterministically (`s - c'(x, u) = s - 1 < -2`). -/
noncomputable def cvarStateSetExitModel :
    ControlSystemModel ℝ (Set.Icc (0 : ℝ) 1) ℝ where
  horizon := 1
  dynamics := fun x _u _w ↦ x
  measurable_dynamics := measurable_fst
  disturbanceKernel := Kernel.const (ℝ × Set.Icc (0 : ℝ) 1) (Measure.dirac (0 : ℝ))
  isMarkovKernel := inferInstance
  stageCost := fun _x _u ↦ 1
  measurable_stageCost := measurable_const
  terminalCost := fun _x ↦ 0
  measurable_terminalCost := measurable_const
  costLowerBound := 0
  le_stageCost := fun _ _ ↦ by norm_num
  le_terminalCost := fun _ ↦ le_rfl

theorem cvarStateSetExitModel_cumCostSpan :
    cvarStateSetExitModel.cumCostSpan 1 = 2 := by
  simp [ControlSystemModel.cumCostSpan_def, cvarStateSetExitModel]
  norm_num

theorem cvarStateSetExitModel_cvarStateSet :
    cvarStateSetExitModel.cvarStateSet 1 = Set.Icc (-2 : ℝ) 2 := by
  rw [ControlSystemModel.cvarStateSet_def, cvarStateSetExitModel_cumCostSpan]

theorem cvarStateSetExitModel_hasUpperCostBound :
    cvarStateSetExitModel.HasUpperCostBound 1 :=
  ⟨fun _ _ ↦ le_rfl, fun _ ↦ by dsimp only [cvarStateSetExitModel]; norm_num⟩

/-- `cvarStateSetExitModel` satisfies `Assumption2` with continuous `c` and `c_N`. -/
theorem cvarStateSetExitModel_assumption2 :
    cvarStateSetExitModel.Assumption2 1 :=
  ControlSystemModel.Assumption2.of_continuous cvarStateSetExitModel
    (isContinuousKernel_const (Measure.dirac (0 : ℝ)))
    continuous_fst continuous_const continuous_const
    cvarStateSetExitModel_hasUpperCostBound

/-- For any initial threshold `s ∈ [-2, -1)` (in particular `s = -\bar{a} = -2 ∈ \mathcal{Z}`),
every `(u, w)` forces `s - c'(x, u) = s - 1 ∉ \mathcal{Z} = [-2, 2]`, so Algorithm 2
(`main.tex` lines 371–377) evaluates `J_1` outside `S × \mathcal{Z}` if restricted to
`S × \mathcal{Z}`. -/
theorem cvarStateSetExitModel_next_not_mem (x : ℝ) {s : ℝ} (hs : s < -1)
    (u : Set.Icc (0 : ℝ) 1) :
    s - cvarStateSetExitModel.translatedStageCost x u ∉
      cvarStateSetExitModel.cvarStateSet 1 := by
  rw [cvarStateSetExitModel_cvarStateSet, ControlSystemModel.translatedStageCost_def,
    Set.mem_Icc, not_and_or]
  left
  dsimp only [cvarStateSetExitModel]
  linarith

/-- Under `cvarStateSetExitModel`, for every `x ∈ ℝ`, every `s ∈ [-2, -1)` (including
`s = -\bar{a} = -2 ∈ \mathcal{Z}`), and EVERY measurable augmented policy `π ∈ \Pi`, the terminal
threshold `S_1 = ω.2.2` exits `\mathcal{Z} = [-2, 2]` almost surely (so a trajectory measure
restricted to `(S × \mathcal{Z} × A)^N × S × \mathcal{Z}` as in Eq. (42)
assigns mass `0` to the entire space). -/
theorem cvarStateSetExitModel_augTrajMeasure_exit
    (π : AugPolicy ℝ (Set.Icc (0 : ℝ) 1))
    (hπ : IsMeasurableAugPolicy cvarStateSetExitModel.horizon π)
    (x : ℝ) {s : ℝ} (hs : s < -1) :
    ∀ᵐ ω ∂(augTrajMeasure cvarStateSetExitModel π hπ x s),
      ω.2.2 ∉ cvarStateSetExitModel.cvarStateSet 1 := by
  refine (augTrajFromEndKernel_ae_validThresholdSeq cvarStateSetExitModel π hπ
    le_rfl x s).mono fun ω hω ↦ ?_
  have h_eq : ω.2.2 = s - 1 := by
    have h2 : ω.2.2 = s - ∑ j : Fin 1,
        cvarStateSetExitModel.translatedStageCost (ω.1 j).1 (ω.1 j).2.2 := hω.2
    rw [Fin.sum_univ_one] at h2
    simpa [ControlSystemModel.translatedStageCost_def, cvarStateSetExitModel] using h2
  rw [h_eq, cvarStateSetExitModel_cvarStateSet, Set.mem_Icc, not_and_or]
  left
  linarith

end DomainBoundaryCounterexample

end Papers.arxiv_2108_01771

