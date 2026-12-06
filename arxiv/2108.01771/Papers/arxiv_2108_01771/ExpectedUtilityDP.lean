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

public import PaperLib.MeasureTheory.Constructions.SuslinSpace
import PaperLib.MeasureTheory.Constructions.UscMaximumSelection
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2108_01771.ControlModel
public import Papers.arxiv_2108_01771.RiskAversion

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import PaperLib.MeasureTheory.Constructions.SuslinRadon
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Markov Trajectory Measures, Measurable Selection, and Algorithm 1 Optimality

This module connects the recursive dynamic programming definitions in
`Papers.arxiv_2108_01771.ControlModel` to canonical trajectory probability measures $P_x^\pi$ on
$(\Omega, \mathcal{B}_\Omega)$ and proves the full measurable-selection and optimality theory for
Exponential Utility optimal control (Section II-B, Section III-A, Assumption 1, Remark 1,
Assumption 2, Algorithm 1, and Remark 3) of Smith and Chapman (2021), arXiv:2108.01771:

1. **Markov Trajectory Kernels and Integral Bridges** (`main.tex` lines 203–216, 230):
   constructs the trajectory Markov kernel `markovTrajFromEndKernel` and probability measure
   `markovTrajMeasure` ($P_x^\pi$) on `Trajectory S A M.horizon`, and proves that expectations
   and exponential moments against $P_x^\pi$ coincide with the backward recursions
   `policyExpMomentFromEnd`, `policyEU`, `policyTranslatedExpectation`, and `policyExpectation`.
2. **Assumption 1 & Remark 1 Finiteness** (`main.tex` lines 218–225, 295–306):
   formalizes `ControlSystemModel.Assumption1EU` directly via integrable exponential moments,
   proves its `EReal` finiteness consequence for $V_\theta^*$ (`Remark 1`) without requiring
   upper cost bounds, and proves that `HasUpperCostBound` implies `Assumption1EU`.
3. **Continuous Stochastic Kernels, Suslin Inner Regularity, and L.S.C. Preservation**
   (`main.tex` lines 201, 312–322, 381–383, Footnote 9, Assumption 2, Theorem 1):
   formalizes `IsContinuousKernel`, proves `continuous_integral_of_isContinuousKernel` for bounded
   jointly continuous integrands on pseudometrizable Suslin Borel spaces via inner compact
   regularity and Portmanteau open-set liminf, and proves
   `lowerSemicontinuous_integral_of_isContinuousKernel` for bounded lower semicontinuous integrands
   via monotone Yosida infimal-convolution approximation.
4. **Assumption 2 and Full Algorithm 1 Optimality** (`main.tex` lines 312–336):
   proves that every Algorithm 1 iterate $V_t^\theta$ is lower semicontinuous, Borel measurable, and
   bounded, extracts Borel-measurable Bellman selectors $\mu_t^\theta : S \to A$ via
   `MeasureTheory.exists_measurable_mem_argmaxCorrespondence_of_upperSemicontinuous`, and proves
   that $\pi_\theta^* := (\mu_0^\theta, \dots, \mu_{N-1}^\theta)$ satisfies $V_\theta^*(x) =
   \rho_{\theta, x}^{\pi_\theta^*}(Z) = V_0^\theta(x) = \underline{b} + V_0'^\theta(x)$
   (Algorithm 1 and Remark 3).

## Main declarations

* `Papers.arxiv_2108_01771.trajSuccEquiv`, `markovTrajFromEndKernel`, `markovTrajMeasure`:
  canonical Markov trajectory kernels and probability measures $P_x^\pi$.
* `Papers.arxiv_2108_01771.expUtility_markovTrajMeasure_eq_policyEU` and
  `integral_cumulativeCost_eq_policyExpectation`: exact integral bridges from $P_x^\pi$ to
  `policyEU` and `policyExpectation`.
* `Papers.arxiv_2108_01771.ControlSystemModel.Assumption1EU`,
  `Papers.arxiv_2108_01771.ControlSystemModel.optimalEUValueEReal`, and
  `cumCostLowerBound_le_optimalEUValueEReal_lt_top`: Assumption 1 and Remark 1 finiteness.
* `Papers.arxiv_2108_01771.IsContinuousKernel`,
  `Papers.arxiv_2108_01771.continuous_integral_of_isContinuousKernel`, and
  `Papers.arxiv_2108_01771.lowerSemicontinuous_integral_of_isContinuousKernel`: continuous
  stochastic kernel integration theorems for bounded continuous and l.s.c. integrands.
* `Papers.arxiv_2108_01771.ControlSystemModel.Assumption2`,
  `euDPFromEnd_lsc_and_bounds`, and `exists_euOptimalPolicy_of_assumption2`: Assumption 2 and full
  Algorithm 1 + Remark 3 measurable selector existence and optimality.

## Source correspondence

* Section II-B & II-C (`main.tex` lines 198–242, Eq. (5)):
  `trajSuccEquiv`, `ControlSystemModel.nextStateKernel`, `markovTrajFromEndKernel`,
  `markovTrajMeasure`, `integral_exp_cumulativeCost_eq_policyExpMoment`,
  `expUtility_markovTrajMeasure_eq_policyEU`,
  `integral_translatedCumulativeCost_eq_policyTranslatedExpectation`,
  `integral_cumulativeCost_eq_policyExpectation`.
* Assumption 1 & Remark 1 (`main.tex` lines 218–224, 295–306):
  `ControlSystemModel.Assumption1EU`, `hasUpperCostBound_imp_assumption1EU`,
  `policyEUEReal`, `ControlSystemModel.optimalEUValueEReal`,
  `cumCostLowerBound_le_optimalEUValueEReal_lt_top`.
* Assumption 2, Algorithm 1, & Remark 3 (`main.tex` lines 312–336, Footnote 9):
  `IsContinuousKernel`, `continuous_integral_of_isContinuousKernel`,
  `lowerSemicontinuous_integral_of_isContinuousKernel`, `ControlSystemModel.Assumption2`,
  `ControlSystemModel.Assumption2.of_continuous`, `euDPFromEnd_lsc_and_bounds`,
  `lsc_uncurry_euDPActionValue`, `exists_euOptimalPolicy_of_assumption2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2108_01771

/-! ## Section II-B: Trajectory Measurable Equivalence and Markov Trajectory Measures -/

section MarkovTrajectoryMeasure

/-- Canonical measurable equivalence splitting off the initial `(x₀, u₀)` pair of a
`(k + 1)`-step trajectory `Trajectory S A (k + 1) ≃ᵐ (S × A) × Trajectory S A k`. -/
@[expose]
def trajSuccEquiv (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] (k : ℕ) :
    Trajectory S A (k + 1) ≃ᵐ (S × A) × Trajectory S A k where
  toFun ω := (ω.1 0, (Fin.tail ω.1, ω.2))
  invFun p := (Fin.cons p.1 p.2.1, p.2.2)
  left_inv ω := Prod.ext (Fin.cons_self_tail ω.1) rfl
  right_inv p := by
    rcases p with ⟨xu, tail, xN⟩
    simp only [Fin.cons_zero, Fin.tail_cons]
  measurable_toFun := by
    refine ((measurable_pi_apply (0 : Fin (k + 1))).comp measurable_fst).prodMk ?_
    exact (measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply i.succ).comp measurable_fst).prodMk measurable_snd
  measurable_invFun := by
    refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk (measurable_snd.comp measurable_snd)
    refine Fin.cases measurable_fst (fun j ↦ ?_) i
    exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)

@[simp, grind =]
theorem trajSuccEquiv_apply {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (k : ℕ) (ω : Trajectory S A (k + 1)) :
    trajSuccEquiv S A k ω = (ω.1 0, (Fin.tail ω.1, ω.2)) := by rfl

@[simp, grind =]
theorem trajSuccEquiv_symm_apply {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (k : ℕ) (p : (S × A) × Trajectory S A k) :
    (trajSuccEquiv S A k).symm p = (Fin.cons p.1 p.2.1, p.2.2) := by rfl

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- One-step next-state Markov kernel `x ↦ (M.disturbanceKernel (x, μ x)).map (M.dynamics x (μ x))`
induced by a Borel measurable feedback map `μ : S → A`. -/
@[expose]
noncomputable def ControlSystemModel.nextStateKernel (M : ControlSystemModel S A D)
    (μ : S → A) (hμ : Measurable μ) : Kernel S S where
  toFun x := (M.disturbanceKernel (x, μ x)).map (M.dynamics x (μ x))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    let η : Kernel S D := M.disturbanceKernel.comap (fun x ↦ (x, μ x)) (measurable_id.prodMk hμ)
    have hstep : Measurable (fun q : S × D ↦ M.dynamics q.1 (μ q.1) q.2) :=
      M.measurable_dynamics.comp (measurable_fst.prodMk ((hμ.comp measurable_fst).prodMk
        measurable_snd))
    have heq : (fun x : S ↦ ((M.disturbanceKernel (x, μ x)).map (M.dynamics x (μ x))) s) =
        fun x : S ↦ η x (Prod.mk x ⁻¹' {q : S × D | M.dynamics q.1 (μ q.1) q.2 ∈ s}) := by
      ext x
      rw [Measure.map_apply (M.measurable_dynamics_right x (μ x)) hs]
      rfl
    rw [heq]
    exact Kernel.measurable_kernel_prodMk_left (hstep hs)

@[simp]
theorem ControlSystemModel.nextStateKernel_apply (M : ControlSystemModel S A D)
    (μ : S → A) (hμ : Measurable μ) (x : S) :
    M.nextStateKernel μ hμ x = (M.disturbanceKernel (x, μ x)).map (M.dynamics x (μ x)) := by rfl

instance ControlSystemModel.isMarkovKernel_nextStateKernel (M : ControlSystemModel S A D)
    (μ : S → A) (hμ : Measurable μ) :
    IsMarkovKernel (M.nextStateKernel μ hμ) where
  isProbabilityMeasure x :=
    (Measure.isProbabilityMeasure_map_iff (M.measurable_dynamics_right x (μ x)).aemeasurable).mpr
      inferInstance

/-- Integration against `M.nextStateKernel μ hμ x` reduces to integration against the disturbance
distribution `M.disturbanceKernel (x, μ x)`. -/
theorem ControlSystemModel.integral_nextStateKernel (M : ControlSystemModel S A D)
    (μ : S → A) (hμ : Measurable μ) (x : S) {g : S → ℝ} (hg : Measurable g) :
    ∫ y, g y ∂(M.nextStateKernel μ hμ x) =
      ∫ w, g (M.dynamics x (μ x) w) ∂(M.disturbanceKernel (x, μ x)) :=
  integral_map (M.measurable_dynamics_right x (μ x)).aemeasurable hg.aestronglyMeasurable

/-- One-step trajectory Markov kernel lifting a tail trajectory kernel `K_tail` by prepending
`(x, μ x)` and pushing forward along `M.nextStateKernel μ hμ`. -/
@[expose]
noncomputable def markovTrajStepKernel (M : ControlSystemModel S A D)
    (μ : S → A) (hμ : Measurable μ) {k : ℕ}
    (K_tail : Kernel S (Trajectory S A k)) [IsMarkovKernel K_tail] :
    {κ : Kernel S (Trajectory S A (k + 1)) // IsMarkovKernel κ} := by
  let K_comp : Kernel S (Trajectory S A k) := K_tail ∘ₖ M.nextStateKernel μ hμ
  let φ : S × Trajectory S A k → Trajectory S A (k + 1) :=
    fun q ↦ (trajSuccEquiv S A k).symm ((q.1, μ q.1), q.2)
  have hφ : Measurable φ :=
    (trajSuccEquiv S A k).symm.measurable.comp
      ((measurable_fst.prodMk (hμ.comp measurable_fst)).prodMk measurable_snd)
  let κ : Kernel S (Trajectory S A (k + 1)) :=
    { toFun := fun x ↦ (K_comp x).map (fun ω' ↦ φ (x, ω'))
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        have heq : (fun x : S ↦ ((K_comp x).map (fun ω' ↦ φ (x, ω'))) s) =
            fun x : S ↦ K_comp x (Prod.mk x ⁻¹' (φ ⁻¹' s)) := by
          ext x
          exact Measure.map_apply (hφ.comp measurable_prodMk_left) hs
        rw [heq]
        exact Kernel.measurable_kernel_prodMk_left (hφ hs) }
  have hκ : IsMarkovKernel κ :=
    ⟨fun x ↦ (Measure.isProbabilityMeasure_map_iff
      (hφ.comp measurable_prodMk_left).aemeasurable).mpr (IsMarkovKernel.isProbabilityMeasure x)⟩
  exact ⟨κ, hκ⟩

/-- Inductive Markov kernel bundle constructing the last `k ≤ M.horizon` steps of a Markov
policy trajectory kernel together with its `IsMarkovKernel` proof. -/
@[expose]
noncomputable def markovTrajFromEndBundle (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (hπ : IsMeasurableMarkovPolicy M.horizon π) :
    (k : ℕ) → k ≤ M.horizon → {κ : Kernel S (Trajectory S A k) // IsMarkovKernel κ}
  | 0, _ =>
    ⟨Kernel.deterministic (fun x : S ↦ (Fin.elim0, x))
      (measurable_const.prodMk measurable_id), inferInstance⟩
  | k + 1, hk =>
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    have ht : M.horizon - (k + 1) < M.horizon := by omega
    let prev := markovTrajFromEndBundle M π hπ k hk_le
    let _ : IsMarkovKernel prev.1 := prev.2
    markovTrajStepKernel M (π (M.horizon - (k + 1))) (hπ _ ht) prev.1

/-- Markov trajectory kernel `x ↦ P_x^\pi` on `Trajectory S A k` for the last `k ≤ N` time steps
of a Borel-measurable Markov policy `π ∈ Π'`. -/
@[expose]
noncomputable def markovTrajFromEndKernel (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (hπ : IsMeasurableMarkovPolicy M.horizon π)
    (k : ℕ) (hk : k ≤ M.horizon) : Kernel S (Trajectory S A k) :=
  (markovTrajFromEndBundle M π hπ k hk).1

instance isMarkovKernel_markovTrajFromEndKernel (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (hπ : IsMeasurableMarkovPolicy M.horizon π)
    (k : ℕ) (hk : k ≤ M.horizon) :
    IsMarkovKernel (markovTrajFromEndKernel M π hπ k hk) :=
  (markovTrajFromEndBundle M π hπ k hk).2

/-- Trajectory probability measure `P_x^\pi` on `(Trajectory S A M.horizon, \mathcal{B}_\Omega)`
induced by initial state `x ∈ S` and Borel-measurable Markov policy `π ∈ Π'`
(Section II-B, `main.tex` line 215). -/
@[expose]
noncomputable def markovTrajMeasure (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    Measure (Trajectory S A M.horizon) :=
  markovTrajFromEndKernel M π hπ M.horizon le_rfl x

instance isProbabilityMeasure_markovTrajMeasure (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    IsProbabilityMeasure (markovTrajMeasure M π hπ x) :=
  IsMarkovKernel.isProbabilityMeasure x

private theorem integral_markovTrajStepKernel (M : ControlSystemModel S A D)
    (μ : S → A) (hμ : Measurable μ) {k : ℕ}
    (K_tail : Kernel S (Trajectory S A k)) [IsMarkovKernel K_tail]
    {g : Trajectory S A (k + 1) → ℝ} (hg : Measurable g)
    (hbdd : ∃ C : ℝ, ∀ ω, |g ω| ≤ C) (x : S) :
    ∫ ω, g ω ∂((markovTrajStepKernel M μ hμ K_tail).1 x) =
      ∫ w, (∫ ω', g ((trajSuccEquiv S A k).symm ((x, μ x), ω'))
        ∂(K_tail (M.dynamics x (μ x) w))) ∂(M.disturbanceKernel (x, μ x)) := by
  rcases hbdd with ⟨C, hC⟩
  let K_comp : Kernel S (Trajectory S A k) := K_tail ∘ₖ M.nextStateKernel μ hμ
  let ψ : Trajectory S A k → Trajectory S A (k + 1) :=
    fun ω' ↦ (trajSuccEquiv S A k).symm ((x, μ x), ω')
  have hψ : Measurable ψ :=
    (trajSuccEquiv S A k).symm.measurable.comp (measurable_const.prodMk measurable_id)
  change ∫ ω, g ω ∂((K_comp x).map ψ) = _
  rw [integral_map hψ.aemeasurable hg.aestronglyMeasurable]
  have hint : Integrable (fun ω' ↦ g (ψ ω')) (K_comp x) := by
    refine Integrable.of_mem_Icc (-C) C (hg.comp hψ).aemeasurable
      (Eventually.of_forall fun ω' ↦ abs_le.mp (hC (ψ ω')))
  rw [show K_comp x = (K_tail ∘ₖ M.nextStateKernel μ hμ) x from rfl,
    Kernel.integral_comp hint]
  have h_inner_meas : Measurable (fun y : S ↦ ∫ ω', g (ψ ω') ∂(K_tail y)) := by
    let G : S → Trajectory S A k → ℝ := fun _ ω' ↦ g (ψ ω')
    have hG : StronglyMeasurable (Function.uncurry G) :=
      ((hg.comp hψ).comp measurable_snd).stronglyMeasurable
    exact hG.integral_kernel_prod_right.measurable
  rw [← M.integral_nextStateKernel μ hμ x h_inner_meas]

/-- Recursive one-step expectation formula for bounded measurable functionals under
`markovTrajFromEndKernel`. -/
theorem integral_markovTrajFromEndKernel_succ (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (hπ : IsMeasurableMarkovPolicy M.horizon π)
    {k : ℕ} (hk : k + 1 ≤ M.horizon)
    {g : Trajectory S A (k + 1) → ℝ} (hg : Measurable g)
    (hbdd : ∃ C : ℝ, ∀ ω, |g ω| ≤ C) (x : S) :
    ∫ ω, g ω ∂(markovTrajFromEndKernel M π hπ (k + 1) hk x) =
      ∫ w, (∫ ω', g ((trajSuccEquiv S A k).symm ((x, π (M.horizon - (k + 1)) x), ω'))
        ∂(markovTrajFromEndKernel M π hπ k (Nat.le_of_succ_le hk)
          (M.dynamics x (π (M.horizon - (k + 1)) x) w)))
        ∂(M.disturbanceKernel (x, π (M.horizon - (k + 1)) x)) := by
  have ht : M.horizon - (k + 1) < M.horizon := by omega
  let hk_le := Nat.le_of_succ_le hk
  have : IsMarkovKernel (markovTrajFromEndKernel M π hπ k hk_le) :=
    isMarkovKernel_markovTrajFromEndKernel M π hπ k hk_le
  exact integral_markovTrajStepKernel M (π (M.horizon - (k + 1))) (hπ _ ht)
    (markovTrajFromEndKernel M π hπ k hk_le) hg hbdd x

/-- Zero-step expectation formula under `markovTrajFromEndKernel`. -/
theorem integral_markovTrajFromEndKernel_zero (M : ControlSystemModel S A D)
    (π : MarkovPolicy S A) (hπ : IsMeasurableMarkovPolicy M.horizon π)
    {g : Trajectory S A 0 → ℝ} (hg : Measurable g) (x : S) :
    ∫ ω, g ω ∂(markovTrajFromEndKernel M π hπ 0 (Nat.zero_le _) x) = g (Fin.elim0, x) := by
  rw [show markovTrajFromEndKernel M π hπ 0 (Nat.zero_le _) =
      Kernel.deterministic (fun s : S ↦ ((Fin.elim0 : Fin 0 → S × A), s))
        (measurable_const.prodMk measurable_id) from rfl]
  exact Kernel.integral_deterministic' _ hg.stronglyMeasurable

/-- Tail cumulative cost over the final `k` steps of a trajectory `Trajectory S A k`. -/
@[expose]
def ControlSystemModel.tailCost (M : ControlSystemModel S A D) :
    (k : ℕ) → Trajectory S A k → ℝ
  | k, ω => M.terminalCost ω.2 + ∑ t : Fin k, M.stageCost (ω.1 t).1 (ω.1 t).2

theorem ControlSystemModel.tailCost_def (M : ControlSystemModel S A D)
    (k : ℕ) (ω : Trajectory S A k) :
    M.tailCost k ω = M.terminalCost ω.2 + ∑ t : Fin k, M.stageCost (ω.1 t).1 (ω.1 t).2 := by rfl

/-- At `k = M.horizon`, `M.tailCost M.horizon` coincides definitionally with `M.cumulativeCost`. -/
@[simp, grind =]
theorem ControlSystemModel.tailCost_horizon (M : ControlSystemModel S A D)
    (ω : Trajectory S A M.horizon) :
    M.tailCost M.horizon ω = M.cumulativeCost ω := by rfl

/-- Translated non-negative tail cumulative cost over the final `k` steps of a trajectory. -/
@[expose]
def ControlSystemModel.tailTranslatedCost (M : ControlSystemModel S A D) :
    (k : ℕ) → Trajectory S A k → ℝ
  | k, ω => M.translatedTerminalCost ω.2 +
      ∑ t : Fin k, M.translatedStageCost (ω.1 t).1 (ω.1 t).2

theorem ControlSystemModel.tailTranslatedCost_def (M : ControlSystemModel S A D)
    (k : ℕ) (ω : Trajectory S A k) :
    M.tailTranslatedCost k ω =
      M.translatedTerminalCost ω.2 +
        ∑ t : Fin k, M.translatedStageCost (ω.1 t).1 (ω.1 t).2 := by rfl

/-- At `k = M.horizon`, `M.tailTranslatedCost M.horizon` coincides definitionally with
`M.translatedCumulativeCost`. -/
@[simp, grind =]
theorem ControlSystemModel.tailTranslatedCost_horizon (M : ControlSystemModel S A D)
    (ω : Trajectory S A M.horizon) :
    M.tailTranslatedCost M.horizon ω = M.translatedCumulativeCost ω := by rfl

/-- Decomposition of `tailCost (k + 1)` along `(trajSuccEquiv S A k).symm`. -/
theorem ControlSystemModel.tailCost_succ (M : ControlSystemModel S A D)
    (k : ℕ) (x : S) (u : A) (ω' : Trajectory S A k) :
    M.tailCost (k + 1) ((trajSuccEquiv S A k).symm ((x, u), ω')) =
      M.stageCost x u + M.tailCost k ω' := by
  simp only [M.tailCost_def, trajSuccEquiv_symm_apply, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  ring

/-- Decomposition of `tailTranslatedCost (k + 1)` along `(trajSuccEquiv S A k).symm`. -/
theorem ControlSystemModel.tailTranslatedCost_succ (M : ControlSystemModel S A D)
    (k : ℕ) (x : S) (u : A) (ω' : Trajectory S A k) :
    M.tailTranslatedCost (k + 1) ((trajSuccEquiv S A k).symm ((x, u), ω')) =
      M.translatedStageCost x u + M.tailTranslatedCost k ω' := by
  simp only [M.tailTranslatedCost_def, trajSuccEquiv_symm_apply, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  ring

/-- Borel measurability of `M.tailCost k` for every `k : ℕ`. -/
theorem ControlSystemModel.measurable_tailCost (M : ControlSystemModel S A D) (k : ℕ) :
    Measurable (M.tailCost k) := by
  refine (M.measurable_terminalCost.comp measurable_snd).add ?_
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  exact M.measurable_stageCost.comp (measurable_pi_apply t |>.comp measurable_fst)

/-- Borel measurability of `M.tailTranslatedCost k` for every `k : ℕ`. -/
theorem ControlSystemModel.measurable_tailTranslatedCost (M : ControlSystemModel S A D) (k : ℕ) :
    Measurable (M.tailTranslatedCost k) := by
  refine (M.measurable_translatedTerminalCost.comp measurable_snd).add ?_
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  exact M.measurable_translatedStageCost.comp (measurable_pi_apply t |>.comp measurable_fst)

/-- Borel measurability of `M.cumulativeCost` (Section II-B, `main.tex` line 203). -/
theorem ControlSystemModel.measurable_cumulativeCost (M : ControlSystemModel S A D) :
    Measurable M.cumulativeCost :=
  M.measurable_tailCost M.horizon

/-- Borel measurability of `M.translatedCumulativeCost`. -/
theorem ControlSystemModel.measurable_translatedCumulativeCost (M : ControlSystemModel S A D) :
    Measurable M.translatedCumulativeCost :=
  M.measurable_tailTranslatedCost M.horizon

/-- Lower and upper bounds on `M.tailCost k` under `M.HasUpperCostBound dBar`. -/
theorem ControlSystemModel.tailCost_bounds (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) (k : ℕ) (ω : Trajectory S A k) :
    ((k : ℝ) + 1) * M.costLowerBound ≤ M.tailCost k ω ∧
      M.tailCost k ω ≤ ((k : ℝ) + 1) * dBar := by
  simp only [tailCost_def]
  have h1 : M.costLowerBound ≤ M.terminalCost ω.2 := M.le_terminalCost ω.2
  have h2 : M.terminalCost ω.2 ≤ dBar := hM.2 ω.2
  have h3 : (k : ℝ) * M.costLowerBound ≤
      ∑ t : Fin k, M.stageCost (ω.1 t).1 (ω.1 t).2 := by
    calc (k : ℝ) * M.costLowerBound
        = ∑ _t : Fin k, M.costLowerBound := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t : Fin k, M.stageCost (ω.1 t).1 (ω.1 t).2 :=
          Finset.sum_le_sum fun t _ ↦ M.le_stageCost _ _
  have h4 : ∑ t : Fin k, M.stageCost (ω.1 t).1 (ω.1 t).2 ≤ (k : ℝ) * dBar := by
    calc ∑ t : Fin k, M.stageCost (ω.1 t).1 (ω.1 t).2
        ≤ ∑ _t : Fin k, dBar := Finset.sum_le_sum fun t _ ↦ hM.1 _ _
      _ = (k : ℝ) * dBar := by simp [Finset.sum_const, nsmul_eq_mul]
  constructor <;> linarith

/-- Non-negativity and upper bound on `M.tailTranslatedCost k` under `M.HasUpperCostBound dBar`. -/
theorem ControlSystemModel.tailTranslatedCost_bounds (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) (k : ℕ) (ω : Trajectory S A k) :
    0 ≤ M.tailTranslatedCost k ω ∧
      M.tailTranslatedCost k ω ≤ (dBar - M.costLowerBound) * ((k : ℝ) + 1) := by
  simp only [tailTranslatedCost_def]
  have h1 : 0 ≤ M.translatedTerminalCost ω.2 := M.translatedTerminalCost_nonneg ω.2
  have h2 : M.translatedTerminalCost ω.2 ≤ dBar - M.costLowerBound :=
    M.translatedTerminalCost_le hM ω.2
  have h3 : 0 ≤ ∑ t : Fin k, M.translatedStageCost (ω.1 t).1 (ω.1 t).2 :=
    Finset.sum_nonneg fun t _ ↦ M.translatedStageCost_nonneg _ _
  have h4 : ∑ t : Fin k, M.translatedStageCost (ω.1 t).1 (ω.1 t).2 ≤
      (dBar - M.costLowerBound) * (k : ℝ) := by
    calc ∑ t : Fin k, M.translatedStageCost (ω.1 t).1 (ω.1 t).2
        ≤ ∑ _t : Fin k, (dBar - M.costLowerBound) :=
          Finset.sum_le_sum fun t _ ↦ M.translatedStageCost_le hM _ _
      _ = (dBar - M.costLowerBound) * (k : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  constructor <;> linarith

/-- Under `M.HasUpperCostBound dBar`, `∫ exp((-θ/2) * Z_tail) dP_x^π = policyExpMomentFromEnd`
for every `k ≤ M.horizon` and every `θ : ℝ`. -/
theorem integral_exp_tailCost_eq_policyExpMomentFromEnd (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) (θ : ℝ)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) :
    ∀ {k : ℕ} (hk : k ≤ M.horizon) (x : S),
      ∫ ω, Real.exp ((-θ / 2) * M.tailCost k ω) ∂(markovTrajFromEndKernel M π hπ k hk x) =
        M.policyExpMomentFromEnd θ π k x
  | 0, hk, x => by
    have hg0 : Measurable (fun ω : Trajectory S A 0 ↦ Real.exp ((-θ / 2) * M.tailCost 0 ω)) :=
      Real.measurable_exp.comp (measurable_const.mul (M.measurable_tailCost 0))
    rw [integral_markovTrajFromEndKernel_zero M π hπ hg0 x]
    simp [ControlSystemModel.tailCost_def, ControlSystemModel.policyExpMomentFromEnd_zero]
  | k + 1, hk, x => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    let g : Trajectory S A (k + 1) → ℝ := fun ω ↦ Real.exp ((-θ / 2) * M.tailCost (k + 1) ω)
    have hg_meas : Measurable g :=
      Real.measurable_exp.comp (measurable_const.mul (M.measurable_tailCost (k + 1)))
    have h_bdd : ∃ C : ℝ, ∀ ω, |g ω| ≤ C := by
      let B : ℝ := max |(((k + 1 : ℕ) : ℝ) + 1) * M.costLowerBound|
        |(((k + 1 : ℕ) : ℝ) + 1) * dBar|
      refine ⟨Real.exp (|(-θ / 2)| * B), fun ω ↦ ?_⟩
      have hb := M.tailCost_bounds hM (k + 1) ω
      have h_low_B : -B ≤ (((k + 1 : ℕ) : ℝ) + 1) * M.costLowerBound := by
        have h1 := neg_abs_le ((((k + 1 : ℕ) : ℝ) + 1) * M.costLowerBound)
        have h2 := le_max_left |(((k + 1 : ℕ) : ℝ) + 1) * M.costLowerBound|
          |(((k + 1 : ℕ) : ℝ) + 1) * dBar|
        linarith
      have h_high_B : (((k + 1 : ℕ) : ℝ) + 1) * dBar ≤ B := by
        have h1 := le_abs_self ((((k + 1 : ℕ) : ℝ) + 1) * dBar)
        have h2 := le_max_right |(((k + 1 : ℕ) : ℝ) + 1) * M.costLowerBound|
          |(((k + 1 : ℕ) : ℝ) + 1) * dBar|
        linarith
      have habs : |M.tailCost (k + 1) ω| ≤ B :=
        abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left habs (abs_nonneg _))))
    rw [integral_markovTrajFromEndKernel_succ M π hπ hk hg_meas h_bdd x]
    let u := π (M.horizon - (k + 1)) x
    have h_inner : ∀ w : D,
        (∫ ω', g ((trajSuccEquiv S A k).symm ((x, u), ω'))
          ∂(markovTrajFromEndKernel M π hπ k hk_le (M.dynamics x u w))) =
        Real.exp ((-θ / 2) * M.stageCost x u) *
          M.policyExpMomentFromEnd θ π k (M.dynamics x u w) := fun w ↦ by
      have h_eq : (fun ω' : Trajectory S A k ↦
          g ((trajSuccEquiv S A k).symm ((x, u), ω'))) =
          fun ω' : Trajectory S A k ↦
            Real.exp ((-θ / 2) * M.stageCost x u) *
              Real.exp ((-θ / 2) * M.tailCost k ω') := by
        ext ω'
        dsimp only [g]
        rw [M.tailCost_succ k x u ω', mul_add, Real.exp_add]
      rw [h_eq, integral_const_mul,
        integral_exp_tailCost_eq_policyExpMomentFromEnd M hM θ hπ hk_le (M.dynamics x u w)]
    have h_outer : (fun w : D ↦ ∫ ω', g ((trajSuccEquiv S A k).symm ((x, u), ω'))
          ∂(markovTrajFromEndKernel M π hπ k (Nat.le_of_succ_le hk) (M.dynamics x u w))) =
        fun w : D ↦ Real.exp ((-θ / 2) * M.stageCost x u) *
          M.policyExpMomentFromEnd θ π k (M.dynamics x u w) :=
      funext h_inner
    rw [h_outer, integral_const_mul]
    rfl

/-- At `t = 0`, the exponential moment of cumulative cost under `markovTrajMeasure M π hπ x`
coincides with `M.policyExpMoment θ π 0 x`. -/
theorem integral_exp_cumulativeCost_eq_policyExpMoment (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) (θ : ℝ)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    ∫ ω, Real.exp ((-θ / 2) * M.cumulativeCost ω) ∂(markovTrajMeasure M π hπ x) =
      M.policyExpMoment θ π 0 x :=
  integral_exp_tailCost_eq_policyExpMomentFromEnd M hM θ hπ le_rfl x

/-- Exact identity between `expUtility (markovTrajMeasure M π hπ x) θ M.cumulativeCost` and
`M.policyEU θ π x` (Eq. (5), `main.tex` line 230). -/
theorem expUtility_markovTrajMeasure_eq_policyEU (M : ControlSystemModel S A D)
    {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    expUtility (markovTrajMeasure M π hπ x) θ M.cumulativeCost = M.policyEU θ π x := by
  rw [expUtility_apply, integral_exp_cumulativeCost_eq_policyExpMoment M hM θ hπ x,
    M.policyEU_eq_log_policyExpMoment hθ hM hπ x]

private lemma integrable_exp_translatedCumulativeCost (M : ControlSystemModel S A D)
    {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    Integrable (fun ω ↦ Real.exp ((-θ / 2) * M.translatedCumulativeCost ω))
      (markovTrajMeasure M π hπ x) := by
  have hθ_pos : 0 ≤ -θ / 2 := by linarith
  refine Integrable.of_mem_Icc 1 (Real.exp ((-θ / 2) * M.cumCostSpan dBar))
    (Real.measurable_exp.comp (measurable_const.mul
      M.measurable_translatedCumulativeCost)).aemeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have h1 : 1 ≤ Real.exp ((-θ / 2) * M.translatedCumulativeCost ω) := by
    simpa using Real.exp_le_exp.mpr (mul_nonneg hθ_pos (M.translatedCumulativeCost_nonneg ω))
  have h2 : Real.exp ((-θ / 2) * M.translatedCumulativeCost ω) ≤
      Real.exp ((-θ / 2) * M.cumCostSpan dBar) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (M.translatedCumulativeCost_le_cumCostSpan hM ω) hθ_pos)
  exact ⟨h1, h2⟩

private lemma integral_const_add_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω, (c + f ω) ∂P = c + ∫ ω, f ω ∂P := by
  rw [integral_add (integrable_const c) hf, integral_const, probReal_univ, one_smul]

/-- Exact identity between `expUtilityTranslated (markovTrajMeasure M π hπ x) θ b Z'` and
`M.policyEU θ π x` (Eq. (5), `main.tex` line 230). -/
theorem expUtilityTranslated_markovTrajMeasure_eq_policyEU (M : ControlSystemModel S A D)
    {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    expUtilityTranslated (markovTrajMeasure M π hπ x) θ M.cumCostLowerBound
      M.translatedCumulativeCost = M.policyEU θ π x := by
  have hexp := integrable_exp_translatedCumulativeCost M hθ hM hπ x
  rw [expUtilityTranslated_eq_expUtility hθ.ne M.cumCostLowerBound hexp
      (funext fun ω ↦ M.cumulativeCost_eq ω),
    expUtility_markovTrajMeasure_eq_policyEU M hθ hM hπ x]

/-- Under `M.HasUpperCostBound dBar`, the risk-neutral integral of `tailTranslatedCost k` under
`markovTrajFromEndKernel` coincides with `M.policyTranslatedFromEnd π k x`. -/
theorem integral_tailTranslatedCost_eq_policyTranslatedFromEnd (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) :
    ∀ {k : ℕ} (hk : k ≤ M.horizon) (x : S),
      ∫ ω, M.tailTranslatedCost k ω ∂(markovTrajFromEndKernel M π hπ k hk x) =
        M.policyTranslatedFromEnd π k x
  | 0, hk, x => by
    rw [integral_markovTrajFromEndKernel_zero M π hπ (M.measurable_tailTranslatedCost 0) x]
    simp [ControlSystemModel.tailTranslatedCost_def,
      ControlSystemModel.policyTranslatedFromEnd_zero]
  | k + 1, hk, x => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    let Ck : ℝ := max 0 ((dBar - M.costLowerBound) * ((k : ℝ) + 1))
    have h_bdd : ∃ C : ℝ, ∀ ω, |M.tailTranslatedCost (k + 1) ω| ≤ C := by
      refine ⟨max 0 ((dBar - M.costLowerBound) * (((k + 1 : ℕ) : ℝ) + 1)), fun ω ↦ ?_⟩
      have hb := M.tailTranslatedCost_bounds hM (k + 1) ω
      rw [abs_of_nonneg hb.1]
      exact hb.2.trans (le_max_right _ _)
    rw [integral_markovTrajFromEndKernel_succ M π hπ hk (M.measurable_tailTranslatedCost (k + 1))
      h_bdd x]
    let u := π (M.horizon - (k + 1)) x
    have h_inner : ∀ w : D,
        (∫ ω', M.tailTranslatedCost (k + 1) ((trajSuccEquiv S A k).symm ((x, u), ω'))
          ∂(markovTrajFromEndKernel M π hπ k hk_le (M.dynamics x u w))) =
        M.translatedStageCost x u + M.policyTranslatedFromEnd π k (M.dynamics x u w) := fun w ↦ by
      have h_eq : (fun ω' : Trajectory S A k ↦
          M.tailTranslatedCost (k + 1) ((trajSuccEquiv S A k).symm ((x, u), ω'))) =
          fun ω' : Trajectory S A k ↦
            M.translatedStageCost x u + M.tailTranslatedCost k ω' :=
        funext fun ω' ↦ M.tailTranslatedCost_succ k x u ω'
      have hint : Integrable (M.tailTranslatedCost k)
          (markovTrajFromEndKernel M π hπ k hk_le (M.dynamics x u w)) :=
        Integrable.of_mem_Icc 0 Ck (M.measurable_tailTranslatedCost k).aemeasurable
          (Eventually.of_forall fun ω' ↦
            let hb := M.tailTranslatedCost_bounds hM k ω'
            ⟨hb.1, hb.2.trans (le_max_right _ _)⟩)
      rw [h_eq, integral_const_add_prob _ hint,
        integral_tailTranslatedCost_eq_policyTranslatedFromEnd M hM hπ hk_le (M.dynamics x u w)]
    have h_w_int : Integrable
        (fun w : D ↦ M.policyTranslatedFromEnd π k (M.dynamics x u w))
        (M.disturbanceKernel (x, u)) := by
      have h_meas := (M.measurable_policyTranslatedFromEnd hπ hk_le).comp
        (M.measurable_dynamics_right x u)
      refine Integrable.of_mem_Icc 0 Ck h_meas.aemeasurable (Eventually.of_forall fun w ↦ ?_)
      exact ⟨M.policyTranslatedFromEnd_nonneg π k _,
        (M.policyTranslatedFromEnd_le hM hπ hk_le _).trans (le_max_right _ _)⟩
    have h_outer : (fun w : D ↦ ∫ ω', M.tailTranslatedCost (k + 1)
          ((trajSuccEquiv S A k).symm ((x, u), ω'))
          ∂(markovTrajFromEndKernel M π hπ k (Nat.le_of_succ_le hk) (M.dynamics x u w))) =
        fun w : D ↦ M.translatedStageCost x u + M.policyTranslatedFromEnd π k (M.dynamics x u w) :=
      funext h_inner
    rw [h_outer, integral_const_add_prob _ h_w_int]
    rfl

/-- Exact risk-neutral translated expectation identity
`E_x^\pi(Z') = policyTranslatedExpectation` (`main.tex` lines 215, 418). -/
theorem integral_translatedCumulativeCost_eq_policyTranslatedExpectation
    (M : ControlSystemModel S A D) {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    ∫ ω, M.translatedCumulativeCost ω ∂(markovTrajMeasure M π hπ x) =
      M.policyTranslatedExpectation π x :=
  integral_tailTranslatedCost_eq_policyTranslatedFromEnd M hM hπ le_rfl x

/-- Exact risk-neutral expectation identity `E_x^\pi(Z) = policyExpectation`
(Section II-B, `main.tex` lines 208, 215). -/
theorem integral_cumulativeCost_eq_policyExpectation (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar)
    {π : MarkovPolicy S A} (hπ : IsMeasurableMarkovPolicy M.horizon π) (x : S) :
    ∫ ω, M.cumulativeCost ω ∂(markovTrajMeasure M π hπ x) = M.policyExpectation π x := by
  have hint : Integrable M.translatedCumulativeCost (markovTrajMeasure M π hπ x) := by
    refine Integrable.of_mem_Icc 0 (max 0 (M.cumCostSpan dBar))
      M.measurable_translatedCumulativeCost.aemeasurable (Eventually.of_forall fun ω ↦ ?_)
    exact ⟨M.translatedCumulativeCost_nonneg ω,
      (M.translatedCumulativeCost_le_cumCostSpan hM ω).trans (le_max_right _ _)⟩
  have h_eq : M.cumulativeCost =
      fun ω ↦ M.cumCostLowerBound + M.translatedCumulativeCost ω :=
    funext fun ω ↦ M.cumulativeCost_eq ω
  rw [h_eq, integral_const_add_prob _ hint,
    integral_translatedCumulativeCost_eq_policyTranslatedExpectation M hM hπ x,
    ControlSystemModel.policyExpectation_def]

end MarkovTrajectoryMeasure

/-! ## Section II-B & III: Assumption 1 and Remark 1 (Finiteness of Value Functions) -/

section Assumption1AndRemark1

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- Assumption 1 (Condition 1) for Exponential Utility optimal control (`main.tex` lines 218–221):
there exists a non-empty parameter set `Θ ⊆ (-∞, 0)` such that for every `θ ∈ Θ`, some
Borel-measurable Markov policy `π_θ ∈ Π'` satisfies `E_x^{\pi_θ}(exp((-\theta/2) Z')) < +∞`
for every initial state `x ∈ S`. -/
@[expose]
def ControlSystemModel.Assumption1EU (M : ControlSystemModel S A D) (Θ : Set ℝ) : Prop :=
  Θ.Nonempty ∧ Θ ⊆ Set.Iio 0 ∧
    ∀ θ ∈ Θ, ∃ (π : MarkovPolicy S A) (hπ : IsMeasurableMarkovPolicy M.horizon π),
      ∀ x : S, Integrable (fun ω ↦ Real.exp ((-θ / 2) * M.translatedCumulativeCost ω))
        (markovTrajMeasure M π hπ x)

theorem ControlSystemModel.assumption1EU_iff (M : ControlSystemModel S A D) (Θ : Set ℝ) :
    M.Assumption1EU Θ ↔
      Θ.Nonempty ∧ Θ ⊆ Set.Iio 0 ∧
        ∀ θ ∈ Θ, ∃ (π : MarkovPolicy S A) (hπ : IsMeasurableMarkovPolicy M.horizon π),
          ∀ x : S, Integrable (fun ω ↦ Real.exp ((-θ / 2) * M.translatedCumulativeCost ω))
            (markovTrajMeasure M π hπ x) := by rfl

/-- Sufficient condition for Assumption 1 (`main.tex` line 225): if stage and terminal costs are
bounded above (`M.HasUpperCostBound dBar`) and `[Nonempty A]`, then `M.Assumption1EU (Iio 0)`
holds. -/
theorem hasUpperCostBound_imp_assumption1EU (M : ControlSystemModel S A D) [Nonempty A]
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) :
    M.Assumption1EU (Set.Iio 0) := by
  refine ⟨⟨-1, by norm_num⟩, Subset.rfl, fun θ hθ ↦ ?_⟩
  let ⟨p₀⟩ := (inferInstance :
    Nonempty {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π})
  exact ⟨p₀.1, p₀.2, fun x ↦
    integrable_exp_translatedCumulativeCost M (Set.mem_Iio.mp hθ) hM p₀.2 x⟩

/-- Extended-real Exponential Utility `\rho_\theta(Z) \in \overline{\mathbb{R}}` matching
standard extended convention (`log(+∞) := +∞`, so `E(e^{(-\theta/2) Z'}) = +∞` gives `+∞`). -/
@[expose]
noncomputable def policyEUEReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ b : ℝ) (Z' : Ω → ℝ) : EReal :=
  let I : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (Real.exp ((-θ / 2) * Z' ω)) ∂P
  if I = ⊤ then ⊤ else ((b + (-2 / θ) * Real.log I.toReal : ℝ) : EReal)

/-- When `exp((-θ/2) * Z')` is `P`-integrable, `policyEUEReal P θ b Z'` coincides with the finite
real value `(expUtilityTranslated P θ b Z' : EReal)`. -/
theorem policyEUEReal_eq_expUtilityTranslated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ b : ℝ) {Z' : Ω → ℝ}
    (hint : Integrable (fun ω ↦ Real.exp ((-θ / 2) * Z' ω)) P) :
    policyEUEReal P θ b Z' = (expUtilityTranslated P θ b Z' : EReal) := by
  have h_eq :
      ENNReal.ofReal (∫ ω, Real.exp ((-θ / 2) * Z' ω) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((-θ / 2) * Z' ω)) ∂P :=
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)
  have h_ne_top : (∫⁻ ω, ENNReal.ofReal (Real.exp ((-θ / 2) * Z' ω)) ∂P) ≠ ⊤ := by
    rw [← h_eq]
    exact ENNReal.ofReal_ne_top
  have h_toReal :
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((-θ / 2) * Z' ω)) ∂P).toReal =
        ∫ ω, Real.exp ((-θ / 2) * Z' ω) ∂P := by
    rw [← h_eq, ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ (Real.exp_pos _).le)]
  dsimp only [policyEUEReal]
  simp only [h_ne_top, ite_false, h_toReal, expUtilityTranslated_apply]

/-- On a probability space with non-negative `Z'` and `θ < 0`, `policyEUEReal P θ b Z'` is
bounded below by `(b : EReal)` even when the exponential moment is infinite. -/
theorem coe_le_policyEUEReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : ℝ} (hθ : θ < 0) (b : ℝ) {Z' : Ω → ℝ}
    (hZ'_nonneg : ∀ ω, 0 ≤ Z' ω) :
    (b : EReal) ≤ policyEUEReal P θ b Z' := by
  dsimp only [policyEUEReal]
  by_cases htop : (∫⁻ ω, ENNReal.ofReal (Real.exp ((-θ / 2) * Z' ω)) ∂P) = ⊤
  · simp [htop]
  · simp only [htop, ite_false, EReal.coe_le_coe_iff]
    have h_one_le : (1 : ℝ≥0∞) ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((-θ / 2) * Z' ω)) ∂P := by
      calc (1 : ℝ≥0∞)
          = ∫⁻ _ω : Ω, (1 : ℝ≥0∞) ∂P := by simp
        _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((-θ / 2) * Z' ω)) ∂P := by
            refine lintegral_mono fun ω ↦ ?_
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by
              simpa using Real.exp_le_exp.mpr (mul_nonneg (by linarith) (hZ'_nonneg ω)))
    have h_toReal_ge : 1 ≤ (∫⁻ ω, ENNReal.ofReal (Real.exp ((-θ / 2) * Z' ω)) ∂P).toReal := by
      simpa using ENNReal.toReal_mono htop h_one_le
    have h_log_nonneg : 0 ≤ Real.log
        (∫⁻ ω, ENNReal.ofReal (Real.exp ((-θ / 2) * Z' ω)) ∂P).toReal :=
      Real.log_nonneg h_toReal_ge
    have hθ_inv_nonneg : 0 ≤ -2 / θ := div_nonneg_of_nonpos (by norm_num) (le_of_lt hθ)
    linarith [mul_nonneg hθ_inv_nonneg h_log_nonneg]

/-- Extended-real optimal EU value function `V_\theta^*(x) \in \overline{\mathbb{R}}` over all
Borel-measurable Markov policies `π ∈ Π'` (Section III, Problem 1 & Remark 1,
`main.tex` lines 297, 304–306). -/
@[expose]
noncomputable def ControlSystemModel.optimalEUValueEReal (M : ControlSystemModel S A D)
    (θ : ℝ) (x : S) : EReal :=
  ⨅ p : {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π},
    policyEUEReal (markovTrajMeasure M p.1 p.2 x) θ M.cumCostLowerBound
      M.translatedCumulativeCost

/-- Remark 1 (`main.tex` lines 304–306): under `Assumption1EU M Θ` and `θ ∈ Θ`, the
optimal EU value `M.optimalEUValueEReal θ x` satisfies `\underline{b} ≤ V_\theta^*(x) < +∞`
for every initial state `x ∈ S` (hence is finite in `ℝ` / `EReal`) without requiring upper cost
bounds. -/
theorem ControlSystemModel.cumCostLowerBound_le_optimalEUValueEReal_lt_top
    (M : ControlSystemModel S A D) {Θ : Set ℝ} (hA1 : M.Assumption1EU Θ)
    {θ : ℝ} (hθ : θ ∈ Θ) (x : S) :
    (M.cumCostLowerBound : EReal) ≤ M.optimalEUValueEReal θ x ∧
      M.optimalEUValueEReal θ x < ⊤ := by
  have hθ_neg : θ < 0 := hA1.2.1 hθ
  obtain ⟨π, hπ, hint⟩ := hA1.2.2 θ hθ
  refine ⟨le_iInf fun p ↦ coe_le_policyEUEReal hθ_neg M.cumCostLowerBound
      M.translatedCumulativeCost_nonneg, ?_⟩
  calc M.optimalEUValueEReal θ x
      ≤ policyEUEReal (markovTrajMeasure M π hπ x) θ M.cumCostLowerBound
          M.translatedCumulativeCost :=
        iInf_le (fun p : {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π} ↦
          policyEUEReal (markovTrajMeasure M p.1 p.2 x) θ M.cumCostLowerBound
            M.translatedCumulativeCost) ⟨π, hπ⟩
    _ = (expUtilityTranslated (markovTrajMeasure M π hπ x) θ M.cumCostLowerBound
          M.translatedCumulativeCost : EReal) :=
        policyEUEReal_eq_expUtilityTranslated θ M.cumCostLowerBound (hint x)
    _ < ⊤ := EReal.coe_lt_top _

/-- Under `M.HasUpperCostBound dBar`, `[Nonempty A]`, and `θ < 0`, `M.optimalEUValueEReal θ x`
coincides with `(M.optimalEUValue θ x : EReal)`. -/
theorem ControlSystemModel.optimalEUValueEReal_eq_coe (M : ControlSystemModel S A D)
    [Nonempty A] {θ dBar : ℝ} (hθ : θ < 0) (hM : M.HasUpperCostBound dBar) (x : S) :
    M.optimalEUValueEReal θ x = (M.optimalEUValue θ x : EReal) := by
  rw [optimalEUValueEReal, optimalEUValue_def]
  have h_eq : ∀ p : {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π},
      policyEUEReal (markovTrajMeasure M p.1 p.2 x) θ M.cumCostLowerBound
        M.translatedCumulativeCost = (M.policyEU θ p.1 x : EReal) := fun p ↦ by
    have hexp := integrable_exp_translatedCumulativeCost M hθ hM p.2 x
    rw [policyEUEReal_eq_expUtilityTranslated θ M.cumCostLowerBound hexp,
      expUtilityTranslated_markovTrajMeasure_eq_policyEU M hθ hM p.2 x]
  simp_rw [h_eq]
  have h_bdd : BddBelow (Set.range fun p :
        {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π} ↦
        M.policyEU θ p.1 x) := by
    refine ⟨M.cumCostLowerBound, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact M.cumCostLowerBound_le_policyEU hθ hM p.2 x
  let p₀ := Classical.arbitrary {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π}
  let lhs : EReal := ⨅ p : {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π},
    (M.policyEU θ p.1 x : EReal)
  have h_low : (M.cumCostLowerBound : EReal) ≤ lhs :=
    le_iInf fun p ↦ by rw [EReal.coe_le_coe_iff]; exact M.cumCostLowerBound_le_policyEU hθ hM p.2 x
  have h_lt_top : lhs < ⊤ :=
    (iInf_le (fun p : {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π} ↦
      (M.policyEU θ p.1 x : EReal)) p₀).trans_lt (EReal.coe_lt_top _)
  have h_ne_bot : lhs ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) h_low)
  have h_ne_top : lhs ≠ ⊤ := ne_of_lt h_lt_top
  have h_toReal : (lhs.toReal : EReal) = lhs := EReal.coe_toReal h_ne_top h_ne_bot
  refine le_antisymm ?_ ?_
  · change lhs ≤
      ((⨅ π : {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π},
        M.policyEU θ π.1 x : ℝ) : EReal)
    rw [← h_toReal, EReal.coe_le_coe_iff]
    refine le_ciInf fun p ↦ ?_
    rw [← EReal.coe_le_coe_iff, h_toReal]
    exact iInf_le (fun q : {π : MarkovPolicy S A // IsMeasurableMarkovPolicy M.horizon π} ↦
      (M.policyEU θ q.1 x : EReal)) p
  · refine le_iInf fun p ↦ ?_
    rw [EReal.coe_le_coe_iff]
    exact ciInf_le h_bdd p

end Assumption1AndRemark1

/-! ## Section III-A: Continuous Stochastic Kernels and Semicontinuity Preservation -/

section ContinuousKernels

/-- Continuity of a Markov stochastic kernel `κ : Kernel P D` wrt the narrow (weak) topology on
`ProbabilityMeasure D` (Section III-A, Footnote 9 & Assumption 2(1), `main.tex` lines 201, 314). -/
@[expose]
def IsContinuousKernel {P D : Type*} [TopologicalSpace P] [MeasurableSpace P] [TopologicalSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] (κ : Kernel P D) [IsMarkovKernel κ] : Prop :=
  Continuous (fun p : P ↦ (κ p).toProbabilityMeasure)

theorem isContinuousKernel_iff {P D : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D] (κ : Kernel P D)
    [IsMarkovKernel κ] :
    IsContinuousKernel κ ↔ Continuous (fun p : P ↦ (κ p).toProbabilityMeasure) := by rfl

/-- Any state/control-independent disturbance kernel `Kernel.const P μ` is a continuous stochastic
kernel (`main.tex` line 201, Footnote 9). -/
theorem isContinuousKernel_const {P D : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D] (μ : Measure D)
    [IsProbabilityMeasure μ] :
    IsContinuousKernel (Kernel.const P μ) := by
  rw [isContinuousKernel_iff]
  change Continuous (fun _ : P ↦ μ.toProbabilityMeasure)
  exact continuous_const

/-- Pulling back a continuous stochastic kernel along a continuous map yields a continuous
stochastic kernel (e.g., `(x, s, u) ↦ p(· | x, u)`, `main.tex` lines 201, 314). -/
theorem isContinuousKernel_comap {P Q D : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace D] [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace D]
    [OpensMeasurableSpace D] {κ : Kernel Q D} [IsMarkovKernel κ]
    (hκ : IsContinuousKernel κ) {φ : P → Q} (hφ_meas : Measurable φ)
    (hφ_cont : Continuous φ) :
    IsContinuousKernel (κ.comap φ hφ_meas) := by
  rw [isContinuousKernel_iff] at hκ ⊢
  exact hκ.comp hφ_cont

/-- **Continuous kernel integration (Bertsekas–Shreve Prop. 7.30)**: if `κ : Kernel P D` is a
continuous Markov kernel into a pseudometrizable Suslin Borel space `D` (in particular, any
Bertsekas–Shreve Borel space), `P` is first-countable, and `g : P × D → ℝ` is jointly continuous
and bounded, then `p ↦ ∫ w, g (p, w) ∂(κ p)` is continuous on `P`. -/
theorem continuous_integral_of_isContinuousKernel {P D : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] [MeasurableSpace P]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [MeasurableSpace D] [BorelSpace D]
    {κ : Kernel P D} [IsMarkovKernel κ] (hκ : IsContinuousKernel κ)
    {g : P × D → ℝ} (hg_cont : Continuous g) (hg_bdd : ∃ M : ℝ, ∀ q : P × D, |g q| ≤ M) :
    Continuous (fun p : P ↦ ∫ w, g (p, w) ∂(κ p)) := by
  rcases hg_bdd with ⟨M, hM⟩
  let M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  have hM' : ∀ q : P × D, |g q| ≤ M₀ := fun q ↦ (hM q).trans (le_max_left M 0)
  let _ : PseudoMetricSpace D := TopologicalSpace.pseudoMetrizableSpacePseudoMetric D
  let _ : MetricSpace D := @MetricSpace.ofT0PseudoMetricSpace D _ inferInstance
  refine continuous_iff_seqContinuous.mpr fun pSeq p hp ↦ ?_
  let μSeq : ℕ → ProbabilityMeasure D := fun n ↦ (κ (pSeq n)).toProbabilityMeasure
  let μ : ProbabilityMeasure D := (κ p).toProbabilityMeasure
  have hμ_lim : Tendsto μSeq atTop (𝓝 μ) := (hκ.tendsto p).comp hp
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / (8 * (M₀ + 1))) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / (8 * (M₀ + 1)) := min_le_left _ _
  have hinner : (μ : Measure D).InnerRegular :=
    IsSuslinSpace.innerRegular_of_isFiniteMeasure (μ : Measure D)
  have hr_lt : ENNReal.ofReal (1 - δ / 2) < (μ : Measure D) Set.univ := by
    rw [measure_univ]
    exact ENNReal.ofReal_lt_one.mpr (by linarith)
  obtain ⟨K, _, hK_compact, hK_lt⟩ :=
    hinner.innerRegular MeasurableSet.univ (ENNReal.ofReal (1 - δ / 2)) hr_lt
  have h_loc : ∀ w : D, ∃ U : Set P, ∃ V : Set D, IsOpen U ∧ p ∈ U ∧ IsOpen V ∧
      (w ∈ K → w ∈ V ∧ ∀ p' ∈ U, ∀ w' ∈ V, |g (p', w') - g (p, w)| < ε / 8) := fun w ↦ by
    by_cases hwK : w ∈ K
    · have hcont_pw : ContinuousAt g (p, w) := hg_cont.continuousAt
      have hpre := hcont_pw (Metric.ball_mem_nhds (g (p, w)) (by positivity : 0 < ε / 8))
      change g ⁻¹' Metric.ball (g (p, w)) (ε / 8) ∈ 𝓝 (p, w) at hpre
      obtain ⟨U, V, hUo, hpU, hVo, hwV, hUV⟩ := mem_nhds_prod_iff'.mp hpre
      refine ⟨U, V, hUo, hpU, hVo, fun _ ↦ ⟨hwV, fun p' hp' w' hw' ↦ ?_⟩⟩
      have h_mem : (p', w') ∈ U ×ˢ V := ⟨hp', hw'⟩
      simpa [Real.dist_eq] using hUV h_mem
    · exact ⟨Set.univ, Set.univ, isOpen_univ, mem_univ p, isOpen_univ, fun h ↦ absurd h hwK⟩
  choose U V hUo hpU hVo hUV_spec using h_loc
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK_compact.elim_finite_subcover_image
    (fun w _ ↦ hVo w) (fun w hw ↦ mem_biUnion hw (hUV_spec w hw).1)
  let U_tot : Set P := ⋂ w ∈ s, U w
  let V_tot : Set D := ⋃ w ∈ s, V w
  have hU_tot_open : IsOpen U_tot := hs_fin.isOpen_biInter fun w _ ↦ hUo w
  have hpU_tot : p ∈ U_tot := mem_iInter₂.mpr fun w _ ↦ hpU w
  have hV_tot_open : IsOpen V_tot := isOpen_biUnion fun w _ ↦ hVo w
  have hV_tot_meas : MeasurableSet V_tot := hV_tot_open.measurableSet
  have hK_sub_V_tot : K ⊆ V_tot := hs_cov
  have h_unif : ∀ p' ∈ U_tot, ∀ w' ∈ V_tot, |g (p', w') - g (p, w')| < ε / 4 := by
    intro p' hp' w' hw'
    obtain ⟨w, hws, hw'V⟩ := mem_iUnion₂.mp hw'
    have hwK : w ∈ K := hs_sub hws
    have h1 := (hUV_spec w hwK).2 p' (mem_iInter₂.mp hp' w hws) w' hw'V
    have h2 := (hUV_spec w hwK).2 p (hpU w) w' hw'V
    calc |g (p', w') - g (p, w')|
        = |(g (p', w') - g (p, w)) - (g (p, w') - g (p, w))| := by ring_nf
      _ ≤ |g (p', w') - g (p, w)| + |g (p, w') - g (p, w)| := abs_sub _ _
      _ < ε / 8 + ε / 8 := add_lt_add h1 h2
      _ = ε / 4 := by ring
  have hμ_V_tot : ENNReal.ofReal (1 - δ / 2) < (μ : Measure D) V_tot :=
    hK_lt.trans_le (measure_mono hK_sub_V_tot)
  have h_liminf : (μ : Measure D) V_tot ≤
      liminf (fun n : ℕ ↦ (μSeq n : Measure D) V_tot) atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ_lim hV_tot_open
  have h_ev_V_tot : ∀ᶠ n in atTop,
      ENNReal.ofReal (1 - δ / 2) < (μSeq n : Measure D) V_tot :=
    eventually_lt_of_lt_liminf (hμ_V_tot.trans_le h_liminf)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h_ev_V_tot
  have hV_real : ∀ n, N₀ ≤ n → (μSeq n : Measure D).real V_totᶜ ≤ δ := fun n hn ↦ by
    have hlt := hN₀ n hn
    have hcompl : (μSeq n : Measure D) V_totᶜ = 1 - (μSeq n : Measure D) V_tot := by
      rw [measure_compl hV_tot_meas (measure_ne_top _ _), measure_univ]
    have h_le_enn : (μSeq n : Measure D) V_totᶜ ≤ ENNReal.ofReal δ := by
      rw [hcompl]
      have h1 : 1 - (μSeq n : Measure D) V_tot ≤ 1 - ENNReal.ofReal (1 - δ / 2) :=
        tsub_le_tsub_left hlt.le 1
      refine h1.trans ?_
      have h_sub : 1 - ENNReal.ofReal (1 - δ / 2) = ENNReal.ofReal (δ / 2) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith)]
        ring_nf
      rw [h_sub]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le_enn).trans_eq
      (ENNReal.toReal_ofReal hδ_pos.le)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hp (hU_tot_open.mem_nhds hpU_tot))
  let fp : D →ᵇ ℝ :=
    { toFun := fun w ↦ g (p, w)
      continuous_toFun := hg_cont.comp (continuous_const.prodMk continuous_id)
      map_bounded' := by
        refine ⟨2 * M₀, fun w₁ w₂ ↦ ?_⟩
        rw [Real.dist_eq]
        calc |g (p, w₁) - g (p, w₂)|
            ≤ |g (p, w₁)| + |g (p, w₂)| := abs_sub _ _
          _ ≤ M₀ + M₀ := add_le_add (hM' (p, w₁)) (hM' (p, w₂))
          _ = 2 * M₀ := by ring }
  have hfp_lim : Tendsto (fun n : ℕ ↦ ∫ w, g (p, w) ∂(μSeq n : Measure D)) atTop
      (𝓝 (∫ w, g (p, w) ∂(μ : Measure D))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_lim) fp
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hfp_lim (ε / 2) (by positivity)
  refine ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left N₀ _).trans hn
  have hn₁ : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_right N₀ _)).trans hn
  have hn₂ : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_right N₀ _)).trans hn
  have hint_n : Integrable (fun w ↦ g (pSeq n, w)) (μSeq n : Measure D) :=
    Integrable.of_mem_Icc (-M₀) M₀
      (hg_cont.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
      (Eventually.of_forall fun w ↦ abs_le.mp (hM' (pSeq n, w)))
  have hint_p : Integrable (fun w ↦ g (p, w)) (μSeq n : Measure D) :=
    Integrable.of_mem_Icc (-M₀) M₀
      (hg_cont.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
      (Eventually.of_forall fun w ↦ abs_le.mp (hM' (p, w)))
  have h_diff_int : Integrable (fun w ↦ |g (pSeq n, w) - g (p, w)|) (μSeq n : Measure D) :=
    (hint_n.sub hint_p).norm
  have h_term1 : |∫ w, g (pSeq n, w) ∂(μSeq n : Measure D) -
      ∫ w, g (p, w) ∂(μSeq n : Measure D)| ≤ ε / 2 := by
    rw [← integral_sub hint_n hint_p, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs]
    rw [← integral_add_compl hV_tot_meas h_diff_int]
    have h_on_V : ∫ w in V_tot, |g (pSeq n, w) - g (p, w)| ∂(μSeq n : Measure D) ≤
        (ε / 4) * (μSeq n : Measure D).real V_tot := by
      calc ∫ w in V_tot, |g (pSeq n, w) - g (p, w)| ∂(μSeq n : Measure D)
          ≤ ∫ _w in V_tot, (ε / 4) ∂(μSeq n : Measure D) := by
            refine setIntegral_mono_on h_diff_int.integrableOn (integrable_const _) hV_tot_meas ?_
            exact fun w hw ↦ (h_unif (pSeq n) (hN₁ n hn₁) w hw).le
        _ = (ε / 4) * (μSeq n : Measure D).real V_tot := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h_on_Vc : ∫ w in V_totᶜ, |g (pSeq n, w) - g (p, w)| ∂(μSeq n : Measure D) ≤
        (2 * M₀) * (μSeq n : Measure D).real V_totᶜ := by
      calc ∫ w in V_totᶜ, |g (pSeq n, w) - g (p, w)| ∂(μSeq n : Measure D)
          ≤ ∫ _w in V_totᶜ, (2 * M₀) ∂(μSeq n : Measure D) := by
            refine setIntegral_mono_on h_diff_int.integrableOn (integrable_const _)
              hV_tot_meas.compl fun w _ ↦ ?_
            calc |g (pSeq n, w) - g (p, w)|
                ≤ |g (pSeq n, w)| + |g (p, w)| := abs_sub _ _
              _ ≤ M₀ + M₀ := add_le_add (hM' (pSeq n, w)) (hM' (p, w))
              _ = 2 * M₀ := by ring
        _ = (2 * M₀) * (μSeq n : Measure D).real V_totᶜ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hV_le1 : (μSeq n : Measure D).real V_tot ≤ 1 := measureReal_le_one
    have h_part1 : (ε / 4) * (μSeq n : Measure D).real V_tot ≤ ε / 4 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hV_le1 (by positivity)
    have h_part2 : (2 * M₀) * (μSeq n : Measure D).real V_totᶜ ≤ ε / 4 := by
      calc (2 * M₀) * (μSeq n : Measure D).real V_totᶜ
          ≤ (2 * M₀) * δ := mul_le_mul_of_nonneg_left (hV_real n hn₀) (by positivity)
        _ ≤ (2 * M₀) * (ε / (8 * (M₀ + 1))) :=
            mul_le_mul_of_nonneg_left hδ_le_eps (by positivity)
        _ = (2 * M₀) / (8 * (M₀ + 1)) * ε := by ring
        _ ≤ (2 * (M₀ + 1)) / (8 * (M₀ + 1)) * ε := by
            gcongr; linarith
        _ = ε / 4 := by
            have hM1 : M₀ + 1 ≠ 0 := by positivity
            field_simp [hM1]
            ring
    linarith
  have h_term2 : |∫ w, g (p, w) ∂(μSeq n : Measure D) -
      ∫ w, g (p, w) ∂(μ : Measure D)| < ε / 2 := by
    simpa [Real.dist_eq] using hN₂ n hn₂
  rw [Real.dist_eq]
  calc |∫ w, g (pSeq n, w) ∂(μSeq n : Measure D) - ∫ w, g (p, w) ∂(μ : Measure D)|
      ≤ |∫ w, g (pSeq n, w) ∂(μSeq n : Measure D) - ∫ w, g (p, w) ∂(μSeq n : Measure D)| +
          |∫ w, g (p, w) ∂(μSeq n : Measure D) - ∫ w, g (p, w) ∂(μ : Measure D)| :=
        abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h_term1 h_term2
    _ = ε := by ring

/-- **Lower semicontinuous kernel integration (Bertsekas–Shreve Prop. 7.31)**: if
`κ : Kernel P D` is a continuous Markov kernel into a pseudometrizable Suslin Borel space `D`
(in particular, any Bertsekas–Shreve Borel space), `P` is a pseudometrizable Borel space, and
`h : P × D → ℝ` is bounded and lower semicontinuous, then `p ↦ ∫ w, h (p, w) ∂(κ p)` is lower
semicontinuous on `P`. -/
theorem lowerSemicontinuous_integral_of_isContinuousKernel {P D : Type*}
    [TopologicalSpace P] [TopologicalSpace.PseudoMetrizableSpace P]
    [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [MeasurableSpace D] [BorelSpace D]
    {κ : Kernel P D} [IsMarkovKernel κ] (hκ : IsContinuousKernel κ)
    {h : P × D → ℝ} (hh_lsc : LowerSemicontinuous h)
    {a b : ℝ} (ha : ∀ q : P × D, a ≤ h q) (hb : ∀ q : P × D, h q ≤ b) :
    LowerSemicontinuous (fun p : P ↦ ∫ w, h (p, w) ∂(κ p)) := by
  by_cases hP_empty : IsEmpty P
  · intro p
    exact isEmptyElim p
  rw [not_isEmpty_iff] at hP_empty
  let _ : IsProbabilityMeasure (κ (Classical.arbitrary P)) :=
    IsMarkovKernel.isProbabilityMeasure _
  have hD_ne : Nonempty D := nonempty_of_isProbabilityMeasure (κ (Classical.arbitrary P))
  have hPD_ne : Nonempty (P × D) := inferInstance
  let _ : PseudoMetricSpace P := TopologicalSpace.pseudoMetrizableSpacePseudoMetric P
  let _ : PseudoMetricSpace D := TopologicalSpace.pseudoMetrizableSpacePseudoMetric D
  let hSeq : ℕ → P × D → ℝ := fun k q ↦ ⨅ y : P × D, (h y + (k : ℝ) * dist q y)
  have h_bdd_inf : ∀ (k : ℕ) (q : P × D),
      BddBelow (Set.range fun y : P × D ↦ h y + (k : ℝ) * dist q y) := by
    intro k q
    refine ⟨a, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hk_dist : 0 ≤ (k : ℝ) * dist q y := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
    linarith [ha y]
  have hSeq_bounds : ∀ (k : ℕ) (q : P × D), a ≤ hSeq k q ∧ hSeq k q ≤ h q := by
    intro k q
    refine ⟨le_ciInf fun y ↦ ?_, ?_⟩
    · have hk_dist : 0 ≤ (k : ℝ) * dist q y := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
      linarith [ha y]
    · have hle := ciInf_le (h_bdd_inf k q) q
      simpa using hle
  have hSeq_cont : ∀ k : ℕ, Continuous (hSeq k) := by
    intro k
    refine Metric.continuous_iff.mpr fun q ε hε ↦ ?_
    refine ⟨ε / ((k : ℝ) + 1), by positivity, fun q' hq' ↦ ?_⟩
    have h_step : ∀ q₁ q₂ : P × D, hSeq k q₁ ≤ hSeq k q₂ + (k : ℝ) * dist q₁ q₂ := by
      intro q₁ q₂
      refine sub_le_iff_le_add.mp (le_ciInf fun y ↦ ?_)
      have h1 := ciInf_le (h_bdd_inf k q₁) y
      have htri : dist q₁ y ≤ dist q₁ q₂ + dist q₂ y := dist_triangle q₁ q₂ y
      have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmul := mul_le_mul_of_nonneg_left htri hk_nn
      linarith
    have h1 := h_step q' q
    have h2 := h_step q q'
    rw [dist_comm q q'] at h2
    have h_abs : |hSeq k q' - hSeq k q| ≤ (k : ℝ) * dist q' q := abs_sub_le_iff.mpr ⟨by linarith,
      by linarith⟩
    have h_lt : (k : ℝ) * dist q' q < ε := by
      have hq'1 : dist q' q * ((k : ℝ) + 1) < ε := (lt_div_iff₀ (by positivity)).mp hq'
      have hle : (k : ℝ) * dist q' q ≤ dist q' q * ((k : ℝ) + 1) := by
        nlinarith [dist_nonneg (x := q') (y := q)]
      exact hle.trans_lt hq'1
    rw [Real.dist_eq]
    exact h_abs.trans_lt h_lt
  have hSeq_mono : ∀ (q : P × D) {m n : ℕ}, m ≤ n → hSeq m q ≤ hSeq n q := by
    intro q m n hmn
    refine le_ciInf fun y ↦ (ciInf_le (h_bdd_inf m q) y).trans ?_
    have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    nlinarith [dist_nonneg (x := q) (y := y)]
  have hSeq_tendsto : ∀ q : P × D, Tendsto (fun k : ℕ ↦ hSeq k q) atTop (𝓝 (h q)) := by
    intro q
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hopen : IsOpen (h ⁻¹' Set.Ioi (h q - ε / 2)) := hh_lsc.isOpen_preimage (h q - ε / 2)
    have hmem : q ∈ h ⁻¹' Set.Ioi (h q - ε / 2) := by simp [half_pos hε]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen q hmem
    obtain ⟨N, hN⟩ := exists_nat_ge ((b - a) / δ)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_real : b - a ≤ (k : ℝ) * δ := by
      have h1 : (b - a) / δ ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr hk)
      exact (div_le_iff₀ hδ_pos).mp h1
    have h_low : h q - ε / 2 ≤ hSeq k q := by
      refine le_ciInf fun y ↦ ?_
      by_cases hy : dist y q < δ
      · have hy_mem : h q - ε / 2 < h y := hball hy
        have hk_dist : 0 ≤ (k : ℝ) * dist q y := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
        linarith
      · have hδ_le : δ ≤ dist q y := by
          rw [dist_comm]
          exact not_lt.mp hy
        have hmul : (k : ℝ) * δ ≤ (k : ℝ) * dist q y :=
          mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg k)
        linarith [ha y, hb q]
    have h_up := (hSeq_bounds k q).2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hh_meas : Measurable h := hh_lsc.measurable
  let M_dom : ℝ := max |a| |b|
  have h_abs_h : ∀ q : P × D, |h q| ≤ M_dom := fun q ↦
    abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ha q],
      by linarith [le_abs_self b, le_max_right |a| |b|, hb q]⟩
  have h_abs_hSeq : ∀ (k : ℕ) (q : P × D), |hSeq k q| ≤ M_dom := fun k q ↦
    abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, (hSeq_bounds k q).1],
      by linarith [le_abs_self b, le_max_right |a| |b|, (hSeq_bounds k q).2, hb q]⟩
  let I : ℕ → P → ℝ := fun k p ↦ ∫ w, hSeq k (p, w) ∂(κ p)
  let I_lim : P → ℝ := fun p ↦ ∫ w, h (p, w) ∂(κ p)
  have hI_cont : ∀ k : ℕ, Continuous (I k) := fun k ↦
    continuous_integral_of_isContinuousKernel hκ (hSeq_cont k) ⟨M_dom, h_abs_hSeq k⟩
  have hI_int : ∀ (k : ℕ) (p : P), Integrable (fun w ↦ hSeq k (p, w)) (κ p) := fun k p ↦
    Integrable.of_mem_Icc a b
      ((hSeq_cont k).measurable.comp measurable_prodMk_left).aemeasurable
      (Eventually.of_forall fun w ↦
        ⟨(hSeq_bounds k (p, w)).1, (hSeq_bounds k (p, w)).2.trans (hb _)⟩)
  have hI_lim_int : ∀ p : P, Integrable (fun w ↦ h (p, w)) (κ p) := fun p ↦
    Integrable.of_mem_Icc a b (hh_meas.comp measurable_prodMk_left).aemeasurable
      (Eventually.of_forall fun w ↦ ⟨ha _, hb _⟩)
  have hI_le_lim : ∀ (k : ℕ) (p : P), I k p ≤ I_lim p := fun k p ↦
    integral_mono (hI_int k p) (hI_lim_int p) fun w ↦ (hSeq_bounds k (p, w)).2
  have hI_mono : ∀ (p : P), Monotone (fun k : ℕ ↦ I k p) := fun p m n hmn ↦
    integral_mono (hI_int m p) (hI_int n p) fun w ↦ hSeq_mono (p, w) hmn
  have hI_tendsto : ∀ p : P, Tendsto (fun k : ℕ ↦ I k p) atTop (𝓝 (I_lim p)) := by
    intro p
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_dom)
      (fun k ↦ ((hSeq_cont k).measurable.comp measurable_prodMk_left).aestronglyMeasurable)
      (integrable_const M_dom)
      (fun k ↦ Eventually.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using h_abs_hSeq k (p, w))
      (Eventually.of_forall fun w ↦ hSeq_tendsto (p, w))
  have hI_eq_iSup : I_lim = fun p ↦ ⨆ k : ℕ, I k p := by
    ext p
    have h_bdd : BddAbove (Set.range fun k : ℕ ↦ I k p) := by
      refine ⟨I_lim p, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact hI_le_lim k p
    exact tendsto_nhds_unique (hI_tendsto p) (tendsto_atTop_ciSup (hI_mono p) h_bdd)
  rw [show (fun p : P ↦ ∫ w, h (p, w) ∂(κ p)) = I_lim from rfl, hI_eq_iSup]
  refine lowerSemicontinuous_ciSup (fun p ↦ ⟨I_lim p, ?_⟩) (fun k ↦ (hI_cont k).lowerSemicontinuous)
  rintro _ ⟨k, rfl⟩
  exact hI_le_lim k p

end ContinuousKernels

/-! ## Section III-A: Assumption 2, Algorithm 1 Measurable Selection, and Remark 3 -/

section Algorithm1Optimality

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- **Assumption 2 (Measurable Selection Condition)** (`main.tex` lines 312–318):
1. `p(· | ·, ·)` is a continuous stochastic kernel on `D` given `S × A`;
2. `f` is continuous, and `c`, `c_N` are lower semicontinuous and bounded between `costLowerBound`
   and `dBar`;
3. the control space `A` is compact. -/
structure ControlSystemModel.Assumption2 (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D]
    [OpensMeasurableSpace D] (dBar : ℝ) : Prop where
  /-- Condition 1: `p(· | ·, ·)` is a continuous stochastic kernel on `D` given `S × A`. -/
  continuous_disturbanceKernel : IsContinuousKernel M.disturbanceKernel
  /-- Condition 2a: the system dynamics `f : S × A × D → S` is jointly continuous. -/
  continuous_dynamics : Continuous (fun p : S × A × D ↦ M.dynamics p.1 p.2.1 p.2.2)
  /-- Condition 2b: the stage cost `c : S × A → ℝ` is jointly lower semicontinuous. -/
  lsc_stageCost : LowerSemicontinuous (Function.uncurry M.stageCost)
  /-- Condition 2c: the terminal cost `c_N : S → ℝ` is lower semicontinuous. -/
  lsc_terminalCost : LowerSemicontinuous M.terminalCost
  /-- Condition 2d: stage and terminal costs are bounded above by `dBar`. -/
  hasUpperCostBound : M.HasUpperCostBound dBar
  /-- Condition 3: the control space `A` is compact. -/
  compact_action : CompactSpace A

/-- Constructor for `ControlSystemModel.Assumption2` when stage and terminal costs are continuous
and bounded. -/
theorem ControlSystemModel.Assumption2.of_continuous (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace D] [OpensMeasurableSpace D]
    {dBar : ℝ} (hκ : IsContinuousKernel M.disturbanceKernel)
    (hf : Continuous (fun p : S × A × D ↦ M.dynamics p.1 p.2.1 p.2.2))
    (hc : Continuous (Function.uncurry M.stageCost))
    (hcN : Continuous M.terminalCost)
    (hbdd : M.HasUpperCostBound dBar)
    [CompactSpace A] :
    M.Assumption2 dBar where
  continuous_disturbanceKernel := hκ
  continuous_dynamics := hf
  lsc_stageCost := hc.lowerSemicontinuous
  lsc_terminalCost := hcN.lowerSemicontinuous
  hasUpperCostBound := hbdd
  compact_action := inferInstance

/-- Under `Assumption2`, applying `M.euStepOp θ` to a bounded l.s.c. value function `V`
produces a jointly lower semicontinuous action-value function on `S × A`. -/
theorem ControlSystemModel.lsc_uncurry_euStepOp (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [BorelSpace S]
    [TopologicalSpace A] [TopologicalSpace.PseudoMetrizableSpace A] [SecondCountableTopology A]
    [BorelSpace A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {θ a b dBar : ℝ} (hθ : θ < 0) (hAssump : M.Assumption2 dBar)
    {V : S → ℝ} (hV_lsc : LowerSemicontinuous V)
    (hV_low : ∀ y : S, a ≤ V y) (hV_high : ∀ y : S, V y ≤ b) :
    LowerSemicontinuous (Function.uncurry (M.euStepOp θ V)) := by
  let _ : IsMarkovKernel M.disturbanceKernel := M.isMarkovKernel
  have hV_meas : Measurable V := hV_lsc.measurable
  have h_dyn_cont : Continuous (fun q : (S × A) × D ↦ M.dynamics q.1.1 q.1.2 q.2) :=
    hAssump.continuous_dynamics.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hV_dyn_lsc : LowerSemicontinuous (fun q : (S × A) × D ↦ V (M.dynamics q.1.1 q.1.2 q.2)) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    exact (hV_lsc.isOpen_preimage r).preimage h_dyn_cont
  have h_exp_cont : Continuous (fun y : ℝ ↦ Real.exp ((-θ / 2) * y)) := by fun_prop
  have h_exp_mono : Monotone (fun y : ℝ ↦ Real.exp ((-θ / 2) * y)) := by
    intro y₁ y₂ hy
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy (by linarith))
  have h_exp_lsc : LowerSemicontinuous
      (fun q : (S × A) × D ↦ Real.exp ((-θ / 2) * V (M.dynamics q.1.1 q.1.2 q.2))) :=
    h_exp_cont.comp_lowerSemicontinuous hV_dyn_lsc h_exp_mono
  let c₀ : ℝ := Real.exp ((-θ / 2) * a)
  let c₁ : ℝ := Real.exp ((-θ / 2) * b)
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have h_exp_low : ∀ q : (S × A) × D, c₀ ≤ Real.exp ((-θ / 2) * V (M.dynamics q.1.1 q.1.2 q.2)) :=
    fun q ↦ h_exp_mono (hV_low _)
  have h_exp_high : ∀ q : (S × A) × D, Real.exp ((-θ / 2) * V (M.dynamics q.1.1 q.1.2 q.2)) ≤ c₁ :=
    fun q ↦ h_exp_mono (hV_high _)
  have h_int_lsc : LowerSemicontinuous (fun p : S × A ↦
      ∫ w, Real.exp ((-θ / 2) * V (M.dynamics p.1 p.2 w)) ∂(M.disturbanceKernel p)) :=
    lowerSemicontinuous_integral_of_isContinuousKernel hAssump.continuous_disturbanceKernel
      h_exp_lsc h_exp_low h_exp_high
  let φ : ℝ → ℝ := fun y ↦ (-2 / θ) * Real.log (max y c₀)
  have hφ_cont : Continuous φ := by
    refine continuous_const.mul ((continuous_id.max continuous_const).log fun y ↦ ?_)
    exact ne_of_gt (lt_of_lt_of_le hc₀_pos (le_max_right y c₀))
  have hφ_mono : Monotone φ := by
    intro y₁ y₂ hy
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg_of_nonpos (by norm_num) (le_of_lt hθ))
    exact Real.log_le_log (lt_of_lt_of_le hc₀_pos (le_max_right y₁ c₀))
      (max_le_max_right c₀ hy)
  have h_log_lsc : LowerSemicontinuous (fun p : S × A ↦
      (-2 / θ) * Real.log (∫ w, Real.exp ((-θ / 2) * V (M.dynamics p.1 p.2 w))
        ∂(M.disturbanceKernel p))) := by
    have h_eq : (fun p : S × A ↦ (-2 / θ) * Real.log (∫ w,
        Real.exp ((-θ / 2) * V (M.dynamics p.1 p.2 w)) ∂(M.disturbanceKernel p))) =
        fun p : S × A ↦ φ (∫ w, Real.exp ((-θ / 2) * V (M.dynamics p.1 p.2 w))
          ∂(M.disturbanceKernel p)) := by
      ext p
      have h_ge : c₀ ≤ ∫ w, Real.exp ((-θ / 2) * V (M.dynamics p.1 p.2 w))
          ∂(M.disturbanceKernel p) :=
        M.exp_le_integral_exp_comp_dynamics hθ hV_meas hV_low hV_high p.1 p.2
      dsimp only [φ]
      rw [max_eq_left h_ge]
    rw [h_eq]
    exact hφ_cont.comp_lowerSemicontinuous h_int_lsc hφ_mono
  exact hAssump.lsc_stageCost.add h_log_lsc

private lemma polishSpace_of_compact_t2_pseudoMetrizable (A : Type*) [TopologicalSpace A]
    [CompactSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A] :
    PolishSpace A := by
  let _ : PseudoMetricSpace A := TopologicalSpace.pseudoMetrizableSpacePseudoMetric A
  let _ : MetricSpace A := @MetricSpace.ofT0PseudoMetricSpace A _ inferInstance
  have hcov : ∀ n : ℕ, ∃ s : Finset A,
      (Set.univ : Set A) ⊆ ⋃ x ∈ s, Metric.ball x (1 / (n + 1 : ℝ)) := by
    intro n
    refine isCompact_univ.elim_finite_subcover (fun x : A ↦ Metric.ball x (1 / (n + 1 : ℝ)))
      (fun x ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, ?_⟩)
    exact Metric.mem_ball_self (by positivity)
  choose s hs using hcov
  have hsep : TopologicalSpace.SeparableSpace A := by
    refine ⟨⟨⋃ n : ℕ, (s n : Set A), Set.countable_iUnion fun n ↦ (s n).countable_toSet, ?_⟩⟩
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    have hx := hs n (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨a, ha, hax⟩ := hx
    exact ⟨a, Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_trans (Metric.mem_ball.mp hax) hn),
      Set.mem_iUnion.mpr ⟨n, ha⟩⟩
  let _ : SecondCountableTopology A := UniformSpace.secondCountable_of_separable A
  exact PolishSpace.mk

private theorem ciInf_eq_neg_correspondenceSup {S A : Type*} [Nonempty A] (f : S → A → ℝ)
    (hbdd : ∀ x : S, BddBelow (Set.range (f x))) (x : S) :
    (⨅ u : A, f x u) =
      -correspondenceSup (fun _ : S ↦ (Set.univ : Set A)) (fun y u ↦ -f y u) x := by
  rw [correspondenceSup_apply, Set.image_univ]
  have h_above : BddAbove (Set.range fun u : A ↦ -f x u) := by
    rcases hbdd x with ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact neg_le_neg (hm ⟨u, rfl⟩)
  rw [sSup_range]
  refine le_antisymm ?_ ?_
  · rw [le_neg]
    refine ciSup_le fun u ↦ neg_le_neg (ciInf_le (hbdd x) u)
  · refine le_ciInf fun u ↦ ?_
    rw [neg_le]
    exact le_ciSup h_above u

/-- Under `Assumption2`, every Algorithm 1 iterate `M.euDPFromEnd θ k` (`k : ℕ`) is lower
semicontinuous, Borel measurable, and bounded in `[(k + 1) * dLow, (k + 1) * dBar]`
(`main.tex` lines 421–433). -/
theorem euDPFromEnd_lsc_and_bounds (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [BorelSpace S]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {θ dBar : ℝ} (hθ : θ < 0) (hAssump : M.Assumption2 dBar) :
    ∀ k : ℕ, LowerSemicontinuous (M.euDPFromEnd θ k) ∧ Measurable (M.euDPFromEnd θ k) ∧
      ∀ x : S, ((k : ℝ) + 1) * M.costLowerBound ≤ M.euDPFromEnd θ k x ∧
        M.euDPFromEnd θ k x ≤ ((k : ℝ) + 1) * dBar
  | 0 => by
    refine ⟨hAssump.lsc_terminalCost, hAssump.lsc_terminalCost.measurable, fun x ↦ ?_⟩
    simpa only [ControlSystemModel.euDPFromEnd_zero, CharP.cast_eq_zero, zero_add, one_mul] using
      ⟨M.le_terminalCost x, hAssump.hasUpperCostBound.2 x⟩
  | k + 1 => by
    let _ : CompactSpace A := hAssump.compact_action
    let _ : PolishSpace A := polishSpace_of_compact_t2_pseudoMetrizable A
    have ⟨h_ih_lsc, h_ih_meas, h_ih_bnds⟩ :=
      euDPFromEnd_lsc_and_bounds M hθ hAssump k
    have h_step_lsc := M.lsc_uncurry_euStepOp hθ hAssump h_ih_lsc
      (fun y ↦ (h_ih_bnds y).1) (fun y ↦ (h_ih_bnds y).2)
    have h_usc : UpperSemicontinuous (Function.uncurry fun x u ↦
        -M.euStepOp θ (M.euDPFromEnd θ k) x u) :=
      h_step_lsc.neg
    let Γ : S → Set A := fun _ ↦ Set.univ
    have hΓ_ne : ∀ x : S, (Γ x).Nonempty := fun _ ↦ Set.univ_nonempty
    have hΓ_comp : ∀ x : S, IsCompact (Γ x) := fun _ ↦ isCompact_univ
    have hΓ_uhc : UpperHemicontinuous Γ :=
      UpperHemicontinuous.of_forall_isOpen fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h
    have h_sup_usc : UpperSemicontinuous
        (correspondenceSup Γ fun x u ↦ -M.euStepOp θ (M.euDPFromEnd θ k) x u) :=
      upperSemicontinuous_correspondenceSup hΓ_ne hΓ_comp hΓ_uhc h_usc
    have h_bdd_step : ∀ x : S,
        BddBelow (Set.range (M.euStepOp θ (M.euDPFromEnd θ k) x)) := by
      intro x
      refine ⟨(((k + 1 : ℕ) : ℝ) + 1) * M.costLowerBound, ?_⟩
      rintro _ ⟨u, rfl⟩
      have h1 := M.stageCost_add_le_euStepOp hθ h_ih_meas
        (fun y ↦ (h_ih_bnds y).1) (fun y ↦ (h_ih_bnds y).2) x u
      have h2 := M.le_stageCost x u
      push_cast
      linarith
    have h_eq : M.euDPFromEnd θ (k + 1) =
        fun x ↦ -correspondenceSup Γ (fun y u ↦ -M.euStepOp θ (M.euDPFromEnd θ k) y u) x := by
      ext x
      rw [ControlSystemModel.euDPFromEnd_succ, ciInf_eq_neg_correspondenceSup _ h_bdd_step x]
    have h_lsc_next : LowerSemicontinuous (M.euDPFromEnd θ (k + 1)) := by
      rw [h_eq]
      exact h_sup_usc.neg
    refine ⟨h_lsc_next, h_lsc_next.measurable, fun x ↦ ?_⟩
    exact M.euDPFromEnd_bounds hθ hAssump.hasUpperCostBound (k + 1)
      (fun j hj ↦ (euDPFromEnd_lsc_and_bounds M hθ hAssump j).2.1) x

/-- Under `Assumption2`, every Algorithm 1 action-value function `v_{t+1}^\theta(x, u)` is
jointly lower semicontinuous on `S × A`. -/
theorem lsc_uncurry_euDPActionValue (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [BorelSpace S]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {θ dBar : ℝ} (hθ : θ < 0) (hAssump : M.Assumption2 dBar) (t : ℕ) :
    LowerSemicontinuous (Function.uncurry (M.euDPActionValue θ t)) := by
  let _ : CompactSpace A := hAssump.compact_action
  let _ : PolishSpace A := polishSpace_of_compact_t2_pseudoMetrizable A
  have ⟨h_lsc, _, h_bnds⟩ := euDPFromEnd_lsc_and_bounds M hθ hAssump (M.horizon - (t + 1))
  exact M.lsc_uncurry_euStepOp hθ hAssump h_lsc (fun y ↦ (h_bnds y).1) (fun y ↦ (h_bnds y).2)

/-- **Full Algorithm 1 Existence, Measurable Selection, and Optimality (Section III-A & Remark 3,
`main.tex` lines 421–433)**: under Assumption 2, for every `θ < 0`, there exists a Borel-measurable
deterministic Markov policy `μ ∈ Π'` attaining `V_t^\theta(x) = v_{t+1}^\theta(x, \mu_t(x))`
for all `t < N` and `x ∈ S`, and satisfying `M.IsOptimalForEU θ μ`,
`V_\theta^*(x) = \rho_{\theta, x}^\mu(Z) = V_0^\theta(x) = \underline{b} + V_0'^\theta(x)`,
and `V_t^\theta` is lower semicontinuous and bounded for every `t ≤ N`. -/
theorem exists_euOptimalPolicy_of_assumption2 (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [BorelSpace S]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {θ dBar : ℝ} (hθ : θ < 0) (hAssump : M.Assumption2 dBar) :
    ∃ (μ : MarkovPolicy S A) (hμ : IsMeasurableMarkovPolicy M.horizon μ),
      (∀ t < M.horizon, ∀ x : S, M.euDPValue θ t x = M.euDPActionValue θ t x (μ t x)) ∧
      M.IsOptimalForEU θ μ ∧
      (∀ x : S, M.optimalEUValue θ x = M.euDPValue θ 0 x ∧
        M.optimalEUValue θ x =
          expUtility (markovTrajMeasure M μ hμ x) θ M.cumulativeCost ∧
        M.optimalEUValue θ x = M.cumCostLowerBound + M.euDPValueTranslated θ 0 x) ∧
      (∀ t : ℕ, LowerSemicontinuous (M.euDPValue θ t) ∧
        ∀ x : S, (((M.horizon - t : ℕ) : ℝ) + 1) * M.costLowerBound ≤ M.euDPValue θ t x ∧
          M.euDPValue θ t x ≤ (((M.horizon - t : ℕ) : ℝ) + 1) * dBar) := by
  let _ : CompactSpace A := hAssump.compact_action
  let _ : PolishSpace A := polishSpace_of_compact_t2_pseudoMetrizable A
  let Γ : S → Set A := fun _ ↦ Set.univ
  have hΓ_ne : ∀ x : S, (Γ x).Nonempty := fun _ ↦ Set.univ_nonempty
  have hΓ_comp : ∀ x : S, IsCompact (Γ x) := fun _ ↦ isCompact_univ
  have hΓ_uhc : UpperHemicontinuous Γ :=
    UpperHemicontinuous.of_forall_isOpen fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h
  have h_sel_each : ∀ t : ℕ, t < M.horizon →
      ∃ σ : S → A, Measurable σ ∧
        ∀ x : S, M.euDPValue θ t x = M.euDPActionValue θ t x (σ x) := by
    intro t ht
    have h_lsc_act := lsc_uncurry_euDPActionValue M hθ hAssump t
    have h_usc_act :
        UpperSemicontinuous (Function.uncurry fun x u ↦ -M.euDPActionValue θ t x u) :=
      h_lsc_act.neg
    obtain ⟨σ, hσ_meas, _, _, hσ_eq⟩ :=
      exists_measurable_mem_argmaxCorrespondence_of_upperSemicontinuous
        hΓ_ne hΓ_comp hΓ_uhc h_usc_act
    have ⟨_, h_meas_next, h_bnds_next⟩ :=
      euDPFromEnd_lsc_and_bounds M hθ hAssump (M.horizon - (t + 1))
    have h_bdd_act : ∀ x : S, BddBelow (Set.range (M.euDPActionValue θ t x)) := by
      intro x
      refine ⟨(((M.horizon - (t + 1) : ℕ) : ℝ) + 2) * M.costLowerBound, ?_⟩
      rintro _ ⟨u, rfl⟩
      have h1 := M.stageCost_add_le_euStepOp hθ h_meas_next
        (fun y ↦ (h_bnds_next y).1) (fun y ↦ (h_bnds_next y).2) x u
      have h2 := M.le_stageCost x u
      rw [ControlSystemModel.euDPActionValue_def]
      change _ ≤ M.euStepOp θ (M.euDPFromEnd θ (M.horizon - (t + 1))) x u
      linarith
    refine ⟨σ, hσ_meas, fun x ↦ ?_⟩
    rw [M.euDPValue_of_lt θ ht x, ciInf_eq_neg_correspondenceSup _ h_bdd_act x, ← hσ_eq x,
      neg_neg]
  classical
  let μ : MarkovPolicy S A := fun t x ↦
    if ht : t < M.horizon then (h_sel_each t ht).choose x else Classical.arbitrary A
  have hμ : IsMeasurableMarkovPolicy M.horizon μ := by
    intro t ht
    have heq : μ t = (h_sel_each t ht).choose := by
      ext x
      simp [μ, ht]
    rw [heq]
    exact (h_sel_each t ht).choose_spec.1
  have hsel : ∀ t < M.horizon, ∀ x : S, M.euDPValue θ t x = M.euDPActionValue θ t x (μ t x) := by
    intro t ht x
    simp only [μ, ht, ↓reduceDIte]
    exact (h_sel_each t ht).choose_spec.2 x
  have ⟨hOpt, hV0⟩ := M.isOptimalForEU_of_selector hθ hAssump.hasUpperCostBound hμ hsel
  have hMeasAll : ∀ j < M.horizon, Measurable (M.euDPFromEnd θ j) :=
    fun j _ ↦ (euDPFromEnd_lsc_and_bounds M hθ hAssump j).2.1
  refine ⟨μ, hμ, hsel, hOpt, fun x ↦ ⟨hV0 x, ?_, ?_⟩, fun t ↦ ?_⟩
  · rw [hOpt.2 x, expUtility_markovTrajMeasure_eq_policyEU M hθ hAssump.hasUpperCostBound hμ x]
  · rw [hV0 x, M.euDPValue_zero_eq_add_translated hθ hAssump.hasUpperCostBound hMeasAll x]
  · have ⟨hlsc, _, hbnds⟩ := euDPFromEnd_lsc_and_bounds M hθ hAssump (M.horizon - t)
    exact ⟨hlsc, hbnds⟩

end Algorithm1Optimality

end Papers.arxiv_2108_01771

