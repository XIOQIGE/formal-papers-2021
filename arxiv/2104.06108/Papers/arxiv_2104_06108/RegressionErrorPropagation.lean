module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.MixedBoxEmbedding
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2104_06108.BellmanValue
public import Papers.arxiv_2104_06108.FeedbackPolicyIteration

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Empirical Bellman Regression, Discrete Policy Iteration, and Backward Error Propagation

Formalizes Monte-Carlo empirical risk minimization for backward dynamic programming, discrete
backward Bellman-regression iteration and discrete local policy iteration
(`\eqref{eq:discrete_pol_it}`), linear backward $L^\infty(\Omega)$ error propagation and its
sharpness on `EuclideanSpace ℝ (Fin 2)`, and the finite-dimensional
$L^2([a, b]^d) \to L^\infty([a, b]^d)$ regression bridge under standard Lean axioms for Section 5
of Oster, Sallandt, and Schneider (`arXiv:2104.06108`).

## Source correspondence (`main.tex`)

* `\label{sect:vmc}`, `\label{eq:local_opt_tilde_v}` (lines 584–609): `perturbedLocalBellman`,
  `continuousL2ResidualSq`, `empiricalLeastSquaresLoss`, `IsEmpiricalRiskMinimizerOn`,
  `exists_isEmpiricalRiskMinimizerOn_submodule`.
* `\label{algo:pol_it_disc}`, `\label{eq:algo_regression}` (lines 611–635):
  `IsBackwardRegressionBellmanSeq`, `exists_isBackwardRegressionBellmanSeq_submodule`,
  `IsBackwardRegressionBellmanSeq.eq_optimalValueFun_of_mem`.
* `\label{eq:discrete_pol_it}` (lines 636–641): `discretePolicyEmpiricalLoss`,
  `discretePolicyEmpiricalLoss_eq_empiricalLeastSquaresLoss`, `IsDiscretePolicyIterStep`,
  `exists_isDiscretePolicyIterStep_submodule`,
  `IsDiscretePolicyIterStep.eq_localPolicyEval_of_mem`,
  `IsDiscretePolicyIterStep.eq_localBellmanValue_of_mem`, `IsDiscretePolicyIterSeq`,
  `exists_isDiscretePolicyIterSeq_submodule`,
  `abs_sub_optimalValueFun_discretePolicyIter_le_of_mem`,
  `exists_eLpNorm_top_sub_optimalValueFun_discretePolicyIter_closedBox_le`,
  `discretePolicyIter_integrator_euclidean_fin2_witness`.
* `\label{thm:error_propagation}` (lines 657–682): `abs_sub_optimalValueFun_le_of_backward_error`,
  `eLpNorm_top_sub_optimalValueFun_le_of_backward_error`,
  `abs_sub_optimalValueFun_univ_le_of_backward_error`,
  `abs_sub_optimalValueFun_univ_le_of_backward_error_dissipative`,
  `abs_sub_optimalValueFun_equidistant_le`, `eLpNorm_top_sub_optimalValueFun_equidistant_le`,
  `abs_shiftedBackwardIntegrator_sub_optimalValueFun_eq`.
* Finite-dimensional $L^2(\Omega) \to L^\infty(\Omega)$ bridge (lines 683–688):
  `exists_eLpNorm_top_sub_optimalValueFun_closedBox_le_of_l2`,
  `exists_eLpNorm_top_sub_optimalValueFun_closedBox_le_of_l2_exactAnsatz`.

## Formalization notes

None mathematically substantive in this module (in Algorithm 3 line 616 `0 = t_0 < ... < t_L < T`
is formalized with $t_L = T$ matching line 618 `\hat v_L = c_T` and line 665, in line 625 the
printed upper summation limit `L` in `\frac{1}{J} \sum_{j=1}^L` is formalized as `J` matching
line 603 `\frac{1}{J} \sum_{j=1}^J`, and in `\eqref{eq:discrete_pol_it}` (line 640) the printed
`\int_{t_l}^{t_{l+1}}` groups the running-cost term inside the squared residual as in
`\eqref{eq:pol_it_time}`).
-/

public section

namespace Papers.arxiv_2104_06108

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Perturbed Local Bellman Target, Empirical Risk, and Backward Regression -/

section EmpiricalBellmanRegression
section PerturbedTarget
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Perturbed local Bellman target $\tilde v_l(x)$ on $[t_0, t_1]$ with terminal
$\hat v_{\mathrm{next}}$. -/
noncomputable def perturbedLocalBellman (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (vHatNext : E → ℝ) (t₀ t₁ : ℝ) (x : E) : ℝ :=
  localBellmanValue f g Ω c R vHatNext t₀ t₁ x
/-- Function-level unfolding of `perturbedLocalBellman`. -/
theorem perturbedLocalBellman_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E)
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (vHatNext : E → ℝ) (t₀ t₁ : ℝ) :
    perturbedLocalBellman f g Ω c R vHatNext t₀ t₁ =
      localBellmanValue f g Ω c R vHatNext t₀ t₁ := by rfl
@[simp, grind =] theorem perturbedLocalBellman_apply (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (Ω : Set E) (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (vHatNext : E → ℝ) (t₀ t₁ : ℝ) (x : E) :
    perturbedLocalBellman f g Ω c R vHatNext t₀ t₁ x =
      localBellmanValue f g Ω c R vHatNext t₀ t₁ x := by rfl

/-- Exact additive shift invariance of `localBellmanValue` under adding a constant $C$. -/
theorem localBellmanValue_add_const {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {ψ : E → ℝ} {t₀ t₁ : ℝ} {x : E}
    (hne : (admissibleCostSet f g Ω c R ψ t₀ t₁ x).Nonempty)
    (hbdd : BddBelow (admissibleCostSet f g Ω c R ψ t₀ t₁ x)) (C : ℝ) :
    localBellmanValue f g Ω c R (fun z ↦ ψ z + C) t₀ t₁ x =
      localBellmanValue f g Ω c R ψ t₀ t₁ x + C := by
  have hneC : (admissibleCostSet f g Ω c R (fun z ↦ ψ z + C) t₀ t₁ x).Nonempty :=
    nonempty_admissibleCostSet_iff.mpr (nonempty_admissibleCostSet_iff.mp hne)
  have hbddC := bddBelow_admissibleCostSet_of_abs_sub_le hbdd (δ := |C|) fun z _ ↦ by
    rw [show ψ z - (ψ z + C) = -C by ring, abs_neg]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · obtain ⟨_, _, hadm, hlt⟩ := exists_admissible_lt_localBellmanValue_add hne hε
    have hv := localBellmanValue_le_of_admissible hbddC hadm
    rw [bolzaStageCost_apply] at hv hlt; linarith
  · obtain ⟨_, _, hadm, hlt⟩ := exists_admissible_lt_localBellmanValue_add hneC hε
    have hv := localBellmanValue_le_of_admissible hbdd hadm
    rw [bolzaStageCost_apply] at hv hlt; linarith

/-- Single-step stability of `perturbedLocalBellman` relative to `optimalValueFun` on $\Omega$. -/
theorem abs_perturbedLocalBellman_sub_optimalValueFun_le {f : ℝ → E → E}
    {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {c_T vHatNext : E → ℝ} {t₀ t₁ T δNext : ℝ} {x : E} (ht₀₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc t₀ T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc t₀ T)) (hc_nn : ∀ s ∈ Icc t₀ T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc t₀ T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach₁ : ∃ u₁ y₁, IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u₁ y₁)
    (hreach₂ : ∀ z ∈ Ω, ∃ u₂ y₂, IsAdmissibleControlTrajOn f g Ω t₁ T z u₂ y₂)
    (hδ : ∀ z ∈ Ω, |vHatNext z - optimalValueFun f g Ω c R c_T T t₁ z| ≤ δNext) :
    |perturbedLocalBellman f g Ω c R vHatNext t₀ t₁ x -
        optimalValueFun f g Ω c R c_T T t₀ x| ≤ δNext := by
  have hvOpt₁_bdd : BddBelow (optimalValueFun f g Ω c R c_T T t₁ '' Ω) := by
    obtain ⟨B, hB⟩ := hcT_bdd; refine ⟨B, ?_⟩; rintro _ ⟨z, hz, rfl⟩; rw [optimalValueFun_def]
    refine le_localBellmanValue (nonempty_admissibleCostSet_iff.mpr (hreach₂ z hz))
      fun u₂ y₂ hadm₂ ↦ ?_
    have hint_nn : 0 ≤ ∫ s in t₁..T, quadControlRunningCost c R s (y₂ s) (u₂ s) :=
      intervalIntegral.integral_nonneg ht₁T fun s hs ↦ quadControlRunningCost_nonneg
        (hc_nn s (Icc_subset_Icc_left ht₀₁ hs) _ (hadm₂.mem_domain s hs))
        (hR_psd s (Icc_subset_Icc_left ht₀₁ hs) (u₂ s))
    rw [bolzaStageCost_apply]; linarith [hB ⟨y₂ T, hadm₂.terminal_mem, rfl⟩]
  rw [perturbedLocalBellman_apply, optimalValueFun_eq_localBellmanValue ht₀₁ ht₁T hc_cont hR_cont
    hc_nn hR_psd hcT_bdd hreach₁ (fun _ y₁ hadm₁ ↦ hreach₂ (y₁ t₁) hadm₁.terminal_mem),
    abs_sub_comm]
  exact abs_localBellmanValue_sub_le (nonempty_admissibleCostSet_iff.mpr hreach₁)
    (bddBelow_admissibleCostSet x (fun s hs ↦ hc_nn s (Icc_subset_Icc_right ht₁T hs))
      (fun s hs ↦ hR_psd s (Icc_subset_Icc_right ht₁T hs)) hvOpt₁_bdd)
    fun z hz ↦ by rw [abs_sub_comm]; exact hδ z hz
end PerturbedTarget

section ContinuousAndEmpiricalRisk
/-- Continuous $L^2(\Omega)$ squared least-squares residual $\int_\Omega (v(x) - g(x))^2\,dx$. -/
noncomputable def continuousL2ResidualSq {E : Type*} [MeasureSpace E] (Ω : Set E)
    (target v : E → ℝ) : ℝ := ∫ x in Ω, (v x - target x) ^ 2
/-- Function-level unfolding of `continuousL2ResidualSq`. -/
theorem continuousL2ResidualSq_def {E : Type*} [MeasureSpace E] (Ω : Set E) (target : E → ℝ) :
    continuousL2ResidualSq Ω target = fun v ↦ ∫ x in Ω, (v x - target x) ^ 2 := by rfl
@[simp, grind =] theorem continuousL2ResidualSq_apply {E : Type*} [MeasureSpace E] (Ω : Set E)
    (target v : E → ℝ) : continuousL2ResidualSq Ω target v = ∫ x in Ω, (v x - target x) ^ 2 := by
  rfl
/-- Nonnegativity of `continuousL2ResidualSq`. -/
theorem continuousL2ResidualSq_nonneg {E : Type*} [MeasureSpace E] (Ω : Set E)
    (target v : E → ℝ) : 0 ≤ continuousL2ResidualSq Ω target v :=
  integral_nonneg fun _ ↦ sq_nonneg _
/-- Self-residual of `continuousL2ResidualSq` vanishes. -/
theorem continuousL2ResidualSq_self {E : Type*} [MeasureSpace E] (Ω : Set E) (target : E → ℝ) :
    continuousL2ResidualSq Ω target target = 0 := by simp

section EmpiricalLoss
variable {E : Type*} {M : Set (E → ℝ)} {J : ℕ}

/-- Empirical Monte-Carlo least-squares loss. -/
noncomputable def empiricalLeastSquaresLoss (samples : Fin J → E) (target v : E → ℝ) : ℝ :=
  (1 / (J : ℝ)) * ∑ j : Fin J, (v (samples j) - target (samples j)) ^ 2
/-- Function-level unfolding of `empiricalLeastSquaresLoss`. -/
theorem empiricalLeastSquaresLoss_def (samples : Fin J → E) (target : E → ℝ) :
    empiricalLeastSquaresLoss samples target =
      fun v ↦ (1 / (J : ℝ)) * ∑ j : Fin J, (v (samples j) - target (samples j)) ^ 2 := by rfl
@[simp, grind =] theorem empiricalLeastSquaresLoss_apply (samples : Fin J → E)
    (target v : E → ℝ) : empiricalLeastSquaresLoss samples target v =
      (1 / (J : ℝ)) * ∑ j : Fin J, (v (samples j) - target (samples j)) ^ 2 := by rfl
/-- Nonnegativity of `empiricalLeastSquaresLoss`. -/
theorem empiricalLeastSquaresLoss_nonneg (samples : Fin J → E) (target v : E → ℝ) :
    0 ≤ empiricalLeastSquaresLoss samples target v :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Self-residual of `empiricalLeastSquaresLoss` vanishes. -/
theorem empiricalLeastSquaresLoss_self (samples : Fin J → E) (target : E → ℝ) :
    empiricalLeastSquaresLoss samples target target = 0 := by simp
/-- For $0 < J$, `empiricalLeastSquaresLoss` vanishes iff $v$ interpolates `target`. -/
theorem empiricalLeastSquaresLoss_eq_zero_iff (hJ : 0 < J) {samples : Fin J → E}
    {target v : E → ℝ} : empiricalLeastSquaresLoss samples target v = 0 ↔
      ∀ j : Fin J, v (samples j) = target (samples j) := by
  rw [empiricalLeastSquaresLoss_apply, mul_eq_zero,
    or_iff_right (one_div_ne_zero (Nat.cast_pos.mpr hJ).ne'),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp [sub_eq_zero]

/-- Empirical risk minimizer predicate on an ansatz set $M \subseteq (E \to \mathbb{R})$. -/
def IsEmpiricalRiskMinimizerOn (M : Set (E → ℝ)) (samples : Fin J → E)
    (target vHat : E → ℝ) : Prop := vHat ∈ M ∧ ∀ v ∈ M,
  empiricalLeastSquaresLoss samples target vHat ≤ empiricalLeastSquaresLoss samples target v
/-- Definitional unfolding of `IsEmpiricalRiskMinimizerOn`. -/
theorem isEmpiricalRiskMinimizerOn_def (M : Set (E → ℝ)) (samples : Fin J → E)
    (target vHat : E → ℝ) :
    IsEmpiricalRiskMinimizerOn M samples target vHat = (vHat ∈ M ∧ ∀ v ∈ M,
      empiricalLeastSquaresLoss samples target vHat ≤
        empiricalLeastSquaresLoss samples target v) := by rfl
@[simp, grind =] theorem isEmpiricalRiskMinimizerOn_iff {samples : Fin J → E}
    {target vHat : E → ℝ} :
    IsEmpiricalRiskMinimizerOn M samples target vHat ↔ vHat ∈ M ∧ ∀ v ∈ M,
      empiricalLeastSquaresLoss samples target vHat ≤
        empiricalLeastSquaresLoss samples target v := Iff.rfl
/-- Membership projection for `IsEmpiricalRiskMinimizerOn`. -/
theorem IsEmpiricalRiskMinimizerOn.mem {samples : Fin J → E} {target vHat : E → ℝ}
    (h : IsEmpiricalRiskMinimizerOn M samples target vHat) : vHat ∈ M := h.1
/-- Optimality projection for `IsEmpiricalRiskMinimizerOn`. -/
theorem IsEmpiricalRiskMinimizerOn.le {samples : Fin J → E} {target vHat : E → ℝ}
    (h : IsEmpiricalRiskMinimizerOn M samples target vHat) {v : E → ℝ} (hv : v ∈ M) :
    empiricalLeastSquaresLoss samples target vHat ≤
      empiricalLeastSquaresLoss samples target v := h.2 v hv
/-- When `target ∈ M`, `target` itself is an empirical risk minimizer on `M`. -/
theorem isEmpiricalRiskMinimizerOn_self (samples : Fin J → E) {target : E → ℝ}
    (htarget : target ∈ M) : IsEmpiricalRiskMinimizerOn M samples target target := ⟨htarget,
  fun v _ ↦ (empiricalLeastSquaresLoss_self samples target).symm ▸
    empiricalLeastSquaresLoss_nonneg samples target v⟩
/-- If `target ∈ M`, every empirical risk minimizer `vHat` on `M` has zero empirical loss. -/
theorem IsEmpiricalRiskMinimizerOn.empiricalLeastSquaresLoss_eq_zero_of_mem {samples : Fin J → E}
    {target vHat : E → ℝ} (h : IsEmpiricalRiskMinimizerOn M samples target vHat)
    (htarget : target ∈ M) : empiricalLeastSquaresLoss samples target vHat = 0 := le_antisymm
  ((h.le htarget).trans_eq (empiricalLeastSquaresLoss_self samples target))
  (empiricalLeastSquaresLoss_nonneg samples target vHat)
/-- Exact sample interpolation when `target ∈ M` and $0 < J$. -/
theorem IsEmpiricalRiskMinimizerOn.eq_at_samples_of_mem (hJ : 0 < J) {samples : Fin J → E}
    {target vHat : E → ℝ} (h : IsEmpiricalRiskMinimizerOn M samples target vHat)
    (htarget : target ∈ M) : ∀ j : Fin J, vHat (samples j) = target (samples j) :=
  (empiricalLeastSquaresLoss_eq_zero_iff hJ).mp
    (h.empiricalLeastSquaresLoss_eq_zero_of_mem htarget)

/-- Sample-evaluation map into `EuclideanSpace ℝ (Fin J)`. -/
def sampleEvalLinearMap (samples : Fin J → E) : (E → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin J) where
  toFun v := WithLp.toLp 2 (fun j ↦ v (samples j))
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl
@[simp, grind =] theorem sampleEvalLinearMap_apply (samples : Fin J → E) (v : E → ℝ) (j : Fin J) :
    sampleEvalLinearMap samples v j = v (samples j) := by rfl

private lemma sum_sq_sub_eq_norm_sampleEvalLinearMap_sq (samples : Fin J → E) (target v : E → ℝ) :
    (∑ j : Fin J, (v (samples j) - target (samples j)) ^ 2) =
      ‖sampleEvalLinearMap samples target - sampleEvalLinearMap samples v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; simp only [PiLp.sub_apply, sampleEvalLinearMap_apply]; ring

/-- Existence of an empirical risk minimizer on any ansatz set $M$ with nonempty closed convex
sample image. -/
theorem exists_isEmpiricalRiskMinimizerOn_of_isClosed_convex_image (samples : Fin J → E)
    (target : E → ℝ) (hM_ne : M.Nonempty) (hclosed : IsClosed (sampleEvalLinearMap samples '' M))
    (hconv : Convex ℝ (sampleEvalLinearMap samples '' M)) :
    ∃ vHat : E → ℝ, IsEmpiricalRiskMinimizerOn M samples target vHat := by
  let K : Set (EuclideanSpace ℝ (Fin J)) := sampleEvalLinearMap samples '' M
  obtain ⟨z, hzK, hz_min⟩ := exists_norm_eq_iInf_of_complete_convex
    (hM_ne.image _) hclosed.isComplete hconv (sampleEvalLinearMap samples target)
  obtain ⟨vHat, hvHatM, rfl⟩ := hzK
  refine ⟨vHat, hvHatM, fun v hvM ↦ ?_⟩
  rw [empiricalLeastSquaresLoss_apply, empiricalLeastSquaresLoss_apply,
    sum_sq_sub_eq_norm_sampleEvalLinearMap_sq, sum_sq_sub_eq_norm_sampleEvalLinearMap_sq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hbdd_iInf : BddBelow (range fun w : K ↦ ‖sampleEvalLinearMap samples target - w‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have hnorm_le : ‖sampleEvalLinearMap samples target - sampleEvalLinearMap samples vHat‖ ≤
      ‖sampleEvalLinearMap samples target - sampleEvalLinearMap samples v‖ := by
    rw [hz_min]
    exact ciInf_le hbdd_iInf ⟨sampleEvalLinearMap samples v, ⟨v, hvM, rfl⟩⟩
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

/-- Existence of an empirical risk minimizer on any linear subspace $W \le (E \to \mathbb{R})$. -/
theorem exists_isEmpiricalRiskMinimizerOn_submodule (W : Submodule ℝ (E → ℝ))
    (samples : Fin J → E) (target : E → ℝ) :
    ∃ vHat : E → ℝ, IsEmpiricalRiskMinimizerOn (W : Set (E → ℝ)) samples target vHat := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin J)) := W.map (sampleEvalLinearMap samples)
  have himg : sampleEvalLinearMap samples '' (W : Set (E → ℝ)) = (S : Set _) := rfl
  exact exists_isEmpiricalRiskMinimizerOn_of_isClosed_convex_image samples target ⟨0, W.zero_mem⟩
    (himg ▸ S.isClosed_of_finiteDimensional) (himg ▸ S.convex)
end EmpiricalLoss
end ContinuousAndEmpiricalRisk

section BackwardRegressionBellman
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Discrete backward Bellman-regression sequence $(\hat v_0, \dots, \hat v_L)$ initialized at
$\hat v_L = c_T$. -/
def IsBackwardRegressionBellmanSeq {L J : ℕ} (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (Ω : Set E) (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (t : Fin (L + 1) → ℝ)
    (M : Set (E → ℝ)) (samples : Fin J → E) (vHat : Fin (L + 1) → E → ℝ) : Prop :=
  vHat (Fin.last L) = c_T ∧ ∀ k : Fin L, IsEmpiricalRiskMinimizerOn M samples
    (localBellmanValue f g Ω c R (vHat k.succ) (t k.castSucc) (t k.succ)) (vHat k.castSucc)
/-- Definitional unfolding of `IsBackwardRegressionBellmanSeq`. -/
theorem isBackwardRegressionBellmanSeq_def {L J : ℕ} (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (Ω : Set E) (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (t : Fin (L + 1) → ℝ)
    (M : Set (E → ℝ)) (samples : Fin J → E) (vHat : Fin (L + 1) → E → ℝ) :
    IsBackwardRegressionBellmanSeq f g Ω c R c_T t M samples vHat = (vHat (Fin.last L) = c_T ∧
      ∀ k : Fin L, IsEmpiricalRiskMinimizerOn M samples (localBellmanValue f g Ω c R
        (vHat k.succ) (t k.castSucc) (t k.succ)) (vHat k.castSucc)) := by rfl
@[simp, grind =] theorem isBackwardRegressionBellmanSeq_iff {L J : ℕ} {f : ℝ → E → E}
    {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ}
    {t : Fin (L + 1) → ℝ} {M : Set (E → ℝ)} {samples : Fin J → E} {vHat : Fin (L + 1) → E → ℝ} :
    IsBackwardRegressionBellmanSeq f g Ω c R c_T t M samples vHat ↔ vHat (Fin.last L) = c_T ∧
      ∀ k : Fin L, IsEmpiricalRiskMinimizerOn M samples (localBellmanValue f g Ω c R
        (vHat k.succ) (t k.castSucc) (t k.succ)) (vHat k.castSucc) := Iff.rfl

/-- Existence of a discrete backward Bellman-regression sequence for any linear subspace `W`. -/
theorem exists_isBackwardRegressionBellmanSeq_submodule {L J : ℕ} (f : ℝ → E → E)
    (g : ℝ → E → (U →L[ℝ] E)) (Ω : Set E) (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ)
    (t : Fin (L + 1) → ℝ) (W : Submodule ℝ (E → ℝ)) (samples : Fin J → E) :
    ∃ vHat : Fin (L + 1) → E → ℝ,
      IsBackwardRegressionBellmanSeq f g Ω c R c_T t (W : Set (E → ℝ)) samples vHat := by
  induction L with
  | zero => exact ⟨fun _ ↦ c_T, rfl, fun k ↦ k.elim0⟩
  | succ n ih =>
    obtain ⟨vT, hvTL, hvTS⟩ := ih (fun k : Fin (n + 1) ↦ t k.succ)
    obtain ⟨v0, hv0⟩ := exists_isEmpiricalRiskMinimizerOn_submodule W samples
      (localBellmanValue f g Ω c R (vT 0) (t 0) (t (0 : Fin (n + 1)).succ))
    exact ⟨Fin.cases v0 vT, by simpa only [← Fin.succ_last, Fin.cases_succ] using hvTL,
      Fin.cases (by rw [Fin.castSucc_zero]; simpa only [Fin.cases_zero, Fin.cases_succ] using hv0)
        fun m ↦ by rw [← Fin.succ_castSucc]; simpa only [Fin.cases_succ] using hvTS m⟩

/-- Exact recovery of `exactBackwardBellman` on $\Omega$ under ansatz membership and sample
separation. -/
theorem IsBackwardRegressionBellmanSeq.eq_exactBackwardBellman_of_mem {L J : ℕ}
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {c : ℝ → E → ℝ}
    {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ} {t : Fin (L + 1) → ℝ} {M : Set (E → ℝ)}
    {samples : Fin J → E} {vHat : Fin (L + 1) → E → ℝ}
    (hseq : IsBackwardRegressionBellmanSeq f g Ω c R c_T t M samples vHat) (hJ : 0 < J)
    (hmem : ∀ k : Fin L, exactBackwardBellman f g Ω c R c_T t k.castSucc ∈ M)
    (hsep : ∀ v₁ ∈ M, ∀ v₂ ∈ M, (∀ j : Fin J, v₁ (samples j) = v₂ (samples j)) → EqOn v₁ v₂ Ω) :
    ∀ (i : Fin (L + 1)) {x : E}, x ∈ Ω →
      vHat i x = exactBackwardBellman f g Ω c R c_T t i x := by
  suffices hback : ∀ (l : ℕ) (hl : l ≤ L) {x : E}, x ∈ Ω → vHat ⟨L - l, by omega⟩ x =
      exactBackwardBellman f g Ω c R c_T t ⟨L - l, by omega⟩ x from fun i _ hx ↦ by
    simpa only [show (⟨L - (L - i.1), by omega⟩ : Fin (L + 1)) = i from Fin.ext (by simp; omega)]
      using hback (L - i.1) (by omega) hx
  intro l; induction l with
  | zero => intro _ x _; rw [show (⟨L - 0, by omega⟩ : Fin (L + 1)) = Fin.last L from
      Fin.ext (by simp), hseq.1, exactBackwardBellman_last]
  | succ l ih =>
    intro hl1 x hx; let k : Fin L := ⟨L - (l + 1), by omega⟩
    have htarget : localBellmanValue f g Ω c R (vHat k.succ) (t k.castSucc) (t k.succ) =
        exactBackwardBellman f g Ω c R c_T t k.castSucc := by
      rw [exactBackwardBellman_castSucc, show k.succ = ⟨L - l, by omega⟩ from
        Fin.ext (by dsimp [k]; omega)]
      ext z; exact localBellmanValue_congr_terminal fun y hy ↦ ih (by omega) hy
    have herm := htarget ▸ hseq.2 k
    exact hsep _ herm.mem _ (hmem k) (herm.eq_at_samples_of_mem hJ (hmem k)) hx

/-- Exact recovery of `optimalValueFun` on $\Omega$ by discrete backward Bellman regression. -/
theorem IsBackwardRegressionBellmanSeq.eq_optimalValueFun_of_mem {L J : ℕ}
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {c : ℝ → E → ℝ}
    {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ} {t : Fin (L + 1) → ℝ} {T : ℝ} {M : Set (E → ℝ)}
    {samples : Fin J → E} {vHat : Fin (L + 1) → E → ℝ}
    (hseq : IsBackwardRegressionBellmanSeq f g Ω c R c_T t M samples vHat) (hJ : 0 < J)
    (ht_mono : Monotone t) (ht_last : t (Fin.last L) = T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc (t 0) T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc (t 0) T)) (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, t 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω,
      ∃ u y, IsAdmissibleControlTrajOn f g Ω a b z u y)
    (hmem : ∀ k : Fin L, exactBackwardBellman f g Ω c R c_T t k.castSucc ∈ M)
    (hsep : ∀ v₁ ∈ M, ∀ v₂ ∈ M, (∀ j : Fin J, v₁ (samples j) = v₂ (samples j)) → EqOn v₁ v₂ Ω) :
    ∀ (i : Fin (L + 1)) {x : E}, x ∈ Ω →
      vHat i x = optimalValueFun f g Ω c R c_T T (t i) x := fun i _ hx ↦
  (hseq.eq_exactBackwardBellman_of_mem hJ hmem hsep i hx).trans
    (exactBackwardBellman_eq_optimalValueFun ht_mono ht_last hc_cont hR_cont hc_nn hR_psd hcT_bdd
      hreach i hx)
end BackwardRegressionBellman
end EmpiricalBellmanRegression

/-! ### 2. Linear Backward Error Propagation, Semicontinuous Measurability, and Sharpness -/

section BackwardErrorPropagation

private lemma eLpNorm_top_restrict_le_of_forall_abs_le {E : Type*} [MeasureSpace E]
    {Ω : Set E} {φ : E → ℝ} {B : ℝ} (hΩ : MeasurableSet Ω)
    (hmeas : AEStronglyMeasurable φ (volume.restrict Ω)) (hpt : ∀ x ∈ Ω, |φ x| ≤ B) :
    eLpNorm φ ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal B := by
  rw [eLpNorm_exponent_top hmeas]; refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem hΩ] with x hx; simpa only [Real.norm_eq_abs] using hpt x hx

section SemicontinuousMeasurability
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ}

private lemma continuous_lpCostFunctional_of_local_lip {T t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T)
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hcT_cont : Continuous c_T) (u : Lp U 2 (volume.restrict (Icc 0 T)))
    (hadm : ∀ x : E, IsAdmissibleControlTrajOn f g Set.univ t₀ T x u
      (controlTrajectory f g t₀ T x u))
    (hlip_traj : ∀ x₀ : E, ∃ r > 0, ∃ M ≥ 0, ∀ x : E, ‖x - x₀‖ ≤ r → ∀ s ∈ Icc t₀ T,
      ‖controlTrajectory f g t₀ T x u s - controlTrajectory f g t₀ T x₀ u s‖ ≤ M * ‖x - x₀‖) :
    Continuous (fun x : E ↦ lpCostFunctional f g c R c_T T t₀ x u) := by
  rw [Metric.continuous_iff]; intro x₀ ε hε
  set y : E → ℝ → E := fun x ↦ controlTrajectory f g t₀ T x u
  obtain ⟨r₀, hr₀_pos, M, _, hM⟩ := hlip_traj x₀
  set ε₁ : ℝ := ε / (2 * (T - t₀ + 1)); have hε₁_pos : 0 < ε₁ := div_pos hε (by linarith [ht₀.2])
  have hex_δc : ∀ t : ℝ, ∃ δ > 0, t ∈ Icc t₀ T → ∀ s ∈ Icc t₀ T, |s - t| < δ →
      ∀ z : E, ‖z - y x₀ s‖ < δ → |c s z - c s (y x₀ s)| < ε₁ := fun t ↦ by
    by_cases ht : t ∈ Icc t₀ T
    · obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
        (hc_cont.continuousAt (x := (t, y x₀ t))) (ε₁ / 2) (half_pos hε₁_pos)
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousWithinAt_iff.mp
        ((hadm x₀).continuousOn t ht) (η / 2) (half_pos hη_pos)
      refine ⟨min (η / 2) δ₀, lt_min (half_pos hη_pos) hδ₀_pos, fun _ s hs hst z hz ↦ ?_⟩
      have hdist : dist s t < δ₀ := by rw [Real.dist_eq]; linarith [min_le_right (η / 2) δ₀]
      have hys : ‖y x₀ s - y x₀ t‖ < η / 2 := by simpa [dist_eq_norm] using hδ₀ hs hdist
      have hpair (w : E) (hw : ‖w - y x₀ t‖ < η) : |c s w - c t (y x₀ t)| < ε₁ / 2 := by
        simpa [Function.uncurry, Real.dist_eq] using hη (x := (s, w)) (max_lt
          (Real.dist_eq s t ▸ (hst.trans_le (min_le_left _ _)).trans (half_lt_self hη_pos))
          (by rwa [dist_eq_norm]))
      have hsub := abs_sub_le (c s z) (c t (y x₀ t)) (c s (y x₀ s))
      rw [abs_sub_comm (c t (y x₀ t))] at hsub
      linarith [hpair z ((norm_sub_le_norm_sub_add_norm_sub z (y x₀ s) (y x₀ t)).trans_lt
        (by linarith [min_le_left (η / 2) δ₀])),
        hpair (y x₀ s) (by linarith [half_lt_self hη_pos])]
    · exact ⟨1, one_pos, fun h ↦ absurd h ht⟩
  choose δf hδf_pos hδf using hex_δc
  obtain ⟨F, hF_sub, hF_cov⟩ := isCompact_Icc.elim_nhds_subcover (fun t ↦ Metric.ball t (δf t))
    fun t _ ↦ Metric.ball_mem_nhds t (hδf_pos t)
  have hF_ne : F.Nonempty :=
    let ⟨t, htF, _⟩ := mem_iUnion₂.mp (hF_cov ⟨ht₀.2, le_rfl⟩); ⟨t, htF⟩
  obtain ⟨δT, hδT_pos, hδT⟩ :=
    Metric.continuousAt_iff.mp (hcT_cont.continuousAt (x := y x₀ T)) (ε / 2) (half_pos hε)
  let ρ : ℝ := min (F.inf' hF_ne δf) δT
  have hρ_pos : 0 < ρ := lt_min ((Finset.lt_inf'_iff hF_ne).mpr fun t _ ↦ hδf_pos t) hδT_pos
  refine ⟨min r₀ (ρ / (M + 1)), lt_min hr₀_pos (div_pos hρ_pos (by linarith)), fun x hx ↦ ?_⟩
  rw [dist_eq_norm] at hx
  have hx_bd : ∀ s ∈ Icc t₀ T, ‖y x s - y x₀ s‖ < ρ := fun s hs ↦
    (hM x (hx.le.trans (min_le_left _ _)) s hs).trans_lt <| by
      have := (lt_div_iff₀' (by linarith : (0 : ℝ) < M + 1)).mp (hx.trans_le (min_le_right _ _))
      nlinarith [norm_nonneg (x - x₀)]
  have hℓ (z : E) : IntervalIntegrable (fun s ↦ quadControlRunningCost c R s (y z s) (u s))
      volume t₀ T := intervalIntegrable_quadControlRunningCost ht₀.2 hc_cont hR_cont
    (hadm z).continuousOn ((Lp.memLp u).mono_measure
      (Measure.restrict_mono (Icc_subset_Icc_left ht₀.1) le_rfl))
  have hint_lt : |∫ s in t₀..T, (c s (y x s) - c s (y x₀ s))| < ε / 2 := by
    have hle : ‖∫ s in t₀..T, (c s (y x s) - c s (y x₀ s))‖ ≤ ε₁ * |T - t₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [uIoc_of_le ht₀.2] at hs; rw [Real.norm_eq_abs]
        obtain ⟨t, htF, hb⟩ := mem_iUnion₂.mp (hF_cov (Ioc_subset_Icc_self hs))
        exact (hδf t (hF_sub t htF) s (Ioc_subset_Icc_self hs)
          (by simpa [Metric.mem_ball, Real.dist_eq] using hb) (y x s)
          ((hx_bd s (Ioc_subset_Icc_self hs)).trans_le
            ((min_le_left _ _).trans (Finset.inf'_le δf htF)))).le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₀.2), mul_comm] at hle
    exact hle.trans_lt <| by
      change (T - t₀) * (ε / (2 * (T - t₀ + 1))) < ε / 2
      rw [mul_div_assoc', div_lt_iff₀ (by linarith [ht₀.2])]; linarith
  have hint_sub : (∫ s in t₀..T, quadControlRunningCost c R s (y x s) (u s)) -
      (∫ s in t₀..T, quadControlRunningCost c R s (y x₀ s) (u s)) =
      ∫ s in t₀..T, (c s (y x s) - c s (y x₀ s)) := by
    rw [← intervalIntegral.integral_sub (hℓ x) (hℓ x₀)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp [quadControlRunningCost_apply]
  have hterm_lt : |c_T (y x T) - c_T (y x₀ T)| < ε / 2 := by
    simpa [Real.dist_eq] using hδT (by rw [dist_eq_norm]; exact
      (hx_bd T ⟨ht₀.2, le_rfl⟩).trans_le (min_le_right _ _))
  rw [Real.dist_eq, lpCostFunctional_apply, lpCostFunctional_apply, bolzaStageCost_apply,
    bolzaStageCost_apply, show (∫ s in t₀..T, quadControlRunningCost c R s (y x s) (u s)) +
      c_T (y x T) - ((∫ s in t₀..T, quadControlRunningCost c R s (y x₀ s) (u s)) +
      c_T (y x₀ T)) = (∫ s in t₀..T, (c s (y x s) - c s (y x₀ s))) +
      (c_T (y x T) - c_T (y x₀ T)) by linarith [hint_sub]]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hint_lt hterm_lt).trans_eq (add_halves ε))

private lemma norm_sub_le_exp_of_same_control {Ω : Set E} {t₀ T Lf Lg : ℝ} {x x₀ : E}
    {u : Lp U 2 (volume.restrict (Icc 0 T))} (ht₀ : t₀ ∈ Icc 0 T) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hx : IsAdmissibleControlTrajOn f g Ω t₀ T x u (controlTrajectory f g t₀ T x u))
    (hx₀ : IsAdmissibleControlTrajOn f g Ω t₀ T x₀ u (controlTrajectory f g t₀ T x₀ u))
    (hf_lip : ∀ s ∈ Icc t₀ T, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, ‖f s z₁ - f s z₂‖ ≤ Lf * ‖z₁ - z₂‖)
    (hg_lip : ∀ s ∈ Icc t₀ T, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, ‖g s z₁ - g s z₂‖ ≤ Lg * ‖z₁ - z₂‖)
    {s : ℝ} (hs : s ∈ Icc t₀ T) : ‖controlTrajectory f g t₀ T x u s -
      controlTrajectory f g t₀ T x₀ u s‖ ≤
      Real.exp (∫ τ in t₀..T, (Lf + Lg * ‖u τ‖)) * ‖x - x₀‖ :=
  (norm_sub_le_of_admissibleControlTrajOn_same_control hx hx₀ hLf hLg hf_lip hg_lip s hs).trans <|
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (intervalIntegral.integral_mono_interval
      le_rfl hs.1 hs.2 (Filter.Eventually.of_forall fun _ ↦ by positivity)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.2).mpr (integrableOn_affine_norm_control
        ((Lp.memLp u).mono_measure (Measure.restrict_mono (Icc_subset_Icc_left ht₀.1) le_rfl))
        Lf Lg)))) (norm_nonneg _)

private lemma upperSemicontinuous_optimalValueFun_univ_of_lp
    {T t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (hc_cont : Continuous (Function.uncurry c))
    (hR_cont : Continuous R) (hcT_cont : Continuous c_T)
    (hc_nn : ∀ s ∈ Icc t₀ T, ∀ z, 0 ≤ c s z) (hR_psd : ∀ s ∈ Icc t₀ T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ)
    (hcT_bdd : BddBelow (range c_T))
    (hrepr : ∀ x : E, BddBelow (admissibleCostSet f g Set.univ c R c_T t₀ T x) →
      optimalValueFun f g Set.univ c R c_T T t₀ x =
        ⨅ u : Lp U 2 (volume.restrict (Icc 0 T)), lpCostFunctional f g c R c_T T t₀ x u)
    (hadm : ∀ (u : Lp U 2 (volume.restrict (Icc 0 T))) (x : E),
      IsAdmissibleControlTrajOn f g Set.univ t₀ T x u (controlTrajectory f g t₀ T x u))
    (hlip : ∀ (u : Lp U 2 (volume.restrict (Icc 0 T))) (x₀ : E),
      ∃ r > 0, ∃ M ≥ 0, ∀ x : E, ‖x - x₀‖ ≤ r → ∀ s ∈ Icc t₀ T,
        ‖controlTrajectory f g t₀ T x u s - controlTrajectory f g t₀ T x₀ u s‖ ≤ M * ‖x - x₀‖) :
    UpperSemicontinuous (optimalValueFun f g Set.univ c R c_T T t₀) := by
  have hbdd (x : E) : BddBelow (admissibleCostSet f g Set.univ c R c_T t₀ T x) :=
    bddBelow_admissibleCostSet x (fun s hs z _ ↦ hc_nn s hs z) hR_psd (by simpa using hcT_bdd)
  rw [show optimalValueFun f g Set.univ c R c_T T t₀ = fun x ↦ ⨅ u, lpCostFunctional f g c R c_T T
      t₀ x u from funext fun x ↦ hrepr x (hbdd x)]
  refine upperSemicontinuous_ciInf (fun x ↦ let ⟨B, hB⟩ := hbdd x; ⟨B, fun _ ⟨u, hu⟩ ↦ by
    subst hu; dsimp only; rw [lpCostFunctional_apply]
    exact hB (bolzaStageCost_mem_admissibleCostSet (hadm u x))⟩) fun u ↦
    (continuous_lpCostFunctional_of_local_lip ht₀ hc_cont hR_cont hcT_cont u (hadm u)
      (hlip u)).upperSemicontinuous

/-- Upper semicontinuity of $x \mapsto v^*(t_0, x)$ on `Set.univ` under state-Lipschitz vector
fields and continuous cost functions. -/
theorem upperSemicontinuous_optimalValueFun_univ [CompleteSpace E] {T t₀ L_f L_g : ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) (hf_cont : Continuous (Function.uncurry f))
    (hg_cont : Continuous (Function.uncurry g))
    (hf_lip : ∀ s ∈ Icc t₀ T, ∀ z₁ z₂, ‖f s z₁ - f s z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hg_lip : ∀ s ∈ Icc t₀ T, ∀ z₁ z₂, ‖g s z₁ - g s z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hcT_cont : Continuous c_T) (hc_nn : ∀ s ∈ Icc t₀ T, ∀ z, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc t₀ T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (range c_T)) :
    UpperSemicontinuous (optimalValueFun f g Set.univ c R c_T T t₀) :=
  let hadm (u : Lp U 2 (volume.restrict (Icc 0 T))) (x : E) :=
    isAdmissibleControlTrajOn_controlTrajectory ht₀.2 x hf_cont hg_cont hf_lip hg_lip
      ((Lp.memLp u).mono_measure (Measure.restrict_mono (Icc_subset_Icc_left ht₀.1) le_rfl))
  upperSemicontinuous_optimalValueFun_univ_of_lp ht₀ hc_cont hR_cont hcT_cont hc_nn hR_psd
    hcT_bdd (fun x ↦ optimalValueFun_eq_iInf_lpCostFunctional ht₀ x hf_cont hg_cont hf_lip hg_lip)
    hadm fun u _ ↦ ⟨1, one_pos, Real.exp (∫ s in t₀..T, (max L_f 0 + max L_g 0 * ‖u s‖)),
      (Real.exp_pos _).le, fun x _ _ hs ↦ norm_sub_le_exp_of_same_control ht₀ (le_max_right _ _)
        (le_max_right _ _) (hadm u x) (hadm u _) (fun τ hτ z₁ _ z₂ _ ↦ (hf_lip τ hτ z₁ z₂).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        (fun τ hτ z₁ _ z₂ _ ↦ (hg_lip τ hτ z₁ z₂).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) hs⟩
end SemicontinuousMeasurability

section SemicontinuousDissipative
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ}

/-- Upper semicontinuity of $x \mapsto v^*(t_0, x)$ on `Set.univ` under local Lipschitz
regularity, one-sided dissipative drift, bounded control operator, and continuous costs. -/
theorem upperSemicontinuous_optimalValueFun_univ_of_dissipative {T t₀ C_f C_g : ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) (hf_cont : Continuous (Function.uncurry f))
    (hg_cont : Continuous (Function.uncurry g))
    (hlip_f : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc t₀ T, ∀ z₁ ∈ Metric.closedBall (0 : E) R₀,
      ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ‖f s z₁ - f s z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_g : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc t₀ T, ∀ z₁ ∈ Metric.closedBall (0 : E) R₀,
      ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ‖g s z₁ - g s z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hdiss_f : ∀ s ∈ Icc t₀ T, ∀ z : E, ⟪z, f s z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_bdd : ∀ s ∈ Icc t₀ T, ∀ z : E, ‖g s z‖ ≤ C_g)
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hcT_cont : Continuous c_T) (hc_nn : ∀ s ∈ Icc t₀ T, ∀ z, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc t₀ T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (range c_T)) :
    UpperSemicontinuous (optimalValueFun f g Set.univ c R c_T T t₀) := by
  have hu (u : Lp U 2 (volume.restrict (Icc 0 T))) : MemLp u 2 (volume.restrict (Icc t₀ T)) :=
    (Lp.memLp u).mono_measure (Measure.restrict_mono (Icc_subset_Icc_left ht₀.1) le_rfl)
  have hadm (u : Lp U 2 (volume.restrict (Icc 0 T))) (x : E) :=
    isAdmissibleControlTrajOn_controlTrajectory_of_dissipative ht₀.2 x hf_cont hg_cont hlip_f
      hlip_g hdiss_f hg_bdd (hu u)
  refine upperSemicontinuous_optimalValueFun_univ_of_lp ht₀ hc_cont hR_cont hcT_cont hc_nn hR_psd
    hcT_bdd (fun x ↦ optimalValueFun_eq_iInf_lpCostFunctional_of_dissipative ht₀ x hf_cont hg_cont
      hlip_f hlip_g hdiss_f hg_bdd) hadm fun u x₀ ↦ ?_
  set Cf' := max C_f 0; set Cg' := max C_g 0; let k : ℝ → ℝ := fun s ↦ 2 * Cf' + 4 * Cg' * ‖u s‖
  let R_ball := Real.sqrt ((1 + (‖x₀‖ + 1) ^ 2) * Real.exp (∫ s in t₀..T, k s))
  obtain ⟨Lf, hLf0, hLf⟩ := hlip_f R_ball; obtain ⟨Lg, hLg0, hLg⟩ := hlip_g R_ball
  have hy_ball (z : E) (hz : ‖z - x₀‖ ≤ 1) : IsAdmissibleControlTrajOn f g
      (Metric.closedBall 0 R_ball) t₀ T z u (controlTrajectory f g t₀ T z u) :=
    isAdmissibleControlTrajOn_iff.mpr ⟨(hadm u z).le, (hadm u z).continuousOn, fun τ hτ ↦ by
      have hzn : ‖z‖ ≤ ‖x₀‖ + 1 := (norm_le_norm_sub_add z x₀).trans (by linarith)
      have he := (hadm u z).one_add_norm_sq_le_of_dissipative (le_max_right C_f 0)
        (le_max_right C_g 0) (fun r hr ↦ (hdiss_f r hr _).trans (mul_le_mul_of_nonneg_right
          (le_max_left C_f 0) (by positivity))) (fun r hr ↦ (hg_bdd r hr _).trans (by
          nlinarith [le_max_left C_g 0, le_max_right C_g 0,
            norm_nonneg (controlTrajectory f g t₀ T z u r)])) τ hτ
      have hk : (∫ r in t₀..τ, k r) ≤ ∫ r in t₀..T, k r :=
        intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2 (Filter.Eventually.of_forall
          fun _ ↦ by dsimp only [k]; positivity) ((intervalIntegrable_iff_integrableOn_Icc_of_le
          ht₀.2).mpr (integrableOn_affine_norm_control (hu u) (2 * Cf') (4 * Cg')))
      rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le <| by
        linarith [he.trans (mul_le_mul (by nlinarith [norm_nonneg z] :
          1 + ‖z‖ ^ 2 ≤ 1 + (‖x₀‖ + 1) ^ 2) (Real.exp_le_exp.mpr hk)
          (Real.exp_nonneg _) (by positivity))],
      (hadm u z).memLp_control, (hadm u z).integrableOn_rhs, (hadm u z).eq_add_integral⟩
  exact ⟨1, one_pos, Real.exp (∫ s in t₀..T, (Lf + Lg * ‖u s‖)), (Real.exp_pos _).le,
    fun x hx1 _ hs ↦ norm_sub_le_exp_of_same_control ht₀ hLf0 hLg0 (hy_ball x hx1)
      (hy_ball x₀ (by simp)) hLf hLg hs⟩
end SemicontinuousDissipative

section GeneralMonotoneGrid
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
  {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ}

/-- **Linear backward error propagation on a monotone time grid (pointwise form)**: if
$\hat v_L = c_T$ on $\Omega$ and $|\tilde v_k(x) - \hat v_k(x)| \le \delta$ on $\Omega$, then
$|\hat v_{L - l}(x) - v^*(t_{L - l}, x)| \le l \delta$ for all $0 \le l \le L$, $x \in \Omega$. -/
theorem abs_sub_optimalValueFun_le_of_backward_error {L : ℕ} {t : Fin (L + 1) → ℝ} {T δ : ℝ}
    {vHat : Fin (L + 1) → E → ℝ} (ht_mono : Monotone t) (ht_last : t (Fin.last L) = T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc (t 0) T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc (t 0) T)) (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, t 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω,
      ∃ u y, IsAdmissibleControlTrajOn f g Ω a b z u y)
    (hvL : ∀ x ∈ Ω, vHat (Fin.last L) x = c_T x)
    (hstep : ∀ (k : Fin L), ∀ x ∈ Ω, |localBellmanValue f g Ω c R (vHat k.succ)
      (t k.castSucc) (t k.succ) x - vHat k.castSucc x| ≤ δ) : ∀ (l : ℕ) (hl : l ≤ L), ∀ x ∈ Ω,
      |vHat ⟨L - l, by omega⟩ x - optimalValueFun f g Ω c R c_T T (t ⟨L - l, by omega⟩) x| ≤
        (l : ℝ) * δ := by
  intro l; induction l with
  | zero => intro _ x hx; rw [show (⟨L - 0, by omega⟩ : Fin (L + 1)) = Fin.last L from
      Fin.ext (by simp), hvL x hx, ht_last, optimalValueFun_self f g c R c_T T hx]; simp
  | succ l ih =>
    intro hl1 x hx; let k : Fin L := ⟨L - (l + 1), by omega⟩
    have ht0 := ht_mono (Fin.zero_le k.castSucc); have htk := ht_mono k.castSucc_le_succ
    have ht1 : t k.succ ≤ T := ht_last ▸ ht_mono (Fin.le_last k.succ)
    have hsub := Icc_subset_Icc_left (b := T) ht0
    set tvk := localBellmanValue f g Ω c R (vHat k.succ) (t k.castSucc) (t k.succ)
    have hprop : |tvk x - optimalValueFun f g Ω c R c_T T (t k.castSucc) x| ≤ (l : ℝ) * δ := by
      dsimp only [tvk]; rw [← perturbedLocalBellman_apply]
      exact abs_perturbedLocalBellman_sub_optimalValueFun_le htk ht1
        (hc_cont.mono (Set.prod_mono_left hsub)) (hR_cont.mono hsub)
        (fun s hs ↦ hc_nn s (hsub hs)) (fun s hs ↦ hR_psd s (hsub hs)) hcT_bdd
        (hreach ht0 htk ht1 x hx)
        (fun z hz ↦ hreach (ht0.trans htk) ht1 le_rfl z hz) fun z hz ↦ by
          rw [show k.succ = ⟨L - l, by omega⟩ from Fin.ext (by dsimp [k]; omega)]
          exact ih (by omega) z hz
    exact (abs_sub_le _ (tvk x) _).trans ((add_le_add (abs_sub_comm (vHat k.castSucc x) _ ▸
      hstep k x hx) hprop).trans_eq (by push_cast; ring))

/-- **$L^\infty(\Omega)$ (`eLpNorm · ⊤`) linear backward error propagation on a monotone grid**.
-/
theorem eLpNorm_top_sub_optimalValueFun_le_of_backward_error [MeasureSpace E] {L : ℕ}
    {t : Fin (L + 1) → ℝ} {T δ : ℝ} {vHat : Fin (L + 1) → E → ℝ} (hΩ : MeasurableSet Ω)
    (ht_mono : Monotone t) (ht_last : t (Fin.last L) = T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc (t 0) T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc (t 0) T)) (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, t 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω,
      ∃ u y, IsAdmissibleControlTrajOn f g Ω a b z u y)
    (hvL : ∀ x ∈ Ω, vHat (Fin.last L) x = c_T x) (hstep : ∀ (k : Fin L), ∀ x ∈ Ω,
      |localBellmanValue f g Ω c R (vHat k.succ) (t k.castSucc) (t k.succ) x -
        vHat k.castSucc x| ≤ δ) (l : ℕ) (hl : l ≤ L)
    (hmeas : AEStronglyMeasurable (fun x ↦ vHat ⟨L - l, by omega⟩ x -
      optimalValueFun f g Ω c R c_T T (t ⟨L - l, by omega⟩) x) (volume.restrict Ω)) :
    eLpNorm (fun x ↦ vHat ⟨L - l, by omega⟩ x -
      optimalValueFun f g Ω c R c_T T (t ⟨L - l, by omega⟩) x) ⊤ (volume.restrict Ω) ≤
      ENNReal.ofReal ((l : ℝ) * δ) :=
  eLpNorm_top_restrict_le_of_forall_abs_le hΩ hmeas (abs_sub_optimalValueFun_le_of_backward_error
    ht_mono ht_last hc_cont hR_cont hc_nn hR_psd hcT_bdd hreach hvL hstep l hl)

private lemma aestronglyMeasurable_sub_optimalValueFun_univ [MeasureSpace E] {L : ℕ}
    {t : Fin (L + 1) → ℝ} {T : ℝ} {vHat : Fin (L + 1) → E → ℝ} (ht_last : t (Fin.last L) = T)
    (hvL : ∀ x : E, vHat (Fin.last L) x = c_T x)
    (hvHat_meas : ∀ k : Fin L, AEStronglyMeasurable (vHat k.castSucc) (volume.restrict Set.univ))
    (hvOpt_meas : ∀ k : Fin L, AEStronglyMeasurable
      (optimalValueFun f g Set.univ c R c_T T (t k.castSucc)) (volume.restrict Set.univ))
    (l : ℕ) (hl : l ≤ L) : AEStronglyMeasurable (fun x ↦ vHat ⟨L - l, by omega⟩ x -
      optimalValueFun f g Set.univ c R c_T T (t ⟨L - l, by omega⟩) x)
      (volume.restrict Set.univ) := by
  rcases Nat.eq_zero_or_pos l with rfl | _
  · refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr (Filter.Eventually.of_forall
      fun x ↦ by dsimp only; rw [show (⟨L - 0, by omega⟩ : Fin (L + 1)) = Fin.last L from
        Fin.ext (by simp), hvL x, ht_last, optimalValueFun_self_univ, sub_self])
  · exact (hvHat_meas ⟨L - l, by omega⟩).sub (hvOpt_meas ⟨L - l, by omega⟩)

/-- State-Lipschitz `Set.univ` specialization of linear backward error propagation (pointwise). -/
theorem abs_sub_optimalValueFun_univ_le_of_backward_error [CompleteSpace E] {L : ℕ}
    {t : Fin (L + 1) → ℝ} {T L_f L_g δ : ℝ} {vHat : Fin (L + 1) → E → ℝ}
    (ht_mono : Monotone t) (ht_last : t (Fin.last L) = T)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hf_lip : ∀ s ∈ Icc (t 0) T, ∀ z₁ z₂, ‖f s z₁ - f s z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hg_lip : ∀ s ∈ Icc (t 0) T, ∀ z₁ z₂, ‖g s z₁ - g s z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (range c_T))
    (hvL : ∀ x : E, vHat (Fin.last L) x = c_T x)
    (hstep : ∀ (k : Fin L) (x : E), |localBellmanValue f g Set.univ c R (vHat k.succ)
      (t k.castSucc) (t k.succ) x - vHat k.castSucc x| ≤ δ) (l : ℕ) (hl : l ≤ L) (x : E) :
    |vHat ⟨L - l, by omega⟩ x -
      optimalValueFun f g Set.univ c R c_T T (t ⟨L - l, by omega⟩) x| ≤ (l : ℝ) * δ :=
  abs_sub_optimalValueFun_le_of_backward_error ht_mono ht_last hc_cont.continuousOn
    hR_cont.continuousOn (fun s hs z _ ↦ hc_nn s hs z) hR_psd (by simpa using hcT_bdd)
    (fun _ _ ha hab hbT z _ ↦ ⟨0, exists_admissibleControlTrajOn_univ hab z hf_cont hg_cont
      (fun s hs ↦ hf_lip s (Icc_subset_Icc ha hbT hs))
      (fun s hs ↦ hg_lip s (Icc_subset_Icc ha hbT hs)) MemLp.zero⟩)
    (fun z _ ↦ hvL z) (fun k z _ ↦ hstep k z) l hl x (mem_univ x)

/-- State-Lipschitz `Set.univ` specialization of $L^\infty$ (`eLpNorm · ⊤`) error propagation. -/
theorem eLpNorm_top_sub_optimalValueFun_univ_le_of_backward_error [CompleteSpace E]
    [MeasureSpace E] [OpensMeasurableSpace E] {L : ℕ} {t : Fin (L + 1) → ℝ} {T L_f L_g δ : ℝ}
    {vHat : Fin (L + 1) → E → ℝ} (ht0_nn : 0 ≤ t 0) (ht_mono : Monotone t)
    (ht_last : t (Fin.last L) = T) (hf_cont : Continuous (Function.uncurry f))
    (hg_cont : Continuous (Function.uncurry g))
    (hf_lip : ∀ s ∈ Icc (t 0) T, ∀ z₁ z₂, ‖f s z₁ - f s z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hg_lip : ∀ s ∈ Icc (t 0) T, ∀ z₁ z₂, ‖g s z₁ - g s z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hcT_cont : Continuous c_T) (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (range c_T))
    (hvL : ∀ x : E, vHat (Fin.last L) x = c_T x)
    (hvHat_meas : ∀ k : Fin L, AEStronglyMeasurable (vHat k.castSucc) (volume.restrict Set.univ))
    (hstep : ∀ (k : Fin L) (x : E), |localBellmanValue f g Set.univ c R (vHat k.succ)
      (t k.castSucc) (t k.succ) x - vHat k.castSucc x| ≤ δ) (l : ℕ) (hl : l ≤ L) :
    eLpNorm (fun x ↦ vHat ⟨L - l, by omega⟩ x -
      optimalValueFun f g Set.univ c R c_T T (t ⟨L - l, by omega⟩) x)
      ⊤ (volume.restrict Set.univ) ≤ ENNReal.ofReal ((l : ℝ) * δ) :=
  eLpNorm_top_restrict_le_of_forall_abs_le MeasurableSet.univ
    (aestronglyMeasurable_sub_optimalValueFun_univ ht_last hvL hvHat_meas (fun k ↦ by
      have ht0 := ht_mono (Fin.zero_le k.castSucc); have hsub := Icc_subset_Icc_left (b := T) ht0
      exact (upperSemicontinuous_optimalValueFun_univ ⟨ht0_nn.trans ht0, ht_last ▸ ht_mono
        (Fin.le_last _)⟩ hf_cont hg_cont (fun s hs ↦ hf_lip s (hsub hs)) (fun s hs ↦ hg_lip s
        (hsub hs)) hc_cont hR_cont hcT_cont (fun s hs ↦ hc_nn s (hsub hs))
        (fun s hs ↦ hR_psd s (hsub hs)) hcT_bdd).measurable.aestronglyMeasurable) l hl)
    fun x _ ↦ abs_sub_optimalValueFun_univ_le_of_backward_error ht_mono ht_last hf_cont hg_cont
      hf_lip hg_lip hc_cont hR_cont hc_nn hR_psd hcT_bdd hvL hstep l hl x
end GeneralMonotoneGrid

section DissipativeGrid
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ}

/-- One-sided dissipative `Set.univ` specialization of linear backward error propagation
(pointwise). -/
theorem abs_sub_optimalValueFun_univ_le_of_backward_error_dissipative {L : ℕ}
    {t : Fin (L + 1) → ℝ} {T C_f C_g δ : ℝ} {vHat : Fin (L + 1) → E → ℝ} (ht_mono : Monotone t)
    (ht_last : t (Fin.last L) = T) (hf_cont : Continuous (Function.uncurry f))
    (hg_cont : Continuous (Function.uncurry g))
    (hlip_f : ∀ R₀ : ℝ, ∃ L_f : ℝ, 0 ≤ L_f ∧ ∀ s ∈ Icc (t 0) T, ∀ z₁ ∈ Metric.closedBall (0 : E)
      R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ‖f s z₁ - f s z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hlip_g : ∀ R₀ : ℝ, ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ s ∈ Icc (t 0) T, ∀ z₁ ∈ Metric.closedBall (0 : E)
      R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ‖g s z₁ - g s z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hdiss_f : ∀ s ∈ Icc (t 0) T, ∀ z : E, ⟪z, f s z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_bdd : ∀ s ∈ Icc (t 0) T, ∀ z : E, ‖g s z‖ ≤ C_g)
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z, 0 ≤ c s z) (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U,
      0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (range c_T))
    (hvL : ∀ x : E, vHat (Fin.last L) x = c_T x) (hstep : ∀ (k : Fin L) (x : E),
      |localBellmanValue f g Set.univ c R (vHat k.succ) (t k.castSucc) (t k.succ) x -
        vHat k.castSucc x| ≤ δ) (l : ℕ) (hl : l ≤ L) (x : E) :
    |vHat ⟨L - l, by omega⟩ x -
      optimalValueFun f g Set.univ c R c_T T (t ⟨L - l, by omega⟩) x| ≤ (l : ℝ) * δ :=
  abs_sub_optimalValueFun_le_of_backward_error ht_mono ht_last hc_cont.continuousOn
    hR_cont.continuousOn (fun s hs z _ ↦ hc_nn s hs z) hR_psd (by simpa using hcT_bdd)
    (fun _ _ ha hab hbT z _ ↦ ⟨0, exists_admissibleControlTrajOn_univ_of_dissipative hab z hf_cont
      hg_cont (fun R₀ ↦ let ⟨L₀, hL0, hL⟩ := hlip_f R₀; ⟨L₀, hL0, fun s hs ↦ hL s
        (Icc_subset_Icc ha hbT hs)⟩) (fun R₀ ↦ let ⟨L₀, hL0, hL⟩ := hlip_g R₀; ⟨L₀, hL0,
        fun s hs ↦ hL s (Icc_subset_Icc ha hbT hs)⟩) (fun s hs ↦ hdiss_f s
        (Icc_subset_Icc ha hbT hs)) (fun s hs ↦ hg_bdd s (Icc_subset_Icc ha hbT hs)) MemLp.zero⟩)
    (fun z _ ↦ hvL z) (fun k z _ ↦ hstep k z) l hl x (mem_univ x)

/-- One-sided dissipative `Set.univ` specialization of $L^\infty$ (`eLpNorm · ⊤`) error
propagation. -/
theorem eLpNorm_top_sub_optimalValueFun_univ_le_of_backward_error_dissipative
    [MeasureSpace E] [OpensMeasurableSpace E] {L : ℕ} {t : Fin (L + 1) → ℝ} {T C_f C_g δ : ℝ}
    {vHat : Fin (L + 1) → E → ℝ} (ht0_nn : 0 ≤ t 0) (ht_mono : Monotone t)
    (ht_last : t (Fin.last L) = T) (hf_cont : Continuous (Function.uncurry f))
    (hg_cont : Continuous (Function.uncurry g))
    (hlip_f : ∀ R₀ : ℝ, ∃ L_f : ℝ, 0 ≤ L_f ∧ ∀ s ∈ Icc (t 0) T, ∀ z₁ ∈ Metric.closedBall (0 : E)
      R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ‖f s z₁ - f s z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hlip_g : ∀ R₀ : ℝ, ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ s ∈ Icc (t 0) T, ∀ z₁ ∈ Metric.closedBall (0 : E)
      R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ‖g s z₁ - g s z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hdiss_f : ∀ s ∈ Icc (t 0) T, ∀ z : E, ⟪z, f s z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_bdd : ∀ s ∈ Icc (t 0) T, ∀ z : E, ‖g s z‖ ≤ C_g)
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hcT_cont : Continuous c_T)
    (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z, 0 ≤ c s z) (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U,
      0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (range c_T))
    (hvL : ∀ x : E, vHat (Fin.last L) x = c_T x)
    (hvHat_meas : ∀ k : Fin L, AEStronglyMeasurable (vHat k.castSucc) (volume.restrict Set.univ))
    (hstep : ∀ (k : Fin L) (x : E), |localBellmanValue f g Set.univ c R (vHat k.succ)
      (t k.castSucc) (t k.succ) x - vHat k.castSucc x| ≤ δ) (l : ℕ) (hl : l ≤ L) :
    eLpNorm (fun x ↦ vHat ⟨L - l, by omega⟩ x -
      optimalValueFun f g Set.univ c R c_T T (t ⟨L - l, by omega⟩) x)
      ⊤ (volume.restrict Set.univ) ≤ ENNReal.ofReal ((l : ℝ) * δ) :=
  eLpNorm_top_restrict_le_of_forall_abs_le MeasurableSet.univ
    (aestronglyMeasurable_sub_optimalValueFun_univ ht_last hvL hvHat_meas (fun k ↦ by
      have ht0 := ht_mono (Fin.zero_le k.castSucc); have hsub := Icc_subset_Icc_left (b := T) ht0
      exact (upperSemicontinuous_optimalValueFun_univ_of_dissipative ⟨ht0_nn.trans ht0,
        ht_last ▸ ht_mono (Fin.le_last _)⟩ hf_cont hg_cont
        (fun R₀ ↦ let ⟨L₀, hL0, hL⟩ := hlip_f R₀; ⟨L₀, hL0, fun s hs ↦ hL s (hsub hs)⟩)
        (fun R₀ ↦ let ⟨L₀, hL0, hL⟩ := hlip_g R₀; ⟨L₀, hL0, fun s hs ↦ hL s (hsub hs)⟩)
        (fun s hs ↦ hdiss_f s (hsub hs)) (fun s hs ↦ hg_bdd s (hsub hs)) hc_cont hR_cont
        hcT_cont (fun s hs ↦ hc_nn s (hsub hs)) (fun s hs ↦ hR_psd s (hsub hs))
        hcT_bdd).measurable.aestronglyMeasurable) l hl)
    fun x _ ↦ abs_sub_optimalValueFun_univ_le_of_backward_error_dissipative ht_mono ht_last
      hf_cont hg_cont hlip_f hlip_g hdiss_f hg_bdd hc_cont hR_cont hc_nn hR_psd hcT_bdd hvL
      hstep l hl x
end DissipativeGrid

section EquidistantGridAndSharpness
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
  {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ}

private lemma equidistant_grid_backward_eq {L l : ℕ} {τ T : ℝ} (hLτ : (L : ℝ) * τ = T)
    (hl : l ≤ L) : ((L - l : ℕ) : ℝ) * τ = T - (l : ℝ) * τ := by rw [Nat.cast_sub hl]; linarith

/-- **Equidistant-grid backward error propagation (pointwise form)**: for $t_i = i \tau$ with
$\tau \ge 0$ and $L \tau = T$, $|\hat v_{L - l}(x) - v^*(T - l \tau, x)| \le l \delta$. -/
theorem abs_sub_optimalValueFun_equidistant_le {L : ℕ} {τ T δ : ℝ} {vHat : Fin (L + 1) → E → ℝ}
    (hτ : 0 ≤ τ) (hLτ : (L : ℝ) * τ = T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc 0 T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc 0 T)) (hc_nn : ∀ s ∈ Icc 0 T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc 0 T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω,
      ∃ u y, IsAdmissibleControlTrajOn f g Ω a b z u y)
    (hvL : ∀ x ∈ Ω, vHat (Fin.last L) x = c_T x)
    (hstep : ∀ (k : Fin L), ∀ x ∈ Ω, |localBellmanValue f g Ω c R (vHat k.succ)
      ((k.castSucc : ℝ) * τ) ((k.succ : ℝ) * τ) x - vHat k.castSucc x| ≤ δ) :
    ∀ (l : ℕ) (hl : l ≤ L), ∀ x ∈ Ω,
      |vHat ⟨L - l, by omega⟩ x - optimalValueFun f g Ω c R c_T T (T - (l : ℝ) * τ) x| ≤
        (l : ℝ) * δ := fun l hl x hx ↦ by
  let t : Fin (L + 1) → ℝ := fun i ↦ (i : ℝ) * τ; rw [← equidistant_grid_backward_eq hLτ hl]
  exact abs_sub_optimalValueFun_le_of_backward_error (fun _ _ h ↦ mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h) hτ) (by simpa [t] using hLτ) (by simpa [t] using hc_cont)
    (by simpa [t] using hR_cont) (by simpa [t] using hc_nn) (by simpa [t] using hR_psd) hcT_bdd
    (by simpa [t] using hreach) hvL hstep l hl x hx

/-- **Equidistant-grid $L^\infty(\Omega)$ (`eLpNorm · ⊤`) backward error propagation**. -/
theorem eLpNorm_top_sub_optimalValueFun_equidistant_le [MeasureSpace E] {L : ℕ}
    {τ T δ : ℝ} {vHat : Fin (L + 1) → E → ℝ} (hΩ : MeasurableSet Ω) (hτ : 0 ≤ τ)
    (hLτ : (L : ℝ) * τ = T) (hc_cont : ContinuousOn (Function.uncurry c) (Icc 0 T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc 0 T)) (hc_nn : ∀ s ∈ Icc 0 T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc 0 T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω,
      ∃ u y, IsAdmissibleControlTrajOn f g Ω a b z u y)
    (hvL : ∀ x ∈ Ω, vHat (Fin.last L) x = c_T x)
    (hstep : ∀ (k : Fin L), ∀ x ∈ Ω, |localBellmanValue f g Ω c R (vHat k.succ)
      ((k.castSucc : ℝ) * τ) ((k.succ : ℝ) * τ) x - vHat k.castSucc x| ≤ δ)
    (hmeas : ∀ (l : ℕ) (hl : l ≤ L), AEStronglyMeasurable (fun x ↦ vHat ⟨L - l, by omega⟩ x -
      optimalValueFun f g Ω c R c_T T (T - (l : ℝ) * τ) x) (volume.restrict Ω)) :
    ∀ (l : ℕ) (hl : l ≤ L), eLpNorm (fun x ↦ vHat ⟨L - l, by omega⟩ x -
      optimalValueFun f g Ω c R c_T T (T - (l : ℝ) * τ) x) ⊤ (volume.restrict Ω) ≤
      ENNReal.ofReal ((l : ℝ) * δ) := fun l hl ↦
  eLpNorm_top_restrict_le_of_forall_abs_le hΩ (hmeas l hl) (abs_sub_optimalValueFun_equidistant_le
    hτ hLτ hc_cont hR_cont hc_nn hR_psd hcT_bdd hreach hvL hstep l hl)

/-- Shifted backward Bellman sequence on `EuclideanSpace ℝ (Fin 2)` adding bias $\delta$. -/
noncomputable def shiftedBackwardIntegratorSeq (L : ℕ) (τ T δ : ℝ) (i : Fin (L + 1))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  optimalValueFun 0 (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) Set.univ 0
    (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) T ((i : ℝ) * τ) x + ((L - i.1 : ℕ) : ℝ) * δ
/-- Function-level unfolding of `shiftedBackwardIntegratorSeq`. -/
theorem shiftedBackwardIntegratorSeq_def (L : ℕ) (τ T δ : ℝ) (i : Fin (L + 1)) :
    shiftedBackwardIntegratorSeq L τ T δ i = fun x ↦ optimalValueFun 0 (fun _ _ ↦
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) Set.univ 0 (fun _ ↦
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖z‖ ^ 2) T ((i : ℝ) * τ) x + ((L - i.1 : ℕ) : ℝ) * δ := by rfl
@[simp, grind =] theorem shiftedBackwardIntegratorSeq_apply (L : ℕ) (τ T δ : ℝ) (i : Fin (L + 1))
    (x : EuclideanSpace ℝ (Fin 2)) : shiftedBackwardIntegratorSeq L τ T δ i x =
      optimalValueFun 0 (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) Set.univ 0
        (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (fun z : EuclideanSpace ℝ
        (Fin 2) ↦ ‖z‖ ^ 2) T ((i : ℝ) * τ) x + ((L - i.1 : ℕ) : ℝ) * δ := by rfl

/-- **Linear-growth sharpness witness on `EuclideanSpace ℝ (Fin 2)`**:
`shiftedBackwardIntegratorSeq` satisfies $\hat v_L(x) = \|x\|^2$, exact stepwise residual
$\delta$, and attains $|\hat v_{L - l}(x) - v^*(T - l \tau, x)| = l \delta$ for $0 \le l \le L$.
-/
theorem abs_shiftedBackwardIntegrator_sub_optimalValueFun_eq {L : ℕ} {τ T δ : ℝ}
    (hτ : 0 ≤ τ) (hLτ : (L : ℝ) * τ = T) (hδ : 0 ≤ δ) :
    (∀ x : EuclideanSpace ℝ (Fin 2),
      shiftedBackwardIntegratorSeq L τ T δ (Fin.last L) x = ‖x‖ ^ 2) ∧
    (∀ (k : Fin L) (x : EuclideanSpace ℝ (Fin 2)),
      |localBellmanValue 0 (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          Set.univ 0 (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          (shiftedBackwardIntegratorSeq L τ T δ k.succ) ((k.castSucc : ℝ) * τ)
          ((k.succ : ℝ) * τ) x - shiftedBackwardIntegratorSeq L τ T δ k.castSucc x| = δ) ∧
    (∀ (l : ℕ) (hl : l ≤ L) (x : EuclideanSpace ℝ (Fin 2)),
      |shiftedBackwardIntegratorSeq L τ T δ ⟨L - l, by omega⟩ x -
        optimalValueFun 0 (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          Set.univ 0 (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) T (T - (l : ℝ) * τ) x| =
        (l : ℝ) * δ) := by
  let E2 := EuclideanSpace ℝ (Fin 2); let idE2 := ContinuousLinearMap.id ℝ E2
  let f0 : ℝ → E2 → E2 := 0; let g0 : ℝ → E2 → (E2 →L[ℝ] E2) := fun _ _ ↦ idE2
  let c0 : ℝ → E2 → ℝ := 0; let R0 : ℝ → (E2 →L[ℝ] E2) := fun _ ↦ idE2
  let cT0 : E2 → ℝ := fun z ↦ ‖z‖ ^ 2; let vOpt := optimalValueFun f0 g0 Set.univ c0 R0 cT0 T
  have htraj {a b : ℝ} (hab : a ≤ b) (z : E2) : ∃ y, IsAdmissibleControlTrajOn f0 g0 Set.univ a b
      z 0 y := exists_admissibleControlTrajOn_univ (L_f := 0) (L_g := 0) hab z continuous_const
    continuous_const (fun _ _ _ _ ↦ by simp [f0]) (fun _ _ _ _ ↦ by simp [g0]) MemLp.zero
  have hid : ∀ s ∈ Icc (0 : ℝ) T, ∀ v : E2, 0 ≤ ⟪v, R0 s v⟫_ℝ := fun _ _ v ↦ by simp [R0, idE2]
  refine ⟨fun x ↦ by simp [shiftedBackwardIntegratorSeq_apply, hLτ], fun k x ↦ ?_,
    fun l hl x ↦ ?_⟩
  · have htk : (k.castSucc : ℝ) * τ ≤ (k.succ : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.castSucc_le_succ) hτ
    have htT : (k.succ : ℝ) * τ ≤ T :=
      hLτ ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fin.le_last k.succ)) hτ
    have h0k : 0 ≤ (k.castSucc : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ
    have h0k1 : 0 ≤ (k.succ : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ
    have hne : (admissibleCostSet f0 g0 Set.univ c0 R0 (vOpt ((k.succ : ℝ) * τ))
        ((k.castSucc : ℝ) * τ) ((k.succ : ℝ) * τ) x).Nonempty :=
      nonempty_admissibleCostSet_iff.mpr ⟨0, htraj htk x⟩
    have hbdd := bddBelow_admissibleCostSet x (f := f0) (g := g0) (Ω := Set.univ) (c := c0)
      (R := R0) (ψ := vOpt ((k.succ : ℝ) * τ)) (t₀ := (k.castSucc : ℝ) * τ)
      (t₁ := (k.succ : ℝ) * τ) (fun _ _ _ _ ↦ le_rfl)
      (fun s hs ↦ hid s ⟨h0k.trans hs.1, hs.2.trans htT⟩)
      ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ optimalValueFun_nonneg (nonempty_admissibleCostSet_iff.mpr
        ⟨0, htraj htT z⟩) (fun _ _ _ _ ↦ le_rfl) (fun s hs ↦ hid s ⟨h0k1.trans hs.1, hs.2⟩)
        fun w _ ↦ sq_nonneg ‖w‖⟩
    have hdpp := optimalValueFun_eq_localBellmanValue_univ (L_f := 0) (L_g := 0) htk htT x
      (f := f0) (g := g0) (c := c0) (R := R0) (c_T := cT0) continuous_const continuous_const
      (fun _ _ _ _ ↦ by simp [f0]) (fun _ _ _ _ ↦ by simp [g0]) continuous_const continuous_const
      (fun _ _ _ ↦ le_rfl) (fun s hs ↦ hid s ⟨h0k.trans hs.1, hs.2⟩)
      ⟨0, by rintro _ ⟨z, rfl⟩; exact sq_nonneg ‖z‖⟩
    rw [shiftedBackwardIntegratorSeq_def, shiftedBackwardIntegratorSeq_apply]
    change |localBellmanValue f0 g0 Set.univ c0 R0 (fun z ↦ vOpt ((k.succ : ℝ) * τ) z +
        ((L - (k.1 + 1) : ℕ) : ℝ) * δ) ((k.castSucc : ℝ) * τ) ((k.succ : ℝ) * τ) x -
      (vOpt ((k.castSucc : ℝ) * τ) x + ((L - k.1 : ℕ) : ℝ) * δ)| = δ
    rw [localBellmanValue_add_const hne hbdd (((L - (k.1 + 1) : ℕ) : ℝ) * δ), ← hdpp,
      show L - k.1 = (L - (k.1 + 1)) + 1 by omega]
    dsimp only [vOpt]; push_cast; ring_nf; rw [abs_neg, abs_of_nonneg hδ]
  · rw [shiftedBackwardIntegratorSeq_apply, show L - (L - l) = l by omega,
      equidistant_grid_backward_eq hLτ hl]
    change |vOpt (T - (l : ℝ) * τ) x + (l : ℝ) * δ - vOpt (T - (l : ℝ) * τ) x| = (l : ℝ) * δ
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg l) hδ)]
end EquidistantGridAndSharpness
end BackwardErrorPropagation

/-! ### 3. Finite-Dimensional Ansatz Space $L^2([a, b]^d) \to L^\infty([a, b]^d)$ Bridge -/

section FiniteDimensionalBoxBridge

private lemma aestronglyMeasurable_sub_optimalValueFun_closedBox {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {d L : ℕ} {a b τ T : ℝ} {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ} {vHat : Fin (L + 1) → E → ℝ}
    {ι : (Fin d → ℝ) → E} (hLτ : (L : ℝ) * τ = T) (hτ : 0 ≤ τ)
    (hι_mem : ∀ z ∈ MixedBox.closedBox d a b, ι z ∈ Ω)
    (hvL : ∀ x ∈ Ω, vHat (Fin.last L) x = c_T x) (hvHat_cont : ∀ k : Fin L,
      ContinuousOn (fun z ↦ vHat k.castSucc (ι z)) (MixedBox.closedBox d a b))
    (hvOpt_meas : ∀ s ∈ Icc 0 T, AEStronglyMeasurable (fun z ↦ optimalValueFun f g Ω c R c_T T s
      (ι z)) (volume.restrict (MixedBox.closedBox d a b))) {m : ℕ} (hm : m ≤ L) :
    AEStronglyMeasurable (fun z ↦ vHat ⟨L - m, by omega⟩ (ι z) - optimalValueFun f g Ω c R c_T T
      (T - (m : ℝ) * τ) (ι z)) (volume.restrict (MixedBox.closedBox d a b)) := by
  rcases Nat.eq_zero_or_pos m with rfl | _
  · refine (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Fin d → ℝ ↦ (0 : ℝ))
        _).congr ?_
    filter_upwards [ae_restrict_mem (MixedBox.measurableSet_closedBox d a b)] with z hz
    rw [show (⟨L - 0, by omega⟩ : Fin (L + 1)) = Fin.last L from Fin.ext (by simp), hvL _
      (hι_mem z hz), Nat.cast_zero, zero_mul, sub_zero, optimalValueFun_self f g c R c_T T
      (hι_mem z hz), sub_self]
  · have htm_mem : T - (m : ℝ) * τ ∈ Icc 0 T := by
      rw [← equidistant_grid_backward_eq hLτ hm]
      exact ⟨by positivity, hLτ ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hτ⟩
    exact ((hvHat_cont ⟨L - m, by omega⟩).aestronglyMeasurable
      (MixedBox.measurableSet_closedBox d a b)).sub (hvOpt_meas _ htm_mem)

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- **Finite-dimensional ansatz $L^2([a, b]^d) \to L^\infty([a, b]^d)$ backward error
propagation**: yields $C_{\mathrm{norm}} > 0$ depending only on $(a, b, W)$ with $L^\infty$ bound
$l (C_{\mathrm{norm}} \varepsilon_{L^2} + \varepsilon_{\mathrm{approx}})$. -/
theorem exists_eLpNorm_top_sub_optimalValueFun_closedBox_le_of_l2 {d : ℕ} {a b : ℝ} (hab : a < b)
    (W : Submodule ℝ ((Fin d → ℝ) → ℝ)) [FiniteDimensional ℝ W]
    (hW_cont : ∀ g ∈ W, ContinuousOn g (MixedBox.closedBox d a b)) :
    ∃ C_norm : ℝ, 0 < C_norm ∧ ∀ {L : ℕ} {f : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
      {g : ℝ → (Fin d → ℝ) → (U →L[ℝ] (Fin d → ℝ))} {c : ℝ → (Fin d → ℝ) → ℝ}
      {R : ℝ → (U →L[ℝ] U)} {c_T : (Fin d → ℝ) → ℝ} {τ T ε_L2 ε_approx : ℝ}
      {vHat : Fin (L + 1) → (Fin d → ℝ) → ℝ} {w : Fin L → (Fin d → ℝ) → ℝ}, 0 ≤ τ →
      (L : ℝ) * τ = T → ContinuousOn (Function.uncurry c) (Icc 0 T ×ˢ MixedBox.closedBox d a b) →
      ContinuousOn R (Icc 0 T) → (∀ s ∈ Icc 0 T, ∀ z ∈ MixedBox.closedBox d a b, 0 ≤ c s z) →
      (∀ s ∈ Icc 0 T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) → BddBelow (c_T '' MixedBox.closedBox d a b) →
      (∀ ⦃t₀ t₁ : ℝ⦄, 0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ T → ∀ z ∈ MixedBox.closedBox d a b, ∃ u y,
        IsAdmissibleControlTrajOn f g (MixedBox.closedBox d a b) t₀ t₁ z u y) →
      (∀ s ∈ Icc 0 T, AEStronglyMeasurable (optimalValueFun f g (MixedBox.closedBox d a b) c R c_T
        T s) (volume.restrict (MixedBox.closedBox d a b))) →
      (∀ x ∈ MixedBox.closedBox d a b, vHat (Fin.last L) x = c_T x) →
      (∀ k : Fin L, vHat k.castSucc ∈ W) → (∀ k : Fin L, w k ∈ W) →
      (∀ k : Fin L, Real.sqrt (∫ x in MixedBox.closedBox d a b,
        (vHat k.castSucc x - w k x) ^ 2) ≤ ε_L2) →
      (∀ k : Fin L, ∀ x ∈ MixedBox.closedBox d a b, |w k x - localBellmanValue f g
        (MixedBox.closedBox d a b) c R (vHat k.succ) ((k.castSucc : ℝ) * τ) ((k.succ : ℝ) * τ) x|
        ≤ ε_approx) → ∀ (l : ℕ) (hl : l ≤ L),
        (∀ x ∈ MixedBox.closedBox d a b, |vHat ⟨L - l, by omega⟩ x - optimalValueFun f g
          (MixedBox.closedBox d a b) c R c_T T (T - (l : ℝ) * τ) x| ≤
          (l : ℝ) * (C_norm * ε_L2 + ε_approx)) ∧ eLpNorm (fun x ↦ vHat ⟨L - l, by omega⟩ x -
          optimalValueFun f g (MixedBox.closedBox d a b) c R c_T T (T - (l : ℝ) * τ) x)
          ⊤ (volume.restrict (MixedBox.closedBox d a b)) ≤
          ENNReal.ofReal ((l : ℝ) * (C_norm * ε_L2 + ε_approx)) := by
  obtain ⟨C_norm, hC_pos, hC_norm⟩ :=
    MixedBox.exists_abs_le_l2_of_finiteDimensional_closedBox hab W hW_cont
  refine ⟨C_norm, hC_pos, fun {L f g c R c_T τ T ε_L2 ε_approx vHat w}
      hτ hLτ hc hR hc_nn hR_psd hcT hreach hm hvL hvHat hw hL2 hap l hl ↦ ?_⟩
  have hstep : ∀ (k : Fin L), ∀ x ∈ MixedBox.closedBox d a b, |localBellmanValue f g
      (MixedBox.closedBox d a b) c R (vHat k.succ) ((k.castSucc : ℝ) * τ) ((k.succ : ℝ) * τ) x -
      vHat k.castSucc x| ≤ C_norm * ε_L2 + ε_approx := fun k x hx ↦ by
    rw [abs_sub_comm]; exact (abs_sub_le (vHat k.castSucc x) (w k x) _).trans (add_le_add
      ((hC_norm _ (W.sub_mem (hvHat k) (hw k)) x hx).trans (mul_le_mul_of_nonneg_left (hL2 k)
        hC_pos.le)) (hap k x hx))
  exact ⟨abs_sub_optimalValueFun_equidistant_le hτ hLτ hc hR hc_nn hR_psd hcT hreach hvL hstep l
    hl, eLpNorm_top_sub_optimalValueFun_equidistant_le (MixedBox.measurableSet_closedBox d a b) hτ
    hLτ hc hR hc_nn hR_psd hcT hreach hvL hstep (fun m mh ↦
      aestronglyMeasurable_sub_optimalValueFun_closedBox hLτ hτ (fun _ hz ↦ hz) hvL
        (fun k ↦ hW_cont _ (hvHat k)) hm mh) l hl⟩

/-- Exact-ansatz specialization ($\tilde v_k \in W$, so $\varepsilon_{\mathrm{approx}} = 0$) of
`exists_eLpNorm_top_sub_optimalValueFun_closedBox_le_of_l2`. -/
theorem exists_eLpNorm_top_sub_optimalValueFun_closedBox_le_of_l2_exactAnsatz {d : ℕ} {a b : ℝ}
    (hab : a < b) (W : Submodule ℝ ((Fin d → ℝ) → ℝ)) [FiniteDimensional ℝ W]
    (hW_cont : ∀ g ∈ W, ContinuousOn g (MixedBox.closedBox d a b)) :
    ∃ C_norm : ℝ, 0 < C_norm ∧ ∀ {L : ℕ} {f : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
      {g : ℝ → (Fin d → ℝ) → (U →L[ℝ] (Fin d → ℝ))} {c : ℝ → (Fin d → ℝ) → ℝ}
      {R : ℝ → (U →L[ℝ] U)} {c_T : (Fin d → ℝ) → ℝ} {τ T ε_L2 : ℝ}
      {vHat : Fin (L + 1) → (Fin d → ℝ) → ℝ}, 0 ≤ τ → (L : ℝ) * τ = T →
      ContinuousOn (Function.uncurry c) (Icc 0 T ×ˢ MixedBox.closedBox d a b) →
      ContinuousOn R (Icc 0 T) → (∀ s ∈ Icc 0 T, ∀ z ∈ MixedBox.closedBox d a b, 0 ≤ c s z) →
      (∀ s ∈ Icc 0 T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) → BddBelow (c_T '' MixedBox.closedBox d a b) →
      (∀ ⦃t₀ t₁ : ℝ⦄, 0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ T → ∀ z ∈ MixedBox.closedBox d a b, ∃ u y,
        IsAdmissibleControlTrajOn f g (MixedBox.closedBox d a b) t₀ t₁ z u y) →
      (∀ s ∈ Icc 0 T, AEStronglyMeasurable (optimalValueFun f g (MixedBox.closedBox d a b) c R c_T
        T s) (volume.restrict (MixedBox.closedBox d a b))) →
      (∀ x ∈ MixedBox.closedBox d a b, vHat (Fin.last L) x = c_T x) →
      (∀ k : Fin L, vHat k.castSucc ∈ W) → (∀ k : Fin L, localBellmanValue f g
        (MixedBox.closedBox d a b) c R (vHat k.succ) ((k.castSucc : ℝ) * τ) ((k.succ : ℝ) * τ) ∈
        W) → (∀ k : Fin L, Real.sqrt (∫ x in MixedBox.closedBox d a b, (vHat k.castSucc x -
        localBellmanValue f g (MixedBox.closedBox d a b) c R (vHat k.succ)
          ((k.castSucc : ℝ) * τ) ((k.succ : ℝ) * τ) x) ^ 2) ≤ ε_L2) →
      ∀ (l : ℕ) (hl : l ≤ L), eLpNorm (fun x ↦ vHat ⟨L - l, by omega⟩ x -
        optimalValueFun f g (MixedBox.closedBox d a b) c R c_T T (T - (l : ℝ) * τ) x)
        ⊤ (volume.restrict (MixedBox.closedBox d a b)) ≤
        ENNReal.ofReal ((l : ℝ) * (C_norm * ε_L2)) := by
  obtain ⟨C_norm, hC_pos, hmain⟩ :=
    exists_eLpNorm_top_sub_optimalValueFun_closedBox_le_of_l2 (U := U) hab W hW_cont
  exact ⟨C_norm, hC_pos, fun {L f g c R c_T τ T ε_L2 vHat}
      hτ hLτ hc hR hc_nn hR_psd hcT hreach hm hvL hvHat htilde hL2 l hl ↦ by
    simpa only [add_zero] using (hmain (ε_approx := 0) (w := fun k ↦ localBellmanValue f g
      (MixedBox.closedBox d a b) c R (vHat k.succ) ((k.castSucc : ℝ) * τ) ((k.succ : ℝ) * τ))
      hτ hLτ hc hR hc_nn hR_psd hcT hreach hm hvL hvHat htilde hL2 (fun _ _ _ ↦ by simp) l hl).2⟩
end FiniteDimensionalBoxBridge

/-! ### 4. Discrete Local Policy Iteration (`\eqref{eq:discrete_pol_it}`) -/

section DiscretePolicyIteration

section DiscretePolicyLoss
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {J : ℕ} (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U))
  (α : ℝ → E → U) (vHatNext : E → ℝ) (t_l t_next : ℝ) (samples : Fin J → E)

/-- Empirical Monte-Carlo least-squares loss for discrete local policy iteration
(`\eqref{eq:discrete_pol_it}`). -/
noncomputable def discretePolicyEmpiricalLoss (v : E → ℝ) : ℝ :=
  (1 / (J : ℝ)) * ∑ j : Fin J, (v (samples j) - ((∫ t in t_l..t_next, quadControlRunningCost c R t
    (closedLoopTrajectory f g α t_l t_next (samples j) t) (α t (closedLoopTrajectory f g α t_l
    t_next (samples j) t))) + vHatNext (closedLoopStateFlow f g α (t_next - t_l) t_l
    (samples j)))) ^ 2
/-- Function-level unfolding of `discretePolicyEmpiricalLoss`. -/
theorem discretePolicyEmpiricalLoss_def :
    discretePolicyEmpiricalLoss f g c R α vHatNext t_l t_next samples = fun v ↦ (1 / (J : ℝ)) *
      ∑ j : Fin J, (v (samples j) - ((∫ t in t_l..t_next, quadControlRunningCost c R t
        (closedLoopTrajectory f g α t_l t_next (samples j) t) (α t (closedLoopTrajectory f g α
        t_l t_next (samples j) t))) + vHatNext (closedLoopStateFlow f g α (t_next - t_l) t_l
        (samples j)))) ^ 2 := by rfl
@[simp, grind =] theorem discretePolicyEmpiricalLoss_apply (v : E → ℝ) :
    discretePolicyEmpiricalLoss f g c R α vHatNext t_l t_next samples v = (1 / (J : ℝ)) *
      ∑ j : Fin J, (v (samples j) - ((∫ t in t_l..t_next, quadControlRunningCost c R t
        (closedLoopTrajectory f g α t_l t_next (samples j) t) (α t (closedLoopTrajectory f g α
        t_l t_next (samples j) t))) + vHatNext (closedLoopStateFlow f g α (t_next - t_l) t_l
        (samples j)))) ^ 2 := by rfl
/-- Nonnegativity of `discretePolicyEmpiricalLoss`. -/
theorem discretePolicyEmpiricalLoss_nonneg (v : E → ℝ) :
    0 ≤ discretePolicyEmpiricalLoss f g c R α vHatNext t_l t_next samples v :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Equivalence between `discretePolicyEmpiricalLoss` and `empiricalLeastSquaresLoss` against
`localPolicyEval`. -/
theorem discretePolicyEmpiricalLoss_eq_empiricalLeastSquaresLoss (v : E → ℝ) :
    discretePolicyEmpiricalLoss f g c R α vHatNext t_l t_next samples v =
      empiricalLeastSquaresLoss samples (localPolicyEval f g c R α vHatNext t_l t_next) v := by
  rw [discretePolicyEmpiricalLoss_apply, empiricalLeastSquaresLoss_apply]
  simp_rw [← localPolicyEval_eq_integral_add_flow]
end DiscretePolicyLoss

section DiscretePolicyStepAndSeq
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- One step of discrete local policy iteration (`\eqref{eq:discrete_pol_it}`). -/
def IsDiscretePolicyIterStep {J : ℕ} (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (c : ℝ → E → ℝ)
    (R : ℝ → (U →L[ℝ] U)) (vHatNext : E → ℝ) (t_l t_next : ℝ) (M : Set (E → ℝ))
    (samples : Fin J → E) (αCurr : ℝ → E → U) (vNext : E → ℝ) (αNext : ℝ → E → U) : Prop :=
  vNext ∈ M ∧ (∀ v ∈ M, discretePolicyEmpiricalLoss f g c R αCurr vHatNext t_l t_next samples
      vNext ≤ discretePolicyEmpiricalLoss f g c R αCurr vHatNext t_l t_next samples v) ∧
    αNext = policyIterGreedyUpdate g R (timeLinearInterp t_l t_next vNext vHatNext)
/-- Definitional unfolding of `IsDiscretePolicyIterStep`. -/
theorem isDiscretePolicyIterStep_def {J : ℕ} (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (vHatNext : E → ℝ) (t_l t_next : ℝ) (M : Set (E → ℝ))
    (samples : Fin J → E) (αCurr : ℝ → E → U) (vNext : E → ℝ) (αNext : ℝ → E → U) :
    IsDiscretePolicyIterStep f g c R vHatNext t_l t_next M samples αCurr vNext αNext =
      (vNext ∈ M ∧ (∀ v ∈ M, discretePolicyEmpiricalLoss f g c R αCurr vHatNext t_l t_next samples
        vNext ≤ discretePolicyEmpiricalLoss f g c R αCurr vHatNext t_l t_next samples v) ∧
      αNext = policyIterGreedyUpdate g R (timeLinearInterp t_l t_next vNext vHatNext)) := by rfl

section StepAccessors
variable {J : ℕ} {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
  {vHatNext : E → ℝ} {t_l t_next : ℝ} {M : Set (E → ℝ)} {samples : Fin J → E}
  {αCurr : ℝ → E → U} {vNext : E → ℝ} {αNext : ℝ → E → U}
@[simp, grind =] theorem isDiscretePolicyIterStep_iff : IsDiscretePolicyIterStep f g c R vHatNext
    t_l t_next M samples αCurr vNext αNext ↔ vNext ∈ M ∧ (∀ v ∈ M, discretePolicyEmpiricalLoss f g
      c R αCurr vHatNext t_l t_next samples vNext ≤ discretePolicyEmpiricalLoss f g c R αCurr
      vHatNext t_l t_next samples v) ∧ αNext = policyIterGreedyUpdate g R (timeLinearInterp t_l
      t_next vNext vHatNext) := Iff.rfl
/-- Ansatz membership projection for `IsDiscretePolicyIterStep`. -/
theorem IsDiscretePolicyIterStep.mem (h : IsDiscretePolicyIterStep f g c R vHatNext t_l t_next M
    samples αCurr vNext αNext) : vNext ∈ M := h.1
/-- ERM projection for `IsDiscretePolicyIterStep` onto `IsEmpiricalRiskMinimizerOn`. -/
theorem IsDiscretePolicyIterStep.isEmpiricalRiskMinimizerOn (h : IsDiscretePolicyIterStep f g c R
    vHatNext t_l t_next M samples αCurr vNext αNext) : IsEmpiricalRiskMinimizerOn M samples
    (localPolicyEval f g c R αCurr vHatNext t_l t_next) vNext := ⟨h.1, fun v hv ↦ by
  simpa only [discretePolicyEmpiricalLoss_eq_empiricalLeastSquaresLoss] using h.2.1 v hv⟩
/-- Policy-update projection for `IsDiscretePolicyIterStep`. -/
theorem IsDiscretePolicyIterStep.policy_eq (h : IsDiscretePolicyIterStep f g c R vHatNext t_l
    t_next M samples αCurr vNext αNext) :
    αNext = policyIterGreedyUpdate g R (timeLinearInterp t_l t_next vNext vHatNext) := h.2.2
end StepAccessors

/-- Existence of a discrete local policy iteration step for any linear subspace `W`. -/
theorem exists_isDiscretePolicyIterStep_submodule {J : ℕ} (f : ℝ → E → E)
    (g : ℝ → E → (U →L[ℝ] E)) (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (vHatNext : E → ℝ)
    (t_l t_next : ℝ) (W : Submodule ℝ (E → ℝ)) (samples : Fin J → E) (αCurr : ℝ → E → U) :
    ∃ vNext αNext, IsDiscretePolicyIterStep f g c R vHatNext t_l t_next (W : Set (E → ℝ))
      samples αCurr vNext αNext :=
  let ⟨v, hv, hm⟩ := exists_isEmpiricalRiskMinimizerOn_submodule W samples
    (localPolicyEval f g c R αCurr vHatNext t_l t_next)
  ⟨v, policyIterGreedyUpdate g R (timeLinearInterp t_l t_next v vHatNext), hv, fun _ hw ↦ by
    simpa [discretePolicyEmpiricalLoss_eq_empiricalLeastSquaresLoss] using hm _ hw, rfl⟩

/-- Exact recovery of `localPolicyEval` on `Ω` under ansatz membership and sample separation. -/
theorem IsDiscretePolicyIterStep.eq_localPolicyEval_of_mem {J : ℕ} {f : ℝ → E → E}
    {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {vHatNext : E → ℝ} {t_l t_next : ℝ} {M : Set (E → ℝ)} {samples : Fin J → E}
    {αCurr : ℝ → E → U} {vNext : E → ℝ} {αNext : ℝ → E → U}
    (hstep : IsDiscretePolicyIterStep f g c R vHatNext t_l t_next M samples αCurr vNext αNext)
    (hJ : 0 < J) (hmem : localPolicyEval f g c R αCurr vHatNext t_l t_next ∈ M)
    (hsep : ∀ v₁ ∈ M, ∀ v₂ ∈ M, (∀ j : Fin J, v₁ (samples j) = v₂ (samples j)) → EqOn v₁ v₂ Ω)
    {x : E} (hx : x ∈ Ω) : vNext x = localPolicyEval f g c R αCurr vHatNext t_l t_next x :=
  hsep _ hstep.mem _ hmem (hstep.isEmpiricalRiskMinimizerOn.eq_at_samples_of_mem hJ hmem) hx

/-- Exact recovery of `localBellmanValue` on `Ω` when `αCurr = optimalFeedbackLaw g R v`. -/
theorem IsDiscretePolicyIterStep.eq_localBellmanValue_of_mem {J : ℕ} {f : ℝ → E → E}
    {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {vHatNext : E → ℝ} {v : ℝ → E → ℝ} {t_l t_next ℓ₀ : ℝ} {M : Set (E → ℝ)}
    {samples : Fin J → E} {vNext : E → ℝ} {αNext : ℝ → E → U} (hstep : IsDiscretePolicyIterStep
      f g c R vHatNext t_l t_next M samples (optimalFeedbackLaw g R v) vNext αNext) (hJ : 0 < J)
    (hmem : localPolicyEval f g c R (optimalFeedbackLaw g R v) vHatNext t_l t_next ∈ M) (hsep : ∀
      v₁ ∈ M, ∀ v₂ ∈ M, (∀ j : Fin J, v₁ (samples j) = v₂ (samples j)) → EqOn v₁ v₂ Ω) (hc_cont :
      ContinuousOn (Function.uncurry c) (Icc t_l t_next ×ˢ Ω)) (hR_cont : ContinuousOn R (Icc t_l
      t_next)) (hR_symm : ∀ t ∈ Icc t_l t_next, ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀) (hR_coerc : ∀ t ∈ Icc t_l t_next, ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ)
    (hv_reg : ∀ t ∈ Icc t_l t_next, ∀ z ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry v) (t, z))
    (hhjb : ∀ t ∈ Icc t_l t_next, ∀ z ∈ Ω, -deriv (fun s ↦ v s z) t - ⟪gradient (v t) z,
      controlAffineRHS f g t z (optimalFeedbackLaw g R v t z)⟫_ℝ - quadControlRunningCost c R t z
      (optimalFeedbackLaw g R v t z) = 0) (hv_term : ∀ z ∈ Ω, v t_next z = vHatNext z) {x : E}
    (hx : x ∈ Ω) (hcl : IsClosedLoopTrajOn f g Ω (optimalFeedbackLaw g R v) t_l t_next x
      (closedLoopTrajectory f g (optimalFeedbackLaw g R v) t_l t_next x)) :
    vNext x = localBellmanValue f g Ω c R vHatNext t_l t_next x :=
  (hstep.eq_localPolicyEval_of_mem hJ hmem hsep hx).trans (localPolicyEval_eq_localBellmanValue
    hcl hc_cont hR_cont hR_symm hℓ₀ hR_coerc hv_reg hhjb hv_term)

/-- Discrete local policy iteration sequence `(vSeq, αSeq)` initialized at `α₀`. -/
def IsDiscretePolicyIterSeq {J : ℕ} (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (c : ℝ → E → ℝ)
    (R : ℝ → (U →L[ℝ] U)) (vHatNext : E → ℝ) (t_l t_next : ℝ) (M : Set (E → ℝ))
    (samples : Fin J → E) (α₀ : ℝ → E → U) (vSeq : ℕ → E → ℝ) (αSeq : ℕ → ℝ → E → U) : Prop :=
  αSeq 0 = α₀ ∧ ∀ k : ℕ, IsDiscretePolicyIterStep f g c R vHatNext t_l t_next M samples (αSeq k)
    (vSeq k) (αSeq (k + 1))
/-- Definitional unfolding of `IsDiscretePolicyIterSeq`. -/
theorem isDiscretePolicyIterSeq_def {J : ℕ} (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (vHatNext : E → ℝ) (t_l t_next : ℝ) (M : Set (E → ℝ))
    (samples : Fin J → E) (α₀ : ℝ → E → U) (vSeq : ℕ → E → ℝ) (αSeq : ℕ → ℝ → E → U) :
    IsDiscretePolicyIterSeq f g c R vHatNext t_l t_next M samples α₀ vSeq αSeq = (αSeq 0 = α₀ ∧
      ∀ k : ℕ, IsDiscretePolicyIterStep f g c R vHatNext t_l t_next M samples (αSeq k) (vSeq k)
        (αSeq (k + 1))) := by rfl
@[simp, grind =] theorem isDiscretePolicyIterSeq_iff {J : ℕ} {f : ℝ → E → E}
    {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {vHatNext : E → ℝ}
    {t_l t_next : ℝ} {M : Set (E → ℝ)} {samples : Fin J → E} {α₀ : ℝ → E → U}
    {vSeq : ℕ → E → ℝ} {αSeq : ℕ → ℝ → E → U} : IsDiscretePolicyIterSeq f g c R vHatNext
    t_l t_next M samples α₀ vSeq αSeq ↔ (αSeq 0 = α₀ ∧ ∀ k : ℕ, IsDiscretePolicyIterStep f g c R
      vHatNext t_l t_next M samples (αSeq k) (vSeq k) (αSeq (k + 1))) := Iff.rfl

/-- Existence of a discrete local policy iteration sequence for any linear subspace `W`. -/
theorem exists_isDiscretePolicyIterSeq_submodule {J : ℕ} (f : ℝ → E → E)
    (g : ℝ → E → (U →L[ℝ] E)) (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (vHatNext : E → ℝ)
    (t_l t_next : ℝ) (W : Submodule ℝ (E → ℝ)) (samples : Fin J → E) (α₀ : ℝ → E → U) :
    ∃ vSeq αSeq, IsDiscretePolicyIterSeq f g c R vHatNext t_l t_next (W : Set (E → ℝ))
      samples α₀ vSeq αSeq :=
  let s α := exists_isDiscretePolicyIterStep_submodule f g c R vHatNext t_l t_next W samples α
  let αSeq : ℕ → ℝ → E → U := Nat.rec α₀ fun _ α ↦ (s α).choose_spec.choose
  ⟨fun k ↦ (s (αSeq k)).choose, αSeq, rfl, fun k ↦ (s (αSeq k)).choose_spec.choose_spec⟩

/-- Exact recovery of `localPolicyEval` along `IsDiscretePolicyIterSeq` at step `k`. -/
theorem IsDiscretePolicyIterSeq.eq_localPolicyEval_of_mem {J : ℕ} {f : ℝ → E → E}
    {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {vHatNext : E → ℝ} {t_l t_next : ℝ} {M : Set (E → ℝ)} {samples : Fin J → E}
    {α₀ : ℝ → E → U} {vSeq : ℕ → E → ℝ} {αSeq : ℕ → ℝ → E → U}
    (hseq : IsDiscretePolicyIterSeq f g c R vHatNext t_l t_next M samples α₀ vSeq αSeq)
    (hJ : 0 < J) {k : ℕ} (hmem : localPolicyEval f g c R (αSeq k) vHatNext t_l t_next ∈ M)
    (hsep : ∀ v₁ ∈ M, ∀ v₂ ∈ M, (∀ j : Fin J, v₁ (samples j) = v₂ (samples j)) → EqOn v₁ v₂ Ω)
    {x : E} (hx : x ∈ Ω) : vSeq k x = localPolicyEval f g c R (αSeq k) vHatNext t_l t_next x :=
  (hseq.2 k).eq_localPolicyEval_of_mem hJ hmem hsep hx

/-- **Backward error propagation for discrete local policy iteration (pointwise exact-ansatz
form)**: $|\hat v_{L - l}(x) - v^*(t_{L - l}, x)| \le l \varepsilon_{\mathrm{pol}}$ on $\Omega$.
-/
theorem abs_sub_optimalValueFun_discretePolicyIter_le_of_mem {L J : ℕ} {f : ℝ → E → E}
    {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ}
    {t : Fin (L + 1) → ℝ} {T ε_pol : ℝ} {M : Set (E → ℝ)} {samples : Fin J → E}
    {vHat : Fin (L + 1) → E → ℝ} {αStep αNext : Fin L → ℝ → E → U} (ht_mono : Monotone t)
    (ht_last : t (Fin.last L) = T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc (t 0) T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc (t 0) T)) (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, t 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω, ∃ u y, IsAdmissibleControlTrajOn
      f g Ω a b z u y) (hvL : ∀ x ∈ Ω, vHat (Fin.last L) x = c_T x) (hJ : 0 < J) (hstep : ∀ k :
      Fin L, IsDiscretePolicyIterStep f g c R (vHat k.succ) (t k.castSucc) (t k.succ) M samples
      (αStep k) (vHat k.castSucc) (αNext k)) (hmem : ∀ k : Fin L, localPolicyEval f g c R
      (αStep k) (vHat k.succ) (t k.castSucc) (t k.succ) ∈ M) (hsep : ∀ v₁ ∈ M, ∀ v₂ ∈ M,
      (∀ j : Fin J, v₁ (samples j) = v₂ (samples j)) → EqOn v₁ v₂ Ω) (hpol : ∀ k : Fin L, ∀ x ∈ Ω,
      |localBellmanValue f g Ω c R (vHat k.succ) (t k.castSucc) (t k.succ) x - localPolicyEval f g
        c R (αStep k) (vHat k.succ) (t k.castSucc) (t k.succ) x| ≤ ε_pol) :
    ∀ (l : ℕ) (hl : l ≤ L), ∀ x ∈ Ω, |vHat ⟨L - l, by omega⟩ x -
      optimalValueFun f g Ω c R c_T T (t ⟨L - l, by omega⟩) x| ≤ (l : ℝ) * ε_pol :=
  abs_sub_optimalValueFun_le_of_backward_error ht_mono ht_last hc_cont hR_cont hc_nn hR_psd
    hcT_bdd hreach hvL fun k x hx ↦
      (hstep k).eq_localPolicyEval_of_mem hJ (hmem k) hsep hx ▸ hpol k x hx

/-- **$L^2([a, b]^d) \to L^\infty([a, b]^d)$ backward error propagation for discrete policy
iteration** on `EuclideanSpace ℝ (Fin d)` with rate
$l (C_{\mathrm{norm}} \varepsilon_{L^2} + \varepsilon_{\mathrm{approx}} +
\varepsilon_{\mathrm{pol}})$. -/
theorem exists_eLpNorm_top_sub_optimalValueFun_discretePolicyIter_closedBox_le {d : ℕ} {a b : ℝ}
    (hab : a < b) (W : Submodule ℝ ((Fin d → ℝ) → ℝ)) [FiniteDimensional ℝ W]
    (hW_cont : ∀ g ∈ W, ContinuousOn g (MixedBox.closedBox d a b)) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ω : Set E := {x : E | x.ofLp ∈ MixedBox.closedBox d a b}
    let M : Set (E → ℝ) := {v : E → ℝ | (fun z ↦ v (WithLp.toLp 2 z)) ∈ (W : Set _)}
    ∃ C_norm : ℝ, 0 < C_norm ∧ ∀ {L J : ℕ} {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
      {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ} {τ T ε_L2 ε_approx ε_pol : ℝ}
      {vHat : Fin (L + 1) → E → ℝ} {w : Fin L → (Fin d → ℝ) → ℝ} {samples : Fin L → Fin J → E}
      {αStep αNext : Fin L → ℝ → E → U}, 0 ≤ τ → (L : ℝ) * τ = T →
      ContinuousOn (Function.uncurry c) (Icc 0 T ×ˢ Ω) → ContinuousOn R (Icc 0 T) →
      (∀ s ∈ Icc 0 T, ∀ z ∈ Ω, 0 ≤ c s z) → (∀ s ∈ Icc 0 T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) →
      BddBelow (c_T '' Ω) → (∀ ⦃t₀ t₁ : ℝ⦄, 0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ T → ∀ z ∈ Ω,
        ∃ u y, IsAdmissibleControlTrajOn f g Ω t₀ t₁ z u y) →
      (∀ s ∈ Icc 0 T, AEStronglyMeasurable (fun z : Fin d → ℝ ↦
        optimalValueFun f g Ω c R c_T T s (WithLp.toLp 2 z))
        (volume.restrict (MixedBox.closedBox d a b))) → (∀ x ∈ Ω, vHat (Fin.last L) x = c_T x) →
      (∀ k : Fin L, IsDiscretePolicyIterStep f g c R (vHat k.succ) ((k.castSucc : ℝ) * τ)
        ((k.succ : ℝ) * τ) M (samples k) (αStep k) (vHat k.castSucc) (αNext k)) →
      (∀ k : Fin L, w k ∈ W) → (∀ k : Fin L, Real.sqrt (∫ z in MixedBox.closedBox d a b,
        (vHat k.castSucc (WithLp.toLp 2 z) - w k z) ^ 2) ≤ ε_L2) →
      (∀ k : Fin L, ∀ z ∈ MixedBox.closedBox d a b, |w k z - localPolicyEval f g c R (αStep k)
        (vHat k.succ) ((k.castSucc : ℝ) * τ) ((k.succ : ℝ) * τ) (WithLp.toLp 2 z)| ≤ ε_approx) →
      (∀ k : Fin L, ∀ x ∈ Ω, |localBellmanValue f g Ω c R (vHat k.succ) ((k.castSucc : ℝ) * τ)
        ((k.succ : ℝ) * τ) x - localPolicyEval f g c R (αStep k) (vHat k.succ)
        ((k.castSucc : ℝ) * τ) ((k.succ : ℝ) * τ) x| ≤ ε_pol) → ∀ (l : ℕ) (hl : l ≤ L),
        (∀ x ∈ Ω, |vHat ⟨L - l, by omega⟩ x - optimalValueFun f g Ω c R c_T T (T - (l : ℝ) * τ) x|
          ≤ (l : ℝ) * (C_norm * ε_L2 + (ε_approx + ε_pol))) ∧
        eLpNorm (fun z : Fin d → ℝ ↦ vHat ⟨L - l, by omega⟩ (WithLp.toLp 2 z) -
          optimalValueFun f g Ω c R c_T T (T - (l : ℝ) * τ) (WithLp.toLp 2 z))
          ⊤ (volume.restrict (MixedBox.closedBox d a b)) ≤
          ENNReal.ofReal ((l : ℝ) * (C_norm * ε_L2 + (ε_approx + ε_pol))) := by
  intro E Ω M
  obtain ⟨C_norm, hC_pos, hC_norm⟩ :=
    MixedBox.exists_abs_le_l2_of_finiteDimensional_closedBox hab W hW_cont
  refine ⟨C_norm, hC_pos, fun {L J f g c R c_T τ T ε_L2 ε_approx ε_pol vHat w samples αStep
      αNext} hτ hLτ hc hR hc_nn hR_psd hcT hreach hm hvL hstep hw hL2 hap hpol l hl ↦ ?_⟩
  have hpt := abs_sub_optimalValueFun_equidistant_le hτ hLτ hc hR hc_nn hR_psd hcT hreach hvL
    (fun k x hx ↦ by
      let ev := localPolicyEval f g c R (αStep k) (vHat k.succ)
        ((k.castSucc : ℝ) * τ) ((k.succ : ℝ) * τ)
      have hsup := (abs_sub_le (vHat k.castSucc (WithLp.toLp 2 x.ofLp)) (w k x.ofLp) _).trans
        (add_le_add ((hC_norm _ (W.sub_mem (hstep k).mem (hw k)) x.ofLp hx).trans
          (mul_le_mul_of_nonneg_left (hL2 k) hC_pos.le)) (hap k x.ofLp hx))
      rw [abs_sub_comm]; exact (abs_sub_le (vHat k.castSucc x) (ev x) _).trans
        ((add_le_add hsup (abs_sub_comm (ev x) _ ▸ hpol k x hx)).trans_eq (add_assoc _ _ _))) l hl
  exact ⟨hpt, eLpNorm_top_restrict_le_of_forall_abs_le (MixedBox.measurableSet_closedBox d a b)
    (aestronglyMeasurable_sub_optimalValueFun_closedBox (Ω := Ω) (ι := WithLp.toLp 2) hLτ hτ
      (fun _ hz ↦ hz) hvL (fun k ↦ hW_cont _ (hstep k).mem) hm hl) fun _ hz ↦ hpt _ hz⟩
end DiscretePolicyStepAndSeq

section DiscretePolicyWitness
private lemma localPolicyEval_integrator_of_hasDerivAt {z : EuclideanSpace ℝ (Fin 2)}
    {α : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hyc : ContinuousOn y (Icc 0 1)) (hy0 : y 0 = z)
    (hαy : ContinuousOn (fun t ↦ α t (y t)) (Icc 0 1))
    (hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (α t (y t)) t)
    (hα_cont : ContinuousOn (Function.uncurry α) (Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hα_lip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z₁ z₂, ‖α t z₁ - α t z₂‖ ≤ ‖z₁ - z₂‖) :
    localPolicyEval (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ _ ↦ ContinuousLinearMap.id ℝ _) (0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (fun _ ↦ ContinuousLinearMap.id ℝ _) α (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2)
      0 1 z = (∫ t in (0 : ℝ)..1, ‖α t (y t)‖ ^ 2) + ‖y 1‖ ^ 2 := by
  have : Fact (volume (Icc (0 : ℝ) 1) < ∞) := ⟨measure_Icc_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hαy
  have hy : IsClosedLoopTrajOn 0 (fun _ _ ↦ ContinuousLinearMap.id ℝ _) Set.univ α 0 1 z y :=
    isClosedLoopTrajOn_iff.mpr <| IsAdmissibleControlTrajOn.of_hasDerivAt zero_le_one hyc
      (fun _ _ ↦ mem_univ _) hy0 (MemLp.of_bound (hαy.aestronglyMeasurable measurableSet_Icc) M
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hM)))
      (hαy.integrableOn_Icc.congr_fun (fun _ _ ↦ by simp) measurableSet_Icc)
      fun t ht ↦ by simpa using hder t (Ioo_subset_Icc_self ht)
  have heq := hy.eq_on_closedLoopTrajectory (L_f := 0) (L_g := 0) (L_α := 1) continuousOn_const
    hα_cont (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    fun t ht z₁ z₂ ↦ by simpa using hα_lip t ht z₁ z₂
  rw [localPolicyEval_apply, policyStageCost_apply, ← bolzaStageCost_congr_ae zero_le_one
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun t ht ↦
      congrArg (α t) (heq ht))) heq, bolzaStageCost_apply]; simp [quadControlRunningCost_apply]

private lemma localPolicyEval_integrator_eval (z : EuclideanSpace ℝ (Fin 2)) :
    let E2 := EuclideanSpace ℝ (Fin 2); let idE2 := ContinuousLinearMap.id ℝ E2
    let cT : E2 → ℝ := fun w ↦ ‖w‖ ^ 2
    localPolicyEval 0 (fun _ _ ↦ idE2) 0 (fun _ ↦ idE2) 0 cT 0 1 z = ‖z‖ ^ 2 ∧
      localPolicyEval 0 (fun _ _ ↦ idE2) 0 (fun _ ↦ idE2) (fun _ w ↦ -w) cT 0 1 z =
        ((1 + Real.exp (-2)) / 2) * ‖z‖ ^ 2 ∧ localPolicyEval 0 (fun _ _ ↦ idE2) 0
        (fun _ ↦ idE2) (fun t w ↦ -(1 / (2 - t)) • w) cT 0 1 z = ‖z‖ ^ 2 / 2 := by
  intro E2 idE2 cT; refine ⟨?_, ?_, ?_⟩
  · rw [localPolicyEval_integrator_of_hasDerivAt continuousOn_const rfl continuousOn_const
      (fun t _ ↦ hasDerivAt_const t z) continuousOn_const fun _ _ _ _ ↦ by simp]; simp
  · have hyc : Continuous (fun t : ℝ ↦ Real.exp (-t) • z) := by fun_prop
    rw [localPolicyEval_integrator_of_hasDerivAt hyc.continuousOn (by simp) hyc.neg.continuousOn
      (fun t _ ↦ by simpa [neg_smul] using (hasDerivAt_neg t).exp.smul_const z)
      continuous_snd.neg.continuousOn fun _ _ _ _ ↦ by rw [neg_sub_neg, norm_sub_rev]]
    have hrun (t : ℝ) : ‖-(Real.exp (-t) • z)‖ ^ 2 = Real.exp (-2 * t) * ‖z‖ ^ 2 := by
      simp only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
        ← Real.exp_nat_mul]; ring_nf
    have hint : (∫ t in (0 : ℝ)..1, Real.exp (-2 * t)) = (1 - Real.exp (-2)) / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (((hasDerivAt_id' t).const_mul
        (-2)).exp.const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num; ring
    simp_rw [hrun, intervalIntegral.integral_mul_const, hint, show ‖Real.exp (-(1 : ℝ)) • z‖ ^ 2
      = Real.exp (-2) * ‖z‖ ^ 2 by simpa [norm_neg, mul_one] using hrun 1]; ring
  · let α : ℝ → E2 → E2 := fun t w ↦ -(1 / (2 - t)) • w
    let y : ℝ → E2 := fun t ↦ ((2 - t) / 2) • z
    have hαy (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : α t (y t) = -(1 / 2 : ℝ) • z := by
      dsimp only [α, y]; rw [smul_smul]; congr 1; field_simp [show 2 - t ≠ 0 by linarith [ht.2]]
    rw [localPolicyEval_integrator_of_hasDerivAt (α := α) (y := y) (by fun_prop) (by simp [y])
      ((continuousOn_const (c := -(1 / 2 : ℝ) • z)).congr hαy)
      (fun t ht ↦ by
        rw [hαy t ht]
        exact ((((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).div_const 2).congr_deriv
          (by ring)).smul_const z)
      (((continuousOn_const.div (continuousOn_const.sub continuousOn_fst) fun p hp ↦
        sub_ne_zero.mpr (by change 2 ≠ p.1; linarith [hp.1.2])).neg).smul continuousOn_snd)
      fun t ht z₁ z₂ ↦ by
        dsimp only [α]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, one_div,
          abs_of_pos (inv_pos.mpr (by linarith [ht.2]))]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith [ht.2]))]
    have hrun (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : ‖α t (y t)‖ ^ 2 = ‖z‖ ^ 2 / 4 := by
      rw [uIcc_of_le zero_le_one] at ht; rw [hαy t ht, norm_smul, Real.norm_eq_abs]; norm_num
      ring
    have hy1 : ‖y 1‖ ^ 2 = ‖z‖ ^ 2 / 4 := by
      dsimp [y]; rw [norm_smul, Real.norm_eq_abs]; norm_num; ring
    rw [intervalIntegral.integral_congr hrun, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, one_mul, hy1]; ring

/-- **Concrete `EuclideanSpace ℝ (Fin 2)` discrete local policy iteration witness**: with
quadratic-plus-constant span `W` and separating sample set `{0, e₀}` on `[0, 1]`, discrete
policy iteration exists, strictly improves from `α₀ = 0`, and starting at
`αOpt(t, z) = -(1 / (2 - t)) • z` recovers `optimalValueFun f g Set.univ c R c_T 1 0 x =
‖x‖^2 / 2`. -/
theorem discretePolicyIter_integrator_euclidean_fin2_witness :
    let E2 := EuclideanSpace ℝ (Fin 2); let idE2 : E2 →L[ℝ] E2 := ContinuousLinearMap.id ℝ E2
    let f : ℝ → E2 → E2 := 0; let g : ℝ → E2 → (E2 →L[ℝ] E2) := fun _ _ ↦ idE2
    let c : ℝ → E2 → ℝ := 0; let R : ℝ → (E2 →L[ℝ] E2) := fun _ ↦ idE2
    let c_T : E2 → ℝ := fun z ↦ ‖z‖ ^ 2; let αOpt : ℝ → E2 → E2 := fun t z ↦ -(1 / (2 - t)) • z
    let W : Submodule ℝ (E2 → ℝ) :=
      Submodule.span ℝ {fun _ : E2 ↦ (1 : ℝ), fun z : E2 ↦ ‖z‖ ^ 2}
    let samples : Fin 2 → E2 := fun j ↦ if j = 0 then 0 else EuclideanSpace.single 0 (1 : ℝ)
    (∃ vSeq αSeq,
      IsDiscretePolicyIterSeq f g c R c_T 0 1 (W : Set (E2 → ℝ)) samples 0 vSeq αSeq) ∧
    (∀ vSeq αSeq, IsDiscretePolicyIterSeq f g c R c_T 0 1 (W : Set (E2 → ℝ)) samples 0 vSeq αSeq →
      (∀ x : E2, vSeq 0 x = ‖x‖ ^ 2) ∧ (∀ (t : ℝ) (z : E2), αSeq 1 t z = -z) ∧
      (∀ x : E2, vSeq 1 x = ((1 + Real.exp (-2)) / 2) * ‖x‖ ^ 2) ∧ (∀ x : E2, x ≠ 0 →
        optimalValueFun f g Set.univ c R c_T 1 0 x < vSeq 1 x ∧ vSeq 1 x < vSeq 0 x)) ∧
    (∃ vNext αNext, IsDiscretePolicyIterStep f g c R c_T 0 1 (W : Set (E2 → ℝ)) samples αOpt vNext
      αNext) ∧ (∀ vNext αNext, IsDiscretePolicyIterStep f g c R c_T 0 1 (W : Set (E2 → ℝ)) samples
      αOpt vNext αNext → ∀ x : E2, vNext x = optimalValueFun f g Set.univ c R c_T 1 0 x) := by
  intro E2 idE2 f g c R c_T αOpt W samples
  have hsq : (fun z : E2 ↦ ‖z‖ ^ 2) ∈ W := Submodule.subset_span (by simp)
  have hsep : ∀ v₁ ∈ (W : Set (E2 → ℝ)), ∀ v₂ ∈ (W : Set (E2 → ℝ)),
      (∀ j : Fin 2, v₁ (samples j) = v₂ (samples j)) → EqOn v₁ v₂ Set.univ := by
    intro v₁ hv₁ v₂ hv₂ hval _ _; obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hv₁
    obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hv₂; have h0 := hval 0; have h1 := hval 1
    simp only [samples, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h0 h1
    rw [show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 by simp, mul_one, mul_one] at h1
    simp [show a₁ = a₂ by linarith, show b₁ = b₂ by linarith]
  refine ⟨exists_isDiscretePolicyIterSeq_submodule f g c R c_T 0 1 W samples 0, ?_,
    exists_isDiscretePolicyIterStep_submodule f g c R c_T 0 1 W samples αOpt, ?_⟩
  · intro vSeq αSeq hseq
    have hev0 : localPolicyEval f g c R 0 c_T 0 1 = c_T :=
      funext fun z ↦ (localPolicyEval_integrator_eval z).1
    have hv0 (x : E2) : vSeq 0 x = ‖x‖ ^ 2 := by
      simpa only [hseq.1, hev0] using hseq.eq_localPolicyEval_of_mem (Ω := Set.univ) (k := 0)
        two_pos (by rw [hseq.1, hev0]; exact hsq) hsep (mem_univ x)
    have hα1 (t : ℝ) (z : E2) : αSeq 1 t z = -z := by
      have hi : timeLinearInterp 0 1 (vSeq 0) c_T t = c_T := funext fun w ↦ by
        rw [show vSeq 0 = c_T from funext hv0]; exact timeLinearInterp_same zero_lt_one c_T t w
      have hg2 : gradient c_T z = (2 : ℝ) • z :=
        (InnerProductSpace.toDual ℝ E2).injective (by ext w; simp [c_T, toDual_gradient])
      rw [(hseq.2 0).policy_eq, policyIterGreedyUpdate_apply, optimalFeedbackLaw_apply, hi, hg2]
      simp only [R, g, idE2, clmInv_id, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_apply, smul_smul]; norm_num
    have hev1 : localPolicyEval f g c R (αSeq 1) c_T 0 1 = fun z : E2 ↦
        ((1 + Real.exp (-2)) / 2) * ‖z‖ ^ 2 := funext fun z ↦ by
      rw [show αSeq 1 = fun _ w ↦ -w from funext fun t ↦ funext (hα1 t)]
      exact (localPolicyEval_integrator_eval z).2.1
    have hv1 (x : E2) : vSeq 1 x = ((1 + Real.exp (-2)) / 2) * ‖x‖ ^ 2 := by
      simpa only [hev1] using hseq.eq_localPolicyEval_of_mem (Ω := Set.univ) (k := 1) two_pos
        (by rw [hev1]; exact W.smul_mem ((1 + Real.exp (-2)) / 2) hsq) hsep (mem_univ x)
    refine ⟨hv0, hα1, hv1, fun x hx ↦ ?_⟩
    rw [optimalValueFun_integrator_euclidean_fin2 x, hv1 x, hv0 x]
    have := sq_pos_of_pos (norm_pos_iff.mpr hx); have := Real.exp_pos (-2)
    have := Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0); constructor <;> nlinarith
  · intro vNext αNext hstep x
    have hevOpt : localPolicyEval f g c R αOpt c_T 0 1 = fun z : E2 ↦ ‖z‖ ^ 2 / 2 :=
      funext fun z ↦ (localPolicyEval_integrator_eval z).2.2
    have hmemOpt : localPolicyEval f g c R αOpt c_T 0 1 ∈ (W : Set (E2 → ℝ)) := by
      rw [hevOpt, show (fun z : E2 ↦ ‖z‖ ^ 2 / 2) = (1 / 2 : ℝ) • c_T by
        ext z; simp [c_T, smul_eq_mul]; ring]; exact W.smul_mem (1 / 2) hsq
    rw [hstep.eq_localPolicyEval_of_mem two_pos hmemOpt hsep (mem_univ x), hevOpt,
      optimalValueFun_integrator_euclidean_fin2 x]
end DiscretePolicyWitness
end DiscretePolicyIteration

end Papers.arxiv_2104_06108
