module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Keil, Mario Ohlberger, "Model Reduction
   for Large Scale Systems", arXiv:2105.01433, https://arxiv.org/abs/2105.01433. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01433.PetrovGalerkinRB
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.TrustRegion.ClusterSet

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Error-Aware Trust-Region Reduced-Basis (TR-RB) Optimization and Convergence

Formalizes Section 2.3 (``) of Keil and Ohlberger (`arXiv:2105.01433v1`):

1. **Error-aware trust-region subproblem and decrease criteria**: `trModel`
   ($m^{(k)}(s) := \hat{\mathcal{J}}_r^{(k)}(\mu^{(k)} + s)$), `IsTrustRegionFeasible`
   (`\eqref{TRsubprob}`), `SatisfiesSufficientDecrease` (`\eqref{Suff_decrease_condition}`),
   cheap current-model surrogate-estimator sufficient and necessary checks
   (`sufficientDecrease_of_model_add_est`, `model_sub_est_le_of_sufficientDecrease`), and the
   actual-to-predicted decrease ratio `actualToPredictedRatio` (`\eqref{TR_act_decrease}`).
2. **Projected generalized Cauchy step and Armijo backtracking decrease**:
   `projectedCauchyPoint`
   ($t \mapsto \mathrm{P}_{\mathcal{P}}(\mu - t \nabla \hat{\mathcal{J}}_r(\mu))$),
   the $L$-smooth descent bound (`descent_le_of_lipschitz_grad`), quantitative Armijo sufficient
   decrease (`armijo_cauchy_sufficient_decrease`, `armijo_cauchy_decrease_of_step_lower_bound`),
   and existence of feasible Armijo and geometric backtracking steps in the error-aware trust
   region (`exists_armijo_step_in_trustRegion`, `exists_armijo_backtracking_step_in_trustRegion`).
3. **Global first-order convergence (Theorem 2.2, ``)**:
   `reducedObjectiveRieszGrad`, `reducedObjectiveRieszGrad_eq_adjointGrad`,
   `tr_rb_criticality_tendsto_zero`, `tr_rb_accumulation_point_is_critical`,
   `tr_rb_exists_critical_accumulation_point`, and the end-to-end Petrov–Galerkin TR-RB
   convergence theorems `pg_tr_rb_convergence`, `pg_tr_rb_convergence_armijo`, and
   `pg_tr_rb_convergence_boxParamSet`, proving existence of accumulation points
   $\bar{\mu} \in \mathcal{P}$ and first-order criticality
   $\|\bar{\mu} - \mathrm{P}_{\mathcal{P}}(\bar{\mu} -
   \nabla_\mu \hat{\mathcal{J}}_h(\bar{\mu}))\|_2 = 0$ and
   `Optimization.projectedGradient Pset ... μBar = 0`.

## Main declarations

- `Papers.arxiv_2105_01433.trModel`,
  `Papers.arxiv_2105_01433.IsTrustRegionFeasible`,
  `Papers.arxiv_2105_01433.isTrustRegionFeasible_iff_mul`,
  `Papers.arxiv_2105_01433.SatisfiesSufficientDecrease`,
  `Papers.arxiv_2105_01433.sufficientDecrease_of_model_add_est`,
  `Papers.arxiv_2105_01433.model_sub_est_le_of_sufficientDecrease`,
  `Papers.arxiv_2105_01433.actualToPredictedRatio`,
  `Papers.arxiv_2105_01433.fom_decrease_ge_of_actualToPredictedRatio`.
- `Papers.arxiv_2105_01433.projectedCauchyPoint`,
  `Papers.arxiv_2105_01433.descent_le_of_lipschitz_grad`,
  `Papers.arxiv_2105_01433.armijo_cauchy_sufficient_decrease`,
  `Papers.arxiv_2105_01433.armijo_cauchy_decrease_of_step_lower_bound`,
  `Papers.arxiv_2105_01433.exists_armijo_step_in_trustRegion`,
  `Papers.arxiv_2105_01433.exists_armijo_backtracking_step_in_trustRegion`.
- `Papers.arxiv_2105_01433.reducedObjectiveRieszGrad`,
  `Papers.arxiv_2105_01433.reducedObjectiveRieszGrad_eq_adjointGrad`,
  `Papers.arxiv_2105_01433.tr_rb_criticality_tendsto_zero`,
  `Papers.arxiv_2105_01433.tr_rb_accumulation_point_is_critical`,
  `Papers.arxiv_2105_01433.tr_rb_exists_critical_accumulation_point`,
  `Papers.arxiv_2105_01433.pg_tr_rb_convergence`,
  `Papers.arxiv_2105_01433.pg_tr_rb_convergence_armijo`,
  `Papers.arxiv_2105_01433.pg_tr_rb_convergence_boxParamSet`.

## Source correspondence

- `paper.tex` (`arXiv:2105.01433v1`), Section 2.3
  (``):
  - Surrogate model $m^{(k)}(s) = \hat{\mathcal{J}}_r^{(k)}(\mu^{(k)} + s)$ and error-aware
    trust-region subproblem ``: `trModel`, `IsTrustRegionFeasible`.
  - Sufficient decrease condition `` and cheap surrogate-estimator
    criteria: `SatisfiesSufficientDecrease`, `sufficientDecrease_of_model_add_est`,
    `model_sub_est_le_of_sufficientDecrease`.
  - Actual-to-predicted reduction ratio ``: `actualToPredictedRatio`.
  - Theorem 2.2 `` (``):
    `reducedObjectiveRieszGrad`, `reducedObjectiveRieszGrad_eq_adjointGrad`,
    `tr_rb_criticality_tendsto_zero`, `tr_rb_accumulation_point_is_critical`,
    `tr_rb_exists_critical_accumulation_point`, `pg_tr_rb_convergence`,
    `pg_tr_rb_convergence_armijo`, `pg_tr_rb_convergence_boxParamSet`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2105_01433

/-! ### 1. Error-Aware Trust-Region Model and Decrease Criteria -/

section TrustRegionModel

variable {E : Type*}

/-- Local trust-region surrogate model $m^{(k)}(s) := \hat{\mathcal{J}}_r^{(k)}(\mu^{(k)} + s)$
centered at iterate `μ_k`. -/
def trModel [Add E] (Jhat_r : E → ℝ) (μ_k s : E) : ℝ :=
  Jhat_r (μ_k + s)

/-- Definitional unfolding of `trModel`. -/
lemma trModel_def [Add E] (Jhat_r : E → ℝ) (μ_k s : E) :
    trModel Jhat_r μ_k s = Jhat_r (μ_k + s) := rfl

/-- Error-aware trust-region feasibility condition (``):
$\widetilde{\mu} \in \mathcal{P}$, $\hat{\mathcal{J}}_r^{(k)}(\widetilde{\mu}) > 0$, and
$\Delta_{\hat{\mathcal{J}}_r}(\widetilde{\mu}) /
\hat{\mathcal{J}}_r^{(k)}(\widetilde{\mu}) \le \varrho^{(k)}$. -/
def IsTrustRegionFeasible (Pset : Set E) (Jhat_r ΔJ : E → ℝ) (ρ : ℝ) (μ_tilde : E) : Prop :=
  μ_tilde ∈ Pset ∧ 0 < Jhat_r μ_tilde ∧ ΔJ μ_tilde / Jhat_r μ_tilde ≤ ρ

/-- Definitional unfolding of `IsTrustRegionFeasible`. -/
lemma isTrustRegionFeasible_def (Pset : Set E) (Jhat_r ΔJ : E → ℝ) (ρ : ℝ) (μ_tilde : E) :
    IsTrustRegionFeasible Pset Jhat_r ΔJ ρ μ_tilde =
      (μ_tilde ∈ Pset ∧ 0 < Jhat_r μ_tilde ∧ ΔJ μ_tilde / Jhat_r μ_tilde ≤ ρ) := rfl

/-- Product characterization of `IsTrustRegionFeasible` clearing `Jhat_r μ_tilde`. -/
theorem isTrustRegionFeasible_iff_mul (Pset : Set E) (Jhat_r ΔJ : E → ℝ) (ρ : ℝ) (μ_tilde : E) :
    IsTrustRegionFeasible Pset Jhat_r ΔJ ρ μ_tilde ↔
      μ_tilde ∈ Pset ∧ 0 < Jhat_r μ_tilde ∧ ΔJ μ_tilde ≤ ρ * Jhat_r μ_tilde := by
  refine and_congr_right fun _ ↦ and_congr_right fun hpos ↦ ?_
  exact div_le_iff₀ hpos

/-- Sufficient decrease condition (``):
$\hat{\mathcal{J}}_r^{(k+1)}(\mu^{(k+1)}) \le
\hat{\mathcal{J}}_r^{(k)}(\mu_{\mathrm{AGC}}^{(k)})$. -/
def SatisfiesSufficientDecrease (Jhat_r_next Jhat_r_curr : E → ℝ) (μ_next μ_AGC : E) : Prop :=
  Jhat_r_next μ_next ≤ Jhat_r_curr μ_AGC

/-- Definitional unfolding of `SatisfiesSufficientDecrease`. -/
lemma satisfiesSufficientDecrease_def (Jhat_r_next Jhat_r_curr : E → ℝ) (μ_next μ_AGC : E) :
    SatisfiesSufficientDecrease Jhat_r_next Jhat_r_curr μ_next μ_AGC =
      (Jhat_r_next μ_next ≤ Jhat_r_curr μ_AGC) := rfl

/-- **Cheap Sufficient Surrogate-Estimator Criterion for `\eqref{Suff_decrease_condition}`**:
Given snapshot exactness after enrichment
$\hat{\mathcal{J}}_r^{(k+1)}(\mu^{(k+1)}) = \hat{\mathcal{J}}_h(\mu^{(k+1)})$ and the
current-model a posteriori error bound
$|\hat{\mathcal{J}}_h(\mu^{(k+1)}) - \hat{\mathcal{J}}_r^{(k)}(\mu^{(k+1)})| \le
\Delta_{\hat{\mathcal{J}}_r}^{(k)}(\mu^{(k+1)})$, the cheap surrogate check
$\hat{\mathcal{J}}_r^{(k)}(\mu^{(k+1)}) + \Delta_{\hat{\mathcal{J}}_r}^{(k)}(\mu^{(k+1)}) \le
\hat{\mathcal{J}}_r^{(k)}(\mu_{\mathrm{AGC}}^{(k)})$ implies `\eqref{Suff_decrease_condition}`. -/
theorem sufficientDecrease_of_model_add_est {Jhat_h Jhat_r_next Jhat_r_curr : E → ℝ}
    {μ_next μ_AGC : E} {ΔJ_curr : ℝ}
    (hcons_next : Jhat_r_next μ_next = Jhat_h μ_next)
    (herr : |Jhat_h μ_next - Jhat_r_curr μ_next| ≤ ΔJ_curr)
    (hsuff : Jhat_r_curr μ_next + ΔJ_curr ≤ Jhat_r_curr μ_AGC) :
    SatisfiesSufficientDecrease Jhat_r_next Jhat_r_curr μ_next μ_AGC := by
  have h2 := (abs_le.mp herr).2
  rw [satisfiesSufficientDecrease_def, hcons_next]
  linarith

/-- **Cheap Necessary Surrogate-Estimator Criterion for `\eqref{Suff_decrease_condition}`**:
Whenever `\eqref{Suff_decrease_condition}` holds together with snapshot exactness after
enrichment $\hat{\mathcal{J}}_r^{(k+1)}(\mu^{(k+1)}) = \hat{\mathcal{J}}_h(\mu^{(k+1)})$ and
$|\hat{\mathcal{J}}_h(\mu^{(k+1)}) - \hat{\mathcal{J}}_r^{(k)}(\mu^{(k+1)})| \le
\Delta_{\hat{\mathcal{J}}_r}^{(k)}(\mu^{(k+1)})$, it is necessary that
$\hat{\mathcal{J}}_r^{(k)}(\mu^{(k+1)}) - \Delta_{\hat{\mathcal{J}}_r}^{(k)}(\mu^{(k+1)}) \le
\hat{\mathcal{J}}_r^{(k)}(\mu_{\mathrm{AGC}}^{(k)})$. -/
theorem model_sub_est_le_of_sufficientDecrease {Jhat_h Jhat_r_next Jhat_r_curr : E → ℝ}
    {μ_next μ_AGC : E} {ΔJ_curr : ℝ}
    (hcons_next : Jhat_r_next μ_next = Jhat_h μ_next)
    (herr : |Jhat_h μ_next - Jhat_r_curr μ_next| ≤ ΔJ_curr)
    (hdec : SatisfiesSufficientDecrease Jhat_r_next Jhat_r_curr μ_next μ_AGC) :
    Jhat_r_curr μ_next - ΔJ_curr ≤ Jhat_r_curr μ_AGC := by
  have h1 := (abs_le.mp herr).1
  rw [satisfiesSufficientDecrease_def, hcons_next] at hdec
  linarith

/-- Actual-to-predicted reduction ratio (``):
$\varrho_{\mathrm{act}}^{(k)} :=
(\hat{\mathcal{J}}_h(\mu^{(k)}) - \hat{\mathcal{J}}_h(\mu^{(k+1)})) /
(\hat{\mathcal{J}}_r^{(k)}(\mu^{(k)}) - \hat{\mathcal{J}}_r^{(k)}(\mu^{(k+1)}))$. -/
noncomputable def actualToPredictedRatio (Jhat_h Jhat_r : E → ℝ) (μ_curr μ_next : E) : ℝ :=
  (Jhat_h μ_curr - Jhat_h μ_next) / (Jhat_r μ_curr - Jhat_r μ_next)

/-- Definitional unfolding of `actualToPredictedRatio`. -/
lemma actualToPredictedRatio_def (Jhat_h Jhat_r : E → ℝ) (μ_curr μ_next : E) :
    actualToPredictedRatio Jhat_h Jhat_r μ_curr μ_next =
      (Jhat_h μ_curr - Jhat_h μ_next) / (Jhat_r μ_curr - Jhat_r μ_next) := rfl

/-- When `η ≤ actualToPredictedRatio Jhat_h Jhat_r μ_curr μ_next` and the predicted decrease is
positive, the actual FOM reduction is at least `η` times the predicted reduction. -/
theorem fom_decrease_ge_of_actualToPredictedRatio {Jhat_h Jhat_r : E → ℝ} {μ_curr μ_next : E}
    {η : ℝ} (hpred : 0 < Jhat_r μ_curr - Jhat_r μ_next)
    (hratio : η ≤ actualToPredictedRatio Jhat_h Jhat_r μ_curr μ_next) :
    η * (Jhat_r μ_curr - Jhat_r μ_next) ≤ Jhat_h μ_curr - Jhat_h μ_next :=
  (le_div_iff₀ hpred).mp hratio

end TrustRegionModel

/-! ### 2. Projected Generalized Cauchy Point and Armijo Backtracking -/

section ProjectedCauchy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Projected gradient path $t \mapsto \mathrm{P}_{\mathcal{P}}(\mu - t \cdot g)$ used to
compute the Armijo generalized Cauchy point $\mu_{\mathrm{AGC}}^{(k)}$. -/
noncomputable def projectedCauchyPoint (Pset : Set E) (μ g : E) (t : ℝ) : E :=
  Optimization.metricProj Pset (μ - t • g)

/-- Definitional unfolding of `projectedCauchyPoint`. -/
lemma projectedCauchyPoint_def (Pset : Set E) (μ g : E) (t : ℝ) :
    projectedCauchyPoint Pset μ g t = Optimization.metricProj Pset (μ - t • g) := rfl

/-- `projectedCauchyPoint Pset μ g t` belongs to `Pset` whenever `Pset` is nonempty, closed, and
convex. -/
lemma projectedCauchyPoint_mem {Pset : Set E} (hne : Pset.Nonempty) (hclosed : IsClosed Pset)
    (hconv : Convex ℝ Pset) (μ g : E) (t : ℝ) :
    projectedCauchyPoint Pset μ g t ∈ Pset :=
  Optimization.metricProj_mem hne hclosed hconv (μ - t • g)

/-- Step-norm bound `‖projectedCauchyPoint Pset μ g t - μ‖ ≤ |t| * ‖g‖` when `μ ∈ Pset`. -/
lemma norm_projectedCauchyPoint_sub_le {Pset : Set E} {μ : E} (hμ : μ ∈ Pset) (g : E) (t : ℝ) :
    ‖projectedCauchyPoint Pset μ g t - μ‖ ≤ |t| * ‖g‖ := by
  have hfix : Optimization.metricProj Pset μ = μ := Optimization.metricProj_eq_self hμ
  have hlip := (Optimization.lipschitzWith_one_metricProj Pset).dist_le_mul (μ - t • g) μ
  rw [projectedCauchyPoint_def]
  rw [hfix, dist_eq_norm, dist_eq_norm, sub_sub_cancel_left,
    norm_neg, norm_smul, Real.norm_eq_abs, NNReal.coe_one, one_mul] at hlip
  exact hlip

/-- **Descent Lemma for $L$-Smooth Functions**: If `f : E → ℝ` has gradient `Df : E → E` that is
$L$-Lipschitz (`0 ≤ L`) on a convex set `S : Set E`, then
`f y ≤ f x + ⟪Df x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2` for all `x ∈ S` and `y ∈ S`. -/
theorem descent_le_of_lipschitz_grad {S : Set E} (hS : Convex ℝ S)
    {f : E → ℝ} {Df : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ z ∈ S, HasFDerivAt f (InnerProductSpace.toDual ℝ E (Df z)) z)
    (hLip : ∀ u ∈ S, ∀ v ∈ S, ‖Df u - Df v‖ ≤ L * ‖u - v‖)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    f y ≤ f x + ⟪Df x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 := by
  let d : E := y - x
  let φ : ℝ → ℝ := fun s ↦ f (x + s • d)
  let φ' : ℝ → ℝ := fun s ↦ ⟪Df (x + s • d), d⟫_ℝ
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, x + s • d ∈ S := by
    intro s hs
    have hcomb : x + s • d = (1 - s) • x + s • y := by
      dsimp [d]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hcomb]
    exact hS hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := by
    intro s hs
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add x
    simpa only [φ, φ', Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hf (x + s • d) (hseg s hs)).comp_hasDerivAt s hline
  have hcont : ContinuousOn φ (Icc 0 1) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope φ φ' zero_lt_one hcont fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs)
  have hdiff_eq : f y - f x = ⟪Df (x + c • d), d⟫_ℝ := by
    have h1 : φ 1 - φ 0 = φ' c := by rw [hslope, sub_zero, div_one]
    simpa [φ, φ', d] using h1
  have hcs : ⟪Df (x + c • d) - Df x, d⟫_ℝ ≤ L * ‖d‖ ^ 2 := by
    have hc_mem : x + c • d ∈ S := hseg c (Ioo_subset_Icc_self hc)
    calc ⟪Df (x + c • d) - Df x, d⟫_ℝ
        ≤ ‖Df (x + c • d) - Df x‖ * ‖d‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖(x + c • d) - x‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (hLip _ hc_mem _ hx) (norm_nonneg d)
      _ = L * (|c| * ‖d‖) * ‖d‖ := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ ≤ L * (1 * ‖d‖) * ‖d‖ := by
          have hc1 : |c| ≤ 1 := by rw [abs_of_pos hc.1]; exact hc.2.le
          gcongr
      _ = L * ‖d‖ ^ 2 := by ring
  have hsplit : ⟪Df (x + c • d), d⟫_ℝ = ⟪Df x, d⟫_ℝ + ⟪Df (x + c • d) - Df x, d⟫_ℝ := by
    rw [inner_sub_left]; ring
  linarith

/-- **Armijo Cauchy Sufficient Decrease Bound**: For an $L$-smooth function `f` on a closed
convex set `Pset`, any step size `0 < t ≤ min 1 (1 / (2 * L))` satisfies both the Armijo
backtracking condition
`f (projectedCauchyPoint Pset μ (Df μ) t) ≤
  f μ - (1 / (2 * t)) * ‖projectedCauchyPoint Pset μ (Df μ) t - μ‖ ^ 2`
and the quadratic criticality reduction
`f μ - f (projectedCauchyPoint Pset μ (Df μ) t) ≥
  (t / 2) * ‖μ - Optimization.metricProj Pset (μ - Df μ)‖ ^ 2`. -/
theorem armijo_cauchy_sufficient_decrease {Pset : Set E} (hclosed : IsClosed Pset)
    (hconv : Convex ℝ Pset) {f : E → ℝ} {Df : E → E} {L : ℝ} (hL : 0 < L)
    (hf : ∀ z ∈ Pset, HasFDerivAt f (InnerProductSpace.toDual ℝ E (Df z)) z)
    (hLip : ∀ u ∈ Pset, ∀ v ∈ Pset, ‖Df u - Df v‖ ≤ L * ‖u - v‖)
    {μ : E} (hμ : μ ∈ Pset) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (htL : t ≤ 1 / (2 * L)) :
    let y := projectedCauchyPoint Pset μ (Df μ) t
    f y ≤ f μ - (1 / (2 * t)) * ‖y - μ‖ ^ 2 ∧
      (t / 2) * ‖μ - Optimization.metricProj Pset (μ - Df μ)‖ ^ 2 ≤ f μ - f y := by
  intro y
  have hy : y ∈ Pset := projectedCauchyPoint_mem ⟨μ, hμ⟩ hclosed hconv μ (Df μ) t
  have hdesc := descent_le_of_lipschitz_grad hconv hL.le hf hLip hμ hy
  have hvi := Optimization.inner_neg_smul_metricProj_le hclosed hconv hμ (Df μ) ht0
  have hL_le : L ≤ 1 / (2 * t) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ (by positivity)).mp htL]
  have harmijo : f y ≤ f μ - (1 / (2 * t)) * ‖y - μ‖ ^ 2 := by
    have hsub : 1 / (2 * t) ≤ 1 / t - L := by
      have hhalf : 1 / t - 1 / (2 * t) = 1 / (2 * t) := by field_simp [ht0.ne']; ring
      linarith
    have h1 : (1 / (2 * t)) * ‖y - μ‖ ^ 2 ≤ (1 / t - L) * ‖y - μ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsub (sq_nonneg _)
    have hvi' : ⟪Df μ, y - μ⟫_ℝ ≤ -(1 / t) * ‖y - μ‖ ^ 2 := hvi
    linarith
  have hcalamai :=
    Optimization.norm_metricProj_sub_smul_div_antitone hclosed hconv hμ (Df μ) ht0 ht1
  have hunit : ‖Optimization.metricProj Pset (μ - (1 : ℝ) • Df μ) - μ‖ / 1 =
      ‖μ - Optimization.metricProj Pset (μ - Df μ)‖ := by rw [one_smul, div_one, norm_sub_rev]
  rw [hunit] at hcalamai
  have hstep_ge : t * ‖μ - Optimization.metricProj Pset (μ - Df μ)‖ ≤ ‖y - μ‖ :=
    ((le_div_iff₀ ht0).mp hcalamai).trans_eq' (mul_comm _ _)
  have hsq_ge : (t * ‖μ - Optimization.metricProj Pset (μ - Df μ)‖) ^ 2 ≤ ‖y - μ‖ ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (mul_nonneg ht0.le (norm_nonneg _)), abs_of_nonneg (norm_nonneg _)]
      exact hstep_ge)
  have hcrit : (t / 2) * ‖μ - Optimization.metricProj Pset (μ - Df μ)‖ ^ 2 ≤ f μ - f y := by
    have hpos : 0 < 1 / (2 * t) := by positivity
    calc (t / 2) * ‖μ - Optimization.metricProj Pset (μ - Df μ)‖ ^ 2
        = (1 / (2 * t)) * (t * ‖μ - Optimization.metricProj Pset (μ - Df μ)‖) ^ 2 := by
          field_simp [ht0.ne']
      _ ≤ (1 / (2 * t)) * ‖y - μ‖ ^ 2 := mul_le_mul_of_nonneg_left hsq_ge hpos.le
      _ ≤ f μ - f y := by linarith
  exact ⟨harmijo, hcrit⟩

/-- **Uniform-Lower-Bound Armijo Cauchy Decrease**: Whenever a step size `t` satisfies
`0 < t_min ≤ t ≤ min 1 (1 / (2 * L))` for an $L$-smooth function `f` on closed convex `Pset`
with `μ ∈ Pset`, the Armijo step yields at least `(t_min / 2)` times the squared projected
gradient residual. -/
theorem armijo_cauchy_decrease_of_step_lower_bound {Pset : Set E} (hclosed : IsClosed Pset)
    (hconv : Convex ℝ Pset) {f : E → ℝ} {Df : E → E} {L : ℝ} (hL : 0 < L)
    (hf : ∀ z ∈ Pset, HasFDerivAt f (InnerProductSpace.toDual ℝ E (Df z)) z)
    (hLip : ∀ u ∈ Pset, ∀ v ∈ Pset, ‖Df u - Df v‖ ≤ L * ‖u - v‖)
    {μ : E} (hμ : μ ∈ Pset) {t_min t : ℝ} (ht_min : 0 < t_min) (ht_le : t_min ≤ t)
    (ht1 : t ≤ 1) (htL : t ≤ 1 / (2 * L)) :
    (t_min / 2) * ‖μ - Optimization.metricProj Pset (μ - Df μ)‖ ^ 2 ≤
      f μ - f (projectedCauchyPoint Pset μ (Df μ) t) := by
  have ht0 : 0 < t := lt_of_lt_of_le ht_min ht_le
  have hdec := (armijo_cauchy_sufficient_decrease hclosed hconv hL hf hLip hμ ht0 ht1 htL).2
  exact (by gcongr : (t_min / 2) * ‖μ - Optimization.metricProj Pset (μ - Df μ)‖ ^ 2 ≤
    (t / 2) * ‖μ - Optimization.metricProj Pset (μ - Df μ)‖ ^ 2).trans hdec

private lemma exists_armijo_threshold_in_trustRegion {Pset : Set E} (hclosed : IsClosed Pset)
    (hconv : Convex ℝ Pset) {Jhat_r ΔJ : E → ℝ} {Df : E → E} {L ρ : ℝ}
    (hL : 0 < L) (hρ : 0 < ρ)
    (hf : ∀ z ∈ Pset, HasFDerivAt Jhat_r (InnerProductSpace.toDual ℝ E (Df z)) z)
    (hLip : ∀ u ∈ Pset, ∀ v ∈ Pset, ‖Df u - Df v‖ ≤ L * ‖u - v‖)
    {μ : E} (hΔ_cont : ContinuousAt ΔJ μ) (hΔ_zero : ΔJ μ = 0)
    (hμ : μ ∈ Pset) (hJ_pos : 0 < Jhat_r μ) :
    ∃ t_max : ℝ, 0 < t_max ∧ ∀ t : ℝ, 0 < t → t ≤ t_max →
      0 < t ∧ t ≤ 1 ∧ t ≤ 1 / (2 * L) ∧
        IsTrustRegionFeasible Pset Jhat_r ΔJ ρ (projectedCauchyPoint Pset μ (Df μ) t) ∧
        (t / 2) * ‖μ - Optimization.metricProj Pset (μ - Df μ)‖ ^ 2 ≤
          Jhat_r μ - Jhat_r (projectedCauchyPoint Pset μ (Df μ) t) := by
  have hJ_cont : ContinuousAt Jhat_r μ := (hf μ hμ).continuousAt
  have hmargin_cont : ContinuousAt (fun z ↦ ρ * Jhat_r z - ΔJ z) μ :=
    (continuousAt_const.mul hJ_cont).sub hΔ_cont
  have hmargin_pos : 0 < ρ * Jhat_r μ - ΔJ μ := by rw [hΔ_zero, sub_zero]; exact mul_pos hρ hJ_pos
  have hJ_nhds : ∀ᶠ z in 𝓝 μ, 0 < Jhat_r z :=
    (isOpen_lt continuous_const continuous_id).mem_nhds hJ_pos |> hJ_cont.preimage_mem_nhds
  have hm_nhds : ∀ᶠ z in 𝓝 μ, 0 < ρ * Jhat_r z - ΔJ z :=
    (isOpen_lt continuous_const continuous_id).mem_nhds hmargin_pos |>
      hmargin_cont.preimage_mem_nhds
  rw [Metric.eventually_nhds_iff] at hJ_nhds hm_nhds
  obtain ⟨δ₁, hδ₁, h1⟩ := hJ_nhds; obtain ⟨δ₂, hδ₂, h2⟩ := hm_nhds
  let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let M := ‖Df μ‖ + 1; have hM : 0 < M := by positivity
  let t_max := min (min 1 (1 / (2 * L))) (δ / (2 * M))
  have ht_max : 0 < t_max := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  refine ⟨t_max, ht_max, fun t ht0 ht_le ↦ ?_⟩
  have ht1 : t ≤ 1 := ht_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htL : t ≤ 1 / (2 * L) := ht_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htδ : t ≤ δ / (2 * M) := ht_le.trans (min_le_right _ _)
  let y := projectedCauchyPoint Pset μ (Df μ) t
  have hdist : dist y μ < δ := by
    rw [dist_eq_norm]
    calc ‖y - μ‖ ≤ |t| * ‖Df μ‖ := norm_projectedCauchyPoint_sub_le hμ (Df μ) t
      _ = t * ‖Df μ‖ := by rw [abs_of_pos ht0]
      _ ≤ (δ / (2 * M)) * M := by
          have : ‖Df μ‖ ≤ M := by dsimp [M]; linarith
          gcongr
      _ = δ / 2 := by field_simp [hM.ne']
      _ < δ := half_lt_self hδ
  have hy_J : 0 < Jhat_r y := h1 (hdist.trans_le (min_le_left _ _))
  have hy_m : 0 < ρ * Jhat_r y - ΔJ y := h2 (hdist.trans_le (min_le_right _ _))
  have htr : IsTrustRegionFeasible Pset Jhat_r ΔJ ρ y := by
    rw [isTrustRegionFeasible_iff_mul]
    exact ⟨projectedCauchyPoint_mem ⟨μ, hμ⟩ hclosed hconv μ (Df μ) t, hy_J, by linarith⟩
  exact ⟨ht0, ht1, htL, htr,
    (armijo_cauchy_sufficient_decrease hclosed hconv hL hf hLip hμ ht0 ht1 htL).2⟩

/-- **Existence of a Feasible Armijo Step in the Error-Aware Trust Region (`\eqref{TRsubprob}`)**:
If the surrogate model `Jhat_r` is $L$-smooth on `Pset` with `0 < Jhat_r μ` and the error estimator
`ΔJ` is continuous at `μ` with `ΔJ μ = 0` and `0 < ρ`, then for every sufficiently small step size
`t > 0`, `y = projectedCauchyPoint Pset μ (Df μ) t` satisfies both the Armijo sufficient decrease
bound and the error-aware trust-region constraint `IsTrustRegionFeasible Pset Jhat_r ΔJ ρ y`. -/
theorem exists_armijo_step_in_trustRegion {Pset : Set E} (hclosed : IsClosed Pset)
    (hconv : Convex ℝ Pset) {Jhat_r ΔJ : E → ℝ} {Df : E → E} {L ρ : ℝ}
    (hL : 0 < L) (hρ : 0 < ρ)
    (hf : ∀ z ∈ Pset, HasFDerivAt Jhat_r (InnerProductSpace.toDual ℝ E (Df z)) z)
    (hLip : ∀ u ∈ Pset, ∀ v ∈ Pset, ‖Df u - Df v‖ ≤ L * ‖u - v‖)
    {μ : E} (hΔ_cont : ContinuousAt ΔJ μ) (hΔ_zero : ΔJ μ = 0)
    (hμ : μ ∈ Pset) (hJ_pos : 0 < Jhat_r μ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ 1 / (2 * L) ∧
      IsTrustRegionFeasible Pset Jhat_r ΔJ ρ (projectedCauchyPoint Pset μ (Df μ) t) ∧
      (t / 2) * ‖μ - Optimization.metricProj Pset (μ - Df μ)‖ ^ 2 ≤
        Jhat_r μ - Jhat_r (projectedCauchyPoint Pset μ (Df μ) t) := by
  obtain ⟨t_max, ht_max, hfor⟩ := exists_armijo_threshold_in_trustRegion
    hclosed hconv hL hρ hf hLip hΔ_cont hΔ_zero hμ hJ_pos
  exact ⟨t_max, hfor t_max ht_max le_rfl⟩

/-- **Existence of a Geometric Armijo Backtracking Step in the Error-Aware Trust Region**:
Under the assumptions of `exists_armijo_step_in_trustRegion`, for any initial step size
`0 < t₀ ≤ 1` and backtracking factor `0 < κ < 1`, finite backtracking finds `j : ℕ` such that
`t = t₀ * κ ^ j` satisfies both the Armijo sufficient decrease bound and
`IsTrustRegionFeasible Pset Jhat_r ΔJ ρ (projectedCauchyPoint Pset μ (Df μ) t)`. -/
theorem exists_armijo_backtracking_step_in_trustRegion {Pset : Set E} (hclosed : IsClosed Pset)
    (hconv : Convex ℝ Pset) {Jhat_r ΔJ : E → ℝ} {Df : E → E} {L ρ t₀ κ : ℝ}
    (hL : 0 < L) (hρ : 0 < ρ)
    (hf : ∀ z ∈ Pset, HasFDerivAt Jhat_r (InnerProductSpace.toDual ℝ E (Df z)) z)
    (hLip : ∀ u ∈ Pset, ∀ v ∈ Pset, ‖Df u - Df v‖ ≤ L * ‖u - v‖)
    {μ : E} (hΔ_cont : ContinuousAt ΔJ μ) (hΔ_zero : ΔJ μ = 0)
    (hμ : μ ∈ Pset) (hJ_pos : 0 < Jhat_r μ)
    (ht₀0 : 0 < t₀) (ht₀1 : t₀ ≤ 1) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ j : ℕ,
      let t := t₀ * κ ^ j
      0 < t ∧ t ≤ 1 ∧ t ≤ 1 / (2 * L) ∧
        IsTrustRegionFeasible Pset Jhat_r ΔJ ρ (projectedCauchyPoint Pset μ (Df μ) t) ∧
        (t / 2) * ‖μ - Optimization.metricProj Pset (μ - Df μ)‖ ^ 2 ≤
          Jhat_r μ - Jhat_r (projectedCauchyPoint Pset μ (Df μ) t) := by
  obtain ⟨t_max, ht_max, hfor⟩ := exists_armijo_threshold_in_trustRegion
    hclosed hconv hL hρ hf hLip hΔ_cont hΔ_zero hμ hJ_pos
  have hlim : Tendsto (fun j : ℕ ↦ t₀ * κ ^ j) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0.le hκ1)
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hlim (Iic_mem_nhds ht_max))
  have ht0 : 0 < t₀ * κ ^ j := mul_pos ht₀0 (pow_pos hκ0 j)
  have ht1 : t₀ * κ ^ j ≤ 1 :=
    (mul_le_of_le_one_right ht₀0.le (pow_le_one₀ hκ0.le hκ1.le)).trans ht₀1
  obtain ⟨_, _, htL, htr, hdec⟩ := hfor (t₀ * κ ^ j) ht0 (hj j le_rfl)
  exact ⟨j, ht0, ht1, htL, htr, hdec⟩

end ProjectedCauchy

/-! ### 3. Global First-Order Convergence of the TR-RB Algorithm (Theorem 2.2) -/

section RieszGradient

/-- Riesz gradient $\nabla_\mu \hat{\mathcal{J}}(\nu) \in E$ of a reduced quadratic objective
$\hat{\mathcal{J}}(\xi) = \mathcal{J}(u(\xi), \xi)$ on a real Hilbert parameter space `E`. -/
noncomputable def reducedObjectiveRieszGrad {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Θ : E → ℝ) (j : E → V →L[ℝ] ℝ) (k : E → V →L[ℝ] V →L[ℝ] ℝ) (u : E → V) (ν : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    (fderiv ℝ (fun ξ ↦ quadraticObjective (Θ ξ) (j ξ) (k ξ) (u ξ)) ν)

/-- Definitional unfolding of `reducedObjectiveRieszGrad`. -/
lemma reducedObjectiveRieszGrad_def {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Θ : E → ℝ) (j : E → V →L[ℝ] ℝ) (k : E → V →L[ℝ] V →L[ℝ] ℝ) (u : E → V) (ν : E) :
    reducedObjectiveRieszGrad Θ j k u ν =
      (InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ (fun ξ ↦ quadraticObjective (Θ ξ) (j ξ) (k ξ) (u ξ)) ν) := rfl

private lemma hasFDerivAt_reducedObjectiveRieszGrad {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Θ : E → ℝ} {j : E → V →L[ℝ] ℝ} {k : E → V →L[ℝ] V →L[ℝ] ℝ} {u : E → V} {ν : E}
    (hdiff : DifferentiableAt ℝ (fun ξ ↦ quadraticObjective (Θ ξ) (j ξ) (k ξ) (u ξ)) ν) :
    HasFDerivAt (fun ξ ↦ quadraticObjective (Θ ξ) (j ξ) (k ξ) (u ξ))
      (InnerProductSpace.toDual ℝ E (reducedObjectiveRieszGrad Θ j k u ν)) ν := by
  rw [reducedObjectiveRieszGrad_def, LinearIsometryEquiv.apply_symm_apply]
  exact hdiff.hasFDerivAt

/-- **Adjoint Formula for the Reduced Objective Riesz Gradient**: Under the hypotheses of
`hasFDerivAt_reducedObjective_of_adjoint`, the Riesz gradient `reducedObjectiveRieszGrad` of
$\hat{\mathcal{J}}(\nu) = \mathcal{J}(u(\nu), \nu)$ at `μ` equals
`adjointGrad DΘ Da Dl Dj Dk (u μ) p`. -/
theorem reducedObjectiveRieszGrad_eq_adjointGrad {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Θ : E → ℝ} {DΘ : E →L[ℝ] ℝ}
    {a : E → V →L[ℝ] V →L[ℝ] ℝ} {Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {l : E → V →L[ℝ] ℝ} {Dl : E →L[ℝ] V →L[ℝ] ℝ}
    {j : E → V →L[ℝ] ℝ} {Dj : E →L[ℝ] V →L[ℝ] ℝ}
    {k : E → V →L[ℝ] V →L[ℝ] ℝ} {Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {u : E → V} {Du : E →L[ℝ] V} {μ : E} {p : V}
    (hΘ : HasFDerivAt Θ DΘ μ) (ha : HasFDerivAt a Da μ) (hl : HasFDerivAt l Dl μ)
    (hj : HasFDerivAt j Dj μ) (hk : HasFDerivAt k Dk μ) (hu : HasFDerivAt u Du μ)
    (hk_symm : ∀ w₁ w₂ : V, k μ w₁ w₂ = k μ w₂ w₁)
    (hstate_p : ∀ᶠ ν in 𝓝 μ, a ν (u ν) p = l ν p)
    (hadj : ∀ h : E, a μ (Du h) p = j μ (Du h) + 2 * k μ (Du h) (u μ)) :
    reducedObjectiveRieszGrad Θ j k u μ = adjointGrad DΘ Da Dl Dj Dk (u μ) p := by
  have hd := hasFDerivAt_reducedObjective_of_adjoint hΘ ha hl hj hk hu hk_symm hstate_p hadj
  rw [reducedObjectiveRieszGrad_def, adjointGrad_def, hd.fderiv]

end RieszGradient

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Criticality Vanishing Along TR-RB Iterates**:
Suppose $\{\mu^{(k)}\}_{k \in \mathbb{N}} \subset \mathcal{P}$ is a sequence of TR-RB iterates in
a compact convex set $\mathcal{P}$ for a continuous FOM objective $\hat{\mathcal{J}}_h$ with
continuous gradient $g_h : E \to E$, such that at every step $k$:
1. The enriched reduced model matches the FOM objective and gradient at $\mu^{(k)}$
   ($\hat{\mathcal{J}}_r^{(k)}(\mu^{(k)}) = \hat{\mathcal{J}}_h(\mu^{(k)})$ and
   $g_r^{(k)}(\mu^{(k)}) = g_h(\mu^{(k)})$);
2. The Armijo generalized Cauchy point $\mu_{\mathrm{AGC}}^{(k)}$ achieves quadratic criticality
   reduction
   $\hat{\mathcal{J}}_r^{(k)}(\mu^{(k)}) - \hat{\mathcal{J}}_r^{(k)}(\mu_{\mathrm{AGC}}^{(k)}) \ge
   c \, \|\mu^{(k)} - \mathrm{P}_{\mathcal{P}}(\mu^{(k)} - g_r^{(k)}(\mu^{(k)}))\|^2$
   with uniform constant $c > 0$;
3. The accepted next iterate satisfies the sufficient decrease condition
   `\eqref{Suff_decrease_condition}`
   ($\hat{\mathcal{J}}_r^{(k+1)}(\mu^{(k+1)}) \le
   \hat{\mathcal{J}}_r^{(k)}(\mu_{\mathrm{AGC}}^{(k)})$).

Then the projected-gradient criticality residual
$\|\mu^{(k)} - \mathrm{P}_{\mathcal{P}}(\mu^{(k)} - g_h(\mu^{(k)}))\|$ converges to `0` as
$k \to \infty$. -/
theorem tr_rb_criticality_tendsto_zero {Pset : Set E} (hcomp : IsCompact Pset)
    {Jhat_h : E → ℝ} (hJ_cont : ContinuousOn Jhat_h Pset)
    (Jhat_r : ℕ → E → ℝ) (g_h : E → E) (g_r : ℕ → E → E)
    (μ μ_AGC : ℕ → E) {c : ℝ} (hc : 0 < c)
    (hmem : ∀ k : ℕ, μ k ∈ Pset)
    (hcons_val : ∀ k : ℕ, Jhat_r k (μ k) = Jhat_h (μ k))
    (hcons_grad : ∀ k : ℕ, g_r k (μ k) = g_h (μ k))
    (harmijo : ∀ k : ℕ,
      c * ‖μ k - Optimization.metricProj Pset (μ k - g_r k (μ k))‖ ^ 2 ≤
        Jhat_r k (μ k) - Jhat_r k (μ_AGC k))
    (hsuff : ∀ k : ℕ,
      SatisfiesSufficientDecrease (Jhat_r (k + 1)) (Jhat_r k) (μ (k + 1)) (μ_AGC k)) :
    Tendsto
      (fun k : ℕ ↦ ‖μ k - Optimization.metricProj Pset (μ k - g_h (μ k))‖) atTop (𝓝 0) := by
  have hstep : ∀ k : ℕ,
      c * ‖μ k - Optimization.metricProj Pset (μ k - g_h (μ k))‖ ^ 2 ≤
        Jhat_h (μ k) - Jhat_h (μ (k + 1)) := by
    intro k
    have h1 := harmijo k
    rw [hcons_val k, hcons_grad k] at h1
    have h2 : Jhat_h (μ (k + 1)) ≤ Jhat_r k (μ_AGC k) := by
      rw [← hcons_val (k + 1)]; exact hsuff k
    linarith
  have hanti : Antitone (fun k : ℕ ↦ Jhat_h (μ k)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hnonneg : 0 ≤ c * ‖μ k - Optimization.metricProj Pset (μ k - g_h (μ k))‖ ^ 2 :=
      mul_nonneg hc.le (sq_nonneg _)
    linarith [hstep k]
  obtain ⟨L_low, hL_low⟩ := (hcomp.image_of_continuousOn hJ_cont).bddBelow
  have hbdd : BddBelow (range fun k : ℕ ↦ Jhat_h (μ k)) :=
    ⟨L_low, fun _ ⟨k, hk⟩ ↦ hk ▸ hL_low ⟨μ k, hmem k, rfl⟩⟩
  have hJ_lim := tendsto_atTop_ciInf hanti hbdd
  have hdiff_lim : Tendsto (fun k : ℕ ↦ Jhat_h (μ k) - Jhat_h (μ (k + 1))) atTop (𝓝 0) := by
    have hlim1 : Tendsto (fun k : ℕ ↦ Jhat_h (μ (k + 1))) atTop (𝓝 (⨅ i, Jhat_h (μ i))) :=
      hJ_lim.comp (tendsto_add_atTop_nat 1)
    simpa using hJ_lim.sub hlim1
  have hsq_lim : Tendsto
      (fun k : ℕ ↦ ‖μ k - Optimization.metricProj Pset (μ k - g_h (μ k))‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hdiff_lim.div_const c) (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    rw [le_div_iff₀ hc, mul_comm]
    exact hstep k
  have habs_lim : Tendsto
      (fun k : ℕ ↦ ‖μ k - Optimization.metricProj Pset (μ k - g_h (μ k))‖) atTop (𝓝 0) := by
    have hsqrt := hsq_lim.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact habs_lim

/-- **Theorem 2.2 (``, Convergence of the TR-RB Algorithm)**:
Under the assumptions of `tr_rb_criticality_tendsto_zero` on a compact convex parameter set
$\mathcal{P}$ with continuous gradient $g_h$, **every accumulation point** $\bar{\mu}$ of the
TR-RB sequence $\{\mu^{(k)}\}_{k \in \mathbb{N}} \subset \mathcal{P}$ belongs to $\mathcal{P}$
and is a first-order critical point for $\hat{\mathcal{J}}_h$:
$$\|\bar{\mu} - \mathrm{P}_{\mathcal{P}}(\bar{\mu} -
\nabla_\mu \hat{\mathcal{J}}_h(\bar{\mu}))\|_2 = 0$$
(and equivalently `Optimization.projectedGradient Pset (g_h μBar) μBar = 0`). -/
theorem tr_rb_accumulation_point_is_critical {Pset : Set E} (hcomp : IsCompact Pset)
    (hconv : Convex ℝ Pset) {Jhat_h : E → ℝ} (hJ_cont : ContinuousOn Jhat_h Pset)
    (Jhat_r : ℕ → E → ℝ) {g_h : E → E} (hg_cont : ContinuousOn g_h Pset)
    (g_r : ℕ → E → E) (μ μ_AGC : ℕ → E) {c : ℝ} (hc : 0 < c)
    (hmem : ∀ k : ℕ, μ k ∈ Pset)
    (hcons_val : ∀ k : ℕ, Jhat_r k (μ k) = Jhat_h (μ k))
    (hcons_grad : ∀ k : ℕ, g_r k (μ k) = g_h (μ k))
    (harmijo : ∀ k : ℕ,
      c * ‖μ k - Optimization.metricProj Pset (μ k - g_r k (μ k))‖ ^ 2 ≤
        Jhat_r k (μ k) - Jhat_r k (μ_AGC k))
    (hsuff : ∀ k : ℕ, SatisfiesSufficientDecrease (Jhat_r (k + 1)) (Jhat_r k) (μ (k + 1)) (μ_AGC k))
    {μBar : E} (hacc : μBar ∈ Optimization.clusterSet μ) :
    μBar ∈ Pset ∧
      ‖μBar - Optimization.metricProj Pset (μBar - g_h μBar)‖ = 0 ∧
      Optimization.projectedGradient Pset (g_h μBar) μBar = 0 := by
  have hcrit_lim := tr_rb_criticality_tendsto_zero hcomp hJ_cont Jhat_r g_h g_r μ μ_AGC hc
    hmem hcons_val hcons_grad harmijo hsuff
  have hclosed : IsClosed Pset := hcomp.isClosed
  have hμBar_mem : μBar ∈ Pset :=
    Optimization.clusterSet_subset_of_eventually_mem hclosed (Eventually.of_forall hmem) hacc
  let l : Filter ℕ := comap μ (𝓝 μBar) ⊓ atTop
  have hl_ne : l.NeBot := by
    rw [Filter.inf_neBot_iff]
    intro U hU V hV
    obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp hU
    obtain ⟨_, hxW, k, hkV, rfl⟩ :=
      Filter.inf_neBot_iff.mp hacc hW (Filter.image_mem_map hV)
    exact ⟨k, hWU hxW, hkV⟩
  have hμ_l : Tendsto μ l (𝓝 μBar) := tendsto_comap.mono_left inf_le_left
  have hg_l : Tendsto (fun k ↦ g_h (μ k)) l (𝓝 (g_h μBar)) :=
    (hg_cont μBar hμBar_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within μ hμ_l (Eventually.of_forall hmem))
  have hres_cont : Tendsto
      (fun k : ℕ ↦ ‖μ k - Optimization.metricProj Pset (μ k - g_h (μ k))‖) l
      (𝓝 ‖μBar - Optimization.metricProj Pset (μBar - g_h μBar)‖) :=
    (hμ_l.sub
      ((Optimization.lipschitzWith_one_metricProj Pset).continuous.tendsto _ |>.comp
        (hμ_l.sub hg_l))).norm
  have hres_zero : ‖μBar - Optimization.metricProj Pset (μBar - g_h μBar)‖ = 0 :=
    tendsto_nhds_unique hres_cont (hcrit_lim.mono_left inf_le_right)
  have hfix : Optimization.metricProj Pset (μBar - g_h μBar) = μBar :=
    (sub_eq_zero.mp (norm_eq_zero.mp hres_zero)).symm
  have hpg_zero : Optimization.projectedGradient Pset (g_h μBar) μBar = 0 :=
    ((Optimization.criticality_tfae hclosed hconv hμBar_mem (g_h μBar)).out 1 4).mp hfix
  exact ⟨hμBar_mem, hres_zero, hpg_zero⟩

/-- **Existence of Critical Accumulation Points for TR-RB**: Under the assumptions of
`tr_rb_accumulation_point_is_critical`, the cluster-point set `Optimization.clusterSet μ` is
nonempty and every point in `Optimization.clusterSet μ` is a first-order critical point in
`Pset`. -/
theorem tr_rb_exists_critical_accumulation_point {Pset : Set E} (hcomp : IsCompact Pset)
    (hconv : Convex ℝ Pset) {Jhat_h : E → ℝ} (hJ_cont : ContinuousOn Jhat_h Pset)
    (Jhat_r : ℕ → E → ℝ) {g_h : E → E} (hg_cont : ContinuousOn g_h Pset)
    (g_r : ℕ → E → E) (μ μ_AGC : ℕ → E) {c : ℝ} (hc : 0 < c)
    (hmem : ∀ k : ℕ, μ k ∈ Pset)
    (hcons_val : ∀ k : ℕ, Jhat_r k (μ k) = Jhat_h (μ k))
    (hcons_grad : ∀ k : ℕ, g_r k (μ k) = g_h (μ k))
    (harmijo : ∀ k : ℕ,
      c * ‖μ k - Optimization.metricProj Pset (μ k - g_r k (μ k))‖ ^ 2 ≤
        Jhat_r k (μ k) - Jhat_r k (μ_AGC k))
    (hsuff : ∀ k : ℕ,
      SatisfiesSufficientDecrease (Jhat_r (k + 1)) (Jhat_r k) (μ (k + 1)) (μ_AGC k)) :
    (Optimization.clusterSet μ).Nonempty ∧
      ∀ μBar ∈ Optimization.clusterSet μ,
        μBar ∈ Pset ∧
          ‖μBar - Optimization.metricProj Pset (μBar - g_h μBar)‖ = 0 ∧
          Optimization.projectedGradient Pset (g_h μBar) μBar = 0 :=
  ⟨Optimization.clusterSet_nonempty_of_isCompact hcomp (Eventually.of_forall hmem),
    fun _ hacc ↦ tr_rb_accumulation_point_is_critical hcomp hconv hJ_cont Jhat_r hg_cont g_r
      μ μ_AGC hc hmem hcons_val hcons_grad harmijo hsuff hacc⟩

/-- **End-to-End Petrov–Galerkin TR-RB Convergence Theorem (Theorem 2.2)**:
Combines conforming PG-RB snapshot value and Riesz gradient exactness
(`pg_exact_of_mem_subspace`, `pg_rieszGrad_exact_of_mem_subspace`) under Lagrangian subspace
enrichment $(u_{h,\mu^{(k)}} \in V_r^{\mathrm{pr},(k)}, p_{h,\mu^{(k)}} \in V_r^{\mathrm{du},(k)})$
with uniform Armijo Cauchy decrease and `\eqref{Suff_decrease_condition}` on a compact convex
parameter set $\mathcal{P}$ to prove that `Optimization.clusterSet μ` is nonempty and every
accumulation point $\bar{\mu} \in \mathcal{P}$ is first-order critical for the FOM objective
with Riesz gradient `reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_h ν : V))`. -/
theorem pg_tr_rb_convergence {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Pset : Set E} (hcomp : IsCompact Pset) (hconv : Convex ℝ Pset)
    {Vhpr Vhdu : Submodule ℝ V} [FiniteDimensional ℝ Vhpr] [FiniteDimensional ℝ Vhdu]
    (hdim_h : Module.finrank ℝ Vhpr = Module.finrank ℝ Vhdu)
    {Vrpr Vrdu : ℕ → Submodule ℝ V}
    [∀ m, FiniteDimensional ℝ (Vrpr m)] [∀ m, FiniteDimensional ℝ (Vrdu m)]
    (hdim_r : ∀ m : ℕ, Module.finrank ℝ (Vrpr m) = Module.finrank ℝ (Vrdu m))
    (hsub_pr : ∀ m : ℕ, Vrpr m ≤ Vhpr) (hsub_du : ∀ m : ℕ, Vrdu m ≤ Vhdu)
    {Θ : E → ℝ} {a : E → V →L[ℝ] V →L[ℝ] ℝ} {l j : E → V →L[ℝ] ℝ}
    {k : E → V →L[ℝ] V →L[ℝ] ℝ}
    {u_h : E → Vhpr} {p_h : ℕ → V} {u_r : (m : ℕ) → E → Vrpr m} {p_r : ℕ → V}
    (μ μ_AGC : ℕ → E) {c : ℝ} (hc : 0 < c) (hmem : ∀ m : ℕ, μ m ∈ Pset)
    (hΘ : ∀ m, DifferentiableAt ℝ Θ (μ m)) (ha : ∀ m, DifferentiableAt ℝ a (μ m))
    (hl : ∀ m, DifferentiableAt ℝ l (μ m)) (hj : ∀ m, DifferentiableAt ℝ j (μ m))
    (hk : ∀ m, DifferentiableAt ℝ k (μ m))
    (hk_symm : ∀ m : ℕ, ∀ w₁ w₂ : V, k (μ m) w₁ w₂ = k (μ m) w₂ w₁)
    {α_h α_r : ℕ → ℝ}
    (hα_h : ∀ m, ((a (μ m)).bilinearComp Vhpr.subtypeL Vhdu.subtypeL).SatisfiesInfSupWith (α_h m))
    (hα_r : ∀ m : ℕ,
      ((a (μ m)).bilinearComp (Vrpr m).subtypeL (Vrdu m).subtypeL).SatisfiesInfSupWith (α_r m))
    (hu_h_sol : ∀ m, ∀ᶠ ν in 𝓝 (μ m), IsDiscretePrimalSolution (a ν) (l ν) Vhpr Vhdu (u_h ν : V))
    (hp_h_sol : ∀ m : ℕ,
      IsDiscreteDualSolution (a (μ m)) (j (μ m)) (k (μ m)) Vhpr Vhdu (u_h (μ m) : V) (p_h m))
    (hu_h_mem : ∀ m : ℕ, (u_h (μ m) : V) ∈ Vrpr m) (hp_h_mem : ∀ m : ℕ, p_h m ∈ Vrdu m)
    (hu_r_sol : ∀ m : ℕ, ∀ᶠ ν in 𝓝 (μ m),
      IsDiscretePrimalSolution (a ν) (l ν) (Vrpr m) (Vrdu m) (u_r m ν : V))
    (hp_r_sol : ∀ m, IsDiscreteDualSolution (a (μ m)) (j (μ m)) (k (μ m)) (Vrpr m) (Vrdu m)
        (u_r m (μ m) : V) (p_r m))
    (hJ_cont : ContinuousOn (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_h ν : V)) Pset)
    (hg_cont : ContinuousOn (reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_h ν : V))) Pset)
    (harmijo : ∀ m : ℕ,
      c * ‖μ m - Optimization.metricProj Pset
        (μ m - reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_r m ν : V)) (μ m))‖ ^ 2 ≤
        quadraticObjective (Θ (μ m)) (j (μ m)) (k (μ m)) (u_r m (μ m) : V) -
          quadraticObjective (Θ (μ_AGC m)) (j (μ_AGC m)) (k (μ_AGC m)) (u_r m (μ_AGC m) : V))
    (hsuff : ∀ m, SatisfiesSufficientDecrease
      (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r (m + 1) ν : V))
      (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r m ν : V)) (μ (m + 1)) (μ_AGC m)) :
    (Optimization.clusterSet μ).Nonempty ∧
      ∀ μBar ∈ Optimization.clusterSet μ,
        μBar ∈ Pset ∧
          ‖μBar - Optimization.metricProj Pset
            (μBar - reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_h ν : V)) μBar)‖ = 0 ∧
          Optimization.projectedGradient Pset
            (reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_h ν : V)) μBar) μBar = 0 := by
  have hcons_val : ∀ m : ℕ,
      quadraticObjective (Θ (μ m)) (j (μ m)) (k (μ m)) (u_r m (μ m) : V) =
        quadraticObjective (Θ (μ m)) (j (μ m)) (k (μ m)) (u_h (μ m) : V) := by
    intro m
    obtain ⟨hu_eq, _⟩ := pg_exact_of_mem_subspace (γk := 0) (hdim_r m) (hsub_pr m) (hsub_du m)
      (hu_h_sol m).self_of_nhds (hp_h_sol m) (hu_h_mem m) (hp_h_mem m)
      (hu_r_sol m).self_of_nhds (hp_r_sol m) (hα_r m)
    rw [hu_eq]
  have hcons_grad : ∀ m : ℕ,
      reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_r m ν : V)) (μ m) =
        reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_h ν : V)) (μ m) := fun m ↦
    pg_rieszGrad_exact_of_mem_subspace hdim_h (hdim_r m) (hsub_pr m) (hsub_du m)
      (hΘ m).hasFDerivAt (ha m).hasFDerivAt (hl m).hasFDerivAt (hj m).hasFDerivAt
      (hk m).hasFDerivAt (hk_symm m) (hα_h m) (hα_r m) (hu_h_sol m) (hp_h_sol m)
      (hu_h_mem m) (hp_h_mem m) (hu_r_sol m) (hp_r_sol m)
  exact tr_rb_exists_critical_accumulation_point hcomp hconv hJ_cont
    (fun m ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r m ν : V)) hg_cont
    (fun m ↦ reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_r m ν : V)))
    μ μ_AGC hc hmem hcons_val hcons_grad harmijo hsuff

/-- **End-to-End PG-TR-RB Convergence with Explicit Armijo Cauchy Steps (Theorem 2.2)**:
Specializes `pg_tr_rb_convergence` when each generalized Cauchy point
$\mu_{\mathrm{AGC}}^{(m)} = \mathrm{P}_{\mathcal{P}}(\mu^{(m)} -
t^{(m)} \nabla \hat{\mathcal{J}}_r^{(m)}(\mu^{(m)}))$ uses a step size
$0 < t_{\min} \le t^{(m)} \le \min(1, 1 / (2 L_r))$ for reduced objectives that are $L_r$-smooth
on $\mathcal{P}$, deriving the uniform Armijo decrease bound directly from
`armijo_cauchy_decrease_of_step_lower_bound`. -/
theorem pg_tr_rb_convergence_armijo {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Pset : Set E} (hcomp : IsCompact Pset) (hconv : Convex ℝ Pset)
    {Vhpr Vhdu : Submodule ℝ V} [FiniteDimensional ℝ Vhpr] [FiniteDimensional ℝ Vhdu]
    (hdim_h : Module.finrank ℝ Vhpr = Module.finrank ℝ Vhdu)
    {Vrpr Vrdu : ℕ → Submodule ℝ V}
    [∀ m, FiniteDimensional ℝ (Vrpr m)] [∀ m, FiniteDimensional ℝ (Vrdu m)]
    (hdim_r : ∀ m : ℕ, Module.finrank ℝ (Vrpr m) = Module.finrank ℝ (Vrdu m))
    (hsub_pr : ∀ m : ℕ, Vrpr m ≤ Vhpr) (hsub_du : ∀ m : ℕ, Vrdu m ≤ Vhdu)
    {Θ : E → ℝ} {a : E → V →L[ℝ] V →L[ℝ] ℝ} {l j : E → V →L[ℝ] ℝ}
    {k : E → V →L[ℝ] V →L[ℝ] ℝ}
    {u_h : E → Vhpr} {p_h : ℕ → V} {u_r : (m : ℕ) → E → Vrpr m} {p_r : ℕ → V}
    (μ μ_AGC : ℕ → E) (t : ℕ → ℝ) {t_min L_r : ℝ} (ht_min : 0 < t_min) (hL_r : 0 < L_r)
    (ht_lo : ∀ m : ℕ, t_min ≤ t m) (ht_hi : ∀ m : ℕ, t m ≤ min 1 (1 / (2 * L_r)))
    (hAGC : ∀ m : ℕ, μ_AGC m = projectedCauchyPoint Pset (μ m)
      (reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_r m ν : V)) (μ m)) (t m))
    (hmem : ∀ m : ℕ, μ m ∈ Pset)
    (hΘ : ∀ m, DifferentiableAt ℝ Θ (μ m)) (ha : ∀ m, DifferentiableAt ℝ a (μ m))
    (hl : ∀ m, DifferentiableAt ℝ l (μ m)) (hj : ∀ m, DifferentiableAt ℝ j (μ m))
    (hk : ∀ m, DifferentiableAt ℝ k (μ m))
    (hk_symm : ∀ m : ℕ, ∀ w₁ w₂ : V, k (μ m) w₁ w₂ = k (μ m) w₂ w₁)
    {α_h α_r : ℕ → ℝ}
    (hα_h : ∀ m, ((a (μ m)).bilinearComp Vhpr.subtypeL Vhdu.subtypeL).SatisfiesInfSupWith (α_h m))
    (hα_r : ∀ m : ℕ,
      ((a (μ m)).bilinearComp (Vrpr m).subtypeL (Vrdu m).subtypeL).SatisfiesInfSupWith (α_r m))
    (hu_h_sol : ∀ m, ∀ᶠ ν in 𝓝 (μ m), IsDiscretePrimalSolution (a ν) (l ν) Vhpr Vhdu (u_h ν : V))
    (hp_h_sol : ∀ m : ℕ,
      IsDiscreteDualSolution (a (μ m)) (j (μ m)) (k (μ m)) Vhpr Vhdu (u_h (μ m) : V) (p_h m))
    (hu_h_mem : ∀ m : ℕ, (u_h (μ m) : V) ∈ Vrpr m) (hp_h_mem : ∀ m : ℕ, p_h m ∈ Vrdu m)
    (hu_r_sol : ∀ m : ℕ, ∀ᶠ ν in 𝓝 (μ m),
      IsDiscretePrimalSolution (a ν) (l ν) (Vrpr m) (Vrdu m) (u_r m ν : V))
    (hp_r_sol : ∀ m, IsDiscreteDualSolution (a (μ m)) (j (μ m)) (k (μ m)) (Vrpr m) (Vrdu m)
        (u_r m (μ m) : V) (p_r m))
    (hJ_cont : ContinuousOn (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_h ν : V)) Pset)
    (hg_cont : ContinuousOn (reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_h ν : V))) Pset)
    (hJ_r_diff : ∀ m : ℕ, ∀ z ∈ Pset,
      DifferentiableAt ℝ (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r m ν : V)) z)
    (hJ_r_lip : ∀ m : ℕ, ∀ x ∈ Pset, ∀ y ∈ Pset,
      ‖reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_r m ν : V)) x -
        reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_r m ν : V)) y‖ ≤ L_r * ‖x - y‖)
    (hsuff : ∀ m, SatisfiesSufficientDecrease
      (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r (m + 1) ν : V))
      (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r m ν : V)) (μ (m + 1)) (μ_AGC m)) :
    (Optimization.clusterSet μ).Nonempty ∧
      ∀ μBar ∈ Optimization.clusterSet μ,
        μBar ∈ Pset ∧
          ‖μBar - Optimization.metricProj Pset
            (μBar - reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_h ν : V)) μBar)‖ = 0 ∧
          Optimization.projectedGradient Pset
            (reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_h ν : V)) μBar) μBar = 0 := by
  have harmijo : ∀ m : ℕ,
      (t_min / 2) * ‖μ m - Optimization.metricProj Pset
        (μ m - reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_r m ν : V)) (μ m))‖ ^ 2 ≤
        quadraticObjective (Θ (μ m)) (j (μ m)) (k (μ m)) (u_r m (μ m) : V) -
          quadraticObjective (Θ (μ_AGC m)) (j (μ_AGC m)) (k (μ_AGC m)) (u_r m (μ_AGC m) : V) := by
    intro m
    rw [hAGC m]
    exact armijo_cauchy_decrease_of_step_lower_bound hcomp.isClosed hconv hL_r
      (fun z hz ↦ hasFDerivAt_reducedObjectiveRieszGrad (hJ_r_diff m z hz))
      (hJ_r_lip m) (hmem m) ht_min
      (ht_lo m) ((ht_hi m).trans (min_le_left _ _)) ((ht_hi m).trans (min_le_right _ _))
  exact pg_tr_rb_convergence hcomp hconv hdim_h hdim_r hsub_pr hsub_du μ μ_AGC (half_pos ht_min)
    hmem hΘ ha hl hj hk hk_symm hα_h hα_r hu_h_sol hp_h_sol hu_h_mem hp_h_mem
    hu_r_sol hp_r_sol hJ_cont hg_cont harmijo hsuff

end Convergence

section BoxConvergence

/-- **End-to-End PG-TR-RB Convergence on Box-Constrained Parameter Sets**:
Specializes `pg_tr_rb_convergence` to `boxParamSet μa μb` on `EuclideanSpace ℝ (Fin P)` via
`isCompact_boxParamSet` and `convex_boxParamSet`. -/
theorem pg_tr_rb_convergence_boxParamSet {P : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μa μb : EuclideanSpace ℝ (Fin P)}
    {Vhpr Vhdu : Submodule ℝ V} [FiniteDimensional ℝ Vhpr] [FiniteDimensional ℝ Vhdu]
    (hdim_h : Module.finrank ℝ Vhpr = Module.finrank ℝ Vhdu)
    {Vrpr Vrdu : ℕ → Submodule ℝ V}
    [∀ m, FiniteDimensional ℝ (Vrpr m)] [∀ m, FiniteDimensional ℝ (Vrdu m)]
    (hdim_r : ∀ m : ℕ, Module.finrank ℝ (Vrpr m) = Module.finrank ℝ (Vrdu m))
    (hsub_pr : ∀ m : ℕ, Vrpr m ≤ Vhpr) (hsub_du : ∀ m : ℕ, Vrdu m ≤ Vhdu)
    {Θ : EuclideanSpace ℝ (Fin P) → ℝ}
    {a k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {l j : EuclideanSpace ℝ (Fin P) → V →L[ℝ] ℝ}
    {u_h : EuclideanSpace ℝ (Fin P) → Vhpr} {p_h : ℕ → V}
    {u_r : (m : ℕ) → EuclideanSpace ℝ (Fin P) → Vrpr m} {p_r : ℕ → V}
    (μ μ_AGC : ℕ → EuclideanSpace ℝ (Fin P)) {c : ℝ} (hc : 0 < c)
    (hmem : ∀ m : ℕ, μ m ∈ boxParamSet μa μb)
    (hΘ : ∀ m, DifferentiableAt ℝ Θ (μ m)) (ha : ∀ m, DifferentiableAt ℝ a (μ m))
    (hl : ∀ m, DifferentiableAt ℝ l (μ m)) (hj : ∀ m, DifferentiableAt ℝ j (μ m))
    (hk : ∀ m, DifferentiableAt ℝ k (μ m))
    (hk_symm : ∀ m : ℕ, ∀ w₁ w₂ : V, k (μ m) w₁ w₂ = k (μ m) w₂ w₁)
    {α_h α_r : ℕ → ℝ}
    (hα_h : ∀ m, ((a (μ m)).bilinearComp Vhpr.subtypeL Vhdu.subtypeL).SatisfiesInfSupWith (α_h m))
    (hα_r : ∀ m : ℕ,
      ((a (μ m)).bilinearComp (Vrpr m).subtypeL (Vrdu m).subtypeL).SatisfiesInfSupWith (α_r m))
    (hu_h_sol : ∀ m, ∀ᶠ ν in 𝓝 (μ m), IsDiscretePrimalSolution (a ν) (l ν) Vhpr Vhdu (u_h ν : V))
    (hp_h_sol : ∀ m : ℕ,
      IsDiscreteDualSolution (a (μ m)) (j (μ m)) (k (μ m)) Vhpr Vhdu (u_h (μ m) : V) (p_h m))
    (hu_h_mem : ∀ m : ℕ, (u_h (μ m) : V) ∈ Vrpr m) (hp_h_mem : ∀ m : ℕ, p_h m ∈ Vrdu m)
    (hu_r_sol : ∀ m : ℕ, ∀ᶠ ν in 𝓝 (μ m),
      IsDiscretePrimalSolution (a ν) (l ν) (Vrpr m) (Vrdu m) (u_r m ν : V))
    (hp_r_sol : ∀ m, IsDiscreteDualSolution (a (μ m)) (j (μ m)) (k (μ m)) (Vrpr m) (Vrdu m)
        (u_r m (μ m) : V) (p_r m))
    (hJ_cont : ContinuousOn (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_h ν : V))
      (boxParamSet μa μb))
    (hg_cont : ContinuousOn (reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_h ν : V)))
      (boxParamSet μa μb))
    (harmijo : ∀ m : ℕ,
      c * ‖μ m - Optimization.metricProj (boxParamSet μa μb)
        (μ m - reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_r m ν : V)) (μ m))‖ ^ 2 ≤
        quadraticObjective (Θ (μ m)) (j (μ m)) (k (μ m)) (u_r m (μ m) : V) -
          quadraticObjective (Θ (μ_AGC m)) (j (μ_AGC m)) (k (μ_AGC m)) (u_r m (μ_AGC m) : V))
    (hsuff : ∀ m, SatisfiesSufficientDecrease
      (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r (m + 1) ν : V))
      (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u_r m ν : V)) (μ (m + 1)) (μ_AGC m)) :
    (Optimization.clusterSet μ).Nonempty ∧
      ∀ μBar ∈ Optimization.clusterSet μ,
        μBar ∈ boxParamSet μa μb ∧
          ‖μBar - Optimization.metricProj (boxParamSet μa μb)
            (μBar - reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_h ν : V)) μBar)‖ = 0 ∧
          Optimization.projectedGradient (boxParamSet μa μb)
            (reducedObjectiveRieszGrad Θ j k (fun ν ↦ (u_h ν : V)) μBar) μBar = 0 :=
  pg_tr_rb_convergence (isCompact_boxParamSet μa μb) (convex_boxParamSet μa μb)
    hdim_h hdim_r hsub_pr hsub_du μ μ_AGC hc hmem hΘ ha hl hj hk hk_symm hα_h hα_r
    hu_h_sol hp_h_sol hu_h_mem hp_h_mem hu_r_sol hp_r_sol hJ_cont hg_cont harmijo hsuff

end BoxConvergence

end Papers.arxiv_2105_01433
