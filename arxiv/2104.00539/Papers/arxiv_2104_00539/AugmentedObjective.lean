module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2104_00539.ErrorRegularityDefs
public import Papers.arxiv_2104_00539.SgdConvergence

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Calculus.Gradient

/-!
# Parametric Composition Regularity and Augmented Mean-Error Convergence

Extension of open-ball `C^2` error bounds (`IsErrorC2BoundedOn E G`, `0 < G`) to the closed target
ball `closedBall 0 G` under joint continuity of `E` (strictly weakening the standing
differentiability assumption at `main.tex:335, 606`), parametric `C^1` composition regularity on
compact input-weight cylinders, uniform gradient Lipschitzness on finite open input balls,
measurability and differentiation under the integral sign for `meanError`, and almost-sure
convergence of stochastic gradient descent on the augmented loss
`(Λ, x) ↦ E (F x Λ) (g x) + α Λ` under ball-restricted adequacy `IsAdequateAugmentationOn` in
Hao Wu, *A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm*
(`main.tex`, lines 498–546 and 735–783, `arXiv:2104.00539v1`).

## Main declarations

- `Papers.arxiv_2104_00539.eball_zero_ofReal_eq_ball`, `pos_of_measure_ball_eq_one`,
  `meanError`, `meanError_def`, `meanError_eq_integral`, `meanError_congr_ball`.
- `Papers.arxiv_2104_00539.closedBall_error_c1_bounds_of_isErrorC2BoundedOn`,
  `contDiff_one_error_slice_of_isErrorC2BoundedOn`, `contDiff_one_error_comp`,
  `contDiff_one_augLoss`, `exists_augLoss_bound`, `exists_gradient_augLoss_bound`,
  `exists_pos_ge_sgdGradSup_augLoss`, `isUniformGradLipschitzOn_augLoss`.
- `Papers.arxiv_2104_00539.aestronglyMeasurable_error_comp`, `integrable_error_comp`,
  `integral_augLoss_eq_meanError_add`, `hasGradientAt_meanError`, `gradient_meanError_add`,
  `gradient_integral_augLoss`, `augObjective_convergence`,
  `exists_augObjective_convergence_witness`.

## Source correspondence

- `` (`main.tex`, L498–546) and `` (`main.tex`, L735–783):
  finite `ρ < ∞` (`Metric.ball 0 ρ`) with literal open-ball `IsErrorC2BoundedOn E G` (`0 < G`),
  `Continuous (Function.uncurry E)` (strictly weakening the standing differentiability assumption
  at `main.tex:335, 606`), and open-ball target/adequacy/coercivity bounds
  (`IsAdequateAugmentationOn`); see `Papers/arxiv_2104_00539/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Metric Set Topology Optimization
open scoped NNReal ENNReal MeasureTheory InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2104_00539

section MeanErrorDefs

/-- Agreement between `Metric.eball 0 (ENNReal.ofReal ρ)` and `Metric.ball 0 ρ` for all `ρ : ℝ`. -/
theorem eball_zero_ofReal_eq_ball {E : Type*} [SeminormedAddCommGroup E] (ρ : ℝ) :
    Metric.eball (0 : E) (ENNReal.ofReal ρ) = Metric.ball (0 : E) ρ := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [ENNReal.ofReal_eq_zero.mpr hρ, Metric.eball_zero, Metric.ball_eq_empty.mpr hρ]
  · ext x; rw [Metric.mem_eball, Metric.mem_ball, edist_dist]; exact ENNReal.ofReal_lt_ofReal_iff hρ

/-- Any measure assigning `μ (Metric.ball 0 ρ) = 1` forces `0 < ρ`. -/
theorem pos_of_measure_ball_eq_one {nIn : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin nIn))} {ρ : ℝ}
    (hμ : μ (Metric.ball 0 ρ) = 1) : 0 < ρ := by
  by_contra hle; rw [Metric.ball_eq_empty.mpr (not_lt.mp hle), measure_empty] at hμ
  exact zero_ne_one hμ

variable {nIn nOut N : ℕ}

/-- Mean error functional `ℰ(Λ) = ∫ x in Metric.ball 0 ρ, E (F x Λ) (g x) ∂μ` (``,
L531; ``, L768). -/
noncomputable def meanError (μ : Measure (EuclideanSpace ℝ (Fin nIn))) (ρ : ℝ)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut))
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut))
    (Λ : EuclideanSpace ℝ (Fin N)) : ℝ := ∫ x in Metric.ball 0 ρ, E (F x Λ) (g x) ∂μ

/-- Definitional unfolding of `meanError`. -/
theorem meanError_def (μ : Measure (EuclideanSpace ℝ (Fin nIn))) (ρ : ℝ)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut))
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)) (Λ : EuclideanSpace ℝ (Fin N)) :
    meanError μ ρ E F g Λ = ∫ x in Metric.ball 0 ρ, E (F x Λ) (g x) ∂μ := by rfl

/-- When `μ (Metric.ball 0 ρ) = 1` on a probability space, `meanError` equals the full integral. -/
theorem meanError_eq_integral {μ : Measure (EuclideanSpace ℝ (Fin nIn))} [IsProbabilityMeasure μ]
    {ρ : ℝ} (hμ : μ (Metric.ball 0 ρ) = 1)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut))
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)) (Λ : EuclideanSpace ℝ (Fin N)) :
    meanError μ ρ E F g Λ = ∫ x, E (F x Λ) (g x) ∂μ := by
  have hμ_eb : μ (Metric.eball 0 (ENNReal.ofReal ρ)) = 1 := by rwa [eball_zero_ofReal_eq_ball]
  rw [meanError_def, ← eball_zero_ofReal_eq_ball]
  exact setIntegral_eball_eq_integral hμ_eb (fun x ↦ E (F x Λ) (g x))

/-- Domain invariance of `meanError`: if `g₁` and `g₂` agree on `Metric.ball 0 ρ`, then
`meanError μ ρ E F g₁ Λ = meanError μ ρ E F g₂ Λ`. -/
theorem meanError_congr_ball (μ : Measure (EuclideanSpace ℝ (Fin nIn))) (ρ : ℝ)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut))
    {g₁ g₂ : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    (hg : ∀ x ∈ Metric.ball 0 ρ, g₁ x = g₂ x) (Λ : EuclideanSpace ℝ (Fin N)) :
    meanError μ ρ E F g₁ Λ = meanError μ ρ E F g₂ Λ := by
  rw [meanError_def, meanError_def]
  exact setIntegral_congr_fun measurableSet_ball fun x hx ↦ by rw [hg x hx]

end MeanErrorDefs

section CompositionHelpers

private lemma contDiff_slice_right {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {n : WithTop ℕ∞} {F : E₁ → E₂ → E₃} (hF : ContDiff ℝ n (Function.uncurry F)) (x : E₁) :
    ContDiff ℝ n (F x) := hF.comp (contDiff_const.prodMk contDiff_id)

private lemma hasFDerivAt_const_prod_id {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (x : E₁) (w : E₂) :
    HasFDerivAt (fun w' : E₂ ↦ (x, w')) (ContinuousLinearMap.inr ℝ E₁ E₂) w :=
  ((hasFDerivAt_const x w).prodMk (hasFDerivAt_id w)).congr_fderiv (by ext v <;> rfl)

private lemma exists_compact_cylinder_fderiv_bounds {nIn nOut N : ℕ}
    {F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut)}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (ρ r : ℝ) :
    ∃ (R_F B₁ B₂ : ℝ), 0 < R_F ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin nIn)) ρ,
      ∀ Λ ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r,
        F x Λ ∈ ball 0 R_F ∧ ‖fderiv ℝ (F x) Λ‖ ≤ B₁ ∧
        ∀ Λ' ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r,
          ‖fderiv ℝ (F x) Λ - fderiv ℝ (F x) Λ'‖ ≤ B₂ * ‖Λ - Λ'‖ ∧
          ‖F x Λ - F x Λ'‖ ≤ B₁ * ‖Λ - Λ'‖ := by
  let Ein := EuclideanSpace ℝ (Fin nIn); let Ew := EuclideanSpace ℝ (Fin N)
  let Eout := EuclideanSpace ℝ (Fin nOut)
  have hK : IsCompact (closedBall (0 : Ein) ρ ×ˢ closedBall (0 : Ew) r) :=
    (isCompact_closedBall 0 ρ).prod (isCompact_closedBall 0 r)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
  let inrL : Ew →L[ℝ] Ein × Ew := ContinuousLinearMap.inr ℝ Ein Ew
  let D₁ : Ein × Ew → (Ew →L[ℝ] Eout) := fun p ↦
    ((ContinuousLinearMap.compL ℝ Ew (Ein × Ew) Eout).flip inrL) (fderiv ℝ (Function.uncurry F) p)
  have hF_diff : Differentiable ℝ (Function.uncurry F) := hF.differentiable (by decide)
  have hD₁_eq : ∀ x Λ, fderiv ℝ (F x) Λ = D₁ (x, Λ) := fun x Λ ↦
    ((hF_diff (x, Λ)).hasFDerivAt.comp Λ (hasFDerivAt_const_prod_id x Λ)).fderiv
  have hD₁_c1 : ContDiff ℝ 1 D₁ :=
    ((ContinuousLinearMap.compL ℝ Ew (Ein × Ew) Eout).flip inrL).contDiff.comp
      (contDiff_succ_iff_fderiv.mp hF).2.2
  obtain ⟨hD₁_diff, hD₁_fderiv_cont⟩ := contDiff_one_iff_fderiv.mp hD₁_c1
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hD₁_c1.continuous.continuousOn
  have hD₂_cont : Continuous (fun p : Ein × Ew ↦ (fderiv ℝ D₁ p).comp inrL) :=
    ((ContinuousLinearMap.compL ℝ Ew (Ein × Ew) (Ew →L[ℝ] Eout)).flip inrL).continuous.comp
      hD₁_fderiv_cont
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn hD₂_cont.continuousOn
  have hB₁_bd : ∀ x ∈ closedBall (0 : Ein) ρ, ∀ Λ ∈ closedBall (0 : Ew) r,
      F x Λ ∈ ball 0 (max C₀ 0 + 1) ∧ ‖fderiv ℝ (F x) Λ‖ ≤ max C₁ 0 := fun x hx Λ hΛ ↦
    ⟨mem_ball_zero_iff.mpr (by
        have h0 := hC₀ (x, Λ) ⟨hx, hΛ⟩
        dsimp only [Function.uncurry] at h0; linarith [le_max_left C₀ 0]),
      by rw [hD₁_eq x Λ]; exact (hC₁ (x, Λ) ⟨hx, hΛ⟩).trans (le_max_left C₁ 0)⟩
  refine ⟨max C₀ 0 + 1, max C₁ 0, max C₂ 0, by positivity, le_max_right C₁ 0, le_max_right C₂ 0,
    fun x hx Λ hΛ ↦ ⟨(hB₁_bd x hx Λ hΛ).1, (hB₁_bd x hx Λ hΛ).2, fun Λ' hΛ' ↦ ⟨?_, ?_⟩⟩⟩
  · rw [hD₁_eq x Λ, hD₁_eq x Λ']
    exact (convex_closedBall (0 : Ew) r).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ ((hD₁_diff (x, w)).hasFDerivAt.comp w
        (hasFDerivAt_const_prod_id x w)).differentiableAt)
      (fun w hw ↦ by
        rw [((hD₁_diff (x, w)).hasFDerivAt.comp w (hasFDerivAt_const_prod_id x w)).fderiv]
        exact (hC₂ (x, w) ⟨hx, hw⟩).trans (le_max_left C₂ 0)) hΛ' hΛ
  · exact (convex_closedBall (0 : Ew) r).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (contDiff_slice_right hF x).differentiable (by decide) w)
      (fun w hw ↦ (hB₁_bd x hx w hw).2) hΛ' hΛ

private lemma inner_gradient_comp_apply {N nOut : ℕ} {u : EuclideanSpace ℝ (Fin nOut) → ℝ}
    {h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut)} {Λ : EuclideanSpace ℝ (Fin N)}
    (hu : DifferentiableAt ℝ u (h Λ)) (hh : DifferentiableAt ℝ h Λ)
    (v : EuclideanSpace ℝ (Fin N)) :
    ⟪gradient (u ∘ h) Λ, v⟫_ℝ = ⟪gradient u (h Λ), fderiv ℝ h Λ v⟫_ℝ := by
  simpa only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply] using
    congrArg (· v) ((hu.comp Λ hh).hasGradientAt.hasFDerivAt.unique
      (hu.hasGradientAt.hasFDerivAt.comp Λ hh.hasFDerivAt))

private lemma norm_le_of_inner_self_le_mul_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : E} {C : ℝ} (hC : 0 ≤ C) (h : ⟪w, w⟫_ℝ ≤ C * ‖w‖) : ‖w‖ ≤ C := by
  rw [real_inner_self_eq_norm_sq] at h
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos <;> nlinarith

private lemma error_c2_parts_le {m : ℕ}
    {E : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {z y : EuclideanSpace ℝ (Fin m)} {Γ : ℝ}
    (h : |E z y| + ‖gradient (fun w ↦ E w y) z‖ +
      Real.sqrt (((hessianMatrix (fun w ↦ E w y) z)ᵀ * hessianMatrix (fun w ↦ E w y) z).trace) ≤
      Γ) :
    |E z y| ≤ Γ ∧ ‖gradient (fun w ↦ E w y) z‖ ≤ Γ ∧
      Real.sqrt (((hessianMatrix (fun w ↦ E w y) z)ᵀ * hessianMatrix (fun w ↦ E w y) z).trace) ≤
      Γ := by
  have h0 := abs_nonneg (E z y); have h1 := norm_nonneg (gradient (fun w ↦ E w y) z)
  have h2 := Real.sqrt_nonneg
    (((hessianMatrix (fun w ↦ E w y) z)ᵀ * hessianMatrix (fun w ↦ E w y) z).trace)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma error_taylor_bound_of_contDiff_two {m : ℕ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : ContDiff ℝ 2 u) {r Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hderiv : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r, ‖fderiv ℝ (gradient u) w‖ ≤ Γ)
    {z w : EuclideanSpace ℝ (Fin m)} (hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r)
    (hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r) :
    |u w - u z - ⟪gradient u z, w - z⟫_ℝ| ≤ Γ / 2 * ‖w - z‖ ^ 2 := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by decide)
  have hu_grad_diff : Differentiable ℝ (gradient u) := by
    have hgrad_eq : gradient u = fun v ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ u v) := by
      ext v ξ
      rw [((hu_diff v).hasGradientAt).hasFDerivAt.fderiv, LinearIsometryEquiv.symm_apply_apply]
    rw [hgrad_eq]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.contDiff.comp
      (contDiff_succ_iff_fderiv.mp hu).2.2).differentiable one_ne_zero
  have hlip : ∀ a ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r,
      ∀ b ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r, ‖gradient u a - gradient u b‖ ≤ Γ * ‖a - b‖ :=
    fun a ha b hb ↦ (convex_ball 0 r).norm_image_sub_le_of_norm_fderiv_le
      (fun v _ ↦ hu_grad_diff v) hderiv hb ha
  have hlipOn : LipschitzOnWith (⟨Γ, hΓ⟩ : ℝ≥0) (gradient u) (ball 0 r) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hlip a ha b hb
  have hup := descent_lemma_of_lipschitzOn (convex_ball (0 : EuclideanSpace ℝ (Fin m)) r)
    (fun v _ ↦ (hu_diff v).hasGradientAt) hΓ hlipOn (fun a ha b hb ↦ hlip b hb a ha) hz hw
  have hneg_grad : ∀ v, gradient (fun v' ↦ -u v') v = -gradient u v := fun v ↦
    (hasGradientAt_iff_hasFDerivAt.mpr <|
      ((hu_diff v).hasGradientAt.hasFDerivAt.neg).congr_fderiv (map_neg _ _).symm).gradient
  have hneg_lip : ∀ a ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r,
      ∀ b ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r,
        ‖gradient (fun v' ↦ -u v') a - gradient (fun v' ↦ -u v') b‖ ≤ Γ * ‖a - b‖ :=
    fun a ha b hb ↦ by
      simp only [hneg_grad, neg_sub_neg]
      rw [norm_sub_rev (gradient u b) (gradient u a)]
      exact hlip a ha b hb
  have hneg_lipOn : LipschitzOnWith (⟨Γ, hΓ⟩ : ℝ≥0) (gradient (fun v' ↦ -u v')) (ball 0 r) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hneg_lip a ha b hb
  have hdn := descent_lemma_of_lipschitzOn (convex_ball (0 : EuclideanSpace ℝ (Fin m)) r)
    (fun v _ ↦ ((hu_diff v).neg).hasGradientAt) hΓ hneg_lipOn
    (fun a ha b hb ↦ hneg_lip b hb a ha) hz hw
  change -u w ≤ -u z + ⟪w - z, gradient (fun v' ↦ -u v') z⟫_ℝ + Γ / 2 * ‖w - z‖ ^ 2 at hdn
  rw [hneg_grad z, inner_neg_right] at hdn
  rw [real_inner_comm] at hup hdn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma hasGradientAt_of_taylor_quad_bound {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {u : EuclideanSpace ℝ (Fin m)}
    {z : EuclideanSpace ℝ (Fin m)} {r Γ : ℝ} (hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r)
    (hΓ : 0 < Γ)
    (htay : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r,
      |f w - f z - ⟪u, w - z⟫_ℝ| ≤ Γ / 2 * ‖w - z‖ ^ 2) :
    HasGradientAt f u z := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro c hc
  have hdelta : 0 < min (r - ‖z‖) (c / Γ) :=
    lt_min (sub_pos.mpr (mem_ball_zero_iff.mp hz)) (div_pos hc hΓ)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin m)) hdelta] with h hh
  rw [mem_ball_zero_iff, lt_min_iff] at hh
  have hzw : z + h ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r := by
    rw [mem_ball_zero_iff]
    exact (norm_add_le z h).trans_lt (by linarith)
  have hq := htay (z + h) hzw
  simp only [add_sub_cancel_left] at hq
  have herr_le :
      ‖f (z + h) - f z - (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u) h‖ ≤
        Γ / 2 * ‖h‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] using hq
  have hprod : Γ * ‖h‖ ≤ c := (le_div_iff₀' hΓ).mp hh.2.le
  calc ‖f (z + h) - f z - (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u) h‖
      ≤ Γ / 2 * ‖h‖ ^ 2 := herr_le
    _ ≤ (Γ * ‖h‖) * ‖h‖ := by
        nlinarith [norm_nonneg h, sq_nonneg ‖h‖]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg h)

end CompositionHelpers

section ClosedBallExtension

private lemma closedBall_error_c1_aux {m : ℕ}
    {E : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} {G : ℝ}
    (hE : Continuous (Function.uncurry E)) (hG : 0 < G) (hE_bd : IsErrorC2BoundedOn E G)
    {r : ℝ} (hr : 0 < r) :
    ∃ Γ > 0, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) G,
      ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r,
        |E z y| ≤ Γ ∧ ‖gradient (fun w ↦ E w y) z‖ ≤ Γ ∧
        DifferentiableAt ℝ (fun w ↦ E w y) z ∧
        ∀ z' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r,
          ‖gradient (fun w ↦ E w y) z - gradient (fun w ↦ E w y) z'‖ ≤ Γ * ‖z - z'‖ := by
  obtain ⟨hE_c2, hE_r⟩ := (isErrorC2BoundedOn_iff E G).mp hE_bd
  obtain ⟨Γ, hΓ, hbd⟩ := hE_r r hr
  refine ⟨Γ, hΓ, fun y₀ hy₀ z hz ↦ ?_⟩
  let ySeq : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (1 - 1 / ((k : ℝ) + 2)) • y₀
  have hy_mem : ∀ k : ℕ, ySeq k ∈ ball (0 : EuclideanSpace ℝ (Fin m)) G := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have ht_pos : 0 < 1 - 1 / ((k : ℝ) + 2) := by
      have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hk2
      linarith
    have ht_lt : 1 - 1 / ((k : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hy₀_le : ‖y₀‖ ≤ G := mem_closedBall_zero_iff.mp hy₀
    calc (1 - 1 / ((k : ℝ) + 2)) * ‖y₀‖
        ≤ (1 - 1 / ((k : ℝ) + 2)) * G := mul_le_mul_of_nonneg_left hy₀_le ht_pos.le
      _ < 1 * G := mul_lt_mul_of_pos_right ht_lt hG
      _ = G := one_mul G
  have htend_inv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hk_cast : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    exact (div_lt_comm₀ (by positivity : 0 < (k : ℝ) + 2) hε).mpr (by linarith)
  have hy_tend : Tendsto ySeq atTop (𝓝 y₀) := by
    have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub htend_inv
    simpa only [sub_zero, one_smul] using ht.smul_const y₀
  have hE_cont : Continuous (Function.uncurry E) := hE
  have hE_val_tend : ∀ w : EuclideanSpace ℝ (Fin m),
      Tendsto (fun k ↦ E w (ySeq k)) atTop (𝓝 (E w y₀)) := fun w ↦
    (hE_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hy_tend
  have hval_le : |E z y₀| ≤ Γ :=
    le_of_tendsto ((continuous_abs.comp (hE_cont.comp
      (continuous_const.prodMk continuous_id))).continuousAt.tendsto.comp hy_tend)
      (Eventually.of_forall fun k ↦ (error_c2_parts_le (hbd z (ySeq k) hz (hy_mem k))).1)
  have hgrad_tay : ∀ k (v w : EuclideanSpace ℝ (Fin m)),
      v ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r → w ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r →
      |E w (ySeq k) - E v (ySeq k) -
        ⟪gradient (fun x ↦ E x (ySeq k)) v, w - v⟫_ℝ| ≤ Γ / 2 * ‖w - v‖ ^ 2 :=
    fun k v w hv hw ↦ by
      have hu := hE_c2 (ySeq k) (hy_mem k)
      exact error_taylor_bound_of_contDiff_two hu hΓ.le
        (fun x hx ↦ (opNorm_fderiv_gradient_le_sqrt_trace hu).trans
          (error_c2_parts_le (hbd x (ySeq k) hx (hy_mem k))).2.2) hv hw
  have hgrad_lip_seq : ∀ k (v w : EuclideanSpace ℝ (Fin m)),
      v ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r → w ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r →
      ‖gradient (fun x ↦ E x (ySeq k)) v - gradient (fun x ↦ E x (ySeq k)) w‖ ≤ Γ * ‖v - w‖ :=
    fun k v w hv hw ↦ by
      have hu := hE_c2 (ySeq k) (hy_mem k)
      have hu_grad_diff : Differentiable ℝ (gradient (fun x ↦ E x (ySeq k))) := by
        have hgrad_eq : gradient (fun x ↦ E x (ySeq k)) = fun x ↦
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
              (fderiv ℝ (fun x' ↦ E x' (ySeq k)) x) := by
          ext x ξ
          rw [((hu.differentiable (by decide) x).hasGradientAt).hasFDerivAt.fderiv,
            LinearIsometryEquiv.symm_apply_apply]
        rw [hgrad_eq]
        exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.contDiff.comp
          (contDiff_succ_iff_fderiv.mp hu).2.2).differentiable one_ne_zero
      exact (convex_ball 0 r).norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hu_grad_diff x)
        (fun x hx ↦ (opNorm_fderiv_gradient_le_sqrt_trace hu).trans
          (error_c2_parts_le (hbd x (ySeq k) hx (hy_mem k))).2.2) hw hv
  have hgrad_norm_z0 :
      ‖gradient (fun w ↦ E w y₀) z‖ ≤ Γ ∧ DifferentiableAt ℝ (fun w ↦ E w y₀) z := by
    let gSeq : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ gradient (fun w ↦ E w (ySeq k)) z
    have hg_mem : ∀ k, gSeq k ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) Γ := fun k ↦
      mem_closedBall_zero_iff.mpr (error_c2_parts_le (hbd z (ySeq k) hz (hy_mem k))).2.1
    obtain ⟨u, huK, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) Γ).tendsto_subseq hg_mem
    have htay_lim : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r,
        |E w y₀ - E z y₀ - ⟪u, w - z⟫_ℝ| ≤ Γ / 2 * ‖w - z‖ ^ 2 := fun w hw ↦ by
      have hsub_tend : Tendsto (fun k ↦ |E w (ySeq (φ k)) - E z (ySeq (φ k)) -
          ⟪gSeq (φ k), w - z⟫_ℝ|) atTop (𝓝 |E w y₀ - E z y₀ - ⟪u, w - z⟫_ℝ|) :=
        (((hE_val_tend w).comp hφ_mono.tendsto_atTop).sub
          ((hE_val_tend z).comp hφ_mono.tendsto_atTop) |>.sub
          (hφ_lim.inner tendsto_const_nhds)).abs
      exact le_of_tendsto hsub_tend (Eventually.of_forall fun k ↦ hgrad_tay (φ k) z w hz hw)
    have hhas : HasGradientAt (fun w ↦ E w y₀) u z :=
      hasGradientAt_of_taylor_quad_bound hz hΓ htay_lim
    refine ⟨?_, hhas.differentiableAt⟩
    rw [hhas.gradient]
    exact mem_closedBall_zero_iff.mp huK
  refine ⟨hval_le, hgrad_norm_z0.1, hgrad_norm_z0.2, fun z' hz' ↦ ?_⟩
  let K : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    closedBall 0 Γ ×ˢ closedBall 0 Γ
  have hK : IsCompact K := (isCompact_closedBall 0 Γ).prod (isCompact_closedBall 0 Γ)
  let p : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
    fun k ↦ (gradient (fun w ↦ E w (ySeq k)) z, gradient (fun w ↦ E w (ySeq k)) z')
  have hp_mem : ∀ k, p k ∈ K := fun k ↦
    ⟨mem_closedBall_zero_iff.mpr (error_c2_parts_le (hbd z (ySeq k) hz (hy_mem k))).2.1,
     mem_closedBall_zero_iff.mpr (error_c2_parts_le (hbd z' (ySeq k) hz' (hy_mem k))).2.1⟩
  obtain ⟨⟨u, u'⟩, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hp_mem
  have hu_lim : Tendsto (fun k ↦ (p (φ k)).1) atTop (𝓝 u) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hu'_lim : Tendsto (fun k ↦ (p (φ k)).2) atTop (𝓝 u') :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have htay_u : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r,
      |E w y₀ - E z y₀ - ⟪u, w - z⟫_ℝ| ≤ Γ / 2 * ‖w - z‖ ^ 2 := fun w hw ↦ by
    have hsub_tend : Tendsto (fun k ↦ |E w (ySeq (φ k)) - E z (ySeq (φ k)) -
        ⟪(p (φ k)).1, w - z⟫_ℝ|) atTop (𝓝 |E w y₀ - E z y₀ - ⟪u, w - z⟫_ℝ|) :=
      (((hE_val_tend w).comp hφ_mono.tendsto_atTop).sub
        ((hE_val_tend z).comp hφ_mono.tendsto_atTop) |>.sub
        (hu_lim.inner tendsto_const_nhds)).abs
    exact le_of_tendsto hsub_tend (Eventually.of_forall fun k ↦ hgrad_tay (φ k) z w hz hw)
  have htay_u' : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r,
      |E w y₀ - E z' y₀ - ⟪u', w - z'⟫_ℝ| ≤ Γ / 2 * ‖w - z'‖ ^ 2 := fun w hw ↦ by
    have hsub_tend : Tendsto (fun k ↦ |E w (ySeq (φ k)) - E z' (ySeq (φ k)) -
        ⟪(p (φ k)).2, w - z'⟫_ℝ|) atTop (𝓝 |E w y₀ - E z' y₀ - ⟪u', w - z'⟫_ℝ|) :=
      (((hE_val_tend w).comp hφ_mono.tendsto_atTop).sub
        ((hE_val_tend z').comp hφ_mono.tendsto_atTop) |>.sub
        (hu'_lim.inner tendsto_const_nhds)).abs
    exact le_of_tendsto hsub_tend (Eventually.of_forall fun k ↦ hgrad_tay (φ k) z' w hz' hw)
  have hgu : gradient (fun w ↦ E w y₀) z = u :=
    (hasGradientAt_of_taylor_quad_bound hz hΓ htay_u).gradient
  have hgu' : gradient (fun w ↦ E w y₀) z' = u' :=
    (hasGradientAt_of_taylor_quad_bound hz' hΓ htay_u').gradient
  rw [hgu, hgu']
  exact le_of_tendsto (hu_lim.sub hu'_lim).norm
    (Eventually.of_forall fun k ↦ hgrad_lip_seq (φ k) z z' hz hz')

/-- Under joint continuity `hE : Continuous (Function.uncurry E)` (strictly weakening the
standing differentiability assumption at `main.tex:335, 606`), `0 < G`, and open-ball
`C^2`-boundedness `IsErrorC2BoundedOn E G`, the uniform value, gradient norm, and
gradient-Lipschitz bounds extend from `ball 0 r × ball 0 G` to `ball 0 r × closedBall 0 G`. -/
theorem closedBall_error_c1_bounds_of_isErrorC2BoundedOn {m : ℕ}
    {E : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} {G : ℝ}
    (hE : Continuous (Function.uncurry E)) (hG : 0 < G) (hE_bd : IsErrorC2BoundedOn E G)
    {r : ℝ} (hr : 0 < r) :
    ∃ Γ > 0, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) G,
      ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r,
        |E z y| ≤ Γ ∧ ‖gradient (fun w ↦ E w y) z‖ ≤ Γ ∧
        ∀ z' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r,
          ‖gradient (fun w ↦ E w y) z - gradient (fun w ↦ E w y) z'‖ ≤ Γ * ‖z - z'‖ := by
  obtain ⟨Γ, hΓ, hbd⟩ := closedBall_error_c1_aux hE hG hE_bd hr
  exact ⟨Γ, hΓ, fun y hy z hz ↦
    let ⟨h1, h2, _, h3⟩ := hbd y hy z hz
    ⟨h1, h2, h3⟩⟩

/-- For every `y ∈ closedBall 0 G`, `z ↦ E z y` is `C^1` (`ContDiff ℝ 1`) under joint continuity
`hE` (strictly weakening the standing differentiability assumption at `main.tex:335, 606`),
`0 < G`, and `IsErrorC2BoundedOn E G`. -/
theorem contDiff_one_error_slice_of_isErrorC2BoundedOn {m : ℕ}
    {E : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} {G : ℝ}
    (hE : Continuous (Function.uncurry E)) (hG : 0 < G) (hE_bd : IsErrorC2BoundedOn E G)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ closedBall 0 G) :
    ContDiff ℝ 1 (fun z ↦ E z y) := by
  have hdiff : Differentiable ℝ (fun z ↦ E z y) := fun z ↦ by
    obtain ⟨_, _, hbd⟩ :=
      closedBall_error_c1_aux hE hG hE_bd (show 0 < ‖z‖ + 1 by positivity)
    exact (hbd y hy z (by rw [mem_ball_zero_iff]; linarith)).2.2.1
  rw [contDiff_one_iff_fderiv]
  refine ⟨hdiff, ?_⟩
  have hgrad_cont : Continuous (gradient (fun z ↦ E z y)) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    let r : ℝ := ‖z₀‖ + 1
    have hr : 0 < r := by positivity
    obtain ⟨Γ, hΓ, hbd⟩ := closedBall_error_c1_bounds_of_isErrorC2BoundedOn hE hG hE_bd hr
    have hlipOn : LipschitzOnWith (⟨Γ, hΓ.le⟩ : ℝ≥0) (gradient (fun z ↦ E z y)) (ball 0 r) :=
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        exact (hbd y hy u hu).2.2 v hv
    have hnhds : ball (0 : EuclideanSpace ℝ (Fin m)) r ∈ 𝓝 z₀ :=
      isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith)
    exact hlipOn.continuousOn.continuousAt hnhds
  have hfderiv_eq : fderiv ℝ (fun z ↦ E z y) = fun z ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (gradient (fun w ↦ E w y) z) := by
    ext z v
    exact ((hdiff z).hasGradientAt.hasFDerivAt.fderiv) ▸ rfl
  rw [hfderiv_eq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).continuous.comp hgrad_cont

end ClosedBallExtension

section CompositionRegularity

variable {nIn nOut N : ℕ} {ρ G : ℝ}
  {E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ}
  {F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut)}
  {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
  {α : EuclideanSpace ℝ (Fin N) → ℝ}
  (hF : ContDiff ℝ 2 (Function.uncurry F)) (hg_bdd : ∀ x ∈ Metric.ball 0 ρ, ‖g x‖ ≤ G)
  (hE : Continuous (Function.uncurry E)) (hG : 0 < G) (hE_bd : IsErrorC2BoundedOn E G)

include hF hg_bdd hE hG hE_bd

/-- For every `x ∈ Metric.ball 0 ρ`, `Λ ↦ E (F x Λ) (g x)` is `C^1` on `ℝ^N` under joint
continuity of `E` (strictly weakening the standing differentiability assumption at
`main.tex:335, 606`). -/
theorem contDiff_one_error_comp {x : EuclideanSpace ℝ (Fin nIn)} (hx : x ∈ Metric.ball 0 ρ) :
    ContDiff ℝ 1 (fun Λ ↦ E (F x Λ) (g x)) :=
  (contDiff_one_error_slice_of_isErrorC2BoundedOn hE hG hE_bd
    (mem_closedBall_zero_iff.mpr (hg_bdd x hx))).comp ((contDiff_slice_right hF x).of_le one_le_two)

/-- For every `x ∈ Metric.ball 0 ρ`, `Λ ↦ E (F x Λ) (g x) + α Λ` is `C^1` on `ℝ^N`. -/
theorem contDiff_one_augLoss (hα : IsAdequateAugmentationOn E F g α ρ)
    {x : EuclideanSpace ℝ (Fin nIn)} (hx : x ∈ Metric.ball 0 ρ) :
    ContDiff ℝ 1 (fun Λ ↦ E (F x Λ) (g x) + α Λ) :=
  (contDiff_one_error_comp hF hg_bdd hE hG hE_bd hx).add hα.contDiff_one

private lemma exists_error_comp_bound (r : ℝ) :
    ∃ C₀ > 0, ∀ Λ ∈ Metric.ball 0 r, ∀ x ∈ Metric.ball 0 ρ, |E (F x Λ) (g x)| ≤ C₀ := by
  obtain ⟨R_F, _, _, hR_F, _, _, hF_bd⟩ := exists_compact_cylinder_fderiv_bounds hF ρ r
  obtain ⟨Γ, hΓ, hbd⟩ := closedBall_error_c1_bounds_of_isErrorC2BoundedOn hE hG hE_bd hR_F
  exact ⟨Γ, hΓ, fun Λ hΛ x hx ↦
    (hbd (g x) (mem_closedBall_zero_iff.mpr (hg_bdd x hx)) (F x Λ)
      (hF_bd x (ball_subset_closedBall hx) Λ (ball_subset_closedBall hΛ)).1).1⟩

/-- Uniform boundedness of `|E (F x Λ) (g x) + α Λ|` on `Metric.ball 0 r × Metric.ball 0 ρ`. -/
theorem exists_augLoss_bound (hα : IsAdequateAugmentationOn E F g α ρ) (r : ℝ) :
    ∃ C₀ > 0, ∀ Λ ∈ Metric.ball 0 r, ∀ x ∈ Metric.ball 0 ρ, |E (F x Λ) (g x) + α Λ| ≤ C₀ := by
  obtain ⟨C_E, _, hbd_E⟩ := exists_error_comp_bound hF hg_bdd hE hG hE_bd r
  obtain ⟨C_α, hbd_α⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) r).exists_bound_of_continuousOn
      hα.contDiff_one.continuous.continuousOn
  refine ⟨C_E + max C_α 0, by positivity, fun Λ hΛ x hx ↦ ?_⟩
  have hnorm := hbd_α Λ (ball_subset_closedBall hΛ); rw [Real.norm_eq_abs] at hnorm
  exact (abs_add_le _ _).trans (add_le_add (hbd_E Λ hΛ x hx) (hnorm.trans (le_max_left C_α 0)))

private lemma exists_gradient_error_comp_bound (r : ℝ) :
    ∃ C₁ > 0, ∀ Λ ∈ Metric.ball 0 r, ∀ x ∈ Metric.ball 0 ρ,
      ‖gradient (fun w ↦ E (F x w) (g x)) Λ‖ ≤ C₁ := by
  obtain ⟨R_F, B₁, _, hR_F, hB₁_nn, _, hF_bd⟩ := exists_compact_cylinder_fderiv_bounds hF ρ r
  obtain ⟨Γ, hΓ, hbd⟩ := closedBall_error_c1_bounds_of_isErrorC2BoundedOn hE hG hE_bd hR_F
  refine ⟨Γ * B₁ + 1, by positivity, fun Λ hΛ x hx ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin nOut) → ℝ := fun z ↦ E z (g x)
  have hy : g x ∈ closedBall 0 G := mem_closedBall_zero_iff.mpr (hg_bdd x hx)
  have hu_diff : DifferentiableAt ℝ u (F x Λ) :=
    ((contDiff_one_error_slice_of_isErrorC2BoundedOn hE hG hE_bd hy).differentiable
      one_ne_zero) (F x Λ)
  have hFB := hF_bd x (ball_subset_closedBall hx) Λ (ball_subset_closedBall hΛ)
  let wVec := gradient (u ∘ F x) Λ
  have hle : ‖wVec‖ ≤ Γ * B₁ := norm_le_of_inner_self_le_mul_norm (by positivity) <| by
    rw [inner_gradient_comp_apply hu_diff ((contDiff_slice_right hF x).differentiable (by decide) Λ)
      wVec]
    exact (real_inner_le_norm _ _).trans ((mul_le_mul
      (hbd (g x) hy (F x Λ) hFB.1).2.1
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hFB.2.1 (norm_nonneg _)))
      (norm_nonneg _) hΓ.le).trans_eq (by ring))
  change ‖wVec‖ ≤ Γ * B₁ + 1; linarith

/-- Uniform boundedness of `‖gradient (fun w ↦ E (F x w) (g x) + α w) Λ‖` on
`Metric.ball 0 r × Metric.ball 0 ρ` for every `r > 0`. -/
theorem exists_gradient_augLoss_bound (hα : IsAdequateAugmentationOn E F g α ρ)
    {r : ℝ} (hr : 0 < r) :
    ∃ C₁ > 0, ∀ Λ ∈ Metric.ball 0 r, ∀ x ∈ Metric.ball 0 ρ,
      ‖gradient (fun w ↦ E (F x w) (g x) + α w) Λ‖ ≤ C₁ := by
  obtain ⟨C_E, _, hbd_E⟩ := exists_gradient_error_comp_bound hF hg_bdd hE hG hE_bd r
  obtain ⟨hα_diff, hα_lip, _⟩ := (isAdequateAugmentationOn_iff E F g α ρ).mp hα
  obtain ⟨c, hc, hlip_r⟩ := hα_lip r hr
  refine ⟨C_E + ‖gradient α 0‖ + c * r, by positivity, fun Λ hΛ x hx ↦ ?_⟩
  have hΛ_le : ‖Λ‖ ≤ r := (mem_ball_zero_iff.mp hΛ).le
  have hα_bd : ‖gradient α Λ‖ ≤ ‖gradient α 0‖ + c * r := by
    have hsub := hlip_r Λ 0 hΛ_le (by simp [hr.le]); rw [sub_zero] at hsub
    linarith [norm_sub_norm_le (gradient α Λ) (gradient α 0),
      mul_le_mul_of_nonneg_left hΛ_le hc.le]
  have hadd : gradient (fun w ↦ E (F x w) (g x) + α w) Λ =
      gradient (fun w ↦ E (F x w) (g x)) Λ + gradient α Λ :=
    TauCeti.gradient_add
      ((contDiff_one_error_comp hF hg_bdd hE hG hE_bd hx).differentiable one_ne_zero Λ)
      (hα_diff Λ)
  rw [hadd]; exact (norm_add_le _ _).trans ((add_le_add (hbd_E Λ hΛ x hx) hα_bd).trans_eq (by ring))

/-- Finiteness of `Φ = sgdGradSup f R₁ (ENNReal.ofReal ρ)` (`` Condition 7, L518;
`` Condition 7, L755) whenever `0 < ρ` and `0 < R₁`. -/
theorem exists_pos_ge_sgdGradSup_augLoss {R₁ : ℝ} (hρ : 0 < ρ) (hR₁ : 0 < R₁)
    (hα : IsAdequateAugmentationOn E F g α ρ) :
    ∃ φ > 0, sgdGradSup (fun Λ x ↦ E (F x Λ) (g x) + α Λ) R₁ (ENNReal.ofReal ρ) ≤ φ := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_gradient_augLoss_bound hF hg_bdd hE hG hE_bd hα hR₁
  refine ⟨C₁, hC₁, ?_⟩; rw [sgdGradSup_def, eball_zero_ofReal_eq_ball]
  exact csSup_le ⟨_, ⟨(0, 0), ⟨mem_ball_self hR₁, mem_ball_self hρ⟩, rfl⟩⟩
    fun _ ⟨⟨Λ, x⟩, ⟨hΛ, hx⟩, hEq⟩ ↦ hEq ▸ hbd Λ hΛ x hx

/-- Uniform gradient Lipschitzness `IsUniformGradLipschitzOn` of `(Λ, x) ↦ E (F x Λ) (g x) + α Λ`
on `Metric.ball 0 r × Metric.ball 0 ρ` for every `r > 0`, under joint continuity of `E`
(strictly weakening the standing differentiability assumption at `main.tex:335, 606`). -/
theorem isUniformGradLipschitzOn_augLoss (hα : IsAdequateAugmentationOn E F g α ρ)
    {r : ℝ} (hr : 0 < r) :
    IsUniformGradLipschitzOn (fun Λ x ↦ E (F x Λ) (g x) + α Λ) r (Metric.ball 0 ρ) := by
  rw [isUniformGradLipschitzOn_iff]
  obtain ⟨R_F, B₁, B₂, hR_F, hB₁_nn, hB₂_nn, hF_bd⟩ := exists_compact_cylinder_fderiv_bounds hF ρ r
  obtain ⟨Γ, hΓ, hbd⟩ := closedBall_error_c1_bounds_of_isErrorC2BoundedOn hE hG hE_bd hR_F
  obtain ⟨hα_diff, hα_lip, _⟩ := (isAdequateAugmentationOn_iff E F g α ρ).mp hα
  obtain ⟨c, hc, hlip_α⟩ := hα_lip r hr
  refine ⟨Γ * B₁ ^ 2 + Γ * B₂ + c, by positivity, fun Λ Λ' x hx hΛ hΛ' ↦ ?_⟩
  have hx_cl := ball_subset_closedBall hx
  have hΛ_cl := ball_subset_closedBall hΛ; have hΛ'_cl := ball_subset_closedBall hΛ'
  have hy : g x ∈ closedBall 0 G := mem_closedBall_zero_iff.mpr (hg_bdd x hx)
  let u : EuclideanSpace ℝ (Fin nOut) → ℝ := fun z ↦ E z (g x)
  have hu_diff : Differentiable ℝ u :=
    (contDiff_one_error_slice_of_isErrorC2BoundedOn hE hG hE_bd hy).differentiable one_ne_zero
  have hFB := hF_bd x hx_cl Λ hΛ_cl; have hFB' := hF_bd x hx_cl Λ' hΛ'_cl
  have hgu'_le := (hbd (g x) hy (F x Λ') hFB'.1).2.1
  have hu_diff_Λ := hu_diff (F x Λ)
  have hu_diff_Λ' := hu_diff (F x Λ')
  have hFx_diff_Λ := (contDiff_slice_right hF x).differentiable (by decide) Λ
  have hFx_diff_Λ' := (contDiff_slice_right hF x).differentiable (by decide) Λ'
  let dGrad := gradient (u ∘ F x) Λ - gradient (u ∘ F x) Λ'
  have hterm1 : ⟪gradient u (F x Λ) - gradient u (F x Λ'), fderiv ℝ (F x) Λ dGrad⟫_ℝ ≤
      (Γ * B₁ ^ 2 * ‖Λ - Λ'‖) * ‖dGrad‖ :=
    (real_inner_le_norm _ _).trans ((mul_le_mul
      (((hbd (g x) hy (F x Λ) hFB.1).2.2 (F x Λ') hFB'.1).trans
        (mul_le_mul_of_nonneg_left (hFB.2.2 Λ' hΛ'_cl).2 hΓ.le))
      ((ContinuousLinearMap.le_opNorm (fderiv ℝ (F x) Λ) dGrad).trans
        (mul_le_mul_of_nonneg_right hFB.2.1 (norm_nonneg dGrad)))
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hterm2 : ⟪gradient u (F x Λ'), (fderiv ℝ (F x) Λ - fderiv ℝ (F x) Λ') dGrad⟫_ℝ ≤
      (Γ * B₂ * ‖Λ - Λ'‖) * ‖dGrad‖ :=
    (real_inner_le_norm _ _).trans ((mul_le_mul hgu'_le
      ((ContinuousLinearMap.le_opNorm (fderiv ℝ (F x) Λ - fderiv ℝ (F x) Λ') dGrad).trans
        (mul_le_mul_of_nonneg_right (hFB.2.2 Λ' hΛ'_cl).1 (norm_nonneg dGrad)))
      (norm_nonneg _) hΓ.le).trans_eq (by ring))
  have hdGrad_le : ‖dGrad‖ ≤ (Γ * B₁ ^ 2 + Γ * B₂) * ‖Λ - Λ'‖ := by
    refine norm_le_of_inner_self_le_mul_norm (by positivity) ?_
    have hp : ⟪dGrad, dGrad⟫_ℝ =
        ⟪gradient u (F x Λ) - gradient u (F x Λ'), fderiv ℝ (F x) Λ dGrad⟫_ℝ +
        ⟪gradient u (F x Λ'), (fderiv ℝ (F x) Λ - fderiv ℝ (F x) Λ') dGrad⟫_ℝ := by
      rw [show ⟪dGrad, dGrad⟫_ℝ =
          ⟪gradient (u ∘ F x) Λ, dGrad⟫_ℝ - ⟪gradient (u ∘ F x) Λ', dGrad⟫_ℝ
        from inner_sub_left _ _ _, inner_gradient_comp_apply hu_diff_Λ hFx_diff_Λ dGrad,
        inner_gradient_comp_apply hu_diff_Λ' hFx_diff_Λ' dGrad, FunLike.coe_sub, Pi.sub_apply,
        inner_sub_left, inner_sub_right]; ring
    rw [hp]; linarith [add_le_add hterm1 hterm2]
  have h1 : gradient (fun w ↦ E (F x w) (g x) + α w) Λ = gradient (u ∘ F x) Λ + gradient α Λ :=
    TauCeti.gradient_add (hu_diff_Λ.comp Λ hFx_diff_Λ) (hα_diff Λ)
  have h2 : gradient (fun w ↦ E (F x w) (g x) + α w) Λ' = gradient (u ∘ F x) Λ' + gradient α Λ' :=
    TauCeti.gradient_add (hu_diff_Λ'.comp Λ' hFx_diff_Λ') (hα_diff Λ')
  rw [h1, h2, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add hdGrad_le
    (hlip_α Λ Λ' (mem_closedBall_zero_iff.mp hΛ_cl) (mem_closedBall_zero_iff.mp hΛ'_cl))).trans_eq
    (by ring))

end CompositionRegularity

section MeasurabilityAndGradient

variable {nIn nOut N : ℕ} {ρ G : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin nIn))}
  {E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ}
  {F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut)}
  {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
  {α : EuclideanSpace ℝ (Fin N) → ℝ}

/-- Pointwise `AEStronglyMeasurable` property of `x ↦ E (F x Λ) (g x)` under joint continuity
of `E` (strictly weakening the standing differentiability assumption at `main.tex:335, 606`). -/
theorem aestronglyMeasurable_error_comp (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hE : Continuous (Function.uncurry E)) (hg_meas : AEStronglyMeasurable g μ)
    (Λ : EuclideanSpace ℝ (Fin N)) : AEStronglyMeasurable (fun x ↦ E (F x Λ) (g x)) μ :=
  (hE.measurable.comp_aemeasurable
    ((hF.continuous.comp (continuous_id.prodMk continuous_const)).measurable.aemeasurable.prodMk
      hg_meas.aemeasurable)).aestronglyMeasurable

section SupportedProb

variable [IsProbabilityMeasure μ] (hμ : μ (Metric.ball 0 ρ) = 1)
  (hF : ContDiff ℝ 2 (Function.uncurry F)) (hg_meas : AEStronglyMeasurable g μ)
  (hg_bdd : ∀ x ∈ Metric.ball 0 ρ, ‖g x‖ ≤ G) (hE : Continuous (Function.uncurry E))
  (hG : 0 < G) (hE_bd : IsErrorC2BoundedOn E G)

include hμ hF hg_meas hg_bdd hE hG hE_bd

/-- Bochner integrability of `x ↦ E (F x Λ) (g x)` when `μ (Metric.ball 0 ρ) = 1`. -/
theorem integrable_error_comp (Λ : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun x ↦ E (F x Λ) (g x)) μ := by
  have hΛ : Λ ∈ Metric.ball 0 (‖Λ‖ + 1) := by rw [mem_ball_zero_iff]; linarith
  obtain ⟨C₀, _, hC₀⟩ := exists_error_comp_bound hF hg_bdd hE hG hE_bd (‖Λ‖ + 1)
  have hμ_eb : μ (Metric.eball 0 (ENNReal.ofReal ρ)) = 1 := by rwa [eball_zero_ofReal_eq_ball]
  exact (integrable_const C₀).mono' (aestronglyMeasurable_error_comp hF hE hg_meas Λ)
    ((ae_mem_eball_of_measure_eq_one hμ_eb).mono fun x hx ↦ by
      rw [eball_zero_ofReal_eq_ball] at hx
      simpa only [Real.norm_eq_abs] using hC₀ Λ hΛ x hx)

/-- Expected augmented loss identity: `∫ x, (E (F x Λ) (g x) + α Λ) ∂μ = meanError + α`. -/
theorem integral_augLoss_eq_meanError_add (α : EuclideanSpace ℝ (Fin N) → ℝ)
    (Λ : EuclideanSpace ℝ (Fin N)) :
    (∫ x, (E (F x Λ) (g x) + α Λ) ∂μ) = meanError μ ρ E F g Λ + α Λ := by
  rw [integral_add (integrable_error_comp hμ hF hg_meas hg_bdd hE hG hE_bd Λ)
    (integrable_const (α Λ)), ← meanError_eq_integral hμ E F g Λ, integral_const, probReal_univ,
    one_smul]

/-- Differentiation under the integral sign for `meanError μ ρ E F g` at `Λ` under joint
continuity of `E` (strictly weakening the standing differentiability assumption at
`main.tex:335, 606`). -/
theorem hasGradientAt_meanError (Λ : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (meanError μ ρ E F g) (∫ x, gradient (fun w ↦ E (F x w) (g x)) Λ ∂μ) Λ := by
  have hΛ : Λ ∈ Metric.ball 0 (‖Λ‖ + 1) := by rw [mem_ball_zero_iff]; linarith
  have heb : Metric.eball (0 : EuclideanSpace ℝ (Fin nIn)) (ENNReal.ofReal ρ) = Metric.ball 0 ρ :=
    eball_zero_ofReal_eq_ball ρ
  obtain ⟨C₀, _, hC₀⟩ := exists_error_comp_bound hF hg_bdd hE hG hE_bd (‖Λ‖ + 1)
  obtain ⟨C₁, _, hC₁⟩ := exists_gradient_error_comp_bound hF hg_bdd hE hG hE_bd (‖Λ‖ + 1)
  have hint := integral_hasGradientAt (heb.symm ▸ hμ)
    (fun z _ ↦ aestronglyMeasurable_error_comp hF hE hg_meas z)
    (fun x hx z _ ↦
      (contDiff_one_error_comp hF hg_bdd hE hG hE_bd (heb ▸ hx)).differentiable one_ne_zero z)
    ⟨C₀, fun z hz x hx ↦ hC₀ z hz x (heb ▸ hx)⟩ ⟨C₁, fun z hz x hx ↦ hC₁ z hz x (heb ▸ hx)⟩ hΛ
  rwa [funext (meanError_eq_integral hμ E F g)]

/-- Gradient splitting `∇(meanError + α)(Λ) = ∇ meanError(Λ) + ∇ α(Λ)`. -/
theorem gradient_meanError_add (hα : IsAdequateAugmentationOn E F g α ρ)
    (Λ : EuclideanSpace ℝ (Fin N)) : gradient (fun w ↦ meanError μ ρ E F g w + α w) Λ =
      gradient (meanError μ ρ E F g) Λ + gradient α Λ :=
  TauCeti.gradient_add
    (hasGradientAt_meanError hμ hF hg_meas hg_bdd hE hG hE_bd Λ).differentiableAt
    (((isAdequateAugmentationOn_iff E F g α ρ).mp hα).1 Λ)

/-- Gradient splitting `∇(∫ (E + α))(Λ) = ∇ meanError(Λ) + ∇ α(Λ)`. -/
theorem gradient_integral_augLoss (hα : IsAdequateAugmentationOn E F g α ρ)
    (Λ : EuclideanSpace ℝ (Fin N)) : gradient (fun w ↦ ∫ x, (E (F x w) (g x) + α w) ∂μ) Λ =
      gradient (meanError μ ρ E F g) Λ + gradient α Λ := by
  rw [funext (integral_augLoss_eq_meanError_add hμ hF hg_meas hg_bdd hE hG hE_bd α)]
  exact gradient_meanError_add hμ hF hg_meas hg_bdd hE hG hE_bd hα Λ
end SupportedProb
end MeasurabilityAndGradient

/-- Almost-sure convergence of stochastic gradient descent on the augmented sample loss
`(Λ, x') ↦ E (F x' Λ) (g x') + α Λ` over a finite input ball `Metric.ball 0 ρ` (`0 < ρ`
follows from `hμ` via `pos_of_measure_ball_eq_one`), under joint continuity `hE` (strictly
weakening the standing differentiability assumption at `main.tex:335, 606`). -/
theorem augObjective_convergence {Ω : Type*} [MeasurableSpace Ω] {nIn nOut N : ℕ}
    {ρ G R₀ φ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin nIn))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.ball 0 ρ) = 1)
    {E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ}
    {F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut)}
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    {α : EuclideanSpace ℝ (Fin N) → ℝ} {η : ℕ → ℝ} {Λ₀ : EuclideanSpace ℝ (Fin N)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin nIn)} (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hx_meas : ∀ k, Measurable (x k)) (hx_mem : ∀ k ω, x k ω ∈ Metric.ball 0 ρ)
    (hx_indep : iIndepFun x P) (hx_map : ∀ k, Measure.map (x k) P = μ)
    (hg_meas : AEStronglyMeasurable g μ) (hG : 0 < G)
    (hg_bdd : ∀ x' ∈ Metric.ball 0 ρ, ‖g x'‖ ≤ G)
    (hE : Continuous (Function.uncurry E)) (hE_bd : IsErrorC2BoundedOn E G)
    (hα : IsAdequateAugmentationOn E F g α ρ) (hR₀ : 0 < R₀)
    (hcoer : ∀ x' ∈ Metric.ball 0 ρ, ∀ Λ, R₀ ≤ ‖Λ‖ →
      0 ≤ ⟪Λ, gradient (fun w ↦ E (F x' w) (g x') + α w) Λ⟫_ℝ)
    (hη_pos : ∀ k, 0 < η k) (hη_ns : ¬ Summable η) (hη_sq : Summable (fun k ↦ η k ^ 2))
    (hφ_pos : 0 < φ) (hφ_ge : sgdGradSup (fun Λ x' ↦ E (F x' Λ) (g x') + α Λ)
      (sgdRadius Λ₀ η R₀) (ENNReal.ofReal ρ) ≤ φ) :
    let f := fun Λ x' ↦ E (F x' Λ) (g x') + α Λ
    (∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun k ↦ meanError μ ρ E F g (sgdIter f η φ (fun j ↦ x j ω) Λ₀ k) +
        α (sgdIter f η φ (fun j ↦ x j ω) Λ₀ k)) atTop (𝓝 L)) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun k ↦ gradient (meanError μ ρ E F g) (sgdIter f η φ (fun j ↦ x j ω) Λ₀ k) +
        gradient α (sgdIter f η φ (fun j ↦ x j ω) Λ₀ k)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∀ ΛStar : EuclideanSpace ℝ (Fin N),
      MapClusterPt ΛStar atTop (fun k ↦ sgdIter f η φ (fun j ↦ x j ω) Λ₀ k) →
        gradient (fun w ↦ meanError μ ρ E F g w + α w) ΛStar = 0) := by
  let f := fun (Λ : EuclideanSpace ℝ (Fin N)) (x' : EuclideanSpace ℝ (Fin nIn)) ↦
    E (F x' Λ) (g x') + α Λ
  have heb : Metric.eball (0 : EuclideanSpace ℝ (Fin nIn)) (ENNReal.ofReal ρ) = Metric.ball 0 ρ :=
    eball_zero_ofReal_eq_ball ρ
  have hf_bdd : ∀ r > 0, ∃ C₀, ∀ Λ ∈ ball 0 r, ∀ x' ∈ eball 0 (ENNReal.ofReal ρ), |f Λ x'| ≤ C₀ :=
    fun r _ ↦ let ⟨C₀, _, hC₀⟩ := exists_augLoss_bound hF hg_bdd hE hG hE_bd hα r
      ⟨C₀, fun Λ hΛ x' hx' ↦ hC₀ Λ hΛ x' (heb ▸ hx')⟩
  have hgrad_bdd : ∀ r > 0, ∃ C₁, ∀ Λ ∈ ball 0 r, ∀ x' ∈ eball 0 (ENNReal.ofReal ρ),
      ‖gradient (fun w ↦ f w x') Λ‖ ≤ C₁ := fun r hr ↦
    let ⟨C₁, _, hC₁⟩ := exists_gradient_augLoss_bound hF hg_bdd hE hG hE_bd hα hr
    ⟨C₁, fun Λ hΛ x' hx' ↦ hC₁ Λ hΛ x' (heb ▸ hx')⟩
  have hgrad_lip : ∀ r > 0, ∃ M > 0, ∀ Λ ∈ ball 0 r, ∀ Λ' ∈ ball 0 r,
      ∀ x' ∈ eball 0 (ENNReal.ofReal ρ),
        ‖gradient (fun w ↦ f w x') Λ - gradient (fun w ↦ f w x') Λ'‖ ≤ M * ‖Λ - Λ'‖ := fun r hr ↦
    let ⟨M, hM, hlip⟩ := (isUniformGradLipschitzOn_iff f r (Metric.ball 0 ρ)).mp
      (isUniformGradLipschitzOn_augLoss hF hg_bdd hE hG hE_bd hα hr)
    ⟨M, hM, fun Λ hΛ Λ' hΛ' x' hx' ↦ hlip Λ Λ' x' (heb ▸ hx') hΛ hΛ'⟩
  obtain ⟨hconv_obj, hconv_grad, hconv_cl⟩ := sgd_convergence (heb.symm ▸ hμ) hη_pos hη_ns hη_sq
    hR₀ (fun Λ ↦
      (aestronglyMeasurable_error_comp hF hE hg_meas Λ).add aestronglyMeasurable_const)
    (fun x' hx' ↦ contDiff_one_augLoss hF hg_bdd hE hG hE_bd hα (heb ▸ hx')) hf_bdd hgrad_bdd
    hgrad_lip (fun Λ hΛ x' hx' ↦ hcoer x' (heb ▸ hx') Λ hΛ)
    hφ_pos hφ_ge hx_meas (fun k ω ↦ heb.symm ▸ hx_mem k ω) hx_indep hx_map
  have hint_eq : (fun w ↦ ∫ x', f w x' ∂μ) = fun w ↦ meanError μ ρ E F g w + α w :=
    funext (integral_augLoss_eq_meanError_add hμ hF hg_meas hg_bdd hE hG hE_bd α)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hconv_obj] with ω ⟨L, hL⟩
    exact ⟨L, hL.congr fun _ ↦
      integral_augLoss_eq_meanError_add hμ hF hg_meas hg_bdd hE hG hE_bd α _⟩
  · filter_upwards [hconv_grad] with ω hω
    exact hω.congr fun _ ↦ gradient_integral_augLoss hμ hF hg_meas hg_bdd hE hG hE_bd hα _
  · filter_upwards [hconv_cl] with ω hω ΛStar hΛStar; rw [← hint_eq]; exact hω ΛStar hΛStar

section Witness

private lemma norm_euclideanSpace_fin_one_eq (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- Concrete non-degenerate stochastic joint-satisfiability witness for `augObjective_convergence`
(``, ``) under joint continuity of `E` (strictly weakening
the standing differentiability assumption at `main.tex:335, 606`): `squaredError`, constant zero
map `F`, non-constant target `g = id`, quadratic augmentation `Λ ↦ ‖Λ‖ ^ 2` via
`isAdequateAugmentationOn_norm_sq_constZero`, non-Dirac two-point probability measure `μ` on
`Metric.ball 0 1`, infinite product probability space `Ω = ℕ → ↥(Metric.ball 0 1)` with
`Measure.infinitePi`, harmonic Robbins–Monro step sizes `η k = 1 / ((k : ℝ) + 1)`, and nonzero
initial weights `Λ₀ ≠ 0`. -/
theorem exists_augObjective_convergence_witness :
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
    let E := squaredError (n := 1)
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let α : EuclideanSpace ℝ (Fin 1) → ℝ := fun Λ ↦ ‖Λ‖ ^ 2
    let η : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let Ω : Type := ℕ → ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
    ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure μ)
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (R₀ φ : ℝ) (Λ₀ : EuclideanSpace ℝ (Fin 1)),
      μ (Metric.ball 0 1) = 1 ∧ (∀ z : EuclideanSpace ℝ (Fin 1), μ ≠ Measure.dirac z) ∧
      Λ₀ ≠ 0 ∧ ContDiff ℝ 2 (Function.uncurry F) ∧
      (∀ k, Measurable (x k)) ∧ (∀ k ω, x k ω ∈ Metric.ball 0 1) ∧
      iIndepFun x P ∧ (∀ k, Measure.map (x k) P = μ) ∧
      AEStronglyMeasurable g μ ∧ 0 < (1 : ℝ) ∧ (∀ x' ∈ Metric.ball 0 1, ‖g x'‖ ≤ 1) ∧
      Continuous (Function.uncurry E) ∧ IsErrorC2BoundedOn E 1 ∧
      IsAdequateAugmentationOn E F g α 1 ∧ 0 < R₀ ∧
      (∀ x' ∈ Metric.ball 0 1, ∀ Λ, R₀ ≤ ‖Λ‖ →
        0 ≤ ⟪Λ, gradient (fun w ↦ E (F x' w) (g x') + α w) Λ⟫_ℝ) ∧
      (∀ k, 0 < η k) ∧ ¬ Summable η ∧ Summable (fun k ↦ η k ^ 2) ∧ 0 < φ ∧
      sgdGradSup (fun Λ x' ↦ E (F x' Λ) (g x') + α Λ)
        (sgdRadius Λ₀ η R₀) (ENNReal.ofReal 1) ≤ φ ∧
      (∀ᵐ ω ∂P, ∃ L : ℝ,
        Tendsto (fun k ↦ meanError μ 1 E F g
          (sgdIter (fun Λ x' ↦ E (F x' Λ) (g x') + α Λ) η φ (fun j ↦ x j ω) Λ₀ k) +
          α (sgdIter (fun Λ x' ↦ E (F x' Λ) (g x') + α Λ) η φ (fun j ↦ x j ω) Λ₀ k))
          atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun k ↦ gradient (meanError μ 1 E F g)
          (sgdIter (fun Λ x' ↦ E (F x' Λ) (g x') + α Λ) η φ (fun j ↦ x j ω) Λ₀ k) +
          gradient α (sgdIter (fun Λ x' ↦ E (F x' Λ) (g x') + α Λ) η φ (fun j ↦ x j ω) Λ₀ k))
          atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ∀ ΛStar : EuclideanSpace ℝ (Fin 1),
        MapClusterPt ΛStar atTop
          (fun k ↦ sgdIter (fun Λ x' ↦ E (F x' Λ) (g x') + α Λ) η φ (fun j ↦ x j ω) Λ₀ k) →
          gradient (fun w ↦ meanError μ 1 E F g w + α w) ΛStar = 0) := by
  intro x₁ μ E F g α η Ω
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let B := ↥(Metric.ball (0 : E₁) 1)
  have hx₁_norm : ‖x₁‖ = 1 / 2 := by rw [norm_euclideanSpace_fin_one_eq]; norm_num [x₁]
  have h0_mem : (0 : E₁) ∈ Metric.ball (0 : E₁) 1 := mem_ball_self zero_lt_one
  have hx₁_mem : x₁ ∈ Metric.ball (0 : E₁) 1 := by rw [mem_ball_zero_iff, hx₁_norm]; norm_num
  let b₀ : B := ⟨0, h0_mem⟩
  let b₁ : B := ⟨x₁, hx₁_mem⟩
  let ν : Measure B := (2⁻¹ : ℝ≥0∞) • Measure.dirac b₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac b₁
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]⟩
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]⟩
  have hmap_ν : Measure.map Subtype.val ν = μ := by
    dsimp only [ν, μ]
    rw [Measure.map_add _ _ measurable_subtype_coe, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' measurable_subtype_coe b₀,
      Measure.map_dirac' measurable_subtype_coe b₁] <;>
      exact measurable_subtype_coe.aemeasurable
  have hμ_ball : μ (Metric.ball 0 1) = 1 := by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      Set.indicator_of_mem h0_mem, Set.indicator_of_mem hx₁_mem, Pi.one_apply, smul_eq_mul,
      mul_one, ENNReal.inv_two_add_inv_two]
  have hμ_non_dirac : ∀ z : E₁, μ ≠ Measure.dirac z := fun z hz ↦ by
    have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ by
      have hn : ‖x₁‖ = 0 := by simp [h0]
      linarith [hx₁_norm]
    have hval := congrArg (fun m : Measure E₁ ↦ m ({0} : Set E₁)) hz
    have h0_not : x₁ ∉ ({0} : Set E₁) := Set.mem_singleton_iff.not.mpr hx₁_ne
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton (0 : E₁)),
      Set.indicator_of_mem (Set.mem_singleton (0 : E₁)), Set.indicator_of_notMem h0_not,
      Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero] at hval
    by_cases hz0 : z = 0
    · subst hz0
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply] at hval
      have hmul := congrArg ((2 : ℝ≥0∞) * ·) hval
      rw [ENNReal.mul_inv_cancel two_ne_zero (by simp), mul_one] at hmul; norm_num at hmul
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hz0)] at hval
      have htop : (2 : ℝ≥0∞) = ⊤ := ENNReal.inv_eq_zero.mp hval; simp at htop
  let P : Measure (ℕ → B) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let x : ℕ → (ℕ → B) → E₁ := fun k ω ↦ (ω k : E₁)
  have hx_meas : ∀ k, Measurable (x k) := fun k ↦
    measurable_subtype_coe.comp (measurable_pi_apply k)
  have hx_mem : ∀ k ω, x k ω ∈ Metric.ball 0 1 := fun k ω ↦ (ω k).2
  have hx_indep : iIndepFun x P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ (b : B) ↦ (b : E₁))
      (fun _ ↦ measurable_subtype_coe)
  have hx_map : ∀ k, Measure.map (x k) P = μ := fun k ↦ by
    change Measure.map (Subtype.val ∘ fun ω : ℕ → B ↦ ω k) P = μ
    rw [← Measure.map_map measurable_subtype_coe (measurable_pi_apply k)]
    dsimp only [P]; rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k, hmap_ν]
  have hF : ContDiff ℝ 2 (Function.uncurry F) := contDiff_const
  have hg_meas : AEStronglyMeasurable g μ := continuous_id.aestronglyMeasurable
  have hg_bdd : ∀ x' ∈ Metric.ball (0 : E₁) 1, ‖g x'‖ ≤ 1 :=
    fun _ hx' ↦ (mem_ball_zero_iff.mp hx').le
  have hE : Continuous (Function.uncurry E) := differentiable_uncurry_squaredError.continuous
  have hE_bd : IsErrorC2BoundedOn E 1 := squaredError_isErrorC2BoundedOn zero_le_one
  have hα : IsAdequateAugmentationOn E F g α 1 := isAdequateAugmentationOn_norm_sq_constZero g 1
  obtain ⟨R₀, hR₀, hcoer_raw⟩ := hα.exists_radius_ball
  have hcoer : ∀ x' ∈ Metric.ball (0 : E₁) 1, ∀ Λ, R₀ ≤ ‖Λ‖ →
      0 ≤ ⟪Λ, gradient (fun w ↦ E (F x' w) (g x') + α w) Λ⟫_ℝ :=
    fun x' hx' Λ hΛ ↦ hcoer_raw x' Λ hx' hΛ
  have hrm : IsRobbinsMonroStepSize η := isRobbinsMonroStepSize_one_div_succ
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp only [η]; positivity
  have hη_ns : ¬ Summable η := hrm.not_summable
  have hη_sq : Summable (fun k ↦ η k ^ 2) := hrm.summable_sq
  let Λ₀ : E₁ := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hΛ₀_ne : Λ₀ ≠ 0 := fun h0 ↦ by
    have hn : ‖Λ₀‖ = 1 := by rw [norm_euclideanSpace_fin_one_eq]; norm_num [Λ₀]
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hR₁_pos : 0 < sgdRadius Λ₀ η R₀ :=
    sgdRadius_pos Λ₀ hR₀ (fun k ↦ (hη_pos k).le) hη_sq
  obtain ⟨φ, hφ_pos, hφ_ge⟩ :=
    exists_pos_ge_sgdGradSup_augLoss hF hg_bdd hE zero_lt_one hE_bd zero_lt_one hR₁_pos hα
  have hconv := augObjective_convergence hμ_ball hF hx_meas hx_mem hx_indep hx_map hg_meas
    zero_lt_one hg_bdd hE hE_bd hα hR₀ hcoer hη_pos hη_ns hη_sq hφ_pos hφ_ge
  exact ⟨P, inferInstance, hμ_prob, x, R₀, φ, Λ₀, hμ_ball, hμ_non_dirac, hΛ₀_ne, hF, hx_meas,
    hx_mem, hx_indep, hx_map, hg_meas, zero_lt_one, hg_bdd, hE, hE_bd, hα, hR₀, hcoer, hη_pos,
    hη_ns, hη_sq, hφ_pos, hφ_ge, hconv.1, hconv.2.1, hconv.2.2⟩

end Witness

end Papers.arxiv_2104_00539
