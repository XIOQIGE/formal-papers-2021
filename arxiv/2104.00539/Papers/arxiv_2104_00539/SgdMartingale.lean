module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2104_00539.SgdParametricGradient

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Martingale-Difference Reduction and Objective Convergence for SGD

Carathéodory joint-measurability reduction, filtration and martingale-difference construction,
one-step objective descent, squared-gradient series summability, and almost-sure convergence of the
centered/mixed gradient inner-product series and expected objective along stochastic gradient
descent iterates, formalizing `` and
`` of Hao Wu, *A Stochastic Gradient Descent Theorem
and the Back-Propagation Algorithm* (`main.tex`, lines 186–247,
`arXiv:2104.00539v1`).

## Main declarations

- `Papers.arxiv_2104_00539.sgdIter_mem_ball`: open-ball membership
  `sgdIter f a φ y x₀ k ∈ Metric.ball 0 (sgdRadius x₀ a R₀)`.
- `Papers.arxiv_2104_00539.sgd_descent_step`: pathwise one-step quadratic descent inequality for
  `F(x_k) = ∫ y', f x_k y' ∂μ`.
- `Papers.arxiv_2104_00539.sgd_ae_tendsto_centered_grad_sum`: almost-sure convergence of the
  centered martingale-difference series
  `∑_{k=0}^{N-1} a_k * ⟪∇ F(x_k), ∇_x f(x_k, y_k) - ∇ F(x_k)⟫`.
- `Papers.arxiv_2104_00539.sgd_summable_integral_grad_sq` and
  `Papers.arxiv_2104_00539.sgd_ae_summable_grad_sq`: summability of `a_k * E[‖∇ F(x_k)‖^2]` and
  almost-sure summability of `a_k * ‖∇ F(x_k)‖^2`.
- `Papers.arxiv_2104_00539.sgd_ae_tendsto_mixed_grad_sum` and
  `Papers.arxiv_2104_00539.sgd_ae_tendsto_obj`: almost-sure convergence of the mixed gradient
  inner-product series and of `F(x_k)`.

## Source correspondence

- `` in `main.tex` (lines 191–193):
  `sgd_descent_step`.
- `` (lines 186–215):
  `sgd_summable_integral_grad_sq`, `sgd_ae_summable_grad_sq`.
- `` (lines 217–247):
  `sgd_ae_tendsto_centered_grad_sum`, `sgd_ae_tendsto_mixed_grad_sum`, `sgd_ae_tendsto_obj`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory InnerProductSpace

namespace Papers.arxiv_2104_00539

/-! ### Ball membership, descent step, and Carathéodory measurability helpers -/

section Helpers

/-- Every stochastic gradient descent iterate `sgdIter f a φ y x₀ k` lies in the open Euclidean
ball `Metric.ball 0 (sgdRadius x₀ a R₀)`. -/
theorem sgdIter_mem_ball {n m : ℕ} {ρ : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {a : ℕ → ℝ} {R₀ φ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)}
    (ha_pos : ∀ k, 0 < a k) (ha_sq : Summable (fun k ↦ a k ^ 2)) (hR₀ : 0 < R₀)
    (hcoer : ∀ x, R₀ ≤ ‖x‖ → ∀ y' ∈ Metric.eball 0 ρ,
      0 ≤ ⟪x, gradient (fun z ↦ f z y') x⟫_ℝ)
    (hgrad_bdd : ∃ C : ℝ, ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      ∀ y' ∈ Metric.eball 0 ρ, ‖gradient (fun z ↦ f z y') x‖ ≤ C)
    (hφ_pos : 0 < φ) (hφ_ge : sgdGradSup f (sgdRadius x₀ a R₀) ρ ≤ φ)
    (hy : ∀ k, y k ∈ Metric.eball 0 ρ) (k : ℕ) :
    sgdIter f a φ y x₀ k ∈ Metric.ball 0 (sgdRadius x₀ a R₀) := by
  simpa only [Metric.mem_ball, dist_zero_right] using
    sgdIter_norm_lt ha_pos ha_sq hR₀ hcoer hgrad_bdd hφ_pos hφ_ge hy k

/-- Pathwise one-step quadratic descent inequality for the expected objective
`F(x) = ∫ y', f x y' ∂μ` along a stochastic gradient descent trajectory:
`F(x_{k+1}) ≤ F(x_k) - (a_k / φ) * ⟪∇ F(x_k), ∇_x f(x_k, y_k)⟫_ℝ + M / 2 * a_k ^ 2`. -/
theorem sgd_descent_step {n m : ℕ} {ρ : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.eball 0 ρ) = 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {a : ℕ → ℝ} {R₀ φ M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)}
    (ha_pos : ∀ k, 0 < a k) (ha_sq : Summable (fun k ↦ a k ^ 2)) (hR₀ : 0 < R₀) (hM : 0 ≤ M)
    (hf_meas : ∀ z ∈ Metric.ball 0 (sgdRadius x₀ a R₀), AEStronglyMeasurable (fun y' ↦ f z y') μ)
    (hf_diff : ∀ y' ∈ Metric.eball 0 ρ, ∀ z ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      DifferentiableAt ℝ (fun w ↦ f w y') z)
    (hf_bdd : ∃ C₀ : ℝ, ∀ z ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      ∀ y' ∈ Metric.eball 0 ρ, |f z y'| ≤ C₀)
    (hgrad_bdd : ∃ C₁ : ℝ, ∀ z ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      ∀ y' ∈ Metric.eball 0 ρ, ‖gradient (fun w ↦ f w y') z‖ ≤ C₁)
    (hgrad_lip : ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      ∀ x' ∈ Metric.ball 0 (sgdRadius x₀ a R₀), ∀ y' ∈ Metric.eball 0 ρ,
        ‖gradient (fun w ↦ f w y') x - gradient (fun w ↦ f w y') x'‖ ≤ M * ‖x - x'‖)
    (hcoer : ∀ x, R₀ ≤ ‖x‖ → ∀ y' ∈ Metric.eball 0 ρ,
      0 ≤ ⟪x, gradient (fun z ↦ f z y') x⟫_ℝ)
    (hφ_pos : 0 < φ) (hφ_ge : sgdGradSup f (sgdRadius x₀ a R₀) ρ ≤ φ)
    (hy : ∀ k, y k ∈ Metric.eball 0 ρ) (k : ℕ) :
    (∫ y', f (sgdIter f a φ y x₀ (k + 1)) y' ∂μ) ≤
      (∫ y', f (sgdIter f a φ y x₀ k) y' ∂μ) -
        (a k / φ) * ⟪gradient (fun z ↦ ∫ y', f z y' ∂μ) (sgdIter f a φ y x₀ k),
          gradient (fun z ↦ f z (y k)) (sgdIter f a φ y x₀ k)⟫_ℝ +
        M / 2 * a k ^ 2 := by
  let xk := sgdIter f a φ y x₀ k
  let xk1 := sgdIter f a φ y x₀ (k + 1)
  have hxk_mem := sgdIter_mem_ball ha_pos ha_sq hR₀ hcoer hgrad_bdd hφ_pos hφ_ge hy k
  have hxk1_mem := sgdIter_mem_ball ha_pos ha_sq hR₀ hcoer hgrad_bdd hφ_pos hφ_ge hy (k + 1)
  have hquad := integral_quadratic_upper_bound hμ hM hf_meas hf_diff hf_bdd hgrad_bdd hgrad_lip
    hxk_mem hxk1_mem
  have hdiff_eq : xk1 - xk = -((a k / φ) • gradient (fun z ↦ f z (y k)) xk) := by
    change sgdIter f a φ y x₀ (k + 1) - xk = _
    rw [sgdIter_succ]; abel
  have hinner_eq : ⟪xk1 - xk, gradient (fun z ↦ ∫ y', f z y' ∂μ) xk⟫_ℝ =
      -((a k / φ) * ⟪gradient (fun z ↦ ∫ y', f z y' ∂μ) xk,
        gradient (fun z ↦ f z (y k)) xk⟫_ℝ) := by
    rw [hdiff_eq, inner_neg_left, real_inner_smul_left,
      real_inner_comm (gradient (fun z ↦ f z (y k)) xk)]
  have hnorm_sq : ‖xk1 - xk‖ ^ 2 ≤ a k ^ 2 := by
    rw [hdiff_eq, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg (ha_pos k).le hφ_pos.le),
      mul_pow]
    have hgk : ‖gradient (fun z ↦ f z (y k)) xk‖ / φ ≤ 1 :=
      (div_le_one hφ_pos).mpr ((norm_gradient_le_sgdGradSup hgrad_bdd hxk_mem (hy k)).trans hφ_ge)
    have hdiv_sq : (‖gradient (fun z ↦ f z (y k)) xk‖ / φ) ^ 2 ≤ 1 := by
      nlinarith [div_nonneg (norm_nonneg (gradient (fun z ↦ f z (y k)) xk)) hφ_pos.le]
    calc (a k / φ) ^ 2 * ‖gradient (fun z ↦ f z (y k)) xk‖ ^ 2
        = a k ^ 2 * (‖gradient (fun z ↦ f z (y k)) xk‖ / φ) ^ 2 := by ring
      _ ≤ a k ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hdiv_sq
  have hM_le : M / 2 * ‖xk1 - xk‖ ^ 2 ≤ M / 2 * a k ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm_sq (div_nonneg hM zero_le_two)
  linarith

private lemma differentiableAt_of_contDiffOn_ball {n m : ℕ} {ρ : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {r : ℝ}
    (hf_c1 : ∀ y' ∈ Metric.eball 0 ρ, ContDiffOn ℝ 1 (fun x ↦ f x y') (Metric.ball 0 r)) :
    ∀ y' ∈ Metric.eball 0 ρ, ∀ z ∈ Metric.ball 0 r,
      DifferentiableAt ℝ (fun w ↦ f w y') z := fun y' hy' z hz ↦
  ((hf_c1 y' hy').differentiableOn one_ne_zero z hz).differentiableAt
    (Metric.isOpen_ball.mem_nhds hz)

private lemma abs_integral_le_of_eball {n m : ℕ} {ρ : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.eball 0 ρ) = 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {r C₀ : ℝ}
    (hf_meas : ∀ x, AEStronglyMeasurable (fun y' ↦ f x y') μ)
    (hf_bdd : ∀ x ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ, |f x y'| ≤ C₀)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Metric.ball 0 r) :
    |∫ y', f z y' ∂μ| ≤ C₀ := by
  have hae_ball : ∀ᵐ y' ∂μ, y' ∈ Metric.eball 0 ρ := ae_mem_eball_of_measure_eq_one hμ
  have hint : Integrable (fun y' ↦ f z y') μ :=
    (integrable_const C₀).mono' (hf_meas z)
      (hae_ball.mono fun y' hy' ↦ by simpa only [Real.norm_eq_abs] using hf_bdd z hz y' hy')
  rw [← Real.norm_eq_abs]
  calc ‖∫ y', f z y' ∂μ‖ ≤ ∫ y', ‖f z y'‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _y', C₀ ∂μ := integral_mono_ae hint.norm (integrable_const C₀)
        (hae_ball.mono fun y' hy' ↦ by simpa only [Real.norm_eq_abs] using hf_bdd z hz y' hy')
    _ = C₀ := by simp

private noncomputable def sgdFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {m : ℕ}
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (hy_meas : ∀ k, Measurable (y k)) :
    Filtration ℕ mΩ where
  seq k := TauCeti.Probability.blockSigma y (Set.Iio k)
  mono' _ _ hij := TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hij)
  le' k := TauCeti.Probability.blockSigma_le (Set.Iio k) fun j _ ↦ hy_meas j

private lemma measurable_sgdFiltration_succ {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hy_meas : ∀ k, Measurable (y k)) (k : ℕ) :
    Measurable[sgdFiltration y hy_meas (k + 1)] (y k) :=
  TauCeti.Probability.measurable_blockSigma_of_mem (Nat.lt_succ_self k)

private lemma indep_comap_sgdFiltration {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hy_meas : ∀ k, Measurable (y k)) (hy_indep : iIndepFun y P) (k : ℕ) :
    Indep (MeasurableSpace.comap (y k) inferInstance) (sgdFiltration y hy_meas k) P := by
  have hcomap : MeasurableSpace.comap (y k) inferInstance =
      TauCeti.Probability.blockSigma y {k} := by
    simp only [TauCeti.Probability.blockSigma_def, Set.mem_singleton_iff, iSup_iSup_eq_left]
  rw [hcomap]
  exact TauCeti.Probability.indep_blockSigma_of_disjoint hy_indep hy_meas
    (Set.disjoint_singleton_left.mpr Set.self_notMem_Iio)

private lemma stronglyMeasurable_comp_simpleFunc_fst {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass β]
    [TopologicalSpace δ] (u : SimpleFunc α β) (h : β → γ → δ)
    (hh : ∀ q, StronglyMeasurable (h q)) :
    StronglyMeasurable (fun p : α × γ ↦ h (u p.1) p.2) := by
  have : Countable ↥u.range := u.range.countable_toSet.to_subtype
  have h_str := stronglyMeasurable_uncurry_of_countable (ι := ↥u.range) fun i ↦ hh i.1
  have hsub_meas :
      Measurable (fun p : α × γ ↦ (⟨u p.1, SimpleFunc.mem_range_self u p.1⟩ : ↥u.range)) :=
    (u.measurable.comp measurable_fst).subtype_mk
  exact h_str.comp_measurable (hsub_meas.prodMk measurable_snd)

private lemma exists_stronglyMeasurable_caratheodory_rep {n m : ℕ} {ρ : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.eball 0 ρ) = 1)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {r C₁ : ℝ} (hr : 0 < r) (hC₁ : 0 ≤ C₁)
    (hg_meas : ∀ x ∈ Metric.ball 0 r, AEStronglyMeasurable (g x) μ)
    (hg_cont : ∀ y' ∈ Metric.eball 0 ρ, ContinuousOn (fun x ↦ g x y') (Metric.ball 0 r))
    (hg_bdd : ∀ x ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ, ‖g x y'‖ ≤ C₁) :
    ∃ gHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n),
      StronglyMeasurable gHat ∧ (∀ p, ‖gHat p‖ ≤ C₁) ∧
      ∀ᵐ y' ∂μ, ∀ x ∈ Metric.ball 0 r, g x y' = gHat (x, y') := by
  classical
  let t_sf : ℕ → SimpleFunc (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    (stronglyMeasurable_id : StronglyMeasurable (id : EuclideanSpace ℝ (Fin n) → _)).approx
  let u_sf : ℕ → SimpleFunc (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := fun k ↦
    (t_sf k).map (fun z ↦ if z ∈ Metric.ball 0 r then z else 0)
  have hu_mem : ∀ k x, u_sf k x ∈ Metric.ball 0 r := fun k x ↦ by
    simp only [u_sf, SimpleFunc.coe_map, Function.comp_apply]
    split_ifs with h
    · exact h
    · exact Metric.mem_ball_self hr
  have hu_tendsto : ∀ x ∈ Metric.ball 0 r, Tendsto (fun k ↦ u_sf k x) atTop (𝓝 x) := fun x hx ↦ by
    have ht : Tendsto (fun k ↦ t_sf k x) atTop (𝓝 x) := stronglyMeasurable_id.tendsto_approx x
    refine ht.congr' ?_
    filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds hx)] with k hk
    simp only [u_sf, SimpleFunc.coe_map, Function.comp_apply]
    split_ifs with h
    · rfl
    · exact (h hk).elim
  let D : Set (EuclideanSpace ℝ (Fin n)) := ⋃ k : ℕ, ((u_sf k).range : Set _)
  have hD_count : D.Countable := Set.countable_iUnion fun k ↦ (u_sf k).range.countable_toSet
  have hD_mem : ∀ q ∈ D, q ∈ Metric.ball 0 r := by
    rintro q hq
    rcases Set.mem_iUnion.mp hq with ⟨k, hk⟩
    rcases SimpleFunc.mem_range.mp (Finset.mem_coe.mp hk) with ⟨x, rfl⟩
    exact hu_mem k x
  let h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ if hq : q ∈ Metric.ball 0 r then (hg_meas q hq).mk (g q) else 0
  have hh_meas : ∀ q, StronglyMeasurable (h q) := fun q ↦ by
    dsimp only [h]; split_ifs with hq
    · exact (hg_meas q hq).stronglyMeasurable_mk
    · exact stronglyMeasurable_zero
  have hh_ae : ∀ q ∈ Metric.ball 0 r, g q =ᵐ[μ] h q := fun q hq ↦ by
    simp only [h, hq, ↓reduceDIte]; exact (hg_meas q hq).ae_eq_mk
  have hae_D : ∀ᵐ y' ∂μ, ∀ q ∈ D, g q y' = h q y' := by
    have : Countable D := hD_count.to_subtype
    filter_upwards [ae_all_iff.mpr fun q : D ↦ hh_ae q.1 (hD_mem q.1 q.2)] with y' hy' q hq
      using hy' ⟨q, hq⟩
  let U : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun k p ↦ h (u_sf k p.1) p.2
  have hU_meas : ∀ k, StronglyMeasurable (U k) := fun k ↦
    stronglyMeasurable_comp_simpleFunc_fst (u_sf k) h hh_meas
  let gTilde : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ limUnder atTop (fun k ↦ U k p)
  have hgTilde_meas : StronglyMeasurable gTilde := StronglyMeasurable.limUnder hU_meas
  let gHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ if ‖gTilde p‖ ≤ C₁ then gTilde p else 0
  have hgHat_meas : StronglyMeasurable gHat :=
    StronglyMeasurable.ite (hgTilde_meas.norm.measurableSet_le stronglyMeasurable_const)
      hgTilde_meas stronglyMeasurable_zero
  have hgHat_bdd : ∀ p, ‖gHat p‖ ≤ C₁ := fun p ↦ by
    dsimp only [gHat]; split_ifs with hle
    · exact hle
    · rw [norm_zero]; exact hC₁
  refine ⟨gHat, hgHat_meas, hgHat_bdd, ?_⟩
  filter_upwards [ae_mem_eball_of_measure_eq_one hμ, hae_D] with y' hy' hDy' x hx
  have htend_U : Tendsto (fun k ↦ U k (x, y')) atTop (𝓝 (g x y')) := by
    have hwithin : Tendsto (fun k ↦ u_sf k x) atTop (𝓝[Metric.ball 0 r] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hu_tendsto x hx)
        (Eventually.of_forall fun k ↦ hu_mem k x)
    exact ((hg_cont y' hy' x hx).tendsto.comp hwithin).congr fun k ↦
      hDy' (u_sf k x) (Set.mem_iUnion.mpr ⟨k, SimpleFunc.mem_range_self _ _⟩)
  have htilde : gTilde (x, y') = g x y' := htend_U.limUnder_eq
  simp only [gHat, htilde, hg_bdd x hx y' hy', ↓reduceIte]

private noncomputable def sgdSurrogateIter {Ω : Type*} {n m : ℕ}
    (gHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (a : ℕ → ℝ) (φ : ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → Ω → EuclideanSpace ℝ (Fin n)
  | 0, _ => x₀
  | k + 1, ω => sgdSurrogateIter gHat a φ y x₀ k ω -
      (a k / φ) • gHat (sgdSurrogateIter gHat a φ y x₀ k ω, y k ω)

private lemma measurable_sgdSurrogateIter {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (gHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hgHat : StronglyMeasurable gHat) (a : ℕ → ℝ) (φ : ℝ)
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (hy_meas : ∀ k, Measurable (y k))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Measurable[sgdFiltration y hy_meas k] (sgdSurrogateIter gHat a φ y x₀ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hxk := ih.mono ((sgdFiltration y hy_meas).mono (Nat.le_succ k)) le_rfl
    exact hxk.sub ((hgHat.measurable.comp
      (hxk.prodMk (measurable_sgdFiltration_succ hy_meas k))).const_smul (a k / φ))

private lemma ae_eq_sgdSurrogateIter {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {ρ : ℝ≥0∞}
    {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {a : ℕ → ℝ} {R₀ φ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (ha_pos : ∀ k, 0 < a k) (ha_sq : Summable (fun k ↦ a k ^ 2)) (hR₀ : 0 < R₀)
    (hcoer : ∀ x, R₀ ≤ ‖x‖ → ∀ y' ∈ Metric.eball 0 ρ,
      0 ≤ ⟪x, gradient (fun z ↦ f z y') x⟫_ℝ)
    (hgrad_bdd : ∃ C : ℝ, ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      ∀ y' ∈ Metric.eball 0 ρ, ‖gradient (fun z ↦ f z y') x‖ ≤ C)
    (hφ_pos : 0 < φ) (hφ_ge : sgdGradSup f (sgdRadius x₀ a R₀) ρ ≤ φ)
    (hy_mem : ∀ k ω, y k ω ∈ Metric.eball 0 ρ)
    (hy_meas : ∀ k, Measurable (y k)) (hy_map : ∀ k, Measure.map (y k) P = μ)
    {gHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hgHat_ae : ∀ᵐ y' ∂μ, ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      gradient (fun z ↦ f z y') x = gHat (x, y')) :
    ∀ᵐ ω ∂P, ∀ k : ℕ,
      sgdSurrogateIter gHat a φ y x₀ k ω =
        sgdIter f a φ (fun j ↦ y j ω) x₀ k ∧
      gHat (sgdSurrogateIter gHat a φ y x₀ k ω, y k ω) =
        gradient (fun z ↦ f z (y k ω)) (sgdIter f a φ (fun j ↦ y j ω) x₀ k) := by
  have hy_rep : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      gradient (fun z ↦ f z (y k ω)) x = gHat (x, y k ω) := fun k ↦ by
    have hmap_ae : ∀ᵐ y' ∂Measure.map (y k) P, ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
        gradient (fun z ↦ f z y') x = gHat (x, y') := hy_map k ▸ hgHat_ae
    exact ae_of_ae_map (hy_meas k).aemeasurable hmap_ae
  filter_upwards [ae_all_iff.mpr hy_rep] with ω hω
  have hxeq : ∀ k, sgdSurrogateIter gHat a φ y x₀ k ω =
      sgdIter f a φ (fun j ↦ y j ω) x₀ k := fun k ↦ by
    induction k with
    | zero => simp [sgdSurrogateIter]
    | succ k ih =>
      have hnorm := sgdIter_mem_ball ha_pos ha_sq hR₀ hcoer hgrad_bdd hφ_pos hφ_ge
        (fun j ↦ hy_mem j ω) k
      simp only [sgdSurrogateIter, sgdIter_succ, ih, ← hω k _ hnorm]
  intro k
  have hnorm := sgdIter_mem_ball ha_pos ha_sq hR₀ hcoer hgrad_bdd hφ_pos hφ_ge
    (fun j ↦ hy_mem j ω) k
  exact ⟨hxeq k, by rw [hxeq k, ← hω k _ hnorm]⟩

end Helpers

/-! ### Martingale series convergence, squared-gradient summability, and objective convergence -/

section MartingaleAndObjective

variable {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {ρ : ℝ≥0∞}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
  (hμ : μ (Metric.eball 0 ρ) = 1)
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
  {a : ℕ → ℝ} {R₀ φ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
  {y : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
  (ha_pos : ∀ k, 0 < a k) (ha_sq : Summable (fun k ↦ a k ^ 2)) (hR₀ : 0 < R₀)
  (hf_meas : ∀ x, AEStronglyMeasurable (fun y' ↦ f x y') μ)
  (hf_c1 : ∀ y' ∈ Metric.eball 0 ρ,
    ContDiffOn ℝ 1 (fun x ↦ f x y') (Metric.ball 0 (sgdRadius x₀ a R₀)))
  {C₀ C₁ : ℝ}
  (hf_bdd : ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀), ∀ y' ∈ Metric.eball 0 ρ, |f x y'| ≤ C₀)
  (hgrad_bdd : ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀), ∀ y' ∈ Metric.eball 0 ρ,
    ‖gradient (fun z ↦ f z y') x‖ ≤ C₁)
  (hcoer : ∀ x, R₀ ≤ ‖x‖ → ∀ y' ∈ Metric.eball 0 ρ,
    0 ≤ ⟪x, gradient (fun z ↦ f z y') x⟫_ℝ)
  (hφ_pos : 0 < φ) (hφ_ge : sgdGradSup f (sgdRadius x₀ a R₀) ρ ≤ φ)
  (hy_meas : ∀ k, Measurable (y k)) (hy_mem : ∀ k ω, y k ω ∈ Metric.eball 0 ρ)
  (hy_indep : iIndepFun y P) (hy_map : ∀ k, Measure.map (y k) P = μ)

include hμ ha_pos ha_sq hR₀ hf_meas hf_c1 hf_bdd hgrad_bdd hcoer hφ_pos hφ_ge
  hy_meas hy_mem hy_indep hy_map

private lemma sgd_martingale_core :
    (∀ k, Integrable (fun ω ↦ ∫ y', f (sgdIter f a φ (fun j ↦ y j ω) x₀ k) y' ∂μ) P) ∧
    (∀ k, Integrable (fun ω ↦
      ‖gradient (fun x ↦ ∫ y', f x y' ∂μ) (sgdIter f a φ (fun j ↦ y j ω) x₀ k)‖ ^ 2) P) ∧
    (∀ k, Integrable (fun ω ↦
      ⟪gradient (fun x ↦ ∫ y', f x y' ∂μ) (sgdIter f a φ (fun j ↦ y j ω) x₀ k),
        gradient (fun z ↦ f z (y k ω)) (sgdIter f a φ (fun j ↦ y j ω) x₀ k)⟫_ℝ) P) ∧
    (∀ k, ∫ ω, ⟪gradient (fun x ↦ ∫ y', f x y' ∂μ) (sgdIter f a φ (fun j ↦ y j ω) x₀ k),
      gradient (fun z ↦ f z (y k ω)) (sgdIter f a φ (fun j ↦ y j ω) x₀ k)⟫_ℝ ∂P =
      ∫ ω, ‖gradient (fun x ↦ ∫ y', f x y' ∂μ) (sgdIter f a φ (fun j ↦ y j ω) x₀ k)‖ ^ 2 ∂P) ∧
    (∀ᵐ ω ∂P, ∃ S : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k *
      ⟪gradient (fun z ↦ ∫ y', f z y' ∂μ) (sgdIter f a φ (fun j ↦ y j ω) x₀ k),
        gradient (fun z ↦ f z (y k ω)) (sgdIter f a φ (fun j ↦ y j ω) x₀ k) -
          gradient (fun z ↦ ∫ y', f z y' ∂μ) (sgdIter f a φ (fun j ↦ y j ω) x₀ k)⟫_ℝ)
      atTop (𝓝 S)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let F_obj : E → ℝ := fun x ↦ ∫ y', f x y' ∂μ
  let R₁ := sgdRadius x₀ a R₀
  have hR₁_pos : 0 < R₁ := sgdRadius_pos x₀ hR₀ (fun k ↦ (ha_pos k).le) ha_sq
  have hae_ball : ∀ᵐ y' ∂μ, y' ∈ Metric.eball 0 ρ := ae_mem_eball_of_measure_eq_one hμ
  obtain ⟨y₀, hy₀⟩ := hae_ball.exists
  have hC₁_nn : 0 ≤ C₁ :=
    (norm_nonneg _).trans (hgrad_bdd 0 (Metric.mem_ball_self hR₁_pos) y₀ hy₀)
  have hf_diff := differentiableAt_of_contDiffOn_ball hf_c1
  have hf_cont_grad : ∀ y' ∈ Metric.eball 0 ρ,
      ContinuousOn (fun z ↦ gradient (fun w ↦ f w y') z) (Metric.ball 0 R₁) := fun y' hy' ↦
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      ((hf_c1 y' hy').continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl)
  let g : E → EuclideanSpace ℝ (Fin m) → E := fun z y' ↦ gradient (fun w ↦ f w y') z
  have hg_meas : ∀ z ∈ Metric.ball 0 R₁, AEStronglyMeasurable (g z) μ := fun z hz ↦
    aestronglyMeasurable_gradient_eval hμ (fun w _ ↦ hf_meas w) hf_diff hz
  obtain ⟨gHat, hgHat_meas, hgHat_bdd, hgHat_ae⟩ :=
    exists_stronglyMeasurable_caratheodory_rep hμ hR₁_pos hC₁_nn hg_meas hf_cont_grad hgrad_bdd
  let ℱ := sgdFiltration y hy_meas
  let xTilde := sgdSurrogateIter gHat a φ y x₀
  have hxTilde_meas := measurable_sgdSurrogateIter gHat hgHat_meas a φ y hy_meas x₀
  have hx_ae := ae_eq_sgdSurrogateIter ha_pos ha_sq hR₀ hcoer ⟨C₁, hgrad_bdd⟩ hφ_pos hφ_ge
    hy_mem hy_meas hy_map hgHat_ae
  have hx_mem : ∀ k ω, sgdIter f a φ (fun j ↦ y j ω) x₀ k ∈ Metric.ball 0 R₁ := fun k ω ↦
    sgdIter_mem_ball ha_pos ha_sq hR₀ hcoer ⟨C₁, hgrad_bdd⟩ hφ_pos hφ_ge (fun j ↦ hy_mem j ω) k
  have hF_grad : ∀ z ∈ Metric.ball 0 R₁, HasGradientAt F_obj (∫ y', g z y' ∂μ) z :=
    fun z hz ↦ integral_hasGradientAt hμ (fun w _ ↦ hf_meas w) hf_diff ⟨C₀, hf_bdd⟩
      ⟨C₁, hgrad_bdd⟩ hz
  have hF_cont : ContinuousOn F_obj (Metric.ball 0 R₁) := HasGradientAt.continuousOn hF_grad
  have hgradF_eq : ∀ z ∈ Metric.ball 0 R₁, gradient F_obj z = ∫ y', g z y' ∂μ :=
    fun z hz ↦ (hF_grad z hz).gradient
  have hgradF_bdd : ∀ z ∈ Metric.ball 0 R₁, ‖gradient F_obj z‖ ≤ C₁ := fun z hz ↦ by
    have hint : Integrable (g z) μ :=
      (integrable_const C₁).mono' (hg_meas z hz)
        (hae_ball.mono fun y' hy' ↦ hgrad_bdd z hz y' hy')
    rw [hgradF_eq z hz]
    calc ‖∫ y', g z y' ∂μ‖ ≤ ∫ y', ‖g z y'‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _y', C₁ ∂μ := integral_mono_ae hint.norm (integrable_const C₁)
          (hae_ball.mono fun y' hy' ↦ hgrad_bdd z hz y' hy')
      _ = C₁ := by simp
  let FHat : E → ℝ :=
    Function.extend Subtype.val ((Metric.ball (0 : E) R₁).domRestrict F_obj) (fun _ ↦ 0)
  have hFHat_meas : Measurable FHat :=
    (MeasurableEmbedding.subtype_coe Metric.isOpen_ball.measurableSet).measurable_extend
      (continuousOn_iff_continuous_domRestrict.1 hF_cont).measurable measurable_const
  have hFHat_eq : ∀ z ∈ Metric.ball 0 R₁, FHat z = F_obj z := fun z hz ↦
    Subtype.coe_injective.extend_apply _ _ (⟨z, hz⟩ : Metric.ball (0 : E) R₁)
  let gradFHat : E → E := fun z ↦ if z ∈ Metric.ball 0 R₁ then gradient F_obj z else 0
  have hgradFHat_meas : Measurable gradFHat :=
    Measurable.ite Metric.isOpen_ball.measurableSet (TauCeti.measurable_gradient F_obj)
      measurable_const
  have hgradFHat_bdd : ∀ z, ‖gradFHat z‖ ≤ C₁ := fun z ↦ by
    dsimp only [gradFHat]; split_ifs with hz
    · exact hgradF_bdd z hz
    · rw [norm_zero]; exact hC₁_nn
  have hgradFHat_eq : ∀ z ∈ Metric.ball 0 R₁, gradFHat z = gradient F_obj z :=
    fun z hz ↦ by simp only [gradFHat, hz, ↓reduceIte]
  have hF_int : ∀ k, Integrable (fun ω ↦ F_obj (sgdIter f a φ (fun j ↦ y j ω) x₀ k)) P :=
      fun k ↦ by
    have hae : (fun ω ↦ F_obj (sgdIter f a φ (fun j ↦ y j ω) x₀ k)) =ᵐ[P]
        fun ω ↦ FHat (xTilde k ω) := by
      filter_upwards [hx_ae] with ω hω; dsimp only [xTilde]
      rw [(hω k).1, hFHat_eq _ (hx_mem k ω)]
    have hsm : AEStronglyMeasurable (fun ω ↦ FHat (xTilde k ω)) P :=
      (hFHat_meas.comp ((hxTilde_meas k).mono (ℱ.le k) le_rfl)).aestronglyMeasurable
    exact (integrable_const C₀).mono' (hsm.congr hae.symm) (ae_of_all _ fun ω ↦ by
      simpa only [Real.norm_eq_abs] using abs_integral_le_of_eball hμ hf_meas hf_bdd (hx_mem k ω))
  have hgradF_sq_int : ∀ k,
      Integrable (fun ω ↦ ‖gradient F_obj (sgdIter f a φ (fun j ↦ y j ω) x₀ k)‖ ^ 2) P :=
      fun k ↦ by
    have hae : (fun ω ↦ ‖gradient F_obj (sgdIter f a φ (fun j ↦ y j ω) x₀ k)‖ ^ 2) =ᵐ[P]
        fun ω ↦ ‖gradFHat (xTilde k ω)‖ ^ 2 := by
      filter_upwards [hx_ae] with ω hω; dsimp only [xTilde]
      rw [(hω k).1, hgradFHat_eq _ (hx_mem k ω)]
    have hsm : AEStronglyMeasurable (fun ω ↦ ‖gradFHat (xTilde k ω)‖ ^ 2) P :=
      (((hgradFHat_meas.comp ((hxTilde_meas k).mono (ℱ.le k) le_rfl)).norm.pow_const
        2)).aestronglyMeasurable
    exact (integrable_const (C₁ ^ 2)).mono' (hsm.congr hae.symm) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← hgradFHat_eq _ (hx_mem k ω)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgradFHat_bdd _) 2)
  have hinner_int : ∀ k, Integrable (fun ω ↦
      ⟪gradient F_obj (sgdIter f a φ (fun j ↦ y j ω) x₀ k),
        g (sgdIter f a φ (fun j ↦ y j ω) x₀ k) (y k ω)⟫_ℝ) P := fun k ↦ by
    have hae : (fun ω ↦ ⟪gradient F_obj (sgdIter f a φ (fun j ↦ y j ω) x₀ k),
        g (sgdIter f a φ (fun j ↦ y j ω) x₀ k) (y k ω)⟫_ℝ) =ᵐ[P]
        fun ω ↦ ⟪gradFHat (xTilde k ω), gHat (xTilde k ω, y k ω)⟫_ℝ := by
      filter_upwards [hx_ae] with ω hω; dsimp only [xTilde, g]
      rw [(hω k).2, (hω k).1, hgradFHat_eq _ (hx_mem k ω)]
    have hsm_surr : StronglyMeasurable
        (fun ω ↦ ⟪gradFHat (xTilde k ω), gHat (xTilde k ω, y k ω)⟫_ℝ) :=
      (hgradFHat_meas.stronglyMeasurable.comp_measurable
        ((hxTilde_meas k).mono (ℱ.le k) le_rfl)).inner
        (hgHat_meas.comp_measurable (((hxTilde_meas k).mono (ℱ.le k) le_rfl).prodMk (hy_meas k)))
    refine (integrable_const (C₁ * C₁)).mono'
      (hsm_surr.aestronglyMeasurable.congr hae.symm) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, ← hgradFHat_eq _ (hx_mem k ω)]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hgradFHat_bdd _) (hgrad_bdd _ (hx_mem k ω) _ (hy_mem k ω))
        (norm_nonneg _) hC₁_nn)
  let φ₂ : E × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦ ⟪gradFHat p.1, gHat p - gradFHat p.1⟫_ℝ
  have hφ₂_sm : StronglyMeasurable φ₂ :=
    (hgradFHat_meas.stronglyMeasurable.comp_measurable measurable_fst).inner
      (hgHat_meas.sub (hgradFHat_meas.stronglyMeasurable.comp_measurable measurable_fst))
  let d : ℕ → Ω → ℝ := fun k ω ↦ φ₂ (xTilde k ω, y k ω)
  have hd_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k) := fun k ↦
    hφ₂_sm.comp_measurable (((hxTilde_meas k).mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk
      (measurable_sgdFiltration_succ hy_meas k))
  have hd_bdd : ∀ k ω, |d k ω| ≤ 2 * C₁ ^ 2 := fun k ω ↦ by
    dsimp only [d, φ₂]
    have h2 : ‖gHat (xTilde k ω, y k ω) - gradFHat (xTilde k ω)‖ ≤ C₁ + C₁ :=
      (norm_sub_le _ _).trans (add_le_add (hgHat_bdd _) (hgradFHat_bdd _))
    calc |⟪gradFHat (xTilde k ω), gHat (xTilde k ω, y k ω) - gradFHat (xTilde k ω)⟫_ℝ|
        ≤ C₁ * (C₁ + C₁) := (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hgradFHat_bdd _) h2 (norm_nonneg _) hC₁_nn)
      _ = 2 * C₁ ^ 2 := by ring
  have hd_int : ∀ k, Integrable (d k) P := fun k ↦
    (integrable_const (2 * C₁ ^ 2)).mono'
      ((hd_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hd_bdd k ω)
  have hd_cond : ∀ k, P[d k | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (ℱ.le k) (hxTilde_meas k) (hy_meas k) (indep_comap_sgdFiltration hy_meas hy_indep k)
      hφ₂_sm (hd_int k)
    refine hcond.trans ?_
    filter_upwards [hx_ae] with ω hω
    rw [hy_map k, (hω k).1, Pi.zero_apply]
    let xk := sgdIter f a φ (fun j ↦ y j ω) x₀ k
    have hx_ball := hx_mem k ω
    have hint_g : Integrable (g xk) μ :=
      (integrable_const C₁).mono' (hg_meas xk hx_ball)
        (hae_ball.mono fun y' hy' ↦ hgrad_bdd xk hx_ball y' hy')
    have hcongr : ∫ y', φ₂ (xk, y') ∂μ =
        ∫ y', (innerSL ℝ (gradient F_obj xk)) (g xk y' - gradient F_obj xk) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hgHat_ae] with y' hy'
      dsimp only [φ₂, F_obj, g]; rw [hgradFHat_eq xk hx_ball, ← hy' xk hx_ball]; rfl
    have hint_sub : Integrable (fun y' ↦ g xk y' - gradient F_obj xk) μ :=
      hint_g.sub (integrable_const _)
    rw [hcongr, (innerSL ℝ (gradient F_obj xk)).integral_comp_comm hint_sub,
      integral_sub hint_g (integrable_const _)]
    have hconst_int : ∫ _y', gradient F_obj xk ∂μ = gradient F_obj xk := by simp
    rw [hconst_int, ← hgradF_eq xk hx_ball, sub_self, map_zero]
  have hinner_eq : ∀ k,
      ∫ ω, ⟪gradient F_obj (sgdIter f a φ (fun j ↦ y j ω) x₀ k),
        g (sgdIter f a φ (fun j ↦ y j ω) x₀ k) (y k ω)⟫_ℝ ∂P =
      ∫ ω, ‖gradient F_obj (sgdIter f a φ (fun j ↦ y j ω) x₀ k)‖ ^ 2 ∂P := fun k ↦ by
    have hd_zero : ∫ ω, d k ω ∂P = 0 := by
      rw [← integral_condExp (ℱ.le k), integral_congr_ae (hd_cond k)]; simp
    have hd_ae : d k =ᵐ[P] fun ω ↦
        ⟪gradient F_obj (sgdIter f a φ (fun j ↦ y j ω) x₀ k),
          g (sgdIter f a φ (fun j ↦ y j ω) x₀ k) (y k ω)⟫_ℝ -
        ‖gradient F_obj (sgdIter f a φ (fun j ↦ y j ω) x₀ k)‖ ^ 2 := by
      filter_upwards [hx_ae] with ω hω; dsimp only [d, φ₂, xTilde, F_obj, g]
      rw [(hω k).2, (hω k).1, hgradFHat_eq _ (hx_mem k ω), inner_sub_right,
        real_inner_self_eq_norm_sq]
    rw [integral_congr_ae hd_ae, integral_sub (hinner_int k) (hgradF_sq_int k)] at hd_zero
    exact sub_eq_zero.mp hd_zero
  have hd_md : IsMartingaleDifference d ℱ P :=
    isMartingaleDifference_iff.mpr ⟨hd_sm, hd_int, hd_cond⟩
  let w : ℕ → Ω → ℝ := fun k _ ↦ a k
  have hw_L2 : ∀ k, MemLp (fun ω ↦ w k ω • d k ω) 2 P := fun k ↦ by
    refine MemLp.of_bound
      ((((hd_sm k).mono (ℱ.le (k + 1))).const_smul (a k)).aestronglyMeasurable)
      (a k * (2 * C₁ ^ 2)) (ae_of_all _ fun ω ↦ ?_)
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (ha_pos k)]
    exact mul_le_mul_of_nonneg_left (hd_bdd k ω) (ha_pos k).le
  have hsum_L2 : Summable (fun k ↦ ∫ ω, w k ω ^ 2 * ‖d k ω‖ ^ 2 ∂P) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ by positivity) (fun k ↦ ?_)
      (ha_sq.mul_right ((2 * C₁ ^ 2) ^ 2))
    calc ∫ ω, w k ω ^ 2 * ‖d k ω‖ ^ 2 ∂P
        ≤ ∫ _ω, a k ^ 2 * (2 * C₁ ^ 2) ^ 2 ∂P := by
          refine integral_mono (((hw_L2 k).integrable_norm_pow (by norm_num)).congr
            (ae_of_all _ fun ω ↦ by simp only [smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs]))
            (integrable_const _) fun ω ↦ mul_le_mul_of_nonneg_left
              (by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd k ω) 2)
              (sq_nonneg _)
      _ = a k ^ 2 * (2 * C₁ ^ 2) ^ 2 := by simp
  obtain ⟨S_lim, _, _, hae_lim⟩ := hd_md.exists_memLp_two_and_ae_tendsto_weightedNoiseSum
    (fun _ ↦ stronglyMeasurable_const) hw_L2 hsum_L2
  refine ⟨hF_int, hgradF_sq_int, hinner_int, hinner_eq, ?_⟩
  filter_upwards [hae_lim, hx_ae] with ω hlim hω
  refine ⟨S_lim ω, hlim.congr fun N ↦ ?_⟩
  rw [weightedNoiseSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [w, d, φ₂, xTilde]
  rw [smul_eq_mul, (hω k).2, (hω k).1, hgradFHat_eq _ (hx_mem k ω)]

/-- Almost-sure convergence of the centered gradient martingale-difference partial sums
`∑_{k=0}^{N-1} a_k * ⟪∇ F(x_k), ∇_x f(x_k, y_k) - ∇ F(x_k)⟫_ℝ` along stochastic gradient descent
iterates. -/
theorem sgd_ae_tendsto_centered_grad_sum :
    ∀ᵐ ω ∂P, ∃ S : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k *
      ⟪gradient (fun z ↦ ∫ y', f z y' ∂μ) (sgdIter f a φ (fun j ↦ y j ω) x₀ k),
        gradient (fun z ↦ f z (y k ω)) (sgdIter f a φ (fun j ↦ y j ω) x₀ k) -
          gradient (fun z ↦ ∫ y', f z y' ∂μ) (sgdIter f a φ (fun j ↦ y j ω) x₀ k)⟫_ℝ)
      atTop (𝓝 S) :=
  (sgd_martingale_core hμ ha_pos ha_sq hR₀ hf_meas hf_c1 hf_bdd hgrad_bdd hcoer hφ_pos hφ_ge
    hy_meas hy_mem hy_indep hy_map).2.2.2.2

variable {M : ℝ} (hM : 0 ≤ M)
  (hgrad_lip : ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
    ∀ x' ∈ Metric.ball 0 (sgdRadius x₀ a R₀), ∀ y' ∈ Metric.eball 0 ρ,
      ‖gradient (fun w ↦ f w y') x - gradient (fun w ↦ f w y') x'‖ ≤ M * ‖x - x'‖)

include hM hgrad_lip

/-- Summability of `a_k * E[‖∇ F(x_k)‖^2]` for stochastic gradient descent iterates. -/
theorem sgd_summable_integral_grad_sq :
    Summable (fun k ↦ a k *
      ∫ ω, ‖gradient (fun z ↦ ∫ y', f z y' ∂μ)
        (sgdIter f a φ (fun j ↦ y j ω) x₀ k)‖ ^ 2 ∂P) := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∫ y', f x y' ∂μ
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦ sgdIter f a φ (fun j ↦ y j ω) x₀ k
  have hf_diff := differentiableAt_of_contDiffOn_ball hf_c1
  obtain ⟨hF_int, _, hinner_int, hinner_eq, _⟩ :=
    sgd_martingale_core hμ ha_pos ha_sq hR₀ hf_meas hf_c1 hf_bdd hgrad_bdd hcoer
      hφ_pos hφ_ge hy_meas hy_mem hy_indep hy_map
  have hstep_int : ∀ k, ∫ ω, F (x (k + 1) ω) ∂P ≤ ∫ ω, F (x k ω) ∂P -
      (a k / φ) * ∫ ω, ‖gradient F (x k ω)‖ ^ 2 ∂P + M / 2 * a k ^ 2 := fun k ↦ by
    have hpt : ∀ ω, F (x (k + 1) ω) ≤ F (x k ω) -
        (a k / φ) * ⟪gradient F (x k ω), gradient (fun z ↦ f z (y k ω)) (x k ω)⟫_ℝ +
        M / 2 * a k ^ 2 := fun ω ↦
      sgd_descent_step hμ ha_pos ha_sq hR₀ hM (fun z _ ↦ hf_meas z) hf_diff ⟨C₀, hf_bdd⟩
        ⟨C₁, hgrad_bdd⟩ hgrad_lip hcoer hφ_pos hφ_ge (fun j ↦ hy_mem j ω) k
    have hF_k : Integrable (fun ω ↦ F (x k ω)) P := hF_int k
    have hin_k : Integrable
        (fun ω ↦ ⟪gradient F (x k ω), gradient (fun z ↦ f z (y k ω)) (x k ω)⟫_ℝ) P := hinner_int k
    have hsub_int : Integrable (fun ω ↦ F (x k ω) -
        (a k / φ) * ⟪gradient F (x k ω), gradient (fun z ↦ f z (y k ω)) (x k ω)⟫_ℝ) P :=
      hF_k.sub (hin_k.const_mul (a k / φ))
    have hint_rhs : Integrable (fun ω ↦ F (x k ω) -
        (a k / φ) * ⟪gradient F (x k ω), gradient (fun z ↦ f z (y k ω)) (x k ω)⟫_ℝ +
        M / 2 * a k ^ 2) P := hsub_int.add (integrable_const (M / 2 * a k ^ 2))
    have hrhs : ∫ ω, (F (x k ω) -
        (a k / φ) * ⟪gradient F (x k ω), gradient (fun z ↦ f z (y k ω)) (x k ω)⟫_ℝ +
        M / 2 * a k ^ 2) ∂P =
        ∫ ω, F (x k ω) ∂P - (a k / φ) * ∫ ω, ‖gradient F (x k ω)‖ ^ 2 ∂P + M / 2 * a k ^ 2 := by
      rw [integral_add hsub_int (integrable_const _),
        integral_sub hF_k (hin_k.const_mul (a k / φ)), integral_const_mul]
      have hconst_m : ∫ _ω, M / 2 * a k ^ 2 ∂P = M / 2 * a k ^ 2 := by simp
      rw [hconst_m]; dsimp only [F, x]; rw [hinner_eq k]
    exact (integral_mono (hF_int (k + 1)) hint_rhs hpt).trans_eq hrhs
  have hbound : ∀ K : ℕ, ∑ j ∈ Finset.range K, a j * ∫ ω, ‖gradient F (x j ω)‖ ^ 2 ∂P ≤
      φ * (F x₀ + C₀ + M / 2 * ∑' j, a j ^ 2) := fun K ↦ by
    have hsum_step : ∑ j ∈ Finset.range K, (a j / φ) * ∫ ω, ‖gradient F (x j ω)‖ ^ 2 ∂P ≤
        ∑ j ∈ Finset.range K, (∫ ω, F (x j ω) ∂P - ∫ ω, F (x (j + 1) ω) ∂P + M / 2 * a j ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ by linarith [hstep_int j]
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun j ↦ ∫ ω, F (x j ω) ∂P) K,
      ← Finset.mul_sum] at hsum_step
    have hx0 : ∫ ω, F (x 0 ω) ∂P = F x₀ := by simp [x]
    have hFK_ge : -C₀ ≤ ∫ ω, F (x K ω) ∂P := by
      have hpt : ∀ ω, -C₀ ≤ F (x K ω) := fun ω ↦ (abs_le.mp (abs_integral_le_of_eball hμ hf_meas
        hf_bdd (sgdIter_mem_ball ha_pos ha_sq hR₀ hcoer ⟨C₁, hgrad_bdd⟩ hφ_pos hφ_ge
          (fun j ↦ hy_mem j ω) K))).1
      simpa using integral_mono (integrable_const (-C₀)) (hF_int K) hpt
    have hsum_a2_le := ha_sq.sum_le_tsum (Finset.range K) fun j _ ↦ sq_nonneg (a j)
    have hdiv : ∑ j ∈ Finset.range K, (a j / φ) * ∫ ω, ‖gradient F (x j ω)‖ ^ 2 ∂P =
        (∑ j ∈ Finset.range K, a j * ∫ ω, ‖gradient F (x j ω)‖ ^ 2 ∂P) / φ := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hx0] at hsum_step
    have hM_mul := mul_le_mul_of_nonneg_left hsum_a2_le (div_nonneg hM zero_le_two)
    rw [mul_comm]
    exact (div_le_iff₀ hφ_pos).mp (by linarith)
  exact summable_of_sum_range_le (fun k ↦ mul_nonneg (ha_pos k).le
    (integral_nonneg fun _ ↦ sq_nonneg _)) hbound

/-- Almost-sure summability of `a_k * ‖∇ F(x_k)‖^2` along stochastic gradient descent paths. -/
theorem sgd_ae_summable_grad_sq :
    ∀ᵐ ω ∂P, Summable (fun k ↦ a k *
      ‖gradient (fun z ↦ ∫ y', f z y' ∂μ)
        (sgdIter f a φ (fun j ↦ y j ω) x₀ k)‖ ^ 2) := by
  obtain ⟨_, hgrad_sq_int, _, _, _⟩ :=
    sgd_martingale_core hμ ha_pos ha_sq hR₀ hf_meas hf_c1 hf_bdd hgrad_bdd hcoer
      hφ_pos hφ_ge hy_meas hy_mem hy_indep hy_map
  have hsum_int := sgd_summable_integral_grad_sq hμ ha_pos ha_sq hR₀ hf_meas hf_c1 hf_bdd
    hgrad_bdd hcoer hφ_pos hφ_ge hy_meas hy_mem hy_indep hy_map hM hgrad_lip
  refine ae_summable_of_nonneg_of_summable_integral
    (fun k ↦ (hgrad_sq_int k).const_mul (a k))
    (fun k ↦ ae_of_all _ fun _ ↦ mul_nonneg (ha_pos k).le (sq_nonneg _)) ?_
  simpa only [integral_const_mul] using hsum_int

/-- Almost-sure convergence of the partial sums of the mixed gradient inner-product series
`∑_{k=0}^{N-1} a_k * ⟪∇ F(x_k), ∇_x f(x_k, y_k)⟫_ℝ`. -/
theorem sgd_ae_tendsto_mixed_grad_sum :
    ∀ᵐ ω ∂P, ∃ S : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k *
      ⟪gradient (fun z ↦ ∫ y', f z y' ∂μ) (sgdIter f a φ (fun j ↦ y j ω) x₀ k),
        gradient (fun z ↦ f z (y k ω)) (sgdIter f a φ (fun j ↦ y j ω) x₀ k)⟫_ℝ)
      atTop (𝓝 S) := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∫ y', f x y' ∂μ
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦ sgdIter f a φ (fun j ↦ y j ω) x₀ k
  have hmart := sgd_ae_tendsto_centered_grad_sum hμ ha_pos ha_sq hR₀ hf_meas hf_c1 hf_bdd
    hgrad_bdd hcoer hφ_pos hφ_ge hy_meas hy_mem hy_indep hy_map
  have hsq := sgd_ae_summable_grad_sq hμ ha_pos ha_sq hR₀ hf_meas hf_c1 hf_bdd hgrad_bdd
    hcoer hφ_pos hφ_ge hy_meas hy_mem hy_indep hy_map hM hgrad_lip
  filter_upwards [hmart, hsq] with ω ⟨S₁, hS₁⟩ hsum_ω
  refine ⟨S₁ + ∑' k, a k * ‖gradient F (x k ω)‖ ^ 2,
    (hS₁.add hsum_ω.tendsto_sum_tsum_nat).congr fun N ↦ ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring

/-- Almost-sure convergence of the expected objective sequence `F(x_k) = ∫ y', f x_k y' ∂μ` to a
finite limit along stochastic gradient descent iterates. -/
theorem sgd_ae_tendsto_obj :
    ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun k ↦ ∫ y', f (sgdIter f a φ (fun j ↦ y j ω) x₀ k) y' ∂μ) atTop (𝓝 L) := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∫ y', f x y' ∂μ
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦ sgdIter f a φ (fun j ↦ y j ω) x₀ k
  have hf_diff := differentiableAt_of_contDiffOn_ball hf_c1
  have hmixed := sgd_ae_tendsto_mixed_grad_sum hμ ha_pos ha_sq hR₀ hf_meas hf_c1 hf_bdd
    hgrad_bdd hcoer hφ_pos hφ_ge hy_meas hy_mem hy_indep hy_map hM hgrad_lip
  filter_upwards [hmixed] with ω ⟨S, hS⟩
  let tail : ℕ → ℝ := fun k ↦ S - ∑ j ∈ Finset.range k,
    a j * ⟪gradient F (x j ω), gradient (fun z ↦ f z (y j ω)) (x j ω)⟫_ℝ
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := S)).sub hS
  have htail_step : ∀ k, tail k - tail (k + 1) =
      a k * ⟪gradient F (x k ω), gradient (fun z ↦ f z (y k ω)) (x k ω)⟫_ℝ := fun k ↦ by
    dsimp only [tail]; rw [Finset.sum_range_succ]; ring
  let tailA2 : ℕ → ℝ := fun k ↦ ∑' j, a (j + k) ^ 2
  have htailA2_lim : Tendsto tailA2 atTop (𝓝 0) := tendsto_sum_nat_add (fun k ↦ a k ^ 2)
  have htailA2_step : ∀ k, tailA2 k - tailA2 (k + 1) = a k ^ 2 := fun k ↦ by
    have h := tsum_nat_add_sq_eq ha_sq k; dsimp only [tailA2]; linarith
  let v : ℕ → ℝ := fun k ↦ F (x k ω) - (1 / φ) * tail k + M / 2 * tailA2 k
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun k ↦ by
    have hstep := sgd_descent_step hμ ha_pos ha_sq hR₀ hM (fun z _ ↦ hf_meas z) hf_diff
      ⟨C₀, hf_bdd⟩ ⟨C₁, hgrad_bdd⟩ hgrad_lip hcoer hφ_pos hφ_ge (fun j ↦ hy_mem j ω) k
    have hφ_step : (1 / φ) * tail k - (1 / φ) * tail (k + 1) =
        (a k / φ) * ⟪gradient F (x k ω), gradient (fun z ↦ f z (y k ω)) (x k ω)⟫_ℝ := by
      rw [← mul_sub, htail_step k]; ring
    have hM_step : M / 2 * tailA2 k - M / 2 * tailA2 (k + 1) = M / 2 * a k ^ 2 := by
      rw [← mul_sub, htailA2_step k]
    dsimp only [v]; linarith [hstep, hφ_step, hM_step]
  have hF_bdd_path : ∀ k, -C₀ ≤ F (x k ω) := fun k ↦
    (abs_le.mp (abs_integral_le_of_eball hμ hf_meas hf_bdd
      (sgdIter_mem_ball ha_pos ha_sq hR₀ hcoer ⟨C₁, hgrad_bdd⟩ hφ_pos hφ_ge
        (fun j ↦ hy_mem j ω) k))).1
  obtain ⟨B₁, hB₁⟩ := (Metric.tendsto_atTop.mp htail_lim) 1 one_pos
  let T : ℝ := 1 + ∑ j ∈ Finset.range B₁, |tail j|
  have hT : ∀ k, |tail k| ≤ T := fun k ↦ by
    by_cases hk : B₁ ≤ k
    · have hlt := hB₁ k hk; rw [Real.dist_eq, sub_zero] at hlt
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range B₁) ↦ abs_nonneg (tail j)]
    · linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (tail j))
        (Finset.mem_range.mpr (lt_of_not_ge hk))]
  have hv_bdd : BddBelow (Set.range v) := ⟨-C₀ - (1 / φ) * T, by
    rintro _ ⟨k, rfl⟩
    have h1 : -(1 / φ) * T ≤ -(1 / φ) * tail k := by
      nlinarith [(abs_le.mp (hT k)).2, div_nonneg one_pos.le hφ_pos.le]
    have h2 : 0 ≤ M / 2 * tailA2 k :=
      mul_nonneg (div_nonneg hM zero_le_two) (tsum_nonneg fun j ↦ sq_nonneg _)
    dsimp only [v]; linarith [hF_bdd_path k]⟩
  have hF_lim : Tendsto (fun k ↦ v k + (1 / φ) * tail k - M / 2 * tailA2 k)
      atTop (𝓝 ((⨅ k, v k) + (1 / φ) * 0 - M / 2 * 0)) :=
    ((tendsto_atTop_ciInf hv_anti hv_bdd).add (htail_lim.const_mul (1 / φ))).sub
      (htailA2_lim.const_mul (M / 2))
  simp only [mul_zero, add_zero, sub_zero] at hF_lim
  exact ⟨⨅ k, v k, hF_lim.congr fun k ↦ by dsimp only [v]; ring⟩

end MartingaleAndObjective

end Papers.arxiv_2104_00539
