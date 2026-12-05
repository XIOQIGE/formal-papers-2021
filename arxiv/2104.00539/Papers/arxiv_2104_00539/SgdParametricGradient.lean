module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2104_00539.SgdDefs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Parametric Gradient Regularity and Descent Lemma

Differentiation under the integral sign, local Lipschitz continuity of `∇ F` on `Metric.ball 0 r`,
and the quadratic descent upper bound for the expected objective `F x = ∫ y', f x y' ∂μ`,
formalizing `` of Hao Wu, *A Stochastic Gradient Descent Theorem and the
Back-Propagation Algorithm* (`main.tex`, lines 164–184,
`arXiv:2104.00539v1`).

## Main declarations

- `Papers.arxiv_2104_00539.aestronglyMeasurable_gradient_eval`: measurability of
  `y' ↦ ∇_x f x y'`.
- `Papers.arxiv_2104_00539.descent_lemma_of_lipschitzOn`: quadratic upper bound on convex sets for
  functions with Lipschitz gradient.
- `Papers.arxiv_2104_00539.integral_hasGradientAt`: differentiation under the integral sign for
  `x ↦ ∫ y', f x y' ∂μ`.
- `Papers.arxiv_2104_00539.integral_gradient_lipschitzOn`: `M`-Lipschitz continuity of `∇ F` on
  `Metric.ball 0 r` (first claim of ``).
- `Papers.arxiv_2104_00539.integral_quadratic_upper_bound`: quadratic descent upper bound for `F`
  on `Metric.ball 0 r` (second claim of ``).

## Source correspondence

- `` in `main.tex` (lines 164–184):
  `integral_hasGradientAt`, `integral_gradient_lipschitzOn`, `integral_quadratic_upper_bound`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory InnerProductSpace

namespace Papers.arxiv_2104_00539

section ParametricGradientHelpers

private lemma hasDerivAt_const_add_smul {n : ℕ} (x e : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ x + u • e) e t := by
  simpa only [id_eq, one_smul] using! ((hasDerivAt_id t).smul_const e).const_add x

private lemma aestronglyMeasurable_coord_gradient_eval {n m : ℕ} {ρ : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.eball 0 ρ) = 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {r : ℝ}
    (hf_meas : ∀ z ∈ Metric.ball 0 r, AEStronglyMeasurable (fun y' ↦ f z y') μ)
    (hf_diff : ∀ y' ∈ Metric.eball 0 ρ, ∀ z ∈ Metric.ball 0 r,
      DifferentiableAt ℝ (fun w ↦ f w y') z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 r)
    (e : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (fun y' ↦ ⟪e, gradient (fun w ↦ f w y') x⟫_ℝ) μ := by
  have hae_ball : ∀ᵐ y' ∂μ, y' ∈ Metric.eball 0 ρ := ae_mem_eball_of_measure_eq_one hμ
  have htend_x : Tendsto (fun k : ℕ ↦ x + (((k : ℝ) + 1)⁻¹) • e) atTop (𝓝 x) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hinv.smul_const e)
  obtain ⟨K, hK⟩ := (htend_x.eventually (Metric.isOpen_ball.mem_nhds hx)).exists_forall_of_atTop
  let φ : ℕ → EuclideanSpace ℝ (Fin m) → ℝ := fun k y' ↦
    (((k + K : ℕ) : ℝ) + 1) * (f (x + (((k + K : ℕ) : ℝ) + 1)⁻¹ • e) y' - f x y')
  have hφ_meas : ∀ k, AEStronglyMeasurable (φ k) μ := fun k ↦
    ((hf_meas _ (hK (k + K) (Nat.le_add_left K k))).sub (hf_meas x hx)).const_mul _
  refine aestronglyMeasurable_of_tendsto_ae atTop hφ_meas ?_
  filter_upwards [hae_ball] with y' hy'
  have hgrad : HasGradientAt (fun w ↦ f w y') (gradient (fun w ↦ f w y') x) x :=
    (hf_diff y' hy' x hx).hasGradientAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := hasDerivAt_const_add_smul x e 0
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • e) y')
      ⟪e, gradient (fun w ↦ f w y') x⟫_ℝ 0 := by
    have h0 : x + (0 : ℝ) • e = x := by simp
    have hfd := (h0 ▸ hgrad.hasFDerivAt).comp_hasDerivAt 0 hline
    rw [Function.comp_def, InnerProductSpace.toDual_apply_apply, h0, real_inner_comm] at hfd
    exact hfd
  have hslope := hcomp.tendsto_slope_zero_right
  have hδ : Tendsto (fun k : ℕ ↦ (((k + K : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity)⟩
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).comp
        (tendsto_add_atTop_nat K))
  refine (hslope.comp hδ).congr fun k ↦ ?_
  simp only [φ, Function.comp_def, zero_add, zero_smul, add_zero, smul_eq_mul, inv_inv]

/-- Pointwise a.e. strong measurability of `y' ↦ gradient (fun w ↦ f w y') x` at `x ∈ ball 0 r`
when `f z ·` is a.e. strongly measurable near `x` and `f · y'` is differentiable at `x`. -/
lemma aestronglyMeasurable_gradient_eval {n m : ℕ} {ρ : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.eball 0 ρ) = 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {r : ℝ}
    (hf_meas : ∀ z ∈ Metric.ball 0 r, AEStronglyMeasurable (fun y' ↦ f z y') μ)
    (hf_diff : ∀ y' ∈ Metric.eball 0 ρ, ∀ z ∈ Metric.ball 0 r,
      DifferentiableAt ℝ (fun w ↦ f w y') z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 r) :
    AEStronglyMeasurable (fun y' ↦ gradient (fun w ↦ f w y') x) μ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hrepr : (fun y' ↦ gradient (fun w ↦ f w y') x) =
      fun y' ↦ ∑ i : Fin n, ⟪b i, gradient (fun w ↦ f w y') x⟫_ℝ • b i :=
    funext fun y' ↦ (b.sum_repr' (gradient (fun w ↦ f w y') x)).symm
  rw [hrepr]
  exact Finset.univ.aestronglyMeasurable_fun_sum fun i _ ↦
    (aestronglyMeasurable_coord_gradient_eval hμ hf_meas hf_diff hx (b i)).smul_const (b i)

private lemma intervalIntegral_id_zero_one : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := fun t _ ↦ by
    have hm : HasDerivAt (fun u : ℝ ↦ u * u) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((1 * t + t * 1) / 2) t := by
      simpa only [sq] using hm.div_const (2 : ℝ)
    refine hp.congr_deriv ?_
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_id.continuousOn.intervalIntegrable)
  norm_num at h
  exact h

/-- Descent lemma on a convex set `s`: if `G` is differentiable on `s` with `M`-Lipschitz gradient,
then `G x' ≤ G x + ⟪x' - x, gradient G x⟫_ℝ + M / 2 * ‖x' - x‖ ^ 2` for all `x, x' ∈ s`. -/
theorem descent_lemma_of_lipschitzOn {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs_conv : Convex ℝ s) (hG_diff : ∀ x ∈ s, HasGradientAt G (gradient G x) x)
    {M : ℝ} (hM_nn : 0 ≤ M) (hlip : LipschitzOnWith ⟨M, hM_nn⟩ (gradient G) s)
    (hG_lip : ∀ x ∈ s, ∀ x' ∈ s, ‖gradient G x' - gradient G x‖ ≤ M * ‖x' - x‖)
    {x x' : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) (hx' : x' ∈ s) :
    G x' ≤ G x + ⟪x' - x, gradient G x⟫_ℝ + M / 2 * ‖x' - x‖ ^ 2 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x + t • x'
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦
    hs_conv hx hx' (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_eq : ∀ t : ℝ, γ t = x + t • (x' - x) := fun t ↦ by
    dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x' - x) t := fun t ↦ by
    have heq : γ = fun u ↦ x + u • (x' - x) := funext hγ_eq
    rw [heq]
    exact hasDerivAt_const_add_smul x (x' - x) t
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u ↦ G (γ u)) ⟪gradient G (γ t), x' - x⟫_ℝ t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hfd := (hG_diff (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd
  have hγ_cont : Continuous γ := by fun_prop
  have hcont_grad : ContinuousOn (fun t ↦ ⟪gradient G (γ t), x' - x⟫_ℝ) (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun t ↦ gradient G (γ t)) (Set.Icc 0 1) :=
      hlip.continuousOn.comp hγ_cont.continuousOn hγ_mem
    exact h1.inner continuousOn_const
  have hcont_grad_u : ContinuousOn (fun t ↦ ⟪gradient G (γ t), x' - x⟫_ℝ) (Set.uIcc 0 1) := by
    rwa [Set.uIcc_of_le zero_le_one]
  have hftc : ∫ t in (0 : ℝ)..1, ⟪gradient G (γ t), x' - x⟫_ℝ = G x' - G x := by
    have h01 : G (γ 1) - G (γ 0) = ∫ t in (0 : ℝ)..1, ⟪gradient G (γ t), x' - x⟫_ℝ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hcont_grad_u.intervalIntegrable).symm
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ1 : γ 1 = x' := by simp [γ]
    rw [← h01, hγ0, hγ1]
  have hint_const : ∫ t in (0 : ℝ)..1, ⟪gradient G x, x' - x⟫_ℝ = ⟪gradient G x, x' - x⟫_ℝ := by
    simp
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ⟪gradient G (γ t), x' - x⟫_ℝ ≤ ⟪gradient G x, x' - x⟫_ℝ + M * t * ‖x' - x‖ ^ 2 := by
    intro t ht
    have hdiff_inner : ⟪gradient G (γ t), x' - x⟫_ℝ - ⟪gradient G x, x' - x⟫_ℝ =
        ⟪gradient G (γ t) - gradient G x, x' - x⟫_ℝ := by rw [inner_sub_left]
    have hcs : ⟪gradient G (γ t) - gradient G x, x' - x⟫_ℝ ≤
        ‖gradient G (γ t) - gradient G x‖ * ‖x' - x‖ := real_inner_le_norm _ _
    have hlip_t := hG_lip x hx (γ t) (hγ_mem t ht)
    have hγ_sub : ‖γ t - x‖ = t * ‖x' - x‖ := by
      rw [hγ_eq t, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    have hle_prod : ‖gradient G (γ t) - gradient G x‖ * ‖x' - x‖ ≤ M * t * ‖x' - x‖ ^ 2 := by
      calc ‖gradient G (γ t) - gradient G x‖ * ‖x' - x‖
          ≤ (M * ‖γ t - x‖) * ‖x' - x‖ := mul_le_mul_of_nonneg_right hlip_t (norm_nonneg _)
        _ = M * t * ‖x' - x‖ ^ 2 := by rw [hγ_sub]; ring
    linarith
  have hbound_int : IntervalIntegrable
      (fun t : ℝ ↦ ⟪gradient G x, x' - x⟫_ℝ + M * t * ‖x' - x‖ ^ 2) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hint_mono := intervalIntegral.integral_mono_on zero_le_one
    hcont_grad_u.intervalIntegrable hbound_int hbound
  have hrhs : ∫ t in (0 : ℝ)..1, (⟪gradient G x, x' - x⟫_ℝ + M * t * ‖x' - x‖ ^ 2) =
      ⟪gradient G x, x' - x⟫_ℝ + M / 2 * ‖x' - x‖ ^ 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (by
        have hc : Continuous (fun t : ℝ ↦ M * t * ‖x' - x‖ ^ 2) := by fun_prop
        exact hc.intervalIntegrable _ _)]
    have h2 : ∫ t in (0 : ℝ)..1, M * t * ‖x' - x‖ ^ 2 = M / 2 * ‖x' - x‖ ^ 2 := by
      have heq : (fun t : ℝ ↦ M * t * ‖x' - x‖ ^ 2) = fun t ↦ (M * ‖x' - x‖ ^ 2) * t := by
        ext t; ring
      rw [heq, intervalIntegral.integral_const_mul, intervalIntegral_id_zero_one]
      ring
    rw [hint_const, h2]
  rw [hftc, hrhs] at hint_mono
  have hcomm : ⟪gradient G x, x' - x⟫_ℝ = ⟪x' - x, gradient G x⟫_ℝ := real_inner_comm _ _
  linarith

end ParametricGradientHelpers

section ParametricGradient

private lemma hasFDerivAt_integral_of_ball {n m : ℕ} {ρ : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.eball 0 ρ) = 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {r C₀ C₁ : ℝ}
    (hf_meas : ∀ z ∈ Metric.ball 0 r, AEStronglyMeasurable (fun y' ↦ f z y') μ)
    (hf_diff : ∀ y' ∈ Metric.eball 0 ρ, ∀ z ∈ Metric.ball 0 r,
      DifferentiableAt ℝ (fun w ↦ f w y') z)
    (hC₀ : ∀ z ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ, |f z y'| ≤ C₀)
    (hC₁ : ∀ z ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ,
      ‖gradient (fun w ↦ f w y') z‖ ≤ C₁)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 r) :
    HasFDerivAt (fun z ↦ ∫ y', f z y' ∂μ)
      (∫ y', InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradient (fun w ↦ f w y') x) ∂μ) x := by
  have hae_ball : ∀ᵐ y' ∂μ, y' ∈ Metric.eball 0 ρ := ae_mem_eball_of_measure_eq_one hμ
  have hs : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds hx
  have hf_int : Integrable (fun y' ↦ f x y') μ :=
    (integrable_const C₀).mono' (hf_meas x hx)
      (hae_ball.mono fun y' hy' ↦ by simpa only [Real.norm_eq_abs] using hC₀ x hx y' hy')
  have hgrad_meas : AEStronglyMeasurable (fun y' ↦ gradient (fun w ↦ f w y') x) μ :=
    aestronglyMeasurable_gradient_eval hμ hf_meas hf_diff hx
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := f) (F' := fun z y' ↦ L (gradient (fun w ↦ f w y') z))
    (bound := fun _ ↦ C₁) hs
    (Filter.eventually_of_mem hs fun z hz ↦ hf_meas z hz) hf_int
    (L.continuous.comp_aestronglyMeasurable hgrad_meas)
    (hae_ball.mono fun y' hy' z hz ↦ by
      rw [LinearIsometryEquiv.norm_map]; exact hC₁ z hz y' hy')
    (integrable_const C₁)
    (hae_ball.mono fun y' hy' z hz ↦ (hf_diff y' hy' z hz).hasGradientAt.hasFDerivAt)

/-- Differentiation under the integral sign for the expected objective
`F x = ∫ y', f x y' ∂μ` on `Metric.ball 0 r`. -/
theorem integral_hasGradientAt {n m : ℕ} {ρ : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.eball 0 ρ) = 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {r : ℝ}
    (hf_meas : ∀ z ∈ Metric.ball 0 r, AEStronglyMeasurable (fun y' ↦ f z y') μ)
    (hf_diff : ∀ y' ∈ Metric.eball 0 ρ, ∀ z ∈ Metric.ball 0 r,
      DifferentiableAt ℝ (fun w ↦ f w y') z)
    (hf_bdd : ∃ C₀ : ℝ, ∀ z ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ, |f z y'| ≤ C₀)
    (hgrad_bdd : ∃ C₁ : ℝ, ∀ z ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ,
      ‖gradient (fun w ↦ f w y') z‖ ≤ C₁)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 r) :
    HasGradientAt (fun z ↦ ∫ y', f z y' ∂μ) (∫ y', gradient (fun w ↦ f w y') x ∂μ) x := by
  obtain ⟨C₀, hC₀⟩ := hf_bdd
  obtain ⟨C₁, hC₁⟩ := hgrad_bdd
  have hae_ball : ∀ᵐ y' ∂μ, y' ∈ Metric.eball 0 ρ := ae_mem_eball_of_measure_eq_one hμ
  have hgrad_meas : AEStronglyMeasurable (fun y' ↦ gradient (fun w ↦ f w y') x) μ :=
    aestronglyMeasurable_gradient_eval hμ hf_meas hf_diff hx
  have hgrad_int : Integrable (fun y' ↦ gradient (fun w ↦ f w y') x) μ :=
    (integrable_const C₁).mono' hgrad_meas (hae_ball.mono fun y' hy' ↦ hC₁ x hx y' hy')
  have hF' := hasFDerivAt_integral_of_ball hμ hf_meas hf_diff hC₀ hC₁ hx
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
  have hcomm : ∫ y', L (gradient (fun w ↦ f w y') x) ∂μ =
      L (∫ y', gradient (fun w ↦ f w y') x ∂μ) :=
    L.integral_comp_comm hgrad_int
  have hcomm' : ∫ y', InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (gradient (fun w ↦ f w y') x) ∂μ =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∫ y', gradient (fun w ↦ f w y') x ∂μ) := hcomm
  rw [← hcomm']
  exact hF'

/-- Lipschitz continuity of `gradient (fun z ↦ ∫ y', f z y' ∂μ)` on `Metric.ball 0 r` with
constant `M ≥ 0`. -/
theorem integral_gradient_lipschitzOn {n m : ℕ} {ρ : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.eball 0 ρ) = 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {r M : ℝ} (hM : 0 ≤ M)
    (hf_meas : ∀ z ∈ Metric.ball 0 r, AEStronglyMeasurable (fun y' ↦ f z y') μ)
    (hf_diff : ∀ y' ∈ Metric.eball 0 ρ, ∀ z ∈ Metric.ball 0 r,
      DifferentiableAt ℝ (fun w ↦ f w y') z)
    (hf_bdd : ∃ C₀ : ℝ, ∀ z ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ, |f z y'| ≤ C₀)
    (hgrad_bdd : ∃ C₁ : ℝ, ∀ z ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ,
      ‖gradient (fun w ↦ f w y') z‖ ≤ C₁)
    (hlip : ∀ x ∈ Metric.ball 0 r, ∀ x' ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ,
      ‖gradient (fun w ↦ f w y') x - gradient (fun w ↦ f w y') x'‖ ≤ M * ‖x - x'‖) :
    LipschitzOnWith ⟨M, hM⟩ (gradient (fun z ↦ ∫ y', f z y' ∂μ)) (Metric.ball 0 r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx x' hx' ↦ ?_
  have hae_ball : ∀ᵐ y' ∂μ, y' ∈ Metric.eball 0 ρ := ae_mem_eball_of_measure_eq_one hμ
  obtain ⟨C₁, hC₁⟩ := hgrad_bdd
  have hgx := (integral_hasGradientAt hμ hf_meas hf_diff hf_bdd ⟨C₁, hC₁⟩ hx).gradient
  have hgx' := (integral_hasGradientAt hμ hf_meas hf_diff hf_bdd ⟨C₁, hC₁⟩ hx').gradient
  have hint_x : Integrable (fun y' ↦ gradient (fun w ↦ f w y') x) μ :=
    (integrable_const C₁).mono' (aestronglyMeasurable_gradient_eval hμ hf_meas hf_diff hx)
      (hae_ball.mono fun y' hy' ↦ hC₁ x hx y' hy')
  have hint_x' : Integrable (fun y' ↦ gradient (fun w ↦ f w y') x') μ :=
    (integrable_const C₁).mono' (aestronglyMeasurable_gradient_eval hμ hf_meas hf_diff hx')
      (hae_ball.mono fun y' hy' ↦ hC₁ x' hx' y' hy')
  rw [dist_eq_norm, hgx, hgx', ← integral_sub hint_x hint_x']
  have hnorm_int : Integrable (fun y' ↦ ‖gradient (fun w ↦ f w y') x -
      gradient (fun w ↦ f w y') x'‖) μ := (hint_x.sub hint_x').norm
  calc ‖∫ y', (gradient (fun w ↦ f w y') x - gradient (fun w ↦ f w y') x') ∂μ‖
      ≤ ∫ y', ‖gradient (fun w ↦ f w y') x - gradient (fun w ↦ f w y') x'‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _y', M * ‖x - x'‖ ∂μ :=
        integral_mono_ae hnorm_int (integrable_const _)
          (hae_ball.mono fun y' hy' ↦ hlip x hx x' hx' y' hy')
    _ = M * ‖x - x'‖ := by simp

/-- Quadratic upper bound (descent lemma) for `F z = ∫ y', f z y' ∂μ` on `Metric.ball 0 r`:
`F x' ≤ F x + ⟪x' - x, ∇ F x⟫ + (M / 2) * ‖x' - x‖^2` for all `x, x' ∈ Metric.ball 0 r`. -/
theorem integral_quadratic_upper_bound {n m : ℕ} {ρ : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.eball 0 ρ) = 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {r M : ℝ} (hM : 0 ≤ M)
    (hf_meas : ∀ z ∈ Metric.ball 0 r, AEStronglyMeasurable (fun y' ↦ f z y') μ)
    (hf_diff : ∀ y' ∈ Metric.eball 0 ρ, ∀ z ∈ Metric.ball 0 r,
      DifferentiableAt ℝ (fun w ↦ f w y') z)
    (hf_bdd : ∃ C₀ : ℝ, ∀ z ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ, |f z y'| ≤ C₀)
    (hgrad_bdd : ∃ C₁ : ℝ, ∀ z ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ,
      ‖gradient (fun w ↦ f w y') z‖ ≤ C₁)
    (hlip : ∀ x ∈ Metric.ball 0 r, ∀ x' ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ,
      ‖gradient (fun w ↦ f w y') x - gradient (fun w ↦ f w y') x'‖ ≤ M * ‖x - x'‖)
    {x x' : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 r) (hx' : x' ∈ Metric.ball 0 r) :
    (∫ y', f x' y' ∂μ) ≤
      (∫ y', f x y' ∂μ) + ⟪x' - x, gradient (fun z ↦ ∫ y', f z y' ∂μ) x⟫_ℝ +
        M / 2 * ‖x' - x‖ ^ 2 := by
  have hlipOn := integral_gradient_lipschitzOn hμ hM hf_meas hf_diff hf_bdd hgrad_bdd hlip
  have hdiff : ∀ z ∈ Metric.ball 0 r,
      HasGradientAt (fun w ↦ ∫ y', f w y' ∂μ) (gradient (fun w ↦ ∫ y', f w y' ∂μ) z) z :=
    fun z hz ↦
      (integral_hasGradientAt hμ hf_meas hf_diff hf_bdd hgrad_bdd hz).differentiableAt.hasGradientAt
  refine descent_lemma_of_lipschitzOn (convex_ball 0 r) hdiff hM hlipOn
    (fun z hz z' hz' ↦ ?_) hx hx'
  have hdist := hlipOn.dist_le_mul z' hz' z hz
  rw [dist_eq_norm, dist_eq_norm] at hdist
  exact hdist

end ParametricGradient

end Papers.arxiv_2104_00539
