module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Anatoly Alikhanov, Yalchin
   Efendiev, Wing Tat Leung, "Partially Explicit Time Discretization for Nonlinear Time
   Fractional Diffusion Equations", arXiv:2110.13248, https://arxiv.org/abs/2110.13248, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106440. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2110_13248.ReactionPotentials

import Mathlib.Analysis.Calculus.FDeriv.Extend
import TauCeti.Analysis.Calculus.Bilinear

/-!
# Second-Order Nemytskii Regularity and Concrete Reaction Laws

This module proves $C^2$ Fréchet regularity of pullback Nemytskii reaction potentials along
$L^\infty$-bounded linear embeddings `ι : V →L[ℝ] Lp ℝ 2 μ` and instantiates the concrete
quadratic, regularized Langmuir isotherm, and regularized cubic bistable reaction laws and
locally supported step-jump source terms (`arXiv:2110.13248v1`).

## Main declarations

- `quadraticDensity`, `contDiff_nemytskiiPotential_quadraticDensity`: quadratic reaction density
  and global $C^2$ regularity on $L^2(\mu)$.
- `contDiff_nemytskiiPotential_of_ae_abs_le`: $C^2$ Fréchet regularity and exact first/second
  variations for pullback Nemytskii potentials on $L^\infty$-embedded spaces.
- `langmuirDensity`, `instIsBoundedHessianDensity_langmuirDensity`,
  `lipschitzWith_iteratedDeriv_two_langmuirDensity`: regularized Langmuir reaction density
  matching $g(u) = -(-10 u / (u + 2) + g_0)$ for $u \ge 0$.
- `cubicReactionDensity`, `isBoundedHessianDensity_cubicReactionDensity`,
  `exists_lipschitzWith_iteratedDeriv_two_cubicReactionDensity`: regularized cubic bistable
  reaction density matching $g(u) = -(10 u(u^2 - 1) + g_0)$ on $[-R, R]$.
- `indicatorSourceLp`, `norm_sq_indicatorSourceLp`: locally supported step-jump source in
  $L^2(\mu)$.

## Source correspondence

- Section 4 (`paper1.tex`, lines 538–548, 683–703, 887–890,
  978–983): cubic reaction term $g(u) = -(10 u(u^2 - 1) + g_0)$, Langmuir reaction term
  $g(u) = -(-10 u / (u + 2) + g_0)$, and singular step-jump vs smooth source terms $g_0$.

-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

section SecondOrderRegularity

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Quadratic scalar reaction density `s ↦ (β / 2) * s ^ 2 + c₁ * s + c₀`. -/
def quadraticDensity (β c₁ c₀ s : ℝ) : ℝ :=
  (β / 2) * s ^ 2 + c₁ * s + c₀

@[simp, grind =]
theorem quadraticDensity_apply (β c₁ c₀ s : ℝ) :
    quadraticDensity β c₁ c₀ s = (β / 2) * s ^ 2 + c₁ * s + c₀ := by
  rw [quadraticDensity]

lemma contDiff_quadraticDensity (β c₁ c₀ : ℝ) : ContDiff ℝ 2 (quadraticDensity β c₁ c₀) := by
  change ContDiff ℝ 2 fun s : ℝ ↦ (β / 2) * s ^ 2 + c₁ * s + c₀
  fun_prop

lemma deriv_quadraticDensity (β c₁ c₀ s : ℝ) :
    deriv (quadraticDensity β c₁ c₀) s = β * s + c₁ := by
  have hd : HasDerivAt (fun t : ℝ ↦ (β / 2) * t ^ 2 + c₁ * t + c₀) (β * s + c₁) s := by
    have h1 := ((hasDerivAt_pow 2 s).const_mul (β / 2)).add ((hasDerivAt_id s).const_mul c₁)
    exact (h1.add_const c₀).congr_deriv (by simp; ring)
  exact hd.deriv

lemma iteratedDeriv_two_quadraticDensity (β c₁ c₀ s : ℝ) :
    iteratedDeriv 2 (quadraticDensity β c₁ c₀) s = β := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (quadraticDensity β c₁ c₀) = fun t ↦ β * t + c₁ :=
    funext (deriv_quadraticDensity β c₁ c₀)
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ β * t + c₁) β s := by
    simpa using ((hasDerivAt_id s).const_mul β).add_const c₁
  exact hd.deriv

instance instIsBoundedHessianDensity_quadraticDensity (β c₁ c₀ : ℝ) :
    IsBoundedHessianDensity (quadraticDensity β c₁ c₀) (|β| + 1) (|β| + 1) where
  contDiff := contDiff_quadraticDensity β c₁ c₀
  b_low_pos := by positivity
  B_pos := by positivity
  iteratedDeriv_two_lower s := by
    rw [iteratedDeriv_two_quadraticDensity]
    linarith [neg_abs_le β]
  iteratedDeriv_two_upper s := by
    rw [iteratedDeriv_two_quadraticDensity]
    linarith [le_refl |β|]

/-- For a quadratic reaction density `quadraticDensity β c₁ c₀`, `nemytskiiPotential` is `C^2`
(in fact smooth) on all of `L^2(\mu)`. -/
theorem contDiff_nemytskiiPotential_quadraticDensity (β c₁ c₀ : ℝ) (g₀ : Lp ℝ 2 μ) :
    ContDiff ℝ 2 (nemytskiiPotential μ (quadraticDensity β c₁ c₀) g₀) := by
  have hquad : nemytskiiPotential μ (quadraticDensity β c₁ c₀) g₀ = fun u : Lp ℝ 2 μ ↦
      (β / 2) * ⟪u, u⟫_ℝ + ⟪c₁ • Lp.const 2 μ (1 : ℝ) - g₀, u⟫_ℝ + c₀ * μ.real univ := by
    ext u
    rw [nemytskiiPotential_def]
    have h1 : Integrable (fun x : X ↦ (β / 2) * (u x) ^ 2) μ :=
      (Lp.memLp u).integrable_sq.const_mul (β / 2)
    have h2 : Integrable (fun x : X ↦ (c₁ - g₀ x) * u x) μ :=
      ((memLp_const c₁).sub (Lp.memLp g₀)).integrable_mul (Lp.memLp u)
    have h3 : Integrable (fun _ : X ↦ c₀) μ := integrable_const c₀
    have heq : (fun x : X ↦ quadraticDensity β c₁ c₀ (u x) - g₀ x * u x) =
        fun x : X ↦ ((β / 2) * (u x) ^ 2 + (c₁ - g₀ x) * u x) + c₀ := by
      ext x
      rw [quadraticDensity_apply]
      ring
    have hadd12 : ∫ x : X, ((β / 2) * (u x) ^ 2 + (c₁ - g₀ x) * u x) ∂μ =
        ∫ x : X, (β / 2) * (u x) ^ 2 ∂μ + ∫ x : X, (c₁ - g₀ x) * u x ∂μ :=
      integral_add h1 h2
    have hadd3 : ∫ x : X, ((β / 2) * (u x) ^ 2 + (c₁ - g₀ x) * u x) + c₀ ∂μ =
        ∫ x : X, ((β / 2) * (u x) ^ 2 + (c₁ - g₀ x) * u x) ∂μ + ∫ _ : X, c₀ ∂μ :=
      integral_add (h1.add h2) h3
    rw [heq, hadd3, hadd12, integral_const, smul_eq_mul, mul_comm (μ.real univ) c₀]
    have hinner1 : ∫ x : X, (β / 2) * (u x) ^ 2 ∂μ = (β / 2) * ⟪u, u⟫_ℝ := by
      rw [integral_const_mul, L2.inner_def]
      congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, sq]
    have hinner2 : ∫ x : X, (c₁ - g₀ x) * u x ∂μ =
        ⟪c₁ • Lp.const 2 μ (1 : ℝ) - g₀, u⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (c₁ • Lp.const 2 μ (1 : ℝ)) g₀,
        Lp.coeFn_smul c₁ (Lp.const 2 μ (1 : ℝ)), Lp.coeFn_const (p := 2) (μ := μ) (1 : ℝ)]
        with x hsub hsm hc
      rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hsm, Pi.smul_apply, hc]
      simp [Function.const_apply, mul_comm]
    rw [hinner1, hinner2]
  rw [hquad]
  have hinner_cd : ContDiff ℝ 2 (fun u : Lp ℝ 2 μ ↦ ⟪u, u⟫_ℝ) :=
    (innerSL ℝ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ).contDiff_apply_self
  have hlin_cd : ContDiff ℝ 2 (fun u : Lp ℝ 2 μ ↦ ⟪c₁ • Lp.const 2 μ (1 : ℝ) - g₀, u⟫_ℝ) :=
    (innerSL ℝ (c₁ • Lp.const 2 μ (1 : ℝ) - g₀)).contDiff
  exact ((contDiff_const.mul hinner_cd).add hlin_cd).add contDiff_const

/-- For any bounded-Hessian density `Ψ` whose second derivative is `L`-Lipschitz, and any
bounded linear embedding `ι : V →L[ℝ] Lp ℝ 2 μ` satisfying an `L^\infty` bound
`∀ v, ∀ᵐ x ∂μ, |(ι v) x| ≤ M * ‖v‖`, the pullback potential `u ↦ nemytskiiPotential μ Ψ g₀ (ι u)`
is `C^2` on `V`, with first Fréchet derivative `ι.gelfandDual (nemytskiiReaction μ Ψ g₀ (ι u))`
and second Fréchet derivative `(w, v) ↦ nemytskiiHessian μ Ψ (ι u) (ι w) (ι v)`. -/
theorem contDiff_nemytskiiPotential_of_ae_abs_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ψ : ℝ → ℝ} (b_low B : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    {L : ℝ≥0} (hL : LipschitzWith L (iteratedDeriv 2 Ψ))
    (ι : V →L[ℝ] Lp ℝ 2 μ)
    (hι_inf : ∃ M : ℝ, 0 ≤ M ∧ ∀ v : V, ∀ᵐ x ∂μ, |(ι v) x| ≤ M * ‖v‖)
    (g₀ : Lp ℝ 2 μ) :
    ContDiff ℝ 2 (fun u : V ↦ nemytskiiPotential μ Ψ g₀ (ι u)) ∧
      (∀ u : V, HasFDerivAt (fun v : V ↦ nemytskiiPotential μ Ψ g₀ (ι v))
        (ι.gelfandDual (nemytskiiReaction μ Ψ g₀ (ι u))) u) ∧
      (∀ u : V, HasFDerivAt
        (fun v : V ↦ ι.gelfandDual (nemytskiiReaction μ Ψ g₀ (ι v)))
        ((nemytskiiHessian μ Ψ (ι u)).bilinearComp ι ι) u) := by
  obtain ⟨M, hM0, hM⟩ := hι_inf
  have h1 : ∀ u : V, HasFDerivAt (fun v : V ↦ nemytskiiPotential μ Ψ g₀ (ι v))
      (ι.gelfandDual (nemytskiiReaction μ Ψ g₀ (ι u))) u := by
    intro u
    have hcomp := (hasFDerivAt_nemytskiiPotential μ (Ψ := Ψ) b_low B g₀ (ι u)).comp u
      ι.hasFDerivAt
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply,
      ContinuousLinearMap.id_apply]
  have hdiff_deriv_pt : ∀ s h : ℝ,
      |deriv Ψ (s + h) - deriv Ψ s - iteratedDeriv 2 Ψ s * h| ≤
        (L : ℝ) * |h| ^ 2 := fun s h ↦ by
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    have hmv : ∀ t ∈ uIcc s (s + h),
        ‖deriv (deriv Ψ) t - iteratedDeriv 2 Ψ s‖ ≤ (L : ℝ) * |h| := fun t ht ↦ by
      rw [Real.norm_eq_abs, show deriv (deriv Ψ) t = iteratedDeriv 2 Ψ t by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
      have hlip := hL.dist_le_mul t s
      rw [Real.dist_eq, Real.dist_eq] at hlip
      have hts : |t - s| ≤ |h| := by
        rcases le_total 0 h with hh0 | hh0
        · rw [uIcc_of_le (by linarith)] at ht
          rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg hh0]
          linarith [ht.2]
        · rw [uIcc_of_ge (by linarith)] at ht
          rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos hh0]
          linarith [ht.1]
      exact hlip.trans (mul_le_mul_of_nonneg_left hts L.coe_nonneg)
    let φ : ℝ → ℝ := fun t ↦ deriv Ψ t - iteratedDeriv 2 Ψ s * t
    have hφ_diff : ∀ t ∈ uIcc s (s + h), HasDerivWithinAt φ
        (deriv (deriv Ψ) t - iteratedDeriv 2 Ψ s) (uIcc s (s + h)) t := fun t _ ↦ by
      have hd1 : HasDerivAt (deriv Ψ) (deriv (deriv Ψ) t) t :=
        (IsBoundedHessianDensity.differentiable_deriv (Ψ := Ψ) (b_low := b_low)
          (B := B) t).hasDerivAt
      have hd2 : HasDerivAt (fun x : ℝ ↦ iteratedDeriv 2 Ψ s * x) (iteratedDeriv 2 Ψ s) t := by
        simpa using (hasDerivAt_id t).const_mul (iteratedDeriv 2 Ψ s)
      exact (hd1.sub hd2).hasDerivWithinAt
    have hmv_bound := (convex_uIcc s (s + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := fun t ↦ deriv (deriv Ψ) t - iteratedDeriv 2 Ψ s)
      hφ_diff hmv left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv_bound
    have hφ_sub : φ (s + h) - φ s = deriv Ψ (s + h) - deriv Ψ s - iteratedDeriv 2 Ψ s * h := by
      dsimp only [φ]
      ring
    rw [hφ_sub, add_sub_cancel_left] at hmv_bound
    simpa [sq, mul_assoc] using hmv_bound
  have hdiff_hess_bound : ∀ u₀ u w v : V,
      |((nemytskiiHessian μ Ψ (ι u)).bilinearComp ι ι -
          (nemytskiiHessian μ Ψ (ι u₀)).bilinearComp ι ι) w v| ≤
        ((L : ℝ) * M * ‖ι‖ ^ 2) * ‖u - u₀‖ * ‖w‖ * ‖v‖ := by
    intro u₀ u w v
    rw [sub_apply, sub_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.bilinearComp_apply, nemytskiiHessian_apply μ b_low B,
      nemytskiiHessian_apply μ b_low B]
    have hint_iter : ∀ u' w' v' : V,
        Integrable (fun x ↦ iteratedDeriv 2 Ψ ((ι u' : Lp ℝ 2 μ) x) *
          (ι w') x * (ι v') x) μ := fun u' w' v' ↦
      integrable_weighted_mul μ
        ((IsBoundedHessianDensity.continuous_iteratedDeriv_two (Ψ := Ψ) (b_low := b_low)
          (B := B)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable (ι u')))
        (fun x ↦ IsBoundedHessianDensity.iteratedDeriv_two_upper (Ψ := Ψ) (b_low := b_low)
          (B := B) _)
        (ι w') (ι v')
    rw [← integral_sub (hint_iter u w v) (hint_iter u₀ w v)]
    have hdom_d : Integrable (fun x ↦ ((L : ℝ) * (M * ‖u - u₀‖)) * (|(ι w) x| * |(ι v) x|)) μ :=
      integrable_mul_abs_mul μ ((L : ℝ) * (M * ‖u - u₀‖)) (ι w) (ι v)
    have hnorm_int : |∫ x, (iteratedDeriv 2 Ψ ((ι u : Lp ℝ 2 μ) x) * (ι w) x * (ι v) x -
        iteratedDeriv 2 Ψ ((ι u₀ : Lp ℝ 2 μ) x) * (ι w) x * (ι v) x) ∂μ| ≤
        ∫ x, ((L : ℝ) * (M * ‖u - u₀‖)) * (|(ι w) x| * |(ι v) x|) ∂μ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hdom_d ?_
      filter_upwards [map_sub ι u u₀ ▸ Lp.coeFn_sub (ι u) (ι u₀), hM (u - u₀)] with x hsub hMx
      rw [Real.norm_eq_abs]
      have hfac : iteratedDeriv 2 Ψ ((ι u : Lp ℝ 2 μ) x) * (ι w) x * (ι v) x -
          iteratedDeriv 2 Ψ ((ι u₀ : Lp ℝ 2 μ) x) * (ι w) x * (ι v) x =
          (iteratedDeriv 2 Ψ ((ι u : Lp ℝ 2 μ) x) - iteratedDeriv 2 Ψ ((ι u₀ : Lp ℝ 2 μ) x)) *
            ((ι w) x * (ι v) x) := by ring
      rw [hfac, abs_mul, abs_mul]
      have hlip := hL.dist_le_mul ((ι u : Lp ℝ 2 μ) x) ((ι u₀ : Lp ℝ 2 μ) x)
      rw [Real.dist_eq, Real.dist_eq] at hlip
      have hsub_pt : |(ι u : Lp ℝ 2 μ) x - (ι u₀ : Lp ℝ 2 μ) x| =
          |(ι (u - u₀) : Lp ℝ 2 μ) x| := by
        rw [hsub, Pi.sub_apply]
      rw [hsub_pt] at hlip
      have hlip2 : |iteratedDeriv 2 Ψ ((ι u : Lp ℝ 2 μ) x) -
          iteratedDeriv 2 Ψ ((ι u₀ : Lp ℝ 2 μ) x)| ≤ (L : ℝ) * (M * ‖u - u₀‖) :=
        hlip.trans (mul_le_mul_of_nonneg_left hMx L.coe_nonneg)
      exact mul_le_mul_of_nonneg_right hlip2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hcs := integral_abs_mul_abs_le μ (ι w) (ι v)
    calc |∫ x, (iteratedDeriv 2 Ψ ((ι u : Lp ℝ 2 μ) x) * (ι w) x * (ι v) x -
          iteratedDeriv 2 Ψ ((ι u₀ : Lp ℝ 2 μ) x) * (ι w) x * (ι v) x) ∂μ|
        ≤ ∫ x, ((L : ℝ) * (M * ‖u - u₀‖)) * (|(ι w) x| * |(ι v) x|) ∂μ := hnorm_int
      _ = ((L : ℝ) * (M * ‖u - u₀‖)) * ∫ x, |(ι w) x| * |(ι v) x| ∂μ := integral_const_mul _ _
      _ ≤ ((L : ℝ) * (M * ‖u - u₀‖)) * (‖ι w‖ * ‖ι v‖) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ ((L : ℝ) * (M * ‖u - u₀‖)) * ((‖ι‖ * ‖w‖) * (‖ι‖ * ‖v‖)) := by
          gcongr
          · exact ι.le_opNorm w
          · exact ι.le_opNorm v
      _ = ((L : ℝ) * M * ‖ι‖ ^ 2) * ‖u - u₀‖ * ‖w‖ * ‖v‖ := by ring
  have h2 : ∀ u : V, HasFDerivAt
      (fun v : V ↦ ι.gelfandDual (nemytskiiReaction μ Ψ g₀ (ι v)))
      ((nemytskiiHessian μ Ψ (ι u)).bilinearComp ι ι) u := by
    intro u
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    set C : ℝ := (L : ℝ) * M * ‖ι‖ ^ 2 + 1
    have hC : 0 < C := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : V) (div_pos hε hC)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg hε.le (norm_nonneg h))]
    intro w
    rw [sub_apply, sub_apply,
      ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.gelfandDual_apply,
      ContinuousLinearMap.gelfandDual_apply, inner_nemytskiiReaction μ (Ψ := Ψ) b_low B,
      inner_nemytskiiReaction μ (Ψ := Ψ) b_low B, nemytskiiHessian_apply μ b_low B]
    have hint1 : Integrable (fun x ↦ (deriv Ψ ((ι (u + h) : Lp ℝ 2 μ) x) - g₀ x) * (ι w) x) μ :=
      ((memLp_deriv_comp μ b_low B (ι (u + h))).sub (Lp.memLp g₀)).integrable_mul
        (Lp.memLp (ι w))
    have hint2 : Integrable (fun x ↦ (deriv Ψ ((ι u : Lp ℝ 2 μ) x) - g₀ x) * (ι w) x) μ :=
      ((memLp_deriv_comp μ b_low B (ι u)).sub (Lp.memLp g₀)).integrable_mul (Lp.memLp (ι w))
    have hint12 : Integrable (fun x ↦
        (deriv Ψ ((ι (u + h) : Lp ℝ 2 μ) x) - g₀ x) * (ι w) x -
        (deriv Ψ ((ι u : Lp ℝ 2 μ) x) - g₀ x) * (ι w) x) μ :=
      hint1.sub hint2
    have hint3 : Integrable (fun x ↦ iteratedDeriv 2 Ψ ((ι u : Lp ℝ 2 μ) x) *
        (ι h) x * (ι w) x) μ :=
      integrable_weighted_mul μ
        ((IsBoundedHessianDensity.continuous_iteratedDeriv_two (Ψ := Ψ) (b_low := b_low)
          (B := B)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable (ι u)))
        (fun x ↦ IsBoundedHessianDensity.iteratedDeriv_two_upper (Ψ := Ψ) (b_low := b_low)
          (B := B) _)
        (ι h) (ι w)
    rw [← integral_sub hint1 hint2, ← integral_sub hint12 hint3]
    have hdom_rem : Integrable (fun x ↦ ((L : ℝ) * (M * ‖h‖)) * (|(ι h) x| * |(ι w) x|)) μ :=
      integrable_mul_abs_mul μ ((L : ℝ) * (M * ‖h‖)) (ι h) (ι w)
    have hnorm_int : ‖∫ x, ((deriv Ψ ((ι (u + h) : Lp ℝ 2 μ) x) - g₀ x) * (ι w) x -
        (deriv Ψ ((ι u : Lp ℝ 2 μ) x) - g₀ x) * (ι w) x -
        iteratedDeriv 2 Ψ ((ι u : Lp ℝ 2 μ) x) * (ι h) x * (ι w) x) ∂μ‖ ≤
        ∫ x, ((L : ℝ) * (M * ‖h‖)) * (|(ι h) x| * |(ι w) x|) ∂μ := by
      refine norm_integral_le_of_norm_le hdom_rem ?_
      filter_upwards [map_add ι u h ▸ Lp.coeFn_add (ι u) (ι h), hM h] with x hadd hMx
      rw [Real.norm_eq_abs, hadd, Pi.add_apply]
      have hfac : (deriv Ψ ((ι u : Lp ℝ 2 μ) x + (ι h) x) - g₀ x) * (ι w) x -
          (deriv Ψ ((ι u : Lp ℝ 2 μ) x) - g₀ x) * (ι w) x -
          iteratedDeriv 2 Ψ ((ι u : Lp ℝ 2 μ) x) * (ι h) x * (ι w) x =
          (deriv Ψ ((ι u : Lp ℝ 2 μ) x + (ι h) x) - deriv Ψ ((ι u : Lp ℝ 2 μ) x) -
            iteratedDeriv 2 Ψ ((ι u : Lp ℝ 2 μ) x) * (ι h) x) * (ι w) x := by ring
      rw [hfac, abs_mul]
      have hpt := hdiff_deriv_pt ((ι u : Lp ℝ 2 μ) x) ((ι h) x)
      have hsq : |(ι h) x| ^ 2 ≤ (M * ‖h‖) * |(ι h) x| := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hMx (abs_nonneg _)
      calc |deriv Ψ ((ι u : Lp ℝ 2 μ) x + (ι h) x) - deriv Ψ ((ι u : Lp ℝ 2 μ) x) -
              iteratedDeriv 2 Ψ ((ι u : Lp ℝ 2 μ) x) * (ι h) x| * |(ι w) x|
          ≤ ((L : ℝ) * |(ι h) x| ^ 2) * |(ι w) x| :=
            mul_le_mul_of_nonneg_right hpt (abs_nonneg _)
        _ ≤ ((L : ℝ) * ((M * ‖h‖) * |(ι h) x|)) * |(ι w) x| := by
            gcongr
        _ = ((L : ℝ) * (M * ‖h‖)) * (|(ι h) x| * |(ι w) x|) := by ring
    have hcs := integral_abs_mul_abs_le μ (ι h) (ι w)
    calc ‖∫ x, ((deriv Ψ ((ι (u + h) : Lp ℝ 2 μ) x) - g₀ x) * (ι w) x -
          (deriv Ψ ((ι u : Lp ℝ 2 μ) x) - g₀ x) * (ι w) x -
          iteratedDeriv 2 Ψ ((ι u : Lp ℝ 2 μ) x) * (ι h) x * (ι w) x) ∂μ‖
        ≤ ∫ x, ((L : ℝ) * (M * ‖h‖)) * (|(ι h) x| * |(ι w) x|) ∂μ := hnorm_int
      _ = ((L : ℝ) * (M * ‖h‖)) * ∫ x, |(ι h) x| * |(ι w) x| ∂μ := integral_const_mul _ _
      _ ≤ ((L : ℝ) * (M * ‖h‖)) * (‖ι h‖ * ‖ι w‖) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ ((L : ℝ) * (M * ‖h‖)) * ((‖ι‖ * ‖h‖) * (‖ι‖ * ‖w‖)) := by
          gcongr
          · exact ι.le_opNorm h
          · exact ι.le_opNorm w
      _ = ((L : ℝ) * M * ‖ι‖ ^ 2 * ‖h‖) * ‖h‖ * ‖w‖ := by ring
      _ ≤ (C * ‖h‖) * ‖h‖ * ‖w‖ := by
          have hCge : (L : ℝ) * M * ‖ι‖ ^ 2 ≤ C := by dsimp only [C]; linarith
          gcongr
      _ ≤ ε * ‖h‖ * ‖w‖ := by
          have hhC : C * ‖h‖ ≤ ε := by nlinarith [(lt_div_iff₀ hC).mp hh]
          gcongr
  have hhess_cont : Continuous (fun u : V ↦ (nemytskiiHessian μ Ψ (ι u)).bilinearComp ι ι) := by
    let L1 : ℝ≥0 := ⟨(L : ℝ) * M * ‖ι‖ ^ 2, by positivity⟩
    have hlip : LipschitzWith L1
        (fun u : V ↦ (nemytskiiHessian μ Ψ (ι u)).bilinearComp ι ι) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro u u₀
      rw [dist_eq_norm, dist_eq_norm]
      rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
      intro w
      rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
      intro v
      have hL1 : (L1 : ℝ) = (L : ℝ) * M * ‖ι‖ ^ 2 := rfl
      rw [hL1, Real.norm_eq_abs]
      exact hdiff_hess_bound u₀ u w v
    exact hlip.continuous
  refine ⟨?_, h1, h2⟩
  rw [show (2 : ℕ∞ω) = ((1 : ℕ) : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_hasFDerivAt]
  refine ⟨fun u ↦ ι.gelfandDual (nemytskiiReaction μ Ψ g₀ (ι u)), ?_, h1⟩
  rw [show ((1 : ℕ) : ℕ∞ω) = ((0 : ℕ) : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_hasFDerivAt]
  exact ⟨fun u ↦ (nemytskiiHessian μ Ψ (ι u)).bilinearComp ι ι,
    by simpa [contDiff_zero] using hhess_cont, h2⟩

end SecondOrderRegularity

/-! ### Concrete Reaction Densities & Step-Jump Sources (Section 4) -/

section ConcreteLaws

/-- Regularized Langmuir isotherm reaction density (`paper1.tex` lines 545, 888, 933),
matching `g(u) = 10 u / (u + 2) - g₀` for `u ≥ 0` and quadratically extended for `u < 0`. -/
def langmuirDensity (s : ℝ) : ℝ :=
  if 0 ≤ s then 10 * s - 20 * Real.log (s + 2) else -20 * Real.log 2 + (5 / 2) * s ^ 2

lemma langmuirDensity_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    langmuirDensity s = 10 * s - 20 * Real.log (s + 2) := by
  rw [langmuirDensity]; split_ifs; rfl

lemma langmuirDensity_of_neg {s : ℝ} (hs : s < 0) :
    langmuirDensity s = -20 * Real.log 2 + (5 / 2) * s ^ 2 := by
  rw [langmuirDensity]; split_ifs with h
  · exact (hs.not_ge h).elim
  · rfl

private def langmuirDeriv (s : ℝ) : ℝ :=
  if 0 ≤ s then 10 * s / (s + 2) else 5 * s

private def langmuirSecondDeriv (s : ℝ) : ℝ :=
  if 0 ≤ s then 20 / (s + 2) ^ 2 else 5

private lemma hasDerivAt_paste_point {f f' g g' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x, a ≤ x → HasDerivWithinAt f (f' x) (Ici a) x)
    (hg : ∀ x, x < a → HasDerivAt g (g' x) x)
    (hg_deriv : HasDerivWithinAt g (g' a) (Iic a) a)
    (ha_val : g a = f a) (ha_deriv : g' a = f' a) (x : ℝ) :
    HasDerivAt (fun t ↦ if a ≤ t then f t else g t) (if a ≤ x then f' x else g' x) x := by
  set F : ℝ → ℝ := fun t ↦ if a ≤ t then f t else g t
  have hR : EqOn F f (Ici a) := fun t ht ↦ by
    dsimp [F]; split_ifs with h
    · rfl
    · exact (h ht).elim
  have hL : EqOn F g (Iic a) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [F, ha_val]
    · dsimp [F]; split_ifs with h
      · exact (hlt.not_ge h).elim
      · rfl
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · split_ifs with h
    · exact (hlt.not_ge h).elim
    · exact (hg x hlt).congr_of_eventuallyEq (eventuallyEq_of_mem (Iic_mem_nhds hlt) hL)
  · split_ifs with h
    · have hleft : HasDerivWithinAt F (f' x) (Iic x) x := by
        rw [← ha_deriv]
        exact hg_deriv.congr_of_mem hL self_mem_Iic
      have hright : HasDerivWithinAt F (f' x) (Ici x) x :=
        (hf x le_rfl).congr_of_mem hR self_mem_Ici
      have hu := hleft.union hright
      rw [Iic_union_Ici] at hu
      exact hu.hasDerivAt univ_mem
    · exact (h le_rfl).elim
  · split_ifs with h
    · exact ((hf x hgt.le).congr_of_mem hR hgt.le).hasDerivAt (Ici_mem_nhds hgt)
    · exact (h hgt.le).elim

private lemma hasDerivAt_langmuirDensity (s : ℝ) :
    HasDerivAt langmuirDensity (langmuirDeriv s) s := by
  have h0 : langmuirDensity = fun t ↦ if 0 ≤ t then 10 * t - 20 * Real.log (t + 2)
      else -20 * Real.log 2 + (5 / 2) * t ^ 2 := rfl
  have h1 : langmuirDeriv = fun t ↦ if 0 ≤ t then 10 * t / (t + 2) else 5 * t := rfl
  rw [h0, h1]
  refine hasDerivAt_paste_point
    (f := fun t ↦ 10 * t - 20 * Real.log (t + 2)) (f' := fun t ↦ 10 * t / (t + 2))
    (g := fun t ↦ -20 * Real.log 2 + (5 / 2) * t ^ 2) (g' := fun t ↦ 5 * t)
    (fun x hx ↦ ?_) (fun x _ ↦ ?_) ?_ (by simp) (by simp) s
  · have hne : x + 2 ≠ 0 := by linarith
    have hd : HasDerivAt (fun t : ℝ ↦ 10 * t - 20 * Real.log (t + 2))
        (10 * x / (x + 2)) x := by
      have hadd : HasDerivAt (fun t : ℝ ↦ t + 2) 1 x := by
        simpa using (hasDerivAt_id x).add_const 2
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t + 2)) ((x + 2)⁻¹ * 1) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log hne).comp x hadd
      have hsub := ((hasDerivAt_id x).const_mul 10).sub (hlog.const_mul 20)
      refine hsub.congr_deriv ?_
      field_simp [hne]
      ring
    exact hd.hasDerivWithinAt
  · have hd : HasDerivAt (fun t : ℝ ↦ -20 * Real.log 2 + (5 / 2) * t ^ 2) (5 * x) x := by
      have hp := ((hasDerivAt_pow 2 x).const_mul (5 / 2)).const_add (-20 * Real.log 2)
      refine hp.congr_deriv ?_
      ring
    exact hd
  · have hd : HasDerivAt (fun t : ℝ ↦ -20 * Real.log 2 + (5 / 2) * t ^ 2) (5 * 0) 0 := by
      have hp := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (5 / 2)).const_add (-20 * Real.log 2)
      refine hp.congr_deriv ?_
      ring
    exact hd.hasDerivWithinAt

private lemma hasDerivAt_langmuirDeriv (s : ℝ) :
    HasDerivAt langmuirDeriv (langmuirSecondDeriv s) s := by
  have h0 : langmuirDeriv = fun t ↦ if 0 ≤ t then 10 * t / (t + 2) else 5 * t := rfl
  have h1 : langmuirSecondDeriv = fun t ↦ if 0 ≤ t then 20 / (t + 2) ^ 2 else 5 := rfl
  rw [h0, h1]
  refine hasDerivAt_paste_point
    (f := fun t ↦ 10 * t / (t + 2)) (f' := fun t ↦ 20 / (t + 2) ^ 2)
    (g := fun t ↦ 5 * t) (g' := fun _ ↦ 5)
    (fun x hx ↦ ?_) (fun x _ ↦ ?_) ?_ (by simp) (by norm_num) s
  · have hne : x + 2 ≠ 0 := by linarith
    have hd : HasDerivAt (fun t : ℝ ↦ 10 * t / (t + 2)) (20 / (x + 2) ^ 2) x := by
      have hnum : HasDerivAt (fun t : ℝ ↦ 10 * t) 10 x := by
        simpa using (hasDerivAt_id x).const_mul 10
      have hden : HasDerivAt (fun t : ℝ ↦ t + 2) 1 x := by
        simpa using (hasDerivAt_id x).add_const 2
      refine (hnum.div hden hne).congr_deriv ?_
      field_simp [hne]
      ring
    exact hd.hasDerivWithinAt
  · simpa using (hasDerivAt_id x).const_mul 5
  · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 5).hasDerivWithinAt

private lemma continuous_langmuirSecondDeriv : Continuous langmuirSecondDeriv := by
  have hcont_pos : ContinuousOn (fun t : ℝ ↦ 20 / (t + 2) ^ 2) (Ici 0) := by
    refine continuousOn_const.div (by fun_prop) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht
    positivity
  have hcont_neg : ContinuousOn (fun _ : ℝ ↦ (5 : ℝ)) (Iic 0) := continuousOn_const
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hev : langmuirSecondDeriv =ᶠ[𝓝 x] fun _ ↦ (5 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      dsimp [langmuirSecondDeriv]; split_ifs with h
      · exact (ht.not_ge h).elim
      · rfl
    exact continuousAt_const.congr hev.symm
  · have hR : ContinuousWithinAt langmuirSecondDeriv (Ici 0) 0 :=
      (hcont_pos 0 self_mem_Ici).congr (fun t ht ↦ by
        dsimp [langmuirSecondDeriv]; split_ifs with h
        · rfl
        · exact (h ht).elim) (by simp [langmuirSecondDeriv])
    have hL : ContinuousWithinAt langmuirSecondDeriv (Iic 0) 0 :=
      (hcont_neg 0 self_mem_Iic).congr (fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | hlt
        · simp [langmuirSecondDeriv]; norm_num
        · dsimp [langmuirSecondDeriv]; split_ifs with h
          · exact (hlt.not_ge h).elim
          · rfl) (by simp [langmuirSecondDeriv]; norm_num)
    have hu := hL.union hR
    rwa [Iic_union_Ici, continuousWithinAt_univ] at hu
  · have hev : langmuirSecondDeriv =ᶠ[𝓝 x] fun t ↦ 20 / (t + 2) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      dsimp [langmuirSecondDeriv]; split_ifs with h
      · rfl
      · exact (h ht.le).elim
    exact ((hcont_pos x hgt.le).continuousAt (Ici_mem_nhds hgt)).congr hev.symm

lemma deriv_langmuirDensity_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    deriv langmuirDensity s = 10 * s / (s + 2) := by
  rw [(hasDerivAt_langmuirDensity s).deriv, langmuirDeriv]; split_ifs; rfl

private lemma iteratedDeriv_two_langmuirDensity (s : ℝ) :
    iteratedDeriv 2 langmuirDensity s = langmuirSecondDeriv s := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv langmuirDensity = langmuirDeriv :=
    funext fun t ↦ (hasDerivAt_langmuirDensity t).deriv
  rw [hfun]
  exact (hasDerivAt_langmuirDeriv s).deriv

instance instIsBoundedHessianDensity_langmuirDensity :
    IsBoundedHessianDensity langmuirDensity 1 5 where
  contDiff := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_langmuirDensity x).differentiableAt, by simp, ?_⟩
    rw [show deriv langmuirDensity = langmuirDeriv from
      funext fun x ↦ (hasDerivAt_langmuirDensity x).deriv]
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_langmuirDeriv x).differentiableAt, ?_⟩
    rw [show deriv langmuirDeriv = langmuirSecondDeriv from
      funext fun x ↦ (hasDerivAt_langmuirDeriv x).deriv]
    exact continuous_langmuirSecondDeriv
  b_low_pos := one_pos
  B_pos := by norm_num
  iteratedDeriv_two_lower s := by
    rw [iteratedDeriv_two_langmuirDensity, langmuirSecondDeriv]
    split_ifs with hs
    · have : 0 ≤ 20 / (s + 2) ^ 2 := by positivity
      linarith
    · norm_num
  iteratedDeriv_two_upper s := by
    rw [iteratedDeriv_two_langmuirDensity, langmuirSecondDeriv]
    split_ifs with hs
    · have hpos : 0 ≤ 20 / (s + 2) ^ 2 := by positivity
      rw [abs_of_nonneg hpos, div_le_iff₀ (by positivity)]
      nlinarith
    · norm_num

theorem lipschitzWith_iteratedDeriv_two_langmuirDensity :
    LipschitzWith 5 (iteratedDeriv 2 langmuirDensity) := by
  have heq : iteratedDeriv 2 langmuirDensity = langmuirSecondDeriv :=
    funext iteratedDeriv_two_langmuirDensity
  rw [heq]
  have hpos_lip : LipschitzOnWith 5 (fun t : ℝ ↦ 20 / (t + 2) ^ 2) (Ici 0) := by
    refine convex_Ici (0 : ℝ) |>.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t ↦ -40 / (t + 2) ^ 3) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have ht0 : 0 ≤ t := ht
      have hne : t + 2 ≠ 0 := by linarith
      have hd : HasDerivAt (fun x : ℝ ↦ 20 / (x + 2) ^ 2) (-40 / (t + 2) ^ 3) t := by
        have hadd : HasDerivAt (fun x : ℝ ↦ x + 2) 1 t := by
          simpa using (hasDerivAt_id t).add_const 2
        have hden : HasDerivAt (fun x : ℝ ↦ (x + 2) ^ 2) (2 * (t + 2)) t := by
          have hp := hadd.fun_pow 2
          exact hp.congr_deriv (by simp)
        refine (hasDerivAt_const t (20 : ℝ) |>.div hden (pow_ne_zero 2 hne)).congr_deriv ?_
        field_simp [hne]
        ring
      exact hd.hasDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      have ht0 : 0 ≤ t := ht
      have hden : (2 : ℝ) ^ 3 ≤ (t + 2) ^ 3 := by gcongr; linarith
      rw [abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 40),
        abs_of_nonneg (by positivity)]
      rw [div_le_iff₀ (by positivity)]
      norm_num at hden ⊢
      linarith
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_ofNat, Real.dist_eq]
  have hval_nonneg : ∀ z : ℝ, 0 ≤ z → langmuirSecondDeriv z = 20 / (z + 2) ^ 2 :=
    fun z hz ↦ by dsimp [langmuirSecondDeriv]; split_ifs; rfl
  have hval_nonpos : ∀ z : ℝ, z ≤ 0 → langmuirSecondDeriv z = 5 := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · simp [langmuirSecondDeriv]; norm_num
    · dsimp [langmuirSecondDeriv]; split_ifs with h
      · exact (hlt.not_ge h).elim
      · rfl
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [hval_nonneg x hx, hval_nonneg y hy]
    simpa [Real.dist_eq] using hpos_lip.dist_le_mul x hx y hy
  · rw [hval_nonneg x hx, hval_nonpos y hy]
    have hlip := hpos_lip.dist_le_mul x hx 0 self_mem_Ici
    have heq0 : (20 : ℝ) / (0 + 2) ^ 2 = 5 := by norm_num
    rw [Real.dist_eq, heq0] at hlip
    calc |20 / (x + 2) ^ 2 - 5| ≤ 5 * |x - 0| := hlip
      _ = 5 * x := by rw [sub_zero, abs_of_nonneg hx]
      _ ≤ 5 * |x - y| := by
          gcongr
          calc x ≤ x - y := by linarith
            _ ≤ |x - y| := le_abs_self _
  · rw [hval_nonpos x hx, hval_nonneg y hy]
    have hlip := hpos_lip.dist_le_mul 0 self_mem_Ici y hy
    have heq0 : (20 : ℝ) / (0 + 2) ^ 2 = 5 := by norm_num
    rw [Real.dist_eq, heq0] at hlip
    calc |5 - 20 / (y + 2) ^ 2| ≤ 5 * |0 - y| := hlip
      _ = 5 * y := by rw [zero_sub, abs_neg, abs_of_nonneg hy]
      _ ≤ 5 * |x - y| := by
          gcongr
          calc y ≤ y - x := by linarith
            _ ≤ |y - x| := le_abs_self _
            _ = |x - y| := abs_sub_comm _ _
  · rw [hval_nonpos x hx, hval_nonpos y hy, sub_self, abs_zero]
    positivity

/-- Regularized cubic reaction density (`paper1.tex` lines 544, 701, 981), matching
`g(u) = -(10 u (u ^ 2 - 1) + g₀)` on `[-R, R]` and extended outside `[-R, R]` by its degree-2
Taylor polynomial at `±R`. -/
def cubicReactionDensity (R s : ℝ) : ℝ :=
  if |s| ≤ R then
    -(5 / 2) * s ^ 4 + 5 * s ^ 2
  else if R < s then
    (-(5 / 2) * R ^ 4 + 5 * R ^ 2) +
      (-10 * R * (R ^ 2 - 1)) * (s - R) +
      ((-30 * R ^ 2 + 10) / 2) * (s - R) ^ 2
  else
    (-(5 / 2) * R ^ 4 + 5 * R ^ 2) +
      (10 * R * (R ^ 2 - 1)) * (s + R) +
      ((-30 * R ^ 2 + 10) / 2) * (s + R) ^ 2

private def cubicDeriv (R s : ℝ) : ℝ :=
  if |s| ≤ R then
    -10 * s * (s ^ 2 - 1)
  else if R < s then
    -10 * R * (R ^ 2 - 1) + (-30 * R ^ 2 + 10) * (s - R)
  else
    10 * R * (R ^ 2 - 1) + (-30 * R ^ 2 + 10) * (s + R)

private def cubicSecondDeriv (R s : ℝ) : ℝ :=
  if |s| ≤ R then -30 * s ^ 2 + 10 else -30 * R ^ 2 + 10

private lemma cubicSecondDeriv_eq_min (R s : ℝ) :
    cubicSecondDeriv R s = -30 * (min |s| R) ^ 2 + 10 := by
  rw [cubicSecondDeriv]
  split_ifs with hs
  · rw [min_eq_left hs, sq_abs]
  · rw [min_eq_right (not_le.mp hs).le]

private lemma piecewise_split_eq {α : Type*} (fR fM fL : ℝ → α) (R s : ℝ) (hR : 0 < R)
    (h_edge : fM R = fR R) :
    (if |s| ≤ R then fM s else if R < s then fR s else fL s) =
      if R ≤ s then fR s else if -R ≤ s then fM s else fL s := by
  by_cases hRs : R ≤ s
  · by_cases habs : |s| ≤ R
    · have hsr : s = R := le_antisymm (abs_le.mp habs).2 hRs
      subst hsr; simp [habs, h_edge]
    · have hlt : R < s := lt_of_le_of_ne hRs (fun heq ↦ habs (by rw [← heq, abs_of_pos hR]))
      simp [habs, hRs, hlt]
  · by_cases hmRs : -R ≤ s
    · have habs : |s| ≤ R := abs_le.mpr ⟨hmRs, (not_le.mp hRs).le⟩
      simp [habs, hRs, hmRs]
    · have habs : ¬ |s| ≤ R := fun hle ↦ hmRs (abs_le.mp hle).1
      have hnotlt : ¬ R < s := fun hgt ↦ hRs hgt.le
      simp [habs, hRs, hmRs, hnotlt]

private lemma cubicReactionDensity_eq_ite (R s : ℝ) (hR : 0 < R) :
    cubicReactionDensity R s =
      if R ≤ s then
        (-(5 / 2) * R ^ 4 + 5 * R ^ 2) + (-10 * R * (R ^ 2 - 1)) * (s - R) +
          ((-30 * R ^ 2 + 10) / 2) * (s - R) ^ 2
      else if -R ≤ s then
        -(5 / 2) * s ^ 4 + 5 * s ^ 2
      else
        (-(5 / 2) * R ^ 4 + 5 * R ^ 2) + (10 * R * (R ^ 2 - 1)) * (s + R) +
          ((-30 * R ^ 2 + 10) / 2) * (s + R) ^ 2 := by
  rw [cubicReactionDensity]
  exact piecewise_split_eq
    (fun t ↦ (-(5 / 2) * R ^ 4 + 5 * R ^ 2) + (-10 * R * (R ^ 2 - 1)) * (t - R) +
      ((-30 * R ^ 2 + 10) / 2) * (t - R) ^ 2)
    (fun t ↦ -(5 / 2) * t ^ 4 + 5 * t ^ 2)
    (fun t ↦ (-(5 / 2) * R ^ 4 + 5 * R ^ 2) + (10 * R * (R ^ 2 - 1)) * (t + R) +
      ((-30 * R ^ 2 + 10) / 2) * (t + R) ^ 2)
    R s hR (by ring)

private lemma cubicDeriv_eq_ite (R s : ℝ) (hR : 0 < R) :
    cubicDeriv R s =
      if R ≤ s then
        -10 * R * (R ^ 2 - 1) + (-30 * R ^ 2 + 10) * (s - R)
      else if -R ≤ s then
        -10 * s * (s ^ 2 - 1)
      else
        10 * R * (R ^ 2 - 1) + (-30 * R ^ 2 + 10) * (s + R) := by
  rw [cubicDeriv]
  exact piecewise_split_eq
    (fun t ↦ -10 * R * (R ^ 2 - 1) + (-30 * R ^ 2 + 10) * (t - R))
    (fun t ↦ -10 * t * (t ^ 2 - 1))
    (fun t ↦ 10 * R * (R ^ 2 - 1) + (-30 * R ^ 2 + 10) * (t + R))
    R s hR (by ring)

private lemma hasDerivAt_paste_three {P_L P_L' P_M P_M' P_R P_R' : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R)
    (hL : ∀ x, HasDerivAt P_L (P_L' x) x)
    (hM : ∀ x, HasDerivAt P_M (P_M' x) x)
    (hR' : ∀ x, HasDerivAt P_R (P_R' x) x)
    (hML_val : P_L (-R) = P_M (-R)) (hML_der : P_L' (-R) = P_M' (-R))
    (hMR_val : P_M R = P_R R) (hMR_der : P_M' R = P_R' R) (s : ℝ) :
    HasDerivAt (fun t ↦ if R ≤ t then P_R t else if -R ≤ t then P_M t else P_L t)
      (if R ≤ s then P_R' s else if -R ≤ s then P_M' s else P_L' s) s := by
  have h_midL : ∀ x, HasDerivAt (fun t ↦ if -R ≤ t then P_M t else P_L t)
      (if -R ≤ x then P_M' x else P_L' x) x :=
    hasDerivAt_paste_point (fun x _ ↦ (hM x).hasDerivWithinAt) (fun x _ ↦ hL x)
      (hL (-R)).hasDerivWithinAt hML_val hML_der
  have hle : -R ≤ R := by linarith
  have hev : (fun t ↦ if -R ≤ t then P_M t else P_L t) =ᶠ[𝓝 R] P_M := by
    filter_upwards [Ioi_mem_nhds (by linarith : -R < R)] with t ht; simp [ht.le]
  refine hasDerivAt_paste_point (fun x _ ↦ (hR' x).hasDerivWithinAt)
    (fun x _ ↦ h_midL x) ?_ (by simp [hle, hMR_val]) (by simp [hle, hMR_der]) s
  simpa [hle] using ((hM R).congr_of_eventuallyEq hev).hasDerivWithinAt

private lemma hasDerivAt_cubicReactionDensity {R : ℝ} (hR : 0 < R) (s : ℝ) :
    HasDerivAt (cubicReactionDensity R) (cubicDeriv R s) s := by
  have hf_eq : cubicReactionDensity R = fun t ↦
      if R ≤ t then
        (-(5 / 2) * R ^ 4 + 5 * R ^ 2) + (-10 * R * (R ^ 2 - 1)) * (t - R) +
          ((-30 * R ^ 2 + 10) / 2) * (t - R) ^ 2
      else if -R ≤ t then
        -(5 / 2) * t ^ 4 + 5 * t ^ 2
      else
        (-(5 / 2) * R ^ 4 + 5 * R ^ 2) + (10 * R * (R ^ 2 - 1)) * (t + R) +
          ((-30 * R ^ 2 + 10) / 2) * (t + R) ^ 2 :=
    funext fun t ↦ cubicReactionDensity_eq_ite R t hR
  have hg_eq : cubicDeriv R = fun t ↦
      if R ≤ t then
        -10 * R * (R ^ 2 - 1) + (-30 * R ^ 2 + 10) * (t - R)
      else if -R ≤ t then
        -10 * t * (t ^ 2 - 1)
      else
        10 * R * (R ^ 2 - 1) + (-30 * R ^ 2 + 10) * (t + R) :=
    funext fun t ↦ cubicDeriv_eq_ite R t hR
  rw [hf_eq, hg_eq]
  refine hasDerivAt_paste_three
    (P_L := fun t ↦ (-(5 / 2) * R ^ 4 + 5 * R ^ 2) + (10 * R * (R ^ 2 - 1)) * (t + R) +
      ((-30 * R ^ 2 + 10) / 2) * (t + R) ^ 2)
    (P_L' := fun t ↦ 10 * R * (R ^ 2 - 1) + (-30 * R ^ 2 + 10) * (t + R))
    (P_M := fun t ↦ -(5 / 2) * t ^ 4 + 5 * t ^ 2)
    (P_M' := fun t ↦ -10 * t * (t ^ 2 - 1))
    (P_R := fun t ↦ (-(5 / 2) * R ^ 4 + 5 * R ^ 2) + (-10 * R * (R ^ 2 - 1)) * (t - R) +
      ((-30 * R ^ 2 + 10) / 2) * (t - R) ^ 2)
    (P_R' := fun t ↦ -10 * R * (R ^ 2 - 1) + (-30 * R ^ 2 + 10) * (t - R))
    hR ?_ ?_ ?_ (by ring) (by ring) (by ring) (by ring) s
  · intro x
    have hadd : HasDerivAt (fun t : ℝ ↦ t + R) 1 x := by
      simpa using (hasDerivAt_id x).add_const R
    exact (((hadd.const_mul (10 * R * (R ^ 2 - 1))).const_add
      (-(5 / 2) * R ^ 4 + 5 * R ^ 2)).add
      ((hadd.pow 2).const_mul ((-30 * R ^ 2 + 10) / 2))).congr_deriv (by ring)
  · intro x
    exact (((hasDerivAt_pow 4 x).const_mul (-(5 / 2))).add
      ((hasDerivAt_pow 2 x).const_mul 5)).congr_deriv (by ring)
  · intro x
    have hsub : HasDerivAt (fun t : ℝ ↦ t - R) 1 x := by
      simpa using (hasDerivAt_id x).sub_const R
    exact (((hsub.const_mul (-10 * R * (R ^ 2 - 1))).const_add
      (-(5 / 2) * R ^ 4 + 5 * R ^ 2)).add
      ((hsub.pow 2).const_mul ((-30 * R ^ 2 + 10) / 2))).congr_deriv (by ring)

private lemma hasDerivAt_cubicDeriv {R : ℝ} (hR : 0 < R) (s : ℝ) :
    HasDerivAt (cubicDeriv R) (cubicSecondDeriv R s) s := by
  have hg_eq : cubicDeriv R = fun t ↦
      if R ≤ t then -10 * R * (R ^ 2 - 1) + (-30 * R ^ 2 + 10) * (t - R)
      else if -R ≤ t then -10 * t * (t ^ 2 - 1)
      else 10 * R * (R ^ 2 - 1) + (-30 * R ^ 2 + 10) * (t + R) :=
    funext fun t ↦ cubicDeriv_eq_ite R t hR
  have hs_eq : cubicSecondDeriv R = fun t ↦
      if R ≤ t then -30 * R ^ 2 + 10
      else if -R ≤ t then -30 * t ^ 2 + 10
      else -30 * R ^ 2 + 10 := by
    ext t; rw [cubicSecondDeriv]
    by_cases hRt : R ≤ t
    · by_cases habs : |t| ≤ R
      · have htr : t = R := le_antisymm (abs_le.mp habs).2 hRt
        subst htr; simp only [habs, hRt, ↓reduceIte]
      · simp [hRt, habs]
    · by_cases hmRt : -R ≤ t
      · simp [abs_le.mpr ⟨hmRt, (not_le.mp hRt).le⟩, hRt, hmRt]
      · have habs : ¬ |t| ≤ R := fun hle ↦ hmRt (abs_le.mp hle).1
        simp [habs, hRt, hmRt]
  rw [hg_eq, hs_eq]
  refine hasDerivAt_paste_three
    (P_L := fun t ↦ 10 * R * (R ^ 2 - 1) + (-30 * R ^ 2 + 10) * (t + R))
    (P_L' := fun _ ↦ -30 * R ^ 2 + 10)
    (P_M := fun t ↦ -10 * t * (t ^ 2 - 1))
    (P_M' := fun t ↦ -30 * t ^ 2 + 10)
    (P_R := fun t ↦ -10 * R * (R ^ 2 - 1) + (-30 * R ^ 2 + 10) * (t - R))
    (P_R' := fun _ ↦ -30 * R ^ 2 + 10)
    hR ?_ ?_ ?_ (by ring) (by ring) (by ring) (by ring) s
  · intro x
    have hadd : HasDerivAt (fun t : ℝ ↦ t + R) 1 x := by
      simpa using (hasDerivAt_id x).add_const R
    exact ((hadd.const_mul (-30 * R ^ 2 + 10)).const_add
      (10 * R * (R ^ 2 - 1))).congr_deriv (by ring)
  · intro x
    have heq : (fun t : ℝ ↦ -10 * t * (t ^ 2 - 1)) = fun t ↦ -10 * t ^ 3 + 10 * t := by
      ext t; ring
    rw [heq]
    exact (((hasDerivAt_pow 3 x).const_mul (-10)).add
      ((hasDerivAt_id x).const_mul 10)).congr_deriv (by ring)
  · intro x
    have hsub : HasDerivAt (fun t : ℝ ↦ t - R) 1 x := by
      simpa using (hasDerivAt_id x).sub_const R
    exact ((hsub.const_mul (-30 * R ^ 2 + 10)).const_add
      (-10 * R * (R ^ 2 - 1))).congr_deriv (by ring)

theorem deriv_cubicReactionDensity_of_abs_le {R s : ℝ} (hR : 0 < R) (hs : |s| ≤ R) :
    deriv (cubicReactionDensity R) s = -10 * s * (s ^ 2 - 1) := by
  rw [(hasDerivAt_cubicReactionDensity hR s).deriv, cubicDeriv]
  split_ifs
  rfl

lemma isBoundedHessianDensity_cubicReactionDensity {R : ℝ} (hR : 0 < R) :
    IsBoundedHessianDensity (cubicReactionDensity R) (30 * R ^ 2 + 1) (30 * R ^ 2 + 10) := by
  have hiter2 : ∀ s : ℝ, iteratedDeriv 2 (cubicReactionDensity R) s = cubicSecondDeriv R s := by
    intro s
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (cubicReactionDensity R) = cubicDeriv R :=
      funext fun t ↦ (hasDerivAt_cubicReactionDensity hR t).deriv
    rw [hfun]
    exact (hasDerivAt_cubicDeriv hR s).deriv
  have hcont2 : Continuous (cubicSecondDeriv R) := by
    have heq : cubicSecondDeriv R = fun s ↦ -30 * (min |s| R) ^ 2 + 10 :=
      funext (cubicSecondDeriv_eq_min R)
    rw [heq]
    fun_prop
  refine ⟨?_, by positivity, by positivity, ?_, ?_⟩
  · rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_cubicReactionDensity hR x).differentiableAt, by simp, ?_⟩
    rw [show deriv (cubicReactionDensity R) = cubicDeriv R from
      funext fun x ↦ (hasDerivAt_cubicReactionDensity hR x).deriv]
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_cubicDeriv hR x).differentiableAt, ?_⟩
    rw [show deriv (cubicDeriv R) = cubicSecondDeriv R from
      funext fun x ↦ (hasDerivAt_cubicDeriv hR x).deriv]
    exact hcont2
  · intro s
    rw [hiter2, cubicSecondDeriv_eq_min]
    have hmin_le : min |s| R ≤ R := min_le_right _ _
    have hmin_nn : 0 ≤ min |s| R := le_min (abs_nonneg _) hR.le
    have hsq : (min |s| R) ^ 2 ≤ R ^ 2 := by nlinarith
    linarith
  · intro s
    rw [hiter2, cubicSecondDeriv_eq_min]
    have hmin_le : min |s| R ≤ R := min_le_right _ _
    have hmin_nn : 0 ≤ min |s| R := le_min (abs_nonneg _) hR.le
    have hsq : (min |s| R) ^ 2 ≤ R ^ 2 := by nlinarith
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (min |s| R)]
    · nlinarith [sq_nonneg (min |s| R)]

theorem exists_lipschitzWith_iteratedDeriv_two_cubicReactionDensity {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ≥0, LipschitzWith L (iteratedDeriv 2 (cubicReactionDensity R)) := by
  have hiter2 : iteratedDeriv 2 (cubicReactionDensity R) =
      fun s ↦ -30 * (min |s| R) ^ 2 + 10 := by
    ext s
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (cubicReactionDensity R) = cubicDeriv R :=
      funext fun t ↦ (hasDerivAt_cubicReactionDensity hR t).deriv
    rw [hfun, (hasDerivAt_cubicDeriv hR s).deriv, cubicSecondDeriv_eq_min]
  rw [hiter2]
  let L0 : ℝ≥0 := ⟨60 * R, by positivity⟩
  refine ⟨L0, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [L0, Real.dist_eq]
  have hmin_le : ∀ z : ℝ, min |z| R ≤ R := fun z ↦ min_le_right _ _
  have hmin_nn : ∀ z : ℝ, 0 ≤ min |z| R := fun z ↦ le_min (abs_nonneg _) hR.le
  have hmin_lip : |min |x| R - min |y| R| ≤ |x - y| := by
    have h1 : |min |x| R - min |y| R| ≤ |(|x|) - (|y|)| := by
      rw [abs_le]
      rcases le_total |x| R with hx | hx <;> rcases le_total |y| R with hy | hy
      · rw [min_eq_left hx, min_eq_left hy]
        exact ⟨neg_abs_le _, le_abs_self _⟩
      · rw [min_eq_left hx, min_eq_right hy]
        have hxy : |(|x|) - (|y|)| = |y| - |x| := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [hxy]
        constructor <;> linarith
      · rw [min_eq_right hx, min_eq_left hy]
        have hxy : |(|x|) - (|y|)| = |x| - |y| := abs_of_nonneg (by linarith)
        rw [hxy]
        constructor <;> linarith
      · rw [min_eq_right hx, min_eq_right hy, sub_self]
        exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
    exact h1.trans (abs_abs_sub_abs_le_abs_sub x y)
  have hfac : (-30 * (min |x| R) ^ 2 + 10) - (-30 * (min |y| R) ^ 2 + 10) =
      -30 * (min |x| R + min |y| R) * (min |x| R - min |y| R) := by ring
  rw [hfac, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 30),
    abs_of_nonneg (add_nonneg (hmin_nn x) (hmin_nn y))]
  have hsum : min |x| R + min |y| R ≤ 2 * R := by linarith [hmin_le x, hmin_le y]
  calc 30 * (min |x| R + min |y| R) * |min |x| R - min |y| R|
      ≤ 30 * (2 * R) * |x - y| := by
        gcongr
    _ = 60 * R * |x - y| := by ring

/-- Singular locally supported step-jump source `amp • S.indicator 1` in `L^2(\mu)`
(`paper1.tex` lines 167, 547, 701). -/
def indicatorSourceLp {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {S : Set X} (hS : MeasurableSet S) (amp : ℝ) : Lp ℝ 2 μ :=
  indicatorConstLp 2 hS (measure_ne_top μ S) amp

/-- Squared `L^2(\mu)` norm formula for `indicatorSourceLp`. -/
theorem norm_sq_indicatorSourceLp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {S : Set X} (hS : MeasurableSet S) (amp : ℝ) :
    ‖indicatorSourceLp μ hS amp‖ ^ 2 = amp ^ 2 * μ.real S := by
  rw [indicatorSourceLp, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, one_div, mul_pow, sq_abs]
  rw [← Real.rpow_natCast (μ.real S ^ (2 : ℝ)⁻¹) 2,
    ← Real.rpow_mul MeasureTheory.measureReal_nonneg]
  norm_num

end ConcreteLaws

end Papers.arxiv_2110_13248
