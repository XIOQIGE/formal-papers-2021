module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Xuan Liu, Xiaoming Yuan,
   Shangzhi Zeng, Jin Zhang, "A Value-Function-based Interior-point Method for Non-convex
   Bi-level Optimization", arXiv:2106.07991, https://arxiv.org/abs/2106.07991. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07991.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Envelope Differentiability and Hypergradient Formulas for BVFIM

Formalizes Section 2, Section 3 (Proposition 1), and Appendix Section A of Liu, Liu, Yuan, Zeng,
and Zhang (`arXiv:2106.07991`):
- Parametric envelope / Danskin differentiability for unique minimizers (Bonnans–Shapiro
  Theorem 4.13 and Remark 4.14), proved directly from the mean value theorem and compactness.
- Differentiability and gradient formula $\nabla f^*_\mu(x) = \nabla_x f(x, z^*_\mu(x))$ for the
  regularized lower-level value function.
- Proposition 1: differentiability of the log-barrier smoothed value
  function $\varphi_{\mu,\theta,\tau}$ and the explicit formula
  $\nabla \varphi_{\mu,\theta,\tau}(x) = \nabla_x F(x, y^*_{\mu,\theta,\tau}(x)) + G(x)$,
  together with its exact match with Algorithm 1.
- Chain-rule and implicit-differentiation hypergradient identities for EGBMs and IGBMs.

## Main declarations

- `tendsto_of_unique_isMinOn`, `hasFDerivAt_of_unique_min_selection`: parametric envelope
  differentiability under unique attainment.
- `partialGradX`, `partialGradY`, `hasGradientAt_partialGradX`, `hasGradientAt_partialGradY`:
  partial gradients on $\mathbb{R}^m \times \mathbb{R}^n$.
- `hasGradientAt_regLLValue`: differentiability and gradient of $f^*_\mu$.
- `hasGradientAt_barrierValue`, `bvfiGradApprox_eq_gradient_formula`: Proposition 1
  and exact correspondence with Algorithm 1.
- `egbm_hasFDerivAt`, `igbm_hypergradient_eq`: Section 2 unified hypergradient identities.

## Source correspondence

Corresponds to `BIM0611.tex`:
- Section 2: `egbm_hasFDerivAt`, `igbm_hypergradient_eq`.
- Section 3 & Appendix A: `hasGradientAt_regLLValue`,
  `hasGradientAt_barrierValue`, `bvfiGradApprox_eq_gradient_formula`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_07991

open Filter Topology

section EnvelopeDifferentiability

/-- Continuity of a locally bounded minimizer selection $y(x)$ at $x_0$ when $y_0$ is the unique
minimizer of $g(x_0, \cdot)$ on a closed ball containing the selection near $x_0$. -/
theorem tendsto_of_unique_isMinOn
    {E H : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup H] [ProperSpace H]
    {g : E × H → ℝ} (hgCont : Continuous g)
    {v : E → ℝ} {x₀ : E} {y₀ : H} {R : ℝ} {ySel : E → H}
    (hvUpper : ∀ᶠ x in 𝓝 x₀, v x ≤ g (x, y₀))
    (hySelBound : ∀ᶠ x in 𝓝 x₀, ySel x ∈ Metric.closedBall (0 : H) R ∧ v x = g (x, ySel x))
    (hy₀Unique : ∀ y ∈ Metric.closedBall (0 : H) R, g (x₀, y) ≤ g (x₀, y₀) → y = y₀) :
    Tendsto ySel (𝓝 x₀) (𝓝 y₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hNotEv
  have hFreq : ∃ᶠ x in 𝓝 x₀, ε ≤ dist (ySel x) y₀ := by
    rw [Filter.Frequently]
    intro hAll
    exact hNotEv (hAll.mono fun _ h ↦ not_le.mp h)
  have hFreqAll : ∃ᶠ x in 𝓝 x₀,
      ε ≤ dist (ySel x) y₀ ∧ v x ≤ g (x, y₀) ∧
        ySel x ∈ Metric.closedBall (0 : H) R ∧ v x = g (x, ySel x) :=
    hFreq.and_eventually (hvUpper.and hySelBound)
  exfalso
  have hSeq : ∀ k : ℕ, ∃ x : E,
      dist x x₀ < 1 / ((k : ℝ) + 1) ∧
      ε ≤ dist (ySel x) y₀ ∧ v x ≤ g (x, y₀) ∧
      ySel x ∈ Metric.closedBall (0 : H) R ∧ v x = g (x, ySel x) := by
    intro k
    have hkPos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    rcases (Metric.nhds_basis_ball.frequently_iff.mp hFreqAll) (1 / ((k : ℝ) + 1)) hkPos with
      ⟨x, hxBall, hxProp⟩
    exact ⟨x, Metric.mem_ball.mp hxBall, hxProp⟩
  choose xSeq hxDist hxEps hxUp hxBall hxVal using hSeq
  have hxTendsto : Tendsto xSeq atTop (𝓝 x₀) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    rcases exists_nat_gt (1 / δ) with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hk1 : (1 : ℝ) / δ < (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hDiv : 1 / ((k : ℝ) + 1) < δ := (div_lt_comm₀ hδ (by positivity)).mp hk1
    exact (hxDist k).trans hDiv
  rcases (isCompact_closedBall (0 : H) R).tendsto_subseq hxBall with
    ⟨y₁, hy₁Ball, σ, hσMono, hy₁Tendsto⟩
  have hxσ : Tendsto (fun t ↦ xSeq (σ t)) atTop (𝓝 x₀) :=
    hxTendsto.comp hσMono.tendsto_atTop
  have hg1 : Tendsto (fun t ↦ g (xSeq (σ t), ySel (xSeq (σ t)))) atTop (𝓝 (g (x₀, y₁))) :=
    hgCont.continuousAt.tendsto.comp (hxσ.prodMk_nhds hy₁Tendsto)
  have hg0 : Tendsto (fun t ↦ g (xSeq (σ t), y₀)) atTop (𝓝 (g (x₀, y₀))) :=
    hgCont.continuousAt.tendsto.comp (hxσ.prodMk_nhds tendsto_const_nhds)
  have hLe : g (x₀, y₁) ≤ g (x₀, y₀) := by
    refine le_of_tendsto_of_tendsto hg1 hg0 (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [← hxVal (σ t)]
    exact hxUp (σ t)
  have hyEq : y₁ = y₀ := hy₀Unique y₁ hy₁Ball hLe
  have hDistTendsto : Tendsto (fun t ↦ dist (ySel (xSeq (σ t))) y₀) atTop (𝓝 (dist y₁ y₀)) :=
    (hy₁Tendsto.dist tendsto_const_nhds)
  have hEpsLe : ε ≤ dist y₁ y₀ :=
    ge_of_tendsto hDistTendsto (Eventually.of_forall fun t ↦ hxEps (σ t))
  rw [hyEq, dist_self] at hEpsLe
  linarith

/-- Parametric envelope / Danskin differentiability theorem (Bonnans–Shapiro Theorem 4.13 &
Remark 4.14): if $g$ is $C^1$ near $(x_0, y_0)$, $v(x) \le g(x, y_0)$ near $x_0$, and $v(x)$ is
attained near $x_0$ by a selection $y(x)$ converging to $y_0$ with $g(x_0, y_0) \le g(x_0, y(x))$
near $x_0$, then $v$ is Fréchet differentiable at $x_0$ with derivative
$D_x g(x_0, y_0) = Dg(x_0, y_0) \circ \mathrm{inl}$. -/
theorem hasFDerivAt_of_unique_min_selection
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : E × H → ℝ} {v : E → ℝ} {x₀ : E} {y₀ : H} {ySel : E → H}
    (hgContDiff : ContDiffAt ℝ 1 g (x₀, y₀))
    (hv₀ : v x₀ = g (x₀, y₀))
    (hvUpper : ∀ᶠ x in 𝓝 x₀, v x ≤ g (x, y₀))
    (hySelEq : ∀ᶠ x in 𝓝 x₀, v x = g (x, ySel x))
    (hy₀Min : ∀ᶠ x in 𝓝 x₀, g (x₀, y₀) ≤ g (x₀, ySel x))
    (hySelTendsto : Tendsto ySel (𝓝 x₀) (𝓝 y₀)) :
    HasFDerivAt v
      ((fderiv ℝ g (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E H)) x₀ := by
  let Dxg : E × H → E →L[ℝ] ℝ := fun p ↦
    (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ E H)
  have hPartialCont : ContinuousAt Dxg (x₀, y₀) := by
    have hfderivCont : ContinuousAt (fderiv ℝ g) (x₀, y₀) :=
      hgContDiff.continuousAt_fderiv one_ne_zero
    exact (((ContinuousLinearMap.compL ℝ E (E × H) ℝ).flip
      (ContinuousLinearMap.inl ℝ E H)).continuous).continuousAt.comp hfderivCont
  have hBaseDeriv : HasFDerivAt (fun x ↦ g (x, y₀)) (Dxg (x₀, y₀)) x₀ := by
    have hPair : HasFDerivAt (fun x ↦ (x, y₀)) (ContinuousLinearMap.inl ℝ E H) x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const y₀ x₀)
    exact (hgContDiff.differentiableAt one_ne_zero).hasFDerivAt.comp x₀ hPair
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hUpperLittleO := (Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hBaseDeriv)) hε
  have hDiffU : ∀ᶠ p in 𝓝 (x₀, y₀), DifferentiableAt ℝ g p :=
    (hgContDiff.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt one_ne_zero
  obtain ⟨r₁, hr₁, hBallU⟩ := Metric.nhds_basis_ball.mem_iff.mp hDiffU
  obtain ⟨r₂, hr₂, hBallCont⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hPartialCont.tendsto (Metric.closedBall_mem_nhds (Dxg (x₀, y₀)) hε))
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hNearY : ∀ᶠ x in 𝓝 x₀, ySel x ∈ Metric.ball y₀ r :=
    hySelTendsto (Metric.ball_mem_nhds y₀ hr)
  have hNearX : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.ball x₀ r :=
    Metric.ball_mem_nhds x₀ hr
  have hCombined : ∀ᶠ x in 𝓝 x₀,
      v x ≤ g (x, y₀) ∧ v x = g (x, ySel x) ∧ g (x₀, y₀) ≤ g (x₀, ySel x) ∧
        x ∈ Metric.ball x₀ r ∧ ySel x ∈ Metric.ball y₀ r :=
    hvUpper.and (hySelEq.and (hy₀Min.and (hNearX.and hNearY)))
  have hShifted : ∀ᶠ h in 𝓝 (0 : E),
      v (x₀ + h) ≤ g (x₀ + h, y₀) ∧ v (x₀ + h) = g (x₀ + h, ySel (x₀ + h)) ∧
        g (x₀, y₀) ≤ g (x₀, ySel (x₀ + h)) ∧
        x₀ + h ∈ Metric.ball x₀ r ∧ ySel (x₀ + h) ∈ Metric.ball y₀ r := by
    have hMap : Tendsto (fun h : E ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by
      simpa using ((tendsto_const_nhds (x := x₀)).add (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 0)))
    exact hMap hCombined
  filter_upwards [hUpperLittleO, hShifted] with h hUp ⟨h1, h2, h3, h4, h5⟩
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · -- Lower bound via Mean Value Inequality on `Metric.ball x₀ r`
    let ψ : E → ℝ := fun x' ↦ g (x', ySel (x₀ + h)) - Dxg (x₀, y₀) x'
    have hψDeriv : ∀ x' ∈ Metric.ball x₀ r,
        HasFDerivWithinAt ψ (Dxg (x', ySel (x₀ + h)) - Dxg (x₀, y₀)) (Metric.ball x₀ r) x' := by
      intro x' hx'
      have hx'1 : x' ∈ Metric.ball x₀ r₁ := Metric.ball_subset_ball (min_le_left _ _) hx'
      have hy'1 : ySel (x₀ + h) ∈ Metric.ball y₀ r₁ :=
        Metric.ball_subset_ball (min_le_left _ _) h5
      have hProdMem : (x', ySel (x₀ + h)) ∈ Metric.ball (x₀, y₀) r₁ :=
        Metric.mem_ball.mpr (max_lt (Metric.mem_ball.mp hx'1) (Metric.mem_ball.mp hy'1))
      have hDiffAt : DifferentiableAt ℝ g (x', ySel (x₀ + h)) := hBallU hProdMem
      have hPairDeriv : HasFDerivAt (fun z ↦ (z, ySel (x₀ + h)))
          (ContinuousLinearMap.inl ℝ E H) x' :=
        (hasFDerivAt_id x').prodMk (hasFDerivAt_const (ySel (x₀ + h)) x')
      have hgAt : HasFDerivAt (fun z ↦ g (z, ySel (x₀ + h))) (Dxg (x', ySel (x₀ + h))) x' :=
        hDiffAt.hasFDerivAt.comp x' hPairDeriv
      exact (hgAt.sub (Dxg (x₀, y₀)).hasFDerivAt).hasFDerivWithinAt
    have hψNorm : ∀ x' ∈ Metric.ball x₀ r,
        ‖Dxg (x', ySel (x₀ + h)) - Dxg (x₀, y₀)‖ ≤ ε := by
      intro x' hx'
      have hx'2 : x' ∈ Metric.ball x₀ r₂ := Metric.ball_subset_ball (min_le_right _ _) hx'
      have hy'2 : ySel (x₀ + h) ∈ Metric.ball y₀ r₂ :=
        Metric.ball_subset_ball (min_le_right _ _) h5
      have hProdMem : (x', ySel (x₀ + h)) ∈ Metric.ball (x₀, y₀) r₂ :=
        Metric.mem_ball.mpr (max_lt (Metric.mem_ball.mp hx'2) (Metric.mem_ball.mp hy'2))
      have hMem := hBallCont hProdMem
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hMem
    have hMvt := (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hψDeriv hψNorm (Metric.mem_ball_self hr) h4
    have hMvtAbs : |ψ (x₀ + h) - ψ x₀| ≤ ε * ‖(x₀ + h) - x₀‖ := by
      simpa [Real.norm_eq_abs] using hMvt
    rw [add_sub_cancel_left] at hMvtAbs
    have hNegLe : -(ε * ‖h‖) ≤ ψ (x₀ + h) - ψ x₀ := (abs_le.mp hMvtAbs).1
    have hValDiff : ψ (x₀ + h) - ψ x₀ =
        (g (x₀ + h, ySel (x₀ + h)) - g (x₀, ySel (x₀ + h))) - Dxg (x₀, y₀) h := by
      simp only [ψ, map_add]
      ring
    rw [hValDiff] at hNegLe
    linarith [hv₀, h2, h3]
  · -- Upper bound via `v (x₀ + h) ≤ g (x₀ + h, y₀)`
    have hPosLe : g (x₀ + h, y₀) - g (x₀, y₀) - Dxg (x₀, y₀) h ≤ ε * ‖h‖ :=
      (abs_le.mp (by simpa [Real.norm_eq_abs] using hUp)).2
    linarith [hv₀, h1]

end EnvelopeDifferentiability

section PartialGradients

variable {m n : ℕ}

/-- Partial gradient $\nabla_x g(x, y) \in \mathbb{R}^m$ of $g : \mathbb{R}^m \times \mathbb{R}^n
\to \mathbb{R}$ with respect to the first variable $x$. -/
@[nolint defsWithUnderscore]
noncomputable def partialGradX
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  gradient (fun x' ↦ g (x', y)) x

/-- Partial gradient $\nabla_y g(x, y) \in \mathbb{R}^n$ of $g : \mathbb{R}^m \times \mathbb{R}^n
\to \mathbb{R}$ with respect to the second variable $y$. -/
@[nolint defsWithUnderscore]
noncomputable def partialGradY
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  gradient (fun y' ↦ g (x, y')) y

lemma hasGradientAt_partialGradX
    {g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g (x, y)) :
    HasGradientAt (fun x' ↦ g (x', y)) (partialGradX g x y) x := by
  have hPair : DifferentiableAt ℝ (fun x' ↦ (x', y)) x :=
    differentiableAt_id.prodMk (differentiableAt_const y)
  exact (hg.comp x hPair).hasGradientAt

lemma hasGradientAt_partialGradY
    {g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g (x, y)) :
    HasGradientAt (fun y' ↦ g (x, y')) (partialGradY g x y) y := by
  have hPair : DifferentiableAt ℝ (fun y' ↦ (x, y')) y :=
    (differentiableAt_const x).prodMk differentiableAt_id
  exact (hg.comp y hPair).hasGradientAt

lemma inner_partialGradX_eq_fderiv
    {g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g (x, y)) (h : EuclideanSpace ℝ (Fin m)) :
    @inner ℝ _ _ (partialGradX g x y) h =
      ((fderiv ℝ g (x, y)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))) h := by
  have hGrad := (hasGradientAt_partialGradX hg).hasFDerivAt
  have hPair : HasFDerivAt (fun x' ↦ (x', y))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hComp : HasFDerivAt (fun x' ↦ g (x', y))
      ((fderiv ℝ g (x, y)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))) x :=
    hg.hasFDerivAt.comp x hPair
  exact DFunLike.congr_fun (hGrad.unique hComp) h

end PartialGradients

section Proposition1

variable {m n : ℕ}

/-- Differentiability and exact gradient formula
$\nabla f^*_\mu(x_0) = \nabla_x f(x_0, z^*_\mu(x_0))$ for the regularized lower-level value
function $f^*_\mu$ when $z^*_\mu(x_0)$ is the unique minimizer and nearby minimizers are
locally bounded (Bonnans–Shapiro Theorem 4.13 & Remark 4.14, Appendix A). -/
theorem hasGradientAt_regLLValue
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f)
    {μ : ℝ × ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m)} {z₀ : EuclideanSpace ℝ (Fin n)}
    (hz₀Min : IsMinOn (regLLObj f μ x₀) Set.univ z₀)
    {R : ℝ}
    (hz₀Unique : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      regLLObj f μ x₀ z ≤ regLLObj f μ x₀ z₀ → z = z₀)
    {zSel : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hzSelBound : ∀ᶠ x in 𝓝 x₀,
      zSel x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∧
        IsMinOn (regLLObj f μ x) Set.univ (zSel x)) :
    HasGradientAt (regLLValue f μ) (partialGradX f x₀ z₀) x₀ := by
  let g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ regLLObj f μ p.1 p.2
  have hgContDiff : ContDiff ℝ 1 g := by
    have hEq : g = fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
        f p + (μ.1 / 2) * ‖p.2‖ ^ 2 + μ.2 :=
      funext fun p ↦ regLLObj_def f μ p.1 p.2
    rw [hEq]
    have hSnd : ContDiff ℝ 1
        (Prod.snd : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n)) := contDiff_snd
    have hNormSq : ContDiff ℝ 1
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦ ‖p.2‖ ^ 2) := by
      have hInner : ContDiff ℝ 1
          (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
            @inner ℝ _ _ p.2 p.2) := ContDiff.inner ℝ hSnd hSnd
      simpa only [real_inner_self_eq_norm_sq] using hInner
    exact (hf.add (contDiff_const.mul hNormSq)).add contDiff_const
  have hb₀ : BddBelow (Set.range (regLLObj f μ x₀)) := by
    refine ⟨regLLObj f μ x₀ z₀, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hz₀Min trivial
  have hv₀ : regLLValue f μ x₀ = g (x₀, z₀) := by
    rw [regLLValue_def]
    exact le_antisymm (ciInf_le hb₀ z₀) (le_ciInf fun z ↦ hz₀Min trivial)
  have hBddNear : ∀ᶠ x in 𝓝 x₀, BddBelow (Set.range (regLLObj f μ x)) := by
    refine hzSelBound.mono fun x hx ↦ ⟨regLLObj f μ x (zSel x), ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hx.2 trivial
  have hvUpper : ∀ᶠ x in 𝓝 x₀, regLLValue f μ x ≤ g (x, z₀) :=
    hBddNear.mono fun x hb ↦ regLLValue_le hb z₀
  have hzSelEq : ∀ᶠ x in 𝓝 x₀, regLLValue f μ x = g (x, zSel x) := by
    filter_upwards [hBddNear, hzSelBound] with x hb hx
    rw [regLLValue_def]
    exact le_antisymm (ciInf_le hb (zSel x)) (le_ciInf fun z ↦ hx.2 trivial)
  have hzTendsto : Tendsto zSel (𝓝 x₀) (𝓝 z₀) :=
    tendsto_of_unique_isMinOn hgContDiff.continuous hvUpper
      (hzSelBound.and hzSelEq |>.mono fun _ h ↦ ⟨h.1.1, h.2⟩) hz₀Unique
  have hz₀MinNear : ∀ᶠ x in 𝓝 x₀, g (x₀, z₀) ≤ g (x₀, zSel x) :=
    Eventually.of_forall fun x ↦ hz₀Min trivial
  have hFDeriv := hasFDerivAt_of_unique_min_selection
    (hgContDiff.contDiffAt) hv₀ hvUpper hzSelEq hz₀MinNear hzTendsto
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hFDeriv using 1
  ext h
  rw [InnerProductSpace.toDual_apply_apply,
    inner_partialGradX_eq_fderiv (hf.differentiable one_ne_zero (x₀, z₀))]
  have hRegGrad : HasFDerivAt (fun x' ↦ g (x', z₀))
      ((fderiv ℝ g (x₀, z₀)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))) x₀ := by
    have hPair : HasFDerivAt (fun x' ↦ (x', z₀))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))) x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const z₀ x₀)
    exact (hgContDiff.differentiable one_ne_zero (x₀, z₀)).hasFDerivAt.comp x₀ hPair
  have hFGrad : HasFDerivAt (fun x' ↦ f (x', z₀))
      ((fderiv ℝ f (x₀, z₀)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))) x₀ := by
    have hPair : HasFDerivAt (fun x' ↦ (x', z₀))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))) x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const z₀ x₀)
    exact (hf.differentiable one_ne_zero (x₀, z₀)).hasFDerivAt.comp x₀ hPair
  have hEqFun : (fun x' ↦ g (x', z₀)) =
      (fun x' ↦ f (x', z₀) + ((μ.1 / 2) * ‖z₀‖ ^ 2 + μ.2)) := by
    funext x'
    dsimp only [g]
    rw [regLLObj_def]
    ring
  have hFGrad' : HasFDerivAt (fun x' ↦ g (x', z₀))
      ((fderiv ℝ f (x₀, z₀)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))) x₀ := by
    rw [hEqFun]
    simpa using hFGrad.add_const ((μ.1 / 2) * ‖z₀‖ ^ 2 + μ.2)
  exact DFunLike.congr_fun (hFGrad'.unique hRegGrad) h

/-- **Proposition 1** (`BIM0611.tex:277–298`, Eqs. (16)–(17)):
when $F$ and $f$ are continuously differentiable, $\theta > 0$, $\tau > 0$, and the regularized
LL problem and log-barrier subproblem admit unique minimizers $z^*_\mu(x_0)$ and
$y^*_{\mu,\theta,\tau}(x_0)$ (with locally bounded minimizer selections near $x_0$), the
real-valued log-barrier value function
$\varphi_{\mu,\theta,\tau}(x) = \inf_{y : f(x, y) < f^*_\mu(x)}
\left(F(x, y) + \frac{\theta}{2}\|y\|^2 - \tau \ln(f^*_\mu(x) - f(x, y))\right)$
is differentiable at $x_0$ with gradient
$$\nabla \varphi_{\mu,\theta,\tau}(x_0) = \nabla_x F(x_0, y^*_{\mu,\theta,\tau}(x_0)) +
\frac{\tau (\nabla_x f(x_0, y^*_{\mu,\theta,\tau}(x_0)) - \nabla_x f(x_0, z^*_\mu(x_0)))}{
f^*_\mu(x_0) - f(x_0, y^*_{\mu,\theta,\tau}(x_0))}.$$ -/
theorem hasGradientAt_barrierValue
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiff ℝ 1 F) (hf : ContDiff ℝ 1 f)
    {μ : ℝ × ℝ}
    {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ)
    {x₀ : EuclideanSpace ℝ (Fin m)}
    {z₀ y₀ : EuclideanSpace ℝ (Fin n)}
    (hz₀Min : IsMinOn (regLLObj f μ x₀) Set.univ z₀)
    {Rz : ℝ}
    (hz₀Unique : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Rz,
      regLLObj f μ x₀ z ≤ regLLObj f μ x₀ z₀ → z = z₀)
    {zSel : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hzSelBound : ∀ᶠ x in 𝓝 x₀,
      zSel x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Rz ∧
        IsMinOn (regLLObj f μ x) Set.univ (zSel x))
    (hy₀Feas : f (x₀, y₀) < regLLValue f μ x₀)
    (hy₀Min : ∀ y : EuclideanSpace ℝ (Fin n),
      f (x₀, y) < regLLValue f μ x₀ →
        barrierObj F f μ θ τ x₀ y₀ ≤ barrierObj F f μ θ τ x₀ y)
    {Ry : ℝ}
    (hy₀Unique : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Ry,
      f (x₀, y) < regLLValue f μ x₀ →
        barrierObj F f μ θ τ x₀ y ≤ barrierObj F f μ θ τ x₀ y₀ → y = y₀)
    {ySel : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hySelBound : ∀ᶠ x in 𝓝 x₀,
      ySel x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Ry ∧
        f (x, ySel x) < regLLValue f μ x ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          f (x, y) < regLLValue f μ x →
            barrierObj F f μ θ τ x (ySel x) ≤ barrierObj F f μ θ τ x y) :
    HasGradientAt
      (fun x ↦ (barrierValue F f μ θ τ x).toReal)
      (partialGradX F x₀ y₀ +
        (τ / (regLLObj f μ x₀ z₀ - f (x₀, y₀))) •
          (partialGradX f x₀ y₀ - partialGradX f x₀ z₀))
      x₀ := by
  have hRegGrad := hasGradientAt_regLLValue hf hz₀Min hz₀Unique hzSelBound
  have hRegCont : ContinuousAt (regLLValue f μ) x₀ := hRegGrad.continuousAt
  have hb₀ : BddBelow (Set.range (regLLObj f μ x₀)) := by
    refine ⟨regLLObj f μ x₀ z₀, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hz₀Min trivial
  have hRegVal₀ : regLLValue f μ x₀ = regLLObj f μ x₀ z₀ := by
    rw [regLLValue_def]
    exact le_antisymm (ciInf_le hb₀ z₀) (le_ciInf fun z ↦ hz₀Min trivial)
  -- Express `(barrierValue F f μ θ τ x).toReal` via `ySel` near `x₀`
  let v : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ (barrierValue F f μ θ τ x).toReal
  have hvEqSel : ∀ᶠ x in 𝓝 x₀, v x = barrierObj F f μ θ τ x (ySel x) := by
    refine hySelBound.mono fun x hx ↦ ?_
    rcases hx with ⟨_, hxFeas, hxMin⟩
    have hle : barrierValue F f μ θ τ x ≤ (barrierObj F f μ θ τ x (ySel x) : EReal) :=
      barrierValue_le hxFeas
    have hge : (barrierObj F f μ θ τ x (ySel x) : EReal) ≤ barrierValue F f μ θ τ x := by
      rw [barrierValue_def]
      exact le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.mpr (hxMin y hy)
    have hEqEReal : barrierValue F f μ θ τ x = (barrierObj F f μ θ τ x (ySel x) : EReal) :=
      le_antisymm hle hge
    simp only [v, hEqEReal, EReal.toReal_coe]
  have hv₀ : v x₀ = barrierObj F f μ θ τ x₀ y₀ := by
    have hle : barrierValue F f μ θ τ x₀ ≤ (barrierObj F f μ θ τ x₀ y₀ : EReal) :=
      barrierValue_le hy₀Feas
    have hge : (barrierObj F f μ θ τ x₀ y₀ : EReal) ≤ barrierValue F f μ θ τ x₀ := by
      rw [barrierValue_def]
      exact le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.mpr (hy₀Min y hy)
    have hEqEReal : barrierValue F f μ θ τ x₀ = (barrierObj F f μ θ τ x₀ y₀ : EReal) :=
      le_antisymm hle hge
    simp only [v, hEqEReal, EReal.toReal_coe]
  -- Continuity of `ySel` at `x₀`
  have hySelTendsto : Tendsto ySel (𝓝 x₀) (𝓝 y₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra hNotEv
    have hFreq : ∃ᶠ x in 𝓝 x₀, ε ≤ dist (ySel x) y₀ := by
      rw [Filter.Frequently]
      intro hAll
      exact hNotEv (hAll.mono fun _ h ↦ not_le.mp h)
    have hFreqAll : ∃ᶠ x in 𝓝 x₀,
        ε ≤ dist (ySel x) y₀ ∧
          ySel x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Ry ∧
          f (x, ySel x) < regLLValue f μ x ∧
          ∀ y : EuclideanSpace ℝ (Fin n),
            f (x, y) < regLLValue f μ x →
              barrierObj F f μ θ τ x (ySel x) ≤ barrierObj F f μ θ τ x y :=
      hFreq.and_eventually hySelBound
    have hSeq : ∀ k : ℕ, ∃ x : EuclideanSpace ℝ (Fin m),
        dist x x₀ < 1 / ((k : ℝ) + 1) ∧
        ε ≤ dist (ySel x) y₀ ∧
        ySel x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Ry ∧
        f (x, ySel x) < regLLValue f μ x ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          f (x, y) < regLLValue f μ x →
            barrierObj F f μ θ τ x (ySel x) ≤ barrierObj F f μ θ τ x y := by
      intro k
      have hkPos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rcases (Metric.nhds_basis_ball.frequently_iff.mp hFreqAll) (1 / ((k : ℝ) + 1)) hkPos with
        ⟨x, hxBall, hxProp⟩
      exact ⟨x, Metric.mem_ball.mp hxBall, hxProp⟩
    choose xSeq hxDist hxEps hxBall hxFeas hxMin using hSeq
    have hxTendsto : Tendsto xSeq atTop (𝓝 x₀) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      rcases exists_nat_gt (1 / δ) with ⟨N, hN⟩
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hk1 : (1 : ℝ) / δ < (k : ℝ) + 1 := by
        have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have hkPos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      exact (hxDist k).trans ((div_lt_comm₀ hδ hkPos).mp hk1)
    rcases (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) Ry).tendsto_subseq hxBall with
      ⟨y₁, hy₁Ball, σ, hσMono, hy₁Tendsto⟩
    have hxσ : Tendsto (fun t ↦ xSeq (σ t)) atTop (𝓝 x₀) :=
      hxTendsto.comp hσMono.tendsto_atTop
    have hSlackTendsto :
        Tendsto (fun t ↦ regLLValue f μ (xSeq (σ t)) - f (xSeq (σ t), ySel (xSeq (σ t))))
          atTop (𝓝 (regLLValue f μ x₀ - f (x₀, y₁))) :=
      (hRegCont.tendsto.comp hxσ).sub
        (hf.continuous.continuousAt.tendsto.comp (hxσ.prodMk_nhds hy₁Tendsto))
    have hSlackNonneg : 0 ≤ regLLValue f μ x₀ - f (x₀, y₁) :=
      ge_of_tendsto hSlackTendsto
        (Eventually.of_forall fun t ↦ sub_nonneg.mpr (hxFeas (σ t)).le)
    have hSlack₀ : 0 < regLLValue f μ x₀ - f (x₀, y₀) := sub_pos.mpr hy₀Feas
    have hSlack₀Tendsto :
        Tendsto (fun t ↦ regLLValue f μ (xSeq (σ t)) - f (xSeq (σ t), y₀))
          atTop (𝓝 (regLLValue f μ x₀ - f (x₀, y₀))) :=
      (hRegCont.tendsto.comp hxσ).sub
        (hf.continuous.continuousAt.tendsto.comp (hxσ.prodMk_nhds tendsto_const_nhds))
    have hEvFeas₀ : ∀ᶠ t in atTop, f (xSeq (σ t), y₀) < regLLValue f μ (xSeq (σ t)) :=
      (hSlack₀Tendsto.eventually (lt_mem_nhds hSlack₀)).mono fun _ h ↦ sub_pos.mp h
    have hObj₀Tendsto :
        Tendsto (fun t ↦ barrierObj F f μ θ τ (xSeq (σ t)) y₀)
          atTop (𝓝 (barrierObj F f μ θ τ x₀ y₀)) := by
      simp only [barrierObj_def]
      have hF0 := hF.continuous.continuousAt.tendsto.comp
        (hxσ.prodMk_nhds (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ y₀) atTop (𝓝 y₀)))
      have hLog0 := (Real.continuousAt_log hSlack₀.ne').tendsto.comp hSlack₀Tendsto
      exact (hF0.add tendsto_const_nhds).sub (tendsto_const_nhds.mul hLog0)
    -- If `regLLValue f μ x₀ - f (x₀, y₁) = 0`, `-τ * log(slack) → +∞`, contradicting `≤ obj(y₀)`
    have hSlack₁Pos : 0 < regLLValue f μ x₀ - f (x₀, y₁) := by
      refine lt_of_le_of_ne hSlackNonneg ?_
      intro hZero
      have hLogTendsto :
          Tendsto (fun t ↦
            Real.log (regLLValue f μ (xSeq (σ t)) - f (xSeq (σ t), ySel (xSeq (σ t)))))
            atTop atBot :=
        Real.tendsto_log_nhdsNE_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa [← hZero] using hSlackTendsto)
            (Eventually.of_forall fun t ↦ (sub_pos.mpr (hxFeas (σ t))).ne'))
      have hPenTendsto :
          Tendsto (fun t ↦
            -τ * Real.log (regLLValue f μ (xSeq (σ t)) - f (xSeq (σ t), ySel (xSeq (σ t)))))
            atTop atTop :=
        Filter.Tendsto.const_mul_atBot_of_neg (neg_lt_zero.mpr hτ) hLogTendsto
      have hFLow := (hF.continuous.continuousAt.tendsto.comp
        (hxσ.prodMk_nhds hy₁Tendsto)).eventually (lt_mem_nhds (sub_one_lt (F (x₀, y₁))))
      have hObjUp := hObj₀Tendsto.eventually (gt_mem_nhds (lt_add_one (barrierObj F f μ θ τ x₀ y₀)))
      have hPenBig := hPenTendsto.eventually
        (Filter.eventually_gt_atTop (barrierObj F f μ θ τ x₀ y₀ + 1 - (F (x₀, y₁) - 1)))
      rcases (hEvFeas₀.and (hFLow.and (hObjUp.and hPenBig))).exists with
        ⟨t, htFeas, htF, htObj, htPen⟩
      have hMinLe := hxMin (σ t) y₀ htFeas
      have hQuadNonneg : 0 ≤ (θ / 2) * ‖ySel (xSeq (σ t))‖ ^ 2 := by positivity
      dsimp only [Function.comp_apply] at htF
      simp only [barrierObj_def] at hMinLe htObj htPen
      linarith
    have hObj₁Tendsto :
        Tendsto (fun t ↦ barrierObj F f μ θ τ (xSeq (σ t)) (ySel (xSeq (σ t))))
          atTop (𝓝 (barrierObj F f μ θ τ x₀ y₁)) := by
      simp only [barrierObj_def]
      have hF1 := hF.continuous.continuousAt.tendsto.comp (hxσ.prodMk_nhds hy₁Tendsto)
      have hQ1 : Tendsto (fun t ↦ (θ / 2) * ‖ySel (xSeq (σ t))‖ ^ 2) atTop
          (𝓝 ((θ / 2) * ‖y₁‖ ^ 2)) :=
        tendsto_const_nhds.mul ((hy₁Tendsto.norm).pow 2)
      have hLog1 := (Real.continuousAt_log hSlack₁Pos.ne').tendsto.comp hSlackTendsto
      exact (hF1.add hQ1).sub (tendsto_const_nhds.mul hLog1)
    have hObjLe : barrierObj F f μ θ τ x₀ y₁ ≤ barrierObj F f μ θ τ x₀ y₀ := by
      refine le_of_tendsto_of_tendsto hObj₁Tendsto hObj₀Tendsto ?_
      exact hEvFeas₀.mono fun t htFeas ↦ hxMin (σ t) y₀ htFeas
    have hyEq : y₁ = y₀ := hy₀Unique y₁ hy₁Ball (sub_pos.mp hSlack₁Pos) hObjLe
    have hDistTendsto : Tendsto (fun t ↦ dist (ySel (xSeq (σ t))) y₀) atTop (𝓝 (dist y₁ y₀)) :=
      hy₁Tendsto.dist tendsto_const_nhds
    have hEpsLe : ε ≤ dist y₁ y₀ :=
      ge_of_tendsto hDistTendsto (Eventually.of_forall fun t ↦ hxEps (σ t))
    rw [hyEq, dist_self] at hEpsLe
    linarith
  -- Now establish differentiability of `v` at `x₀` via upper and lower bounds
  have hSlack₀ : 0 < regLLValue f μ x₀ - f (x₀, y₀) := sub_pos.mpr hy₀Feas
  have hBaseAt : HasGradientAt (fun x ↦ barrierObj F f μ θ τ x y₀)
      (partialGradX F x₀ y₀ +
        (τ / (regLLObj f μ x₀ z₀ - f (x₀, y₀))) •
          (partialGradX f x₀ y₀ - partialGradX f x₀ z₀)) x₀ := by
    have hFx := hasGradientAt_partialGradX (hF.differentiable one_ne_zero (x₀, y₀))
    have hfx := hasGradientAt_partialGradX (hf.differentiable one_ne_zero (x₀, y₀))
    have hDiffSub : HasGradientAt (fun x ↦ regLLValue f μ x - f (x, y₀))
        (partialGradX f x₀ z₀ - partialGradX f x₀ y₀) x₀ := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      exact hRegGrad.hasFDerivAt.sub hfx.hasFDerivAt
    have hLogFDeriv : HasFDerivAt (fun x ↦ Real.log (regLLValue f μ x - f (x, y₀)))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
          ((regLLValue f μ x₀ - f (x₀, y₀))⁻¹ •
            (partialGradX f x₀ z₀ - partialGradX f x₀ y₀))) x₀ := by
      rw [map_smul]
      exact hDiffSub.hasFDerivAt.log hSlack₀.ne'
    have hPen : HasGradientAt (fun x ↦ τ * Real.log (regLLValue f μ x - f (x, y₀)))
        (τ • ((regLLValue f μ x₀ - f (x₀, y₀))⁻¹ •
          (partialGradX f x₀ z₀ - partialGradX f x₀ y₀))) x₀ := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact hLogFDeriv.const_mul τ
    have hComb : HasGradientAt (fun x ↦ F (x, y₀) + (θ / 2) * ‖y₀‖ ^ 2 -
        τ * Real.log (regLLValue f μ x - f (x, y₀)))
        (partialGradX F x₀ y₀ -
          τ • ((regLLValue f μ x₀ - f (x₀, y₀))⁻¹ •
            (partialGradX f x₀ z₀ - partialGradX f x₀ y₀))) x₀ := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      exact (hFx.hasFDerivAt.add_const ((θ / 2) * ‖y₀‖ ^ 2)).sub hPen.hasFDerivAt
    have hFunEq : (fun x ↦ barrierObj F f μ θ τ x y₀) =
        (fun x ↦ F (x, y₀) + (θ / 2) * ‖y₀‖ ^ 2 -
          τ * Real.log (regLLValue f μ x - f (x, y₀))) :=
      funext fun x ↦ barrierObj_def F f μ θ τ x y₀
    have hGradEq :
        partialGradX F x₀ y₀ -
          τ • ((regLLValue f μ x₀ - f (x₀, y₀))⁻¹ •
            (partialGradX f x₀ z₀ - partialGradX f x₀ y₀)) =
        partialGradX F x₀ y₀ +
          (τ / (regLLObj f μ x₀ z₀ - f (x₀, y₀))) •
            (partialGradX f x₀ y₀ - partialGradX f x₀ z₀) := by
      rw [hRegVal₀, ← mul_smul, ← div_eq_mul_inv, sub_eq_add_neg, ← smul_neg, neg_sub]
    rw [hFunEq, ← hGradEq]
    exact hComb
  -- Lower bound via Mean Value Theorem on `F`, `f`, and `Real.log`
  let grad₀ : EuclideanSpace ℝ (Fin m) :=
    partialGradX F x₀ y₀ +
      (τ / (regLLObj f μ x₀ z₀ - f (x₀, y₀))) •
        (partialGradX f x₀ y₀ - partialGradX f x₀ z₀)
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hBaseFDeriv := hasFDerivAt_iff_isLittleO_nhds_zero.mp
    (hasGradientAt_iff_hasFDerivAt.mp hBaseAt)
  have hBaseLittleO := (Asymptotics.isLittleO_iff.mp hBaseFDeriv) hε
  -- Local Lipschitz / MVT neighborhoods for `F` and `f` near `(x₀, y₀)`
  let DxF : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun p ↦
    (fderiv ℝ F p).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
  let Dxf : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun p ↦
    (fderiv ℝ f p).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
  have hDxFCont : ContinuousAt DxF (x₀, y₀) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ℝ).flip
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin n)))).continuous.continuousAt.comp
      (hF.continuous_fderiv one_ne_zero).continuousAt
  have hDxfCont : ContinuousAt Dxf (x₀, y₀) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ℝ).flip
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin n)))).continuous.continuousAt.comp
      (hf.continuous_fderiv one_ne_zero).continuousAt
  let s₀ : ℝ := regLLObj f μ x₀ z₀ - f (x₀, y₀)
  have hs₀ : 0 < s₀ := by dsimp only [s₀]; linarith [hRegVal₀, hSlack₀]
  let Mf : ℝ := ‖Dxf (x₀, y₀)‖ + 1
  have hMf : 0 < Mf := by positivity
  let η : ℝ :=
    min (min (ε / 4) (1 / 2))
      ((s₀ ^ 2 * ε) / (8 * τ * (Mf + ‖partialGradX f x₀ z₀‖ + s₀ + 1)))
  have hη : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨r₁, hr₁, hBallF⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hDxFCont.tendsto (Metric.closedBall_mem_nhds (DxF (x₀, y₀)) hη))
  obtain ⟨r₂, hr₂, hBallf⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hDxfCont.tendsto (Metric.closedBall_mem_nhds (Dxf (x₀, y₀)) hη))
  have hSlackYSel₀ : Tendsto (fun x ↦ regLLValue f μ x₀ - f (x₀, ySel x)) (𝓝 x₀) (𝓝 s₀) := by
    have hEq : s₀ = regLLValue f μ x₀ - f (x₀, y₀) := by dsimp only [s₀]; rw [hRegVal₀]
    rw [hEq]
    exact tendsto_const_nhds.sub
      (hf.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hySelTendsto))
  have hSlackYSelX : Tendsto (fun x ↦ regLLValue f μ x - f (x, ySel x)) (𝓝 x₀) (𝓝 s₀) := by
    have hEq : s₀ = regLLValue f μ x₀ - f (x₀, y₀) := by dsimp only [s₀]; rw [hRegVal₀]
    rw [hEq]
    exact hRegCont.tendsto.sub
      (hf.continuous.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds hySelTendsto))
  have hSlackY₀X : Tendsto (fun x ↦ regLLValue f μ x - f (x, y₀)) (𝓝 x₀) (𝓝 s₀) := by
    have hEq : s₀ = regLLValue f μ x₀ - f (x₀, y₀) := by dsimp only [s₀]; rw [hRegVal₀]
    rw [hEq]
    exact hRegCont.tendsto.sub
      (hf.continuous.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds))
  have hRegDiffLittleO := (Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp
      (hasGradientAt_iff_hasFDerivAt.mp hRegGrad))) hη
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let δa : ℝ := (s₀ ^ 2 * ε) / (4 * τ * (Mf + ‖partialGradX f x₀ z₀‖ + s₀ + 1))
  have hδa : 0 < δa := by positivity
  have hEvX : ∀ᶠ x in 𝓝 x₀,
      v x = barrierObj F f μ θ τ x (ySel x) ∧
      x ∈ Metric.ball x₀ r ∧
      ySel x ∈ Metric.ball y₀ r ∧
      s₀ / 2 < regLLValue f μ x₀ - f (x₀, ySel x) ∧
      s₀ / 2 < regLLValue f μ x - f (x, ySel x) ∧
      |(regLLValue f μ x₀ - f (x₀, ySel x)) - s₀| ≤ δa ∧
      0 < regLLValue f μ x - f (x, y₀) ∧
      ∀ y : EuclideanSpace ℝ (Fin n),
        f (x, y) < regLLValue f μ x →
          barrierObj F f μ θ τ x (ySel x) ≤ barrierObj F f μ θ τ x y := by
    have h1 := hvEqSel
    have h2 : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.ball x₀ r := Metric.ball_mem_nhds x₀ hr
    have h3 : ∀ᶠ x in 𝓝 x₀, ySel x ∈ Metric.ball y₀ r := hySelTendsto (Metric.ball_mem_nhds y₀ hr)
    have h4 : ∀ᶠ x in 𝓝 x₀, s₀ / 2 < regLLValue f μ x₀ - f (x₀, ySel x) :=
      hSlackYSel₀.eventually (lt_mem_nhds (half_lt_self hs₀))
    have h5 : ∀ᶠ x in 𝓝 x₀, s₀ / 2 < regLLValue f μ x - f (x, ySel x) :=
      hSlackYSelX.eventually (lt_mem_nhds (half_lt_self hs₀))
    have h6 : ∀ᶠ x in 𝓝 x₀, |(regLLValue f μ x₀ - f (x₀, ySel x)) - s₀| ≤ δa := by
      have hTend : Tendsto (fun x ↦ |(regLLValue f μ x₀ - f (x₀, ySel x)) - s₀|) (𝓝 x₀) (𝓝 0) := by
        simpa using (hSlackYSel₀.sub (tendsto_const_nhds (x := s₀))).abs
      exact (hTend.eventually (gt_mem_nhds hδa)).mono fun _ h ↦ h.le
    have h7 : ∀ᶠ x in 𝓝 x₀, 0 < regLLValue f μ x - f (x, y₀) :=
      hSlackY₀X.eventually (lt_mem_nhds hs₀)
    have h8 : ∀ᶠ x in 𝓝 x₀, ∀ y : EuclideanSpace ℝ (Fin n),
        f (x, y) < regLLValue f μ x →
          barrierObj F f μ θ τ x (ySel x) ≤ barrierObj F f μ θ τ x y :=
      hySelBound.mono fun _ h ↦ h.2.2
    exact h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and h8))))))
  have hMap : Tendsto (fun h : EuclideanSpace ℝ (Fin m) ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by
    simpa using ((tendsto_const_nhds (x := x₀)).add
      (tendsto_id : Tendsto id (𝓝 (0 : EuclideanSpace ℝ (Fin m))) (𝓝 0)))
  have hShifted := hMap hEvX
  filter_upwards [hBaseLittleO, hRegDiffLittleO, hShifted] with
    h hBase hRegO ⟨hvSel, hxBall, hyBall, hsLow₀, hsLowX, haDiffS₀, hFeasY₀, hyMinX⟩
  dsimp only at hvSel hxBall hyBall hsLow₀ hsLowX haDiffS₀ hFeasY₀ hyMinX
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · -- Lower bound via Mean Value Theorem on `F`, `f`, and concavity of `Real.log`
    have hFeas₀ : f (x₀, ySel (x₀ + h)) < regLLValue f μ x₀ := by linarith
    have hv₀Le : v x₀ ≤ barrierObj F f μ θ τ x₀ (ySel (x₀ + h)) := by
      rw [hv₀]
      exact hy₀Min (ySel (x₀ + h)) hFeas₀
    have hFMvt :
        |F (x₀ + h, ySel (x₀ + h)) - F (x₀, ySel (x₀ + h)) - DxF (x₀, y₀) h| ≤ η * ‖h‖ := by
      let ψF : EuclideanSpace ℝ (Fin m) → ℝ :=
        fun x' ↦ F (x', ySel (x₀ + h)) - DxF (x₀, y₀) x'
      have hDeriv : ∀ x' ∈ Metric.ball x₀ r,
          HasFDerivWithinAt ψF (DxF (x', ySel (x₀ + h)) - DxF (x₀, y₀))
            (Metric.ball x₀ r) x' := by
        intro x' hx'
        have hPair : HasFDerivAt (fun z ↦ (z, ySel (x₀ + h)))
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m))
              (EuclideanSpace ℝ (Fin n))) x' :=
          (hasFDerivAt_id x').prodMk (hasFDerivAt_const (ySel (x₀ + h)) x')
        have hAt : HasFDerivAt (fun z ↦ F (z, ySel (x₀ + h))) (DxF (x', ySel (x₀ + h))) x' :=
          (hF.differentiable one_ne_zero (x', ySel (x₀ + h))).hasFDerivAt.comp x' hPair
        exact (hAt.sub (DxF (x₀, y₀)).hasFDerivAt).hasFDerivWithinAt
      have hNorm : ∀ x' ∈ Metric.ball x₀ r, ‖DxF (x', ySel (x₀ + h)) - DxF (x₀, y₀)‖ ≤ η := by
        intro x' hx'
        have hx'1 := Metric.ball_subset_ball (min_le_left _ _) hx'
        have hy'1 := Metric.ball_subset_ball (min_le_left _ _) hyBall
        have hProdMem : (x', ySel (x₀ + h)) ∈ Metric.ball (x₀, y₀) r₁ :=
          Metric.mem_ball.mpr (max_lt (Metric.mem_ball.mp hx'1) (Metric.mem_ball.mp hy'1))
        have hMem := hBallF hProdMem
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hMem
      have hBound := (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hDeriv hNorm (Metric.mem_ball_self hr) hxBall
      have hSimp : ψF (x₀ + h) - ψF x₀ =
          F (x₀ + h, ySel (x₀ + h)) - F (x₀, ySel (x₀ + h)) - DxF (x₀, y₀) h := by
        simp only [ψF, map_add]; ring
      rw [Real.norm_eq_abs, add_sub_cancel_left, hSimp] at hBound
      exact hBound
    have hfMvt :
        |f (x₀ + h, ySel (x₀ + h)) - f (x₀, ySel (x₀ + h)) - Dxf (x₀, y₀) h| ≤ η * ‖h‖ := by
      let ψf : EuclideanSpace ℝ (Fin m) → ℝ :=
        fun x' ↦ f (x', ySel (x₀ + h)) - Dxf (x₀, y₀) x'
      have hDeriv : ∀ x' ∈ Metric.ball x₀ r,
          HasFDerivWithinAt ψf (Dxf (x', ySel (x₀ + h)) - Dxf (x₀, y₀))
            (Metric.ball x₀ r) x' := by
        intro x' hx'
        have hPair : HasFDerivAt (fun z ↦ (z, ySel (x₀ + h)))
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m))
              (EuclideanSpace ℝ (Fin n))) x' :=
          (hasFDerivAt_id x').prodMk (hasFDerivAt_const (ySel (x₀ + h)) x')
        have hAt : HasFDerivAt (fun z ↦ f (z, ySel (x₀ + h))) (Dxf (x', ySel (x₀ + h))) x' :=
          (hf.differentiable one_ne_zero (x', ySel (x₀ + h))).hasFDerivAt.comp x' hPair
        exact (hAt.sub (Dxf (x₀, y₀)).hasFDerivAt).hasFDerivWithinAt
      have hNorm : ∀ x' ∈ Metric.ball x₀ r, ‖Dxf (x', ySel (x₀ + h)) - Dxf (x₀, y₀)‖ ≤ η := by
        intro x' hx'
        have hx'2 := Metric.ball_subset_ball (min_le_right _ _) hx'
        have hy'2 := Metric.ball_subset_ball (min_le_right _ _) hyBall
        have hProdMem : (x', ySel (x₀ + h)) ∈ Metric.ball (x₀, y₀) r₂ :=
          Metric.mem_ball.mpr (max_lt (Metric.mem_ball.mp hx'2) (Metric.mem_ball.mp hy'2))
        have hMem := hBallf hProdMem
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hMem
      have hBound := (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hDeriv hNorm (Metric.mem_ball_self hr) hxBall
      have hSimp : ψf (x₀ + h) - ψf x₀ =
          f (x₀ + h, ySel (x₀ + h)) - f (x₀, ySel (x₀ + h)) - Dxf (x₀, y₀) h := by
        simp only [ψf, map_add]; ring
      rw [Real.norm_eq_abs, add_sub_cancel_left, hSimp] at hBound
      exact hBound
    set a : ℝ := regLLValue f μ x₀ - f (x₀, ySel (x₀ + h))
    set b : ℝ := regLLValue f μ (x₀ + h) - f (x₀ + h, ySel (x₀ + h))
    have ha : 0 < a := by dsimp only [a]; linarith
    have hb : 0 < b := by dsimp only [b]; linarith
    have hLogConcave : Real.log b - Real.log a ≤ (b - a) / a := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
      rw [Real.log_div hb.ne' ha.ne'] at h1
      have h2 : b / a - 1 = (b - a) / a := by field_simp
      linarith
    have hEta1 : η ≤ ε / 4 :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hEtaHalf : η ≤ 1 / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hEta3 : η ≤ (s₀ * ε) / (8 * τ) := by
      have h2 : η ≤ (s₀ ^ 2 * ε) / (8 * τ * (Mf + ‖partialGradX f x₀ z₀‖ + s₀ + 1)) :=
        min_le_right _ _
      have hC : s₀ ≤ Mf + ‖partialGradX f x₀ z₀‖ + s₀ + 1 := by
        have := norm_nonneg (Dxf (x₀, y₀))
        have := norm_nonneg (partialGradX f x₀ z₀)
        dsimp only [Mf]
        linarith
      have hDiv : (s₀ ^ 2 * ε) / (8 * τ * (Mf + ‖partialGradX f x₀ z₀‖ + s₀ + 1)) ≤
          (s₀ * ε) / (8 * τ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          s₀ ^ 2 * ε * (8 * τ) = (s₀ * ε * (8 * τ)) * s₀ := by ring
          _ ≤ (s₀ * ε * (8 * τ)) * (Mf + ‖partialGradX f x₀ z₀‖ + s₀ + 1) :=
            mul_le_mul_of_nonneg_left hC (by positivity)
          _ = s₀ * ε * (8 * τ * (Mf + ‖partialGradX f x₀ z₀‖ + s₀ + 1)) := by ring
      exact h2.trans hDiv
    let dLin : ℝ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (partialGradX f x₀ z₀)) h -
        Dxf (x₀, y₀) h
    have hRegAbs : |regLLValue f μ (x₀ + h) - regLLValue f μ x₀ -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (partialGradX f x₀ z₀)) h| ≤
        η * ‖h‖ := by
      simpa [Real.norm_eq_abs] using hRegO
    have hbaDiffEst : |b - a - dLin| ≤ 2 * η * ‖h‖ := by
      have hEq : b - a - dLin =
          (regLLValue f μ (x₀ + h) - regLLValue f μ x₀ -
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (partialGradX f x₀ z₀)) h) -
          (f (x₀ + h, ySel (x₀ + h)) - f (x₀, ySel (x₀ + h)) - Dxf (x₀, y₀) h) := by
        dsimp only [a, b, dLin]; ring
      rw [hEq]
      calc
        |_ - _| ≤ |regLLValue f μ (x₀ + h) - regLLValue f μ x₀ -
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (partialGradX f x₀ z₀)) h| +
            |f (x₀ + h, ySel (x₀ + h)) - f (x₀, ySel (x₀ + h)) - Dxf (x₀, y₀) h| := abs_sub _ _
        _ ≤ η * ‖h‖ + η * ‖h‖ := add_le_add hRegAbs hfMvt
        _ = 2 * η * ‖h‖ := by ring
    have hdLinBound : |dLin| ≤ (‖partialGradX f x₀ z₀‖ + ‖Dxf (x₀, y₀)‖) * ‖h‖ := by
      dsimp only [dLin]
      calc
        |_ - _| ≤ |(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
            (partialGradX f x₀ z₀)) h| + |Dxf (x₀, y₀) h| := abs_sub _ _
        _ ≤ ‖partialGradX f x₀ z₀‖ * ‖h‖ + ‖Dxf (x₀, y₀)‖ * ‖h‖ := by
            rw [InnerProductSpace.toDual_apply_apply]
            exact add_le_add (abs_real_inner_le_norm _ _) ((Dxf (x₀, y₀)).le_opNorm h)
        _ = (‖partialGradX f x₀ z₀‖ + ‖Dxf (x₀, y₀)‖) * ‖h‖ := by ring
    have hbaLinear : |b - a| ≤ (Mf + ‖partialGradX f x₀ z₀‖ + s₀ + 1) * ‖h‖ := by
      have hTri : |b - a| ≤ |b - a - dLin| + |dLin| := by
        simpa using abs_add_le (b - a - dLin) dLin
      have h2Eta : 2 * η ≤ 1 := by linarith
      have h2EtaNorm : 2 * η * ‖h‖ ≤ 1 * ‖h‖ :=
        mul_le_mul_of_nonneg_right h2Eta (norm_nonneg h)
      have hCoef : 1 + (‖partialGradX f x₀ z₀‖ + ‖Dxf (x₀, y₀)‖) ≤
          Mf + ‖partialGradX f x₀ z₀‖ + s₀ + 1 := by
        dsimp only [Mf]
        linarith
      have hCoefNorm : (1 + (‖partialGradX f x₀ z₀‖ + ‖Dxf (x₀, y₀)‖)) * ‖h‖ ≤
          (Mf + ‖partialGradX f x₀ z₀‖ + s₀ + 1) * ‖h‖ :=
        mul_le_mul_of_nonneg_right hCoef (norm_nonneg h)
      linarith [hTri, hbaDiffEst, hdLinBound, h2EtaNorm, hCoefNorm]
    have hRatioDiff : |(b - a) / a - (b - a) / s₀| ≤ (ε / (2 * τ)) * ‖h‖ := by
      have hId : (b - a) / a - (b - a) / s₀ = ((b - a) * (s₀ - a)) / (a * s₀) := by
        field_simp
      rw [hId, abs_div, abs_mul, abs_of_pos (mul_pos ha hs₀)]
      have haS₀' : |s₀ - a| ≤ δa := by simpa [abs_sub_comm] using haDiffS₀
      have hNum : |b - a| * |s₀ - a| ≤
          ((Mf + ‖partialGradX f x₀ z₀‖ + s₀ + 1) * ‖h‖) * δa :=
        mul_le_mul hbaLinear haS₀' (abs_nonneg _) (by positivity)
      have hDen : (s₀ / 2) * s₀ ≤ a * s₀ :=
        mul_le_mul_of_nonneg_right hsLow₀.le hs₀.le
      calc
        (|b - a| * |s₀ - a|) / (a * s₀)
          ≤ (((Mf + ‖partialGradX f x₀ z₀‖ + s₀ + 1) * ‖h‖) * δa) / ((s₀ / 2) * s₀) :=
            div_le_div₀ (by positivity) hNum (by positivity) hDen
        _ = (ε / (2 * τ)) * ‖h‖ := by
            dsimp only [δa]
            have hCpos : 0 < Mf + ‖partialGradX f x₀ z₀‖ + s₀ + 1 := by positivity
            field_simp
            ring
    have hLinearDiff : |(b - a) / s₀ - dLin / s₀| ≤ (ε / (4 * τ)) * ‖h‖ := by
      rw [← sub_div, abs_div, abs_of_pos hs₀]
      have hBound : |b - a - dLin| / s₀ ≤ (2 * η * ‖h‖) / s₀ :=
        div_le_div_of_nonneg_right hbaDiffEst hs₀.le
      have hEtaS₀ : (2 * η) / s₀ ≤ ε / (4 * τ) := by
        have h3' : η * (8 * τ) ≤ s₀ * ε := (le_div_iff₀ (by positivity)).mp hEta3
        rw [div_le_div_iff₀ hs₀ (by positivity)]
        linarith [show 2 * η * (4 * τ) = η * (8 * τ) by ring, show ε * s₀ = s₀ * ε by ring]
      calc
        |b - a - dLin| / s₀ ≤ (2 * η * ‖h‖) / s₀ := hBound
        _ = ((2 * η) / s₀) * ‖h‖ := by ring
        _ ≤ (ε / (4 * τ)) * ‖h‖ := mul_le_mul_of_nonneg_right hEtaS₀ (norm_nonneg h)
    have hLogUpper : Real.log b - Real.log a ≤ dLin / s₀ + (3 * ε / (4 * τ)) * ‖h‖ := by
      have h1 : (b - a) / a - (b - a) / s₀ ≤ (ε / (2 * τ)) * ‖h‖ := (abs_le.mp hRatioDiff).2
      have h2 : (b - a) / s₀ - dLin / s₀ ≤ (ε / (4 * τ)) * ‖h‖ := (abs_le.mp hLinearDiff).2
      have h34 : (ε / (2 * τ)) * ‖h‖ + (ε / (4 * τ)) * ‖h‖ = (3 * ε / (4 * τ)) * ‖h‖ := by ring
      linarith [hLogConcave, h1, h2, h34]
    have hTauMul :
        τ * (Real.log b - Real.log a) ≤ τ * (dLin / s₀) + (3 * ε / 4) * ‖h‖ := by
      have h1 := mul_le_mul_of_nonneg_left hLogUpper hτ.le
      have h2 : τ * (dLin / s₀ + (3 * ε / (4 * τ)) * ‖h‖) =
          τ * (dLin / s₀) + (3 * ε / 4) * ‖h‖ := by
        field_simp
      linarith
    have hFLower :
        DxF (x₀, y₀) h - η * ‖h‖ ≤ F (x₀ + h, ySel (x₀ + h)) - F (x₀, ySel (x₀ + h)) := by
      linarith [(abs_le.mp hFMvt).1]
    have hQuadNonneg : 0 ≤ (θ / 2) * ‖ySel (x₀ + h)‖ ^ 2 := by positivity
    have hGradEval :
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) grad₀) h =
          DxF (x₀, y₀) h - τ * (dLin / s₀) := by
      have hIp1 :
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (partialGradX F x₀ y₀)) h =
            DxF (x₀, y₀) h := by
        rw [InnerProductSpace.toDual_apply_apply]
        exact inner_partialGradX_eq_fderiv (hF.differentiable one_ne_zero (x₀, y₀)) h
      have hIp2 :
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
            (partialGradX f x₀ y₀ - partialGradX f x₀ z₀)) h = -dLin := by
        rw [InnerProductSpace.toDual_apply_apply, inner_sub_left,
          inner_partialGradX_eq_fderiv (hf.differentiable one_ne_zero (x₀, y₀)) h,
          inner_partialGradX_eq_fderiv (hf.differentiable one_ne_zero (x₀, z₀)) h]
        dsimp only [dLin, Dxf]
        rw [InnerProductSpace.toDual_apply_apply,
          inner_partialGradX_eq_fderiv (hf.differentiable one_ne_zero (x₀, z₀)) h]
        ring
      dsimp only [grad₀, s₀]
      rw [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hIp1, hIp2]
      ring
    have hObjDiff :
        v (x₀ + h) - v x₀ ≥
          (F (x₀ + h, ySel (x₀ + h)) - F (x₀, ySel (x₀ + h))) -
            τ * (Real.log b - Real.log a) := by
      have h1 : v (x₀ + h) =
          F (x₀ + h, ySel (x₀ + h)) + (θ / 2) * ‖ySel (x₀ + h)‖ ^ 2 - τ * Real.log b := by
        rw [hvSel, barrierObj_def]
      have h2 : v x₀ ≤ F (x₀, ySel (x₀ + h)) + (θ / 2) * ‖ySel (x₀ + h)‖ ^ 2 - τ * Real.log a := by
        rw [← barrierObj_def]
        exact hv₀Le
      linarith
    have hEtaNorm : η * ‖h‖ ≤ (ε / 4) * ‖h‖ :=
      mul_le_mul_of_nonneg_right hEta1 (norm_nonneg h)
    linarith [hObjDiff, hFLower, hTauMul, hGradEval, hEtaNorm]
  · -- Upper bound directly from `v (x₀ + h) ≤ barrierObj F f μ θ τ (x₀ + h) y₀`
    have hvLe : v (x₀ + h) ≤ barrierObj F f μ θ τ (x₀ + h) y₀ := by
      have hFeas : f (x₀ + h, y₀) < regLLValue f μ (x₀ + h) := sub_pos.mp hFeasY₀
      have hMin := hyMinX y₀ hFeas
      linarith [hvSel]
    have hNormEq :
        ‖barrierObj F f μ θ τ (x₀ + h) y₀ - barrierObj F f μ θ τ x₀ y₀ -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) grad₀) h‖ =
        |barrierObj F f μ θ τ (x₀ + h) y₀ - barrierObj F f μ θ τ x₀ y₀ -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) grad₀) h| :=
      Real.norm_eq_abs _
    have hUpper : barrierObj F f μ θ τ (x₀ + h) y₀ - barrierObj F f μ θ τ x₀ y₀ -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) grad₀) h ≤ ε * ‖h‖ :=
      (abs_le.mp (hNormEq ▸ hBase)).2
    linarith [hvLe, hv₀, hUpper]

/-- Exact agreement between Proposition 1's gradient and
Algorithm 1's direction `bvfiGradApprox` when the inner subproblems are
solved to their exact minimizers $z^*_\mu(x)$ and $y^*_{\mu,\theta,\tau}(x)$. -/
theorem bvfiGradApprox_eq_gradient_formula
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (gradXF gradXf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m))
    (μ : ℝ × ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y z : EuclideanSpace ℝ (Fin n)) :
    bvfiGradApprox f gradXF gradXf τ (regLLObj f μ x z) x y z =
      gradXF x y +
        (τ / (regLLObj f μ x z - f (x, y))) • (gradXf x y - gradXf x z) :=
  bvfiGradApprox_def f gradXF gradXf τ (regLLObj f μ x z) x y z

end Proposition1

section UnifiedFramework

variable {m n : ℕ}

/-- **Unified gradient decomposition & EGBM chain rule**: for the $T$-step explicit trajectory
$y_T(x)$ defined by
$y_{t+1}(x) = \Phi_t(x, y_t(x))$, if $F$ and each $\Phi_t$ are differentiable along the
trajectory with partial derivatives $D_x \Phi_t, D_y \Phi_t$ and $D y_0(x) = J_0$, then
$D_x (F(x, y_T(x))) = D_x F(x, y_T(x)) + D_y F(x, y_T(x)) \circ J_T$, where
$J_{t+1} = D_x \Phi_t(x, y_t(x)) + D_y \Phi_t(x, y_t(x)) \circ J_t$. -/
@[nolint defsWithUnderscore]
def egbmJacobian
    (DΦx : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (DΦy : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Φ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (J₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)
  | 0 => J₀
  | t + 1 =>
      DΦx t x (egbmIterate Φ y₀ t x) +
        (DΦy t x (egbmIterate Φ y₀ t x)).comp (egbmJacobian DΦx DΦy Φ y₀ J₀ x t)

theorem egbm_iterate_hasFDerivAt
    {Φ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin m)}
    {J₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hy₀ : HasFDerivAt y₀ J₀ x)
    {DΦx : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {DΦy : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hΦ : ∀ t : ℕ, HasFDerivAt (Φ t)
      ((DΦx t x (egbmIterate Φ y₀ t x)).coprod (DΦy t x (egbmIterate Φ y₀ t x)))
      (x, egbmIterate Φ y₀ t x)) :
    ∀ T : ℕ, HasFDerivAt (egbmIterate Φ y₀ T) (egbmJacobian DΦx DΦy Φ y₀ J₀ x T) x
  | 0 => by
    have hEq : egbmIterate Φ y₀ 0 = y₀ := funext fun x' ↦ egbmIterate_zero Φ y₀ x'
    rw [hEq]
    exact hy₀
  | t + 1 => by
    have ih := egbm_iterate_hasFDerivAt hy₀ hΦ t
    have hPair : HasFDerivAt (fun x' ↦ (x', egbmIterate Φ y₀ t x'))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod
          (egbmJacobian DΦx DΦy Φ y₀ J₀ x t)) x :=
      (hasFDerivAt_id x).prodMk ih
    have hComp := (hΦ t).comp x hPair
    have hEq : egbmIterate Φ y₀ (t + 1) = fun x' ↦ Φ t (x', egbmIterate Φ y₀ t x') :=
      funext fun x' ↦ egbmIterate_succ Φ y₀ t x'
    rw [hEq]
    refine hComp.congr_fderiv ?_
    ext h
    simp [egbmJacobian]

theorem egbm_hasFDerivAt
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin m)}
    {J₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hy₀ : HasFDerivAt y₀ J₀ x)
    {DΦx : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {DΦy : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hΦ : ∀ t : ℕ, HasFDerivAt (Φ t)
      ((DΦx t x (egbmIterate Φ y₀ t x)).coprod (DΦy t x (egbmIterate Φ y₀ t x)))
      (x, egbmIterate Φ y₀ t x))
    (T : ℕ)
    {DFx : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    {DFy : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hF : HasFDerivAt F (DFx.coprod DFy) (x, egbmIterate Φ y₀ T x)) :
    HasFDerivAt (fun x' ↦ F (x', egbmIterate Φ y₀ T x'))
      (DFx + DFy.comp (egbmJacobian DΦx DΦy Φ y₀ J₀ x T)) x := by
  have hyT := egbm_iterate_hasFDerivAt hy₀ hΦ T
  have hPair : HasFDerivAt (fun x' ↦ (x', egbmIterate Φ y₀ T x'))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod
        (egbmJacobian DΦx DΦy Φ y₀ J₀ x T)) x :=
    (hasFDerivAt_id x).prodMk hyT
  have hComp := hF.comp x hPair
  refine hComp.congr_fderiv ?_
  ext h
  simp

/-- **IGBM implicit hypergradient identity**:
if $y^*(x)$ satisfies $g(x, y^*(x)) = 0$ identically near $x$ (where $g = \nabla_y f$), $y^*$ is
differentiable at $x$ with derivative $Dy^*(x)$, and $D_y g(x, y^*(x))$ is a continuous linear
equivalence, then $Dy^*(x) = -(D_y g)^{-1} \circ D_x g$ and
$D_x (F(x, y^*(x))) = D_x F - D_y F \circ (D_y g)^{-1} \circ D_x g$. -/
theorem igbm_hypergradient_eq
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin m)}
    {DyStar : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hyStar : HasFDerivAt yStar DyStar x)
    (hStationary : ∀ᶠ x' in 𝓝 x, g (x', yStar x') = 0)
    {Dgx : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (Dgy : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hg : HasFDerivAt g (Dgx.coprod (Dgy : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))) (x, yStar x))
    {DFx : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    {DFy : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hF : HasFDerivAt F (DFx.coprod DFy) (x, yStar x)) :
    DyStar = -((Dgy.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp Dgx) ∧
    HasFDerivAt (fun x' ↦ F (x', yStar x'))
      (DFx - DFy.comp ((Dgy.symm : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)).comp Dgx)) x := by
  have hPair : HasFDerivAt (fun x' ↦ (x', yStar x'))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod DyStar) x :=
    (hasFDerivAt_id x).prodMk hyStar
  have hgComp : HasFDerivAt (fun x' ↦ g (x', yStar x'))
      ((Dgx.coprod (Dgy : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod DyStar)) x :=
    hg.comp x hPair
  have hConst0 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin m) ↦ (0 : EuclideanSpace ℝ (Fin n)))
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) x :=
    hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin n)) x
  have hZeroDeriv : HasFDerivAt (fun x' ↦ g (x', yStar x')) 0 x :=
    hConst0.congr_of_eventuallyEq hStationary
  have hEq0 := hgComp.unique hZeroDeriv
  have hDy : DyStar =
      -((Dgy.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp Dgx) := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    have hApp := DFunLike.congr_fun hEq0 h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.coprod_apply,
      zero_apply, neg_apply] at hApp ⊢
    have hSolve : Dgy (DyStar h) = -Dgx h := eq_neg_of_add_eq_zero_right hApp
    calc
      DyStar h = Dgy.symm (Dgy (DyStar h)) := (Dgy.symm_apply_apply _).symm
      _ = Dgy.symm (-Dgx h) := by rw [hSolve]
      _ = -Dgy.symm (Dgx h) := map_neg _ _
  refine ⟨hDy, ?_⟩
  have hFComp := hF.comp x hPair
  rw [hDy] at hFComp
  refine hFComp.congr_fderiv ?_
  ext h
  simp [sub_eq_add_neg]

end UnifiedFramework

end Papers.arxiv_2106_07991
