module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taeyoung Lee, Molei Tao, Melvin Leok,
   "Variational Symplectic Accelerated Optimization on Lie Groups", arXiv:2103.14166,
   https://arxiv.org/abs/2103.14166. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.RiemannianGradient.AcceleratedBregman
public import Papers.arxiv_2103_14166.ExtendedContinuous
import PaperLib.Geometry.MetricLieGroup.LeftTrivialization
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Continuous-Time Bregman Dynamics on Lie Groups

Formalization of Section III.A of Taeyoung Lee, Molei Tao, and Melvin Leok, *Variational Symplectic
Accelerated Optimization on Lie Groups* (`arXiv:2103.14166v1`,
`CDC21.1.tex`, Section III.A): the Bregman Lagrangian, the
left-trivialized gradient, Proposition 2 (`\label{prop:EL_Breg}`) deriving the continuous Bregman
Euler–Lagrange equation (`\label{eqn:EL_Breg}`), the Riemannian left-invariant metric bridge, and
the $\mathcal{O}(t^{-p})$ convergence rate.

## Main declarations

* `Papers.«arxiv-2103.14166».bregmanLagrangian`, `leftTrivializedGrad`: continuous Bregman
  Lagrangian (`\label{eqn:BL}`) and left-trivialized objective gradient (`\label{eqn:grad}`).
* `Papers.«arxiv-2103.14166».SatisfiesBregmanEL`,
  `Papers.«arxiv-2103.14166».satisfiesContinuousEL_bregmanLagrangian_iff`: Proposition 2 Part 1,
  showing equivalence between `SatisfiesContinuousEL` for `bregmanLagrangian` and the reduced
  Bregman Euler–Lagrange equation (`\label{eqn:EL_Breg}`).
* `Papers.«arxiv-2103.14166».leftTrivializedGrad_eq_inner_mgradient`,
  `Papers.«arxiv-2103.14166».acceleration_eq_leftTrivialized_inertia`,
  `Papers.«arxiv-2103.14166».isRiemannianBregmanCurve_iff_satisfiesBregmanEL`: exact Riemannian
  left-invariant bridge identifying `SatisfiesBregmanEL` with `IsRiemannianBregmanCurve`.
* `Papers.«arxiv-2103.14166».bregmanEL_convergence_rate`,
  `Papers.«arxiv-2103.14166».bregmanEL_convergence_rate_of_sectionalCurvature_ge`,
  `Papers.«arxiv-2103.14166».bregmanEL_convergence_rate_of_sectionalCurvature_nonneg`,
  `Papers.«arxiv-2103.14166».bregmanEL_convergence_rate_of_inertia`: Proposition 2 Part 2,
  establishing pointwise and asymptotic $\mathcal{O}(t^{-p})$ convergence of $f(g(t)) - f(g^*)$.

## Source correspondence

In `CDC21.1.tex` (`arXiv:2103.14166v1`):
* `\label{eqn:BL}`, `\label{eqn:grad}` (lines 281–295): `bregmanLagrangian`,
  `leftTrivializedGrad`, `legendreTransform_bregmanLagrangian`,
  `leftTrivializedDiff_bregmanLagrangian`.
* `\label{prop:EL_Breg}`, `\label{eqn:EL_Breg}` (lines 296–321): `SatisfiesBregmanEL`,
  `satisfiesContinuousEL_bregmanLagrangian_iff`, `isRiemannianBregmanCurve_iff_satisfiesBregmanEL`,
  `bregmanEL_convergence_rate`, and its curvature and inertia specializations.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_14166

open Asymptotics Bundle CovariantDerivative Filter Function Manifold Metric Optimization Set
  TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Bregman Lagrangian, Legendre Transform, and Left-Trivialized Gradient -/

section BregmanLagrangianDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

variable (I) in
/-- Continuous-time Bregman Lagrangian on $G$ (`\label{eqn:BL}`, `CDC21.1.tex` lines 283–285):
$L(t, g, \xi) = \frac{t^{\lambda p + 1}}{2p}\langle\mathbf{J}(\xi), \xi\rangle -
C p t^{(\lambda + 1)p - 1} f(g)$. -/
def bregmanLagrangian
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G))
    (p C lam : ℝ) (f : G → ℝ) (t : ℝ) (g : G) (ξ : GroupLieAlgebra I G) : ℝ :=
  (t ^ (lam * p + 1) / (2 * p)) * J ξ ξ - C * p * t ^ ((lam + 1) * p - 1) * f g

theorem bregmanLagrangian_def
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G))
    (p C lam : ℝ) (f : G → ℝ) :
    bregmanLagrangian I J p C lam f = fun t g ξ ↦
      (t ^ (lam * p + 1) / (2 * p)) * J ξ ξ - C * p * t ^ ((lam + 1) * p - 1) * f g := by rfl

@[simp]
theorem bregmanLagrangian_apply
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G))
    (p C lam : ℝ) (f : G → ℝ) (t : ℝ) (g : G) (ξ : GroupLieAlgebra I G) :
    bregmanLagrangian I J p C lam f t g ξ =
      (t ^ (lam * p + 1) / (2 * p)) * J ξ ξ - C * p * t ^ ((lam + 1) * p - 1) * f g := by rfl

variable (I) in
/-- Left-trivialized gradient $\nabla_{\mathsf{L}} f(g) =
\mathsf{T}_e^* \mathsf{L}_g(\mathbf{D}_g f(g)) \in \mathfrak{g}^*$
(`CDC21.1.tex` line 293, `\label{eqn:grad}`). -/
def leftTrivializedGrad (f : G → ℝ) (g : G) : StrongDual ℝ (GroupLieAlgebra I G) :=
  leftTrivializedDiff I f g

theorem leftTrivializedGrad_def (f : G → ℝ) (g : G) :
    leftTrivializedGrad I f g = leftTrivializedDiff I f g := by rfl

@[simp]
theorem leftTrivializedGrad_apply (f : G → ℝ) (g : G) (η : GroupLieAlgebra I G) :
    leftTrivializedGrad I f g η = leftTrivializedDiff I f g η := by rfl

/-- Exact fiber derivative (Legendre transform) of `bregmanLagrangian` (`CDC21.1.tex` line 312):
for symmetric $\mathbf{J}$ and $p \ne 0$,
$\frac{\partial L}{\partial \xi}(t, g, \xi) = \frac{t^{\lambda p + 1}}{p}\mathbf{J}(\xi)$. -/
theorem legendreTransform_bregmanLagrangian
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hsymm : ∀ ξ ζ : GroupLieAlgebra I G, J ξ ζ = J ζ ξ)
    {p : ℝ} (hp : p ≠ 0) (C lam : ℝ) (f : G → ℝ) (t : ℝ) (g : G) (ξ : GroupLieAlgebra I G) :
    legendreTransform I (bregmanLagrangian I J p C lam f) t g ξ =
      (t ^ (lam * p + 1) / p) • J ξ := by
  have hfun : (fun v : E ↦ bregmanLagrangian I J p C lam f t g ((lieAlgEquivModel I G).symm v)) =
      fun v : E ↦ (t ^ (lam * p + 1) / (2 * p)) * J ((lieAlgEquivModel I G).symm v)
        ((lieAlgEquivModel I G).symm v) - C * p * t ^ ((lam + 1) * p - 1) * f g := by
    funext v; rfl
  have hquad := legendreTransform_inertia_quad hsymm (t ^ (lam * p + 1) / (2 * p))
    (C * p * t ^ ((lam + 1) * p - 1) * f g) t g ξ
  have hcoeff : 2 * (t ^ (lam * p + 1) / (2 * p)) = t ^ (lam * p + 1) / p := by
    field_simp [hp]
  rw [legendreTransform_def, hfun, ← legendreTransform_def (I := I)
    (fun _ _ ζ ↦ (t ^ (lam * p + 1) / (2 * p)) * J ζ ζ - C * p * t ^ ((lam + 1) * p - 1) * f g),
    hquad, hcoeff]

/-- Left-trivialized differential of `bregmanLagrangian` with respect to configuration $g$:
$\mathsf{T}_e^* \mathsf{L}_g(\mathbf{D}_g L) =
-C p t^{(\lambda + 1)p - 1} \nabla_{\mathsf{L}} f(g)$. -/
theorem leftTrivializedDiff_bregmanLagrangian
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G))
    (p C lam : ℝ) {f : G → ℝ} (t : ℝ) {g : G}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f g) (ξ : GroupLieAlgebra I G) :
    leftTrivializedDiff I (fun x ↦ bregmanLagrangian I J p C lam f t x ξ) g =
      -(C * p * t ^ ((lam + 1) * p - 1)) • leftTrivializedGrad I f g := by
  have hsub : (fun x : G ↦ bregmanLagrangian I J p C lam f t x ξ) =
      fun x : G ↦ (t ^ (lam * p + 1) / (2 * p)) * J ξ ξ -
        (C * p * t ^ ((lam + 1) * p - 1)) * f x := funext fun x ↦ by
    rw [bregmanLagrangian_apply]
  have hf_mul : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun x : G ↦ (C * p * t ^ ((lam + 1) * p - 1)) * f x) g :=
    hf.const_smul (C * p * t ^ ((lam + 1) * p - 1))
  rw [hsub, leftTrivializedDiff_sub mdifferentiableAt_const hf_mul, leftTrivializedDiff_const,
    zero_sub, leftTrivializedDiff_const_mul _ hf, leftTrivializedGrad_def, neg_smul]

/-- Time derivative of the inertia-momentum curve $\tau \mapsto \mathbf{J}(\xi(\tau))$ commutes
with $\mathbf{J}$. -/
theorem dualCurveDeriv_clm_comp
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G))
    {ξ : ℝ → GroupLieAlgebra I G} {t : ℝ}
    (hξ : DifferentiableAt ℝ (fun τ ↦ lieAlgEquivModel I G (ξ τ)) t) :
    dualCurveDeriv I (fun τ ↦ J (ξ τ)) t = J (lieAlgCurveDeriv I ξ t) := by
  have h := dualCurveDeriv_smul_clm (hasDerivAt_const t (1 : ℝ)) J hξ
  simpa only [one_smul, zero_smul, zero_add] using h

end BregmanLagrangianDefs

/-! ### 2. Proposition 2 (Part 1): Continuous-Time Bregman Euler–Lagrange Equation -/

section BregmanELPart1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable (I) in
/-- Continuous-time Bregman Euler–Lagrange equation (`\label{eqn:EL_Breg}`, `CDC21.1.tex` lines
299–302): $\dot g = g\xi$ and
$\frac{d}{dt}\mathbf{J}(\xi) + \frac{\lambda p + 1}{t}\mathbf{J}(\xi) -
\mathrm{ad}_\xi^* \mathbf{J}(\xi) + C p^2 t^{p - 2} \nabla_{\mathsf{L}} f(g) = 0$. -/
def SatisfiesBregmanEL
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G))
    (p C lam : ℝ) (f : G → ℝ) (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G) (S : Set ℝ) : Prop :=
  IsKinematicsCurve I g ξ S ∧
    ∀ t ∈ S,
      J (lieAlgCurveDeriv I ξ t) + ((lam * p + 1) / t) • J (ξ t) -
        dualInfAd I (ξ t) (J (ξ t)) + (C * p ^ 2 * t ^ (p - 2)) • leftTrivializedGrad I f (g t) =
        0

theorem satisfiesBregmanEL_def
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G))
    (p C lam : ℝ) (f : G → ℝ) (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G) (S : Set ℝ) :
    SatisfiesBregmanEL I J p C lam f g ξ S =
      (IsKinematicsCurve I g ξ S ∧
        ∀ t ∈ S,
          J (lieAlgCurveDeriv I ξ t) + ((lam * p + 1) / t) • J (ξ t) -
            dualInfAd I (ξ t) (J (ξ t)) +
            (C * p ^ 2 * t ^ (p - 2)) • leftTrivializedGrad I f (g t) = 0) := by rfl

@[simp]
theorem satisfiesBregmanEL_iff
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G))
    (p C lam : ℝ) (f : G → ℝ) (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G) (S : Set ℝ) :
    SatisfiesBregmanEL I J p C lam f g ξ S ↔
      IsKinematicsCurve I g ξ S ∧
        ∀ t ∈ S,
          J (lieAlgCurveDeriv I ξ t) + ((lam * p + 1) / t) • J (ξ t) -
            dualInfAd I (ξ t) (J (ξ t)) +
            (C * p ^ 2 * t ^ (p - 2)) • leftTrivializedGrad I f (g t) = 0 := by rfl

/-- **Proposition 2, Part 1 (`\label{prop:EL_Breg}`, `\label{eqn:EL_Breg}`, `CDC21.1.tex` lines
296–319)**: on any open time domain $S \subseteq (0, \infty)$ with $p \ne 0$, symmetric
$\mathbf{J}$, differentiable $\xi$ on $S$ (in model space), and differentiable $f$ along $g(S)$,
a pair $(g, \xi)$ satisfies the Euler–Lagrange equations for the Bregman Lagrangian
`bregmanLagrangian` if and only if it satisfies `SatisfiesBregmanEL`. -/
theorem satisfiesContinuousEL_bregmanLagrangian_iff
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hsymm : ∀ ξ ζ : GroupLieAlgebra I G, J ξ ζ = J ζ ξ)
    {p C lam : ℝ} (hp : p ≠ 0) {f : G → ℝ} {g : ℝ → G} {ξ : ℝ → GroupLieAlgebra I G}
    {S : Set ℝ} (hS : IsOpen S) (hS_pos : S ⊆ Ioi 0)
    (hξ : ∀ t ∈ S, DifferentiableAt ℝ (fun τ ↦ lieAlgEquivModel I G (ξ τ)) t)
    (hf : ∀ t ∈ S, MDifferentiableAt I 𝓘(ℝ, ℝ) f (g t)) :
    SatisfiesContinuousEL I (bregmanLagrangian I J p C lam f) g ξ S ↔
      SatisfiesBregmanEL I J p C lam f g ξ S := by
  rw [satisfiesContinuousEL_iff, satisfiesBregmanEL_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  have ht_pos : 0 < t := hS_pos ht
  have hα : HasDerivAt (fun τ : ℝ ↦ τ ^ (lam * p + 1) / p)
      (((lam * p + 1) * t ^ (lam * p)) / p) t := by
    have hrp : HasDerivAt (fun τ : ℝ ↦ τ ^ (lam * p + 1)) ((lam * p + 1) * t ^ (lam * p)) t := by
      simpa only [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (p := lam * p + 1) (Or.inl ht_pos.ne')
    exact hrp.div_const p
  have hev : dualCurveModel I
      (fun τ ↦ legendreTransform I (bregmanLagrangian I J p C lam f) τ (g τ) (ξ τ)) =ᶠ[𝓝 t]
      dualCurveModel I (fun τ ↦ (τ ^ (lam * p + 1) / p) • J (ξ τ)) := by
    filter_upwards [hS.mem_nhds ht] with τ _
    ext v
    rw [dualCurveModel_apply, dualCurveModel_apply,
      legendreTransform_bregmanLagrangian hsymm hp C lam f τ (g τ) (ξ τ)]
  have hd_eq : dualCurveDeriv I (fun τ ↦ legendreTransform I (bregmanLagrangian I J p C lam f) τ
        (g τ) (ξ τ)) t =
      (((lam * p + 1) * t ^ (lam * p)) / p) • J (ξ t) +
        (t ^ (lam * p + 1) / p) • J (lieAlgCurveDeriv I ξ t) := by
    rw [dualCurveDeriv_def, hev.deriv_eq, ← dualCurveDeriv_def]
    exact dualCurveDeriv_smul_clm hα J (hξ t ht)
  have hscale : t ^ (lam * p + 1) / p ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos ht_pos _).ne' hp
  have hcoeff_vel : (t ^ (lam * p + 1) / p) * ((lam * p + 1) / t) =
      ((lam * p + 1) * t ^ (lam * p)) / p := by
    have hpow : t ^ (lam * p + 1) = t ^ (lam * p) * t := by
      rw [Real.rpow_add ht_pos, Real.rpow_one]
    rw [hpow]
    field_simp [ht_pos.ne', hp]
  have hcoeff_grad : (t ^ (lam * p + 1) / p) * (C * p ^ 2 * t ^ (p - 2)) =
      C * p * t ^ ((lam + 1) * p - 1) := by
    have hpow : t ^ (lam * p + 1) * t ^ (p - 2) = t ^ ((lam + 1) * p - 1) := by
      rw [← Real.rpow_add ht_pos]
      congr 1
      ring
    calc (t ^ (lam * p + 1) / p) * (C * p ^ 2 * t ^ (p - 2))
        = (p ^ 2 / p) * C * (t ^ (lam * p + 1) * t ^ (p - 2)) := by ring
      _ = p * C * t ^ ((lam + 1) * p - 1) := by rw [pow_two, mul_div_cancel_right₀ p hp, hpow]
      _ = C * p * t ^ ((lam + 1) * p - 1) := by ring
  have hLHS : dualCurveDeriv I (fun τ ↦ legendreTransform I (bregmanLagrangian I J p C lam f) τ
          (g τ) (ξ τ)) t -
        dualInfAd I (ξ t) (legendreTransform I (bregmanLagrangian I J p C lam f) t (g t) (ξ t)) -
        leftTrivializedDiff I (fun x ↦ bregmanLagrangian I J p C lam f t x (ξ t)) (g t) =
      (t ^ (lam * p + 1) / p) •
        (J (lieAlgCurveDeriv I ξ t) + ((lam * p + 1) / t) • J (ξ t) -
          dualInfAd I (ξ t) (J (ξ t)) +
          (C * p ^ 2 * t ^ (p - 2)) • leftTrivializedGrad I f (g t)) := by
    rw [hd_eq, legendreTransform_bregmanLagrangian hsymm hp C lam f t (g t) (ξ t),
      leftTrivializedDiff_bregmanLagrangian J p C lam t (hf t ht) (ξ t), dualInfAd_smul_right,
      neg_smul, sub_neg_eq_add, smul_add, smul_sub, smul_add, smul_smul, smul_smul,
      hcoeff_vel, hcoeff_grad]
    abel
  rw [hLHS, smul_eq_zero, or_iff_right hscale]

end BregmanELPart1

/-! ### 3. Proposition 2 (Part 2): Riemannian Left-Invariant Bridge and $O(t^{-p})$ Convergence -/

section BregmanELPart2

section RegularityHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

private theorem differentiableAt_model_leftTrivializedVelocity_of_contMDiffAt
    {g : ℝ → G} {t : ℝ} (hg : ContMDiffAt 𝓘(ℝ, ℝ) I 2 g t) :
    DifferentiableAt ℝ (fun τ ↦ lieAlgEquivModel I G (leftTrivializedVelocity I g τ)) t := by
  obtain ⟨u, hu_open, htu, hgu⟩ :=
    (contMDiffWithinAt_univ.mpr hg).contMDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem, mem_univ, univ_inter] at hgu
  have hlift_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (curveVelocityLiftWithin I g u) u :=
    hgu.contMDiffOn_curveVelocityLiftWithin (m := 1) (by norm_num) hu_open.uniqueMDiffOn
  have hlift_ev : curveVelocityLiftWithin I g u =ᶠ[𝓝 t] curveVelocityLift I g := by
    filter_upwards [hu_open.mem_nhds htu] with τ hτ
    rw [curveVelocityLiftWithin_apply, curveVelocityLift_apply,
      curveVelocityWithin_of_mem_nhds (hu_open.mem_nhds hτ)]
  have hvel_lift : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (curveVelocityLift I g) t :=
    ((hlift_on.contMDiffAt (hu_open.mem_nhds htu)).congr_of_eventuallyEq
      hlift_ev.symm).mdifferentiableAt one_ne_zero
  have hg_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I g t := hg.mdifferentiableAt two_ne_zero
  have hinv_lift : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun τ : ℝ ↦ TotalSpace.mk' E (g τ)⁻¹ (0 : TangentSpace I (g τ)⁻¹)) t := by
    have hzero : ContMDiff I I.tangent ∞
        (fun x : G ↦ (TotalSpace.mk' E x 0 : TangentBundle I G)) :=
      contMDiff_zeroSection ℝ (TangentSpace I : G → Type _)
    exact ((hzero.comp (contMDiff_inv I ∞)).mdifferentiable (by simp) (g t)).comp t hg_mdiff
  have hmul : ContMDiff (I.tangent.prod I.tangent) I.tangent 1
      ((tangentMap% (fun p : G × G ↦ p.1 * p.2)) ∘
        (equivTangentBundleProd I G I G).symm) :=
    contMDiff_tangentMap_mul_prod (I := I) (G := G) (m := 1) (n := ∞) (by simp)
  let F : ℝ → TangentBundle I G :=
    fun τ ↦ TotalSpace.mk' E (1 : G) (leftTrivializedVelocity I g τ)
  have hF : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent F t := by
    refine ((hmul.mdifferentiable one_ne_zero _).comp t
        (hinv_lift.prodMk hvel_lift)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ ?_)
    have : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
    simp only [Function.comp_apply, F]
    rw [tangentMap_mul_prod_apply]
    simp only [map_zero, zero_add]
    have hproj : (curveVelocityLift I g τ).proj = g τ := curveVelocityLift_proj g τ
    have hsnd : (curveVelocityLift I g τ).2 = curveVelocity I g τ := curveVelocityLift_snd g τ
    have hmul_eq : (g τ)⁻¹ * (curveVelocityLift I g τ).proj = (1 : G) := by
      rw [hproj, inv_mul_cancel]
    refine TotalSpace.ext hmul_eq.symm ?_
    rw [leftTrivializedVelocity_def]
    exact hproj ▸ hsnd ▸ HEq.rfl
  have hcoord : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun τ ↦ (trivializationAt E (TangentSpace I) (1 : G) (F τ)).2) t :=
    ((mdifferentiableAt_totalSpace I F).mp hF).2
  have hval : (fun τ ↦ (trivializationAt E (TangentSpace I) (1 : G) (F τ)).2) =
      fun τ ↦ tangentSpaceCastModel I (1 : G) (leftTrivializedVelocity I g τ) := by
    funext τ
    have h := Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt E (TangentSpace I) (1 : G)) (mem_baseSet_trivializationAt E _ (1 : G))
      (leftTrivializedVelocity I g τ)
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
      (mem_chart_source H (1 : G))] at h
    have hcore : ((tangentBundleCore I G).coordChange (achart H (1 : G)) (achart H (1 : G))
        (1 : G) (leftTrivializedVelocity I g τ)) =
        tangentSpaceCastModel I (1 : G) (leftTrivializedVelocity I g τ) :=
      (tangentBundleCore I G).coordChange_self _ _ (mem_chart_source H (1 : G)) _
    exact (hcore.symm.trans h).symm
  rw [hval] at hcoord
  have hcast_diff :
      DifferentiableAt ℝ (fun τ ↦ tangentSpaceCastModel I (1 : G) (leftTrivializedVelocity I g τ))
        t :=
    mdifferentiableAt_iff_differentiableAt.mp hcoord
  let e : E →L[ℝ] E :=
    (lieAlgEquivModel I G).toContinuousLinearMap.comp
      (tangentSpaceCastModel I (1 : G)).symm.toContinuousLinearMap
  exact (e.differentiableAt.comp t hcast_diff).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by
      simp only [Function.comp_apply, e, ContinuousLinearMap.coe_comp,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply])

end RegularityHelper

section RiemannianBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]

local instance instLieGroupThreeBridge : LieGroup I 3 G :=
  LieGroup.of_le (m := 3) (n := ∞) (by norm_num)

attribute [local instance] LieAlgebra.normedLieRingTangentSpaceOne
  LieAlgebra.innerProductLieAlgebraTangentSpaceOne LieAlgebra.finiteDimensionalTangentSpaceOne

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : G ↦ TangentSpace I x)] in
private theorem differentiableAt_leftTrivializedVelocity_of_contMDiffAt
    {g : ℝ → G} {t : ℝ} (hg : ContMDiffAt 𝓘(ℝ, ℝ) I 2 g t) :
    DifferentiableAt ℝ (leftTrivializedVelocity I g) t := by
  have hm := differentiableAt_model_leftTrivializedVelocity_of_contMDiffAt hg
  refine ((lieAlgEquivModel I G).symm.toContinuousLinearMap.differentiableAt.comp t
      hm).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
  exact (lieAlgEquivModel_symm_apply_lieAlgEquivModel (leftTrivializedVelocity I g τ)).symm

/-- Time derivative `lieAlgCurveDeriv` agrees with the ordinary derivative when the Lie-algebra
curve takes values in a normed tangent space `TangentSpace I (1 : G)` via `RiemannianBundle`. -/
theorem lieAlgCurveDeriv_eq_deriv {ξ : ℝ → GroupLieAlgebra I G} {t : ℝ}
    (hξ : DifferentiableAt ℝ ξ t) :
    lieAlgCurveDeriv I ξ t = deriv ξ t := by
  have hcomp : HasDerivAt (fun τ ↦ lieAlgEquivModel I G (ξ τ))
      (lieAlgEquivModel I G (deriv ξ t)) t :=
    (lieAlgEquivModel I G).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hξ.hasDerivAt
  rw [lieAlgCurveDeriv_def, hcomp.deriv, lieAlgEquivModel_symm_apply_lieAlgEquivModel]

omit [RiemannianBundle (fun x : G ↦ TangentSpace I x)] in
/-- Equivalence between `SatisfiesBregmanEL` for a general differentiable velocity curve `ξ`
satisfying kinematics on a `UniqueDiffOn` set `S` and `SatisfiesBregmanEL` for the canonical
`leftTrivializedVelocity I g`. -/
theorem satisfiesBregmanEL_iff_leftTrivializedVelocity
    (J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G))
    (p C lam : ℝ) (f : G → ℝ) {g : ℝ → G} {ξ : ℝ → GroupLieAlgebra I G} {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hg : ∀ t ∈ S, ContMDiffAt 𝓘(ℝ, ℝ) I 2 g t)
    (hξ : ∀ t ∈ S, DifferentiableAt ℝ (fun τ ↦ lieAlgEquivModel I G (ξ τ)) t)
    (hkin : IsKinematicsCurve I g ξ S) :
    SatisfiesBregmanEL I J p C lam f g ξ S ↔
      SatisfiesBregmanEL I J p C lam f g (leftTrivializedVelocity I g) S := by
  have hEq : EqOn (fun τ ↦ lieAlgEquivModel I G (ξ τ))
      (fun τ ↦ lieAlgEquivModel I G (leftTrivializedVelocity I g τ)) S := fun τ hτ ↦
    congrArg (lieAlgEquivModel I G) (hkin.eq_leftTrivializedVelocity hτ)
  have hder : ∀ t ∈ S,
      lieAlgCurveDeriv I ξ t = lieAlgCurveDeriv I (leftTrivializedVelocity I g) t :=
    fun t ht ↦ by
      have hd1 : HasDerivWithinAt (fun τ ↦ lieAlgEquivModel I G (ξ τ))
          (deriv (fun τ ↦ lieAlgEquivModel I G (ξ τ)) t) S t :=
        (hξ t ht).hasDerivAt.hasDerivWithinAt
      have hd2 : HasDerivWithinAt
          (fun τ ↦ lieAlgEquivModel I G (leftTrivializedVelocity I g τ))
          (deriv (fun τ ↦ lieAlgEquivModel I G (leftTrivializedVelocity I g τ)) t) S t :=
        (differentiableAt_model_leftTrivializedVelocity_of_contMDiffAt
          (hg t ht)).hasDerivAt.hasDerivWithinAt
      have hderiv_eq : deriv (fun τ ↦ lieAlgEquivModel I G (ξ τ)) t =
          deriv (fun τ ↦ lieAlgEquivModel I G (leftTrivializedVelocity I g τ)) t :=
        (hd1.congr_of_eventuallyEq_of_mem
          (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hEq hτ).symm) ht).derivWithin (hS t ht)
          |>.symm.trans (hd2.derivWithin (hS t ht))
      rw [lieAlgCurveDeriv_def, lieAlgCurveDeriv_def, hderiv_eq]
  rw [satisfiesBregmanEL_iff, satisfiesBregmanEL_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨isKinematicsCurve_leftTrivializedVelocity g S, fun t ht ↦ by
      rw [← hder t ht, ← hkin.eq_leftTrivializedVelocity ht]; exact h t ht⟩,
    fun ⟨_, h⟩ ↦ ⟨hkin, fun t ht ↦ by
      rw [hder t ht, hkin.eq_leftTrivializedVelocity ht]; exact h t ht⟩⟩

/-- **Left-trivialized gradient via Riemannian gradient**: when the Riemannian metric is
left-invariant (`hL`), the left-trivialized differential `leftTrivializedGrad I f x` corresponds to
the left-translation back to the identity of `mgradient I f x`. -/
theorem leftTrivializedGrad_eq_inner_mgradient
    (hL : ∀ (x : G) (a b : GroupLieAlgebra I G),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b)
    (f : G → ℝ) (x : G) (η : GroupLieAlgebra I G) :
    leftTrivializedGrad I f x η =
      @inner ℝ (GroupLieAlgebra I G) _
        (mfderiv I I (x⁻¹ * ·) x (mgradient I f x)) η := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let w : GroupLieAlgebra I G := mfderiv I I (x⁻¹ * ·) x (mgradient I f x)
  rw [leftTrivializedGrad_apply, leftTrivializedDiff_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    ← inner_mgradient]
  have hw : mulInvariantVectorField w x = mgradient I f x :=
    TauCeti.mulInvariantVectorField_mfderiv_inv_mul (mgradient I f x)
  conv_lhs => rw [← hw]
  exact hL x w η

/-- Under left-invariance `hL` and matching inner product `hJ_inner`,
`J` maps the left-trivialized Riemannian gradient to `leftTrivializedGrad I f x`. -/
theorem inertia_mfderiv_inv_mul_mgradient
    (hL : ∀ (x : G) (a b : GroupLieAlgebra I G),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b)
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hJ_inner : ∀ a b : GroupLieAlgebra I G, J a b = inner ℝ a b)
    (f : G → ℝ) (x : G) :
    J (mfderiv I I (x⁻¹ * ·) x (mgradient I f x)) = leftTrivializedGrad I f x := by
  ext η
  let w : GroupLieAlgebra I G := mfderiv I I (x⁻¹ * ·) x (mgradient I f x)
  exact (hJ_inner w η).trans (leftTrivializedGrad_eq_inner_mgradient hL f x η).symm

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]

/-- **Left-trivialized Levi-Civita acceleration in momentum form**: under left-invariance `hL`
and `hJ_inner`, left-trivializing the covariant acceleration
`(leviCivitaConnection I G).acceleration g t` and applying `J` produces
`J (lieAlgCurveDeriv I ξ t) - dualInfAd I (ξ t) (J (ξ t))`. -/
theorem acceleration_eq_leftTrivialized_inertia
    (hL : ∀ (x : G) (a b : GroupLieAlgebra I G),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b)
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hJ_inner : ∀ a b : GroupLieAlgebra I G, J a b = inner ℝ a b)
    {g : ℝ → G} {t : ℝ} (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g t)
    (hξ : DifferentiableAt ℝ (leftTrivializedVelocity I g) t) :
    let ξ := leftTrivializedVelocity I g
    J (mfderiv I I ((g t)⁻¹ * ·) (g t) ((leviCivitaConnection I G).acceleration g t)) =
      J (lieAlgCurveDeriv I ξ t) - dualInfAd I (ξ t) (J (ξ t)) := by
  intro ξ
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  have hacc :=
    (isLeviCivitaConnection_leviCivitaConnection I).acceleration_eq_mulInvariantVectorField
      hL hg hξ
  rw [hacc, TauCeti.mfderiv_inv_mul_mulInvariantVectorField, leftTrivializedCovDeriv_def,
    LieAlgebra.covDerivLieCurve_def, ← LieAlgebra.eulerArnoldDrift_def,
    LieAlgebra.eulerArnoldDrift_eq_neg_adAdjoint_self, ← sub_eq_add_neg, map_sub,
    lieAlgCurveDeriv_eq_deriv hξ]
  congr 1
  ext η
  rw [hJ_inner, LieAlgebra.inner_adAdjoint_left, dualInfAd_apply, hJ_inner]

/-- **Riemannian Bridge Theorem (`CDC21.1.tex` line 320)**: for a $C^2$ curve $g$ on $S \subseteq
\mathbb{R}$ with left-trivialized velocity $\xi(t) = g(t)^{-1}\dot g(t)$, under a left-invariant
Riemannian metric induced by $\mathbf{J}$, $g$ satisfies the Riemannian Bregman Euler–Lagrange ODE
`IsRiemannianBregmanCurve` on $S$ if and only if $(g, \xi)$ satisfies `SatisfiesBregmanEL`. -/
theorem isRiemannianBregmanCurve_iff_satisfiesBregmanEL
    (hL : ∀ (x : G) (a b : GroupLieAlgebra I G),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b)
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hJ_inner : ∀ a b : GroupLieAlgebra I G, J a b = inner ℝ a b)
    {p C lam : ℝ} {f : G → ℝ} {g : ℝ → G} {S : Set ℝ}
    (hg : ∀ t ∈ S, ContMDiffAt 𝓘(ℝ, ℝ) I 2 g t) :
    RiemannianGradient.IsRiemannianBregmanCurve I p C lam f g S ↔
      SatisfiesBregmanEL I J p C lam f g (leftTrivializedVelocity I g) S := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  have hJ_inj : Function.Injective J := by
    refine (injective_iff_map_eq_zero J).mpr fun a ha ↦ ?_
    have hsq : inner ℝ a a = 0 := by rw [← hJ_inner a a, ha, zero_apply]
    exact inner_self_eq_zero.mp hsq
  rw [RiemannianGradient.isRiemannianBregmanCurve_iff, satisfiesBregmanEL_iff]
  have hstep : ∀ t ∈ S,
      J (tangentSpaceCast I ((g t)⁻¹ * g t) 1 (mfderiv I I ((g t)⁻¹ * ·) (g t)
          ((leviCivitaConnection I G).acceleration g t +
            ((lam * p + 1) / t) • curveVelocity I g t +
            (C * p ^ 2 * t ^ (p - 2)) • mgradient I f (g t)))) =
        J (lieAlgCurveDeriv I (leftTrivializedVelocity I g) t) +
          ((lam * p + 1) / t) • J (leftTrivializedVelocity I g t) -
          dualInfAd I (leftTrivializedVelocity I g t) (J (leftTrivializedVelocity I g t)) +
          (C * p ^ 2 * t ^ (p - 2)) • leftTrivializedGrad I f (g t) := fun t ht ↦ by
    have hg_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I g t := (hg t ht).mdifferentiableAt two_ne_zero
    have hξ_diff : DifferentiableAt ℝ (leftTrivializedVelocity I g) t :=
      differentiableAt_leftTrivializedVelocity_of_contMDiffAt (hg t ht)
    have hlin : tangentSpaceCast I ((g t)⁻¹ * g t) 1 (mfderiv I I ((g t)⁻¹ * ·) (g t)
          ((leviCivitaConnection I G).acceleration g t +
            ((lam * p + 1) / t) • curveVelocity I g t +
            (C * p ^ 2 * t ^ (p - 2)) • mgradient I f (g t))) =
        tangentSpaceCast I ((g t)⁻¹ * g t) 1 (mfderiv I I ((g t)⁻¹ * ·) (g t)
            ((leviCivitaConnection I G).acceleration g t)) +
          ((lam * p + 1) / t) •
            tangentSpaceCast I ((g t)⁻¹ * g t) 1 (mfderiv I I ((g t)⁻¹ * ·) (g t)
              (curveVelocity I g t)) +
          (C * p ^ 2 * t ^ (p - 2)) •
            tangentSpaceCast I ((g t)⁻¹ * g t) 1 (mfderiv I I ((g t)⁻¹ * ·) (g t)
              (mgradient I f (g t))) := by
      simp only [map_add, map_smul]
    rw [hlin, map_add, map_add, map_smul, map_smul]
    change J (mfderiv I I ((g t)⁻¹ * ·) (g t) ((leviCivitaConnection I G).acceleration g t)) +
        ((lam * p + 1) / t) •
          J (mfderiv I I ((g t)⁻¹ * ·) (g t) (curveVelocity I g t)) +
        (C * p ^ 2 * t ^ (p - 2)) •
          J (mfderiv I I ((g t)⁻¹ * ·) (g t) (mgradient I f (g t))) = _
    rw [acceleration_eq_leftTrivialized_inertia hL hJ_inner hg_diff hξ_diff,
      ← leftTrivializedVelocity_def,
      inertia_mfderiv_inv_mul_mgradient hL hJ_inner f (g t)]
    abel
  refine ⟨fun h ↦ ⟨isKinematicsCurve_leftTrivializedVelocity g S, fun t ht ↦ ?_⟩,
    fun ⟨_, h⟩ t ht ↦ ?_⟩
  · have h0 : tangentSpaceCast I ((g t)⁻¹ * g t) 1 (mfderiv I I ((g t)⁻¹ * ·) (g t)
        ((leviCivitaConnection I G).acceleration g t +
          ((lam * p + 1) / t) • curveVelocity I g t +
          (C * p ^ 2 * t ^ (p - 2)) • mgradient I f (g t))) = 0 := by
      rw [h t ht, map_zero, map_zero]
    rw [← hstep t ht, h0, map_zero]
  · apply TauCeti.mfderiv_inv_mul_injective (g t)
    apply (tangentSpaceCast I ((g t)⁻¹ * g t) 1).injective
    apply hJ_inj
    rw [map_zero, map_zero, map_zero, hstep t ht]
    exact h t ht

end RiemannianBridge

section ConvergenceTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [MetricSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
  [IsRiemannianManifold I G]

local instance instLieGroupThreeConv : LieGroup I 3 G :=
  LieGroup.of_le (m := 3) (n := ∞) (by norm_num)

attribute [local instance] LieAlgebra.normedLieRingTangentSpaceOne
  LieAlgebra.innerProductLieAlgebraTangentSpaceOne LieAlgebra.finiteDimensionalTangentSpaceOne

/-- **Pointwise $O(t^{-p})$ Convergence Bound for `SatisfiesBregmanEL`** (`\label{prop:EL_Breg}`):
under a left-invariant metric matching $\mathbf{J}$, radial geodesic convexity of $f$ at $g^*$,
and $\lambda$ dominating the Hessian of $\frac{1}{2} d(g^*, \cdot)^2$ on a normal ball
`Metric.ball gStar r`, every $C^2$ Bregman Euler–Lagrange flow remaining in `Metric.ball gStar r`
for $t \ge t_0 > 0$ satisfies the explicit Lyapunov decay inequality. -/
theorem bregmanEL_pointwise_rate
    (hL : ∀ (x : G) (a b : GroupLieAlgebra I G),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b)
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hJ_inner : ∀ a b : GroupLieAlgebra I G, J a b = inner ℝ a b)
    {p C lam r t₀ t : ℝ} {f : G → ℝ} {gStar : G} {g : ℝ → G}
    (hp : 0 < p) (hC : 0 < C) (hlam : 1 ≤ lam) (ht₀ : 0 < t₀)
    (hU : IsNormalDomain I G gStar (Metric.ball 0 r))
    (hball : ∀ s ∈ Ici t₀, g s ∈ Metric.ball gStar r)
    (hHess : ∀ q ∈ Metric.ball gStar r, ∀ v : TangentSpace I q,
      hessian I (Manifold.halfDistSqOnNormalBall I G gStar r) q v v ≤ lam * ‖v‖ ^ 2)
    (hf : ∀ q ∈ Metric.ball gStar r, MDifferentiableAt I 𝓘(ℝ) f q)
    (hconv : ∀ q ∈ Metric.ball gStar r, ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
      riemannianExp I G gStar (τ • riemannianLog I G gStar (Metric.ball 0 r) q)))
    (hg : ∀ s ∈ Ici t₀, ContMDiffAt 𝓘(ℝ, ℝ) I 2 g s)
    (hode : SatisfiesBregmanEL I J p C lam f g (leftTrivializedVelocity I g) (Ici t₀))
    (ht : t₀ ≤ t) :
    f (g t) - f gStar ≤
      (RiemannianGradient.bregmanLyapunovEnergy I p C lam f gStar r g t₀ / (C * p ^ 2)) *
        t ^ (-p) := by
  have hriem := (isRiemannianBregmanCurve_iff_satisfiesBregmanEL hL hJ_inner hg).mpr hode
  exact RiemannianGradient.sub_le_bregmanLyapunovEnergy_mul_rpow_neg
    hp hC hlam ht₀ hU hball hHess hf hconv hg hriem ht

/-- **Proposition 2, Part 2 (`\label{prop:EL_Breg}`, `CDC21.1.tex` lines 303–308, 320)**:
for a geodesically convex objective $f$ minimized at $g^*$ on the normal ball `Metric.ball gStar r`
with curvature-damping $\lambda \ge 1$ dominating the Hessian of $\frac{1}{2}d(g^*, \cdot)^2$, any
$C^2$ trajectory $(g, \xi)$ solving `SatisfiesBregmanEL` inside `Metric.ball gStar r` for
$t \ge t_0 > 0$ satisfies $f(g(t)) - f(g^*) \in \mathcal{O}(t^{-p})$ as $t \to \infty$. -/
theorem bregmanEL_convergence_rate
    (hL : ∀ (x : G) (a b : GroupLieAlgebra I G),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b)
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hJ_inner : ∀ a b : GroupLieAlgebra I G, J a b = inner ℝ a b)
    {p C lam r t₀ : ℝ} {f : G → ℝ} {gStar : G} {g : ℝ → G}
    (hp : 0 < p) (hC : 0 < C) (hlam : 1 ≤ lam) (ht₀ : 0 < t₀)
    (hU : IsNormalDomain I G gStar (Metric.ball 0 r))
    (hball : ∀ s ∈ Ici t₀, g s ∈ Metric.ball gStar r)
    (hHess : ∀ q ∈ Metric.ball gStar r, ∀ v : TangentSpace I q,
      hessian I (Manifold.halfDistSqOnNormalBall I G gStar r) q v v ≤ lam * ‖v‖ ^ 2)
    (hf : ∀ q ∈ Metric.ball gStar r, MDifferentiableAt I 𝓘(ℝ) f q)
    (hconv : ∀ q ∈ Metric.ball gStar r, ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
      riemannianExp I G gStar (τ • riemannianLog I G gStar (Metric.ball 0 r) q)))
    (hmin : ∀ q ∈ Metric.ball gStar r, f gStar ≤ f q)
    (hg : ∀ s ∈ Ici t₀, ContMDiffAt 𝓘(ℝ, ℝ) I 2 g s)
    (hode : SatisfiesBregmanEL I J p C lam f g (leftTrivializedVelocity I g) (Ici t₀)) :
    (fun t : ℝ ↦ f (g t) - f gStar) =O[atTop] (fun t : ℝ ↦ t ^ (-p)) := by
  have hriem := (isRiemannianBregmanCurve_iff_satisfiesBregmanEL hL hJ_inner hg).mpr hode
  exact RiemannianGradient.isBigO_sub_rpow_neg_of_isRiemannianBregmanCurve
    hp hC hlam ht₀ hU hball hHess hf hconv hmin hg hriem

/-- **Curvature-comparison specialization of `bregmanEL_convergence_rate` (`K ≥ κ`)**: replaces
the abstract Hessian comparison hypothesis on `halfDistSqOnNormalBall` by a radial sectional
curvature lower bound $\kappa \le K$ and curvature-cotangent bound $\mathrm{dist}(g^*, x)
\cot_\kappa(\mathrm{dist}(g^*, x)) \le \lambda$ (`\label{prop:EL_Breg}`, `CDC21.1.tex` line 289).
-/
theorem bregmanEL_convergence_rate_of_sectionalCurvature_ge
    (hL : ∀ (x : G) (a b : GroupLieAlgebra I G),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b)
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hJ_inner : ∀ a b : GroupLieAlgebra I G, J a b = inner ℝ a b)
    {p C lam κ r t₀ : ℝ} {f : G → ℝ} {gStar : G} {g : ℝ → G}
    (hp : 0 < p) (hC : 0 < C) (hlam : 1 ≤ lam) (ht₀ : 0 < t₀)
    (hU : IsNormalDomain I G gStar (Metric.ball 0 r))
    (hdom : 0 < κ → r ≤ Real.pi / Real.sqrt κ)
    (hK : ∀ u : TangentSpace I gStar, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I G gStar (t • u)),
        LinearIndependent ℝ
          ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I G gStar (τ • u)) t] →
        κ ≤ (leviCivitaConnection I G).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I G gStar (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I G gStar (τ • u)) t))
    (hcot : ∀ x ∈ Metric.ball gStar r, x ≠ gStar →
      dist gStar x * curvatureCotangent κ (dist gStar x) ≤ lam)
    (hball : ∀ s ∈ Ici t₀, g s ∈ Metric.ball gStar r)
    (hf : ∀ q ∈ Metric.ball gStar r, MDifferentiableAt I 𝓘(ℝ) f q)
    (hconv : ∀ q ∈ Metric.ball gStar r, ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
      riemannianExp I G gStar (τ • riemannianLog I G gStar (Metric.ball 0 r) q)))
    (hmin : ∀ q ∈ Metric.ball gStar r, f gStar ≤ f q)
    (hg : ∀ s ∈ Ici t₀, ContMDiffAt 𝓘(ℝ, ℝ) I 2 g s)
    (hode : SatisfiesBregmanEL I J p C lam f g (leftTrivializedVelocity I g) (Ici t₀)) :
    AntitoneOn (RiemannianGradient.bregmanLyapunovEnergy I p C lam f gStar r g) (Ici t₀) ∧
      (fun t : ℝ ↦ f (g t) - f gStar) =O[atTop] (fun t : ℝ ↦ t ^ (-p)) := by
  have hriem := (isRiemannianBregmanCurve_iff_satisfiesBregmanEL hL hJ_inner hg).mpr hode
  refine ⟨RiemannianGradient.bregmanLyapunovEnergy_antitoneOn_of_sectionalCurvature_ge
      hp.le hC.le hlam ht₀ hU hdom hK hcot hball hf hconv hg hriem, ?_⟩
  exact bregmanEL_convergence_rate hL hJ_inner hp hC hlam ht₀ hU hball
    (fun _ hq v ↦ Manifold.hessian_halfDistSqOnNormalBall_le_of_le hU hdom hK hlam hcot hq v)
    hf hconv hmin hg hode

/-- **Nonnegative-curvature specialization of `bregmanEL_convergence_rate` (`K ≥ κ ≥ 0`,
`lam = 1`)**. -/
theorem bregmanEL_convergence_rate_of_sectionalCurvature_nonneg
    (hL : ∀ (x : G) (a b : GroupLieAlgebra I G),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b)
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hJ_inner : ∀ a b : GroupLieAlgebra I G, J a b = inner ℝ a b)
    {p C κ r t₀ : ℝ} {f : G → ℝ} {gStar : G} {g : ℝ → G}
    (hp : 0 < p) (hC : 0 < C) (hκ : 0 ≤ κ) (ht₀ : 0 < t₀)
    (hU : IsNormalDomain I G gStar (Metric.ball 0 r))
    (hdom : 0 < κ → r ≤ Real.pi / Real.sqrt κ)
    (hK : ∀ u : TangentSpace I gStar, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I G gStar (t • u)),
        LinearIndependent ℝ
          ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I G gStar (τ • u)) t] →
        κ ≤ (leviCivitaConnection I G).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I G gStar (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I G gStar (τ • u)) t))
    (hball : ∀ s ∈ Ici t₀, g s ∈ Metric.ball gStar r)
    (hf : ∀ q ∈ Metric.ball gStar r, MDifferentiableAt I 𝓘(ℝ) f q)
    (hconv : ∀ q ∈ Metric.ball gStar r, ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
      riemannianExp I G gStar (τ • riemannianLog I G gStar (Metric.ball 0 r) q)))
    (hmin : ∀ q ∈ Metric.ball gStar r, f gStar ≤ f q)
    (hg : ∀ s ∈ Ici t₀, ContMDiffAt 𝓘(ℝ, ℝ) I 2 g s)
    (hode : SatisfiesBregmanEL I J p C 1 f g (leftTrivializedVelocity I g) (Ici t₀)) :
    AntitoneOn (RiemannianGradient.bregmanLyapunovEnergy I p C 1 f gStar r g) (Ici t₀) ∧
      (fun t : ℝ ↦ f (g t) - f gStar) =O[atTop] (fun t : ℝ ↦ t ^ (-p)) := by
  have hriem := (isRiemannianBregmanCurve_iff_satisfiesBregmanEL hL hJ_inner hg).mpr hode
  refine ⟨RiemannianGradient.bregmanLyapunovEnergy_antitoneOn_of_sectionalCurvature_nonneg
      hp.le hC.le hκ ht₀ hU hdom hK hball hf hconv hg hriem, ?_⟩
  exact bregmanEL_convergence_rate hL hJ_inner hp hC le_rfl ht₀ hU hball
    (fun _ hq v ↦ by
      simpa only [one_mul] using
        Manifold.hessian_halfDistSqOnNormalBall_le_of_nonneg hU hκ hdom hK hq v)
    hf hconv hmin hg hode

end ConvergenceTheorems

section InertiaWrapper

/-- **Metric-installation wrapper for Proposition 2 (`\label{prop:EL_Breg}`)**: given only an
inertia operator $\mathbf{J}$ satisfying `IsInertiaOperator J` on a preconnected $T_3$ Lie group
$G$ over a boundaryless model, installing the left-invariant Riemannian bundle metric
`inertiaLeftInvariantMetric I J hJ` and its induced Riemannian distance
`MetricSpace.ofRiemannianMetric` automatically supplies left-invariance `hL` and the identity inner
product `hJ_inner`, yielding the $\mathcal{O}(t^{-p})$ convergence rate. -/
theorem bregmanEL_convergence_rate_of_inertia
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [T3Space G] [PreconnectedSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hJ : IsInertiaOperator J)
    {p C lam r t₀ : ℝ} {f : G → ℝ} {gStar : G} {g : ℝ → G} :
    let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) :=
      ⟨(inertiaLeftInvariantMetric I J hJ).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle (inertiaLeftInvariantMetric I J hJ)
    let _ : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : G ↦ TangentSpace I x)
    let _ : MetricSpace G := TauCeti.MetricSpace.ofRiemannianMetric I G
    0 < p → 0 < C → 1 ≤ lam → 0 < t₀ →
      IsNormalDomain I G gStar (Metric.ball 0 r) →
      (∀ s ∈ Ici t₀, g s ∈ Metric.ball gStar r) →
      (∀ q ∈ Metric.ball gStar r, ∀ v : TangentSpace I q,
        hessian I (Manifold.halfDistSqOnNormalBall I G gStar r) q v v ≤ lam * ‖v‖ ^ 2) →
      (∀ q ∈ Metric.ball gStar r, MDifferentiableAt I 𝓘(ℝ) f q) →
      (∀ q ∈ Metric.ball gStar r, ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
        riemannianExp I G gStar (τ • riemannianLog I G gStar (Metric.ball 0 r) q))) →
      (∀ q ∈ Metric.ball gStar r, f gStar ≤ f q) →
      (∀ s ∈ Ici t₀, ContMDiffAt 𝓘(ℝ, ℝ) I 2 g s) →
      SatisfiesBregmanEL I J p C lam f g (leftTrivializedVelocity I g) (Ici t₀) →
      (fun t : ℝ ↦ f (g t) - f gStar) =O[atTop] (fun t : ℝ ↦ t ^ (-p)) := by
  intro _ _ _ _
  have hJ_inner : ∀ a b : TangentSpace I (1 : G), J a b = inner ℝ a b := fun a b ↦
    (DFunLike.congr_fun
      (DFunLike.congr_fun (inertiaLeftInvariantMetric_inner_one J hJ) a) b).symm
  have hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b :=
    fun x a b ↦ by
      change (inertiaLeftInvariantMetric I J hJ).inner x
          (mulInvariantVectorField a x) (mulInvariantVectorField b x) =
        (inertiaLeftInvariantMetric I J hJ).inner 1 a b
      rw [inertiaLeftInvariantMetric_inner_mulInvariantVectorField,
        inertiaLeftInvariantMetric_inner_one]
  exact bregmanEL_convergence_rate hL hJ_inner

/-- **Preexisting-metric wrapper for Proposition 2 (`\label{prop:EL_Breg}`)**: when `G` already
carries a `MetricSpace` whose distance is induced by `inertiaLeftInvariantMetric I J hJ`, the
$\mathcal{O}(t^{-p})$ convergence rate follows directly. -/
theorem bregmanEL_convergence_rate_of_inertia_induces
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type*} [MetricSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {J : GroupLieAlgebra I G →L[ℝ] StrongDual ℝ (GroupLieAlgebra I G)}
    (hJ : IsInertiaOperator J)
    (hInduces : (inertiaLeftInvariantMetric I J hJ).InducesRiemannianDistance (I := I) (M := G))
    {p C lam r t₀ : ℝ} {f : G → ℝ} {gStar : G} {g : ℝ → G} :
    let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) :=
      ⟨(inertiaLeftInvariantMetric I J hJ).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle (inertiaLeftInvariantMetric I J hJ)
    0 < p → 0 < C → 1 ≤ lam → 0 < t₀ →
      IsNormalDomain I G gStar (Metric.ball 0 r) →
      (∀ s ∈ Ici t₀, g s ∈ Metric.ball gStar r) →
      (∀ q ∈ Metric.ball gStar r, ∀ v : TangentSpace I q,
        hessian I (Manifold.halfDistSqOnNormalBall I G gStar r) q v v ≤ lam * ‖v‖ ^ 2) →
      (∀ q ∈ Metric.ball gStar r, MDifferentiableAt I 𝓘(ℝ) f q) →
      (∀ q ∈ Metric.ball gStar r, ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ fun τ : ℝ ↦
        riemannianExp I G gStar (τ • riemannianLog I G gStar (Metric.ball 0 r) q))) →
      (∀ q ∈ Metric.ball gStar r, f gStar ≤ f q) →
      (∀ s ∈ Ici t₀, ContMDiffAt 𝓘(ℝ, ℝ) I 2 g s) →
      SatisfiesBregmanEL I J p C lam f g (leftTrivializedVelocity I g) (Ici t₀) →
      (fun t : ℝ ↦ f (g t) - f gStar) =O[atTop] (fun t : ℝ ↦ t ^ (-p)) := by
  intro _ _
  let _ : IsRiemannianManifold I G := hInduces.toIsRiemannianManifold
  have hJ_inner : ∀ a b : TangentSpace I (1 : G), J a b = inner ℝ a b := fun a b ↦
    (DFunLike.congr_fun
      (DFunLike.congr_fun (inertiaLeftInvariantMetric_inner_one J hJ) a) b).symm
  have hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b :=
    fun x a b ↦ by
      change (inertiaLeftInvariantMetric I J hJ).inner x
          (mulInvariantVectorField a x) (mulInvariantVectorField b x) =
        (inertiaLeftInvariantMetric I J hJ).inner 1 a b
      rw [inertiaLeftInvariantMetric_inner_mulInvariantVectorField,
        inertiaLeftInvariantMetric_inner_one]
  exact bregmanEL_convergence_rate hL hJ_inner

end InertiaWrapper

end BregmanELPart2

end Papers.arxiv_2103_14166
