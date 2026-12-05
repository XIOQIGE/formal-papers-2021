module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antony R. Humphries, Bernd Krauskopf,
   Stefan Ruschel, Jan Sieber, "Nonlinear effects of instantaneous and delayed state dependence
   in a delayed feedback loop", arXiv:2110.01850 (arXiv:2110.01850v3),
   https://arxiv.org/abs/2110.01850, DOI: https://doi.org/10.3934/dcdsb.2022042. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2110_01850.LinearStability
public import Papers.arxiv_2110_01850.StraightLineOrbits

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Center Manifold Spectral Projection and Second-Order Reduction at $\mathbf{DZ}$

Spectral projection, generalized eigenspace decomposition, parameter unfolding, all-orders
homological reduction, and the second-order center-manifold ODE (Lemma 1) near the codimension-two
double-zero point $\mathbf{DZ} = (1, -1)$ and codimension-three point
$\mathbf{DZGH} = (1, -1, 1 / 3)$ for the scalar state-dependent delay differential equation
$u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ studied by Humphries, Krauskopf, Ruschel, and
Sieber (`arXiv:2110.01850v3`), formalized under standard Lean axioms.

## Main declarations

* Codimension-three point $\mathbf{DZGH}$, linear functional $L$, and operator $A$ at
  $\mathbf{DZ}$: `dzghPoint`, `dzLinearFunctional`, `isLinearDDESol_neg_iff_dzLinearFunctional`,
  `isLinearDDESol_neg_const_one`, `InDZOperatorDomain`, `hasDerivAt_sdDDERHS_dz_smul_zero`,
  `dzCenterEmbed`, `inDZOperatorDomain_dzCenterEmbed`, `derivWithin_dzCenterEmbed`,
  `inDZOperatorDomain_and_derivWithin_eq_zero_iff`, `quad_inDZOperatorDomain_eq_zero`.
* Spectral projection $B^\dagger$, idempotent $P = B B^\dagger$, and Jordan matrix $J_0$:
  `dzAdjointProj`, `dzSpectralProj`, `dzAdjointProj_add`, `dzAdjointProj_const_mul`,
  `dzAdjointProj_const_one`, `dzAdjointProj_id`, `dzAdjointProj_dzCenterEmbed`,
  `dzSpectralProj_idem`, `dzAdjointProj_sub_dzSpectralProj`, `dzJordanMatrix`,
  `dzJordanMatrix_mulVec`, `dzAdjointProj_deriv_dzCenterEmbed`, `dzAdjointProj_deriv`.
* Hopf expansion and parameter unfolding $(p, q)$: `exists_hayesHopfCurve_quad_expansion`,
  `printedDZParamMap`, `dzParamMap`, `dzParamInv`, `dzParamEquiv`, `dzParamMap_zero`,
  `dzParamMap_mem_zeroEigenvalueLine_iff`, `dzParamMap_neg_sq_zero`, `erratum_printedDZParamMap`,
  `dzNonlinearPerturbation`, `printedDZNonlinearPart`, `erratum_printedDZNonlinearPart_zero`.
* Coordinate map, Appendix A homological reduction, and Lemma 1 (`\label{thm:cmf2}`):
  `dzCoordMap`, `dzCoordInv`, `dzCoordEquiv`, `dzAdjointProj_half_sq`,
  `dzHomological_poly_eval`, `dzHomologicalMatrix`, `printedAppendixMatrix`,
  `det_dzHomologicalMatrix`, `det_printedAppendixMatrix`,
  `erratum_printedAppendixMatrix_coeff`, `dzHomological_all_orders_reduction`,
  `cmf2Accel`, `IsTruncatedCMF2Sol`, `dzQuadRate2`, `dzQuadVectorField`, `dzQuadGraph`,
  `dzAdjointProj_dzQuadGraph_sub_centerEmbed`, `dzQuadGraph_pde_residual_cubic`,
  `dzQuadGraph_bc_residual_cubic`, `dzQuadVectorField_unique`, `dzCoordInv_dzQuadVectorField`,
  `isTruncatedCMF2Sol_iff_dzQuadVectorField`, `cmf2Accel_zero_zero_and_isSDDDESol_const`.

## Source correspondence

- Source file: `hkrs_sdDDE_arXiv2.tex` (`arXiv:2110.01850v3`),
  Section 4, Lemma 1 (Eq. (20)), and Appendix A (including Eq. (28)).

See `README.md#formalization-notes` for source formula notes and counterexamples.
-/

public section

namespace Papers.arxiv_2110_01850

open Filter MeasureTheory ODE Real Set
open scoped Topology

/-! ### 1. Codimension-Three Point $\mathbf{DZGH}$, Difference Functional $L$, and Operator $A$ -/

section DZOperator

/-- Codimension-three degenerate bifurcation point $\mathbf{DZGH} = (1, -1, 1 / 3)$ in
$(\alpha, \beta, b)$-space. -/
noncomputable def dzghPoint : ℝ × ℝ × ℝ := (1, -1, 1 / 3)

lemma dzghPoint_def : dzghPoint = (1, -1, 1 / 3) := by rfl

@[simp] lemma dzghPoint_fst : dzghPoint.1 = 1 := by rfl

@[simp] lemma dzghPoint_snd_fst : dzghPoint.2.1 = -1 := by rfl

@[simp] lemma dzghPoint_snd_snd : dzghPoint.2.2 = 1 / 3 := by rfl

/-- The $(\alpha, \beta)$-projection of $\mathbf{DZGH}$ is $\mathbf{DZ} = (1, -1)$, and at
$b = 1 / 3$ the straight-line boundary $\beta_*(\cdot, b)$ has tangent slope $1 / 2$ at
$\alpha = 1$. -/
theorem dzghPoint_spec :
    (dzghPoint.1, dzghPoint.2.1) = doubleZeroPoint ∧
      HasDerivAt (fun a ↦ straightLineBeta a dzghPoint.2.2) (1 / 2) dzghPoint.1 := by
  refine ⟨by rw [doubleZeroPoint_def, dzghPoint_fst, dzghPoint_snd_fst], ?_⟩
  rw [dzghPoint_fst, dzghPoint_snd_snd]
  exact (hasDerivAt_straightLineBeta 1 (1 / 3)).congr_deriv (by norm_num)

/-- Unit-delay difference functional $L(\phi) = \phi(0) - \phi(-1)$ appearing in the linearization
along $\mathbf{Z}$. -/
def dzLinearFunctional (ϕ : ℝ → ℝ) : ℝ := ϕ 0 - ϕ (-1)

lemma dzLinearFunctional_def (ϕ : ℝ → ℝ) : dzLinearFunctional ϕ = ϕ 0 - ϕ (-1) := by rfl

@[simp] lemma dzLinearFunctional_apply (ϕ : ℝ → ℝ) : dzLinearFunctional ϕ = ϕ 0 - ϕ (-1) := by rfl

/-- Along $\mathbf{Z}$ ($\beta = -\alpha$), a function solves $x'(t) = \alpha x(t) - \alpha x(t-1)$
if and only if $x'(t) = \alpha L(x_t)$ for all $t \in \mathbb{R}$. -/
theorem isLinearDDESol_neg_iff_dzLinearFunctional (α : ℝ) (x : ℝ → ℝ) :
    IsLinearDDESol α (-α) 1 x ↔
      ∀ t : ℝ, HasDerivAt x (α * dzLinearFunctional (ODE.historySegment x t)) t := by
  rw [isLinearDDESol_iff]
  refine forall_congr' fun t ↦ ?_
  have hval : α * x t + -α * x (t - 1) = α * dzLinearFunctional (ODE.historySegment x t) := by
    simp only [dzLinearFunctional_apply, ODE.historySegment_apply, add_zero, sub_eq_add_neg]
    ring
  rw [hval]

/-- Every constant function $x_1(t) = 1$ is a $0$-eigenmode of $x'(t) = \alpha L(x_t)$. -/
theorem isLinearDDESol_neg_const_one (α : ℝ) : IsLinearDDESol α (-α) 1 (fun _ ↦ 1) := by
  rw [isLinearDDESol_neg_iff_dzLinearFunctional]
  intro t
  simpa [dzLinearFunctional_apply, ODE.historySegment_apply] using hasDerivAt_const t (1 : ℝ)

/-- Domain $D(A) = \{x \in C^1([-\tau_{\max}, 0], \mathbb{R}) : x'(0) = L(x)\}$ of the
differentiation generator $A x = x'$ at $\mathbf{DZ}$. -/
def InDZOperatorDomain (τ_max : ℝ) (x : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 x (Set.Icc (-τ_max) 0) ∧
    derivWithin x (Set.Icc (-τ_max) 0) 0 = dzLinearFunctional x

lemma inDZOperatorDomain_def (τ_max : ℝ) (x : ℝ → ℝ) :
    InDZOperatorDomain τ_max x =
      (ContDiffOn ℝ 1 x (Set.Icc (-τ_max) 0) ∧
        derivWithin x (Set.Icc (-τ_max) 0) 0 = dzLinearFunctional x) := by rfl

@[simp] lemma inDZOperatorDomain_iff (τ_max : ℝ) (x : ℝ → ℝ) :
    InDZOperatorDomain τ_max x ↔
      ContDiffOn ℝ 1 x (Set.Icc (-τ_max) 0) ∧
        derivWithin x (Set.Icc (-τ_max) 0) 0 = dzLinearFunctional x := by rfl

/-- At $\mathbf{DZ} = (1, -1)$, the directional derivative of the state-dependent RHS `sdDDERHS`
at $0$ along any history $x$ differentiable at $-1$ equals $L(x) = x(0) - x(-1)$. -/
theorem hasDerivAt_sdDDERHS_dz_smul_zero (b : ℝ) {x : ℝ → ℝ} {x' : ℝ}
    (hd : HasDerivAt x x' (-1)) :
    HasDerivAt (fun ε : ℝ ↦ sdDDERHS 1 (-1) b (fun θ ↦ ε * x θ)) (dzLinearFunctional x) 0 := by
  have harg : HasDerivAt (fun ε : ℝ ↦ -1 - ε * x (-b)) (-x (-b)) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) (-1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).mul_const (x (-b)))
    exact h1.congr_deriv (by ring)
  have hcomp : HasDerivAt (fun ε : ℝ ↦ x (-1 - ε * x (-b))) (x' * -x (-b)) 0 :=
    (by simpa using hd : HasDerivAt x x' (-1 - (0 : ℝ) * x (-b))).comp 0 harg
  have hprod : HasDerivAt (fun ε : ℝ ↦ ε * x (-1 - ε * x (-b))) (x (-1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul hcomp).congr_deriv (by simp)
  have h0 : HasDerivAt (fun ε : ℝ ↦ 1 * (ε * x 0)) (x 0) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (x 0)).const_mul 1).congr_deriv (by ring)
  have hfull : HasDerivAt (fun ε : ℝ ↦ 1 * (ε * x 0) + (-1 : ℝ) * (ε * x (-1 - ε * x (-b))))
      (dzLinearFunctional x) 0 :=
    (h0.add (hprod.const_mul (-1 : ℝ))).congr_deriv (by rw [dzLinearFunctional_apply]; ring)
  exact hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ by simp [sdDDERHS_apply])

/-- Embedding $B(x_c)(\theta) = x_{c,1} + x_{c,2} \theta$ of $\mathbb{R}^2$ into the generalized
$0$-eigenspace of $A$ at $\mathbf{DZ}$. -/
def dzCenterEmbed (x_c : ℝ × ℝ) (θ : ℝ) : ℝ := x_c.1 + x_c.2 * θ

lemma dzCenterEmbed_def (x_c : ℝ × ℝ) : dzCenterEmbed x_c = fun θ ↦ x_c.1 + x_c.2 * θ := by rfl

@[simp] lemma dzCenterEmbed_apply (x_c : ℝ × ℝ) (θ : ℝ) :
    dzCenterEmbed x_c θ = x_c.1 + x_c.2 * θ := by rfl

private lemma hasDerivAt_dzCenterEmbed (x_c : ℝ × ℝ) (θ : ℝ) :
    HasDerivAt (dzCenterEmbed x_c) x_c.2 θ := by
  have h : HasDerivAt (fun s : ℝ ↦ x_c.1 + x_c.2 * s) (0 + x_c.2 * 1) θ :=
    (hasDerivAt_const θ x_c.1).add ((hasDerivAt_id θ).const_mul x_c.2)
  exact (h.congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (dzCenterEmbed_apply x_c s).symm)

/-- For $\tau_{\max} > 0$, every center-subspace vector $B(x_c)$ lies in $D(A)$. -/
theorem inDZOperatorDomain_dzCenterEmbed {τ_max : ℝ} (hτ : 0 < τ_max) (x_c : ℝ × ℝ) :
    InDZOperatorDomain τ_max (dzCenterEmbed x_c) := by
  refine ⟨?_, ?_⟩
  · rw [dzCenterEmbed_def]
    exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  · have huniq : UniqueDiffWithinAt ℝ (Set.Icc (-τ_max) 0) 0 :=
      uniqueDiffOn_Icc (neg_lt_zero.mpr hτ) 0 ⟨(neg_lt_zero.mpr hτ).le, le_rfl⟩
    rw [(hasDerivAt_dzCenterEmbed x_c 0).hasDerivWithinAt.derivWithin huniq,
      dzLinearFunctional_apply, dzCenterEmbed_apply, dzCenterEmbed_apply]
    ring

/-- Action $A(B x_c)(\theta) = x_{c,2} = B(x_{c,2}, 0)(\theta)$ on $[-\tau_{\max}, 0]$. -/
theorem derivWithin_dzCenterEmbed {τ_max : ℝ} (hτ : 0 < τ_max) (x_c : ℝ × ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-τ_max) 0) :
    derivWithin (dzCenterEmbed x_c) (Set.Icc (-τ_max) 0) θ = dzCenterEmbed (x_c.2, 0) θ := by
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc (-τ_max) 0) θ :=
    uniqueDiffOn_Icc (neg_lt_zero.mpr hτ) θ hθ
  rw [(hasDerivAt_dzCenterEmbed x_c θ).hasDerivWithinAt.derivWithin huniq, dzCenterEmbed_apply]
  ring

/-- Exact kernel characterization for $A$ on $[-\tau_{\max}, 0]$ when $\tau_{\max} \ge 1$:
$x \in D(A)$ with $A x = 0$ on $[-\tau_{\max}, 0]$ if and only if $x$ is constant there. -/
theorem inDZOperatorDomain_and_derivWithin_eq_zero_iff {τ_max : ℝ} (hτ : 1 ≤ τ_max)
    {x : ℝ → ℝ} :
    (InDZOperatorDomain τ_max x ∧
      ∀ θ ∈ Set.Icc (-τ_max) 0, derivWithin x (Set.Icc (-τ_max) 0) θ = 0) ↔
      ∃ c : ℝ, Set.EqOn x (fun _ ↦ c) (Set.Icc (-τ_max) 0) := by
  have hτpos : 0 < τ_max := by linarith
  have hlt : -τ_max < 0 := neg_lt_zero.mpr hτpos
  constructor
  · rintro ⟨⟨hsmooth, -⟩, hdz⟩
    refine ⟨x 0, fun θ hθ ↦ ?_⟩
    exact (convex_Icc (-τ_max) 0).is_const_of_fderivWithin_eq_zero
      (hsmooth.differentiableOn one_ne_zero)
      (fun s hs ↦ ContinuousLinearMap.ext_ring (by simpa [derivWithin] using hdz s hs))
      hθ ⟨hlt.le, le_rfl⟩
  · rintro ⟨c, heq⟩
    have hsmooth : ContDiffOn ℝ 1 x (Set.Icc (-τ_max) 0) := contDiffOn_const.congr heq
    have hdz : ∀ θ ∈ Set.Icc (-τ_max) 0, derivWithin x (Set.Icc (-τ_max) 0) θ = 0 := fun θ hθ ↦ by
      rw [derivWithin_congr heq (heq hθ), derivWithin_fun_const, Pi.zero_apply]
    refine ⟨⟨hsmooth, ?_⟩, hdz⟩
    rw [hdz 0 ⟨hlt.le, le_rfl⟩, dzLinearFunctional_apply,
      heq ⟨hlt.le, le_rfl⟩, heq ⟨by linarith, by norm_num⟩, sub_self]

/-- No quadratic polynomial $c_1 + c_2 \theta + \frac{1}{2} c_3 \theta^2$ with $c_3 \ne 0$ belongs
to $D(A)$, matching the algebraic multiplicity $2$ of the double eigenvalue $0$ at $\mathbf{DZ}$. -/
theorem quad_inDZOperatorDomain_eq_zero {τ_max : ℝ} (hτ : 0 < τ_max) {c₁ c₂ c₃ : ℝ}
    (hx : InDZOperatorDomain τ_max (fun θ ↦ c₁ + c₂ * θ + (1 / 2) * c₃ * θ ^ 2)) : c₃ = 0 := by
  have hd : HasDerivAt (fun θ : ℝ ↦ c₁ + c₂ * θ + (1 / 2) * c₃ * θ ^ 2) c₂ 0 := by
    have h1 : HasDerivAt (fun θ : ℝ ↦ c₁ + c₂ * θ) (0 + c₂ * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) c₁).add ((hasDerivAt_id (0 : ℝ)).const_mul c₂)
    have h2 : HasDerivAt (fun θ : ℝ ↦ (1 / 2) * c₃ * θ ^ 2) ((1 / 2) * c₃ * (2 * 0 ^ 1)) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2) * c₃)
    exact (h1.add h2).congr_deriv (by ring)
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc (-τ_max) 0) 0 :=
    uniqueDiffOn_Icc (neg_lt_zero.mpr hτ) 0 ⟨(neg_lt_zero.mpr hτ).le, le_rfl⟩
  have hbc := hx.2
  rw [hd.hasDerivWithinAt.derivWithin huniq, dzLinearFunctional_apply] at hbc
  linarith

end DZOperator

/-! ### 2. Spectral Projection $B^\dagger$, Idempotent $P = B B^\dagger$, and Jordan Matrix $J_0$ -/

section SpectralProjection

/-- Adjoint spectral functional
$B^\dagger u = \begin{bmatrix} 2/3 \\ 2 \end{bmatrix} u(0) +
\int_{-1}^0 \begin{bmatrix} 2s + 4/3 \\ -2 \end{bmatrix} u(s)\,ds$. -/
noncomputable def dzAdjointProj (u : ℝ → ℝ) : ℝ × ℝ :=
  ((2 / 3 : ℝ) * u 0 + ∫ s in (-1 : ℝ)..0, (2 * s + 4 / 3) * u s,
    2 * u 0 + ∫ s in (-1 : ℝ)..0, (-2 : ℝ) * u s)

lemma dzAdjointProj_def (u : ℝ → ℝ) :
    dzAdjointProj u =
      ((2 / 3 : ℝ) * u 0 + ∫ s in (-1 : ℝ)..0, (2 * s + 4 / 3) * u s,
        2 * u 0 + ∫ s in (-1 : ℝ)..0, (-2 : ℝ) * u s) := by rfl

@[simp] lemma dzAdjointProj_fst (u : ℝ → ℝ) :
    (dzAdjointProj u).1 = (2 / 3 : ℝ) * u 0 + ∫ s in (-1 : ℝ)..0, (2 * s + 4 / 3) * u s := by rfl

@[simp] lemma dzAdjointProj_snd (u : ℝ → ℝ) :
    (dzAdjointProj u).2 = 2 * u 0 + ∫ s in (-1 : ℝ)..0, (-2 : ℝ) * u s := by rfl

/-- Spectral projection $P = B B^\dagger$ onto the two-dimensional center eigenspace. -/
noncomputable def dzSpectralProj (u : ℝ → ℝ) : ℝ → ℝ := dzCenterEmbed (dzAdjointProj u)

lemma dzSpectralProj_def (u : ℝ → ℝ) : dzSpectralProj u = dzCenterEmbed (dzAdjointProj u) := by rfl

@[simp] lemma dzSpectralProj_apply (u : ℝ → ℝ) (θ : ℝ) :
    dzSpectralProj u θ = (dzAdjointProj u).1 + (dzAdjointProj u).2 * θ := by rfl

private lemma dzAdjointProj_congr {u v : ℝ → ℝ} (h : Set.EqOn u v (Set.Icc (-1) 0)) :
    dzAdjointProj u = dzAdjointProj v := by
  have h0 : u 0 = v 0 := h ⟨by norm_num, le_rfl⟩
  have huIcc : Set.uIcc (-1 : ℝ) 0 = Set.Icc (-1) 0 := Set.uIcc_of_le (by norm_num)
  ext
  · simp only [dzAdjointProj_fst, h0]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by rw [h (huIcc ▸ hs)]
  · simp only [dzAdjointProj_snd, h0]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by rw [h (huIcc ▸ hs)]

private lemma intervalIntegrable_weight1_mul {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume (-1) 0) :
    IntervalIntegrable (fun s ↦ (2 * s + 4 / 3) * u s) volume (-1) 0 :=
  hu.continuousOn_mul (by fun_prop)

private lemma intervalIntegrable_weight2_mul {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume (-1) 0) :
    IntervalIntegrable (fun s ↦ (-2 : ℝ) * u s) volume (-1) 0 :=
  hu.const_mul (-2)

/-- Additivity of $B^\dagger$ on interval-integrable histories on $[-1, 0]$. -/
theorem dzAdjointProj_add {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume (-1) 0) (hv : IntervalIntegrable v volume (-1) 0) :
    dzAdjointProj (fun s ↦ u s + v s) =
      ((dzAdjointProj u).1 + (dzAdjointProj v).1, (dzAdjointProj u).2 + (dzAdjointProj v).2) := by
  ext
  · simp only [dzAdjointProj_fst]
    have h1 : (fun s ↦ (2 * s + 4 / 3) * (u s + v s)) =
        fun s ↦ (2 * s + 4 / 3) * u s + (2 * s + 4 / 3) * v s := by ext s; ring
    rw [h1, intervalIntegral.integral_add (intervalIntegrable_weight1_mul hu)
      (intervalIntegrable_weight1_mul hv)]
    ring
  · simp only [dzAdjointProj_snd]
    have h2 : (fun s ↦ (-2 : ℝ) * (u s + v s)) = fun s ↦ (-2 : ℝ) * u s + (-2 : ℝ) * v s := by
      ext s; ring
    rw [h2, intervalIntegral.integral_add (intervalIntegrable_weight2_mul hu)
      (intervalIntegrable_weight2_mul hv)]
    ring

/-- Homogeneity of $B^\dagger$ under scalar multiplication. -/
theorem dzAdjointProj_const_mul (c : ℝ) (u : ℝ → ℝ) :
    dzAdjointProj (fun s ↦ c * u s) = (c * (dzAdjointProj u).1, c * (dzAdjointProj u).2) := by
  ext
  · simp only [dzAdjointProj_fst]
    have h1 : (fun s ↦ (2 * s + 4 / 3) * (c * u s)) =
        fun s ↦ c * ((2 * s + 4 / 3) * u s) := by ext s; ring
    rw [h1, intervalIntegral.integral_const_mul]
    ring
  · simp only [dzAdjointProj_snd]
    have h2 : (fun s ↦ (-2 : ℝ) * (c * u s)) = fun s ↦ c * ((-2 : ℝ) * u s) := by ext s; ring
    rw [h2, intervalIntegral.integral_const_mul]
    ring

private lemma integral_poly_neg_one_zero (F f : ℝ → ℝ)
    (hF : ∀ s ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt F (f s) s)
    (hf : Continuous f) :
    ∫ s in (-1 : ℝ)..0, f s = F 0 - F (-1) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf.intervalIntegrable (-1) 0)

/-- Biorthogonality on the first basis function: $B^\dagger(1) = (1, 0)$. -/
theorem dzAdjointProj_const_one : dzAdjointProj (fun _ ↦ 1) = (1, 0) := by
  ext
  · simp only [dzAdjointProj_fst, mul_one]
    have hi : ∫ s in (-1 : ℝ)..0, (2 * s + 4 / 3) = 1 / 3 := by
      rw [integral_poly_neg_one_zero (fun s ↦ s ^ 2 + (4 / 3) * s) (fun s ↦ 2 * s + 4 / 3)
        (fun s _ ↦ ((hasDerivAt_pow 2 s).add ((hasDerivAt_id s).const_mul (4 / 3))).congr_deriv
          (by ring)) (by fun_prop)]
      norm_num
    rw [hi]; norm_num
  · simp only [dzAdjointProj_snd, mul_one, intervalIntegral.integral_const, sub_neg_eq_add,
      zero_add, smul_eq_mul]
    norm_num

/-- Biorthogonality on the second basis function: $B^\dagger(\theta \mapsto \theta) = (0, 1)$. -/
theorem dzAdjointProj_id : dzAdjointProj (fun s ↦ s) = (0, 1) := by
  ext
  · simp only [dzAdjointProj_fst, mul_zero, zero_add]
    rw [integral_poly_neg_one_zero (fun s ↦ (2 / 3) * s ^ 3 + (2 / 3) * s ^ 2)
      (fun s ↦ (2 * s + 4 / 3) * s)
      (fun s _ ↦ (((hasDerivAt_pow 3 s).const_mul (2 / 3)).add
        ((hasDerivAt_pow 2 s).const_mul (2 / 3))).congr_deriv (by ring)) (by fun_prop)]
    norm_num
  · simp only [dzAdjointProj_snd, mul_zero, zero_add]
    rw [integral_poly_neg_one_zero (fun s ↦ -(s ^ 2)) (fun s ↦ (-2 : ℝ) * s)
      (fun s _ ↦ (hasDerivAt_pow 2 s).neg.congr_deriv (by ring)) (by fun_prop)]
    norm_num

/-- Biorthogonality $B^\dagger B = I_2$: for every $x_c \in \mathbb{R}^2$,
$B^\dagger(B x_c) = x_c$. -/
@[simp] theorem dzAdjointProj_dzCenterEmbed (x_c : ℝ × ℝ) :
    dzAdjointProj (dzCenterEmbed x_c) = x_c := by
  have hfun : dzCenterEmbed x_c = fun s ↦ x_c.1 * (1 : ℝ) + x_c.2 * s := by
    ext s; simp [dzCenterEmbed_apply]
  have h2 : IntervalIntegrable (fun s : ℝ ↦ x_c.2 * s) volume (-1) 0 :=
    (by fun_prop : Continuous fun s : ℝ ↦ x_c.2 * s).intervalIntegrable (-1) 0
  rw [hfun, dzAdjointProj_add intervalIntegrable_const h2,
    dzAdjointProj_const_mul, dzAdjointProj_const_mul, dzAdjointProj_const_one, dzAdjointProj_id]
  ext <;> simp

/-- Idempotence of the spectral projection $P = B B^\dagger$: $P^2 = P$. -/
@[simp] theorem dzSpectralProj_idem (u : ℝ → ℝ) :
    dzSpectralProj (dzSpectralProj u) = dzSpectralProj u := by
  rw [dzSpectralProj_def, dzSpectralProj_def, dzAdjointProj_dzCenterEmbed]

/-- For every continuous history $u$ on $[-1, 0]$, the complementary component $u - P u$ lies in
$\ker B^\dagger$. -/
theorem dzAdjointProj_sub_dzSpectralProj {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc (-1) 0)) :
    dzAdjointProj (fun s ↦ u s - dzSpectralProj u s) = (0, 0) := by
  have hu_int : IntervalIntegrable u volume (-1) 0 :=
    hu.intervalIntegrable_of_Icc (by norm_num)
  have hp_int : IntervalIntegrable (fun s ↦ (-1 : ℝ) * dzSpectralProj u s) volume (-1) 0 := by
    have hcont : Continuous (fun s : ℝ ↦ (-1 : ℝ) * ((dzAdjointProj u).1 + (dzAdjointProj u).2 * s))
        := by fun_prop
    simpa only [dzSpectralProj_apply] using hcont.intervalIntegrable (-1) 0
  have hsub : (fun s ↦ u s - dzSpectralProj u s) = fun s ↦ u s + (-1 : ℝ) * dzSpectralProj u s := by
    ext s; ring
  rw [hsub, dzAdjointProj_add hu_int hp_int, dzAdjointProj_const_mul,
    dzSpectralProj_def, dzAdjointProj_dzCenterEmbed]
  ext <;> ring

/-- Jordan block $J_0 = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ representing $A$ on the
center eigenspace $\mathrm{span}\,B$. -/
def dzJordanMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]

lemma dzJordanMatrix_def : dzJordanMatrix = Matrix.of ![![0, 1], ![0, 0]] := by rfl

/-- Action of $J_0$ on coordinate vectors $[x_{c,1}, x_{c,2}]^T$. -/
theorem dzJordanMatrix_mulVec (x_c : ℝ × ℝ) :
    dzJordanMatrix.mulVec ![x_c.1, x_c.2] = ![x_c.2, 0] := by
  ext i
  fin_cases i <;> simp [dzJordanMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Restricted spectral action $B^\dagger (A B x_c) = (x_{c,2}, 0) = J_0 x_c$. -/
theorem dzAdjointProj_deriv_dzCenterEmbed (x_c : ℝ × ℝ) :
    dzAdjointProj (fun θ ↦ deriv (dzCenterEmbed x_c) θ) = (x_c.2, 0) := by
  have hder : (fun θ ↦ deriv (dzCenterEmbed x_c) θ) = fun _ ↦ x_c.2 * (1 : ℝ) := by
    ext θ; simp [(hasDerivAt_dzCenterEmbed x_c θ).deriv]
  rw [hder, dzAdjointProj_const_mul, dzAdjointProj_const_one]
  ext <;> ring

/-- Full operator intertwining $B^\dagger (A u) = ((B^\dagger u)_2, 0) = J_0 (B^\dagger u)$ for
any continuous history $u$ on $[-1, 0]$ differentiable on $(-1, 0)$ with continuous derivative $u'$
on $[-1, 0]$ satisfying the domain boundary condition $u'(0) = L(u)$. -/
theorem dzAdjointProj_deriv {u u' : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc (-1) 0))
    (hu : ∀ s ∈ Set.Ioo (-1 : ℝ) 0, HasDerivAt u (u' s) s)
    (hu' : ContinuousOn u' (Set.Icc (-1) 0))
    (hbc : u' 0 = dzLinearFunctional u) :
    dzAdjointProj u' = ((dzAdjointProj u).2, 0) := by
  have hu_int : IntervalIntegrable u volume (-1) 0 :=
    hu_cont.intervalIntegrable_of_Icc (by norm_num)
  have hu'_int : IntervalIntegrable u' volume (-1) 0 :=
    hu'.intervalIntegrable_of_Icc (by norm_num)
  have hftc_u : ∫ s in (-1 : ℝ)..0, u' s = u 0 - u (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hu_cont hu hu'_int
  have hprod_cont : ContinuousOn (fun t ↦ (2 * t + 4 / 3) * u t) (Set.Icc (-1) 0) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn.mul hu_cont
  have hprod_deriv : ∀ s ∈ Set.Ioo (-1 : ℝ) 0,
      HasDerivAt (fun t ↦ (2 * t + 4 / 3) * u t)
        (2 * u s + (2 * s + 4 / 3) * u' s) s := fun s hs ↦ by
    have hw : HasDerivAt (fun t : ℝ ↦ 2 * t + 4 / 3) 2 s :=
      (((hasDerivAt_id s).const_mul (2 : ℝ)).add (hasDerivAt_const s (4 / 3 : ℝ))).congr_deriv
        (by ring)
    exact (hw.mul (hu s hs)).congr_deriv (by ring)
  have hprod_int : IntervalIntegrable (fun s ↦ 2 * u s + (2 * s + 4 / 3) * u' s) volume (-1) 0 :=
    (hu_int.const_mul 2).add (intervalIntegrable_weight1_mul hu'_int)
  have hftc_prod := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num) hprod_cont hprod_deriv hprod_int
  rw [intervalIntegral.integral_add (hu_int.const_mul 2) (intervalIntegrable_weight1_mul hu'_int)]
    at hftc_prod
  have hneg2 : ∫ s in (-1 : ℝ)..0, (-2 : ℝ) * u s = -(∫ s in (-1 : ℝ)..0, 2 * u s) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  ext
  · simp only [dzAdjointProj_fst, dzAdjointProj_snd, hbc, dzLinearFunctional_apply]
    linarith [hftc_prod, hneg2]
  · simp only [dzAdjointProj_snd, hbc, dzLinearFunctional_apply,
      intervalIntegral.integral_const_mul, hftc_u]
    ring

end SpectralProjection

/-! ### 3. Hopf Expansion and Parameter Unfolding $(p, q)$ Near $\mathbf{DZ}$ -/

section ParameterUnfolding

/-- Quadratic Taylor expansion of the principal Hopf curve $\mathbf{H}$ near $\mathbf{DZ}$:
$\alpha(\omega) = 1 - \omega^2 / 3 + O(\omega^4)$ and
$\beta(\omega) = -1 - \omega^2 / 6 + O(\omega^4)$ on $(-1, 1)$. -/
theorem exists_hayesHopfCurve_quad_expansion :
    ∃ C > 0, ∀ ω ∈ Set.Ioo (-1 : ℝ) 1,
      |(hayesHopfCurve ω).1 - (1 - ω ^ 2 / 3)| ≤ C * ω ^ 4 ∧
        |(hayesHopfCurve ω).2 - (-1 - ω ^ 2 / 6)| ≤ C * ω ^ 4 := by
  obtain ⟨C, hC, htaylor⟩ := ODE.exists_hayesHopfCurve_taylor_four
  refine ⟨C + 1 / 45, by linarith, fun ω hω ↦ ?_⟩
  rcases htaylor ω hω with ⟨h1, h2⟩
  have habs_le : |ω| ≤ 1 := (abs_lt.mpr hω).le
  have hω4_nn : 0 ≤ ω ^ 4 := by positivity
  have hpow : |ω| ^ 6 ≤ ω ^ 4 := by
    have hsq : |ω| ^ 2 ≤ 1 := by nlinarith [abs_nonneg ω]
    calc |ω| ^ 6 = (|ω| ^ 2) ^ 2 * |ω| ^ 2 := by ring
      _ = ω ^ 4 * |ω| ^ 2 := by rw [sq_abs]; ring
      _ ≤ ω ^ 4 * 1 := mul_le_mul_of_nonneg_left hsq hω4_nn
      _ = ω ^ 4 := mul_one _
  have hCpow : C * |ω| ^ 6 ≤ C * ω ^ 4 := mul_le_mul_of_nonneg_left hpow hC.le
  constructor
  · have htri : |(hayesHopfCurve ω).1 - (1 - ω ^ 2 / 3)| ≤
        |(hayesHopfCurve ω).1 - (1 - ω ^ 2 / 3 - ω ^ 4 / 45)| + |-(ω ^ 4 / 45)| := by
      have heq : (hayesHopfCurve ω).1 - (1 - ω ^ 2 / 3) =
          ((hayesHopfCurve ω).1 - (1 - ω ^ 2 / 3 - ω ^ 4 / 45)) + -(ω ^ 4 / 45) := by ring
      rw [heq]; exact abs_add_le _ _
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ ω ^ 4 / 45)] at htri
    linarith
  · have htri : |(hayesHopfCurve ω).2 - (-1 - ω ^ 2 / 6)| ≤
        |(hayesHopfCurve ω).2 - (-1 - ω ^ 2 / 6 - 7 * ω ^ 4 / 360)| + |-(7 * ω ^ 4 / 360)| := by
      have heq : (hayesHopfCurve ω).2 - (-1 - ω ^ 2 / 6) =
          ((hayesHopfCurve ω).2 - (-1 - ω ^ 2 / 6 - 7 * ω ^ 4 / 360)) + -(7 * ω ^ 4 / 360) := by
        ring
      rw [heq]; exact abs_add_le _ _
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 7 * ω ^ 4 / 360)] at htri
    linarith

/-- Printed parameter transformation from `\label{eq:alphabeta_to_pg}` (line 455), containing the
second-row sign typo $[-1 / 6, 1 / 2]$. -/
noncomputable def printedDZParamMap (pq : ℝ × ℝ) : ℝ × ℝ :=
  (1 + pq.1 / 3 + pq.2 / 2, -1 - pq.1 / 6 + pq.2 / 2)

lemma printedDZParamMap_def (pq : ℝ × ℝ) :
    printedDZParamMap pq = (1 + pq.1 / 3 + pq.2 / 2, -1 - pq.1 / 6 + pq.2 / 2) := by rfl

@[simp] lemma printedDZParamMap_apply (p q : ℝ) :
    printedDZParamMap (p, q) = (1 + p / 3 + q / 2, -1 - p / 6 + q / 2) := by rfl

/-- Repaired parameter unfolding $(\alpha, \beta) = (1 + p/3 + q/2, -1 + p/6 - q/2)$ aligning
$\mathbf{Z}$ with $\{p = 0\}$ and the quadratic tangent of $\mathbf{H}$ with $\{q = 0, p \le 0\}$.
-/
noncomputable def dzParamMap (pq : ℝ × ℝ) : ℝ × ℝ :=
  (1 + pq.1 / 3 + pq.2 / 2, -1 + pq.1 / 6 - pq.2 / 2)

lemma dzParamMap_def (pq : ℝ × ℝ) :
    dzParamMap pq = (1 + pq.1 / 3 + pq.2 / 2, -1 + pq.1 / 6 - pq.2 / 2) := by rfl

@[simp] lemma dzParamMap_apply (p q : ℝ) :
    dzParamMap (p, q) = (1 + p / 3 + q / 2, -1 + p / 6 - q / 2) := by rfl

/-- Inverse of `dzParamMap`, recovering $(p, q)$ from $(\alpha, \beta)$. -/
noncomputable def dzParamInv (αβ : ℝ × ℝ) : ℝ × ℝ :=
  (2 * (αβ.1 + αβ.2), (2 / 3) * (αβ.1 - 1) - (4 / 3) * (αβ.2 + 1))

lemma dzParamInv_def (αβ : ℝ × ℝ) :
    dzParamInv αβ = (2 * (αβ.1 + αβ.2), (2 / 3) * (αβ.1 - 1) - (4 / 3) * (αβ.2 + 1)) := by rfl

@[simp] lemma dzParamInv_apply (α β : ℝ) :
    dzParamInv (α, β) = (2 * (α + β), (2 / 3) * (α - 1) - (4 / 3) * (β + 1)) := by rfl

@[simp] theorem dzParamInv_dzParamMap (pq : ℝ × ℝ) : dzParamInv (dzParamMap pq) = pq := by
  rcases pq with ⟨p, q⟩; ext <;> simp <;> ring

@[simp] theorem dzParamMap_dzParamInv (αβ : ℝ × ℝ) : dzParamMap (dzParamInv αβ) = αβ := by
  rcases αβ with ⟨α, β⟩; ext <;> simp <;> ring

/-- Affine bijection $(p, q) \leftrightarrow (\alpha, \beta)$ centered at $\mathbf{DZ}$. -/
noncomputable def dzParamEquiv : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := dzParamMap
  invFun := dzParamInv
  left_inv := dzParamInv_dzParamMap
  right_inv := dzParamMap_dzParamInv

@[simp] lemma dzParamEquiv_apply (pq : ℝ × ℝ) : dzParamEquiv pq = dzParamMap pq := by rfl

@[simp] lemma dzParamEquiv_symm_apply (αβ : ℝ × ℝ) : dzParamEquiv.symm αβ = dzParamInv αβ := by rfl

/-- `dzParamMap` maps the origin $(0, 0)$ to $\mathbf{DZ} = (1, -1)$. -/
theorem dzParamMap_zero : dzParamMap (0, 0) = doubleZeroPoint := by
  ext <;> simp [doubleZeroPoint_fst, doubleZeroPoint_snd]

/-- `dzParamMap (p, q)` lies on the zero-eigenvalue line $\mathbf{Z}$ if and only if $p = 0$. -/
theorem dzParamMap_mem_zeroEigenvalueLine_iff (p q : ℝ) :
    dzParamMap (p, q) ∈ zeroEigenvalueLine ↔ p = 0 := by
  rw [mem_zeroEigenvalueLine_iff, dzParamMap_apply]
  constructor <;> intro h <;> linarith

/-- Along the negative $p$-axis $(-\omega^2, 0)$, `dzParamMap` matches the quadratic tangent
$(1 - \omega^2 / 3, -1 - \omega^2 / 6)$ of the principal Hopf curve $\mathbf{H}$ at
$\mathbf{DZ}$. -/
theorem dzParamMap_neg_sq_zero (ω : ℝ) :
    dzParamMap (-(ω ^ 2), 0) = (1 - ω ^ 2 / 3, -1 - ω ^ 2 / 6) := by
  ext <;> simp <;> ring

/-- Source discrepancy for `\label{eq:alphabeta_to_pg}` (line 455): `printedDZParamMap` sends
$(0, 1)$ to $(3 / 2, -1 / 2) \notin \mathbf{Z}$ and maps $(-\omega^2, 0)$ for $\omega \ne 0$
strictly above $\beta = -1$ (away from $\mathbf{H}$). -/
theorem erratum_printedDZParamMap :
    printedDZParamMap (0, 1) = (3 / 2, -1 / 2) ∧
      printedDZParamMap (0, 1) ∉ zeroEigenvalueLine ∧
      ∀ ω : ℝ, ω ≠ 0 → -1 < (printedDZParamMap (-(ω ^ 2), 0)).2 := by
  refine ⟨by ext <;> simp <;> norm_num, ?_, fun ω hω ↦ ?_⟩
  · rw [mem_zeroEigenvalueLine_iff, printedDZParamMap_apply]; norm_num
  · rw [printedDZParamMap_apply]; dsimp only; nlinarith [sq_pos_of_ne_zero hω]

/-- Nonlinear perturbation $N_{(p,q,b)}(u) = f_{\mathrm{dzParamMap}(p,q), b}(u) - L(u)$ relative
to the $\mathbf{DZ}$ linearization $L(u) = u(0) - u(-1)$. -/
noncomputable def dzNonlinearPerturbation (p q b : ℝ) (u : ℝ → ℝ) : ℝ :=
  sdDDERHS (dzParamMap (p, q)).1 (dzParamMap (p, q)).2 b u - dzLinearFunctional u

lemma dzNonlinearPerturbation_def (p q b : ℝ) (u : ℝ → ℝ) :
    dzNonlinearPerturbation p q b u =
      sdDDERHS (dzParamMap (p, q)).1 (dzParamMap (p, q)).2 b u - dzLinearFunctional u := by rfl

@[simp] lemma dzNonlinearPerturbation_apply (p q b : ℝ) (u : ℝ → ℝ) :
    dzNonlinearPerturbation p q b u =
      sdDDERHS (dzParamMap (p, q)).1 (dzParamMap (p, q)).2 b u - dzLinearFunctional u := by rfl

/-- Exact decomposition $L(u) + N_{(p,q,b)}(u) = f_{\mathrm{dzParamMap}(p,q), b}(u)$. -/
theorem dzLinearFunctional_add_dzNonlinearPerturbation (p q b : ℝ) (u : ℝ → ℝ) :
    dzLinearFunctional u + dzNonlinearPerturbation p q b u =
      sdDDERHS (dzParamMap (p, q)).1 (dzParamMap (p, q)).2 b u := by
  rw [dzNonlinearPerturbation_apply]; ring

/-- Printed nonlinear part $f_{(p,q)}(u) = (p/6 - q/2) u(0) + (p/6 + q) u(-1 - u(-b))$ from
line 498. -/
noncomputable def printedDZNonlinearPart (p q b : ℝ) (u : ℝ → ℝ) : ℝ :=
  (p / 6 - q / 2) * u 0 + (p / 6 + q) * u (-1 - u (-b))

lemma printedDZNonlinearPart_def (p q b : ℝ) (u : ℝ → ℝ) :
    printedDZNonlinearPart p q b u =
      (p / 6 - q / 2) * u 0 + (p / 6 + q) * u (-1 - u (-b)) := by rfl

@[simp] lemma printedDZNonlinearPart_apply (p q b : ℝ) (u : ℝ → ℝ) :
    printedDZNonlinearPart p q b u =
      (p / 6 - q / 2) * u 0 + (p / 6 + q) * u (-1 - u (-b)) := by rfl

/-- Source discrepancy for line 498: `printedDZNonlinearPart` vanishes identically at
$(p, q) = (0, 0)$, whereas `dzNonlinearPerturbation` is nonzero on the center mode
$\theta \mapsto 1 + \theta$ at $b = 0$. -/
theorem erratum_printedDZNonlinearPart_zero :
    (∀ b : ℝ, ∀ u : ℝ → ℝ, printedDZNonlinearPart 0 0 b u = 0) ∧
      dzNonlinearPerturbation 0 0 0 (fun θ ↦ 1 + θ) = 1 := by
  refine ⟨fun b u ↦ by simp [printedDZNonlinearPart_apply], ?_⟩
  simp [dzNonlinearPerturbation_apply, dzParamMap_apply, sdDDERHS_apply, dzLinearFunctional_apply]

end ParameterUnfolding

/-! ### 4. Coordinate Map, Appendix A Homological System, and Lemma 1 -/

section HomologicalSystemAndLemma1

/-- Coordinate transformation $x_c = \begin{bmatrix} 1 & 1/3 \\ 0 & 1 \end{bmatrix} y_c$ from
`\label{eq:xctrafo}`. -/
noncomputable def dzCoordMap (y_c : ℝ × ℝ) : ℝ × ℝ := (y_c.1 + y_c.2 / 3, y_c.2)

lemma dzCoordMap_def (y_c : ℝ × ℝ) : dzCoordMap y_c = (y_c.1 + y_c.2 / 3, y_c.2) := by rfl

@[simp] lemma dzCoordMap_apply (y w : ℝ) : dzCoordMap (y, w) = (y + w / 3, w) := by rfl

/-- Inverse coordinate transformation $y_c = \begin{bmatrix} 1 & -1/3 \\ 0 & 1 \end{bmatrix} x_c$.
-/
noncomputable def dzCoordInv (x_c : ℝ × ℝ) : ℝ × ℝ := (x_c.1 - x_c.2 / 3, x_c.2)

lemma dzCoordInv_def (x_c : ℝ × ℝ) : dzCoordInv x_c = (x_c.1 - x_c.2 / 3, x_c.2) := by rfl

@[simp] lemma dzCoordInv_apply (x₁ x₂ : ℝ) : dzCoordInv (x₁, x₂) = (x₁ - x₂ / 3, x₂) := by rfl

/-- Linear isomorphism $y_c \mapsto x_c$ on $\mathbb{R}^2$ implementing `\label{eq:xctrafo}`. -/
noncomputable def dzCoordEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun := dzCoordMap
  map_add' a b := by
    ext
    · simp [dzCoordMap_def]; ring
    · simp [dzCoordMap_def]
  map_smul' c a := by
    ext
    · simp [dzCoordMap_def]; ring
    · simp [dzCoordMap_def]
  invFun := dzCoordInv
  left_inv a := by ext <;> simp [dzCoordMap_def, dzCoordInv_def]
  right_inv a := by ext <;> simp [dzCoordMap_def, dzCoordInv_def]

@[simp] lemma dzCoordEquiv_apply (y_c : ℝ × ℝ) : dzCoordEquiv y_c = dzCoordMap y_c := by rfl

@[simp] lemma dzCoordEquiv_symm_apply (x_c : ℝ × ℝ) :
    dzCoordEquiv.symm x_c = dzCoordInv x_c := by rfl

/-- Evaluation of $B^\dagger$ on the quadratic monomial $\theta \mapsto \theta^2 / 2$:
$B^\dagger(\theta^2 / 2) = (-1 / 36, -1 / 3)$. -/
theorem dzAdjointProj_half_sq : dzAdjointProj (fun θ ↦ θ ^ 2 / 2) = (-1 / 36, -1 / 3) := by
  ext
  · simp only [dzAdjointProj_fst, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, mul_zero, zero_add]
    rw [integral_poly_neg_one_zero (fun s ↦ (1 / 4) * s ^ 4 + (2 / 9) * s ^ 3)
      (fun s ↦ (2 * s + 4 / 3) * (s ^ 2 / 2))
      (fun s _ ↦ (((hasDerivAt_pow 4 s).const_mul (1 / 4)).add
        ((hasDerivAt_pow 3 s).const_mul (2 / 9))).congr_deriv (by ring)) (by fun_prop)]
    norm_num
  · simp only [dzAdjointProj_snd, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, mul_zero, zero_add]
    rw [integral_poly_neg_one_zero (fun s ↦ -(s ^ 3 / 3)) (fun s ↦ (-2 : ℝ) * (s ^ 2 / 2))
      (fun s _ ↦ ((hasDerivAt_pow 3 s).div_const 3).neg.congr_deriv (by ring)) (by fun_prop)]
    norm_num

private lemma dzAdjointProj_sixth_cube :
    dzAdjointProj (fun θ ↦ θ ^ 3 / 6) = (1 / 90, 1 / 12) := by
  ext
  · simp only [dzAdjointProj_fst, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, mul_zero, zero_add]
    rw [integral_poly_neg_one_zero (fun s ↦ (1 / 15) * s ^ 5 + (1 / 18) * s ^ 4)
      (fun s ↦ (2 * s + 4 / 3) * (s ^ 3 / 6))
      (fun s _ ↦ (((hasDerivAt_pow 5 s).const_mul (1 / 15)).add
        ((hasDerivAt_pow 4 s).const_mul (1 / 18))).congr_deriv (by ring)) (by fun_prop)]
    norm_num
  · simp only [dzAdjointProj_snd, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, mul_zero, zero_add]
    rw [integral_poly_neg_one_zero (fun s ↦ -(s ^ 4 / 12)) (fun s ↦ (-2 : ℝ) * (s ^ 3 / 6))
      (fun s _ ↦ ((hasDerivAt_pow 4 s).div_const 12).neg.congr_deriv (by ring)) (by fun_prop)]
    norm_num

/-- Exact evaluation of $(w'(0) - L[w], (B^\dagger w)_1, (B^\dagger w)_2)$ on the quadratic
ansatz $w(\theta) = h_0 + g_1 \theta + \frac{1}{2} g_2 \theta^2$. -/
theorem dzHomological_poly_eval (h₀ g₁ g₂ : ℝ) :
    let w : ℝ → ℝ := fun θ ↦ h₀ + g₁ * θ + (1 / 2) * g₂ * θ ^ 2
    (deriv w 0 - dzLinearFunctional w, (dzAdjointProj w).1, (dzAdjointProj w).2) =
      ((1 / 2) * g₂, h₀ - (1 / 36) * g₂, g₁ - (1 / 3) * g₂) := by
  intro w
  have hdw : HasDerivAt w g₁ 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) h₀).add ((hasDerivAt_id (0 : ℝ)).const_mul g₁)
    have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2) * g₂)
    exact (h1.add h2).congr_deriv (by ring)
  have hsplit : w = fun θ ↦ dzCenterEmbed (h₀, g₁) θ + g₂ * (θ ^ 2 / 2) := by
    ext θ; simp [w, dzCenterEmbed_apply]; ring
  have hproj : dzAdjointProj w = (h₀ - (1 / 36) * g₂, g₁ - (1 / 3) * g₂) := by
    have hc1 : IntervalIntegrable (dzCenterEmbed (h₀, g₁)) volume (-1) 0 := by
      rw [dzCenterEmbed_def]; exact (by fun_prop : Continuous _).intervalIntegrable (-1) 0
    have hc2 : IntervalIntegrable (fun θ : ℝ ↦ g₂ * (θ ^ 2 / 2)) volume (-1) 0 :=
      (by fun_prop : Continuous _).intervalIntegrable (-1) 0
    rw [hsplit, dzAdjointProj_add hc1 hc2, dzAdjointProj_dzCenterEmbed,
      dzAdjointProj_const_mul, dzAdjointProj_half_sq]
    ext <;> dsimp only <;> ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [hdw.deriv, dzLinearFunctional_apply]; dsimp only [w]; ring
  · rw [hproj]
  · rw [hproj]

/-- True $3 \times 3$ homological coefficient matrix for $(h_0, g_1, g_2)$ in Appendix A. -/
noncomputable def dzHomologicalMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 1 / 2], ![1, 0, -1 / 36], ![0, 1, -1 / 3]]

lemma dzHomologicalMatrix_def :
    dzHomologicalMatrix = Matrix.of ![![0, 0, 1 / 2], ![1, 0, -1 / 36], ![0, 1, -1 / 3]] := by rfl

/-- Printed $3 \times 3$ matrix $M$ from Appendix A (lines 1038–1042), whose first row is
$[0, -1, 3 / 2]$ (from computing $B'(0) - L[\int_0^\theta B]$ instead of
$B(0) - L[\int_0^\theta B]$). -/
noncomputable def printedAppendixMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1, 3 / 2], ![1, 0, -1 / 36], ![0, 1, -1 / 3]]

lemma printedAppendixMatrix_def :
    printedAppendixMatrix =
      Matrix.of ![![0, -1, 3 / 2], ![1, 0, -1 / 36], ![0, 1, -1 / 3]] := by rfl

/-- `dzHomologicalMatrix` is invertible with determinant $1 / 2$. -/
theorem det_dzHomologicalMatrix : dzHomologicalMatrix.det = 1 / 2 := by
  rw [dzHomologicalMatrix_def, Matrix.det_fin_three]; norm_num

/-- `printedAppendixMatrix` has determinant $7 / 6$. -/
theorem det_printedAppendixMatrix : printedAppendixMatrix.det = 7 / 6 := by
  rw [printedAppendixMatrix_def, Matrix.det_fin_three]; norm_num

/-- Source discrepancy for Appendix A (lines 1033–1042): solving $M [h_0, g_1, g_2]^T = [1, 0, 0]^T$
with `printedAppendixMatrix` gives $g_2 = 6 / 7$ instead of $2$ (which would change the coefficient
$2 y \dot{y}$ in Lemma 1 to $(12 / 7) y \dot{y}$), whereas `dzHomologicalMatrix` gives $g_2 = 2$.
-/
theorem erratum_printedAppendixMatrix_coeff :
    printedAppendixMatrix.mulVec ![1 / 42, 2 / 7, 6 / 7] = ![1, 0, 0] ∧
      dzHomologicalMatrix.mulVec ![1 / 18, 2 / 3, 2] = ![1, 0, 0] := by
  constructor <;> (ext i; fin_cases i <;>
    simp [printedAppendixMatrix_def, dzHomologicalMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> norm_num)

/-- All-orders homological reduction theorem (Section `\label{sec:degDZ}` line 474 and Appendix
`\label{app:ex}`): for any continuous inhomogeneity $r$ on $[-1, 0]$ with $B^\dagger r = (0, 0)$,
its primitive $\Phi(\theta) = \int_0^\theta r(s)\,ds$ satisfies $r(0) - L(\Phi) = 0$ and
$(B^\dagger \Phi)_2 = 0$; consequently, $w(\theta) = h_0 + g_1 \theta + \frac{1}{2} g_2 \theta^2 +
\Phi(\theta)$ satisfies the boundary condition and orthogonality $B^\dagger w = (0, 0)$ if and only
if $g_2 = 2 \cdot \mathrm{rhs_{bc}}$, $g_1 = g_2 / 3$, and $h_0 = g_2 / 36 - (B^\dagger \Phi)_1$,
so `(dzCoordInv (x_c.2 + g₁, g₂)).1 = x_c.2` ($\dot{y}_{c,1} = y_{c,2}$) holds at all orders. -/
theorem dzHomological_all_orders_reduction {r : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Set.Icc (-1) 0)) (hr_orth : dzAdjointProj r = (0, 0))
    (h₀ g₁ g₂ rhs_bc : ℝ) :
    let Φ : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, r s
    let w : ℝ → ℝ := fun θ ↦ h₀ + g₁ * θ + (1 / 2) * g₂ * θ ^ 2 + Φ θ
    (r 0 - dzLinearFunctional Φ = 0) ∧
      ((dzAdjointProj Φ).2 = 0) ∧
      (((g₁ + r 0) - dzLinearFunctional w = rhs_bc ∧ dzAdjointProj w = (0, 0)) ↔
        (g₂ = 2 * rhs_bc ∧ g₁ = g₂ / 3 ∧ h₀ = g₂ / 36 - (dzAdjointProj Φ).1)) := by
  intro Φ w
  have hr_int : IntervalIntegrable r volume (-1) 0 :=
    hr_cont.intervalIntegrable_of_Icc (by norm_num)
  have hr2 : 2 * r 0 + ∫ s in (-1 : ℝ)..0, (-2 : ℝ) * r s = 0 := by
    simpa [dzAdjointProj_snd] using congrArg Prod.snd hr_orth
  have hbc_Φ : r 0 = dzLinearFunctional Φ := by
    have hsymm : Φ (-1) = -(∫ s in (-1 : ℝ)..0, r s) := by
      simpa [Φ] using intervalIntegral.integral_symm (-1 : ℝ) (0 : ℝ) (f := r)
    rw [intervalIntegral.integral_const_mul] at hr2
    rw [dzLinearFunctional_apply, show Φ 0 = 0 by simp [Φ], hsymm]
    linarith
  have hΦ_cont : ContinuousOn Φ (Set.Icc (-1) 0) := by
    have hu : Set.uIcc (-1 : ℝ) 0 = Set.Icc (-1) 0 := Set.uIcc_of_le (by norm_num)
    simpa [Φ, hu] using intervalIntegral.continuousOn_primitive_interval' hr_int
      (by rw [hu]; exact ⟨by norm_num, le_rfl⟩)
  have hΦ_deriv : ∀ s ∈ Set.Ioo (-1 : ℝ) 0, HasDerivAt Φ (r s) s := fun s hs ↦ by
    have hsub : Set.uIcc (0 : ℝ) s ⊆ Set.uIcc (-1 : ℝ) 0 := by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      exact Set.uIcc_subset_Icc ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2.le⟩
    have hint_s : IntervalIntegrable r volume 0 s := hr_int.mono_set hsub
    have hcont_at : ContinuousAt r s := hr_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hmeas : StronglyMeasurableAtFilter r (𝓝 s) volume :=
      (hr_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    exact intervalIntegral.integral_hasDerivAt_right hint_s hmeas hcont_at
  have hΦ2 : (dzAdjointProj Φ).2 = 0 := by
    have hinter := dzAdjointProj_deriv hΦ_cont hΦ_deriv hr_cont hbc_Φ
    have h1 := congrArg Prod.fst (hinter.symm.trans hr_orth)
    simpa using h1
  have hpoly_int : IntervalIntegrable (fun θ : ℝ ↦ h₀ + g₁ * θ + (1 / 2) * g₂ * θ ^ 2)
      volume (-1) 0 := (by fun_prop : Continuous _).intervalIntegrable (-1) 0
  have hΦ_int : IntervalIntegrable Φ volume (-1) 0 :=
    hΦ_cont.intervalIntegrable_of_Icc (by norm_num)
  have hpe := dzHomological_poly_eval h₀ g₁ g₂
  have hpw1 : (dzAdjointProj (fun θ : ℝ ↦ h₀ + g₁ * θ + (1 / 2) * g₂ * θ ^ 2)).1 =
      h₀ - (1 / 36) * g₂ := congrArg (fun t ↦ t.2.1) hpe
  have hpw2 : (dzAdjointProj (fun θ : ℝ ↦ h₀ + g₁ * θ + (1 / 2) * g₂ * θ ^ 2)).2 =
      g₁ - (1 / 3) * g₂ := congrArg (fun t ↦ t.2.2) hpe
  have hw_proj : dzAdjointProj w = (h₀ - (1 / 36) * g₂ + (dzAdjointProj Φ).1,
      g₁ - (1 / 3) * g₂) := by
    change dzAdjointProj (fun θ ↦ (h₀ + g₁ * θ + (1 / 2) * g₂ * θ ^ 2) + Φ θ) = _
    rw [dzAdjointProj_add hpoly_int hΦ_int, hpw1, hpw2, hΦ2, add_zero]
  have hw_bc : (g₁ + r 0) - dzLinearFunctional w = (1 / 2) * g₂ := by
    rw [dzLinearFunctional_apply]; dsimp only [w]
    rw [hbc_Φ, dzLinearFunctional_apply]; ring
  refine ⟨by linarith, hΦ2, ?_⟩
  rw [hw_bc, hw_proj, Prod.ext_iff]
  dsimp only
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩

/-- Right-hand side $p y + q w + 2 y w + (2 / 3 - 2 b) w^2$ of the second-order center-manifold
ODE at $\mathbf{DZ}$ (Lemma 1, `\label{eq:cmf2}`). -/
noncomputable def cmf2Accel (p q b y w : ℝ) : ℝ :=
  p * y + q * w + 2 * y * w + (2 / 3 - 2 * b) * w ^ 2

lemma cmf2Accel_def (p q b y w : ℝ) :
    cmf2Accel p q b y w = p * y + q * w + 2 * y * w + (2 / 3 - 2 * b) * w ^ 2 := by rfl

@[simp] lemma cmf2Accel_apply (p q b y w : ℝ) :
    cmf2Accel p q b y w = p * y + q * w + 2 * y * w + (2 / 3 - 2 * b) * w ^ 2 := by rfl

/-- Solution of the planar system $\dot{y} = w$, $\dot{w} = \mathrm{cmf2Accel}\;p\;q\;b\;y\;w$
representing the second-order center-manifold ODE at $\mathbf{DZ}$. -/
def IsTruncatedCMF2Sol (p q b : ℝ) (y w : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt y (w t) t ∧ HasDerivAt w (cmf2Accel p q b (y t) (w t)) t

lemma isTruncatedCMF2Sol_def (p q b : ℝ) (y w : ℝ → ℝ) :
    IsTruncatedCMF2Sol p q b y w =
      ∀ t : ℝ, HasDerivAt y (w t) t ∧ HasDerivAt w (cmf2Accel p q b (y t) (w t)) t := by rfl

@[simp] lemma isTruncatedCMF2Sol_iff (p q b : ℝ) (y w : ℝ → ℝ) :
    IsTruncatedCMF2Sol p q b y w ↔
      ∀ t : ℝ, HasDerivAt y (w t) t ∧ HasDerivAt w (cmf2Accel p q b (y t) (w t)) t := by rfl

/-- Second component $g_2^{(2)}(x_c, p, q, b)$ of the quadratic center-manifold vector field in
$x_c$-coordinates. -/
noncomputable def dzQuadRate2 (x_c : ℝ × ℝ) (p q b : ℝ) : ℝ :=
  p * x_c.1 + (-p / 3 + q) * x_c.2 + 2 * x_c.1 * x_c.2 - 2 * b * x_c.2 ^ 2

lemma dzQuadRate2_def (x_c : ℝ × ℝ) (p q b : ℝ) :
    dzQuadRate2 x_c p q b =
      p * x_c.1 + (-p / 3 + q) * x_c.2 + 2 * x_c.1 * x_c.2 - 2 * b * x_c.2 ^ 2 := by rfl

@[simp] lemma dzQuadRate2_apply (x₁ x₂ p q b : ℝ) :
    dzQuadRate2 (x₁, x₂) p q b = p * x₁ + (-p / 3 + q) * x₂ + 2 * x₁ * x₂ - 2 * b * x₂ ^ 2 := by
  rfl

/-- Quadratic center-manifold vector field $g^{(2)}(x_c, p, q, b) = (g_2^{(2)} / 3, g_2^{(2)})$ in
$x_c$-coordinates. -/
noncomputable def dzQuadVectorField (x_c : ℝ × ℝ) (p q b : ℝ) : ℝ × ℝ :=
  (dzQuadRate2 x_c p q b / 3, dzQuadRate2 x_c p q b)

lemma dzQuadVectorField_def (x_c : ℝ × ℝ) (p q b : ℝ) :
    dzQuadVectorField x_c p q b = (dzQuadRate2 x_c p q b / 3, dzQuadRate2 x_c p q b) := by rfl

@[simp] lemma dzQuadVectorField_apply (x_c : ℝ × ℝ) (p q b : ℝ) :
    dzQuadVectorField x_c p q b = (dzQuadRate2 x_c p q b / 3, dzQuadRate2 x_c p q b) := by rfl

/-- Explicit quadratic center-manifold graph $h_2(x_c, p, q, b)(\theta)$ in $x_c$-coordinates. -/
noncomputable def dzQuadGraph (x_c : ℝ × ℝ) (p q b θ : ℝ) : ℝ :=
  x_c.1 + x_c.2 * θ + dzQuadRate2 x_c p q b * (1 / 36 + θ / 3 + θ ^ 2 / 2) +
    x_c.2 * (p + 2 * x_c.2) * (-1 / 540 + θ / 36 + θ ^ 2 / 6 + θ ^ 3 / 6)

lemma dzQuadGraph_def (x_c : ℝ × ℝ) (p q b θ : ℝ) :
    dzQuadGraph x_c p q b θ =
      x_c.1 + x_c.2 * θ + dzQuadRate2 x_c p q b * (1 / 36 + θ / 3 + θ ^ 2 / 2) +
        x_c.2 * (p + 2 * x_c.2) * (-1 / 540 + θ / 36 + θ ^ 2 / 6 + θ ^ 3 / 6) := by rfl

@[simp] lemma dzQuadGraph_apply (x_c : ℝ × ℝ) (p q b θ : ℝ) :
    dzQuadGraph x_c p q b θ =
      x_c.1 + x_c.2 * θ + dzQuadRate2 x_c p q b * (1 / 36 + θ / 3 + θ ^ 2 / 2) +
        x_c.2 * (p + 2 * x_c.2) * (-1 / 540 + θ / 36 + θ ^ 2 / 6 + θ ^ 3 / 6) := by rfl

private lemma dzAdjointProj_poly1 :
    dzAdjointProj (fun θ : ℝ ↦ 1 / 36 + θ / 3 + θ ^ 2 / 2) = (0, 0) := by
  have hfun : (fun θ : ℝ ↦ 1 / 36 + θ / 3 + θ ^ 2 / 2) =
      fun θ ↦ dzCenterEmbed (1 / 36, 1 / 3) θ + (1 : ℝ) * (θ ^ 2 / 2) := by
    ext θ; simp [dzCenterEmbed_apply]; ring
  rw [hfun, dzAdjointProj_add
    (by rw [dzCenterEmbed_def]; exact (by fun_prop : Continuous _).intervalIntegrable (-1) 0)
    ((by fun_prop : Continuous _).intervalIntegrable (-1) 0),
    dzAdjointProj_dzCenterEmbed, dzAdjointProj_const_mul, dzAdjointProj_half_sq]
  ext <;> norm_num

private lemma dzAdjointProj_poly2 :
    dzAdjointProj (fun θ : ℝ ↦ -1 / 540 + θ / 36 + θ ^ 2 / 6 + θ ^ 3 / 6) = (0, 0) := by
  have h1 : (fun θ : ℝ ↦ -1 / 540 + θ / 36 + θ ^ 2 / 6 + θ ^ 3 / 6) =
      fun θ ↦ (dzCenterEmbed (-1 / 540, 1 / 36) θ + (1 / 3 : ℝ) * (θ ^ 2 / 2)) +
        (1 : ℝ) * (θ ^ 3 / 6) := by ext θ; simp [dzCenterEmbed_apply]; ring
  rw [h1, dzAdjointProj_add
    (by rw [dzCenterEmbed_def]; exact (by fun_prop : Continuous _).intervalIntegrable (-1) 0)
    ((by fun_prop : Continuous _).intervalIntegrable (-1) 0),
    dzAdjointProj_add
      (by rw [dzCenterEmbed_def]; exact (by fun_prop : Continuous _).intervalIntegrable (-1) 0)
      ((by fun_prop : Continuous _).intervalIntegrable (-1) 0),
    dzAdjointProj_dzCenterEmbed, dzAdjointProj_const_mul, dzAdjointProj_const_mul,
    dzAdjointProj_half_sq, dzAdjointProj_sixth_cube]
  ext <;> norm_num

/-- Spectral orthogonality (`\label{b:orth}`): the quadratic correction $h_2 - B x_c$ of
`dzQuadGraph` lies in $\ker B^\dagger$. -/
theorem dzAdjointProj_dzQuadGraph_sub_centerEmbed (x_c : ℝ × ℝ) (p q b : ℝ) :
    dzAdjointProj (fun θ ↦ dzQuadGraph x_c p q b θ - dzCenterEmbed x_c θ) = (0, 0) := by
  have hfun : (fun θ ↦ dzQuadGraph x_c p q b θ - dzCenterEmbed x_c θ) =
      fun θ ↦ dzQuadRate2 x_c p q b * (1 / 36 + θ / 3 + θ ^ 2 / 2) +
        (x_c.2 * (p + 2 * x_c.2)) * (-1 / 540 + θ / 36 + θ ^ 2 / 6 + θ ^ 3 / 6) := by
    ext θ; simp [dzQuadGraph_apply, dzCenterEmbed_apply]; ring
  rw [hfun, dzAdjointProj_add ((by fun_prop : Continuous _).intervalIntegrable (-1) 0)
    ((by fun_prop : Continuous _).intervalIntegrable (-1) 0),
    dzAdjointProj_const_mul, dzAdjointProj_const_mul, dzAdjointProj_poly1, dzAdjointProj_poly2]
  ext <;> ring

private lemma deriv_dzQuadGraph_x1 (x₁ x₂ p q b θ : ℝ) :
    deriv (fun s ↦ dzQuadGraph (s, x₂) p q b θ) x₁ =
      1 + (p + 2 * x₂) * (1 / 36 + θ / 3 + θ ^ 2 / 2) := by
  let a : ℝ := 1 + (p + 2 * x₂) * (1 / 36 + θ / 3 + θ ^ 2 / 2)
  let c : ℝ := x₂ * θ + ((-p / 3 + q) * x₂ - 2 * b * x₂ ^ 2) * (1 / 36 + θ / 3 + θ ^ 2 / 2) +
    x₂ * (p + 2 * x₂) * (-1 / 540 + θ / 36 + θ ^ 2 / 6 + θ ^ 3 / 6)
  have hfun : (fun s ↦ dzQuadGraph (s, x₂) p q b θ) = fun s ↦ a * s + c := by
    ext s; simp [dzQuadGraph_apply, dzQuadRate2_apply, a, c]; ring
  rw [hfun]
  exact (((hasDerivAt_id x₁).const_mul a).add (hasDerivAt_const x₁ c)).congr_deriv (by ring)
    |>.deriv

private lemma deriv_dzQuadGraph_x2 (x₁ x₂ p q b θ : ℝ) :
    deriv (fun s ↦ dzQuadGraph (x₁, s) p q b θ) x₂ =
      θ + (-p / 3 + q + 2 * x₁ - 4 * b * x₂) * (1 / 36 + θ / 3 + θ ^ 2 / 2) +
        (p + 4 * x₂) * (-1 / 540 + θ / 36 + θ ^ 2 / 6 + θ ^ 3 / 6) := by
  let P₁ : ℝ := 1 / 36 + θ / 3 + θ ^ 2 / 2
  let P₂ : ℝ := -1 / 540 + θ / 36 + θ ^ 2 / 6 + θ ^ 3 / 6
  let c₀ : ℝ := x₁ + p * x₁ * P₁
  let c₁ : ℝ := θ + (-p / 3 + q + 2 * x₁) * P₁ + p * P₂
  let c₂ : ℝ := -2 * b * P₁ + 2 * P₂
  have hfun : (fun s ↦ dzQuadGraph (x₁, s) p q b θ) = fun s ↦ c₀ + c₁ * s + c₂ * s ^ 2 := by
    ext s; simp [dzQuadGraph_apply, dzQuadRate2_apply, c₀, c₁, c₂, P₁, P₂]; ring
  rw [hfun]
  have hd := ((hasDerivAt_const x₂ c₀).add ((hasDerivAt_id x₂).const_mul c₁)).add
    ((hasDerivAt_pow 2 x₂).const_mul c₂)
  exact (hd.congr_deriv (by dsimp only [c₁, c₂, P₁, P₂]; ring)).deriv

private lemma deriv_dzQuadGraph_theta (x_c : ℝ × ℝ) (p q b θ : ℝ) :
    deriv (dzQuadGraph x_c p q b) θ =
      x_c.2 + dzQuadRate2 x_c p q b * (1 / 3 + θ) +
        x_c.2 * (p + 2 * x_c.2) * (1 / 36 + θ / 3 + θ ^ 2 / 2) := by
  let R := dzQuadRate2 x_c p q b
  let S := x_c.2 * (p + 2 * x_c.2)
  let c₀ := x_c.1 + R / 36 - S / 540
  let c₁ := x_c.2 + R / 3 + S / 36
  let c₂ := R / 2 + S / 6
  let c₃ := S / 6
  have hfun : dzQuadGraph x_c p q b = fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 := by
    ext t; simp [dzQuadGraph_apply, c₀, c₁, c₂, c₃, R, S]; ring
  rw [hfun]
  have hd := (((hasDerivAt_const θ c₀).add ((hasDerivAt_id θ).const_mul c₁)).add
    ((hasDerivAt_pow 2 θ).const_mul c₂)).add ((hasDerivAt_pow 3 θ).const_mul c₃)
  exact (hd.congr_deriv (by dsimp only [c₁, c₂, c₃, R, S]; ring)).deriv

/-- Cubic-order PDE invariance (`\label{inv:de}`) of `dzQuadGraph` along
$\dot{x}_c = J_0 x_c + g^{(2)}(x_c, p, q, b)$: under scaling by $\varepsilon$, the PDE residual is
an exact $\varepsilon^3$ polynomial multiple and hence $o(\varepsilon^2)$ as $\varepsilon \to 0$. -/
theorem dzQuadGraph_pde_residual_cubic (x_c : ℝ × ℝ) (p q b θ : ℝ) :
    let res : ℝ → ℝ := fun ε ↦
      let xcε := (ε * x_c.1, ε * x_c.2)
      let xdot := (xcε.2 + (dzQuadVectorField xcε (ε * p) (ε * q) b).1,
        (dzQuadVectorField xcε (ε * p) (ε * q) b).2)
      deriv (fun s ↦ dzQuadGraph (s, xcε.2) (ε * p) (ε * q) b θ) xcε.1 * xdot.1 +
        deriv (fun s ↦ dzQuadGraph (xcε.1, s) (ε * p) (ε * q) b θ) xcε.2 * xdot.2 -
        deriv (dzQuadGraph xcε (ε * p) (ε * q) b) θ
    (∃ C : ℝ, ∀ ε : ℝ, res ε = ε ^ 3 * C) ∧
      Tendsto (fun ε : ℝ ↦ res ε / ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  rcases x_c with ⟨x₁, x₂⟩
  intro res
  let P₁ : ℝ := 1 / 36 + θ / 3 + θ ^ 2 / 2
  let P₂ : ℝ := -1 / 540 + θ / 36 + θ ^ 2 / 6 + θ ^ 3 / 6
  let R : ℝ := dzQuadRate2 (x₁, x₂) p q b
  let C : ℝ := ((p + 2 * x₂) * P₁) * (R / 3) +
    ((-p / 3 + q + 2 * x₁ - 4 * b * x₂) * P₁ + (p + 4 * x₂) * P₂) * R
  have hfac : ∀ ε : ℝ, res ε = ε ^ 3 * C := fun ε ↦ by
    dsimp only [res]
    rw [deriv_dzQuadGraph_x1, deriv_dzQuadGraph_x2, deriv_dzQuadGraph_theta]
    simp only [dzQuadVectorField_apply, dzQuadRate2_apply]
    dsimp only [C, R, P₁, P₂]; simp only [dzQuadRate2_apply]; ring
  refine ⟨⟨C, hfac⟩, ?_⟩
  have ht : Tendsto (fun ε : ℝ ↦ ε * C) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun ε : ℝ ↦ ε) (𝓝 0) (𝓝 0)).mono_left
      nhdsWithin_le_nhds).mul (tendsto_const_nhds (x := C))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [hfac ε]; field_simp [hε]

/-- Cubic-order boundary invariance (`\label{inv:bc}`) of `dzQuadGraph` under the genuine
state-dependent DDE RHS `sdDDERHS`: under scaling by $\varepsilon$, the boundary residual factors
as $\varepsilon^3 P(\varepsilon)$ with continuous $P$ and hence is $o(\varepsilon^2)$ as
$\varepsilon \to 0$. -/
theorem dzQuadGraph_bc_residual_cubic (x_c : ℝ × ℝ) (p q b : ℝ) :
    let res : ℝ → ℝ := fun ε ↦
      let xcε := (ε * x_c.1, ε * x_c.2)
      let αβ := dzParamMap (ε * p, ε * q)
      deriv (dzQuadGraph xcε (ε * p) (ε * q) b) 0 -
        sdDDERHS αβ.1 αβ.2 b (dzQuadGraph xcε (ε * p) (ε * q) b)
    (∃ P : ℝ → ℝ, Continuous P ∧ ∀ ε : ℝ, res ε = ε ^ 3 * P ε) ∧
      Tendsto (fun ε : ℝ ↦ res ε / ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  rcases x_c with ⟨x₁, x₂⟩
  intro res
  let R : ℝ := dzQuadRate2 (x₁, x₂) p q b
  let S : ℝ := x₂ * (p + 2 * x₂)
  let d₁ : ℝ := -(x₁ - b * x₂)
  let d₂ : ℝ := -(R * (1 / 36 + (-b) / 3 + (-b) ^ 2 / 2) +
    S * (-1 / 540 + (-b) / 36 + (-b) ^ 2 / 6 + (-b) ^ 3 / 6))
  let d : ℝ → ℝ := fun ε ↦ ε * d₁ + ε ^ 2 * d₂
  let qSlope : ℝ → ℝ := fun t ↦
    R * (1 / 3 + (-2 + t) / 2) + S * (1 / 36 + (-2 + t) / 6 + (3 - 3 * t + t ^ 2) / 6)
  let P : ℝ → ℝ := fun ε ↦
    -((p / 3 + q / 2) * (R / 36 - S / 540) +
      (p / 6 - q / 2) * (x₂ * (d₁ + ε * d₂) + (7 / 36) * R - (4 / 135) * S +
        ε * (d₁ + ε * d₂) * qSlope (d ε)) -
      (x₂ * d₂ + (d₁ + ε * d₂) * qSlope (d ε)))
  have hfac : ∀ ε : ℝ, res ε = ε ^ 3 * P ε := fun ε ↦ by
    dsimp only [res]
    rw [deriv_dzQuadGraph_theta, sdDDERHS_apply, dzParamMap_apply, dzQuadGraph_apply,
      dzQuadGraph_apply, dzQuadGraph_apply]
    have hRε : dzQuadRate2 (ε * x₁, ε * x₂) (ε * p) (ε * q) b = ε ^ 2 * R := by
      dsimp only [R]; simp only [dzQuadRate2_apply]; ring
    rw [hRε]
    have harg : -1 - (ε * x₁ + ε * x₂ * -b +
        ε ^ 2 * R * (1 / 36 + -b / 3 + (-b) ^ 2 / 2) +
        ε * x₂ * (ε * p + 2 * (ε * x₂)) *
          (-1 / 540 + -b / 36 + (-b) ^ 2 / 6 + (-b) ^ 3 / 6)) = -1 + d ε := by
      dsimp only [d, d₁, d₂, S]; ring
    rw [harg]
    dsimp only [P, qSlope, d, d₁, d₂, S, R]; simp only [dzQuadRate2_apply]; ring
  have hPcont : Continuous P := by dsimp only [P, qSlope, d]; fun_prop
  refine ⟨⟨P, hPcont, hfac⟩, ?_⟩
  have ht : Tendsto (fun ε : ℝ ↦ ε * P ε) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun ε : ℝ ↦ ε) (𝓝 0) (𝓝 0)).mono_left
      nhdsWithin_le_nhds).mul ((hPcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [hfac ε]; field_simp [hε]

/-- Uniqueness in Lemma 1 (`\label{thm:cmf2}`): any degree-$2$ homogeneous vector field $g$ and
bilinear quadratic graph correction $H$ on $\mathbb{R}^4$ valued in $C^1$ histories satisfying
spectral orthogonality (`\label{b:orth}`) and $o(\varepsilon^2)$ scaled PDE and `sdDDERHS`
boundary residuals (`\label{inv:de}`, `\label{inv:bc}`) must satisfy
$g = \mathrm{dzQuadVectorField}$. -/
theorem dzQuadVectorField_unique (b : ℝ)
    (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ × ℝ)
    (hg_hom : ∀ ε x_c pq, g (ε * x_c.1, ε * x_c.2) (ε * pq.1, ε * pq.2) =
      (ε ^ 2 * (g x_c pq).1, ε ^ 2 * (g x_c pq).2))
    (H : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ]
      ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] (ℝ → ℝ))
    (q' : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → ℝ)
    (hq_cont : ∀ x_c pq, Continuous (H (x_c, pq) (x_c, pq)))
    (hq_deriv : ∀ x_c pq θ, HasDerivAt (H (x_c, pq) (x_c, pq)) (q' x_c pq θ) θ)
    (hq'_cont : ∀ x_c pq, ContinuousOn (q' x_c pq) (Set.Icc (-1) 0))
    (hq_orth : ∀ x_c pq, dzAdjointProj (H (x_c, pq) (x_c, pq)) = (0, 0))
    (hpde : ∀ (x_c pq : ℝ × ℝ), ∀ θ ∈ Set.Icc (-1 : ℝ) 0,
      let h : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → ℝ := fun xc pq' t ↦
        xc.1 + xc.2 * t + H (xc, pq') (xc, pq') t
      Tendsto (fun ε : ℝ ↦
        let xcε := (ε * x_c.1, ε * x_c.2)
        let pqε := (ε * pq.1, ε * pq.2)
        (deriv (fun s ↦ h (s, xcε.2) pqε θ) xcε.1 * (xcε.2 + (g xcε pqε).1) +
          deriv (fun s ↦ h (xcε.1, s) pqε θ) xcε.2 * (g xcε pqε).2 -
          deriv (h xcε pqε) θ) / ε ^ 2) (𝓝[≠] 0) (𝓝 0))
    (hbc : ∀ (x_c pq : ℝ × ℝ),
      let h : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → ℝ := fun xc pq' t ↦
        xc.1 + xc.2 * t + H (xc, pq') (xc, pq') t
      Tendsto (fun ε : ℝ ↦
        let xcε := (ε * x_c.1, ε * x_c.2)
        let pqε := (ε * pq.1, ε * pq.2)
        let αβ := dzParamMap pqε
        (deriv (h xcε pqε) 0 - sdDDERHS αβ.1 αβ.2 b (h xcε pqε)) / ε ^ 2)
        (𝓝[≠] 0) (𝓝 0)) :
    ∀ x_c p q, g x_c (p, q) = dzQuadVectorField x_c p q b := by
  intro x_c p q
  let pq : ℝ × ℝ := (p, q)
  let qf : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → ℝ := fun xc pq' t ↦ H (xc, pq') (xc, pq') t
  let h : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → ℝ := fun xc pq' t ↦ xc.1 + xc.2 * t + qf xc pq' t
  let e₁ : (ℝ × ℝ) × (ℝ × ℝ) := ((1, 0), (0, 0))
  let e₂ : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 1), (0, 0))
  let D : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ → ℝ :=
    fun e xc pq' t ↦ H e (xc, pq') t + H (xc, pq') e t
  have hqf_hom : ∀ ε x₁ x₂ p' q' t, qf (ε * x₁, ε * x₂) (ε * p', ε * q') t =
      ε ^ 2 * qf (x₁, x₂) (p', q') t := fun ε x₁ x₂ p' q' t ↦ by
    have hsm : ((ε * x₁, ε * x₂), (ε * p', ε * q')) = ε • ((x₁, x₂), (p', q')) := by
      ext <;> simp [smul_eq_mul]
    simp only [qf, hsm, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hD_hom : ∀ e ε x₁ x₂ p' q' t, D e (ε * x₁, ε * x₂) (ε * p', ε * q') t =
      ε * D e (x₁, x₂) (p', q') t := fun e ε x₁ x₂ p' q' t ↦ by
    have hsm : ((ε * x₁, ε * x₂), (ε * p', ε * q')) = ε • ((x₁, x₂), (p', q')) := by
      ext <;> simp [smul_eq_mul]
    simp only [D, hsm, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hderiv_line : ∀ (f : ℝ → ℝ) (a b₀ c x₀ : ℝ),
      (∀ s, f s = a + b₀ * (s - x₀) + c * (s - x₀) ^ 2) → deriv f x₀ = b₀ :=
    fun f a b₀ c x₀ hf ↦ by
      rw [show f = fun s ↦ a + b₀ * (s - x₀) + c * (s - x₀) ^ 2 from funext hf]
      have hlin : HasDerivAt (fun s : ℝ ↦ s - x₀) 1 x₀ := by
        simpa using (hasDerivAt_id x₀).sub_const x₀
      have hsq := hlin.pow 2
      have hd := ((hasDerivAt_const x₀ a).add (hlin.const_mul b₀)).add (hsq.const_mul c)
      exact (hd.congr_deriv (by ring)).deriv
  have hdx₁ : ∀ x₁ x₂ p' q' θ, deriv (fun s ↦ h (s, x₂) (p', q') θ) x₁ =
      1 + D e₁ (x₁, x₂) (p', q') θ := fun x₁ x₂ p' q' θ ↦
    hderiv_line _ (h (x₁, x₂) (p', q') θ) (1 + D e₁ (x₁, x₂) (p', q') θ) (H e₁ e₁ θ) x₁ fun s ↦ by
      have hvec : ((s, x₂), (p', q')) = ((x₁, x₂), (p', q')) + (s - x₁) • e₁ := by
        ext <;> simp [e₁, smul_eq_mul]
      simp only [h, qf, D, hvec, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdx₂ : ∀ x₁ x₂ p' q' θ, deriv (fun s ↦ h (x₁, s) (p', q') θ) x₂ =
      θ + D e₂ (x₁, x₂) (p', q') θ := fun x₁ x₂ p' q' θ ↦
    hderiv_line _ (h (x₁, x₂) (p', q') θ) (θ + D e₂ (x₁, x₂) (p', q') θ) (H e₂ e₂ θ) x₂ fun s ↦ by
      have hvec : ((x₁, s), (p', q')) = ((x₁, x₂), (p', q')) + (s - x₂) • e₂ := by
        ext <;> simp [e₂, smul_eq_mul]
      simp only [h, qf, D, hvec, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdθ : ∀ ε θ, deriv (h (ε * x_c.1, ε * x_c.2) (ε * pq.1, ε * pq.2)) θ =
      ε * x_c.2 + ε ^ 2 * q' x_c pq θ := fun ε θ ↦ by
    have hfun : h (ε * x_c.1, ε * x_c.2) (ε * pq.1, ε * pq.2) =
        fun t ↦ ε * x_c.1 + (ε * x_c.2) * t + ε ^ 2 * qf x_c pq t := by
      ext t; exact congrArg (ε * x_c.1 + ε * x_c.2 * t + ·) (hqf_hom ε x_c.1 x_c.2 pq.1 pq.2 t)
    rw [hfun]
    have hd := ((hasDerivAt_const θ (ε * x_c.1)).add ((hasDerivAt_id θ).const_mul (ε * x_c.2))).add
      ((hq_deriv x_c pq θ).const_mul (ε ^ 2))
    exact (hd.congr_deriv (by ring)).deriv
  have hpde_eq : ∀ θ ∈ Set.Icc (-1 : ℝ) 0,
      q' x_c pq θ = (g x_c pq).1 + (g x_c pq).2 * θ + x_c.2 * D e₁ x_c pq θ := fun θ hθ ↦ by
    let L : ℝ := (g x_c pq).1 + (g x_c pq).2 * θ + x_c.2 * D e₁ x_c pq θ - q' x_c pq θ
    let K : ℝ := D e₁ x_c pq θ * (g x_c pq).1 + D e₂ x_c pq θ * (g x_c pq).2
    have hlim2 : Tendsto (fun ε : ℝ ↦ L + ε * K) (𝓝[≠] 0) (𝓝 L) := by
      simpa using (tendsto_const_nhds (x := L)).add
        (((tendsto_id : Tendsto (fun ε : ℝ ↦ ε) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds).mul
          (tendsto_const_nhds (x := K)))
    have hcongr : Tendsto (fun ε : ℝ ↦
        let xcε := (ε * x_c.1, ε * x_c.2); let pqε := (ε * pq.1, ε * pq.2)
        (deriv (fun s ↦ h (s, xcε.2) pqε θ) xcε.1 * (xcε.2 + (g xcε pqε).1) +
          deriv (fun s ↦ h (xcε.1, s) pqε θ) xcε.2 * (g xcε pqε).2 -
          deriv (h xcε pqε) θ) / ε ^ 2) (𝓝[≠] 0) (𝓝 L) := by
      refine hlim2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := hε
      dsimp only
      rw [hdx₁, hdx₂, hD_hom, hD_hom, hg_hom, hdθ]
      dsimp only [L, K, pq]; field_simp [hε0]; ring
    have hL0 : L = 0 := tendsto_nhds_unique hcongr (hpde x_c pq θ hθ)
    dsimp only [L] at hL0; linarith
  have hbc_eq : q' x_c pq 0 - dzLinearFunctional (qf x_c pq) =
      (1 / 2) * dzQuadRate2 x_c p q b := by
    let δ : ℝ → ℝ := fun ε ↦ -(ε * (x_c.1 - b * x_c.2) + ε ^ 2 * qf x_c pq (-b))
    let F : ℝ → ℝ := fun ε ↦
      q' x_c pq 0 - (qf x_c pq 0 - qf x_c pq (-1 + δ ε)) -
        (1 / 2) * dzQuadRate2 x_c p q b -
        ε * ((p / 3 + q / 2) * qf x_c pq 0 +
          (p / 6 - q / 2) * (x_c.2 * (-(x_c.1 - b * x_c.2) - ε * qf x_c pq (-b)) +
            qf x_c pq (-1 + δ ε)) - x_c.2 * (-qf x_c pq (-b)))
    have hFcont : Continuous F := by
      have hδc : Continuous δ := by dsimp only [δ]; fun_prop
      have huc : Continuous (fun ε ↦ qf x_c pq (-1 + δ ε)) :=
        (hq_cont x_c pq).comp (continuous_const.add hδc)
      dsimp only [F]; fun_prop
    have hlim2 : Tendsto F (𝓝[≠] 0)
        (𝓝 (q' x_c pq 0 - dzLinearFunctional (qf x_c pq) - (1 / 2) * dzQuadRate2 x_c p q b)) := by
      have hF0 : F 0 = q' x_c pq 0 - dzLinearFunctional (qf x_c pq) -
          (1 / 2) * dzQuadRate2 x_c p q b := by
        simp [F, δ, dzLinearFunctional_apply]
      rw [← hF0]; exact (hFcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hcongr : Tendsto (fun ε : ℝ ↦
        let xcε := (ε * x_c.1, ε * x_c.2); let pqε := (ε * pq.1, ε * pq.2)
        let αβ := dzParamMap pqε
        (deriv (h xcε pqε) 0 - sdDDERHS αβ.1 αβ.2 b (h xcε pqε)) / ε ^ 2) (𝓝[≠] 0)
        (𝓝 (q' x_c pq 0 - dzLinearFunctional (qf x_c pq) - (1 / 2) * dzQuadRate2 x_c p q b)) := by
      refine hlim2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := hε
      dsimp only
      rw [hdθ, sdDDERHS_apply, dzParamMap_apply]; dsimp only [h]
      rw [hqf_hom, hqf_hom, show -1 - (ε * x_c.1 + ε * x_c.2 * -b + ε ^ 2 * qf x_c pq (-b)) =
        -1 + δ ε by dsimp only [δ, pq]; ring, hqf_hom]
      dsimp only [F, δ, pq]; rw [dzQuadRate2_def]; field_simp [hε0]; ring
    linarith [tendsto_nhds_unique hcongr (hbc x_c pq)]
  have hD₁_pol : D e₁ x_c pq = fun θ ↦
      (1 / 2 : ℝ) * (qf (x_c.1 + 1, x_c.2) pq θ + (-1 : ℝ) * qf (x_c.1 - 1, x_c.2) pq θ) := by
    ext θ
    have hp : ((x_c.1 + 1, x_c.2), pq) = (x_c, pq) + e₁ := by ext <;> simp [e₁]
    have hm : ((x_c.1 - 1, x_c.2), pq) = (x_c, pq) + (-1 : ℝ) • e₁ := by
      ext <;> simp [e₁, sub_eq_add_neg]
    simp only [qf, D, hp, hm, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  let r : ℝ → ℝ := fun θ ↦ x_c.2 * D e₁ x_c pq θ
  have hr_cont : Continuous r := by
    have hD₁c : Continuous (D e₁ x_c pq) := by
      rw [hD₁_pol]
      exact continuous_const.mul ((hq_cont _ _).add (continuous_const.mul (hq_cont _ _)))
    exact continuous_const.mul hD₁c
  have hr_orth : dzAdjointProj r = (0, 0) := by
    have hD₁o : dzAdjointProj (D e₁ x_c pq) = (0, 0) := by
      rw [hD₁_pol, dzAdjointProj_const_mul,
        dzAdjointProj_add ((hq_cont _ _).intervalIntegrable (-1) 0)
          (((hq_cont _ _).intervalIntegrable (-1) 0).const_mul (-1)),
        dzAdjointProj_const_mul, hq_orth, hq_orth]
      ext <;> ring
    change dzAdjointProj (fun θ ↦ x_c.2 * D e₁ x_c pq θ) = (0, 0)
    rw [dzAdjointProj_const_mul, hD₁o]; ext <;> ring
  let Φ : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, r s
  let w : ℝ → ℝ := fun θ ↦ qf x_c pq 0 + (g x_c pq).1 * θ + (1 / 2) * (g x_c pq).2 * θ ^ 2 + Φ θ
  have hEqOn : Set.EqOn (qf x_c pq) w (Set.Icc (-1) 0) := fun θ hθ ↦ by
    have hsub : Set.uIcc (0 : ℝ) θ ⊆ Set.Icc (-1) 0 :=
      Set.uIcc_subset_Icc ⟨by norm_num, le_rfl⟩ hθ
    have hftc : ∫ s in (0 : ℝ)..θ, q' x_c pq s = qf x_c pq θ - qf x_c pq 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hq_deriv x_c pq s)
        ((hq'_cont x_c pq).mono hsub |>.intervalIntegrable)
    have hcongr : ∫ s in (0 : ℝ)..θ, q' x_c pq s =
        ∫ s in (0 : ℝ)..θ, ((g x_c pq).1 + (g x_c pq).2 * s + r s) :=
      intervalIntegral.integral_congr fun s hs ↦ hpde_eq s (hsub hs)
    have hpoly : ∫ s in (0 : ℝ)..θ, ((g x_c pq).1 + (g x_c pq).2 * s) =
        (g x_c pq).1 * θ + (1 / 2) * (g x_c pq).2 * θ ^ 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ)
        (f := fun s ↦ (g x_c pq).1 * s + (1 / 2) * (g x_c pq).2 * s ^ 2)
        (f' := fun s ↦ (g x_c pq).1 + (g x_c pq).2 * s)
        (fun s _ ↦ (((hasDerivAt_id s).const_mul _).add
          ((hasDerivAt_pow 2 s).const_mul _)).congr_deriv (by ring))
        ((by fun_prop : Continuous _).intervalIntegrable 0 θ)]
      ring
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 θ)
      (hr_cont.intervalIntegrable 0 θ), hpoly] at hcongr
    dsimp only [w, Φ]; linarith
  have hw_orth : dzAdjointProj w = (0, 0) := by
    rw [← dzAdjointProj_congr hEqOn]; exact hq_orth x_c pq
  have hw_bc : ((g x_c pq).1 + r 0) - dzLinearFunctional w = (1 / 2) * dzQuadRate2 x_c p q b := by
    have h0 : q' x_c pq 0 = (g x_c pq).1 + r 0 := by
      simpa [r] using hpde_eq 0 ⟨by norm_num, le_rfl⟩
    have hLw : dzLinearFunctional w = dzLinearFunctional (qf x_c pq) := by
      rw [dzLinearFunctional_apply, dzLinearFunctional_apply,
        hEqOn ⟨by norm_num, le_rfl⟩, hEqOn ⟨le_rfl, by norm_num⟩]
    rw [hLw, ← h0]; exact hbc_eq
  rcases (dzHomological_all_orders_reduction hr_cont.continuousOn hr_orth (qf x_c pq 0)
    (g x_c pq).1 (g x_c pq).2 ((1 / 2) * dzQuadRate2 x_c p q b)).2.2.mp ⟨hw_bc, hw_orth⟩
    with ⟨hg2, hg1, -⟩
  ext <;> simp only [dzQuadVectorField_apply] <;> linarith

/-- Under `\label{eq:xctrafo}`, the quadratic center-manifold vector field transforms exactly into
the second-order ODE `\label{eq:cmf2}` of Lemma 1. -/
theorem dzCoordInv_dzQuadVectorField (y_c : ℝ × ℝ) (p q b : ℝ) :
    let x_c := dzCoordMap y_c
    dzCoordInv (x_c.2 + (dzQuadVectorField x_c p q b).1, (dzQuadVectorField x_c p q b).2) =
      (y_c.2, cmf2Accel p q b y_c.1 y_c.2) := by
  rcases y_c with ⟨y, w⟩
  ext
  · simp [dzCoordMap_apply, dzCoordInv_apply, dzQuadVectorField_apply]
  · simp [dzCoordMap_apply, dzCoordInv_apply, dzQuadVectorField_apply, dzQuadRate2_apply,
      cmf2Accel_apply]; ring

/-- Equivalence between the second-order truncated center-manifold ODE (`IsTruncatedCMF2Sol`) in
$y_c = (y, w)$ coordinates and the quadratic system $\dot{x}_c = J_0 x_c + g^{(2)}(x_c, p, q, b)$
under `dzCoordMap`. -/
theorem isTruncatedCMF2Sol_iff_dzQuadVectorField (p q b : ℝ) (y w : ℝ → ℝ) :
    IsTruncatedCMF2Sol p q b y w ↔
      ∀ t : ℝ,
        let x_c : ℝ → ℝ × ℝ := fun s ↦ dzCoordMap (y s, w s)
        HasDerivAt (fun s ↦ (x_c s).1)
            ((x_c t).2 + (dzQuadVectorField (x_c t) p q b).1) t ∧
          HasDerivAt (fun s ↦ (x_c s).2) ((dzQuadVectorField (x_c t) p q b).2) t := by
  rw [isTruncatedCMF2Sol_iff]
  refine forall_congr' fun t ↦ ?_
  have hrate : dzQuadRate2 (y t + w t / 3, w t) p q b = cmf2Accel p q b (y t) (w t) := by
    simp [dzQuadRate2_apply, cmf2Accel_apply]; ring
  constructor
  · rintro ⟨hy, hw⟩
    refine ⟨?_, ?_⟩
    · have hadd : HasDerivAt (fun s ↦ y s + w s / 3)
          (w t + cmf2Accel p q b (y t) (w t) / 3) t := hy.fun_add (hw.div_const 3)
      simpa [dzCoordMap_apply, dzQuadVectorField_apply, hrate] using hadd
    · simpa [dzCoordMap_apply, dzQuadVectorField_apply, hrate] using hw
  · rintro ⟨hx1, hx2⟩
    have hw : HasDerivAt w (cmf2Accel p q b (y t) (w t)) t := by
      simpa [dzCoordMap_apply, dzQuadVectorField_apply, hrate] using hx2
    have hy : HasDerivAt y (w t) t := by
      have hsub : HasDerivAt (fun s ↦ (dzCoordMap (y s, w s)).1 - w s / 3)
          (((dzCoordMap (y t, w t)).2 + (dzQuadVectorField (dzCoordMap (y t, w t)) p q b).1) -
            cmf2Accel p q b (y t) (w t) / 3) t := hx1.fun_sub (hw.div_const 3)
      have hfun : (fun s ↦ (dzCoordMap (y s, w s)).1 - w s / 3) = y := by
        ext s; simp [dzCoordMap_apply]
      rw [hfun] at hsub
      exact hsub.congr_deriv (by simp [dzCoordMap_apply, dzQuadVectorField_apply, hrate])
    exact ⟨hy, hw⟩

/-- Persistence of the line of equilibria at $p = 0$ (Section `\label{sec:degDZ}` line 488): in the
truncated ODE `cmf2Accel 0 q b y 0 = 0`, and in the full state-dependent DDE with
$(\alpha, \beta) = \mathrm{dzParamMap}(0, q)$, every constant function $u \equiv y$ is a global
solution. -/
theorem cmf2Accel_zero_zero_and_isSDDDESol_const (q b y : ℝ) :
    cmf2Accel 0 q b y 0 = 0 ∧
      IsSDDDESol (dzParamMap (0, q)).1 (dzParamMap (0, q)).2 b (fun _ ↦ y) := by
  refine ⟨by simp [cmf2Accel_apply], ?_⟩
  exact isSDDDESol_const_of_add_eq_zero (by simp [dzParamMap_apply]) b y

end HomologicalSystemAndLemma1

end Papers.arxiv_2110_01850
