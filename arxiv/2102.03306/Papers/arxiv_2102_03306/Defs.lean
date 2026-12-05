module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Lau Raket, "Differential equations,
   splines and Gaussian processes", arXiv:2102.03306, https://arxiv.org/abs/2102.03306. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Differential Equations, Splines, and Gaussian Processes

This module defines the differential operators, boundary-condition subspaces, Green's function
kernels, Fourier basis functions and series, smoothing spline objective functionals and Green's
matrices, and Gaussian process conditioning operators from Lars Lau Raket, *Differential equations,
splines and Gaussian processes* (`arXiv:2102.03306`).

## Main declarations

* `Papers.arxiv_2102_03306.laplaceOp`: the one-dimensional Laplace differential operator
  $-\partial_t^2 f(t) = -f''(t)$.
* `Papers.arxiv_2102_03306.greenIntegralOp`: the integral operator
  $(\mathscr{G} f)(t) = \int_0^1 \mathcal{G}(s, t) f(s)\,\mathrm{d}s$.
* `Papers.arxiv_2102_03306.IsGreenFunctionOn`: distributional / integral Green's function relation
  $\int_0^1 \mathcal{G}(s, t) (-\partial_t^2 f(t))\,\mathrm{d}t = f(s)$ on a function class
  $\mathscr{H}$ over $[0, 1]$.
* `Papers.arxiv_2102_03306.indicatorKernel`, `affineGreenCandidate`, `dirichletGreen`,
  `mixedGreen`, `balancedPeriodicGreen`, `oddGreen`, `mixedZeroMeanGreen`,
  `dirichletZeroMeanGreen`, `polyMotionGreen`, `polyBridgeGreen`, `cubicBridgeGreen`: the explicit
  Green's function kernels derived in Section 2 and Section 5.
* `Papers.arxiv_2102_03306.fourierCosBasis`, `fourierSinBasis`, `fourierCoeffA`, `fourierCoeffB`,
  `cosineGreenSeries`, `cosineGreenClosedForm`, `cosineGreenPaperFormula`: Fourier series
  representations from Sections 2.3–2.5.
* `Papers.arxiv_2102_03306.roughnessPenalty`, `dataFidelity`, `penalizedLogLikelihood`,
  `classicalSplineObjective`, `negLogLikelihood`, `greenMatrix`, `greenCrossMatrix`,
  `greenEvalVec`, `smoothingSplineCoeffs`, `smoothingSplineEstimator`: smoothing spline functionals
  and Green's matrix estimators from Sections 1 and 3.
* `Papers.arxiv_2102_03306.schurCondMean`, `schurCondCov`, `finiteDiffDerivKernel`,
  `neumannCondCovMatrix`, `mapEstimator`: Gaussian process conditional distributions and maximum
  a posteriori estimators from Section 4.

## Source correspondence

* `1note.tex`, lines 105–874 (``,
  ``, ``, ``,
  ``, ``, ``, ``,
  ``, ``, ``,
  ``, ``, ``,
  ``, ``, ``,
  ``, ``, ``,
  ``, ``, ``,
  ``, ``, ``, ``,
  ``, ``, ``,
  ``, ``, ``).

## Formalization Notes

* In Example 2.9 (`1note.tex:368-375`), the closed-form cosine series expression writes
  $s \wedge t = \min(s, t)$ where the algebraic reduction of
  $\frac{1}{4}(|s - t|(|s - t| - 1) + (s + t)(s + t - 1) + \frac{1}{3})$ requires
  $s \vee t = \max(s, t)$; both `cosineGreenClosedForm` (with $\max(s, t)$) and
  `cosineGreenPaperFormula` (with $\min(s, t)$) are defined here so the exact series equality and
  the $(s, t) = (0, 1/2)$ counterexample can be stated directly.
* In Section 2.2 (`1note.tex:225`), the display for homogeneous Neumann boundary conditions prints
  $f'(0) = f'(1)$ (omitting $= 0$), whereas line 229 ($f^{(k)}(0) = f^{(k)}(1) = 0$), Example 2.6
  (`1note.tex:252-255`), and Exercise 1 (`1note.tex:885`) use $f'(0) = f'(1) = 0$; both predicates
  `SatisfiesHomogeneousNeumann` ($f'(0) = 0 \land f'(1) = 0$) and `SatisfiesEqualEndpointDeriv`
  ($f'(0) = f'(1)$) are defined here.
-/

public section

namespace Papers.arxiv_2102_03306

open MeasureTheory Set Real Matrix

/-! ### 1. Differential Operators and Boundary Conditions (Sections 2.1–2.2) -/

/-- The one-dimensional Laplace differential operator $\mathscr{L} f(t) = -\partial_t^2 f(t) =
-f''(t)$ from Eq. (3) (``, `1note.tex:121`). -/
noncomputable def laplaceOp (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv (deriv f) t

theorem laplaceOp_def (f : ℝ → ℝ) : laplaceOp f = fun t ↦ -deriv (deriv f) t := by rfl

@[simp]
theorem laplaceOp_apply (f : ℝ → ℝ) (t : ℝ) : laplaceOp f t = -deriv (deriv f) t := by rfl

/-- The double-integral operator $f(t) = -\int_{a_1}^t \int_{a_2}^{s_1} h(s_2)\,\mathrm{d}s_2\,
\mathrm{d}s_1$ solving the Poisson equation $-\partial_t^2 f = h$ (`1note.tex:125`). -/
noncomputable def doubleIntegralSolution (a₁ a₂ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  -∫ s₁ in a₁..t, ∫ s₂ in a₂..s₁, h s₂

theorem doubleIntegralSolution_def (a₁ a₂ : ℝ) (h : ℝ → ℝ) :
    doubleIntegralSolution a₁ a₂ h = fun t ↦ -∫ s₁ in a₁..t, ∫ s₂ in a₂..s₁, h s₂ := by rfl

@[simp]
theorem doubleIntegralSolution_apply (a₁ a₂ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    doubleIntegralSolution a₁ a₂ h t = -∫ s₁ in a₁..t, ∫ s₂ in a₂..s₁, h s₂ := by rfl

/-- The integral operator $(\mathscr{G} f)(t) = \int_0^1 \mathcal{G}(s, t) f(s)\,\mathrm{d}s$
associated with a Green's function kernel $\mathcal{G}$ from Eq. (4) (``,
`1note.tex:136`). -/
noncomputable def greenIntegralOp (G : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, G s t * f s

theorem greenIntegralOp_def (G : ℝ → ℝ → ℝ) (f : ℝ → ℝ) :
    greenIntegralOp G f = fun t ↦ ∫ s in (0 : ℝ)..1, G s t * f s := by rfl

@[simp]
theorem greenIntegralOp_apply (G : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    greenIntegralOp G f t = ∫ s in (0 : ℝ)..1, G s t * f s := by rfl

/-- A kernel $\mathcal{G} : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is an integral Green's
function for the Laplace operator $-\partial_t^2$ on a class of functions $\mathscr{H}$ over
$[0, 1]$ if it is symmetric on $[0, 1]^2$ and reproduces every $f \in \mathscr{H}$ from
$-\partial_t^2 f$ via $\int_0^1 \mathcal{G}(s, t) (-\partial_t^2 f(t))\,\mathrm{d}t = f(s)$ for all
$s \in [0, 1]$ (`1note.tex:136-168, 567, 591`). -/
def IsGreenFunctionOn (G : ℝ → ℝ → ℝ) (H : Set (ℝ → ℝ)) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, G s t = G t s) ∧
    ∀ f ∈ H, ∀ s ∈ Icc (0 : ℝ) 1, (∫ t in (0 : ℝ)..1, G s t * laplaceOp f t) = f s

theorem isGreenFunctionOn_def (G : ℝ → ℝ → ℝ) (H : Set (ℝ → ℝ)) :
    IsGreenFunctionOn G H ↔
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, G s t = G t s) ∧
        ∀ f ∈ H, ∀ s ∈ Icc (0 : ℝ) 1, (∫ t in (0 : ℝ)..1, G s t * laplaceOp f t) = f s := by
  rfl

/-- Homogeneous Dirichlet boundary conditions $f(0) = 0 \land f(1) = 0$ (`1note.tex:221`). -/
def SatisfiesHomogeneousDirichlet (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ f 1 = 0

@[simp]
theorem satisfiesHomogeneousDirichlet_iff (f : ℝ → ℝ) :
    SatisfiesHomogeneousDirichlet f ↔ f 0 = 0 ∧ f 1 = 0 := by rfl

/-- Homogeneous Neumann boundary conditions $f'(0) = 0 \land f'(1) = 0$ (`1note.tex:229, 253,
885`). -/
def SatisfiesHomogeneousNeumann (f : ℝ → ℝ) : Prop :=
  deriv f 0 = 0 ∧ deriv f 1 = 0

@[simp]
theorem satisfiesHomogeneousNeumann_iff (f : ℝ → ℝ) :
    SatisfiesHomogeneousNeumann f ↔ deriv f 0 = 0 ∧ deriv f 1 = 0 := by rfl

/-- Equal-endpoint derivative condition $f'(0) = f'(1)$ printed on `1note.tex:225`. -/
def SatisfiesEqualEndpointDeriv (f : ℝ → ℝ) : Prop :=
  deriv f 0 = deriv f 1

@[simp]
theorem satisfiesEqualEndpointDeriv_iff (f : ℝ → ℝ) :
    SatisfiesEqualEndpointDeriv f ↔ deriv f 0 = deriv f 1 := by rfl

/-- Mixed Dirichlet-Neumann boundary conditions $f(0) = 0 \land f'(1) = 0$ (``,
`1note.tex:258`). -/
def SatisfiesMixedBoundary (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ deriv f 1 = 0

@[simp]
theorem satisfiesMixedBoundary_iff (f : ℝ → ℝ) :
    SatisfiesMixedBoundary f ↔ f 0 = 0 ∧ deriv f 1 = 0 := by rfl

/-- Zero-integral (balanced) condition $\int_0^1 f(t)\,\mathrm{d}t = 0$ (`1note.tex:324, 464,
891`). -/
def HasZeroIntegralOnUnit (f : ℝ → ℝ) : Prop :=
  (∫ t in (0 : ℝ)..1, f t) = 0

@[simp]
theorem hasZeroIntegralOnUnit_iff (f : ℝ → ℝ) :
    HasZeroIntegralOnUnit f ↔ (∫ t in (0 : ℝ)..1, f t) = 0 := by rfl

/-- Periodic endpoint value condition $f(0) = f(1)$ (`1note.tex:468, 896`). -/
def HasPeriodicEndpoints (f : ℝ → ℝ) : Prop :=
  f 0 = f 1

@[simp]
theorem hasPeriodicEndpoints_iff (f : ℝ → ℝ) :
    HasPeriodicEndpoints f ↔ f 0 = f 1 := by rfl

/-- Reflection-even symmetry $f(t) = f(1 - t)$ on $[0, 1]$ (`1note.tex:901`). -/
def IsSymmetricAboutHalf (f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, f t = f (1 - t)

@[simp]
theorem isSymmetricAboutHalf_iff (f : ℝ → ℝ) :
    IsSymmetricAboutHalf f ↔ ∀ t ∈ Icc (0 : ℝ) 1, f t = f (1 - t) := by rfl

/-- Reflection-odd antisymmetry $f(t) = -f(1 - t)$ about $1/2$ (`1note.tex:486, 905`). -/
def IsOddAboutHalf (f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, f t = -f (1 - t)

@[simp]
theorem isOddAboutHalf_iff (f : ℝ → ℝ) :
    IsOddAboutHalf f ↔ ∀ t ∈ Icc (0 : ℝ) 1, f t = -f (1 - t) := by rfl

/-! ### 2. Explicit Green's Function Kernels (Sections 2.1–2.5 & Section 5) -/

/-- The indicator step kernel $\mathbf{1}_{[s, 1]}(t)$ from Examples 2.1 and 2.2
(``, `1note.tex:147, 172`). -/
noncomputable def indicatorKernel (s t : ℝ) : ℝ :=
  if s ≤ t ∧ t ≤ 1 then 1 else 0

theorem indicatorKernel_def (s t : ℝ) :
    indicatorKernel s t = if s ≤ t ∧ t ≤ 1 then 1 else 0 := by rfl

@[simp]
theorem indicatorKernel_of_mem {s t : ℝ} (hst : s ≤ t) (ht1 : t ≤ 1) :
    indicatorKernel s t = 1 := by
  simp [indicatorKernel, hst, ht1]

@[simp]
theorem indicatorKernel_of_lt {s t : ℝ} (hts : t < s) :
    indicatorKernel s t = 0 := by
  have h : ¬(s ≤ t ∧ t ≤ 1) := fun h ↦ not_le_of_gt hts h.1
  simp [indicatorKernel, h]

/-- The general piecewise-affine Green's function candidate
$\mathcal{G}(s, t) = -(t - s)\mathbf{1}_{[s, 1]}(t) + a_1(s) t + a_0(s)$ from Example 2.4
(``, ``, `1note.tex:212`). -/
noncomputable def affineGreenCandidate (a₁ a₀ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  -(t - s) * indicatorKernel s t + a₁ s * t + a₀ s

theorem affineGreenCandidate_def (a₁ a₀ : ℝ → ℝ) (s t : ℝ) :
    affineGreenCandidate a₁ a₀ s t = -(t - s) * indicatorKernel s t + a₁ s * t + a₀ s := by rfl

@[simp]
theorem affineGreenCandidate_apply (a₁ a₀ : ℝ → ℝ) (s t : ℝ) :
    affineGreenCandidate a₁ a₀ s t = -(t - s) * indicatorKernel s t + a₁ s * t + a₀ s := by rfl

/-- The homogeneous Dirichlet Green's function (Brownian bridge covariance)
$\mathcal{G}(s, t) = \min(s, t) - s t$ from Example 2.5 (``,
``, `1note.tex:246`). -/
def dirichletGreen (s t : ℝ) : ℝ :=
  min s t - s * t

theorem dirichletGreen_def (s t : ℝ) : dirichletGreen s t = min s t - s * t := by rfl

@[simp]
theorem dirichletGreen_apply (s t : ℝ) : dirichletGreen s t = min s t - s * t := by rfl

/-- The homogeneous Dirichlet Green's function is symmetric:
$\mathcal{G}(s, t) = \mathcal{G}(t, s)$. -/
theorem dirichletGreen_comm (s t : ℝ) : dirichletGreen s t = dirichletGreen t s := by
  simp [dirichletGreen, min_comm, mul_comm]

/-- Homogeneous Dirichlet boundary evaluation $\mathcal{G}(s, 0) = 0$ for $s \ge 0$
(`1note.tex:238`). -/
theorem dirichletGreen_zero_right {s : ℝ} (hs : 0 ≤ s) : dirichletGreen s 0 = 0 := by
  simp [dirichletGreen, min_eq_right hs]

/-- Homogeneous Dirichlet boundary evaluation $\mathcal{G}(0, t) = 0$ for $t \ge 0$. -/
theorem dirichletGreen_zero_left {t : ℝ} (ht : 0 ≤ t) : dirichletGreen 0 t = 0 := by
  simp [dirichletGreen, min_eq_left ht]

/-- Homogeneous Dirichlet boundary evaluation $\mathcal{G}(s, 1) = 0$ for $s \le 1$
(`1note.tex:242`). -/
theorem dirichletGreen_one_right {s : ℝ} (hs : s ≤ 1) : dirichletGreen s 1 = 0 := by
  simp [dirichletGreen, min_eq_left hs]

/-- Homogeneous Dirichlet boundary evaluation $\mathcal{G}(1, t) = 0$ for $t \le 1$. -/
theorem dirichletGreen_one_left {t : ℝ} (ht : t ≤ 1) : dirichletGreen 1 t = 0 := by
  simp [dirichletGreen, min_eq_right ht]

/-- The mixed-boundary Green's function (standard Brownian motion covariance)
$\mathcal{G}(s, t) = \min(s, t)$ from Example 2.7 (``, ``,
`1note.tex:268`). -/
def mixedGreen (s t : ℝ) : ℝ :=
  min s t

theorem mixedGreen_def (s t : ℝ) : mixedGreen s t = min s t := by rfl

@[simp]
theorem mixedGreen_apply (s t : ℝ) : mixedGreen s t = min s t := by rfl

/-- The mixed-boundary Green's function is symmetric: $\mathcal{G}(s, t) = \mathcal{G}(t, s)$. -/
theorem mixedGreen_comm (s t : ℝ) : mixedGreen s t = mixedGreen t s := by
  exact min_comm s t

/-- The balanced periodic Green's function
$\mathcal{G}(s, t) = \frac{1}{2}|s - t|^2 - \frac{1}{2}|s - t| + \frac{1}{12}$ from Example 2.13
(``, `1note.tex:479`). -/
noncomputable def balancedPeriodicGreen (s t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * |s - t| ^ 2 - (1 / 2 : ℝ) * |s - t| + 1 / 12

theorem balancedPeriodicGreen_def (s t : ℝ) :
    balancedPeriodicGreen s t = (1 / 2 : ℝ) * |s - t| ^ 2 - (1 / 2 : ℝ) * |s - t| + 1 / 12 := by
  rfl

@[simp]
theorem balancedPeriodicGreen_apply (s t : ℝ) :
    balancedPeriodicGreen s t = (1 / 2 : ℝ) * |s - t| ^ 2 - (1 / 2 : ℝ) * |s - t| + 1 / 12 := by
  rfl

/-- The balanced periodic Green's function is symmetric. -/
theorem balancedPeriodicGreen_comm (s t : ℝ) :
    balancedPeriodicGreen s t = balancedPeriodicGreen t s := by
  simp only [balancedPeriodicGreen, abs_sub_comm]

/-- The odd-function Green's function from Example 2.14 (`1note.tex:494-498`):
$\frac{1}{2}\min(s, t) - s t$ for $s + t \le 1$, and
$\min(s, t) + \frac{1}{2}\max(s, t) - s t - \frac{1}{2}$ for $s + t > 1$. -/
noncomputable def oddGreen (s t : ℝ) : ℝ :=
  if s + t ≤ 1 then
    (1 / 2 : ℝ) * min s t - s * t
  else
    min s t + (1 / 2 : ℝ) * max s t - s * t - 1 / 2

theorem oddGreen_def (s t : ℝ) :
    oddGreen s t =
      if s + t ≤ 1 then (1 / 2 : ℝ) * min s t - s * t
      else min s t + (1 / 2 : ℝ) * max s t - s * t - 1 / 2 := by rfl

/-- The odd-function Green's function is symmetric. -/
theorem oddGreen_comm (s t : ℝ) : oddGreen s t = oddGreen t s := by
  simp only [oddGreen, add_comm s t, min_comm s t, max_comm s t, mul_comm s t]

/-- The mixed-boundary zero-integral Green's function
$\mathcal{G}(s, t) = \min(s, t) - \frac{3}{4}(s^2 - 2s)(t^2 - 2t)$ from Example 2.15
(`1note.tex:526`). -/
noncomputable def mixedZeroMeanGreen (s t : ℝ) : ℝ :=
  min s t - (3 / 4 : ℝ) * (s ^ 2 - 2 * s) * (t ^ 2 - 2 * t)

theorem mixedZeroMeanGreen_def (s t : ℝ) :
    mixedZeroMeanGreen s t = min s t - (3 / 4 : ℝ) * (s ^ 2 - 2 * s) * (t ^ 2 - 2 * t) := by rfl

@[simp]
theorem mixedZeroMeanGreen_apply (s t : ℝ) :
    mixedZeroMeanGreen s t = min s t - (3 / 4 : ℝ) * (s ^ 2 - 2 * s) * (t ^ 2 - 2 * t) := by rfl

/-- The mixed-boundary zero-integral Green's function is symmetric. -/
theorem mixedZeroMeanGreen_comm (s t : ℝ) :
    mixedZeroMeanGreen s t = mixedZeroMeanGreen t s := by
  simp only [mixedZeroMeanGreen, min_comm s t]
  ring

/-- The Dirichlet zero-integral Green's function
$\mathcal{G}(s, t) = \min(s, t) - s t - 3(1 - s)s(1 - t)t$ from Example 2.16
(``, `1note.tex:554`). -/
def dirichletZeroMeanGreen (s t : ℝ) : ℝ :=
  min s t - s * t - 3 * (1 - s) * s * (1 - t) * t

theorem dirichletZeroMeanGreen_def (s t : ℝ) :
    dirichletZeroMeanGreen s t = min s t - s * t - 3 * (1 - s) * s * (1 - t) * t := by rfl

@[simp]
theorem dirichletZeroMeanGreen_apply (s t : ℝ) :
    dirichletZeroMeanGreen s t = min s t - s * t - 3 * (1 - s) * s * (1 - t) * t := by rfl

/-- The Dirichlet zero-integral Green's function is symmetric. -/
theorem dirichletZeroMeanGreen_comm (s t : ℝ) :
    dirichletZeroMeanGreen s t = dirichletZeroMeanGreen t s := by
  simp only [dirichletZeroMeanGreen, min_comm s t]
  ring

/-- The second-order polynomial motion Green's function
$\mathcal{G}(s, t) = \frac{3}{4}(s - 2)s(t - 2)t$ from Example 2.17 (``,
`1note.tex:579`). -/
noncomputable def polyMotionGreen (s t : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (s - 2) * s * (t - 2) * t

theorem polyMotionGreen_def (s t : ℝ) :
    polyMotionGreen s t = (3 / 4 : ℝ) * (s - 2) * s * (t - 2) * t := by rfl

@[simp]
theorem polyMotionGreen_apply (s t : ℝ) :
    polyMotionGreen s t = (3 / 4 : ℝ) * (s - 2) * s * (t - 2) * t := by rfl

/-- The second-order polynomial motion Green's function is symmetric. -/
theorem polyMotionGreen_comm (s t : ℝ) : polyMotionGreen s t = polyMotionGreen t s := by
  simp only [polyMotionGreen]
  ring

/-- The second-order polynomial bridge Green's function
$\mathcal{G}(s, t) = 3 s(1 - s)t(1 - t)$ from Example 2.18 (`1note.tex:607`). -/
def polyBridgeGreen (s t : ℝ) : ℝ :=
  3 * s * (1 - s) * t * (1 - t)

theorem polyBridgeGreen_def (s t : ℝ) :
    polyBridgeGreen s t = 3 * s * (1 - s) * t * (1 - t) := by rfl

@[simp]
theorem polyBridgeGreen_apply (s t : ℝ) :
    polyBridgeGreen s t = 3 * s * (1 - s) * t * (1 - t) := by rfl

/-- The second-order polynomial bridge Green's function is symmetric. -/
theorem polyBridgeGreen_comm (s t : ℝ) : polyBridgeGreen s t = polyBridgeGreen t s := by
  simp only [polyBridgeGreen]
  ring

/-- The cubic polynomial bridge Green's function for $\mathscr{H} = \{f \in \mathcal{C}^2([0, 1]) :
f(0) = f(1) = 0,\; f^{(4)}(t) = 0\}$ from Exercise 5 (`1note.tex:908`):
$\mathcal{G}(s, t) = 3 s(1 - s)t(1 - t) + 5 s(1 - s)(2s - 1)t(1 - t)(2t - 1)$. -/
def cubicBridgeGreen (s t : ℝ) : ℝ :=
  3 * s * (1 - s) * t * (1 - t) +
    5 * s * (1 - s) * (2 * s - 1) * t * (1 - t) * (2 * t - 1)

theorem cubicBridgeGreen_def (s t : ℝ) :
    cubicBridgeGreen s t =
      3 * s * (1 - s) * t * (1 - t) +
        5 * s * (1 - s) * (2 * s - 1) * t * (1 - t) * (2 * t - 1) := by rfl

@[simp]
theorem cubicBridgeGreen_apply (s t : ℝ) :
    cubicBridgeGreen s t =
      3 * s * (1 - s) * t * (1 - t) +
        5 * s * (1 - s) * (2 * s - 1) * t * (1 - t) * (2 * t - 1) := by rfl

/-- The cubic polynomial bridge Green's function is symmetric. -/
theorem cubicBridgeGreen_comm (s t : ℝ) : cubicBridgeGreen s t = cubicBridgeGreen t s := by
  simp only [cubicBridgeGreen]
  ring

/-! ### 3. Fourier Basis Functions and Green's Function Series (Sections 2.3–2.5) -/

/-- The cosine Fourier basis function $\cos(2 i \pi t)$ on $[0, 1]$ (`1note.tex:280`). -/
noncomputable def fourierCosBasis (i : ℕ) (t : ℝ) : ℝ :=
  Real.cos (2 * (i : ℝ) * Real.pi * t)

theorem fourierCosBasis_def (i : ℕ) (t : ℝ) :
    fourierCosBasis i t = Real.cos (2 * (i : ℝ) * Real.pi * t) := by rfl

@[simp]
theorem fourierCosBasis_apply (i : ℕ) (t : ℝ) :
    fourierCosBasis i t = Real.cos (2 * (i : ℝ) * Real.pi * t) := by rfl

/-- The zeroth cosine Fourier basis function is identically $1$. -/
theorem fourierCosBasis_zero (t : ℝ) : fourierCosBasis 0 t = 1 := by
  simp [fourierCosBasis]

/-- The sine Fourier basis function $\sin(2 i \pi t)$ on $[0, 1]$ (`1note.tex:280`). -/
noncomputable def fourierSinBasis (i : ℕ) (t : ℝ) : ℝ :=
  Real.sin (2 * (i : ℝ) * Real.pi * t)

theorem fourierSinBasis_def (i : ℕ) (t : ℝ) :
    fourierSinBasis i t = Real.sin (2 * (i : ℝ) * Real.pi * t) := by rfl

@[simp]
theorem fourierSinBasis_apply (i : ℕ) (t : ℝ) :
    fourierSinBasis i t = Real.sin (2 * (i : ℝ) * Real.pi * t) := by rfl

/-- The zeroth sine Fourier basis function is identically $0$. -/
theorem fourierSinBasis_zero (t : ℝ) : fourierSinBasis 0 t = 0 := by
  simp [fourierSinBasis]

/-- The $i$-th cosine Fourier coefficient $a_i = 2 \int_0^1 f(t) \cos(2 i \pi t)\,\mathrm{d}t$
(`1note.tex:284`). -/
noncomputable def fourierCoeffA (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, f t * fourierCosBasis i t

theorem fourierCoeffA_def (f : ℝ → ℝ) (i : ℕ) :
    fourierCoeffA f i = 2 * ∫ t in (0 : ℝ)..1, f t * fourierCosBasis i t := by rfl

@[simp]
theorem fourierCoeffA_apply (f : ℝ → ℝ) (i : ℕ) :
    fourierCoeffA f i = 2 * ∫ t in (0 : ℝ)..1, f t * fourierCosBasis i t := by rfl

/-- The $i$-th sine Fourier coefficient $b_i = 2 \int_0^1 f(t) \sin(2 i \pi t)\,\mathrm{d}t$
(`1note.tex:284`). -/
noncomputable def fourierCoeffB (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, f t * fourierSinBasis i t

theorem fourierCoeffB_def (f : ℝ → ℝ) (i : ℕ) :
    fourierCoeffB f i = 2 * ∫ t in (0 : ℝ)..1, f t * fourierSinBasis i t := by rfl

@[simp]
theorem fourierCoeffB_apply (f : ℝ → ℝ) (i : ℕ) :
    fourierCoeffB f i = 2 * ∫ t in (0 : ℝ)..1, f t * fourierSinBasis i t := by rfl

/-- The cosine series $c(s, t) = \sum_{i=1}^\infty \frac{1}{2 i^2 \pi^2} \cos(2 i \pi s)
\cos(2 i \pi t)$ from Example 2.9 (`1note.tex:350`), indexed by $i + 1$ for $i : \mathbb{N}$
so every denominator is strictly positive. -/
noncomputable def cosineGreenSeries (s t : ℝ) : ℝ :=
  ∑' i : ℕ, (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
    (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t)

theorem cosineGreenSeries_def (s t : ℝ) :
    cosineGreenSeries s t =
      ∑' i : ℕ, (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
        (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t) := by rfl

/-- The true closed-form value of the cosine series $c(s, t)$ on $[0, 1]^2$:
$\frac{1}{12} + \frac{1}{2}(s^2 + t^2 - \max(s, t)) - \frac{1}{2}\mathbf{1}_{[1, 2]}(s + t)
(s + t - 1)$ (repairing the $\min(s, t)$ typo in `1note.tex:368`). -/
noncomputable def cosineGreenClosedForm (s t : ℝ) : ℝ :=
  1 / 12 + (1 / 2 : ℝ) * (s ^ 2 + t ^ 2 - max s t) -
    (1 / 2 : ℝ) * (if 1 ≤ s + t ∧ s + t ≤ 2 then (1 : ℝ) else 0) * (s + t - 1)

theorem cosineGreenClosedForm_def (s t : ℝ) :
    cosineGreenClosedForm s t =
      1 / 12 + (1 / 2 : ℝ) * (s ^ 2 + t ^ 2 - max s t) -
        (1 / 2 : ℝ) * (if 1 ≤ s + t ∧ s + t ≤ 2 then (1 : ℝ) else 0) * (s + t - 1) := by rfl

/-- The literal display formula printed in `1note.tex:368` with $s \wedge t = \min(s, t)$ in place
of $s \vee t = \max(s, t)$. -/
noncomputable def cosineGreenPaperFormula (s t : ℝ) : ℝ :=
  1 / 12 + (1 / 2 : ℝ) * (s ^ 2 + t ^ 2 - min s t) -
    (1 / 2 : ℝ) * (if 1 ≤ s + t ∧ s + t ≤ 2 then (1 : ℝ) else 0) * (s + t - 1)

theorem cosineGreenPaperFormula_def (s t : ℝ) :
    cosineGreenPaperFormula s t =
      1 / 12 + (1 / 2 : ℝ) * (s ^ 2 + t ^ 2 - min s t) -
        (1 / 2 : ℝ) * (if 1 ≤ s + t ∧ s + t ≤ 2 then (1 : ℝ) else 0) * (s + t - 1) := by rfl

/-- The general Fourier Green's function series
$\sum_{i=1}^\infty \frac{1}{2 i^2 \pi^2}(\cos(2 i \pi s)\cos(2 i \pi t) +
\sin(2 i \pi s)\sin(2 i \pi t))$ from Eq. (13) and Eq. (18) (``,
``, `1note.tex:328, 471`). -/
noncomputable def fourierGreenSeries (s t : ℝ) : ℝ :=
  ∑' i : ℕ, (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
    (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t +
      fourierSinBasis (i + 1) s * fourierSinBasis (i + 1) t)

theorem fourierGreenSeries_def (s t : ℝ) :
    fourierGreenSeries s t =
      ∑' i : ℕ, (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
        (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t +
          fourierSinBasis (i + 1) s * fourierSinBasis (i + 1) t) := by rfl

/-- The Dirichlet Fourier Green's function series
$\sum_{i=1}^\infty \frac{1}{2 i^2 \pi^2}((\cos(2 i \pi s) - 1)(\cos(2 i \pi t) - 1) +
\sin(2 i \pi s)\sin(2 i \pi t))$ from Example 2.10 (``, `1note.tex:402`). -/
noncomputable def dirichletFourierGreenSeries (s t : ℝ) : ℝ :=
  ∑' i : ℕ, (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
    ((fourierCosBasis (i + 1) s - 1) * (fourierCosBasis (i + 1) t - 1) +
      fourierSinBasis (i + 1) s * fourierSinBasis (i + 1) t)

theorem dirichletFourierGreenSeries_def (s t : ℝ) :
    dirichletFourierGreenSeries s t =
      ∑' i : ℕ, (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
        ((fourierCosBasis (i + 1) s - 1) * (fourierCosBasis (i + 1) t - 1) +
          fourierSinBasis (i + 1) s * fourierSinBasis (i + 1) t) := by rfl

/-- The odd-function sine Fourier Green's function series
$\sum_{i=1}^\infty \frac{1}{2 i^2 \pi^2} \sin(2 i \pi s)\sin(2 i \pi t)$ from Example 2.14
(`1note.tex:489`). -/
noncomputable def sineGreenSeries (s t : ℝ) : ℝ :=
  ∑' i : ℕ, (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
    (fourierSinBasis (i + 1) s * fourierSinBasis (i + 1) t)

theorem sineGreenSeries_def (s t : ℝ) :
    sineGreenSeries s t =
      ∑' i : ℕ, (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
        (fourierSinBasis (i + 1) s * fourierSinBasis (i + 1) t) := by rfl

/-! ### 4. Smoothing Spline Functionals and Green's Matrix Estimators (Sections 1 & 3) -/

/-- The classical second-order smoothing spline objective functional
$\sum_{i=1}^m (y_i - \theta(t_i))^2 + \lambda \int_0^1 (\theta''(t))^2\,\mathrm{d}t$ from Eq. (1)
(``, `1note.tex:106`). -/
noncomputable def classicalSplineObjective {m : ℕ} (t y : Fin m → ℝ) (lam : ℝ)
    (theta : ℝ → ℝ) : ℝ :=
  (∑ i : Fin m, (y i - theta (t i)) ^ 2) +
    lam * ∫ s in (0 : ℝ)..1, (deriv (deriv theta) s) ^ 2

theorem classicalSplineObjective_def {m : ℕ} (t y : Fin m → ℝ) (lam : ℝ) (theta : ℝ → ℝ) :
    classicalSplineObjective t y lam theta =
      (∑ i : Fin m, (y i - theta (t i)) ^ 2) +
        lam * ∫ s in (0 : ℝ)..1, (deriv (deriv theta) s) ^ 2 := by rfl

@[simp]
theorem classicalSplineObjective_apply {m : ℕ} (t y : Fin m → ℝ) (lam : ℝ) (theta : ℝ → ℝ) :
    classicalSplineObjective t y lam theta =
      (∑ i : Fin m, (y i - theta (t i)) ^ 2) +
        lam * ∫ s in (0 : ℝ)..1, (deriv (deriv theta) s) ^ 2 := by rfl

/-- The sum-of-squared-errors data fidelity term $\sum_{i=1}^m (y_i - \theta(t_i))^2$
(`1note.tex:622, 630`). -/
def dataFidelity {m : ℕ} (t y : Fin m → ℝ) (theta : ℝ → ℝ) : ℝ :=
  ∑ i : Fin m, (y i - theta (t i)) ^ 2

theorem dataFidelity_def {m : ℕ} (t y : Fin m → ℝ) (theta : ℝ → ℝ) :
    dataFidelity t y theta = ∑ i : Fin m, (y i - theta (t i)) ^ 2 := by rfl

@[simp]
theorem dataFidelity_apply {m : ℕ} (t y : Fin m → ℝ) (theta : ℝ → ℝ) :
    dataFidelity t y theta = ∑ i : Fin m, (y i - theta (t i)) ^ 2 := by rfl

/-- The integrated squared first-derivative roughness measure
$P(\theta) = \int_0^1 (\theta'(t))^2\,\mathrm{d}t$ (`1note.tex:626`). -/
noncomputable def roughnessPenalty (theta : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (deriv theta s) ^ 2

theorem roughnessPenalty_def (theta : ℝ → ℝ) :
    roughnessPenalty theta = ∫ s in (0 : ℝ)..1, (deriv theta s) ^ 2 := by rfl

@[simp]
theorem roughnessPenalty_apply (theta : ℝ → ℝ) :
    roughnessPenalty theta = ∫ s in (0 : ℝ)..1, (deriv theta s) ^ 2 := by rfl

/-- The negative log-likelihood $\ell(\theta, \sigma^2) = \frac{m}{2}\log(\sigma^2) +
\frac{1}{2\sigma^2}\sum_{i=1}^m (y_i - \theta(t_i))^2$ from Eq. (21) (``,
`1note.tex:622`). -/
noncomputable def negLogLikelihood {m : ℕ} (t y : Fin m → ℝ) (theta : ℝ → ℝ) (sigmaSq : ℝ) : ℝ :=
  ((m : ℝ) / 2) * Real.log sigmaSq + (1 / (2 * sigmaSq)) * dataFidelity t y theta

theorem negLogLikelihood_def {m : ℕ} (t y : Fin m → ℝ) (theta : ℝ → ℝ) (sigmaSq : ℝ) :
    negLogLikelihood t y theta sigmaSq =
      ((m : ℝ) / 2) * Real.log sigmaSq + (1 / (2 * sigmaSq)) * dataFidelity t y theta := by rfl

@[simp]
theorem negLogLikelihood_apply {m : ℕ} (t y : Fin m → ℝ) (theta : ℝ → ℝ) (sigmaSq : ℝ) :
    negLogLikelihood t y theta sigmaSq =
      ((m : ℝ) / 2) * Real.log sigmaSq + (1 / (2 * sigmaSq)) * dataFidelity t y theta := by rfl

/-- The first-order penalized log-likelihood functional
$\ell_\lambda(\theta) = \sum_{i=1}^m (y_i - \theta(t_i))^2 + \lambda P(\theta)$ from Eq. (2) and
Eq. (22) (``, ``, `1note.tex:112, 630`). -/
noncomputable def penalizedLogLikelihood {m : ℕ} (t y : Fin m → ℝ) (lam : ℝ)
    (theta : ℝ → ℝ) : ℝ :=
  dataFidelity t y theta + lam * roughnessPenalty theta

theorem penalizedLogLikelihood_def {m : ℕ} (t y : Fin m → ℝ) (lam : ℝ) (theta : ℝ → ℝ) :
    penalizedLogLikelihood t y lam theta =
      dataFidelity t y theta + lam * roughnessPenalty theta := by rfl

@[simp]
theorem penalizedLogLikelihood_apply {m : ℕ} (t y : Fin m → ℝ) (lam : ℝ) (theta : ℝ → ℝ) :
    penalizedLogLikelihood t y lam theta =
      dataFidelity t y theta + lam * roughnessPenalty theta := by rfl

/-- The $m \times m$ Green's evaluation matrix $G_{i,j} = \mathcal{G}(t_i, t_j)$
(`1note.tex:689`). -/
def greenMatrix {m : ℕ} (G : ℝ → ℝ → ℝ) (t : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ G (t i) (t j)

theorem greenMatrix_def {m : ℕ} (G : ℝ → ℝ → ℝ) (t : Fin m → ℝ) :
    greenMatrix G t = Matrix.of fun i j ↦ G (t i) (t j) := by rfl

@[simp]
theorem greenMatrix_apply {m : ℕ} (G : ℝ → ℝ → ℝ) (t : Fin m → ℝ) (i j : Fin m) :
    greenMatrix G t i j = G (t i) (t j) := by rfl

/-- The cross-evaluation matrix $G(\boldsymbol{s}, \boldsymbol{t})_{i,j} = \mathcal{G}(s_i, t_j)$
from Section 4.2 (`1note.tex:814-820`). -/
def greenCrossMatrix {l m : ℕ} (G : ℝ → ℝ → ℝ) (s : Fin l → ℝ) (t : Fin m → ℝ) :
    Matrix (Fin l) (Fin m) ℝ :=
  Matrix.of fun i j ↦ G (s i) (t j)

theorem greenCrossMatrix_def {l m : ℕ} (G : ℝ → ℝ → ℝ) (s : Fin l → ℝ) (t : Fin m → ℝ) :
    greenCrossMatrix G s t = Matrix.of fun i j ↦ G (s i) (t j) := by rfl

@[simp]
theorem greenCrossMatrix_apply {l m : ℕ} (G : ℝ → ℝ → ℝ) (s : Fin l → ℝ) (t : Fin m → ℝ)
    (i : Fin l) (j : Fin m) :
    greenCrossMatrix G s t i j = G (s i) (t j) := by rfl

/-- The evaluation vector $G(u)_i = \mathcal{G}(t_i, u)$ at a point $u \in \mathbb{R}$
(`1note.tex:706`). -/
def greenEvalVec {m : ℕ} (G : ℝ → ℝ → ℝ) (t : Fin m → ℝ) (u : ℝ) : Fin m → ℝ :=
  fun i ↦ G (t i) u

theorem greenEvalVec_def {m : ℕ} (G : ℝ → ℝ → ℝ) (t : Fin m → ℝ) (u : ℝ) :
    greenEvalVec G t u = fun i ↦ G (t i) u := by rfl

@[simp]
theorem greenEvalVec_apply {m : ℕ} (G : ℝ → ℝ → ℝ) (t : Fin m → ℝ) (u : ℝ) (i : Fin m) :
    greenEvalVec G t u i = G (t i) u := by rfl

/-- The smoothing spline coefficient vector $\boldsymbol{c} = (G + \lambda I_m)^{-1}\boldsymbol{y}$
solving Eq. (25) (``, `1note.tex:701`). -/
noncomputable def smoothingSplineCoeffs {m : ℕ} (G : ℝ → ℝ → ℝ) (t y : Fin m → ℝ) (lam : ℝ) :
    Fin m → ℝ :=
  (greenMatrix G t + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ y

theorem smoothingSplineCoeffs_def {m : ℕ} (G : ℝ → ℝ → ℝ) (t y : Fin m → ℝ) (lam : ℝ) :
    smoothingSplineCoeffs G t y lam =
      (greenMatrix G t + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ y := by rfl

/-- The smoothing spline estimator $\hat\theta(u) = G(u)^\top (G + \lambda I_m)^{-1}\boldsymbol{y}
= \sum_{i=1}^m c_i \mathcal{G}(t_i, u)$ from Eq. (26) (``,
`1note.tex:677, 714`). -/
noncomputable def smoothingSplineEstimator {m : ℕ} (G : ℝ → ℝ → ℝ) (t y : Fin m → ℝ) (lam : ℝ)
    (u : ℝ) : ℝ :=
  greenEvalVec G t u ⬝ᵥ smoothingSplineCoeffs G t y lam

theorem smoothingSplineEstimator_def {m : ℕ} (G : ℝ → ℝ → ℝ) (t y : Fin m → ℝ) (lam : ℝ)
    (u : ℝ) :
    smoothingSplineEstimator G t y lam u =
      greenEvalVec G t u ⬝ᵥ smoothingSplineCoeffs G t y lam := by rfl

@[simp]
theorem smoothingSplineEstimator_apply {m : ℕ} (G : ℝ → ℝ → ℝ) (t y : Fin m → ℝ) (lam : ℝ)
    (u : ℝ) :
    smoothingSplineEstimator G t y lam u =
      greenEvalVec G t u ⬝ᵥ smoothingSplineCoeffs G t y lam := by rfl

/-! ### 5. Gaussian Process Conditioning and MAP Estimation (Section 4) -/

/-- The Schur-complement conditional mean vector
$\boldsymbol{\mu}_1 + \Sigma_{12}\Sigma_{22}^{-1}(\boldsymbol{a} - \boldsymbol{\mu}_2)$ for a
partitioned multivariate normal distribution (`1note.tex:770`). -/
noncomputable def schurCondMean {n₁ n₂ : ℕ} (mu₁ : Fin n₁ → ℝ) (mu₂ : Fin n₂ → ℝ)
    (Sigma₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (Sigma₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (a : Fin n₂ → ℝ) : Fin n₁ → ℝ :=
  mu₁ + (Sigma₁₂ * Sigma₂₂⁻¹) *ᵥ (a - mu₂)

theorem schurCondMean_def {n₁ n₂ : ℕ} (mu₁ : Fin n₁ → ℝ) (mu₂ : Fin n₂ → ℝ)
    (Sigma₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (Sigma₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (a : Fin n₂ → ℝ) :
    schurCondMean mu₁ mu₂ Sigma₁₂ Sigma₂₂ a =
      mu₁ + (Sigma₁₂ * Sigma₂₂⁻¹) *ᵥ (a - mu₂) := by rfl

@[simp]
theorem schurCondMean_apply {n₁ n₂ : ℕ} (mu₁ : Fin n₁ → ℝ) (mu₂ : Fin n₂ → ℝ)
    (Sigma₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (Sigma₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (a : Fin n₂ → ℝ) :
    schurCondMean mu₁ mu₂ Sigma₁₂ Sigma₂₂ a =
      mu₁ + (Sigma₁₂ * Sigma₂₂⁻¹) *ᵥ (a - mu₂) := by rfl

/-- The Schur-complement conditional covariance matrix
$\Sigma_{11} - \Sigma_{12}\Sigma_{22}^{-1}\Sigma_{21}$ for a partitioned multivariate normal
distribution (`1note.tex:775`). -/
noncomputable def schurCondCov {n₁ n₂ : ℕ} (Sigma₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Sigma₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (Sigma₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ)
    (Sigma₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ) : Matrix (Fin n₁) (Fin n₁) ℝ :=
  Sigma₁₁ - Sigma₁₂ * Sigma₂₂⁻¹ * Sigma₂₁

theorem schurCondCov_def {n₁ n₂ : ℕ} (Sigma₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Sigma₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (Sigma₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ)
    (Sigma₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    schurCondCov Sigma₁₁ Sigma₁₂ Sigma₂₁ Sigma₂₂ =
      Sigma₁₁ - Sigma₁₂ * Sigma₂₂⁻¹ * Sigma₂₁ := by rfl

@[simp]
theorem schurCondCov_apply {n₁ n₂ : ℕ} (Sigma₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Sigma₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (Sigma₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ)
    (Sigma₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    schurCondCov Sigma₁₁ Sigma₁₂ Sigma₂₁ Sigma₂₂ =
      Sigma₁₁ - Sigma₁₂ * Sigma₂₂⁻¹ * Sigma₂₁ := by rfl

/-- The Bayesian maximum a posteriori (MAP) estimator
$\hat{\boldsymbol{\theta}}_{\mathrm{MAP}} = G(\boldsymbol{s}, \boldsymbol{t})
(G(\boldsymbol{t}, \boldsymbol{t}) + \tau^{-2} I_m)^{-1}\boldsymbol{y}$ from Eq. (27)
(``, `1note.tex:820`). -/
noncomputable def mapEstimator {l m : ℕ} (G : ℝ → ℝ → ℝ) (s : Fin l → ℝ) (t y : Fin m → ℝ)
    (tau : ℝ) : Fin l → ℝ :=
  greenCrossMatrix G s t *ᵥ
    ((greenMatrix G t + (tau ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ y)

theorem mapEstimator_def {l m : ℕ} (G : ℝ → ℝ → ℝ) (s : Fin l → ℝ) (t y : Fin m → ℝ)
    (tau : ℝ) :
    mapEstimator G s t y tau =
      greenCrossMatrix G s t *ᵥ
        ((greenMatrix G t + (tau ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ y) := by rfl

@[simp]
theorem mapEstimator_apply {l m : ℕ} (G : ℝ → ℝ → ℝ) (s : Fin l → ℝ) (t y : Fin m → ℝ)
    (tau : ℝ) :
    mapEstimator G s t y tau =
      greenCrossMatrix G s t *ᵥ
        ((greenMatrix G t + (tau ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ y) := by rfl

/-- The finite-difference derivative covariance term
$\mathcal{G}_\epsilon'(s, 1) = \frac{\mathcal{G}(s, 1) - \mathcal{G}(s, 1 - \epsilon)}{\epsilon}$
from Example 4.2 (``, `1note.tex:850`). -/
noncomputable def finiteDiffDerivKernel (G : ℝ → ℝ → ℝ) (eps s : ℝ) : ℝ :=
  (G s 1 - G s (1 - eps)) / eps

theorem finiteDiffDerivKernel_def (G : ℝ → ℝ → ℝ) (eps s : ℝ) :
    finiteDiffDerivKernel G eps s = (G s 1 - G s (1 - eps)) / eps := by rfl

@[simp]
theorem finiteDiffDerivKernel_apply (G : ℝ → ℝ → ℝ) (eps s : ℝ) :
    finiteDiffDerivKernel G eps s = (G s 1 - G s (1 - eps)) / eps := by rfl

/-- The $2 \times 2$ conditional covariance matrix of $(x(s), x(t))$ given
$(x(1) - x(1 - \epsilon)) / \epsilon = 0$ from Example 4.2 (``,
`1note.tex:838-849`). -/
noncomputable def neumannCondCovMatrix (G : ℝ → ℝ → ℝ) (eps s t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let pts : Fin 2 → ℝ := ![s, t]
  let denom : ℝ := G 1 1 + G (1 - eps) (1 - eps) - 2 * G 1 (1 - eps)
  Matrix.of fun i j ↦
    G (pts i) (pts j) -
      (eps ^ 2 / denom) *
        (finiteDiffDerivKernel G eps (pts i) * finiteDiffDerivKernel G eps (pts j))

theorem neumannCondCovMatrix_def (G : ℝ → ℝ → ℝ) (eps s t : ℝ) :
    neumannCondCovMatrix G eps s t =
      Matrix.of fun i j ↦
        G (![s, t] i) (![s, t] j) -
          (eps ^ 2 / (G 1 1 + G (1 - eps) (1 - eps) - 2 * G 1 (1 - eps))) *
            (finiteDiffDerivKernel G eps (![s, t] i) *
              finiteDiffDerivKernel G eps (![s, t] j)) := by rfl

end Papers.arxiv_2102_03306
