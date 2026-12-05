module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Peimeng Yin, "Energy stable
   Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows",
   arXiv:2101.00152, https://arxiv.org/abs/2101.00152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuous Fourth-Order Gradient Flows and Swift--Hohenberg Benchmarks

This module formalizes the continuous partial differential equation theory, free-energy dissipation
laws, Swift--Hohenberg double-well potential analysis, experimental convergence order formulas, and
two-dimensional exact benchmark solutions in Lean under standard Lean axioms for Hailiang Liu
and Peimeng Yin, *Energy stable Runge-Kutta discontinuous Galerkin schemes for fourth order
gradient flows* (`arXiv:2101.00152v1`).

## Main declarations

* `Papers.arxiv_2101_00152.euclidLaplacian`, `Papers.arxiv_2101_00152.helmholtzOp`:
  Euclidean Laplacian $\Delta$ and shifted second-order operator $\mathcal{L} u = -(\Delta u + a u)$
  on $\mathbb{R}^d$, with coordinate second-derivative expansion and linearity lemmas.
* `Papers.arxiv_2101_00152.IsFourthOrderGradFlowSol`,
  `Papers.arxiv_2101_00152.IsMixedGradFlowSol`,
  `Papers.arxiv_2101_00152.isFourthOrderGradFlowSol_iff_exists_isMixedGradFlowSol`:
  fourth-order gradient flow $u_t = -\mathcal{L}^2 u - \Phi'(u)$ and its symmetric mixed formulation
  $u_t = -\mathcal{L} q - \Phi'(u)$, $q = \mathcal{L} u$.
* `Papers.arxiv_2101_00152.continuousFreeEnergy`, `Papers.arxiv_2101_00152.IsBoxPeriodic`,
  `Papers.arxiv_2101_00152.HasHomogeneousNeumannLaplacianBC`,
  `Papers.arxiv_2101_00152.setIntegral_helmholtzOp_mul_periodic`,
  `Papers.arxiv_2101_00152.setIntegral_helmholtzOp_symm_periodic`,
  `Papers.arxiv_2101_00152.setIntegral_helmholtzOp_mul_neumann`,
  `Papers.arxiv_2101_00152.setIntegral_helmholtzOp_symm_neumann`:
  continuous free-energy functional $\mathcal{E}(u) = \int_\Omega (\frac{1}{2}(\mathcal{L}u)^2 +
  \Phi(u))\,\mathrm{d}x$ and Green's symmetry of $\mathcal{L}$ on both periodic orthotopes and
  bounded convex polyhedra under homogeneous Neumann boundary conditions
  $\partial_{\mathbf{n}} u = \partial_{\mathbf{n}} \Delta u = 0$.
* `Papers.arxiv_2101_00152.hasDerivAt_continuousFreeEnergy_periodic`,
  `Papers.arxiv_2101_00152.hasDerivAt_continuousFreeEnergy_neumann`,
  `Papers.arxiv_2101_00152.deriv_continuousFreeEnergy_nonpos_periodic`,
  `Papers.arxiv_2101_00152.deriv_continuousFreeEnergy_nonpos_neumann`:
  exact continuous energy dissipation laws
  $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}(u(t)) = -\int_\Omega |u_t(t,x)|^2\,\mathrm{d}x \le 0$.
* `Papers.arxiv_2101_00152.swiftHohenbergPotential`,
  `Papers.arxiv_2101_00152.swiftHohenbergWellPlus`,
  `Papers.arxiv_2101_00152.swiftHohenbergWellMinus`,
  `Papers.arxiv_2101_00152.swiftHohenbergLowerBound`,
  `Papers.arxiv_2101_00152.swiftHohenberg_rhs_eq`,
  `Papers.arxiv_2101_00152.swiftHohenbergLowerBound_le`,
  `Papers.arxiv_2101_00152.swiftHohenbergPotential_add_pos`:
  Swift--Hohenberg double-well potential $\Phi(u) = -\frac{\varepsilon}{2}u^2 - \frac{g}{3}u^3 +
  \frac{u^4}{4}$, PDE expansion at $a = 1$, critical points $\{0, u_+, u_-\}$, exact well-depth
  formula, global sharp lower bound, and parameter bounds for all numerical test regimes.
* `Papers.arxiv_2101_00152.spatialEOC`, `Papers.arxiv_2101_00152.temporalEOC`,
  `Papers.arxiv_2101_00152.example41ExactSol`, `Papers.arxiv_2101_00152.example41Source`,
  `Papers.arxiv_2101_00152.example42ExactSol`, `Papers.arxiv_2101_00152.example42Source`:
  experimental order of convergence formulas and verification of the forced two-dimensional
  Swift--Hohenberg exact benchmark solutions.

## Source correspondence

In `LEQRK-DG-PC.tex` (`arXiv:2101.00152v1`):

* Section 1, equations `(1.1)`--`(1.4)`: `euclidLaplacian`, `helmholtzOp`,
  `IsFourthOrderGradFlowSol`, `continuousFreeEnergy`, `IsBoxPeriodic`,
  `HasHomogeneousNeumannLaplacianBC`, `hasDerivAt_continuousFreeEnergy_periodic`,
  `hasDerivAt_continuousFreeEnergy_neumann`.
* Section 2, equation `(2.1)`: `IsMixedGradFlowSol`,
  `isFourthOrderGradFlowSol_iff_exists_isMixedGradFlowSol`.
* Section 4, equations `(4.1)`--`(4.2)` and double-well lower bound: `swiftHohenbergPotential`,
  `hasDerivAt_swiftHohenbergPotential`, `deriv_swiftHohenbergPotential`, `swiftHohenberg_rhs_eq`,
  `swiftHohenbergWellPlus`, `swiftHohenbergWellMinus`, `swiftHohenbergLowerBound`,
  `deriv_swiftHohenbergPotential_eq_zero_iff`, `swiftHohenbergPotential_wellPlus`,
  `swiftHohenbergPotential_wellMinus`, `swiftHohenbergLowerBound_le`,
  `swiftHohenbergPotential_add_nonneg`, `swiftHohenbergPotential_add_pos`,
  `swiftHohenberg_benchmark_params_bound`.
* Section 4, EOC formulas and Examples `4.1` & `4.2` (equations `(4.3)`--`(4.5)`):
  `spatialEOC`, `temporalEOC`, `example41ExactSol`, `example41Source`, `example41Init`,
  `example41ExactSol_pde`, `example42ExactSol`, `example42Source`, `example42Init`,
  `example42ExactSol_pde`.

## Formalization Notes

In Section 4 (line 916 of `LEQRK-DG-PC.tex`), after deriving $\min \Phi = -b$, the text states
`so it suffices to choose the method parameter C_0 ≥ b`, whereas Section 3 (line 322 and Remark 3.1
at line 598) requires strict positivity $\Phi(w) + C_0 > 0$ so that $H(w) =
\Phi'(w) / \sqrt{\Phi(w) + C_0}$ has a nonzero denominator (`C_0 > b = -\inf \Phi`). Both
nonnegativity for $C_0 \ge b$ (`swiftHohenbergPotential_add_nonneg`) and strict positivity for
$C_0 > b$ (`swiftHohenbergPotential_add_pos`) are proved below, together with $b < 1 < 10^3$ for all
benchmark parameter choices in Section 4.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function InnerProductSpace Laplacian MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Gradient Real RealInnerProductSpace Topology

namespace Papers.arxiv_2101_00152

/-! ### 1. Differential Operators on Euclidean Space -/

/-- The Euclidean Laplacian $\Delta u(x)$ of a scalar function $u : \mathbb{R}^d \to \mathbb{R}$. -/
def euclidLaplacian {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := Δ u x

/-- Explicit definition of `euclidLaplacian`. -/
theorem euclidLaplacian_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : euclidLaplacian u x = Δ u x := rfl

/-- `euclidLaplacian` agrees pointwise with Mathlib's `Laplacian.laplacian`. -/
@[simp, grind =]
theorem euclidLaplacian_eq_laplacian {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    euclidLaplacian u = Δ u := rfl

/-- Expansion of `euclidLaplacian` as the sum of second directional Fréchet derivatives along the
standard orthonormal basis of $\mathbb{R}^d$ when `fderiv ℝ u` is differentiable at $x$. -/
theorem euclidLaplacian_eq_sum_fderiv {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    euclidLaplacian u x = ∑ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) := by
  rw [euclidLaplacian_def,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hu]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [EuclideanSpace.basisFun_apply]

/-- Coordinate expansion of `euclidLaplacian` in terms of `iteratedDeriv 2` along each standard
coordinate axis for $C^2$ scalar fields. -/
theorem euclidLaplacian_eq_sum_iteratedDeriv_two {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin d)) :
    euclidLaplacian u x = ∑ i : Fin d,
      iteratedDeriv 2 (fun t : ℝ ↦ u (x + t • EuclideanSpace.single i 1)) 0 := by
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [euclidLaplacian_eq_sum_fderiv hdf2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set e := EuclideanSpace.single i (1 : ℝ)
  set γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • e
  have hγ : ∀ t : ℝ, HasDerivAt γ e t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const e).const_add x
  have h1 : deriv (u ∘ γ) = fun t ↦ fderiv ℝ u (γ t) e := funext fun t ↦
    ((hu.differentiable two_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv
  have h2 : HasDerivAt (fun t ↦ fderiv ℝ u (γ t) e)
      (fderiv ℝ (fun y ↦ fderiv ℝ u y e) x e) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0
      (hdf2.clm_apply (differentiableAt_const e)).hasFDerivAt (hγ 0) (by simp [γ])
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  change fderiv ℝ (fun y ↦ fderiv ℝ u y e) x e = deriv (deriv (u ∘ γ)) 0
  rw [h1, h2.deriv]

/-- Smoothness loss of order two for `euclidLaplacian`. -/
theorem contDiff_euclidLaplacian {d : ℕ} {n m : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ n u) (hm : m + 2 ≤ n) : ContDiff ℝ m (euclidLaplacian u) :=
  hu.laplacian hm

/-- Linearity of `euclidLaplacian` on $C^2$ functions: addition. -/
theorem euclidLaplacian_add {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin d)) :
    euclidLaplacian (u + v) x = euclidLaplacian u x + euclidLaplacian v x :=
  hu.contDiffAt.laplacian_add hv.contDiffAt

/-- Linearity of `euclidLaplacian` on $C^2$ functions: scalar multiplication. -/
theorem euclidLaplacian_smul {d : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin d)) :
    euclidLaplacian (c • u) x = c * euclidLaplacian u x := by
  simpa [smul_eq_mul] using InnerProductSpace.laplacian_smul c hu.contDiffAt

/-- Linearity of `euclidLaplacian`: negation. -/
@[simp]
theorem euclidLaplacian_neg {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidLaplacian (-u) x = -euclidLaplacian u x := by
  change Δ (-u) x = -(Δ u) x; rw [InnerProductSpace.laplacian_neg]; rfl

/-- Linearity of `euclidLaplacian` on $C^2$ functions: subtraction. -/
theorem euclidLaplacian_sub {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin d)) :
    euclidLaplacian (u - v) x = euclidLaplacian u x - euclidLaplacian v x :=
  hu.contDiffAt.laplacian_sub hv.contDiffAt

/-- The shifted second-order Helmholtz-type operator $\mathcal{L} u = -(\Delta u + a u)$ with
physical parameter $a \in \mathbb{R}$. -/
def helmholtzOp {d : ℕ} (a : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := -(euclidLaplacian u x + a * u x)

/-- Explicit definition of `helmholtzOp`. -/
theorem helmholtzOp_def {d : ℕ} (a : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzOp a u x = -(euclidLaplacian u x + a * u x) := rfl

/-- Pointwise evaluation of `helmholtzOp`. -/
@[simp, grind =]
theorem helmholtzOp_apply {d : ℕ} (a : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzOp a u x = -(euclidLaplacian u x + a * u x) := rfl

/-- Regularity of `helmholtzOp`: if $u$ is $C^n$ with $m + 2 \le n$, then $\mathcal{L} u$ is
$C^m$. -/
theorem contDiff_helmholtzOp {d : ℕ} {n m : WithTop ℕ∞} (a : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ n u) (hm : m + 2 ≤ n) :
    ContDiff ℝ m (helmholtzOp a u) :=
  ((hu.laplacian hm).add (contDiff_const.mul (hu.of_le (le_trans le_self_add hm)))).neg

/-- Additivity of `helmholtzOp` on $C^2$ functions. -/
theorem helmholtzOp_add {d : ℕ} (a : ℝ) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzOp a (u + v) x = helmholtzOp a u x + helmholtzOp a v x := by
  simp only [helmholtzOp_apply, Pi.add_apply, euclidLaplacian_add hu hv]; ring

/-- Homogeneity of `helmholtzOp` under scalar multiplication on $C^2$ functions. -/
theorem helmholtzOp_smul {d : ℕ} (a c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzOp a (c • u) x = c * helmholtzOp a u x := by
  simp only [helmholtzOp_apply, Pi.smul_apply, smul_eq_mul, euclidLaplacian_smul c hu]; ring

/-- Negation invariance of `helmholtzOp`. -/
theorem helmholtzOp_neg {d : ℕ} (a : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzOp a (-u) x = -helmholtzOp a u x := by
  simp only [helmholtzOp_apply, Pi.neg_apply, euclidLaplacian_neg]; ring

/-- Subtraction linearity of `helmholtzOp` on $C^2$ functions. -/
theorem helmholtzOp_sub {d : ℕ} (a : ℝ) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzOp a (u - v) x = helmholtzOp a u x - helmholtzOp a v x := by
  simp only [helmholtzOp_apply, Pi.sub_apply, euclidLaplacian_sub hu hv]; ring

/-- Continuity of the Euclidean gradient of a $C^1$ scalar field. -/
private lemma continuous_gradient_of_contDiff_one {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 u) : Continuous (∇ u) :=
  (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)

/-- Gradient of `helmholtzOp a u` for a $C^3$ scalar field $u$:
$\nabla(\mathcal{L} u)(x) = -\nabla(\Delta u)(x) - a \nabla u(x)$. -/
theorem gradient_helmholtzOp {d : ℕ} (a : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 3 u) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (helmholtzOp a u) x = -∇ (euclidLaplacian u) x - a • ∇ u x := by
  have hΔ : DifferentiableAt ℝ (euclidLaplacian u) x :=
    (contDiff_euclidLaplacian hu (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hu1 : DifferentiableAt ℝ u x :=
    (hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero x
  have hdf : HasFDerivAt (helmholtzOp a u)
      (-(fderiv ℝ (euclidLaplacian u) x + a • fderiv ℝ u x)) x :=
    (hΔ.hasFDerivAt.add (hu1.hasFDerivAt.const_mul a)).neg
  apply (toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  rw [toDual_gradient, hdf.fderiv]
  simp only [map_sub, map_neg, map_smul, toDual_gradient, euclidLaplacian_eq_laplacian]; abel

/-! ### 2. Fourth-Order Gradient Flow PDE, Mixed Form, and Free Energy -/

/-- Classical solution predicate for the fourth-order gradient flow
$\partial_t u(t, x) = -\mathcal{L}(\mathcal{L} u(t, \cdot))(x) - \Phi'(u(t, x))$ for $t > 0$ and
$x \in \Omega$. -/
def IsFourthOrderGradFlowSol {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (a : ℝ)
    (Φ : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ t > 0, ∀ x ∈ Ω,
    HasDerivAt (fun s ↦ u s x) (-helmholtzOp a (helmholtzOp a (u t)) x - deriv Φ (u t x)) t

/-- Explicit definition of `IsFourthOrderGradFlowSol`. -/
theorem isFourthOrderGradFlowSol_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (a : ℝ)
    (Φ : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsFourthOrderGradFlowSol Ω a Φ u = ∀ t > 0, ∀ x ∈ Ω,
      HasDerivAt (fun s ↦ u s x) (-helmholtzOp a (helmholtzOp a (u t)) x - deriv Φ (u t x)) t := rfl

/-- Pointwise characterization of `IsFourthOrderGradFlowSol`. -/
@[simp, grind =]
theorem isFourthOrderGradFlowSol_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {a : ℝ}
    {Φ : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsFourthOrderGradFlowSol Ω a Φ u ↔ ∀ t > 0, ∀ x ∈ Ω,
      HasDerivAt (fun s ↦ u s x) (-helmholtzOp a (helmholtzOp a (u t)) x - deriv Φ (u t x)) t :=
  Iff.rfl

/-- Classical solution predicate for the mixed second-order formulation
$\partial_t u = -\mathcal{L} q - \Phi'(u)$, $q = \mathcal{L} u$ for $t > 0$ on $\Omega$. -/
def IsMixedGradFlowSol {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (a : ℝ)
    (Φ : ℝ → ℝ) (u q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t > 0, q t = helmholtzOp a (u t)) ∧
    ∀ t > 0, ∀ x ∈ Ω, HasDerivAt (fun s ↦ u s x) (-helmholtzOp a (q t) x - deriv Φ (u t x)) t

/-- Explicit definition of `IsMixedGradFlowSol`. -/
theorem isMixedGradFlowSol_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (a : ℝ)
    (Φ : ℝ → ℝ) (u q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMixedGradFlowSol Ω a Φ u q = ((∀ t > 0, q t = helmholtzOp a (u t)) ∧
      ∀ t > 0, ∀ x ∈ Ω,
        HasDerivAt (fun s ↦ u s x) (-helmholtzOp a (q t) x - deriv Φ (u t x)) t) := rfl

/-- Pointwise characterization of `IsMixedGradFlowSol`. -/
@[simp, grind =]
theorem isMixedGradFlowSol_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {a : ℝ}
    {Φ : ℝ → ℝ} {u q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMixedGradFlowSol Ω a Φ u q ↔ (∀ t > 0, q t = helmholtzOp a (u t)) ∧
      ∀ t > 0, ∀ x ∈ Ω,
        HasDerivAt (fun s ↦ u s x) (-helmholtzOp a (q t) x - deriv Φ (u t x)) t := Iff.rfl

/-- Equivalence between the fourth-order gradient flow PDE and its mixed second-order system
$u_t = -\mathcal{L} q - \Phi'(u)$, $q = \mathcal{L} u$. -/
theorem isFourthOrderGradFlowSol_iff_exists_isMixedGradFlowSol {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {a : ℝ} {Φ : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsFourthOrderGradFlowSol Ω a Φ u ↔
      ∃ q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsMixedGradFlowSol Ω a Φ u q :=
  ⟨fun hu ↦ ⟨fun t ↦ helmholtzOp a (u t), fun _ _ ↦ rfl, hu⟩,
   fun ⟨_, hq, hu⟩ t ht x hx ↦ hq t ht ▸ hu t ht x hx⟩

/-- The continuous free-energy functional
$\mathcal{E}(u) = \int_\Omega (\frac{1}{2}(\mathcal{L} u(x))^2 + \Phi(u(x)))\,\mathrm{d}x$. -/
def continuousFreeEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (a : ℝ) (Φ : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, ((1 / 2 : ℝ) * (helmholtzOp a u x) ^ 2 + Φ (u x))

/-- Explicit definition of `continuousFreeEnergy`. -/
theorem continuousFreeEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (a : ℝ)
    (Φ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuousFreeEnergy Ω a Φ u =
      ∫ x in Ω, ((1 / 2 : ℝ) * (helmholtzOp a u x) ^ 2 + Φ (u x)) := rfl

/-! ### 3. Green's Identities and Continuous Energy Dissipation Laws -/

/-- Coordinatewise periodicity predicate on an orthotope/box $[\ell, r] \subset \mathbb{R}^d$:
$v(x + (r_i - \ell_i) e_i) = v(x)$ for every $x \in \mathbb{R}^d$ and coordinate $i$. -/
def IsBoxPeriodic {d : ℕ} (ℓ r : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ i : Fin d, ∀ x : EuclideanSpace ℝ (Fin d),
    v (x + (r i - ℓ i) • EuclideanSpace.single i 1) = v x

/-- Explicit definition of `IsBoxPeriodic`. -/
theorem isBoxPeriodic_def {d : ℕ} (ℓ r : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBoxPeriodic ℓ r v = ∀ i : Fin d, ∀ x : EuclideanSpace ℝ (Fin d),
      v (x + (r i - ℓ i) • EuclideanSpace.single i 1) = v x := rfl

/-- Pointwise characterization of `IsBoxPeriodic`. -/
@[simp, grind =]
theorem isBoxPeriodic_iff {d : ℕ} {ℓ r : EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsBoxPeriodic ℓ r v ↔ ∀ i : Fin d, ∀ x : EuclideanSpace ℝ (Fin d),
      v (x + (r i - ℓ i) • EuclideanSpace.single i 1) = v x := Iff.rfl

/-- Homogeneous Neumann boundary conditions $\partial_{\mathbf{n}} u = 0$ and
$\partial_{\mathbf{n}} \Delta u = 0$ on every facet of an open convex polyhedron
$\Omega = \mathrm{openPolyhedron}\;\nu\;c$. -/
def HasHomogeneousNeumannLaplacianBC {d : ℕ} {ι : Type*}
    (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ i : ι, ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪∇ u x, ν i⟫ = 0) ∧
    ∀ i : ι, ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪∇ (euclidLaplacian u) x, ν i⟫ = 0

/-- Explicit definition of `HasHomogeneousNeumannLaplacianBC`. -/
theorem hasHomogeneousNeumannLaplacianBC_def {d : ℕ} {ι : Type*}
    (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasHomogeneousNeumannLaplacianBC ν c u =
      ((∀ i : ι, ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪∇ u x, ν i⟫ = 0) ∧
        ∀ i : ι, ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪∇ (euclidLaplacian u) x, ν i⟫ = 0) := rfl

/-- Pointwise characterization of `HasHomogeneousNeumannLaplacianBC`. -/
@[simp, grind =]
theorem hasHomogeneousNeumannLaplacianBC_iff {d : ℕ} {ι : Type*}
    {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasHomogeneousNeumannLaplacianBC ν c u ↔
      (∀ i : ι, ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪∇ u x, ν i⟫ = 0) ∧
        ∀ i : ι, ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪∇ (euclidLaplacian u) x, ν i⟫ = 0 :=
  Iff.rfl

/-- Under `HasHomogeneousNeumannLaplacianBC`, the normal derivative of $\mathcal{L} u$ also vanishes
on every facet of the polyhedron. -/
theorem inner_gradient_helmholtzOp_eq_zero_of_neumann {d : ℕ} {ι : Type*}
    {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ} (a : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 3 u)
    (hbc : HasHomogeneousNeumannLaplacianBC ν c u) (i : ι)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ TauCeti.polyhedronFacet ν c i) :
    ⟪∇ (helmholtzOp a u) x, ν i⟫ = 0 := by
  rw [gradient_helmholtzOp a hu x, inner_sub_left, inner_neg_left, real_inner_smul_left,
    hbc.2 i x hx, hbc.1 i x hx]; ring

/-- Compactness of a closed orthotope `Set.Icc ℓ r` in `EuclideanSpace ℝ (Fin d)`. -/
private lemma isCompact_Icc_euclideanSpace {d : ℕ} (ℓ r : EuclideanSpace ℝ (Fin d)) :
    IsCompact (Icc ℓ r) := by
  let eL := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have heq : Icc ℓ r = eL.symm '' Icc (eL ℓ) (eL r) := by
    ext x; exact ⟨fun hx ↦ ⟨eL x, hx, eL.symm_apply_apply x⟩, fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy⟩
  exact heq ▸ isCompact_Icc.image eL.symm.continuous

/-- Periodicity of $v$ implies periodicity of its Fréchet derivative along any fixed direction. -/
private lemma isBoxPeriodic_fderiv_apply {d : ℕ} {ℓ r : EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsBoxPeriodic ℓ r v)
    (dir : EuclideanSpace ℝ (Fin d)) :
    IsBoxPeriodic ℓ r (fun x ↦ fderiv ℝ v x dir) := by
  intro i x
  set shift : EuclideanSpace ℝ (Fin d) := (r i - ℓ i) • EuclideanSpace.single i 1
  have hfun : (fun y ↦ v (y + shift)) = v := funext fun y ↦ hv i y
  have hcomp : fderiv ℝ (fun y ↦ v (y + shift)) x = fderiv ℝ v (x + shift) := by
    rw [← fderiv_comp_add_right]
  exact (congrArg (fun L ↦ L dir) hcomp).symm.trans (by rw [hfun])

/-- Periodicity of $v$ and $w$ implies periodicity of their pointwise product. -/
private lemma isBoxPeriodic_mul {d : ℕ} {ℓ r : EuclideanSpace ℝ (Fin d)}
    {v w : EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsBoxPeriodic ℓ r v)
    (hw : IsBoxPeriodic ℓ r w) :
    IsBoxPeriodic ℓ r (fun x ↦ v x * w x) := fun i x ↦ by simp [hv i x, hw i x]

/-- Periodicity of $v$ implies periodicity of $\Delta v$. -/
theorem isBoxPeriodic_euclidLaplacian {d : ℕ} {ℓ r : EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsBoxPeriodic ℓ r v) :
    IsBoxPeriodic ℓ r (euclidLaplacian v) := by
  intro i x
  set shift : EuclideanSpace ℝ (Fin d) := (r i - ℓ i) • EuclideanSpace.single i 1
  have hfun : (fun y ↦ v (y + shift)) = v := funext fun y ↦ hv i y
  simpa [euclidLaplacian_def, hfun] using
    (congrFun (TauCeti.laplacian_comp_add_right v shift) x).symm

/-- Periodicity of $v$ implies periodicity of $\mathcal{L} v$. -/
theorem isBoxPeriodic_helmholtzOp {d : ℕ} {ℓ r : EuclideanSpace ℝ (Fin d)} (a : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsBoxPeriodic ℓ r v) :
    IsBoxPeriodic ℓ r (helmholtzOp a v) := fun i x ↦ by
  simp [helmholtzOp_apply, isBoxPeriodic_euclidLaplacian hv i x, hv i x]

/-- Divergence of a periodic $C^1$ coordinate vector field over a box `Set.Icc ℓ r` in
`EuclideanSpace ℝ (Fin d)` vanishes because opposite boundary face integrals cancel. -/
private theorem setIntegral_box_divergence_eq_zero_of_periodic {d : ℕ}
    {ℓ r : EuclideanSpace ℝ (Fin d)} (hℓr : ℓ ≤ r)
    (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF_c1 : ∀ i, ContDiff ℝ 1 (F i)) (hF_per : ∀ i, IsBoxPeriodic ℓ r (F i)) :
    ∫ x in Icc ℓ r, (∑ i : Fin d, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) = 0 := by
  cases d with
  | zero => simp
  | succ n =>
    set eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)
    have hdiv_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ∑ i : Fin (n + 1), fderiv ℝ (F i) x (EuclideanSpace.single i 1)) := by
      have hterm : ∀ i : Fin (n + 1),
          Continuous (fun x ↦ fderiv ℝ (F i) x (EuclideanSpace.single i 1)) :=
        fun i ↦ ((hF_c1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const
      fun_prop
    have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable_of_equiv
      eL (fun _ _ ↦ Iff.rfl)
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))
      F (fun i x ↦ fderiv ℝ (F i) x) ∅ countable_empty ℓ r hℓr
      (fun i ↦ (hF_c1 i).continuous.continuousOn)
      (fun x _ i ↦ ((hF_c1 i).differentiable one_ne_zero x).hasFDerivAt)
      (fun x ↦ ∑ i : Fin (n + 1), fderiv ℝ (F i) x (EuclideanSpace.single i 1)) (fun _ ↦ rfl)
      (hdiv_cont.continuousOn.integrableOn_compact (isCompact_Icc_euclideanSpace ℓ r))
    rw [hdiv]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hface : ∀ y : Fin n → ℝ,
        F i (eL.symm (i.insertNth (eL r i) y)) =
          F i (eL.symm (i.insertNth (eL ℓ i) y)) := fun y ↦ by
      have hshift : eL.symm (i.insertNth (eL r i) y) =
          eL.symm (i.insertNth (eL ℓ i) y) + (r i - ℓ i) • EuclideanSpace.single i 1 := by
        ext j; by_cases hji : j = i
        · subst hji; simp [eL]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji; simp [eL, Fin.succAbove_ne i k]
      rw [hshift, hF_per i]
    simp_rw [hface, sub_self]

/-- Pointwise divergence expansion of $w \nabla v$:
$\sum_i \partial_i (w \partial_i v) = w \Delta v + \langle \nabla v, \nabla w \rangle$. -/
private lemma sum_fderiv_mul_fderiv_eq_laplacian_add_inner {d : ℕ}
    {v w : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 1 w)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, fderiv ℝ (fun y ↦ w y * fderiv ℝ v y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)) = w x * euclidLaplacian v x + ⟪∇ v x, ∇ w x⟫ := by
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hdw : DifferentiableAt ℝ w x := hw.differentiable one_ne_zero x
  rw [euclidLaplacian_eq_sum_fderiv hdf2, Finset.mul_sum]
  have hcoord : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      ∇ g x i = fderiv ℝ g x (EuclideanSpace.single i 1) := fun g i ↦ by
    have h1 : ⟪∇ g x, EuclideanSpace.single i 1⟫ = fderiv ℝ g x (EuclideanSpace.single i 1) :=
      inner_gradient_left
    rwa [EuclideanSpace.inner_single_right, one_mul] at h1
  have hinner : ⟪∇ v x, ∇ w x⟫ = ∑ i : Fin d,
      fderiv ℝ w x (EuclideanSpace.single i 1) * fderiv ℝ v x (EuclideanSpace.single i 1) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ∇ w x i * ∇ v x i = _; rw [hcoord v i, hcoord w i]
  rw [hinner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set e := EuclideanSpace.single i (1 : ℝ)
  have hmul : HasFDerivAt (fun y ↦ w y * fderiv ℝ v y e)
      (w x • fderiv ℝ (fun y ↦ fderiv ℝ v y e) x + fderiv ℝ v x e • fderiv ℝ w x) x :=
    hdw.hasFDerivAt.mul (hdf2.clm_apply (differentiableAt_const e)).hasFDerivAt
  rw [hmul.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- **Periodic Green's first identity on an orthotope/box.** For $C^2$ periodic $v$ and $C^1$
periodic $w$ on $\Omega = [\ell, r] \subset \mathbb{R}^d$ ($\ell \le r$),
$\int_{[\ell, r]} (w(x)\,\Delta v(x) + \langle \nabla v(x), \nabla w(x) \rangle)\,\mathrm{d}x =
0$. -/
theorem setIntegral_box_green_first_periodic {d : ℕ} {ℓ r : EuclideanSpace ℝ (Fin d)}
    (hℓr : ℓ ≤ r) {v w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 1 w)
    (hv_per : IsBoxPeriodic ℓ r v) (hw_per : IsBoxPeriodic ℓ r w) :
    ∫ x in Icc ℓ r, (w x * euclidLaplacian v x + ⟪∇ v x, ∇ w x⟫) = 0 := by
  let F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i y ↦ w y * fderiv ℝ v y (EuclideanSpace.single i 1)
  have hF_c1 : ∀ i, ContDiff ℝ 1 (F i) := fun i ↦
    hw.mul ((hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  have hF_per : ∀ i, IsBoxPeriodic ℓ r (F i) := fun i ↦
    isBoxPeriodic_mul hw_per (isBoxPeriodic_fderiv_apply hv_per _)
  have hdiv := setIntegral_box_divergence_eq_zero_of_periodic hℓr F hF_c1 hF_per
  rw [← hdiv]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦
    (sum_fderiv_mul_fderiv_eq_laplacian_add_inner hv hw x).symm

/-- **Bilinear Green identity for $\mathcal{L} = -(\Delta + a)$ under periodic boundary
conditions.** For $v \in C^2$ and $w \in C^1$ periodic on $[\ell, r]$,
$\int_{[\ell, r]} (\mathcal{L} v)(x)\,w(x)\,\mathrm{d}x =
\int_{[\ell, r]} (\langle \nabla v(x), \nabla w(x) \rangle - a v(x) w(x))\,\mathrm{d}x$. -/
theorem setIntegral_helmholtzOp_mul_periodic {d : ℕ} {ℓ r : EuclideanSpace ℝ (Fin d)}
    (hℓr : ℓ ≤ r) (a : ℝ) {v w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 1 w)
    (hv_per : IsBoxPeriodic ℓ r v) (hw_per : IsBoxPeriodic ℓ r w) :
    ∫ x in Icc ℓ r, helmholtzOp a v x * w x =
      ∫ x in Icc ℓ r, (⟪∇ v x, ∇ w x⟫ - a * v x * w x) := by
  have hint_c : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous f → IntegrableOn f (Icc ℓ r) :=
    fun hf ↦ hf.continuousOn.integrableOn_compact (isCompact_Icc_euclideanSpace ℓ r)
  have h0 : IntegrableOn (fun x ↦ helmholtzOp a v x * w x) (Icc ℓ r) :=
    hint_c ((contDiff_helmholtzOp a hv (m := 0) (by norm_num)).continuous.mul hw.continuous)
  have h23 : IntegrableOn (fun x ↦ ⟪∇ v x, ∇ w x⟫ - a * v x * w x) (Icc ℓ r) :=
    hint_c (((continuous_gradient_of_contDiff_one (hv.of_le one_le_two)).inner
      (continuous_gradient_of_contDiff_one hw)).sub
      ((continuous_const.mul hv.continuous).mul hw.continuous))
  have hdiff : ∫ x in Icc ℓ r,
      (helmholtzOp a v x * w x - (⟪∇ v x, ∇ w x⟫ - a * v x * w x)) = 0 := by
    have hpt : (fun x ↦ helmholtzOp a v x * w x - (⟪∇ v x, ∇ w x⟫ - a * v x * w x)) =
        fun x ↦ -(w x * euclidLaplacian v x + ⟪∇ v x, ∇ w x⟫) := by
      ext x; simp only [helmholtzOp_apply]; ring
    rw [hpt, integral_neg, setIntegral_box_green_first_periodic hℓr hv hw hv_per hw_per, neg_zero]
  exact sub_eq_zero.mp (integral_sub h0 h23 ▸ hdiff)

/-- **Green's symmetry of $\mathcal{L} = -(\Delta + a)$ under periodic boundary conditions.**
For $v, w \in C^2$ periodic on $[\ell, r]$,
$\int_{[\ell, r]} (\mathcal{L} v)(x)\,w(x)\,\mathrm{d}x =
\int_{[\ell, r]} v(x)\,(\mathcal{L} w)(x)\,\mathrm{d}x$. -/
theorem setIntegral_helmholtzOp_symm_periodic {d : ℕ} {ℓ r : EuclideanSpace ℝ (Fin d)}
    (hℓr : ℓ ≤ r) (a : ℝ) {v w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hv_per : IsBoxPeriodic ℓ r v) (hw_per : IsBoxPeriodic ℓ r w) :
    ∫ x in Icc ℓ r, helmholtzOp a v x * w x = ∫ x in Icc ℓ r, v x * helmholtzOp a w x := by
  rw [setIntegral_helmholtzOp_mul_periodic hℓr a hv (hw.of_le one_le_two) hv_per hw_per,
    setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ mul_comm _ _,
    setIntegral_helmholtzOp_mul_periodic hℓr a hw (hv.of_le one_le_two) hw_per hv_per]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by rw [real_inner_comm]; ring

/-- **Bilinear Green identity for $\mathcal{L} = -(\Delta + a)$ on bounded open convex polyhedra
under homogeneous Neumann boundary conditions.** If $\langle \nabla v(x), \nu_i \rangle = 0$ on
every facet of $\Omega = \mathrm{openPolyhedron}\;\nu\;c$, then for $v \in C^2$ and $w \in C^1$,
$\int_\Omega (\mathcal{L} v)(x)\,w(x)\,\mathrm{d}x =
\int_\Omega (\langle \nabla v(x), \nabla w(x) \rangle - a v(x) w(x))\,\mathrm{d}x$. -/
theorem setIntegral_helmholtzOp_mul_neumann {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (a : ℝ)
    {v w : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 1 w)
    (hvn : ∀ i : ι, ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪∇ v x, ν i⟫ = 0) :
    ∫ x in TauCeti.openPolyhedron ν c, helmholtzOp a v x * w x =
      ∫ x in TauCeti.openPolyhedron ν c, (⟪∇ v x, ∇ w x⟫ - a * v x * w x) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hgreen := TauCeti.setIntegral_openPolyhedron_green_first hν hdist c hbdd hv hw
  have hrhs0 : (∑ i : ι, ∫ x in TauCeti.polyhedronFacet ν c i,
      w x * ⟪∇ v x, ν i⟫ ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) = 0 :=
    Finset.sum_eq_zero fun i _ ↦
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hvn i x hx, mul_zero]
  rw [hrhs0] at hgreen
  have hint_c : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ},
      Continuous f → IntegrableOn f (TauCeti.openPolyhedron ν c) :=
    fun hf ↦ (hf.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have h0 : IntegrableOn (fun x ↦ helmholtzOp a v x * w x) (TauCeti.openPolyhedron ν c) :=
    hint_c ((contDiff_helmholtzOp a hv (m := 0) (by norm_num)).continuous.mul hw.continuous)
  have h23 : IntegrableOn (fun x ↦ ⟪∇ v x, ∇ w x⟫ - a * v x * w x) (TauCeti.openPolyhedron ν c) :=
    hint_c (((continuous_gradient_of_contDiff_one (hv.of_le one_le_two)).inner
      (continuous_gradient_of_contDiff_one hw)).sub
      ((continuous_const.mul hv.continuous).mul hw.continuous))
  have hdiff : ∫ x in TauCeti.openPolyhedron ν c,
      (helmholtzOp a v x * w x - (⟪∇ v x, ∇ w x⟫ - a * v x * w x)) = 0 := by
    have hpt : (fun x ↦ helmholtzOp a v x * w x - (⟪∇ v x, ∇ w x⟫ - a * v x * w x)) =
        fun x ↦ -(w x * Δ v x + ⟪∇ v x, ∇ w x⟫) := by
      ext x; simp only [helmholtzOp_apply, euclidLaplacian_def]; ring
    rw [hpt, integral_neg, hgreen, neg_zero]
  exact sub_eq_zero.mp (integral_sub h0 h23 ▸ hdiff)

/-- **Green's symmetry of $\mathcal{L} = -(\Delta + a)$ on bounded open convex polyhedra under
homogeneous Neumann boundary conditions.** If $\langle \nabla v, \nu_i \rangle = 0$ and
$\langle \nabla w, \nu_i \rangle = 0$ on every facet of $\Omega = \mathrm{openPolyhedron}\;\nu\;c$,
then $\int_\Omega (\mathcal{L} v)\,w\,\mathrm{d}x = \int_\Omega v\,(\mathcal{L} w)\,\mathrm{d}x$. -/
theorem setIntegral_helmholtzOp_symm_neumann {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (a : ℝ)
    {v w : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hvn : ∀ i : ι, ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪∇ v x, ν i⟫ = 0)
    (hwn : ∀ i : ι, ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪∇ w x, ν i⟫ = 0) :
    ∫ x in TauCeti.openPolyhedron ν c, helmholtzOp a v x * w x =
      ∫ x in TauCeti.openPolyhedron ν c, v x * helmholtzOp a w x := by
  have hmeas := (TauCeti.isOpen_openPolyhedron ν c).measurableSet
  rw [setIntegral_helmholtzOp_mul_neumann hν hdist c hbdd a hv (hw.of_le one_le_two) hvn,
    setIntegral_congr_fun hmeas fun _ _ ↦ mul_comm _ _,
    setIntegral_helmholtzOp_mul_neumann hν hdist c hbdd a hw (hv.of_le one_le_two) hwn]
  exact setIntegral_congr_fun hmeas fun _ _ ↦ by rw [real_inner_comm]; ring

/-! #### Commutation of $\partial_t$ and $\Delta$ for $C^3$ space-time fields and DUIS -/

private lemma hasFDerivAt_prodMk_left {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (s, z))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
  (ContinuousAffineMap.prod (ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) s)
    (ContinuousAffineMap.id ℝ (EuclideanSpace ℝ (Fin d)))).hasFDerivAt

private lemma hasDerivAt_prodMk_right {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
  ((ContinuousAffineMap.prod (ContinuousAffineMap.id ℝ ℝ)
    (ContinuousAffineMap.const ℝ ℝ x)).hasFDerivAt (x := t)).hasDerivAt

private lemma hasDerivAt_uncurry_time {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hu : DifferentiableAt ℝ (Function.uncurry u) (t, x)) :
    HasDerivAt (fun s ↦ u s x) (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t := by
  have hd := hu.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prodMk_right t x)
  exact hd

/-- Second spatial directional derivative of $u(s, \cdot)$ written via `fderiv ℝ (fderiv ℝ U)`. -/
private lemma fderiv_two_space_eq_uncurry {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU_c2 : ContDiff ℝ 2 (Function.uncurry u)) (s : ℝ) (x e : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (u s) y e) x e =
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (s, x) (0, e) (0, e) := by
  set U := Function.uncurry u
  have hf1 : ContDiff ℝ 1 (fderiv ℝ U) := hU_c2.fderiv_right (m := 1) (by norm_num)
  have h1 : ∀ y, fderiv ℝ (u s) y e = fderiv ℝ U (s, y) (0, e) := fun y ↦
    congrArg (fun L ↦ L e) ((hU_c2.differentiable two_ne_zero (s, y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left s y)).fderiv
  simp_rw [h1]
  let ev := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), e)
  have hd := (ev.hasFDerivAt.comp (s, x)
    ((hf1.differentiable one_ne_zero (s, x)).hasFDerivAt)).comp x (hasFDerivAt_prodMk_left s x)
  exact congrArg (fun L ↦ L e) hd.fderiv

/-- Mixed partial commutation $\partial_t (\Delta u(t, \cdot))(x) =
\Delta(\partial_t u(t, \cdot))(x)$ for a jointly $C^3$ space-time field. -/
private theorem hasDerivAt_euclidLaplacian_comm {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ euclidLaplacian (u s) x)
      (euclidLaplacian (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
  set U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := Function.uncurry u
  have hU_c2 : ContDiff ℝ 2 U := hu.of_le (by norm_num)
  have hf1_c2 : ContDiff ℝ 2 (fderiv ℝ U) := hu.fderiv_right (m := 2) (by norm_num)
  have hf2_c1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ U)) := hf1_c2.fderiv_right (m := 1) (by norm_num)
  have hU_t : ∀ s y, deriv (fun τ ↦ u τ y) s = fderiv ℝ U (s, y) (1, 0) := fun s y ↦
    (hasDerivAt_uncurry_time s y (hU_c2.differentiable two_ne_zero (s, y))).deriv
  have hU_t_c2 : ContDiff ℝ 2 (fun y ↦ deriv (fun s ↦ u s y) t) := by
    rw [funext (hU_t t)]
    exact (hf1_c2.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  rw [euclidLaplacian_eq_sum_fderiv
    ((hU_t_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
  have hlap_s : ∀ s, euclidLaplacian (u s) x = ∑ i : Fin d,
      fderiv ℝ (fderiv ℝ U) (s, x) (0, EuclideanSpace.single i 1)
        (0, EuclideanSpace.single i 1) := fun s ↦ by
    have hus_c2 : ContDiff ℝ 2 (u s) := hU_c2.comp (contDiff_const.prodMk contDiff_id)
    rw [euclidLaplacian_eq_sum_fderiv
      ((hus_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
    exact Finset.sum_congr rfl fun i _ ↦ fderiv_two_space_eq_uncurry hU_c2 s x _
  simp_rw [hlap_s]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  set e := EuclideanSpace.single i (1 : ℝ)
  let ev : ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), e)).comp
      (ContinuousLinearMap.apply ℝ ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) ((0 : ℝ), e))
  have hd_raw := (ev.hasFDerivAt.comp (t, x)
    ((hf2_c1.differentiable one_ne_zero (t, x)).hasFDerivAt)).comp_hasDerivAt t
    (hasDerivAt_prodMk_right t x)
  have hd_lhs : HasDerivAt (fun s ↦ fderiv ℝ (fderiv ℝ U) (s, x) (0, e) (0, e))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ U)) (t, x) (1, 0) (0, e) (0, e)) t := hd_raw
  suffices hrhs : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ deriv (fun s ↦ u s z) t) y e) x e =
      fderiv ℝ (fderiv ℝ (fderiv ℝ U)) (t, x) (1, 0) (0, e) (0, e) by rwa [hrhs]
  have h_ut_f1 : ∀ y, fderiv ℝ (fun z ↦ deriv (fun s ↦ u s z) t) y e =
      fderiv ℝ (fderiv ℝ U) (t, y) (1, 0) (0, e) := fun y ↦ by
    simp_rw [hU_t t]
    let ev1 := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))
    have hd_eval := (ev1.hasFDerivAt.comp (t, y)
      ((hf1_c2.differentiable two_ne_zero (t, y)).hasFDerivAt)).comp y
      (hasFDerivAt_prodMk_left t y)
    exact (congrArg (fun L ↦ L e) hd_eval.fderiv).trans
      (hU_c2.contDiffAt.isSymmSndFDerivAt (by simp) (0, e) (1, 0))
  simp_rw [h_ut_f1]
  let ev' : ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), e)).comp
      (ContinuousLinearMap.apply ℝ ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) ((1 : ℝ), 0))
  have hd2' := (ev'.hasFDerivAt.comp (t, x)
    ((hf2_c1.differentiable one_ne_zero (t, x)).hasFDerivAt)).comp x (hasFDerivAt_prodMk_left t x)
  exact (congrArg (fun L ↦ L e) hd2'.fderiv).trans (congrArg (fun L ↦ L (0, e))
    ((hf1_c2.contDiffAt (x := (t, x)).isSymmSndFDerivAt (by simp)) ((0 : ℝ), e) ((1 : ℝ), 0)))

/-- Commutation of $\partial_t$ and $\mathcal{L} = -(\Delta + a)$ for a jointly $C^3$ space-time
scalar field $u$. -/
private theorem hasDerivAt_helmholtzOp_comm {d : ℕ} (a : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ helmholtzOp a (u s) x)
      (helmholtzOp a (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
  have hU_c2 : ContDiff ℝ 2 (Function.uncurry u) := hu.of_le (by norm_num)
  have hd := hasDerivAt_uncurry_time t x (hU_c2.differentiable two_ne_zero (t, x))
  exact ((hasDerivAt_euclidLaplacian_comm hu t x).add ((hd.deriv ▸ hd).const_mul a)).neg

/-- Joint $C^1$ regularity of the free-energy density $(t, x) \mapsto
\frac{1}{2}(\mathcal{L} u(t, x))^2 + \Phi(u(t, x))$ when $u$ is jointly $C^3$ and $\Phi \in C^1$. -/
private lemma contDiff_energyDensity_uncurry {d : ℕ} (a : ℝ) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) :
    ContDiff ℝ 1 (Function.uncurry fun t x ↦
      (1 / 2 : ℝ) * (helmholtzOp a (u t) x) ^ 2 + Φ (u t x)) := by
  set U := Function.uncurry u
  have hU_c2 : ContDiff ℝ 2 U := hu.of_le (by norm_num)
  have hU_c1 : ContDiff ℝ 1 U := hu.of_le (by norm_num)
  have hf2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ U)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hlap_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ euclidLaplacian (u p.1) p.2) =
      fun p ↦ ∑ i : Fin d,
        fderiv ℝ (fderiv ℝ U) p (0, EuclideanSpace.single i 1)
          (0, EuclideanSpace.single i 1) := by
    ext ⟨s, x⟩
    have hus_c2 : ContDiff ℝ 2 (u s) := hU_c2.comp (contDiff_const.prodMk contDiff_id)
    rw [euclidLaplacian_eq_sum_fderiv
      ((hus_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
    exact Finset.sum_congr rfl fun i _ ↦ fderiv_two_space_eq_uncurry hU_c2 s x _
  have hlap_c1 : ContDiff ℝ 1
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ euclidLaplacian (u p.1) p.2) := by
    rw [hlap_eq]
    have hterm : ∀ i : Fin d, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fderiv ℝ U) p (0, EuclideanSpace.single i 1)
          (0, EuclideanSpace.single i 1)) := fun i ↦
      (hf2.clm_apply contDiff_const).clm_apply contDiff_const
    fun_prop
  have hL_c1 : ContDiff ℝ 1
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ helmholtzOp a (u p.1) p.2) :=
    (hlap_c1.add (contDiff_const.mul hU_c1)).neg
  exact (contDiff_const.mul (hL_c1.pow 2)).add (hΦ.comp hU_c1)

/-- Differentiation of the continuous free energy under the integral sign on any measurable subset
$\Omega$ contained in a compact set $K \subset \mathbb{R}^d$. -/
private theorem hasDerivAt_continuousFreeEnergy_of_subset_compact {d : ℕ}
    {Ω K : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hK : IsCompact K) (hΩK : Ω ⊆ K) (a : ℝ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 3 (Function.uncurry u)) (t : ℝ) :
    HasDerivAt (fun s ↦ continuousFreeEnergy Ω a Φ (u s))
      (∫ x in Ω, (helmholtzOp a (u t) x *
          helmholtzOp a (fun y ↦ deriv (fun s ↦ u s y) t) x +
        deriv Φ (u t x) * deriv (fun s ↦ u s x) t)) t := by
  let f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s x ↦ (1 / 2 : ℝ) * (helmholtzOp a (u s) x) ^ 2 + Φ (u s x)
  have hf_c1 : ContDiff ℝ 1 (Function.uncurry f) := contDiff_energyDensity_uncurry a hΦ hu
  have hΩ_fin : volume Ω ≠ ⊤ := ((measure_mono hΩK).trans_lt hK.measure_lt_top).ne
  have hderiv := (hasFDerivAt_integral_of_contDiffOn (x₀ := t) Filter.univ_mem hK hΩ_fin hΩK
    hf_c1.contDiffOn).hasDerivAt
  have hint_clm : IntegrableOn (fun x ↦ fderiv ℝ (fun s ↦ f s x) t) Ω := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun s ↦ f s x) t) := by
      have hinl : ∀ x : EuclideanSpace ℝ (Fin d), fderiv ℝ (fun s ↦ f s x) t =
          (fderiv ℝ (Function.uncurry f) (t, x)).comp
            (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin d))) := fun x ↦ by
        have haff : HasFDerivAt (fun s : ℝ ↦ (s, x))
            (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin d))) t :=
          (ContinuousAffineMap.prod (ContinuousAffineMap.id ℝ ℝ)
            (ContinuousAffineMap.const ℝ ℝ x)).hasFDerivAt
        exact ((hf_c1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp t haff).fderiv
      rw [funext hinl]
      exact (ContinuousLinearMap.compL ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip
        (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin d))) |>.continuous.comp
        ((hf_c1.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))
    exact (hcont.continuousOn.integrableOn_compact hK).mono_set hΩK
  rw [ContinuousLinearMap.integral_apply hint_clm] at hderiv
  refine hderiv.congr_deriv (setIntegral_congr_fun hΩ_meas fun x _ ↦ ?_)
  have hterm1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (helmholtzOp a (u s) x) ^ 2)
      (helmholtzOp a (u t) x * helmholtzOp a (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
    convert ((hasDerivAt_helmholtzOp_comm a hu t x).pow 2).const_mul (1 / 2 : ℝ) using 1; ring
  have hd_u := hasDerivAt_uncurry_time t x
    ((hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).differentiable two_ne_zero (t, x))
  have hsum : HasDerivAt (fun s ↦ f s x)
      (helmholtzOp a (u t) x * helmholtzOp a (fun y ↦ deriv (fun s ↦ u s y) t) x +
        deriv Φ (u t x) * deriv (fun s ↦ u s x) t) t :=
    hterm1.add (((hΦ.differentiable one_ne_zero (u t x)).hasDerivAt).comp t (hd_u.deriv ▸ hd_u))
  rw [hsum.hasFDerivAt.fderiv]
  simp

/-- **Continuous energy dissipation law under periodic boundary conditions.** Let $u$ be a $C^4$
space-time solution of the fourth-order gradient flow $\partial_t u = -\mathcal{L}^2 u - \Phi'(u)$
on an orthotope $\Omega = [\ell, r] \subset \mathbb{R}^d$ ($\ell \le r$) such that $u(s, \cdot)$ is
periodic on $[\ell, r]$ for every $s$. Then for every $t > 0$,
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}(u(t)) =
-\int_{[\ell, r]} |\partial_t u(t, x)|^2\,\mathrm{d}x$. -/
theorem hasDerivAt_continuousFreeEnergy_periodic {d : ℕ} {ℓ r : EuclideanSpace ℝ (Fin d)}
    (hℓr : ℓ ≤ r) (a : ℝ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_reg : ContDiff ℝ 4 (Function.uncurry u))
    (hu_per : ∀ s, IsBoxPeriodic ℓ r (u s))
    (hu_sol : IsFourthOrderGradFlowSol (Icc ℓ r) a Φ u)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ continuousFreeEnergy (Icc ℓ r) a Φ (u s))
      (-(∫ x in Icc ℓ r, (deriv (fun s ↦ u s x) t) ^ 2)) t := by
  have hK := isCompact_Icc_euclideanSpace ℓ r
  have hduis := hasDerivAt_continuousFreeEnergy_of_subset_compact measurableSet_Icc hK Subset.rfl
    a hΦ (hu_reg.of_le (by norm_num)) t
  refine hduis.congr_deriv ?_
  set ut : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ deriv (fun s ↦ u s y) t
  set qt : EuclideanSpace ℝ (Fin d) → ℝ := helmholtzOp a (u t)
  have hint_c : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous g → IntegrableOn g (Icc ℓ r) :=
    fun hg ↦ hg.continuousOn.integrableOn_compact hK
  have hut_c4 : ContDiff ℝ 4 (u t) := hu_reg.comp (contDiff_const.prodMk contDiff_id)
  have hqt_c2 : ContDiff ℝ 2 qt := contDiff_helmholtzOp a hut_c4 (by norm_num)
  have hut_c2 : ContDiff ℝ 2 ut := by
    have hf1 : ContDiff ℝ 3 (fderiv ℝ (Function.uncurry u)) :=
      hu_reg.fderiv_right (m := 3) (by norm_num)
    have heq : ut = fun y ↦ fderiv ℝ (Function.uncurry u) (t, y) (1, 0) := funext fun y ↦
      (hasDerivAt_uncurry_time t y (hu_reg.differentiable (by norm_num) (t, y))).deriv
    rw [heq]
    exact ((hf1.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const
  have hut_per : IsBoxPeriodic ℓ r ut := fun i x ↦ by
    have hfun : ∀ s, u s (x + (r i - ℓ i) • EuclideanSpace.single i 1) = u s x :=
      fun s ↦ hu_per s i x
    simp only [ut, hfun]
  have hsymm := setIntegral_helmholtzOp_symm_periodic hℓr a hqt_c2 hut_c2
    (isBoxPeriodic_helmholtzOp a (hu_per t)) hut_per
  have hi1 : IntegrableOn (fun x ↦ qt x * helmholtzOp a ut x) (Icc ℓ r) :=
    hint_c (hqt_c2.continuous.mul (contDiff_helmholtzOp a hut_c2 (m := 0) (by norm_num)).continuous)
  have hi2 : IntegrableOn (fun x ↦ deriv Φ (u t x) * ut x) (Icc ℓ r) :=
    hint_c (((hΦ.continuous_deriv le_rfl).comp hut_c4.continuous).mul hut_c2.continuous)
  have hi1' : IntegrableOn (fun x ↦ helmholtzOp a qt x * ut x) (Icc ℓ r) :=
    hint_c ((contDiff_helmholtzOp a hqt_c2 (m := 0) (by norm_num)).continuous.mul hut_c2.continuous)
  rw [integral_add hi1 hi2, ← hsymm, ← integral_add hi1' hi2, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  have hpde : ut x = -helmholtzOp a qt x - deriv Φ (u t x) := (hu_sol t ht x hx).deriv
  change helmholtzOp a qt x * ut x + deriv Φ (u t x) * ut x = -(ut x) ^ 2
  rw [← add_mul, show helmholtzOp a qt x + deriv Φ (u t x) = -ut x by linarith [hpde]]; ring

/-- Nonpositivity of the energy dissipation rate under periodic boundary conditions:
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}(u(t)) \le 0$. -/
theorem deriv_continuousFreeEnergy_nonpos_periodic {d : ℕ} {ℓ r : EuclideanSpace ℝ (Fin d)}
    (hℓr : ℓ ≤ r) (a : ℝ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_reg : ContDiff ℝ 4 (Function.uncurry u))
    (hu_per : ∀ s, IsBoxPeriodic ℓ r (u s))
    (hu_sol : IsFourthOrderGradFlowSol (Icc ℓ r) a Φ u)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ continuousFreeEnergy (Icc ℓ r) a Φ (u s)) t ≤ 0 := by
  rw [(hasDerivAt_continuousFreeEnergy_periodic hℓr a hΦ hu_reg hu_per hu_sol ht).deriv]
  exact neg_nonpos.mpr (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Continuous energy dissipation law on bounded convex polyhedra under homogeneous Neumann
boundary conditions.** Let $\Omega = \mathrm{openPolyhedron}\;\nu\;c$ be a bounded open convex
polyhedron with pairwise distinct unit outer normals, and let $u$ be a $C^4$ space-time solution of
$\partial_t u = -\mathcal{L}^2 u - \Phi'(u)$ on $\Omega$ satisfying
$\partial_{\mathbf{n}} u = \partial_{\mathbf{n}} \Delta u = 0$ on every facet for all $s$. Then for
every $t > 0$,
$(\mathrm{d}/\mathrm{d}t)\mathcal{E}(u(t)) = -\int_\Omega |\partial_t u(t, x)|^2\,\mathrm{d}x$. -/
theorem hasDerivAt_continuousFreeEnergy_neumann {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (a : ℝ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_reg : ContDiff ℝ 4 (Function.uncurry u))
    (hu_bc : ∀ s, HasHomogeneousNeumannLaplacianBC ν c (u s))
    (hu_sol : IsFourthOrderGradFlowSol (TauCeti.openPolyhedron ν c) a Φ u)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ continuousFreeEnergy (TauCeti.openPolyhedron ν c) a Φ (u s))
      (-(∫ x in TauCeti.openPolyhedron ν c, (deriv (fun s ↦ u s x) t) ^ 2)) t := by
  have hmeas := (TauCeti.isOpen_openPolyhedron ν c).measurableSet
  have hduis := hasDerivAt_continuousFreeEnergy_of_subset_compact hmeas hbdd.isCompact_closure
    subset_closure a hΦ (hu_reg.of_le (by norm_num)) t
  refine hduis.congr_deriv ?_
  set ut : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ deriv (fun s ↦ u s y) t
  set qt : EuclideanSpace ℝ (Fin d) → ℝ := helmholtzOp a (u t)
  have hint_c : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
      Continuous g → IntegrableOn g (TauCeti.openPolyhedron ν c) :=
    fun hg ↦ (hg.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hut_c4 : ContDiff ℝ 4 (u t) := hu_reg.comp (contDiff_const.prodMk contDiff_id)
  have hqt_c2 : ContDiff ℝ 2 qt := contDiff_helmholtzOp a hut_c4 (by norm_num)
  set U := Function.uncurry u
  have hf1 : ContDiff ℝ 3 (fderiv ℝ U) := hu_reg.fderiv_right (m := 3) (by norm_num)
  have hut_eq : ut = fun y ↦ fderiv ℝ U (t, y) (1, 0) := funext fun y ↦
    (hasDerivAt_uncurry_time t y (hu_reg.differentiable (by norm_num) (t, y))).deriv
  have hut_c2 : ContDiff ℝ 2 ut := by
    rw [hut_eq]
    exact ((hf1.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const
  have hqt_n : ∀ i : ι, ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪∇ qt x, ν i⟫ = 0 :=
    fun i x hx ↦ inner_gradient_helmholtzOp_eq_zero_of_neumann a (hut_c4.of_le (by norm_num))
      (hu_bc t) i hx
  have hut_n : ∀ i : ι, ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪∇ ut x, ν i⟫ = 0 := by
    intro i x hx
    rw [inner_gradient_left]
    let ev1 := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))
    have hd_eval := (ev1.hasFDerivAt.comp (t, x)
      ((hf1.differentiable (by norm_num) (t, x)).hasFDerivAt)).comp x (hasFDerivAt_prodMk_left t x)
    have h1 : fderiv ℝ ut x (ν i) = fderiv ℝ (fderiv ℝ U) (t, x) (1, 0) (0, ν i) := by
      rw [hut_eq]
      exact (congrArg (fun L ↦ L (ν i)) hd_eval.fderiv).trans
        ((hu_reg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffAt.isSymmSndFDerivAt
          (by simp) (0, ν i) (1, 0))
    let ev_nu := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ν i)
    have h2_raw := (ev_nu.hasFDerivAt.comp (t, x)
      ((hf1.differentiable (by norm_num) (t, x)).hasFDerivAt)).comp_hasDerivAt t
      (hasDerivAt_prodMk_right t x)
    have h2 : HasDerivAt (fun s ↦ fderiv ℝ U (s, x) (0, ν i))
        (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0) (0, ν i)) t := h2_raw
    have hzero : (fun s ↦ fderiv ℝ U (s, x) (0, ν i)) = fun _ ↦ 0 := funext fun s ↦ by
      have hcomp := ((hu_reg.differentiable (by norm_num) (s, x)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left s x)).fderiv
      have heq_s : fderiv ℝ (u s) x (ν i) = fderiv ℝ U (s, x) (0, ν i) :=
        congrArg (fun L ↦ L (ν i)) hcomp
      rw [← heq_s, ← inner_gradient_left]
      exact (hu_bc s).1 i x hx
    rw [hzero] at h2
    rw [h1, ((hasDerivAt_const t (0 : ℝ)).unique h2).symm]
  have hsymm := setIntegral_helmholtzOp_symm_neumann hν hdist c hbdd a hqt_c2 hut_c2 hqt_n hut_n
  have hi1 : IntegrableOn (fun x ↦ qt x * helmholtzOp a ut x) (TauCeti.openPolyhedron ν c) :=
    hint_c (hqt_c2.continuous.mul (contDiff_helmholtzOp a hut_c2 (m := 0) (by norm_num)).continuous)
  have hi2 : IntegrableOn (fun x ↦ deriv Φ (u t x) * ut x) (TauCeti.openPolyhedron ν c) :=
    hint_c (((hΦ.continuous_deriv le_rfl).comp hut_c4.continuous).mul hut_c2.continuous)
  have hi1' : IntegrableOn (fun x ↦ helmholtzOp a qt x * ut x) (TauCeti.openPolyhedron ν c) :=
    hint_c ((contDiff_helmholtzOp a hqt_c2 (m := 0) (by norm_num)).continuous.mul hut_c2.continuous)
  rw [integral_add hi1 hi2, ← hsymm, ← integral_add hi1' hi2, ← integral_neg]
  refine setIntegral_congr_fun hmeas fun x hx ↦ ?_
  have hpde : ut x = -helmholtzOp a qt x - deriv Φ (u t x) := (hu_sol t ht x hx).deriv
  change helmholtzOp a qt x * ut x + deriv Φ (u t x) * ut x = -(ut x) ^ 2
  rw [← add_mul, show helmholtzOp a qt x + deriv Φ (u t x) = -ut x by linarith [hpde]]; ring

/-- Nonpositivity of the energy dissipation rate on bounded convex polyhedra under homogeneous
Neumann boundary conditions: $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}(u(t)) \le 0$. -/
theorem deriv_continuousFreeEnergy_nonpos_neumann {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (a : ℝ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_reg : ContDiff ℝ 4 (Function.uncurry u))
    (hu_bc : ∀ s, HasHomogeneousNeumannLaplacianBC ν c (u s))
    (hu_sol : IsFourthOrderGradFlowSol (TauCeti.openPolyhedron ν c) a Φ u)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ continuousFreeEnergy (TauCeti.openPolyhedron ν c) a Φ (u s)) t ≤ 0 := by
  rw [(hasDerivAt_continuousFreeEnergy_neumann hν hdist c hbdd a hΦ hu_reg hu_bc hu_sol ht).deriv]
  exact neg_nonpos.mpr (integral_nonneg fun _ ↦ sq_nonneg _)

/-! ### 4. Swift--Hohenberg Potential, Well Depth, and PDE Expansion -/

/-- The Swift--Hohenberg quartic double-well potential
$\Phi(u) = -\frac{\varepsilon}{2} u^2 - \frac{g}{3} u^3 + \frac{1}{4} u^4$. -/
def swiftHohenbergPotential (ε g u : ℝ) : ℝ :=
  -(ε / 2) * u ^ 2 - (g / 3) * u ^ 3 + u ^ 4 / 4

/-- Explicit definition of `swiftHohenbergPotential`. -/
theorem swiftHohenbergPotential_def (ε g u : ℝ) :
    swiftHohenbergPotential ε g u = -(ε / 2) * u ^ 2 - (g / 3) * u ^ 3 + u ^ 4 / 4 := rfl

/-- Pointwise evaluation of `swiftHohenbergPotential`. -/
@[simp, grind =]
theorem swiftHohenbergPotential_apply (ε g u : ℝ) :
    swiftHohenbergPotential ε g u = -(ε / 2) * u ^ 2 - (g / 3) * u ^ 3 + u ^ 4 / 4 := rfl

/-- Smoothness of `swiftHohenbergPotential ε g`. -/
theorem contDiff_swiftHohenbergPotential (ε g : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (swiftHohenbergPotential ε g) := by
  unfold swiftHohenbergPotential; fun_prop

/-- Exact derivative `HasDerivAt` of `swiftHohenbergPotential ε g` at $u$:
$\Phi'(u) = -\varepsilon u - g u^2 + u^3$. -/
theorem hasDerivAt_swiftHohenbergPotential (ε g u : ℝ) :
    HasDerivAt (swiftHohenbergPotential ε g) (-ε * u - g * u ^ 2 + u ^ 3) u := by
  unfold swiftHohenbergPotential
  have h2 := (hasDerivAt_pow 2 u).const_mul (-(ε / 2))
  have h3 := (hasDerivAt_pow 3 u).const_mul (g / 3)
  have h4 := (hasDerivAt_pow 4 u).div_const 4
  convert (h2.sub h3).add h4 using 1; ring

/-- Pointwise `deriv` formula for `swiftHohenbergPotential ε g`:
$\mathrm{deriv}\;\Phi\;(u) = -\varepsilon u - g u^2 + u^3$. -/
@[simp, grind =]
theorem deriv_swiftHohenbergPotential (ε g u : ℝ) :
    deriv (swiftHohenbergPotential ε g) u = -ε * u - g * u ^ 2 + u ^ 3 :=
  (hasDerivAt_swiftHohenbergPotential ε g u).deriv

/-- Operator expansion connecting the general fourth-order gradient flow right-hand side at $a = 1$
and $\Phi = \mathrm{swiftHohenbergPotential}\;\varepsilon\;g$ to the explicit Swift--Hohenberg PDE:
for $u \in C^4(\mathbb{R}^d)$,
$-\mathcal{L}(\mathcal{L} u)(x) - \Phi'(u(x)) = -\Delta^2 u(x) - 2\Delta u(x) +
(\varepsilon - 1)u(x) + g u(x)^2 - u(x)^3$. -/
theorem swiftHohenberg_rhs_eq {d : ℕ} (ε g : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 4 u) (x : EuclideanSpace ℝ (Fin d)) :
    -helmholtzOp 1 (helmholtzOp 1 u) x - deriv (swiftHohenbergPotential ε g) (u x) =
      -euclidLaplacian (euclidLaplacian u) x - 2 * euclidLaplacian u x +
        (ε - 1) * u x + g * (u x) ^ 2 - (u x) ^ 3 := by
  have hLu_eq : helmholtzOp 1 u = -(euclidLaplacian u + u) := by ext y; simp [helmholtzOp_apply]
  have hL2 : helmholtzOp 1 (helmholtzOp 1 u) x =
      euclidLaplacian (euclidLaplacian u) x + 2 * euclidLaplacian u x + u x := by
    rw [hLu_eq, helmholtzOp_neg, helmholtzOp_apply,
      euclidLaplacian_add (contDiff_euclidLaplacian hu (by norm_num)) (hu.of_le (by norm_num)) x]
    simp only [Pi.add_apply]; ring
  rw [hL2, deriv_swiftHohenbergPotential]; ring

/-- Positive well critical point $u_+ = \frac{g + \sqrt{g^2 + 4\varepsilon}}{2}$ of the
Swift--Hohenberg potential. -/
def swiftHohenbergWellPlus (ε g : ℝ) : ℝ := (g + Real.sqrt (g ^ 2 + 4 * ε)) / 2

/-- Explicit definition of `swiftHohenbergWellPlus`. -/
theorem swiftHohenbergWellPlus_def (ε g : ℝ) :
    swiftHohenbergWellPlus ε g = (g + Real.sqrt (g ^ 2 + 4 * ε)) / 2 := rfl

/-- Negative well critical point $u_- = \frac{g - \sqrt{g^2 + 4\varepsilon}}{2}$ of the
Swift--Hohenberg potential. -/
def swiftHohenbergWellMinus (ε g : ℝ) : ℝ := (g - Real.sqrt (g ^ 2 + 4 * ε)) / 2

/-- Explicit definition of `swiftHohenbergWellMinus`. -/
theorem swiftHohenbergWellMinus_def (ε g : ℝ) :
    swiftHohenbergWellMinus ε g = (g - Real.sqrt (g ^ 2 + 4 * ε)) / 2 := rfl

/-- Global sharp lower bound $\min_{v \in \{u_+, u_-\}}
(-\frac{1}{12}(g v (g^2 + 4\varepsilon) + \varepsilon(g^2 + 3\varepsilon)))$ of the
Swift--Hohenberg potential for $\varepsilon > 0$. -/
def swiftHohenbergLowerBound (ε g : ℝ) : ℝ :=
  min (-(1 / 12 : ℝ) * (g * swiftHohenbergWellPlus ε g * (g ^ 2 + 4 * ε) + ε * (g ^ 2 + 3 * ε)))
      (-(1 / 12 : ℝ) * (g * swiftHohenbergWellMinus ε g * (g ^ 2 + 4 * ε) + ε * (g ^ 2 + 3 * ε)))

/-- Explicit definition of `swiftHohenbergLowerBound`. -/
theorem swiftHohenbergLowerBound_def (ε g : ℝ) :
    swiftHohenbergLowerBound ε g =
      min (-(1 / 12 : ℝ) *
            (g * swiftHohenbergWellPlus ε g * (g ^ 2 + 4 * ε) + ε * (g ^ 2 + 3 * ε)))
          (-(1 / 12 : ℝ) *
            (g * swiftHohenbergWellMinus ε g * (g ^ 2 + 4 * ε) + ε * (g ^ 2 + 3 * ε))) := rfl

/-- Strict ordering $u_- < 0 < u_+$ of the Swift--Hohenberg double-well minima when
$\varepsilon > 0$. -/
theorem swiftHohenbergWellMinus_lt_zero_and_pos {ε g : ℝ} (hε : 0 < ε) :
    swiftHohenbergWellMinus ε g < 0 ∧ 0 < swiftHohenbergWellPlus ε g := by
  have hlt : |g| < Real.sqrt (g ^ 2 + 4 * ε) :=
    Real.sqrt_sq_eq_abs g ▸ Real.sqrt_lt_sqrt (sq_nonneg g) (by linarith)
  rw [abs_lt] at hlt
  rw [swiftHohenbergWellMinus_def, swiftHohenbergWellPlus_def]
  exact ⟨by linarith, by linarith⟩

/-- Quadratic equation $u_\pm^2 = g u_\pm + \varepsilon$ satisfied by both critical points when
$\varepsilon > 0$. -/
private lemma sq_swiftHohenbergWell {ε : ℝ} (hε : 0 < ε) (g : ℝ) :
    (swiftHohenbergWellPlus ε g) ^ 2 = g * swiftHohenbergWellPlus ε g + ε ∧
      (swiftHohenbergWellMinus ε g) ^ 2 = g * swiftHohenbergWellMinus ε g + ε := by
  have hs2 : (Real.sqrt (g ^ 2 + 4 * ε)) ^ 2 = g ^ 2 + 4 * ε := Real.sq_sqrt (by positivity)
  rw [swiftHohenbergWellPlus_def, swiftHohenbergWellMinus_def]
  constructor <;> linear_combination (1 / 4 : ℝ) * hs2

/-- Critical point property $\Phi'(u_+) = 0$ for $\varepsilon > 0$. -/
theorem deriv_swiftHohenbergPotential_wellPlus {ε g : ℝ} (hε : 0 < ε) :
    deriv (swiftHohenbergPotential ε g) (swiftHohenbergWellPlus ε g) = 0 := by
  rw [deriv_swiftHohenbergPotential]
  linear_combination swiftHohenbergWellPlus ε g * (sq_swiftHohenbergWell hε g).1

/-- Critical point property $\Phi'(u_-) = 0$ for $\varepsilon > 0$. -/
theorem deriv_swiftHohenbergPotential_wellMinus {ε g : ℝ} (hε : 0 < ε) :
    deriv (swiftHohenbergPotential ε g) (swiftHohenbergWellMinus ε g) = 0 := by
  rw [deriv_swiftHohenbergPotential]
  linear_combination swiftHohenbergWellMinus ε g * (sq_swiftHohenbergWell hε g).2

/-- Complete characterization of all real critical points of `swiftHohenbergPotential ε g` when
$\varepsilon > 0$: $\Phi'(u) = 0 \iff u = 0 \vee u = u_+ \vee u = u_-$. -/
theorem deriv_swiftHohenbergPotential_eq_zero_iff {ε g u : ℝ} (hε : 0 < ε) :
    deriv (swiftHohenbergPotential ε g) u = 0 ↔
      u = 0 ∨ u = swiftHohenbergWellPlus ε g ∨ u = swiftHohenbergWellMinus ε g := by
  have hs2 : (Real.sqrt (g ^ 2 + 4 * ε)) ^ 2 = g ^ 2 + 4 * ε := Real.sq_sqrt (by positivity)
  have hfac : -ε * u - g * u ^ 2 + u ^ 3 =
      u * (u - swiftHohenbergWellPlus ε g) * (u - swiftHohenbergWellMinus ε g) := by
    rw [swiftHohenbergWellPlus_def, swiftHohenbergWellMinus_def]
    linear_combination (u / 4) * hs2
  rw [deriv_swiftHohenbergPotential, hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  tauto

/-- Exact algebraic evaluation of $\Phi(u_+)$ for $\varepsilon > 0$:
$\Phi(u_+) = -\frac{1}{12}(g u_+ (g^2 + 4\varepsilon) + \varepsilon(g^2 + 3\varepsilon))$. -/
theorem swiftHohenbergPotential_wellPlus {ε g : ℝ} (hε : 0 < ε) :
    swiftHohenbergPotential ε g (swiftHohenbergWellPlus ε g) =
      -(1 / 12 : ℝ) * (g * swiftHohenbergWellPlus ε g * (g ^ 2 + 4 * ε) +
        ε * (g ^ 2 + 3 * ε)) := by
  rw [swiftHohenbergPotential_apply]
  linear_combination ((1 / 4 : ℝ) * (swiftHohenbergWellPlus ε g) ^ 2 -
    (1 / 12 : ℝ) * g * swiftHohenbergWellPlus ε g -
    (1 / 12 : ℝ) * g ^ 2 - (1 / 4 : ℝ) * ε) * (sq_swiftHohenbergWell hε g).1

/-- Exact algebraic evaluation of $\Phi(u_-)$ for $\varepsilon > 0$:
$\Phi(u_-) = -\frac{1}{12}(g u_- (g^2 + 4\varepsilon) + \varepsilon(g^2 + 3\varepsilon))$. -/
theorem swiftHohenbergPotential_wellMinus {ε g : ℝ} (hε : 0 < ε) :
    swiftHohenbergPotential ε g (swiftHohenbergWellMinus ε g) =
      -(1 / 12 : ℝ) * (g * swiftHohenbergWellMinus ε g * (g ^ 2 + 4 * ε) +
        ε * (g ^ 2 + 3 * ε)) := by
  rw [swiftHohenbergPotential_apply]
  linear_combination ((1 / 4 : ℝ) * (swiftHohenbergWellMinus ε g) ^ 2 -
    (1 / 12 : ℝ) * g * swiftHohenbergWellMinus ε g -
    (1 / 12 : ℝ) * g ^ 2 - (1 / 4 : ℝ) * ε) * (sq_swiftHohenbergWell hε g).2

/-- Identification of `swiftHohenbergLowerBound ε g` with $\min(\Phi(u_+), \Phi(u_-))$ for
$\varepsilon > 0$. -/
theorem swiftHohenbergLowerBound_eq_min {ε g : ℝ} (hε : 0 < ε) :
    swiftHohenbergLowerBound ε g =
      min (swiftHohenbergPotential ε g (swiftHohenbergWellPlus ε g))
          (swiftHohenbergPotential ε g (swiftHohenbergWellMinus ε g)) := by
  rw [swiftHohenbergLowerBound_def, swiftHohenbergPotential_wellPlus hε,
    swiftHohenbergPotential_wellMinus hε]

/-- For $g \ge 0$ and $\varepsilon > 0$, the positive well $u_+$ achieves the deeper minimum:
$\mathrm{swiftHohenbergLowerBound}\;\varepsilon\;g = \Phi(u_+)$. -/
theorem swiftHohenbergLowerBound_eq_wellPlus {ε g : ℝ} (hε : 0 < ε) (hg : 0 ≤ g) :
    swiftHohenbergLowerBound ε g =
      swiftHohenbergPotential ε g (swiftHohenbergWellPlus ε g) := by
  rw [swiftHohenbergLowerBound_eq_min hε, min_eq_left_iff,
    swiftHohenbergPotential_wellPlus hε, swiftHohenbergPotential_wellMinus hε]
  have hlt := swiftHohenbergWellMinus_lt_zero_and_pos (g := g) hε
  have hdiff : g * swiftHohenbergWellMinus ε g * (g ^ 2 + 4 * ε) ≤
      g * swiftHohenbergWellPlus ε g * (g ^ 2 + 4 * ε) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hg) (by positivity)
  linarith

/-- **Global sharp lower bound for the Swift--Hohenberg potential.** For all $\varepsilon > 0$,
$g \ge 0$, and $u \in \mathbb{R}$,
$\Phi(u) \ge \min(\Phi(u_+), \Phi(u_-)) = \mathrm{swiftHohenbergLowerBound}\;\varepsilon\;g$. -/
theorem swiftHohenbergLowerBound_le {ε g : ℝ} (hε : 0 < ε) (hg : 0 ≤ g) (u : ℝ) :
    swiftHohenbergLowerBound ε g ≤ swiftHohenbergPotential ε g u := by
  rw [swiftHohenbergLowerBound_eq_wellPlus hε hg]
  set v := swiftHohenbergWellPlus ε g
  have h_sos : swiftHohenbergPotential ε g u - swiftHohenbergPotential ε g v =
      (1 / 4 : ℝ) * (u - v) ^ 2 *
        ((u + v - 2 * g / 3) ^ 2 + (2 / 9 : ℝ) * g * (3 * v - 2 * g)) := by
    rw [swiftHohenbergPotential_apply, swiftHohenbergPotential_apply]
    linear_combination ((1 / 2 : ℝ) * (u ^ 2 - v ^ 2)) * (sq_swiftHohenbergWell hε g).1
  have h3v : 0 ≤ 3 * v - 2 * g := by
    have hg_le : g ≤ Real.sqrt (g ^ 2 + 4 * ε) :=
      (le_abs_self g).trans (Real.sqrt_sq_eq_abs g ▸ Real.sqrt_le_sqrt (by linarith))
    have hv_ge : g ≤ v := by change g ≤ (g + Real.sqrt (g ^ 2 + 4 * ε)) / 2; linarith
    linarith
  have hnonneg : 0 ≤ swiftHohenbergPotential ε g u - swiftHohenbergPotential ε g v := by
    rw [h_sos]; positivity
  linarith

/-- Nonnegativity $\Phi(u) + C_0 \ge 0$ for all $u \in \mathbb{R}$ whenever
$C_0 \ge -\mathrm{swiftHohenbergLowerBound}\;\varepsilon\;g$. -/
theorem swiftHohenbergPotential_add_nonneg {ε g C₀ : ℝ} (hε : 0 < ε) (hg : 0 ≤ g)
    (hC₀ : -swiftHohenbergLowerBound ε g ≤ C₀) (u : ℝ) :
    0 ≤ swiftHohenbergPotential ε g u + C₀ := by
  linarith [swiftHohenbergLowerBound_le hε hg u]

/-- Strict positivity $\Phi(u) + C_0 > 0$ for all $u \in \mathbb{R}$ whenever
$C_0 > -\mathrm{swiftHohenbergLowerBound}\;\varepsilon\;g$, ensuring well-definedness of the IEQ
auxiliary factor $H(w) = \Phi'(w) / \sqrt{\Phi(w) + C_0}$. -/
theorem swiftHohenbergPotential_add_pos {ε g C₀ : ℝ} (hε : 0 < ε) (hg : 0 ≤ g)
    (hC₀ : -swiftHohenbergLowerBound ε g < C₀) (u : ℝ) :
    0 < swiftHohenbergPotential ε g u + C₀ := by
  linarith [swiftHohenbergLowerBound_le hε hg u]

/-- Verification that for all numerical Swift--Hohenberg benchmark parameter regimes — namely
$(\varepsilon, g) \in \{(0.025, 0), (0.3, 0), (0.1, 1.0)\}$ — the negated minimum
$b = -\mathrm{swiftHohenbergLowerBound}\;\varepsilon\;g$ satisfies $b < 1 < 10^3$, so $C_0 = 10^3$
strictly satisfies $\Phi(u) + C_0 > 0$ globally. -/
theorem swiftHohenberg_benchmark_params_bound :
    -swiftHohenbergLowerBound (0.025 : ℝ) 0 < 1 ∧
      -swiftHohenbergLowerBound (0.3 : ℝ) 0 < 1 ∧
      -swiftHohenbergLowerBound (0.1 : ℝ) (1.0 : ℝ) < 1 ∧ (1 : ℝ) < 10 ^ 3 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [swiftHohenbergLowerBound_eq_wellPlus (by norm_num) (by norm_num),
      swiftHohenbergPotential_wellPlus (by norm_num)]; norm_num
  · rw [swiftHohenbergLowerBound_eq_wellPlus (by norm_num) (by norm_num),
      swiftHohenbergPotential_wellPlus (by norm_num)]; norm_num
  · rw [swiftHohenbergLowerBound_eq_wellPlus (by norm_num) (by norm_num),
      swiftHohenbergPotential_wellPlus (by norm_num), swiftHohenbergWellPlus_def]
    have hsqrt : Real.sqrt ((1.0 : ℝ) ^ 2 + 4 * 0.1) < 2 :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm ▸
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-! ### 5. Experimental Order of Convergence and 2D Benchmark Exact Solutions -/

/-- Spatial experimental order of convergence $\mathrm{EOC} = \log_2(e_h / e_{h/2})$. -/
def spatialEOC (e_h e_half : ℝ) : ℝ := Real.logb 2 (e_h / e_half)

/-- Explicit definition of `spatialEOC`. -/
theorem spatialEOC_def (e_h e_half : ℝ) : spatialEOC e_h e_half = Real.logb 2 (e_h / e_half) := rfl

/-- Temporal experimental order of convergence $\mathrm{EOC} = \log_2(e_n / e_{2n})$. -/
def temporalEOC (e_n e_two_n : ℝ) : ℝ := Real.logb 2 (e_n / e_two_n)

/-- Explicit definition of `temporalEOC`. -/
theorem temporalEOC_def (e_n e_two_n : ℝ) :
    temporalEOC e_n e_two_n = Real.logb 2 (e_n / e_two_n) := rfl

/-- Exact recovery of spatial convergence rate $p$: if $e_{h/2} > 0$ and $e_h = 2^p e_{h/2}$, then
`spatialEOC e_h e_half = p`. -/
theorem spatialEOC_eq_of_rpow {e_h e_half p : ℝ} (he : 0 < e_half)
    (hrel : e_h = (2 : ℝ) ^ p * e_half) : spatialEOC e_h e_half = p := by
  rw [spatialEOC_def, hrel, mul_div_cancel_right₀ _ he.ne',
    Real.logb_rpow zero_lt_two (by norm_num)]

/-- Exact recovery of temporal convergence rate $p$: if $e_{2n} > 0$ and $e_n = 2^p e_{2n}$, then
`temporalEOC e_n e_two_n = p`. -/
theorem temporalEOC_eq_of_rpow {e_n e_two_n p : ℝ} (he : 0 < e_two_n)
    (hrel : e_n = (2 : ℝ) ^ p * e_two_n) : temporalEOC e_n e_two_n = p := by
  rw [temporalEOC_def, hrel, mul_div_cancel_right₀ _ he.ne',
    Real.logb_rpow zero_lt_two (by norm_num)]

/-- Two-dimensional separable sine eigenmode $\psi_k(x, y) = \sin(k x)\sin(k y)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
private def sinMode2D (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (k * x 0) * Real.sin (k * x 1)

/-- Smoothness of the 2D separable sine eigenmode $\sin(k x_0)\sin(k x_1)$. -/
private lemma contDiff_sinMode2D (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (sinMode2D k) := by
  unfold sinMode2D
  have hc0 : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  fun_prop

/-- Eigenfunction identity $\Delta(\sin(k x_0)\sin(k x_1)) = -2 k^2 \sin(k x_0)\sin(k x_1)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
private lemma euclidLaplacian_sinMode2D (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    euclidLaplacian (sinMode2D k) x = -(2 * k ^ 2) * sinMode2D k x := by
  rw [euclidLaplacian_eq_sum_iteratedDeriv_two (contDiff_sinMode2D k) x, Fin.sum_univ_two]
  have h1d : ∀ (a c : ℝ), iteratedDeriv 2 (fun t : ℝ ↦ c * Real.sin (k * (a + t))) 0 =
      -k ^ 2 * (c * Real.sin (k * a)) := fun a c ↦ by
    have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ c * Real.sin (k * (a + s)))
        (c * k * Real.cos (k * (a + t))) t := fun t ↦ by
      have hin : HasDerivAt (fun s : ℝ ↦ k * (a + s)) k t := by
        simpa using ((hasDerivAt_id t).const_add a).const_mul k
      convert hin.sin.const_mul c using 1; ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ c * k * Real.cos (k * (a + t)))
        (-k ^ 2 * (c * Real.sin (k * a))) 0 := by
      have hin : HasDerivAt (fun s : ℝ ↦ k * (a + s)) k 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add a).const_mul k
      convert hin.cos.const_mul (c * k) using 1; simp only [add_zero]; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun t ↦ (hd1 t).deriv, hd2.deriv]
  have he0 : (fun t : ℝ ↦ sinMode2D k (x + t • EuclideanSpace.single 0 1)) =
      fun t ↦ Real.sin (k * x 1) * Real.sin (k * (x 0 + t)) := by ext t; simp [sinMode2D, mul_comm]
  have he1 : (fun t : ℝ ↦ sinMode2D k (x + t • EuclideanSpace.single 1 1)) =
      fun t ↦ Real.sin (k * x 0) * Real.sin (k * (x 1 + t)) := by ext t; simp [sinMode2D]
  rw [he0, he1, h1d (x 0) (Real.sin (k * x 1)), h1d (x 1) (Real.sin (k * x 0))]
  simp only [sinMode2D]; ring

/-- Periodicity of `c • sinMode2D k` on $[-L, L]^2$ when $k L = \pi$. -/
private lemma isBoxPeriodic_smul_sinMode2D {k L : ℝ} (hkL : k * L = π) (c : ℝ) :
    IsBoxPeriodic !₂[-L, -L] !₂[L, L] (c • sinMode2D k) := by
  intro i x
  fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul, sinMode2D, Fin.zero_eta, Fin.isValue]
    have h0 : k * (x + (!₂[L, L] 0 - !₂[-L, -L] 0) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = k * x 0 + 2 * π := by
      simp; linear_combination 2 * hkL
    have h1 : (x + (!₂[L, L] 0 - !₂[-L, -L] 0) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = x 1 := by simp
    rw [h0, h1, Real.sin_add_two_pi]
  · simp only [Pi.smul_apply, smul_eq_mul, sinMode2D, Fin.mk_one, Fin.isValue]
    have h0 : (x + (!₂[L, L] 1 - !₂[-L, -L] 1) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = x 0 := by simp
    have h1 : k * (x + (!₂[L, L] 1 - !₂[-L, -L] 1) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = k * x 1 + 2 * π := by
      simp; linear_combination 2 * hkL
    rw [h0, h1, Real.sin_add_two_pi]

/-- Forced Swift--Hohenberg PDE verification for a damped separable 2D sine mode
$u(t, x) = \mathrm{e}^{-\alpha t}\sin(k x_0)\sin(k x_1)$ whenever $\alpha = (1 - 2 k^2)^2$. -/
private lemma damped_sinMode2D_pde {α k : ℝ} (hα : α = (1 - 2 * k ^ 2) ^ 2) (ε g t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let u := fun s y ↦ Real.exp (-α * s) * sinMode2D k y
    HasDerivAt (fun s ↦ u s x)
      (-euclidLaplacian (euclidLaplacian (u t)) x - 2 * euclidLaplacian (u t) x +
        (ε - 1) * u t x + g * (u t x) ^ 2 - (u t x) ^ 3 +
        (-ε * u t x - g * (u t x) ^ 2 + (u t x) ^ 3)) t := by
  intro u
  have heq : u t = Real.exp (-α * t) • sinMode2D k := rfl
  have hΔ1 : euclidLaplacian (u t) = (-(2 * k ^ 2) * Real.exp (-α * t)) • sinMode2D k := by
    ext y; rw [heq, euclidLaplacian_smul _ (contDiff_sinMode2D k) y, euclidLaplacian_sinMode2D k y]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hΔ2 : euclidLaplacian (euclidLaplacian (u t)) x = 4 * k ^ 4 * u t x := by
    rw [hΔ1, euclidLaplacian_smul _ (contDiff_sinMode2D k) x, euclidLaplacian_sinMode2D k x]
    simp only [u, sinMode2D]; ring
  have hΔ1_x : euclidLaplacian (u t) x = -(2 * k ^ 2) * u t x := by
    rw [hΔ1]; simp only [Pi.smul_apply, smul_eq_mul, u, sinMode2D]; ring
  have hd_t : HasDerivAt (fun s ↦ u s x) (-α * u t x) t := by
    have hin : HasDerivAt (fun s : ℝ ↦ -α * s) (-α * 1) t := (hasDerivAt_id' t).const_mul (-α)
    convert hin.exp.mul_const (sinMode2D k x) using 1; simp only [u]; ring
  refine hd_t.congr_deriv ?_
  rw [hΔ2, hΔ1_x, hα]; ring

/-- Initial datum $u_0(x, y) = \sin(x/2)\sin(y/2)$ for the spatial accuracy test. -/
def example41Init (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.sin (x 0 / 2) * Real.sin (x 1 / 2)

/-- Explicit definition of `example41Init`. -/
theorem example41Init_def (x : EuclideanSpace ℝ (Fin 2)) :
    example41Init x = Real.sin (x 0 / 2) * Real.sin (x 1 / 2) := rfl

/-- Exact benchmark solution $u(t, x, y) = \mathrm{e}^{-t/4}\sin(x/2)\sin(y/2)$ for the spatial
accuracy test on $[-2\pi, 2\pi]^2$. -/
def example41ExactSol (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-t / 4) * Real.sin (x 0 / 2) * Real.sin (x 1 / 2)

/-- Explicit definition of `example41ExactSol`. -/
theorem example41ExactSol_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example41ExactSol t x = Real.exp (-t / 4) * Real.sin (x 0 / 2) * Real.sin (x 1 / 2) := rfl

/-- Source term $f(t, x, y) = -\varepsilon v - g v^2 + v^3$ with $v = \mathrm{example41ExactSol}$
for the spatial accuracy test. -/
def example41Source (ε g t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -ε * example41ExactSol t x - g * (example41ExactSol t x) ^ 2 + (example41ExactSol t x) ^ 3

/-- Explicit definition of `example41Source`. -/
theorem example41Source_def (ε g t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example41Source ε g t x = -ε * example41ExactSol t x - g * (example41ExactSol t x) ^ 2 +
      (example41ExactSol t x) ^ 3 := rfl

/-- Joint $C^\infty$ smoothness of `example41ExactSol`. -/
theorem contDiff_example41ExactSol :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry example41ExactSol) := by
  have heq : Function.uncurry example41ExactSol =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-p.1 / 4) * sinMode2D (1 / 2) p.2 := by
    ext ⟨t, x⟩; simp [example41ExactSol, sinMode2D, div_eq_inv_mul, mul_assoc]
  exact heq ▸ (Real.contDiff_exp.comp (contDiff_fst.neg.div_const 4)).mul
    ((contDiff_sinMode2D (1 / 2)).comp contDiff_snd)

/-- Initial condition satisfaction `example41ExactSol 0 = example41Init`. -/
@[simp]
theorem example41ExactSol_zero (x : EuclideanSpace ℝ (Fin 2)) :
    example41ExactSol 0 x = example41Init x := by simp [example41ExactSol, example41Init]

/-- Periodicity of `example41ExactSol t` on $[-2\pi, 2\pi]^2$ (period $4\pi$ in each coordinate). -/
theorem isBoxPeriodic_example41ExactSol (t : ℝ) :
    IsBoxPeriodic !₂[-2 * π, -2 * π] !₂[2 * π, 2 * π] (example41ExactSol t) := by
  have heq : example41ExactSol t = Real.exp (-t / 4) • sinMode2D (1 / 2) := by
    ext y; simp [example41ExactSol, sinMode2D, div_eq_inv_mul, mul_assoc]
  have hL : !₂[-(2 * π), -(2 * π)] = !₂[-2 * π, -2 * π] := by ext i; fin_cases i <;> simp
  rw [heq, ← hL]
  exact isBoxPeriodic_smul_sinMode2D (by ring) _

/-- Exact PDE verification for `example41ExactSol`: for all $(t, x) \in \mathbb{R} \times
\mathbb{R}^2$, $\partial_t u = -\Delta^2 u - 2\Delta u + (\varepsilon - 1)u + g u^2 - u^3 + f$. -/
theorem example41ExactSol_pde (ε g t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ example41ExactSol s x)
      (-euclidLaplacian (euclidLaplacian (example41ExactSol t)) x -
        2 * euclidLaplacian (example41ExactSol t) x +
        (ε - 1) * example41ExactSol t x + g * (example41ExactSol t x) ^ 2 -
        (example41ExactSol t x) ^ 3 + example41Source ε g t x) t := by
  have heq : example41ExactSol = fun s y ↦ Real.exp (-(1 / 4 : ℝ) * s) * sinMode2D (1 / 2) y := by
    ext s y; simp only [example41ExactSol, sinMode2D]; ring_nf
  simpa only [heq, example41Source_def] using
    damped_sinMode2D_pde (α := 1 / 4) (k := 1 / 2) (by norm_num) ε g t x

/-- Initial datum $u_0(x, y) = \sin(x/4)\sin(y/4)$ for the temporal accuracy test. -/
def example42Init (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.sin (x 0 / 4) * Real.sin (x 1 / 4)

/-- Explicit definition of `example42Init`. -/
theorem example42Init_def (x : EuclideanSpace ℝ (Fin 2)) :
    example42Init x = Real.sin (x 0 / 4) * Real.sin (x 1 / 4) := rfl

/-- Exact benchmark solution $u(t, x, y) = \mathrm{e}^{-49 t / 64}\sin(x/4)\sin(y/4)$ for the
temporal accuracy test on $[-4\pi, 4\pi]^2$. -/
def example42ExactSol (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-49 * t / 64) * Real.sin (x 0 / 4) * Real.sin (x 1 / 4)

/-- Explicit definition of `example42ExactSol`. -/
theorem example42ExactSol_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example42ExactSol t x = Real.exp (-49 * t / 64) * Real.sin (x 0 / 4) * Real.sin (x 1 / 4) := rfl

/-- Source term $f(t, x, y) = -\varepsilon v - g v^2 + v^3$ with $v = \mathrm{example42ExactSol}$
for the temporal accuracy test. -/
def example42Source (ε g t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -ε * example42ExactSol t x - g * (example42ExactSol t x) ^ 2 + (example42ExactSol t x) ^ 3

/-- Explicit definition of `example42Source`. -/
theorem example42Source_def (ε g t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example42Source ε g t x = -ε * example42ExactSol t x - g * (example42ExactSol t x) ^ 2 +
      (example42ExactSol t x) ^ 3 := rfl

/-- Joint $C^\infty$ smoothness of `example42ExactSol`. -/
theorem contDiff_example42ExactSol :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry example42ExactSol) := by
  have heq : Function.uncurry example42ExactSol =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-49 * p.1 / 64) * sinMode2D (1 / 4) p.2 := by
    ext ⟨t, x⟩; simp [example42ExactSol, sinMode2D, div_eq_inv_mul, mul_assoc]
  exact heq ▸ (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_fst).div_const 64)).mul
    ((contDiff_sinMode2D (1 / 4)).comp contDiff_snd)

/-- Initial condition satisfaction `example42ExactSol 0 = example42Init`. -/
@[simp]
theorem example42ExactSol_zero (x : EuclideanSpace ℝ (Fin 2)) :
    example42ExactSol 0 x = example42Init x := by simp [example42ExactSol, example42Init]

/-- Periodicity of `example42ExactSol t` on $[-4\pi, 4\pi]^2$ (period $8\pi$ in each coordinate). -/
theorem isBoxPeriodic_example42ExactSol (t : ℝ) :
    IsBoxPeriodic !₂[-4 * π, -4 * π] !₂[4 * π, 4 * π] (example42ExactSol t) := by
  have heq : example42ExactSol t = Real.exp (-49 * t / 64) • sinMode2D (1 / 4) := by
    ext y; simp [example42ExactSol, sinMode2D, div_eq_inv_mul, mul_assoc]
  have hL : !₂[-(4 * π), -(4 * π)] = !₂[-4 * π, -4 * π] := by ext i; fin_cases i <;> simp
  rw [heq, ← hL]
  exact isBoxPeriodic_smul_sinMode2D (by ring) _

/-- Exact PDE verification for `example42ExactSol`: for all $(t, x) \in \mathbb{R} \times
\mathbb{R}^2$, $\partial_t u = -\Delta^2 u - 2\Delta u + (\varepsilon - 1)u + g u^2 - u^3 + f$. -/
theorem example42ExactSol_pde (ε g t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ example42ExactSol s x)
      (-euclidLaplacian (euclidLaplacian (example42ExactSol t)) x -
        2 * euclidLaplacian (example42ExactSol t) x +
        (ε - 1) * example42ExactSol t x + g * (example42ExactSol t x) ^ 2 -
        (example42ExactSol t x) ^ 3 + example42Source ε g t x) t := by
  have heq : example42ExactSol = fun s y ↦
      Real.exp (-(49 / 64 : ℝ) * s) * sinMode2D (1 / 4) y := by
    ext s y; simp only [example42ExactSol, sinMode2D]; ring_nf
  simpa only [heq, example42Source_def] using
    damped_sinMode2D_pde (α := 49 / 64) (k := 1 / 4) (by norm_num) ε g t x

end Papers.arxiv_2101_00152

end
