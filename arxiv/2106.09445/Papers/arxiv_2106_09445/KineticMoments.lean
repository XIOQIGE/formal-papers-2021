module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Tianbai Xiao, Martin
   Frank, Cory D. Hauck, "A structure-preserving surrogate model for the closure of the moment
   system of the Boltzmann equation using convex deep neural networks", arXiv:2106.09445 (v1),
   https://arxiv.org/abs/2106.09445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LegendreDuality
public import PaperLib.Analysis.Convex.LegendreHessian
public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Kinetic Equations, Boltzmann Entropy Closures, and Minimal-Entropy ($M_N$) Structure

This module formalizes under standard Lean axioms the foundational kinetic-theory and minimal-
entropy ($M_N$) moment-closure results of Section 2 and the Maxwell–Boltzmann entropy Legendre
pair of `main.tex` (`arXiv:2106.09445v1`).

## Main declarations

* **Velocity averaging & Boltzmann operators**:
  `Papers.arxiv_2106_09445.velAvg`, `Papers.arxiv_2106_09445.linearBoltzmannOp`,
  `Papers.arxiv_2106_09445.binaryBoltzmannOp`,
  `Papers.arxiv_2106_09445.binaryBoltzmannOp_gaussianMaxwellian`,
  `Papers.arxiv_2106_09445.IsBoltzmannSol`,
  `Papers.arxiv_2106_09445.HasInvariantRange`.
* **Collision invariants, conservation, dissipation & H-theorem**:
  `Papers.arxiv_2106_09445.IsCollisionInvariant`,
  `Papers.arxiv_2106_09445.const_one_isCollisionInvariant_linearBoltzmannOp`,
  `Papers.arxiv_2106_09445.local_conservation_of_isBoltzmannSol`,
  `Papers.arxiv_2106_09445.velAvg_mul_linearBoltzmannOp_eq`,
  `Papers.arxiv_2106_09445.velAvg_mul_linearBoltzmannOp_nonpos`,
  `Papers.arxiv_2106_09445.linearBoltzmannOp_hTheorem`,
  `Papers.arxiv_2106_09445.local_entropy_dissipation_of_isBoltzmannSol`.
* **Maxwell–Boltzmann entropy Legendre pair**:
  `Papers.arxiv_2106_09445.mbEntropy`, `Papers.arxiv_2106_09445.mbEntropyDeriv`,
  `Papers.arxiv_2106_09445.mbDual`, `Papers.arxiv_2106_09445.mbDualDeriv`,
  `Papers.arxiv_2106_09445.strictConvexOn_mbEntropy`,
  `Papers.arxiv_2106_09445.mb_fenchel_young`,
  `Papers.arxiv_2106_09445.mb_fenchel_young_eq_iff`,
  `Papers.arxiv_2106_09445.fenchelConjugate_mbDual_eq`,
  `Papers.arxiv_2106_09445.fenchelConjugate_mbEntropy_eq`.
* **Moment system & realizable cones**:
  `Papers.arxiv_2106_09445.MomentSpace`, `Papers.arxiv_2106_09445.momentVec`,
  `Papers.arxiv_2106_09445.realizableSet`, `Papers.arxiv_2106_09445.mbRealizableSet`,
  `Papers.arxiv_2106_09445.mbRealizableSet_subset_realizableSet`,
  `Papers.arxiv_2106_09445.convex_mbRealizableSet`,
  `Papers.arxiv_2106_09445.smul_mem_mbRealizableSet`.

## Source correspondence

Read against `main.tex` (`arXiv:2106.09445v1`):
* `\label{sec_kinEq}` (lines 133–240): Section 2 kinetic theory and moment system.
* `\label{eq_boltzmann}` (line 138): `IsBoltzmannSol`; linear collision operator (line 143):
  `linearBoltzmannOp`; `\label{eq_coll}` (line 149): `binaryBoltzmannOp`; velocity integral
  bracket (line 156): `velAvg`; invariant range (line 162): `HasInvariantRange`.
* `\label{eq_collision_invariant}` (line 165): `IsCollisionInvariant`; local conservation
  (line 169): `local_conservation_of_isBoltzmannSol`; kinetic entropy dissipation (lines 173,
  177): `velAvg_mul_linearBoltzmannOp_eq`, `velAvg_mul_linearBoltzmannOp_nonpos`,
  `local_entropy_dissipation_of_isBoltzmannSol`; kinetic H-theorem (line 179):
  `linearBoltzmannOp_hTheorem`.
* `\label{eq_momentDef}` & `\label{eq_momentRT}` (lines 229–240, 249): `MomentSpace`,
  `momentVec`, `realizableSet`, `mbRealizableSet`, `convex_mbRealizableSet`,
  `smul_mem_mbRealizableSet`.
* Maxwell–Boltzmann kinetic entropy Legendre pair (lines 363–368): `mbEntropy`,
  `mbEntropyDeriv`, `mbDual`, `mbDualDeriv`, Fenchel–Young inequalities, and exact conjugates.

## Formalization Notes

None (the Section 2 moment-system erratum at `\label{eq_momentRT_lhS}` is documented in
`Papers.arxiv_2106_09445.MinimalEntropy`).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_09445

/-! ### 1. Velocity averaging, Boltzmann collision operators, and transport solutions -/

section VelocityAveraging

variable {V : Type*} [MeasurableSpace V]

/-- Velocity-space average $\langle g \rangle = \int_M g(v)\,d\mu(v)$. -/
def velAvg (μ : Measure V) (M : Set V) (g : V → ℝ) : ℝ := ∫ v in M, g v ∂μ
theorem velAvg_def (μ : Measure V) (M : Set V) (g : V → ℝ) :
    velAvg μ M g = ∫ v in M, g v ∂μ := rfl
@[grind =] theorem velAvg_apply (μ : Measure V) (M : Set V) (g : V → ℝ) :
    velAvg μ M g = ∫ v in M, g v ∂μ := rfl
@[simp] theorem velAvg_zero (μ : Measure V) (M : Set V) : velAvg μ M (0 : V → ℝ) = 0 := by
  simp [velAvg_def]
@[simp] theorem velAvg_empty (μ : Measure V) (g : V → ℝ) : velAvg μ ∅ g = 0 := by
  simp [velAvg_def]
@[simp] theorem velAvg_zero_measure (M : Set V) (g : V → ℝ) :
    velAvg (0 : Measure V) M g = 0 := by simp [velAvg_def]
@[simp] theorem velAvg_const (μ : Measure V) (M : Set V) (c : ℝ) :
    velAvg μ M (fun _ ↦ c) = μ.real M * c := by simp [velAvg_def]
/-- Scalar homogeneity of `velAvg`. -/
theorem velAvg_const_mul (μ : Measure V) (M : Set V) (c : ℝ) (g : V → ℝ) :
    velAvg μ M (fun v ↦ c * g v) = c * velAvg μ M g := by
  simpa only [velAvg_def] using integral_const_mul c g

/-- Negation linearity of `velAvg`. -/
theorem velAvg_neg (μ : Measure V) (M : Set V) (g : V → ℝ) :
    velAvg μ M (fun v ↦ -g v) = -velAvg μ M g := by simpa only [velAvg_def] using integral_neg g

/-- Additivity of `velAvg` for integrable functions on `M`. -/
theorem velAvg_add {μ : Measure V} {M : Set V} {g₁ g₂ : V → ℝ}
    (h₁ : IntegrableOn g₁ M μ) (h₂ : IntegrableOn g₂ M μ) :
    velAvg μ M (fun v ↦ g₁ v + g₂ v) = velAvg μ M g₁ + velAvg μ M g₂ := by
  simpa only [velAvg_def] using integral_add h₁ h₂

/-- Subtraction linearity of `velAvg` for integrable functions on `M`. -/
theorem velAvg_sub {μ : Measure V} {M : Set V} {g₁ g₂ : V → ℝ}
    (h₁ : IntegrableOn g₁ M μ) (h₂ : IntegrableOn g₂ M μ) :
    velAvg μ M (fun v ↦ g₁ v - g₂ v) = velAvg μ M g₁ - velAvg μ M g₂ := by
  simpa only [velAvg_def] using integral_sub h₁ h₂

/-- Nonnegativity of `velAvg` on measurable `M` for functions nonnegative on `M`. -/
theorem velAvg_nonneg {μ : Measure V} {M : Set V} (hM : MeasurableSet M) {g : V → ℝ}
    (hg : ∀ v ∈ M, 0 ≤ g v) : 0 ≤ velAvg μ M g := setIntegral_nonneg hM hg

/-- Nonnegativity of `velAvg` for globally nonnegative functions. -/
theorem velAvg_nonneg_of_forall (μ : Measure V) (M : Set V) {g : V → ℝ}
    (hg : ∀ v, 0 ≤ g v) : 0 ≤ velAvg μ M g := integral_nonneg hg

/-- Monotonicity of `velAvg` on measurable `M`. -/
theorem velAvg_mono {μ : Measure V} {M : Set V} (hM : MeasurableSet M) {g₁ g₂ : V → ℝ}
    (h₁ : IntegrableOn g₁ M μ) (h₂ : IntegrableOn g₂ M μ) (hle : ∀ v ∈ M, g₁ v ≤ g₂ v) :
    velAvg μ M g₁ ≤ velAvg μ M g₂ := setIntegral_mono_on h₁ h₂ hM hle

end VelocityAveraging

section CollisionOperators

variable {V : Type*} [MeasurableSpace V]

/-- Linear Boltzmann collision operator
$Q_{\mathrm{lin}}(f)(v) = \int_M B(v_*, v)\,[f(v_*) - f(v)]\,d\mu(v_*)$. -/
def linearBoltzmannOp (μ : Measure V) (M : Set V) (B : V → V → ℝ) (f : V → ℝ) (v : V) : ℝ :=
  ∫ vStar in M, B vStar v * (f vStar - f v) ∂μ
theorem linearBoltzmannOp_def (μ : Measure V) (M : Set V) (B : V → V → ℝ) (f : V → ℝ) :
    linearBoltzmannOp μ M B f = fun v ↦ ∫ vStar in M, B vStar v * (f vStar - f v) ∂μ := rfl
@[grind =] theorem linearBoltzmannOp_apply (μ : Measure V) (M : Set V) (B : V → V → ℝ)
    (f : V → ℝ) (v : V) :
    linearBoltzmannOp μ M B f v = ∫ vStar in M, B vStar v * (f vStar - f v) ∂μ := rfl
@[simp] theorem linearBoltzmannOp_zero (μ : Measure V) (M : Set V) (B : V → V → ℝ) (v : V) :
    linearBoltzmannOp μ M B 0 v = 0 := by simp [linearBoltzmannOp_apply]
@[simp] theorem linearBoltzmannOp_const (μ : Measure V) (M : Set V) (B : V → V → ℝ)
    (c : ℝ) (v : V) : linearBoltzmannOp μ M B (fun _ ↦ c) v = 0 := by
  simp [linearBoltzmannOp_apply]
@[simp] theorem linearBoltzmannOp_empty (μ : Measure V) (B : V → V → ℝ) (f : V → ℝ) (v : V) :
    linearBoltzmannOp μ ∅ B f v = 0 := by simp [linearBoltzmannOp_apply]
@[simp] theorem linearBoltzmannOp_zero_kernel (μ : Measure V) (M : Set V) (f : V → ℝ) (v : V) :
    linearBoltzmannOp μ M (fun _ _ ↦ 0) f v = 0 := by simp [linearBoltzmannOp_apply]
/-- Scalar homogeneity of `linearBoltzmannOp`. -/
theorem linearBoltzmannOp_smul (μ : Measure V) (M : Set V) (B : V → V → ℝ)
    (c : ℝ) (f : V → ℝ) :
    linearBoltzmannOp μ M B (fun w ↦ c * f w) =
      fun w ↦ c * linearBoltzmannOp μ M B f w := by
  ext w; simp only [linearBoltzmannOp_apply]
  have heq : (fun vStar ↦ B vStar w * (c * f vStar - c * f w)) =
      fun vStar ↦ c * (B vStar w * (f vStar - f w)) := by ext vStar; ring
  rw [heq, integral_const_mul]

open PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-- Nonlinear two-body Boltzmann collision operator on $\mathbb{R}^3$ (`VelSpace3`)
in the $\sigma$-representation over `Metric.sphere (0 : VelSpace3) 1`. -/
def binaryBoltzmannOp (B : ℝ → ℝ → ℝ) (f : VelSpace3 → ℝ)
    (v : VelSpace3) : ℝ :=
  ∫ vStar : VelSpace3,
    ∫ σ : Metric.sphere (0 : VelSpace3) 1,
      B ⟪relVelDir v vStar, (σ : VelSpace3)⟫_ℝ
        ‖v - vStar‖ *
        (f (sigmaPostVel v vStar (σ : VelSpace3)) *
          f (sigmaPostVelStar v vStar (σ : VelSpace3)) -
          f v * f vStar)
      ∂(volume : Measure VelSpace3).toSphere
theorem binaryBoltzmannOp_def (B : ℝ → ℝ → ℝ) (f : VelSpace3 → ℝ) :
    binaryBoltzmannOp B f = fun v ↦
      ∫ vStar : VelSpace3,
        ∫ σ : Metric.sphere (0 : VelSpace3) 1,
          B ⟪relVelDir v vStar, (σ : VelSpace3)⟫_ℝ
            ‖v - vStar‖ *
            (f (sigmaPostVel v vStar (σ : VelSpace3)) *
              f (sigmaPostVelStar v vStar (σ : VelSpace3)) -
              f v * f vStar)
          ∂(volume : Measure VelSpace3).toSphere := rfl
@[grind =] theorem binaryBoltzmannOp_apply (B : ℝ → ℝ → ℝ) (f : VelSpace3 → ℝ)
    (v : VelSpace3) :
    binaryBoltzmannOp B f v =
      ∫ vStar : VelSpace3,
        ∫ σ : Metric.sphere (0 : VelSpace3) 1,
          B ⟪relVelDir v vStar, (σ : VelSpace3)⟫_ℝ
            ‖v - vStar‖ *
            (f (sigmaPostVel v vStar (σ : VelSpace3)) *
              f (sigmaPostVelStar v vStar (σ : VelSpace3)) -
              f v * f vStar)
          ∂(volume : Measure VelSpace3).toSphere := rfl
@[simp] theorem binaryBoltzmannOp_zero (B : ℝ → ℝ → ℝ) (v : VelSpace3) :
    binaryBoltzmannOp B 0 v = 0 := by simp [binaryBoltzmannOp_apply]
@[simp] theorem binaryBoltzmannOp_const (B : ℝ → ℝ → ℝ) (c : ℝ) (v : VelSpace3) :
    binaryBoltzmannOp B (fun _ ↦ c) v = 0 := by simp [binaryBoltzmannOp_apply]
@[simp] theorem binaryBoltzmannOp_zero_kernel (f : VelSpace3 → ℝ)
    (v : VelSpace3) :
    binaryBoltzmannOp (fun _ _ ↦ 0) f v = 0 := by simp [binaryBoltzmannOp_apply]

/-- The Gaussian Maxwellian $M(v) = \exp(-\|v\|^2)$ is a collision equilibrium of
`binaryBoltzmannOp` for every collision kernel `B`. -/
theorem binaryBoltzmannOp_gaussianMaxwellian (B : ℝ → ℝ → ℝ)
    (v : VelSpace3) :
    binaryBoltzmannOp B gaussianMaxwellian v = 0 := by
  rw [binaryBoltzmannOp_apply]
  have hzero : ∀ (vStar : VelSpace3)
      (σ : Metric.sphere (0 : VelSpace3) 1),
      gaussianMaxwellian
          (sigmaPostVel v vStar (σ : VelSpace3)) *
        gaussianMaxwellian
          (sigmaPostVelStar v vStar (σ : VelSpace3)) -
        gaussianMaxwellian v * gaussianMaxwellian vStar =
        0 := by
    intro vStar σ
    have hσ : ‖(σ : VelSpace3)‖ = 1 := by simp
    simp only [gaussianMaxwellian_def, ← Real.exp_add]
    have hE := norm_sigmaPostVel_sq_add_sq_unit v vStar hσ
    have hsq : -(‖sigmaPostVel v vStar (σ : VelSpace3)‖ ^ 2) +
        -(‖sigmaPostVelStar v vStar (σ : VelSpace3)‖ ^ 2) =
        -(‖v‖ ^ 2) + -(‖vStar‖ ^ 2) := by linarith
    rw [hsq, sub_self]
  simp [hzero]

end CollisionOperators

section BoltzmannSolutions

/-- Classical space-time-velocity Boltzmann transport solution predicate
$\partial_t f(t, x, v) + \langle v, \nabla_x f(t, x, v) \rangle = Q(f(t, x, \cdot))(v)$
on time domain `T`, spatial domain `X`, and velocity domain `M`. -/
def IsBoltzmannSol {d : ℕ} (T : Set ℝ) (X M : Set (EuclideanSpace ℝ (Fin d)))
    (Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ t ∈ T, ∀ x ∈ X, ∀ v ∈ M,
    DifferentiableAt ℝ (fun τ ↦ f τ x v) t ∧
    DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
    deriv (fun τ ↦ f τ x v) t + ⟪v, gradient (fun y ↦ f t y v) x⟫_ℝ = Q (f t x) v

@[grind =] theorem isBoltzmannSol_iff {d : ℕ} (T : Set ℝ) (X M : Set (EuclideanSpace ℝ (Fin d)))
    (Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBoltzmannSol T X M Q f ↔
      ∀ t ∈ T, ∀ x ∈ X, ∀ v ∈ M,
        DifferentiableAt ℝ (fun τ ↦ f τ x v) t ∧
        DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
        deriv (fun τ ↦ f τ x v) t + ⟪v, gradient (fun y ↦ f t y v) x⟫_ℝ = Q (f t x) v := Iff.rfl

/-- Invariant-range property of a kinetic evolution: initial data in `B ⊆ [0, ∞)` remain in `B`
for all `t ∈ T`, `x ∈ X`, and `v ∈ M`. -/
def HasInvariantRange {V X : Type*} (T : Set ℝ) (Xset : Set X) (M : Set V)
    (B : Set ℝ) (f : ℝ → X → V → ℝ) : Prop :=
  B ⊆ Set.Ici (0 : ℝ) ∧
    ((∀ x ∈ Xset, ∀ v ∈ M, f 0 x v ∈ B) →
      ∀ t ∈ T, ∀ x ∈ Xset, ∀ v ∈ M, f t x v ∈ B)

@[grind =] theorem hasInvariantRange_iff {V X : Type*} (T : Set ℝ) (Xset : Set X) (M : Set V)
    (B : Set ℝ) (f : ℝ → X → V → ℝ) :
    HasInvariantRange T Xset M B f ↔
      B ⊆ Set.Ici (0 : ℝ) ∧
        ((∀ x ∈ Xset, ∀ v ∈ M, f 0 x v ∈ B) →
          ∀ t ∈ T, ∀ x ∈ Xset, ∀ v ∈ M, f t x v ∈ B) := Iff.rfl

/-- An invariant-range evolution with initial data in `B` remains nonnegative. -/
theorem nonneg_of_hasInvariantRange {V X : Type*} {T : Set ℝ} {Xset : Set X} {M : Set V}
    {B : Set ℝ} {f : ℝ → X → V → ℝ} (hinv : HasInvariantRange T Xset M B f)
    (hinit : ∀ x ∈ Xset, ∀ v ∈ M, f 0 x v ∈ B) {t : ℝ} (ht : t ∈ T)
    {x : X} (hx : x ∈ Xset) {v : V} (hv : v ∈ M) :
    0 ≤ f t x v :=
  hinv.1 (hinv.2 hinit t ht x hx v hv)

end BoltzmannSolutions

/-! ### 2. Collision invariants, local conservation, kinetic entropy dissipation & H-theorem -/

section CollisionInvariants

variable {V : Type*} [MeasurableSpace V]

/-- A function `φ : V → ℝ` is a collision invariant for `Q` on `dom` over `(μ, M)` if
$\langle \phi\, Q(g) \rangle = 0$ for every `g ∈ dom`. -/
def IsCollisionInvariant (μ : Measure V) (M : Set V) (dom : Set (V → ℝ))
    (Q : (V → ℝ) → V → ℝ) (φ : V → ℝ) : Prop :=
  ∀ g ∈ dom, velAvg μ M (fun v ↦ φ v * Q g v) = 0

/-- Equivalence unfolding `IsCollisionInvariant`. -/
@[grind =]
theorem isCollisionInvariant_iff (μ : Measure V) (M : Set V) (dom : Set (V → ℝ))
    (Q : (V → ℝ) → V → ℝ) (φ : V → ℝ) :
    IsCollisionInvariant μ M dom Q φ ↔
      ∀ g ∈ dom, velAvg μ M (fun v ↦ φ v * Q g v) = 0 :=
  Iff.rfl

/-- The zero function is always a collision invariant. -/
@[simp]
theorem isCollisionInvariant_zero (μ : Measure V) (M : Set V) (dom : Set (V → ℝ))
    (Q : (V → ℝ) → V → ℝ) :
    IsCollisionInvariant μ M dom Q 0 := by
  intro g _
  simp [velAvg_def]

/-- Scalar multiples of a collision invariant are collision invariants. -/
theorem IsCollisionInvariant.smul {μ : Measure V} {M : Set V} {dom : Set (V → ℝ)}
    {Q : (V → ℝ) → V → ℝ} {φ : V → ℝ} (hφ : IsCollisionInvariant μ M dom Q φ) (c : ℝ) :
    IsCollisionInvariant μ M dom Q (fun v ↦ c * φ v) := by
  intro g hg
  have heq : (fun v ↦ (c * φ v) * Q g v) = fun v ↦ c * (φ v * Q g v) := by
    ext v; ring
  rw [heq, velAvg_const_mul, hφ g hg, mul_zero]

/-- Sums of collision invariants are collision invariants under integrability of `φᵢ * Q g`. -/
theorem IsCollisionInvariant.add {μ : Measure V} {M : Set V} {dom : Set (V → ℝ)}
    {Q : (V → ℝ) → V → ℝ} {φ₁ φ₂ : V → ℝ}
    (h₁ : IsCollisionInvariant μ M dom Q φ₁) (h₂ : IsCollisionInvariant μ M dom Q φ₂)
    (hInt : ∀ g ∈ dom, IntegrableOn (fun v ↦ φ₁ v * Q g v) M μ ∧
      IntegrableOn (fun v ↦ φ₂ v * Q g v) M μ) :
    IsCollisionInvariant μ M dom Q (fun v ↦ φ₁ v + φ₂ v) := by
  intro g hg
  have heq : (fun v ↦ (φ₁ v + φ₂ v) * Q g v) = fun v ↦ φ₁ v * Q g v + φ₂ v * Q g v := by
    ext v; ring
  rw [heq, velAvg_add (hInt g hg).1 (hInt g hg).2, h₁ g hg, h₂ g hg, add_zero]

private lemma measure_prod_restrict_symm {μ : Measure V} {M : Set V}
    {F : V → V → ℝ} [SFinite (μ.restrict M)]
    (hInt : Integrable (fun p : V × V ↦ F p.1 p.2)
      ((μ.restrict M).prod (μ.restrict M))) :
    (∫ v in M, ∫ vStar in M, F vStar v ∂μ ∂μ) =
      ∫ v in M, ∫ vStar in M, F v vStar ∂μ ∂μ := by
  exact (integral_integral_swap (f := fun v vStar ↦ F v vStar) hInt).symm

/-- For any symmetric collision kernel $B(v_*, v) = B(v, v_*)$, the constant mass function `1`
is a collision invariant of `linearBoltzmannOp μ M B` on the domain of `M ×ˢ M`-integrable
collision kernels. -/
theorem const_one_isCollisionInvariant_linearBoltzmannOp {μ : Measure V} [SFinite μ]
    (M : Set V) {B : V → V → ℝ} (hB_sym : ∀ vStar v, B vStar v = B v vStar) :
    IsCollisionInvariant μ M
      {g : V → ℝ | IntegrableOn (fun p : V × V ↦ B p.1 p.2 * (g p.1 - g p.2))
        (M ×ˢ M) (μ.prod μ)}
      (linearBoltzmannOp μ M B) (fun _ ↦ 1) := by
  intro g hg
  have hInt : Integrable (fun p : V × V ↦ B p.1 p.2 * (g p.1 - g p.2))
      ((μ.restrict M).prod (μ.restrict M)) := by
    rw [Measure.prod_restrict]
    exact hg
  have hswap := measure_prod_restrict_symm (F := fun vStar v ↦ B vStar v * (g vStar - g v)) hInt
  have hanti : (∫ v in M, ∫ vStar in M, B v vStar * (g v - g vStar) ∂μ ∂μ) =
      -(∫ v in M, ∫ vStar in M, B vStar v * (g vStar - g v) ∂μ ∂μ) := by
    have heq : (fun v ↦ ∫ vStar in M, B v vStar * (g v - g vStar) ∂μ) =
        fun v ↦ -(∫ vStar in M, B vStar v * (g vStar - g v) ∂μ) := by
      ext v
      have hin : (fun vStar ↦ B v vStar * (g v - g vStar)) =
          fun vStar ↦ -(B vStar v * (g vStar - g v)) := by
        ext vStar; rw [hB_sym vStar v]; ring
      rw [hin, integral_neg]
    rw [heq, integral_neg]
  simp only [velAvg_def, one_mul, linearBoltzmannOp_apply] at hswap hanti ⊢
  linarith

/-- Specialization of `const_one_isCollisionInvariant_linearBoltzmannOp` to a compact measurable
domain `M` with finite measure and continuous symmetric kernel `B`. -/
theorem const_one_isCollisionInvariant_linearBoltzmannOp_continuousOn
    [TopologicalSpace V] [SecondCountableTopology V] [BorelSpace V]
    {μ : Measure V} [SFinite μ] (M : Set V) (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] {B : V → V → ℝ}
    (hB_cont : ContinuousOn (fun p : V × V ↦ B p.1 p.2) (M ×ˢ M))
    (hB_sym : ∀ vStar v, B vStar v = B v vStar) :
    IsCollisionInvariant μ M {g : V → ℝ | ContinuousOn g M}
      (linearBoltzmannOp μ M B) (fun _ ↦ 1) := by
  intro g hg
  refine const_one_isCollisionInvariant_linearBoltzmannOp M hB_sym g ?_
  have hcont : ContinuousOn (fun p : V × V ↦ B p.1 p.2 * (g p.1 - g p.2)) (M ×ˢ M) :=
    hB_cont.mul ((hg.comp continuousOn_fst (fun _ hp ↦ hp.1 : ∀ p ∈ M ×ˢ M, p.1 ∈ M)).sub
      (hg.comp continuousOn_snd (fun _ hp ↦ hp.2 : ∀ p ∈ M ×ˢ M, p.2 ∈ M)))
  have hfin : (μ.prod μ) (M ×ˢ M) ≠ ⊤ := by
    rw [Measure.prod_prod]
    have hM_fin : μ M ≠ ⊤ := by
      simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
    exact ENNReal.mul_ne_top hM_fin hM_fin
  exact hcont.integrableOn_of_subset_isCompact (hM.prod hM) (hM_meas.prod hM_meas)
    Subset.rfl hfin

end CollisionInvariants

section LocalConservationAndDissipation

private lemma hasDerivAt_velAvg_of_continuousOn
    {V : Type*} [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
    {μ : Measure V} {M : Set V} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {T : Set ℝ} (hT : IsOpen T) {t : ℝ} (ht : t ∈ T)
    {F : ℝ → V → ℝ} {F' : ℝ → V → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × V ↦ F p.1 p.2) (T ×ˢ M))
    (hF_deriv : ∀ τ ∈ T, ∀ v ∈ M, HasDerivAt (fun r ↦ F r v) (F' τ v) τ)
    (hF'_cont : ContinuousOn (fun p : ℝ × V ↦ F' p.1 p.2) (T ×ˢ M)) :
    HasDerivAt (fun τ ↦ velAvg μ M (F τ)) (velAvg μ M (F' t)) t := by
  have hfin : μ M ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
  have hF_diff : ∀ v ∈ M, DifferentiableOn ℝ (fun τ ↦ F τ v) T := fun v hv τ hτ ↦
    (hF_deriv τ hτ v hv).differentiableAt.differentiableWithinAt
  have hfd_eq : ∀ p ∈ T ×ˢ M,
      fderiv ℝ (fun r ↦ F r p.2) p.1 =
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (F' p.1 p.2) := fun p hp ↦
    (hF_deriv p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv
  have hF3 : ContinuousOn (fun p : ℝ × V ↦ fderiv ℝ (fun r ↦ F r p.2) p.1) (T ×ˢ M) := by
    have hsm : ContinuousOn (fun p : ℝ × V ↦
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (F' p.1 p.2)) (T ×ˢ M) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
        (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn hF'_cont
    exact hsm.congr hfd_eq
  have hfd := hasFDerivAt_integral_of_continuousOn_fderiv (μ := μ) (F := F) (x₀ := t)
    (hT.mem_nhds ht) hM hM_meas hfin Subset.rfl hF_cont hF_diff hF3
  have hcomm := ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ))
    (hF'_cont.uncurry_left t ht |>.integrableOn_of_subset_isCompact hM hM_meas
      Subset.rfl hfin)
  have hderiv := hfd.hasDerivAt
  have hval : (∫ v in M, fderiv ℝ (fun r ↦ F r v) t ∂μ) 1 = velAvg μ M (F' t) := by
    have heq : (∫ v in M, fderiv ℝ (fun r ↦ F r v) t ∂μ) =
        ∫ v in M, ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (F' t v) ∂μ := by
      refine setIntegral_congr_fun hM_meas fun v hv ↦ ?_
      exact hfd_eq (t, v) ⟨ht, hv⟩
    have hsm :
        (∫ v in M, ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (F' t v) ∂μ) =
          (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ))
            (∫ v in M, F' t v ∂μ) :=
      hcomm
    rw [heq, hsm]
    simp [velAvg_def]
  simpa only [velAvg_def, hval] using hderiv

private lemma hasFDerivAt_velAvg_of_continuousOn
    {V X : Type*} [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure V} {M : Set V} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U)
    {F : X → V → ℝ} {F' : X → V → (X →L[ℝ] ℝ)}
    (hF_cont : ContinuousOn (fun p : X × V ↦ F p.1 p.2) (U ×ˢ M))
    (hF_deriv : ∀ y ∈ U, ∀ v ∈ M, HasFDerivAt (fun z ↦ F z v) (F' y v) y)
    (hF'_cont : ContinuousOn (fun p : X × V ↦ F' p.1 p.2) (U ×ˢ M)) :
    HasFDerivAt (fun y ↦ velAvg μ M (F y)) (∫ v in M, F' x v ∂μ) x := by
  have hfin : μ M ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
  have hF_diff : ∀ v ∈ M, DifferentiableOn ℝ (fun y ↦ F y v) U := fun v hv y hy ↦
    (hF_deriv y hy v hv).differentiableAt.differentiableWithinAt
  have hfd_eq : ∀ p ∈ U ×ˢ M, fderiv ℝ (fun z ↦ F z p.2) p.1 = F' p.1 p.2 := fun p hp ↦
    (hF_deriv p.1 hp.1 p.2 hp.2).fderiv
  have hF3 : ContinuousOn (fun p : X × V ↦ fderiv ℝ (fun z ↦ F z p.2) p.1) (U ×ˢ M) :=
    hF'_cont.congr hfd_eq
  have hfd := hasFDerivAt_integral_of_continuousOn_fderiv (μ := μ) (F := F) (x₀ := x)
    (hU.mem_nhds hx) hM hM_meas hfin Subset.rfl hF_cont hF_diff hF3
  have heq : (∫ v in M, fderiv ℝ (fun z ↦ F z v) x ∂μ) = ∫ v in M, F' x v ∂μ :=
    setIntegral_congr_fun hM_meas fun v hv ↦ hfd_eq (x, v) ⟨hx, hv⟩
  simpa only [velAvg_def, heq] using hfd

/-- **Local conservation law** for a classical Boltzmann transport solution: if $\phi$ is a
collision invariant and $f$ solves the Boltzmann transport equation with continuous velocity profile
$\phi$ and continuously varying $\partial_t f, \nabla_x f$ on compact $M$, then
$\frac{d}{dt}\langle \phi f(t,x,\cdot)\rangle +
\sum_k \partial_{x_k}\langle v_k \phi f(t,x,\cdot)\rangle = 0$. -/
theorem local_conservation_of_isBoltzmannSol {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : Set ℝ} {X M : Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsOpen T) (hX : IsOpen X) (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {dom : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ_inv : IsCollisionInvariant μ M dom Q φ)
    (hφ_cont : ContinuousOn φ M)
    (hf_sol : IsBoltzmannSol T X M Q f)
    (ht_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p.1 x p.2) (T ×ˢ M))
    (hx_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f t p.1 p.2) (X ×ˢ M))
    (ht_deriv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun τ ↦ f τ x p.2) p.1) (T ×ˢ M))
    (hx_grad_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gradient (fun y ↦ f t y p.2) p.1) (X ×ˢ M))
    (ht : t ∈ T) (hx : x ∈ X) (hf_dom : f t x ∈ dom) :
    deriv (fun τ ↦ velAvg μ M (fun v ↦ φ v * f τ x v)) t +
      ∑ k : Fin d, (gradient (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * φ v * f t y v)) x).ofLp k =
        0 := by
  have hfin : μ M ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
  have hφM : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ φ p.2) (T ×ˢ M) :=
    hφ_cont.comp continuousOn_snd fun _ hp ↦ hp.2
  have ht_d := hasDerivAt_velAvg_of_continuousOn hM hM_meas hT ht
    (μ := μ)
    (F := fun τ v ↦ φ v * f τ x v) (F' := fun τ v ↦ φ v * deriv (fun r ↦ f r x v) τ)
    (hφM.mul ht_cont)
    (fun τ hτ v hv ↦ ((hf_sol τ hτ x hx v hv).1.hasDerivAt).const_mul (φ v))
    (hφM.mul ht_deriv_cont)
  have hx_d : ∀ k : Fin d,
      HasFDerivAt (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * φ v * f t y v))
        (∫ v in M, (v.ofLp k * φ v) • toDual ℝ (EuclideanSpace ℝ (Fin d))
          (gradient (fun z ↦ f t z v) x) ∂μ) x := by
    intro k
    have hvk_cont : ContinuousOn (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp k) M :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn
    have hvkφ : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.2.ofLp k * φ p.2) (X ×ˢ M) :=
      (hvk_cont.mul hφ_cont).comp continuousOn_snd fun _ hp ↦ hp.2
    refine hasFDerivAt_velAvg_of_continuousOn hM hM_meas hX hx
      (F := fun y v ↦ (v.ofLp k * φ v) * f t y v)
      (F' := fun y v ↦ (v.ofLp k * φ v) •
        toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (fun z ↦ f t z v) y))
      (hvkφ.mul hx_cont)
      (fun y hy v hv ↦ ?_)
      (hvkφ.smul ((toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_continuousOn hx_grad_cont))
    · have hfg := (hf_sol t ht y hy v hv).2.1.hasGradientAt.hasFDerivAt
      simpa only [smul_eq_mul] using hfg.const_mul (v.ofLp k * φ v)
  have hgrad_k : ∀ k : Fin d,
      (gradient (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * φ v * f t y v)) x).ofLp k =
        velAvg μ M (fun v ↦ v.ofLp k * φ v * (gradient (fun z ↦ f t z v) x).ofLp k) := by
    intro k
    have hdual := (hx_d k).fderiv
    have hev : (gradient (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * φ v * f t y v)) x).ofLp k =
        fderiv ℝ (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * φ v * f t y v)) x
          (EuclideanSpace.single k 1) := by
      have hid : ⟪gradient (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * φ v * f t y v)) x,
          EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
          fderiv ℝ (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * φ v * f t y v)) x
            (EuclideanSpace.single k 1) := by
        rw [← toDual_apply_apply, toDual_gradient]
      rw [EuclideanSpace.inner_single_right] at hid
      simpa using hid
    rw [hev, hdual]
    have hx_grad_x : ContinuousOn (fun v ↦ gradient (fun z ↦ f t z v) x) M :=
      hx_grad_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv ↦ ⟨hx, hv⟩)
    have hInt_k : IntegrableOn (fun v ↦ (v.ofLp k * φ v) •
        toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (fun z ↦ f t z v) x)) M μ := by
      have hcont : ContinuousOn (fun v ↦ (v.ofLp k * φ v) •
          toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (fun z ↦ f t z v) x)) M :=
        (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn.mul hφ_cont).smul
          ((toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_continuousOn hx_grad_x))
      exact hcont.integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
    rw [ContinuousLinearMap.integral_apply hInt_k (EuclideanSpace.single k 1)]
    simp only [velAvg_def, smul_apply, toDual_apply_apply,
      EuclideanSpace.inner_single_right, smul_eq_mul, starRingEnd_apply, star_trivial]
    refine setIntegral_congr_fun hM_meas fun v _ ↦ by ring
  rw [ht_d.deriv]
  simp_rw [hgrad_k, velAvg_def]
  have ht_deriv_t : ContinuousOn (fun v ↦ deriv (fun τ ↦ f τ x v) t) M :=
    ht_deriv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv ↦ ⟨ht, hv⟩)
  have hx_grad_x : ContinuousOn (fun v ↦ gradient (fun z ↦ f t z v) x) M :=
    hx_grad_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv ↦ ⟨hx, hv⟩)
  have hInt_t : IntegrableOn (fun v ↦ φ v * deriv (fun r ↦ f r x v) t) M μ :=
    (hφ_cont.mul ht_deriv_t).integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
  have hInt_x : ∀ k : Fin d,
      IntegrableOn (fun v ↦ v.ofLp k * φ v * (gradient (fun z ↦ f t z v) x).ofLp k) M μ := by
    intro k
    have hcont : ContinuousOn
        (fun v ↦ v.ofLp k * φ v * (gradient (fun z ↦ f t z v) x).ofLp k) M :=
      (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn.mul hφ_cont).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hx_grad_x))
    exact hcont.integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
  rw [← integral_finsetSum Finset.univ (fun k _ ↦ hInt_x k), ← integral_add hInt_t
    (integrable_finsetSum Finset.univ (fun k _ ↦ hInt_x k))]
  have hpt : ∀ v ∈ M, φ v * deriv (fun r ↦ f r x v) t +
      ∑ k : Fin d, v.ofLp k * φ v * (gradient (fun z ↦ f t z v) x).ofLp k =
      φ v * Q (f t x) v := by
    intro v hv
    have hin : ⟪v, gradient (fun z ↦ f t z v) x⟫_ℝ =
        ∑ k : Fin d, v.ofLp k * (gradient (fun z ↦ f t z v) x).ofLp k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [star_trivial, mul_comm]
    have hsol := (hf_sol t ht x hx v hv).2.2
    rw [hin] at hsol
    calc φ v * deriv (fun r ↦ f r x v) t +
          ∑ k : Fin d, v.ofLp k * φ v * (gradient (fun z ↦ f t z v) x).ofLp k
        = φ v * (deriv (fun r ↦ f r x v) t +
            ∑ k : Fin d, v.ofLp k * (gradient (fun z ↦ f t z v) x).ofLp k) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = φ v * Q (f t x) v := by rw [hsol]
  rw [setIntegral_congr_fun hM_meas hpt]
  simpa only [velAvg_def] using hφ_inv (f t x) hf_dom

/-- **Symmetric kinetic entropy dissipation identity** for the linear Boltzmann collision operator:
$\int_M \eta'(g(v))\,Q_{\mathrm{lin}}(g)(v)\,d\mu(v) = -\frac{1}{2}\int_M \int_M B(v_*, v)\,
(\eta'(g(v_*)) - \eta'(g(v)))\,(g(v_*) - g(v))\,d\mu(v_*)\,d\mu(v)$. -/
theorem velAvg_mul_linearBoltzmannOp_eq {V : Type*} [MeasurableSpace V]
    {μ : Measure V} [SFinite μ] (M : Set V)
    {B : V → V → ℝ} (hB_sym : ∀ vStar v, B vStar v = B v vStar)
    (ηDeriv g : V → ℝ)
    (hInt : IntegrableOn (fun p : V × V ↦ ηDeriv p.2 * (B p.1 p.2 * (g p.1 - g p.2)))
      (M ×ˢ M) (μ.prod μ)) :
    velAvg μ M (fun v ↦ ηDeriv v * linearBoltzmannOp μ M B g v) =
      -(1 / 2 : ℝ) * ∫ v in M, ∫ vStar in M,
        B vStar v * (ηDeriv vStar - ηDeriv v) * (g vStar - g v) ∂μ ∂μ := by
  have hInt1 : Integrable (fun p : V × V ↦ ηDeriv p.2 * (B p.1 p.2 * (g p.1 - g p.2)))
      ((μ.restrict M).prod (μ.restrict M)) := by
    rw [Measure.prod_restrict]
    exact hInt
  have hInt2 : Integrable (fun p : V × V ↦ ηDeriv p.1 * (B p.1 p.2 * (g p.1 - g p.2)))
      ((μ.restrict M).prod (μ.restrict M)) := by
    have hsw : Integrable (fun p : V × V ↦ ηDeriv p.1 * (B p.2 p.1 * (g p.2 - g p.1)))
        ((μ.restrict M).prod (μ.restrict M)) :=
      hInt1.swap
    refine hsw.neg.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Pi.neg_apply]
    rw [hB_sym p.1 p.2]
    ring
  have hL : velAvg μ M (fun v ↦ ηDeriv v * linearBoltzmannOp μ M B g v) =
      ∫ p : V × V, ηDeriv p.2 * (B p.1 p.2 * (g p.1 - g p.2))
        ∂((μ.restrict M).prod (μ.restrict M)) := by
    rw [velAvg_def, integral_prod_symm
      (fun p : V × V ↦ ηDeriv p.2 * (B p.1 p.2 * (g p.1 - g p.2))) hInt1]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [linearBoltzmannOp_apply, ← integral_const_mul]
  have hR : velAvg μ M (fun v ↦ ηDeriv v * linearBoltzmannOp μ M B g v) =
      -(∫ p : V × V, ηDeriv p.1 * (B p.1 p.2 * (g p.1 - g p.2))
        ∂((μ.restrict M).prod (μ.restrict M))) := by
    rw [hL, ← integral_prod_swap
      (fun p : V × V ↦ ηDeriv p.2 * (B p.1 p.2 * (g p.1 - g p.2))), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Prod.fst_swap, Prod.snd_swap]
    rw [hB_sym p.2 p.1]
    ring
  have hsum : 2 * velAvg μ M (fun v ↦ ηDeriv v * linearBoltzmannOp μ M B g v) =
      -(∫ p : V × V, B p.1 p.2 * (ηDeriv p.1 - ηDeriv p.2) * (g p.1 - g p.2)
        ∂((μ.restrict M).prod (μ.restrict M))) := by
    have hadd := integral_sub hInt1 hInt2
    have hlin : (fun p : V × V ↦
        ηDeriv p.2 * (B p.1 p.2 * (g p.1 - g p.2)) -
          ηDeriv p.1 * (B p.1 p.2 * (g p.1 - g p.2))) =
        fun p : V × V ↦ -(B p.1 p.2 * (ηDeriv p.1 - ηDeriv p.2) * (g p.1 - g p.2)) := by
      ext p; ring
    rw [hlin, integral_neg] at hadd
    linarith
  have hprod : (∫ v in M, ∫ vStar in M,
      B vStar v * (ηDeriv vStar - ηDeriv v) * (g vStar - g v) ∂μ ∂μ) =
      ∫ p : V × V, B p.1 p.2 * (ηDeriv p.1 - ηDeriv p.2) * (g p.1 - g p.2)
        ∂((μ.restrict M).prod (μ.restrict M)) := by
    have hInt_diff : Integrable
        (fun p : V × V ↦ B p.1 p.2 * (ηDeriv p.1 - ηDeriv p.2) * (g p.1 - g p.2))
        ((μ.restrict M).prod (μ.restrict M)) := by
      refine (hInt2.sub hInt1).congr (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Pi.sub_apply]
      ring
    exact (integral_prod_symm
      (fun p : V × V ↦ B p.1 p.2 * (ηDeriv p.1 - ηDeriv p.2) * (g p.1 - g p.2))
      hInt_diff).symm
  rw [hprod]
  linarith

/-- **Kinetic entropy dissipation inequality** for `linearBoltzmannOp`: for any nonnegative
symmetric kernel `B` and monotone `ηDeriv` on `D` with `g '' M ⊆ D`,
$\langle \eta'(g)\,Q_{\mathrm{lin}}(g)\rangle \le 0$. -/
theorem velAvg_mul_linearBoltzmannOp_nonpos {V : Type*} [MeasurableSpace V]
    {μ : Measure V} [SFinite μ] (M : Set V) (hM_meas : MeasurableSet M)
    {B : V → V → ℝ} (hB_sym : ∀ vStar v, B vStar v = B v vStar)
    (hB_nonneg : ∀ vStar ∈ M, ∀ v ∈ M, 0 ≤ B vStar v)
    {D : Set ℝ} {ηDeriv : ℝ → ℝ} (hη_mono : MonotoneOn ηDeriv D)
    {g : V → ℝ} (hgD : g '' M ⊆ D)
    (hInt : IntegrableOn (fun p : V × V ↦ ηDeriv (g p.2) * (B p.1 p.2 * (g p.1 - g p.2)))
      (M ×ˢ M) (μ.prod μ)) :
    velAvg μ M (fun v ↦ ηDeriv (g v) * linearBoltzmannOp μ M B g v) ≤ 0 := by
  rw [velAvg_mul_linearBoltzmannOp_eq (μ := μ) M hB_sym (fun v ↦ ηDeriv (g v)) g hInt]
  have hnn : 0 ≤ ∫ v in M, ∫ vStar in M,
      B vStar v * (ηDeriv (g vStar) - ηDeriv (g v)) * (g vStar - g v) ∂μ ∂μ := by
    refine setIntegral_nonneg hM_meas fun v hv ↦ ?_
    refine setIntegral_nonneg hM_meas fun vStar hvStar ↦ ?_
    have hprod_nn : 0 ≤ (ηDeriv (g vStar) - ηDeriv (g v)) * (g vStar - g v) := by
      rcases le_total (g v) (g vStar) with hle | hle
      · exact mul_nonneg (sub_nonneg.2 (hη_mono (hgD ⟨v, hv, rfl⟩) (hgD ⟨vStar, hvStar, rfl⟩) hle))
          (sub_nonneg.2 hle)
      · have h1 := sub_nonpos.2 (hη_mono (hgD ⟨vStar, hvStar, rfl⟩) (hgD ⟨v, hv, rfl⟩) hle)
        have h2 := sub_nonpos.2 hle
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    rw [mul_assoc]
    exact mul_nonneg (hB_nonneg vStar hvStar v hv) hprod_nn
  linarith

/-- **Kinetic H-theorem** for `linearBoltzmannOp` on a nonempty compact measurable velocity
domain `M` where `μ` charges nonempty relative opens, `B` is continuous, symmetric, and strictly
positive on `M × M`, `ηDeriv` is continuous and strictly increasing on `D`, and `g` is continuous
on `M` with `g '' M ⊆ D`. -/
theorem linearBoltzmannOp_hTheorem {V : Type*} [TopologicalSpace V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [SFinite μ] (M : Set V) (hM : IsCompact M) (hM_meas : MeasurableSet M)
    (hM_ne : M.Nonempty) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {B : V → V → ℝ} (hB_cont : ContinuousOn (fun p : V × V ↦ B p.1 p.2) (M ×ˢ M))
    (hB_sym : ∀ vStar v, B vStar v = B v vStar)
    (hB_pos : ∀ vStar ∈ M, ∀ v ∈ M, 0 < B vStar v)
    {D : Set ℝ} {ηDeriv : ℝ → ℝ} (hη_cont : ContinuousOn ηDeriv D)
    (hη_mono : StrictMonoOn ηDeriv D)
    {g : V → ℝ} (hg_cont : ContinuousOn g M) (hgD : g '' M ⊆ D) :
    (velAvg μ M (fun v ↦ ηDeriv (g v) * linearBoltzmannOp μ M B g v) = 0 ↔
      ∀ v ∈ M, linearBoltzmannOp μ M B g v = 0) ∧
    ((∀ v ∈ M, linearBoltzmannOp μ M B g v = 0) ↔
      ∃ c ∈ D, ∀ v ∈ M, g v = c) := by
  have hfin_prod : (μ.prod μ) (M ×ˢ M) ≠ ⊤ := by
    rw [Measure.prod_prod]
    have hM_fin : μ M ≠ ⊤ := by
      simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
    exact ENNReal.mul_ne_top hM_fin hM_fin
  have hηg_cont : ContinuousOn (fun v ↦ ηDeriv (g v)) M :=
    hη_cont.comp hg_cont (fun v hv ↦ hgD ⟨v, hv, rfl⟩)
  have hInt : IntegrableOn (fun p : V × V ↦ ηDeriv (g p.2) * (B p.1 p.2 * (g p.1 - g p.2)))
      (M ×ˢ M) (μ.prod μ) := by
    have hcont : ContinuousOn
        (fun p : V × V ↦ ηDeriv (g p.2) * (B p.1 p.2 * (g p.1 - g p.2))) (M ×ˢ M) :=
      (hηg_cont.comp continuousOn_snd (fun _ hp ↦ hp.2 : ∀ p ∈ M ×ˢ M, p.2 ∈ M)).mul
        (hB_cont.mul ((hg_cont.comp continuousOn_fst
          (fun _ hp ↦ hp.1 : ∀ p ∈ M ×ˢ M, p.1 ∈ M)).sub
          (hg_cont.comp continuousOn_snd (fun _ hp ↦ hp.2 : ∀ p ∈ M ×ˢ M, p.2 ∈ M))))
    exact hcont.integrableOn_of_subset_isCompact (hM.prod hM) (hM_meas.prod hM_meas)
      Subset.rfl hfin_prod
  have hid := velAvg_mul_linearBoltzmannOp_eq (μ := μ) M hB_sym (fun v ↦ ηDeriv (g v)) g hInt
  have h3_imp_2 : (∃ c ∈ D, ∀ v ∈ M, g v = c) → ∀ v ∈ M, linearBoltzmannOp μ M B g v = 0 := by
    rintro ⟨c, _, hc⟩ v hv
    rw [linearBoltzmannOp_apply]
    refine setIntegral_eq_zero_of_forall_eq_zero fun vStar hvStar ↦ ?_
    rw [hc vStar hvStar, hc v hv, sub_self, mul_zero]
  have h2_imp_1 : (∀ v ∈ M, linearBoltzmannOp μ M B g v = 0) →
      velAvg μ M (fun v ↦ ηDeriv (g v) * linearBoltzmannOp μ M B g v) = 0 := by
    intro hQ
    rw [velAvg_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ ?_
    rw [hQ v hv, mul_zero]
  have h1_imp_3 : velAvg μ M (fun v ↦ ηDeriv (g v) * linearBoltzmannOp μ M B g v) = 0 →
      ∃ c ∈ D, ∀ v ∈ M, g v = c := by
    intro h0
    rw [h0] at hid
    have hint0 : ∫ v in M, ∫ vStar in M,
        B vStar v * (ηDeriv (g vStar) - ηDeriv (g v)) * (g vStar - g v) ∂μ ∂μ = 0 := by
      linarith
    let H : V × V → ℝ := fun p ↦
      B p.1 p.2 * (ηDeriv (g p.1) - ηDeriv (g p.2)) * (g p.1 - g p.2)
    have hH_cont : ContinuousOn H (M ×ˢ M) :=
      (hB_cont.mul ((hηg_cont.comp continuousOn_fst
        (fun _ hp ↦ hp.1 : ∀ p ∈ M ×ˢ M, p.1 ∈ M)).sub
        (hηg_cont.comp continuousOn_snd
          (fun _ hp ↦ hp.2 : ∀ p ∈ M ×ˢ M, p.2 ∈ M)))).mul
        ((hg_cont.comp continuousOn_fst (fun _ hp ↦ hp.1 : ∀ p ∈ M ×ˢ M, p.1 ∈ M)).sub
          (hg_cont.comp continuousOn_snd (fun _ hp ↦ hp.2 : ∀ p ∈ M ×ˢ M, p.2 ∈ M)))
    have hH_int : Integrable H ((μ.restrict M).prod (μ.restrict M)) := by
      rw [Measure.prod_restrict]
      exact hH_cont.integrableOn_of_subset_isCompact (hM.prod hM) (hM_meas.prod hM_meas)
        Subset.rfl hfin_prod
    have hH_nn : ∀ p ∈ M ×ˢ M, 0 ≤ H p := fun p hp ↦ by
      dsimp only [H]
      have hprod_nn : 0 ≤ (ηDeriv (g p.1) - ηDeriv (g p.2)) * (g p.1 - g p.2) := by
        rcases le_total (g p.2) (g p.1) with hle | hle
        · exact mul_nonneg (sub_nonneg.2
            (hη_mono.monotoneOn (hgD ⟨p.2, hp.2, rfl⟩) (hgD ⟨p.1, hp.1, rfl⟩) hle))
            (sub_nonneg.2 hle)
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.2 (hη_mono.monotoneOn (hgD ⟨p.1, hp.1, rfl⟩) (hgD ⟨p.2, hp.2, rfl⟩) hle))
            (sub_nonpos.2 hle)
      rw [mul_assoc]
      exact mul_nonneg (hB_pos p.1 hp.1 p.2 hp.2).le hprod_nn
    have hH_prod0 : ∫ p : V × V, H p ∂((μ.restrict M).prod (μ.restrict M)) = 0 := by
      rw [integral_prod_symm H hH_int]
      exact hint0
    obtain ⟨v₀, hv₀⟩ := hM_ne
    refine ⟨g v₀, hgD ⟨v₀, hv₀, rfl⟩, fun v hv ↦ ?_⟩
    by_contra hne
    have hH_pos : 0 < H (v, v₀) := by
      dsimp only [H]
      have hprod_pos : 0 < (ηDeriv (g v) - ηDeriv (g v₀)) * (g v - g v₀) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact mul_pos_of_neg_of_neg
            (sub_neg.2 (hη_mono (hgD ⟨v, hv, rfl⟩) (hgD ⟨v₀, hv₀, rfl⟩) hlt))
            (sub_neg.2 hlt)
        · exact mul_pos
            (sub_pos.2 (hη_mono (hgD ⟨v₀, hv₀, rfl⟩) (hgD ⟨v, hv, rfl⟩) hgt))
            (sub_pos.2 hgt)
      rw [mul_assoc]
      exact mul_pos (hB_pos v hv v₀ hv₀) hprod_pos
    obtain ⟨W, hW_open, hvv₀W, hW_sub⟩ :=
      mem_nhdsWithin.1 ((hH_cont (v, v₀) ⟨hv, hv₀⟩).preimage_mem_nhdsWithin
        (isOpen_Ioi.mem_nhds hH_pos))
    obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hvU₁, hv₀U₂, hU₁₂_sub⟩ :=
      isOpen_prod_iff.1 hW_open v v₀ hvv₀W
    have hμ₁ : 0 < μ (U₁ ∩ M) := hpos U₁ hU₁_open ⟨v, hvU₁, hv⟩
    have hμ₂ : 0 < μ (U₂ ∩ M) := hpos U₂ hU₂_open ⟨v₀, hv₀U₂, hv₀⟩
    have hmeas_supp : 0 < ((μ.restrict M).prod (μ.restrict M)) (Function.support H) := by
      have hsub : (U₁ ∩ M) ×ˢ (U₂ ∩ M) ⊆ Function.support H := fun p hp ↦ by
        have hpW : p ∈ W ∩ (M ×ˢ M) := ⟨hU₁₂_sub ⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩
        exact ne_of_gt (hW_sub hpW)
      have hprod_pos :
          0 < ((μ.restrict M).prod (μ.restrict M)) ((U₁ ∩ M) ×ˢ (U₂ ∩ M)) := by
        rw [Measure.prod_prod,
          Measure.restrict_apply (hU₁_open.measurableSet.inter hM_meas),
          Measure.restrict_apply (hU₂_open.measurableSet.inter hM_meas),
          inter_assoc, inter_self, inter_assoc, inter_self]
        exact ENNReal.mul_pos hμ₁.ne' hμ₂.ne'
      exact hprod_pos.trans_le (measure_mono hsub)
    have hae_nn : 0 ≤ᵐ[(μ.restrict M).prod (μ.restrict M)] H := by
      have hmem : M ×ˢ M ∈ ae ((μ.restrict M).prod (μ.restrict M)) := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (hM_meas.prod hM_meas)
      filter_upwards [hmem] with p hp
      exact hH_nn p hp
    have hint_pos := (integral_pos_iff_support_of_nonneg_ae hae_nn hH_int).2 hmeas_supp
    linarith
  exact ⟨⟨fun h ↦ h3_imp_2 (h1_imp_3 h), h2_imp_1⟩, ⟨fun h ↦ h1_imp_3 (h2_imp_1 h), h3_imp_2⟩⟩

/-- Exact local kinetic entropy balance along a classical Boltzmann transport solution:
$\partial_t \langle \eta(f) \rangle + \sum_k \partial_{x_k} \langle v_k \eta(f) \rangle
= \langle \eta'(f) Q(f) \rangle$. -/
theorem local_entropy_dissipation_eq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : Set ℝ} {X M : Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsOpen T) (hX : IsOpen X) (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set ℝ} {η ηDeriv : ℝ → ℝ}
    (hη_deriv : ∀ z ∈ D, HasDerivAt η (ηDeriv z) z)
    (hη_cont : ContinuousOn η D) (hηDeriv_cont : ContinuousOn ηDeriv D)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf_sol : IsBoltzmannSol T X M Q f)
    (hf_range : ∀ τ ∈ T, ∀ y ∈ X, ∀ v ∈ M, f τ y v ∈ D)
    (ht_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p.1 x p.2) (T ×ˢ M))
    (hx_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f t p.1 p.2) (X ×ˢ M))
    (ht_deriv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun τ ↦ f τ x p.2) p.1) (T ×ˢ M))
    (hx_grad_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gradient (fun y ↦ f t y p.2) p.1) (X ×ˢ M))
    (ht : t ∈ T) (hx : x ∈ X) :
    deriv (fun τ ↦ velAvg μ M (fun v ↦ η (f τ x v))) t +
      ∑ k : Fin d, (gradient (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * η (f t y v))) x).ofLp k =
        velAvg μ M (fun v ↦ ηDeriv (f t x v) * Q (f t x) v) := by
  have hfin : μ M ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
  have ht_d := hasDerivAt_velAvg_of_continuousOn hM hM_meas hT ht
    (μ := μ)
    (F := fun τ v ↦ η (f τ x v))
    (F' := fun τ v ↦ ηDeriv (f τ x v) * deriv (fun r ↦ f r x v) τ)
    (hη_cont.comp ht_cont fun p hp ↦ hf_range p.1 hp.1 x hx p.2 hp.2)
    (fun τ hτ v hv ↦ (hη_deriv _ (hf_range τ hτ x hx v hv)).comp τ
      (hf_sol τ hτ x hx v hv).1.hasDerivAt)
    ((hηDeriv_cont.comp ht_cont fun p hp ↦ hf_range p.1 hp.1 x hx p.2 hp.2).mul ht_deriv_cont)
  have hx_d : ∀ k : Fin d,
      HasFDerivAt (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * η (f t y v)))
        (∫ v in M, (v.ofLp k * ηDeriv (f t x v)) • toDual ℝ (EuclideanSpace ℝ (Fin d))
          (gradient (fun z ↦ f t z v) x) ∂μ) x := by
    intro k
    have hvk_cont : ContinuousOn (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp k) M :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn
    refine hasFDerivAt_velAvg_of_continuousOn hM hM_meas hX hx
      (F := fun y v ↦ v.ofLp k * η (f t y v))
      (F' := fun y v ↦ (v.ofLp k * ηDeriv (f t y v)) •
        toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (fun z ↦ f t z v) y))
      ((hvk_cont.comp continuousOn_snd
        (fun _ hp ↦ hp.2 : ∀ p ∈ X ×ˢ M, p.2 ∈ M)).mul
        (hη_cont.comp hx_cont fun p hp ↦ hf_range t ht p.1 hp.1 p.2 hp.2))
      (fun y hy v hv ↦ ?_)
      (((hvk_cont.comp continuousOn_snd
        (fun _ hp ↦ hp.2 : ∀ p ∈ X ×ˢ M, p.2 ∈ M)).mul
        (hηDeriv_cont.comp hx_cont fun p hp ↦ hf_range t ht p.1 hp.1 p.2 hp.2)).smul
        ((toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_continuousOn hx_grad_cont))
    · have hc := ((hη_deriv _ (hf_range t ht y hy v hv)).comp_hasFDerivAt y
        (hf_sol t ht y hy v hv).2.1.hasGradientAt.hasFDerivAt).const_mul (v.ofLp k)
      simpa only [Function.comp_def, smul_eq_mul, smul_smul] using hc
  have hgrad_k : ∀ k : Fin d,
      (gradient (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * η (f t y v))) x).ofLp k =
        velAvg μ M (fun v ↦ v.ofLp k * ηDeriv (f t x v) *
          (gradient (fun z ↦ f t z v) x).ofLp k) := by
    intro k
    have hev : (gradient (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * η (f t y v))) x).ofLp k =
        fderiv ℝ (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * η (f t y v))) x
          (EuclideanSpace.single k 1) := by
      have hid : ⟪gradient (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * η (f t y v))) x,
          EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
          fderiv ℝ (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * η (f t y v))) x
            (EuclideanSpace.single k 1) := by
        rw [← toDual_apply_apply, toDual_gradient]
      rw [EuclideanSpace.inner_single_right] at hid
      simpa using hid
    rw [hev, (hx_d k).fderiv]
    have hx_grad_x : ContinuousOn (fun v ↦ gradient (fun z ↦ f t z v) x) M :=
      hx_grad_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv ↦ ⟨hx, hv⟩)
    have hx_x : ContinuousOn (fun v ↦ f t x v) M :=
      hx_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv ↦ ⟨hx, hv⟩)
    have hInt_k : IntegrableOn (fun v ↦ (v.ofLp k * ηDeriv (f t x v)) •
        toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (fun z ↦ f t z v) x)) M μ := by
      have hcont : ContinuousOn (fun v ↦ (v.ofLp k * ηDeriv (f t x v)) •
          toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (fun z ↦ f t z v) x)) M :=
        (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn.mul
          (hηDeriv_cont.comp hx_x fun v hv ↦ hf_range t ht x hx v hv)).smul
          ((toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_continuousOn hx_grad_x))
      exact hcont.integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
    rw [ContinuousLinearMap.integral_apply hInt_k (EuclideanSpace.single k 1)]
    simp only [velAvg_def, smul_apply, toDual_apply_apply,
      EuclideanSpace.inner_single_right, smul_eq_mul, starRingEnd_apply, star_trivial]
    refine setIntegral_congr_fun hM_meas fun v _ ↦ by ring
  rw [ht_d.deriv]
  simp_rw [hgrad_k, velAvg_def]
  have ht_x : ContinuousOn (fun v ↦ f t x v) M :=
    ht_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv ↦ ⟨ht, hv⟩)
  have ht_deriv_t : ContinuousOn (fun v ↦ deriv (fun τ ↦ f τ x v) t) M :=
    ht_deriv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv ↦ ⟨ht, hv⟩)
  have hx_grad_x : ContinuousOn (fun v ↦ gradient (fun z ↦ f t z v) x) M :=
    hx_grad_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv ↦ ⟨hx, hv⟩)
  have hx_x : ContinuousOn (fun v ↦ f t x v) M :=
    hx_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv ↦ ⟨hx, hv⟩)
  have hInt_t : IntegrableOn
      (fun v ↦ ηDeriv (f t x v) * deriv (fun r ↦ f r x v) t) M μ :=
    ((hηDeriv_cont.comp ht_x fun v hv ↦ hf_range t ht x hx v hv).mul
      ht_deriv_t).integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
  have hInt_x : ∀ k : Fin d, IntegrableOn
      (fun v ↦ v.ofLp k * ηDeriv (f t x v) * (gradient (fun z ↦ f t z v) x).ofLp k) M μ := by
    intro k
    have hcont : ContinuousOn (fun v ↦
        v.ofLp k * ηDeriv (f t x v) * (gradient (fun z ↦ f t z v) x).ofLp k) M :=
      (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn.mul
        (hηDeriv_cont.comp hx_x fun v hv ↦ hf_range t ht x hx v hv)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hx_grad_x))
    exact hcont.integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
  rw [← integral_finsetSum Finset.univ (fun k _ ↦ hInt_x k), ← integral_add hInt_t
    (integrable_finsetSum Finset.univ (fun k _ ↦ hInt_x k))]
  refine setIntegral_congr_fun hM_meas fun v hv ↦ ?_
  have hin : ⟪v, gradient (fun z ↦ f t z v) x⟫_ℝ =
      ∑ k : Fin d, v.ofLp k * (gradient (fun z ↦ f t z v) x).ofLp k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [star_trivial, mul_comm]
  have hsol := (hf_sol t ht x hx v hv).2.2
  rw [hin] at hsol
  calc ηDeriv (f t x v) * deriv (fun r ↦ f r x v) t +
        ∑ k : Fin d, v.ofLp k * ηDeriv (f t x v) * (gradient (fun z ↦ f t z v) x).ofLp k
      = ηDeriv (f t x v) * (deriv (fun r ↦ f r x v) t +
          ∑ k : Fin d, v.ofLp k * (gradient (fun z ↦ f t z v) x).ofLp k) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ηDeriv (f t x v) * Q (f t x) v := by rw [hsol]

/-- **Local kinetic entropy dissipation law**: along a classical Boltzmann solution whose collision
operator satisfies $\langle \eta'(g)\,Q(g)\rangle \le 0$ for `g '' M ⊆ D`,
$\partial_t \langle \eta(f)\rangle + \sum_k \partial_{x_k} \langle v_k \eta(f)\rangle \le 0$. -/
theorem local_entropy_dissipation_of_isBoltzmannSol {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : Set ℝ} {X M : Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsOpen T) (hX : IsOpen X) (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set ℝ} {η ηDeriv : ℝ → ℝ}
    (hη_deriv : ∀ z ∈ D, HasDerivAt η (ηDeriv z) z)
    (hη_cont : ContinuousOn η D) (hηDeriv_cont : ContinuousOn ηDeriv D)
    (hQ_diss : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, g '' M ⊆ D →
      velAvg μ M (fun v ↦ ηDeriv (g v) * Q g v) ≤ 0)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf_sol : IsBoltzmannSol T X M Q f)
    (hf_range : ∀ τ ∈ T, ∀ y ∈ X, ∀ v ∈ M, f τ y v ∈ D)
    (ht_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p.1 x p.2) (T ×ˢ M))
    (hx_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f t p.1 p.2) (X ×ˢ M))
    (ht_deriv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun τ ↦ f τ x p.2) p.1) (T ×ˢ M))
    (hx_grad_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gradient (fun y ↦ f t y p.2) p.1) (X ×ˢ M))
    (ht : t ∈ T) (hx : x ∈ X) :
    deriv (fun τ ↦ velAvg μ M (fun v ↦ η (f τ x v))) t +
      ∑ k : Fin d, (gradient (fun y ↦ velAvg μ M (fun v ↦ v.ofLp k * η (f t y v))) x).ofLp k ≤
        0 := by
  rw [local_entropy_dissipation_eq hT hX hM hM_meas hη_deriv hη_cont hηDeriv_cont hf_sol hf_range
    ht_cont hx_cont ht_deriv_cont hx_grad_cont ht hx]
  exact hQ_diss (f t x) (by rintro _ ⟨v, hv, rfl⟩; exact hf_range t ht x hx v hv)

end LocalConservationAndDissipation

/-! ### 3. Maxwell–Boltzmann kinetic entropy density and Legendre conjugate -/

section MaxwellBoltzmannEntropy

/-- Maxwell–Boltzmann kinetic entropy density $\eta(z) = z \ln z - z$. -/
def mbEntropy (z : ℝ) : ℝ :=
  z * Real.log z - z

/-- Definitional unfolding of `mbEntropy`. -/
theorem mbEntropy_def (z : ℝ) : mbEntropy z = z * Real.log z - z :=
  rfl

/-- Pointwise evaluation equation for `mbEntropy`. -/
@[grind =]
theorem mbEntropy_apply (z : ℝ) : mbEntropy z = z * Real.log z - z :=
  rfl

/-- Derivative of the Maxwell–Boltzmann kinetic entropy density, $\eta'(z) = \ln z$. -/
def mbEntropyDeriv (z : ℝ) : ℝ :=
  Real.log z

/-- Definitional unfolding of `mbEntropyDeriv`. -/
theorem mbEntropyDeriv_def (z : ℝ) : mbEntropyDeriv z = Real.log z :=
  rfl

/-- Pointwise evaluation equation for `mbEntropyDeriv`. -/
@[grind =]
theorem mbEntropyDeriv_apply (z : ℝ) : mbEntropyDeriv z = Real.log z :=
  rfl

/-- Legendre dual of the Maxwell–Boltzmann kinetic entropy density, $\eta_*(y) = \exp(y)$. -/
def mbDual (y : ℝ) : ℝ :=
  Real.exp y

/-- Definitional unfolding of `mbDual`. -/
theorem mbDual_def (y : ℝ) : mbDual y = Real.exp y :=
  rfl

/-- Pointwise evaluation equation for `mbDual`. -/
@[grind =]
theorem mbDual_apply (y : ℝ) : mbDual y = Real.exp y :=
  rfl

/-- Derivative of the Maxwell–Boltzmann dual potential, $\eta_*'(y) = \exp(y)$. -/
def mbDualDeriv (y : ℝ) : ℝ :=
  Real.exp y

/-- Definitional unfolding of `mbDualDeriv`. -/
theorem mbDualDeriv_def (y : ℝ) : mbDualDeriv y = Real.exp y :=
  rfl

/-- Pointwise evaluation equation for `mbDualDeriv`. -/
@[grind =]
theorem mbDualDeriv_apply (y : ℝ) : mbDualDeriv y = Real.exp y :=
  rfl

/-- At `z = 1`, `mbEntropy 1 = -1`. -/
@[simp]
theorem mbEntropy_one : mbEntropy 1 = -1 := by
  simp [mbEntropy_def]

/-- At `z = 0`, `mbEntropy 0 = 0`. -/
@[simp]
theorem mbEntropy_zero : mbEntropy 0 = 0 := by
  simp [mbEntropy_def]

/-- `mbDualDeriv y` is always strictly positive. -/
theorem mbDualDeriv_pos (y : ℝ) : 0 < mbDualDeriv y :=
  Real.exp_pos y

/-- Derivative of `mbEntropy` on `(0, ∞)` equals `mbEntropyDeriv`. -/
theorem hasDerivAt_mbEntropy {z : ℝ} (hz : 0 < z) :
    HasDerivAt mbEntropy (mbEntropyDeriv z) z := by
  have h1 : HasDerivAt (fun w ↦ w * Real.log w) (1 * Real.log z + z * z⁻¹) z :=
    (hasDerivAt_id z).mul (Real.hasDerivAt_log hz.ne')
  have h2 := h1.sub (hasDerivAt_id z)
  have hval : 1 * Real.log z + z * z⁻¹ - 1 = mbEntropyDeriv z := by
    rw [one_mul, mul_inv_cancel₀ hz.ne', add_sub_cancel_right, mbEntropyDeriv_def]
  change HasDerivAt (fun w ↦ w * Real.log w - w) (mbEntropyDeriv z) z
  rw [← hval]
  exact h2

/-- Ordinary derivative of `mbEntropy` on `(0, ∞)` equals `mbEntropyDeriv`. -/
theorem deriv_mbEntropy {z : ℝ} (hz : 0 < z) : deriv mbEntropy z = mbEntropyDeriv z :=
  (hasDerivAt_mbEntropy hz).deriv

/-- Derivative of `mbEntropyDeriv` on `(0, ∞)` equals `z⁻¹`. -/
theorem hasDerivAt_mbEntropyDeriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt mbEntropyDeriv z⁻¹ z :=
  Real.hasDerivAt_log hz.ne'

/-- Derivative of `mbDual` equals `mbDualDeriv`. -/
theorem hasDerivAt_mbDual (y : ℝ) : HasDerivAt mbDual (mbDualDeriv y) y :=
  Real.hasDerivAt_exp y

/-- `mbEntropyDeriv` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_mbEntropyDeriv : StrictMonoOn mbEntropyDeriv (Set.Ioi 0) :=
  fun _ ha _ _ hab ↦ Real.log_lt_log ha hab

/-- `mbEntropy` is continuous on `(0, ∞)`. -/
theorem continuousOn_mbEntropy : ContinuousOn mbEntropy (Set.Ioi 0) := by
  intro z hz
  exact ((continuousAt_id.mul (Real.continuousAt_log (ne_of_gt hz))).sub
    continuousAt_id).continuousWithinAt

/-- `mbEntropyDeriv` is continuous on `(0, ∞)`. -/
theorem continuousOn_mbEntropyDeriv : ContinuousOn mbEntropyDeriv (Set.Ioi 0) := by
  intro z hz
  exact (Real.continuousAt_log (ne_of_gt hz)).continuousWithinAt

/-- `mbEntropy` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_mbEntropy : StrictConvexOn ℝ (Set.Ioi 0) mbEntropy := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) continuousOn_mbEntropy fun z hz ↦ ?_
  have h1 : ∀ w ∈ Set.Ioi (0 : ℝ), deriv mbEntropy w = Real.log w := fun w hw ↦ by
    rw [deriv_mbEntropy hw, mbEntropyDeriv_def]
  have h2 : deriv (deriv mbEntropy) z = z⁻¹ := by
    have hev : deriv mbEntropy =ᶠ[nhds z] Real.log :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hz) h1
    rw [hev.deriv_eq]
    exact (Real.hasDerivAt_log (ne_of_gt hz)).deriv
  rw [Function.iterate_succ_apply', Function.iterate_one, h2]
  exact inv_pos.2 hz

/-- Left inversion $\eta'(\eta_*'(y)) = y$. -/
@[simp]
theorem mbEntropyDeriv_mbDualDeriv (y : ℝ) : mbEntropyDeriv (mbDualDeriv y) = y :=
  Real.log_exp y

/-- Right inversion $\eta_*'(\eta'(z)) = z$ for `0 < z`. -/
@[simp]
theorem mbDualDeriv_mbEntropyDeriv {z : ℝ} (hz : 0 < z) :
    mbDualDeriv (mbEntropyDeriv z) = z :=
  Real.exp_log hz

/-- Legendre identity $\eta(\eta_*'(y)) + \eta_*(y) = y\,\eta_*'(y)$. -/
theorem mbEntropy_mbDualDeriv_add_mbDual (y : ℝ) :
    mbEntropy (mbDualDeriv y) + mbDual y = y * mbDualDeriv y := by
  simp only [mbEntropy_def, mbDual_def, mbDualDeriv_def, Real.log_exp]
  ring

private lemma mbEntropy_sub_fenchel_eq {y z : ℝ} (hz : 0 < z) :
    mbEntropy z - (y * z - mbDual y) =
      z * (Real.exp (y - Real.log z) - (y - Real.log z + 1)) := by
  have hexp : z * Real.exp (y - Real.log z) = Real.exp y := by
    rw [Real.exp_sub, Real.exp_log hz]
    field_simp [hz.ne']
  rw [mbEntropy_def, mbDual_def, mul_sub, hexp]
  ring

/-- **Fenchel–Young inequality** for the Maxwell–Boltzmann entropy pair:
for all $y \in \mathbb{R}$ and $z > 0$, $y z - \eta_*(y) \le \eta(z)$. -/
theorem mb_fenchel_young (y : ℝ) {z : ℝ} (hz : 0 < z) :
    y * z - mbDual y ≤ mbEntropy z := by
  have hdiff := mbEntropy_sub_fenchel_eq (y := y) hz
  have hexp : 0 ≤ Real.exp (y - Real.log z) - (y - Real.log z + 1) :=
    sub_nonneg.2 (Real.add_one_le_exp _)
  linarith [mul_nonneg hz.le hexp]

/-- Strict Fenchel–Young inequality when $z \ne \eta_*'(y)$. -/
theorem mb_fenchel_young_lt {y z : ℝ} (hz : 0 < z) (hne : z ≠ mbDualDeriv y) :
    y * z - mbDual y < mbEntropy z := by
  have hdiff := mbEntropy_sub_fenchel_eq (y := y) hz
  have harg_ne : y - Real.log z ≠ 0 := by
    intro h0
    apply hne
    have hlog : Real.log z = y := by linarith
    rw [mbDualDeriv_def, ← hlog, Real.exp_log hz]
  have hexp : 0 < Real.exp (y - Real.log z) - (y - Real.log z + 1) :=
    sub_pos.2 (Real.add_one_lt_exp harg_ne)
  linarith [mul_pos hz hexp]

/-- **Fenchel–Young equality characterization**: for $z > 0$, $y z - \eta_*(y) = \eta(z)$ if and
only if $z = \eta_*'(y)$. -/
theorem mb_fenchel_young_eq_iff {y z : ℝ} (hz : 0 < z) :
    y * z - mbDual y = mbEntropy z ↔ z = mbDualDeriv y := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    exact (mb_fenchel_young_lt hz hne).ne heq
  · subst h
    have hadd := mbEntropy_mbDualDeriv_add_mbDual y
    linarith

/-- Exact `EReal` Legendre–Fenchel conjugate of `mbDual` at $z > 0$ equals `mbEntropy z`. -/
theorem fenchelConjugate_mbDual_eq {z : ℝ} (hz : 0 < z) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun y : ℝ ↦ (mbDual y : EReal)) z =
      (mbEntropy z : EReal) := by
  have hgrad : gradient mbDual (Real.log z) = z := by
    rw [gradient_eq_deriv', (hasDerivAt_mbDual _).deriv, mbDualDeriv_def, Real.exp_log hz]
  have heq := (strictConvexOn_exp.fenchelConjugate_eq_iff_gradient_eq
    (Real.differentiable_exp (Real.log z))).2 hgrad
  simpa only [mbDual_def, mbEntropy_def, RCLike.inner_apply, conj_trivial, Real.exp_log hz,
    mul_comm z (Real.log z)] using heq

/-- Real-valued Legendre–Fenchel conjugate of `mbDual` at $z > 0$ equals `mbEntropy z`. -/
theorem fenchelConjugate_mbDual_toReal_eq {z : ℝ} (hz : 0 < z) :
    (TauCeti.fenchelConjugate (innerₗ ℝ) (fun y : ℝ ↦ (mbDual y : EReal)) z).toReal =
      mbEntropy z := by
  rw [fenchelConjugate_mbDual_eq hz, EReal.toReal_coe]

/-- Exact `EReal` Legendre–Fenchel conjugate of `mbEntropy` (extended by `⊤` outside `(0, ∞)`)
equals `mbDual y`. -/
theorem fenchelConjugate_mbEntropy_eq (y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun z : ℝ ↦ if 0 < z then (mbEntropy z : EReal) else ⊤) y =
      (mbDual y : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun z ↦ ?_
    by_cases hz : 0 < z
    · simp only [hz, ite_true, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [mb_fenchel_young y hz]
    · simp [hz]
  · refine le_iSup_of_le (mbDualDeriv y) ?_
    simp only [mbDualDeriv_pos y, ite_true, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [mbEntropy_mbDualDeriv_add_mbDual y]

end MaxwellBoltzmannEntropy

/-! ### 4. Moment system, realizable moments, and minimal-entropy ($M_N$) closure -/

section MomentsAndRealizability

/-- $(N + 1)$-dimensional Euclidean moment space $\mathbb{R}^{N+1}$. -/
abbrev MomentSpace (N : ℕ) : Type := EuclideanSpace ℝ (Fin (N + 1))

variable {V : Type*} [MeasurableSpace V] {N : ℕ}

/-- Moment vector $\langle m g \rangle = \int_M g(v)\,m(v)\,d\mu(v) \in \mathbb{R}^{N+1}$. -/
def momentVec (μ : Measure V) (M : Set V) (m : V → MomentSpace N) (g : V → ℝ) :
    MomentSpace N := ∫ v in M, g v • m v ∂μ
theorem momentVec_def (μ : Measure V) (M : Set V) (m : V → MomentSpace N) (g : V → ℝ) :
    momentVec μ M m g = ∫ v in M, g v • m v ∂μ := rfl
@[grind =] theorem momentVec_apply (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (g : V → ℝ) : momentVec μ M m g = ∫ v in M, g v • m v ∂μ := rfl
@[simp] theorem momentVec_zero (μ : Measure V) (M : Set V) (m : V → MomentSpace N) :
    momentVec μ M m 0 = 0 := by simp [momentVec_def]
@[simp] theorem momentVec_empty (μ : Measure V) (m : V → MomentSpace N) (g : V → ℝ) :
    momentVec μ ∅ m g = 0 := by simp [momentVec_def]
@[simp] theorem momentVec_zero_measure (M : Set V) (m : V → MomentSpace N) (g : V → ℝ) :
    momentVec (0 : Measure V) M m g = 0 := by simp [momentVec_def]
/-- Scalar homogeneity of `momentVec`. -/
theorem momentVec_smul (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (c : ℝ) (g : V → ℝ) :
    momentVec μ M m (fun v ↦ c * g v) = c • momentVec μ M m g := by
  simp only [momentVec_def, mul_smul]; exact integral_smul c (fun v ↦ g v • m v)

/-- Additivity of `momentVec` for integrable functions. -/
theorem momentVec_add {μ : Measure V} {M : Set V} {m : V → MomentSpace N} {g₁ g₂ : V → ℝ}
    (h₁ : IntegrableOn (fun v ↦ g₁ v • m v) M μ)
    (h₂ : IntegrableOn (fun v ↦ g₂ v • m v) M μ) :
    momentVec μ M m (fun v ↦ g₁ v + g₂ v) = momentVec μ M m g₁ + momentVec μ M m g₂ := by
  simp only [momentVec_def, add_smul]; exact integral_add h₁ h₂

/-- Coordinatewise projection of `momentVec μ M m g` equals the integral of `(m v).ofLp i * g v`. -/
theorem momentVec_ofLp_eq {μ : Measure V} {M : Set V} {m : V → MomentSpace N} {g : V → ℝ}
    (hInt : IntegrableOn (fun v ↦ g v • m v) M μ) (i : Fin (N + 1)) :
    (momentVec μ M m g).ofLp i = ∫ v in M, (m v).ofLp i * g v ∂μ := by
  have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hInt
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (momentVec μ M m g) = _
  rw [momentVec_def, ← hcomm]
  exact integral_congr_ae (Eventually.of_forall fun v ↦ by simp [mul_comm])

/-- Inner product identity `⟪α, momentVec μ M m g⟫ = ∫ v in M, ⟪α, m v⟫ * g v ∂μ`. -/
theorem inner_momentVec {μ : Measure V} {M : Set V} {m : V → MomentSpace N} {g : V → ℝ}
    (hInt : IntegrableOn (fun v ↦ g v • m v) M μ) (α : MomentSpace N) :
    ⟪α, momentVec μ M m g⟫_ℝ = ∫ v in M, ⟪α, m v⟫_ℝ * g v ∂μ := by
  have hcomm := (innerSL ℝ α).integral_comp_comm hInt
  change (innerSL ℝ α) (momentVec μ M m g) = _
  rw [momentVec_def, ← hcomm]
  exact integral_congr_ae (Eventually.of_forall fun v ↦ by
    simp only [innerSL_apply_apply, real_inner_smul_right, mul_comm])

/-- General realizable moment set $\mathcal{R}_D$ consisting of moments $\langle m g \rangle$
generated by measurable densities $g : V \to \mathbb{R}$ taking values in $D$ on $M$ with
$g \cdot m \in L^1(M, \mu)$. -/
def realizableSet (μ : Measure V) (M : Set V) (D : Set ℝ) (m : V → MomentSpace N) :
    Set (MomentSpace N) :=
  {u | ∃ g : V → ℝ, Measurable g ∧ (∀ v ∈ M, g v ∈ D) ∧
    IntegrableOn (fun v ↦ g v • m v) M μ ∧ momentVec μ M m g = u}

@[grind =] theorem realizableSet_iff (μ : Measure V) (M : Set V) (D : Set ℝ)
    (m : V → MomentSpace N) (u : MomentSpace N) :
    u ∈ realizableSet μ M D m ↔
      ∃ g : V → ℝ, Measurable g ∧ (∀ v ∈ M, g v ∈ D) ∧
        IntegrableOn (fun v ↦ g v • m v) M μ ∧ momentVec μ M m g = u := Iff.rfl

/-- Maxwell–Boltzmann realizable moment set $\mathcal{R}$ consisting of moments
$\langle m g \rangle$ generated by measurable strictly positive densities on $M$ with finite
mass, moments, and Maxwell–Boltzmann entropy on $M$. -/
def mbRealizableSet (μ : Measure V) (M : Set V) (m : V → MomentSpace N) :
    Set (MomentSpace N) :=
  {u | ∃ g : V → ℝ, Measurable g ∧ (∀ v ∈ M, 0 < g v) ∧
    IntegrableOn (fun v ↦ g v • m v) M μ ∧ IntegrableOn g M μ ∧
    IntegrableOn (fun v ↦ mbEntropy (g v)) M μ ∧ momentVec μ M m g = u}

@[grind =] theorem mbRealizableSet_iff (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (u : MomentSpace N) :
    u ∈ mbRealizableSet μ M m ↔
      ∃ g : V → ℝ, Measurable g ∧ (∀ v ∈ M, 0 < g v) ∧
        IntegrableOn (fun v ↦ g v • m v) M μ ∧ IntegrableOn g M μ ∧
        IntegrableOn (fun v ↦ mbEntropy (g v)) M μ ∧ momentVec μ M m g = u := Iff.rfl

/-- Every Maxwell–Boltzmann realizable moment lies in `realizableSet μ M (Set.Ioi 0) m`. -/
theorem mbRealizableSet_subset_realizableSet (μ : Measure V) (M : Set V)
    (m : V → MomentSpace N) :
    mbRealizableSet μ M m ⊆ realizableSet μ M (Set.Ioi 0) m := by
  rintro u ⟨g, hg_meas, hg_pos, hg_smul, _, _, rfl⟩
  exact ⟨g, hg_meas, fun v hv ↦ hg_pos v hv, hg_smul, rfl⟩

/-- Auxiliary lower-bound entropy inequality for convex combinations on `(0, ∞)`:
$a \eta(z_1) + b \eta(z_2) + a \ln a \, z_1 + b \ln b \, z_2 \le \eta(a z_1 + b z_2)$. -/
private lemma mul_mbEntropy_add_mul_mbEntropy_le {z₁ z₂ a b : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (ha : 0 < a) (hb : 0 < b) :
    a * mbEntropy z₁ + b * mbEntropy z₂ + a * Real.log a * z₁ + b * Real.log b * z₂ ≤
      mbEntropy (a * z₁ + b * z₂) := by
  have haz₁ : 0 < a * z₁ := mul_pos ha hz₁
  have hbz₂ : 0 < b * z₂ := mul_pos hb hz₂
  have h1 : Real.log (a * z₁) ≤ Real.log (a * z₁ + b * z₂) :=
    Real.log_le_log haz₁ (le_add_of_nonneg_right hbz₂.le)
  have h2 : Real.log (b * z₂) ≤ Real.log (a * z₁ + b * z₂) :=
    Real.log_le_log hbz₂ (le_add_of_nonneg_left haz₁.le)
  have hm1 : a * z₁ * Real.log (a * z₁) ≤ a * z₁ * Real.log (a * z₁ + b * z₂) :=
    mul_le_mul_of_nonneg_left h1 haz₁.le
  have hm2 : b * z₂ * Real.log (b * z₂) ≤ b * z₂ * Real.log (a * z₁ + b * z₂) :=
    mul_le_mul_of_nonneg_left h2 hbz₂.le
  rw [Real.log_mul ha.ne' hz₁.ne'] at hm1
  rw [Real.log_mul hb.ne' hz₂.ne'] at hm2
  simp only [mbEntropy_def]
  linarith

/-- The Maxwell–Boltzmann realizable moment set is convex. -/
theorem convex_mbRealizableSet (μ : Measure V) (M : Set V) (m : V → MomentSpace N) :
    Convex ℝ (mbRealizableSet μ M m) := by
  rintro u₁ ⟨g₁, hg₁_meas, hg₁_pos, hg₁_smul, hg₁_int, hg₁_ent, rfl⟩
    u₂ ⟨g₂, hg₂_meas, hg₂_pos, hg₂_smul, hg₂_int, hg₂_ent, rfl⟩ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using ⟨g₂, hg₂_meas, hg₂_pos, hg₂_smul, hg₂_int, hg₂_ent, rfl⟩
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa using ⟨g₁, hg₁_meas, hg₁_pos, hg₁_smul, hg₁_int, hg₁_ent, rfl⟩
  let g : V → ℝ := fun v ↦ a * g₁ v + b * g₂ v
  have hg_meas : Measurable g := (hg₁_meas.const_mul a).add (hg₂_meas.const_mul b)
  have hg_pos : ∀ v ∈ M, 0 < g v := fun v hv ↦
    add_pos (mul_pos ha_pos (hg₁_pos v hv)) (mul_pos hb_pos (hg₂_pos v hv))
  have hg_smul : IntegrableOn (fun v ↦ g v • m v) M μ := by
    have heq : (fun v ↦ g v • m v) = fun v ↦ a • (g₁ v • m v) + b • (g₂ v • m v) := by
      ext v; dsimp only [g]; rw [add_smul, mul_smul, mul_smul]
    rw [heq]
    exact (hg₁_smul.smul a).add (hg₂_smul.smul b)
  have hg_int : IntegrableOn g M μ := (hg₁_int.const_mul a).add (hg₂_int.const_mul b)
  have hg_ent : IntegrableOn (fun v ↦ mbEntropy (g v)) M μ := by
    let L : V → ℝ := fun v ↦ a * mbEntropy (g₁ v) + b * mbEntropy (g₂ v) +
      a * Real.log a * g₁ v + b * Real.log b * g₂ v
    let U : V → ℝ := fun v ↦ a * mbEntropy (g₁ v) + b * mbEntropy (g₂ v)
    have hL_int : IntegrableOn L M μ :=
      (((hg₁_ent.const_mul a).add (hg₂_ent.const_mul b)).add
        (hg₁_int.const_mul (a * Real.log a))).add (hg₂_int.const_mul (b * Real.log b))
    have hU_int : IntegrableOn U M μ := (hg₁_ent.const_mul a).add (hg₂_ent.const_mul b)
    have hbound_int : IntegrableOn (fun v ↦ ‖L v‖ + ‖U v‖) M μ := hL_int.norm.add hU_int.norm
    have hmeas_ent : AEStronglyMeasurable (fun v ↦ mbEntropy (g v)) (μ.restrict M) :=
      ((hg_meas.mul (Real.measurable_log.comp hg_meas)).sub hg_meas).aestronglyMeasurable
    refine hbound_int.mono' hmeas_ent ?_
    have hae : ∀ᵐ v ∂(μ.restrict M), 0 < g₁ v ∧ 0 < g₂ v := by
      have hS_meas : MeasurableSet {v : V | 0 < g₁ v ∧ 0 < g₂ v} :=
        (measurableSet_lt measurable_const hg₁_meas).inter
          (measurableSet_lt measurable_const hg₂_meas)
      rw [ae_iff, show {a : V | ¬(0 < g₁ a ∧ 0 < g₂ a)} = {v : V | 0 < g₁ v ∧ 0 < g₂ v}ᶜ from
        rfl, Measure.restrict_apply hS_meas.compl]
      have hemp : {v : V | 0 < g₁ v ∧ 0 < g₂ v}ᶜ ∩ M = ∅ := by
        ext v
        simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false,
          not_and]
        intro hnot hv
        exact (hnot (hg₁_pos v hv)) (hg₂_pos v hv)
      rw [hemp, measure_empty]
    filter_upwards [hae] with v ⟨hv₁, hv₂⟩
    have hlow : L v ≤ mbEntropy (g v) :=
      mul_mbEntropy_add_mul_mbEntropy_le hv₁ hv₂ ha_pos hb_pos
    have hupp : mbEntropy (g v) ≤ U v := by
      have hconv := strictConvexOn_mbEntropy.convexOn.2 (mem_Ioi.2 hv₁) (mem_Ioi.2 hv₂)
        ha_pos.le hb_pos.le hab
      simpa only [smul_eq_mul, g, U] using hconv
    rw [Real.norm_eq_abs, abs_le]
    have hL_le : -(|L v| + |U v|) ≤ L v := by linarith [neg_abs_le (L v), abs_nonneg (U v)]
    have hU_le : U v ≤ |L v| + |U v| := by linarith [le_abs_self (U v), abs_nonneg (L v)]
    simp only [Real.norm_eq_abs]
    exact ⟨hL_le.trans hlow, hupp.trans hU_le⟩
  refine ⟨g, hg_meas, hg_pos, hg_smul, hg_int, hg_ent, ?_⟩
  have heq : (fun v ↦ g v • m v) = fun v ↦ a • (g₁ v • m v) + b • (g₂ v • m v) := by
    ext v; dsimp only [g]; rw [add_smul, mul_smul, mul_smul]
  have hadd : (∫ v in M, a • (g₁ v • m v) + b • (g₂ v • m v) ∂μ) =
      (∫ v in M, a • (g₁ v • m v) ∂μ) + (∫ v in M, b • (g₂ v • m v) ∂μ) :=
    integral_add (hg₁_smul.smul a) (hg₂_smul.smul b)
  rw [momentVec_def, heq, hadd, integral_smul a (fun v ↦ g₁ v • m v),
    integral_smul b (fun v ↦ g₂ v • m v)]
  rfl

/-- Positive cone invariance of `mbRealizableSet`: if $c > 0$ and $u \in \mathcal{R}$, then
$c \cdot u \in \mathcal{R}$. -/
theorem smul_mem_mbRealizableSet (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    {c : ℝ} (hc : 0 < c) {u : MomentSpace N} (hu : u ∈ mbRealizableSet μ M m) :
    c • u ∈ mbRealizableSet μ M m := by
  obtain ⟨g₁, hg₁_meas, hg₁_pos, hg₁_smul, hg₁_int, hg₁_ent, rfl⟩ := hu
  let g : V → ℝ := fun v ↦ c * g₁ v
  have hg_meas : Measurable g := hg₁_meas.const_mul c
  have hg_pos : ∀ v ∈ M, 0 < g v := fun v hv ↦ mul_pos hc (hg₁_pos v hv)
  have hg_smul : IntegrableOn (fun v ↦ g v • m v) M μ := by
    have heq : (fun v ↦ g v • m v) = fun v ↦ c • (g₁ v • m v) := by
      ext v; dsimp only [g]; rw [mul_smul]
    rw [heq]
    exact hg₁_smul.smul c
  have hg_int : IntegrableOn g M μ := hg₁_int.const_mul c
  have hg_ent : IntegrableOn (fun v ↦ mbEntropy (g v)) M μ := by
    have hS_meas : MeasurableSet {v : V | 0 < g₁ v} := measurableSet_lt measurable_const hg₁_meas
    have hae : ∀ᵐ v ∂(μ.restrict M), 0 < g₁ v := by
      rw [ae_iff, show {a : V | ¬0 < g₁ a} = {v : V | 0 < g₁ v}ᶜ from rfl,
        Measure.restrict_apply hS_meas.compl]
      have hemp : {v : V | 0 < g₁ v}ᶜ ∩ M = ∅ := by
        ext v; simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false,
          iff_false]
        exact fun ⟨hnot, hv⟩ ↦ hnot (hg₁_pos v hv)
      rw [hemp, measure_empty]
    have h_eq : (fun v ↦ mbEntropy (g v)) =ᵐ[μ.restrict M]
        fun v ↦ c * mbEntropy (g₁ v) + c * Real.log c * g₁ v := by
      filter_upwards [hae] with v hv
      simp only [g, mbEntropy_def, Real.log_mul hc.ne' hv.ne']
      ring
    have hint_rhs : IntegrableOn (fun v ↦ c * mbEntropy (g₁ v) + c * Real.log c * g₁ v) M μ :=
      (hg₁_ent.const_mul c).add (hg₁_int.const_mul (c * Real.log c))
    exact hint_rhs.congr h_eq.symm
  refine ⟨g, hg_meas, hg_pos, hg_smul, hg_int, hg_ent, ?_⟩
  exact momentVec_smul μ M m c g₁

end MomentsAndRealizability

end Papers.arxiv_2106_09445

end
