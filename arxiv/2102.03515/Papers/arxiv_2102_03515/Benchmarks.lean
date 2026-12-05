module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Langer, Olaf Steinbach, Huidong
   Yang, "Robust discretization and solvers for elliptic optimal control problems with energy
   regularization", arXiv:2102.03515, https://arxiv.org/abs/2102.03515. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03515.OptimalControl
public import Papers.arxiv_2102_03515.Preconditioners
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import PaperLib.Analysis.ConvexPolyhedronSobolev.BoxRegularity
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.DoublePhase.ShrinkingMollifier
import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative

/-!
# Benchmark Problems on the Unit Cube and Subsection 4.1 Adjoint Note

This module formalizes the three numerical benchmark configurations on the unit cube
`Ω = (0, 1)³` from Section 4 (`\section{Numerical experiments}`, lines 632–1050 of
`arXiv:2102.03515v1`), the Subsection 4.1 adjoint-state formula counterexample and repaired
statement, exact Sobolev and non-membership characterizations of all three targets, and a joint
intended-domain non-vacuity witness linking the continuous PDE optimal control theory
(`OptimalControl.lean`), polyhedral `H²` regularity (`BoxRegularity`), and genuine `Fin 2`
Galerkin reaction-diffusion preconditioner matrices (`Preconditioners.lean`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2102_03515.unitCube`: the computational domain `Ω = (0, 1)³` represented as
  `TauCeti.polyhedronBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ)`, with nonemptiness, boundedness, and
  boundary-face characterization `frontier_unitCube_subset`.
* `Papers.arxiv_2102_03515.smoothTarget`, `Papers.arxiv_2102_03515.smoothState`,
  `Papers.arxiv_2102_03515.smoothAdjoint`, `Papers.arxiv_2102_03515.smoothControl`: the
  manufactured smooth trigonometric solution family of Subsection 4.1
  (``), their smoothness, homogeneous Dirichlet boundary conditions,
  strong PDE identities (`\eqref{eq:state}`, `\eqref{eq:sigular}`, `\eqref{eq:adjoint}`,
  `\eqref{eq:grad}`), Sobolev realizations `smoothTargetWkp ∈ H¹₀(Ω) ∩ H²(Ω)` and
  `smoothStateW1p0 = continuousState`, and `weakNegLaplacian_continuousState_smoothTarget`
  matching `-Δ u_ρ` with `dirichletForcing` of `smoothControl`.
* `Papers.arxiv_2102_03515.smoothAdjoint_displayed_formula_erratum_counterexample`: explicit
  counterexample at `ρ = 2` and `x₀ = (1/2, 1/2, 1/2)` showing that the displayed adjoint formula
  in lines 667–669 violates `p_ρ + ρ u_ρ = 0` (`\eqref{eq:grad}`), alongside the repaired formula
  `p_ρ(x) = -(ρ / (3 ρ π² + 1)) sin(π x₁) sin(π x₂) sin(π x₃) = -ρ u_ρ(x)`.
* `Papers.arxiv_2102_03515.discontinuousTarget` and
  `Papers.arxiv_2102_03515.not_exists_wkp_two_discontinuousTarget`: the piecewise-constant
  discontinuous target of Subsection 4.2 (``), in `L²(Ω)` but
  discontinuous at `(1/4, 1/2, 1/2)` and admitting no `H²(Ω)` representative.
* `Papers.arxiv_2102_03515.nonHomogTarget`, `Papers.arxiv_2102_03515.nonHomogTargetWkp`, and
  `Papers.arxiv_2102_03515.nonHomogTargetW1p_notMem_w1p0`: the smooth non-homogeneous boundary
  target of Subsection 4.3 (``), lying in `H²(Ω)` yet equal
  to `1` on `∂Ω` and hence outside `H¹₀(Ω)`.
* `Papers.arxiv_2102_03515.exists_intendedDomain_unitCube_joint_witness`: joint intended-domain
  non-vacuity witness on `Ω = (0, 1)³` at `ρ = 1 / 4 ∈ (0, 1]` with genuine `Fin 2` Galerkin
  stiffness and mass matrices from linearly independent `H¹₀(Ω)` eigenmodes.

## Source correspondence

* Section 4 (``, line 634): `unitCube`.
* Subsection 4.1 (``, lines 651–675): `smoothTarget`, `smoothState`,
  `smoothAdjoint`, `smoothControl`, `neg_laplacian_smoothState`,
  `reactionDiffusion_smoothState`, `neg_laplacian_smoothAdjoint`,
  `smoothAdjoint_add_mul_smoothState`, `smoothTargetWkp`, `smoothTargetWkp_mem_w1p0`,
  `smoothStateW1p0_eq_continuousState`, `smoothControl_memLp`,
  `weakNegLaplacian_continuousState_smoothTarget`.
* Subsection 4.2 (``, lines 835–842, line 637):
  `discontinuousTarget`, `discontinuousTarget_memLp`, `not_continuousAt_discontinuousTarget`,
  `not_exists_wkp_two_discontinuousTarget`.
* Subsection 4.3 (``, lines 950–964): `nonHomogTarget`,
  `nonHomogTarget_contDiff`, `nonHomogTarget_eq_one_of_mem_frontier`, `nonHomogTarget_memLp`,
  `nonHomogTargetWkp`, `nonHomogTargetW1p_notMem_w1p0`.

## Formalization notes

* Subsection 4.1 (`precondreactiondiff.tex`, lines 667–669): the displayed adjoint formula writes
  `p_ρ(x) = -u_ρ(x) / (ρ (3 ρ π² + 1)) = -(1 / (ρ (3 ρ π² + 1))) sin(π x₁) sin(π x₂) sin(π x₃)`,
  which disagrees with the gradient optimality condition `p_ρ + ρ u_ρ = 0` (`\eqref{eq:grad}`)
  whenever `ρ ≠ 1` (and whose two printed expressions differ whenever `ρ ≠ 0`). Formalized in
  `displayedAdjoint` and `smoothAdjoint_displayed_formula_erratum_counterexample`, with the
  repaired formula `smoothAdjoint ρ x = -(ρ / (3 * ρ * Real.pi ^ 2 + 1)) * smoothTarget x`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_03515

open Bornology Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Real Topology

/-! ### Section 4: Unit cube computational domain (``, line 634) -/

section UnitCube

/-- The unit cube computational domain `Ω = (0, 1)³ ⊂ ℝ³` (``, line 634). -/
@[expose]
def unitCube : Opens (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.polyhedronBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ)

/-- Definitional expansion of `unitCube`. -/
theorem unitCube_def : unitCube = TauCeti.polyhedronBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) := rfl

/-- Coordinate characterization of membership in `unitCube = (0, 1)³`. -/
@[simp, grind =]
theorem mem_unitCube_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unitCube ↔ ∀ m : Fin 3, 0 < x m ∧ x m < 1 :=
  Iff.rfl

/-- `unitCube` is nonempty. -/
theorem unitCube_nonempty : (unitCube : Set (EuclideanSpace ℝ (Fin 3))).Nonempty :=
  TauCeti.nonempty_polyhedronBox fun _ => zero_lt_one

/-- `unitCube` is bounded in `ℝ³`. -/
theorem unitCube_isBounded : Bornology.IsBounded (unitCube : Set (EuclideanSpace ℝ (Fin 3))) :=
  TauCeti.isBounded_polyhedronBox 0 1

/-- Every point on the topological boundary `∂((0, 1)³)` has at least one coordinate equal to `0`
or `1`. -/
theorem frontier_unitCube_subset :
    frontier (unitCube : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      {x | ∃ m : Fin 3, x m = 0 ∨ x m = 1} := by
  intro x hx
  have hcl : closure (unitCube : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      {z : EuclideanSpace ℝ (Fin 3) | ∀ m : Fin 3, 0 ≤ z m ∧ z m ≤ 1} := by
    refine closure_minimal (fun z hz m => ⟨(hz m).1.le, (hz m).2.le⟩) ?_
    have heq : {z : EuclideanSpace ℝ (Fin 3) | ∀ m : Fin 3, 0 ≤ z m ∧ z m ≤ 1} =
        ⋂ m : Fin 3, {z : EuclideanSpace ℝ (Fin 3) | 0 ≤ z m ∧ z m ≤ 1} := by ext z; simp
    rw [heq]
    exact isClosed_iInter fun m =>
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ m)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ m) continuous_const)
  rw [unitCube.isOpen.frontier_eq] at hx
  have hx_le := hcl hx.1
  have hx_not : ¬∀ m : Fin 3, 0 < x m ∧ x m < 1 := hx.2
  push Not at hx_not
  obtain ⟨m, hm⟩ := hx_not
  refine ⟨m, ?_⟩
  by_cases h1 : 0 < x m
  · exact Or.inr (le_antisymm (hx_le m).2 (hm h1))
  · exact Or.inl (le_antisymm (not_lt.1 h1) (hx_le m).1)

end UnitCube

/-! ### Subsection 4.1: Smooth target (``, lines 651–675) -/

section SmoothTarget

/-- Smooth target state `uBar(x) = sin(π x₁) sin(π x₂) sin(π x₃)` (``,
lines 653–657). -/
@[expose]
def smoothTarget (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2)

/-- Definitional expansion of `smoothTarget`. -/
theorem smoothTarget_def :
    smoothTarget = fun x : EuclideanSpace ℝ (Fin 3) =>
      Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2) := rfl

/-- Pointwise evaluation of `smoothTarget`. -/
@[simp, grind =]
theorem smoothTarget_apply (x : EuclideanSpace ℝ (Fin 3)) :
    smoothTarget x =
      Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2) := rfl

/-- Exact continuous optimal state `u_ρ(x) = (3 ρ π² + 1)⁻¹ sin(π x₁) sin(π x₂) sin(π x₃)`
(lines 659–663). -/
@[expose]
def smoothState (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (3 * ρ * Real.pi ^ 2 + 1)⁻¹ * smoothTarget x

/-- Definitional expansion of `smoothState`. -/
theorem smoothState_def (ρ : ℝ) :
    smoothState ρ = fun x : EuclideanSpace ℝ (Fin 3) =>
      (3 * ρ * Real.pi ^ 2 + 1)⁻¹ * smoothTarget x := rfl

/-- Pointwise evaluation of `smoothState`. -/
@[simp, grind =]
theorem smoothState_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    smoothState ρ x = (3 * ρ * Real.pi ^ 2 + 1)⁻¹ * smoothTarget x := rfl

/-- Repaired exact continuous adjoint state `p_ρ(x) = -ρ u_ρ(x) = -(ρ / (3 ρ π² + 1)) uBar(x)`
satisfying `\eqref{eq:adjoint}` and `\eqref{eq:grad}`. -/
@[expose]
def smoothAdjoint (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(ρ / (3 * ρ * Real.pi ^ 2 + 1)) * smoothTarget x

/-- Definitional expansion of `smoothAdjoint`. -/
theorem smoothAdjoint_def (ρ : ℝ) :
    smoothAdjoint ρ = fun x : EuclideanSpace ℝ (Fin 3) =>
      -(ρ / (3 * ρ * Real.pi ^ 2 + 1)) * smoothTarget x := rfl

/-- Pointwise evaluation of `smoothAdjoint`. -/
@[simp, grind =]
theorem smoothAdjoint_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    smoothAdjoint ρ x = -(ρ / (3 * ρ * Real.pi ^ 2 + 1)) * smoothTarget x := rfl

/-- Exact continuous optimal control `z_ρ(x) = (3 π² / (3 ρ π² + 1)) sin(π x₁) sin(π x₂) sin(π x₃)`
(lines 671–675). -/
@[expose]
def smoothControl (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (3 * Real.pi ^ 2 / (3 * ρ * Real.pi ^ 2 + 1)) * smoothTarget x

/-- Definitional expansion of `smoothControl`. -/
theorem smoothControl_def (ρ : ℝ) :
    smoothControl ρ = fun x : EuclideanSpace ℝ (Fin 3) =>
      (3 * Real.pi ^ 2 / (3 * ρ * Real.pi ^ 2 + 1)) * smoothTarget x := rfl

/-- Pointwise evaluation of `smoothControl`. -/
@[simp, grind =]
theorem smoothControl_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    smoothControl ρ x = (3 * Real.pi ^ 2 / (3 * ρ * Real.pi ^ 2 + 1)) * smoothTarget x := rfl

/-- `smoothTarget` is infinitely differentiable on `ℝ³`. -/
theorem smoothTarget_contDiff : ContDiff ℝ ⊤ smoothTarget := by
  have hc : ∀ m : Fin 3, ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) => x m) :=
    fun m => (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff
  rw [smoothTarget_def]
  fun_prop

/-- `smoothState ρ` is infinitely differentiable on `ℝ³`. -/
theorem smoothState_contDiff (ρ : ℝ) : ContDiff ℝ ⊤ (smoothState ρ) := by
  rw [smoothState_def]
  exact contDiff_const.mul smoothTarget_contDiff

/-- `smoothAdjoint ρ` is infinitely differentiable on `ℝ³`. -/
theorem smoothAdjoint_contDiff (ρ : ℝ) : ContDiff ℝ ⊤ (smoothAdjoint ρ) := by
  rw [smoothAdjoint_def]
  exact contDiff_const.mul smoothTarget_contDiff

/-- `smoothControl ρ` is infinitely differentiable on `ℝ³`. -/
theorem smoothControl_contDiff (ρ : ℝ) : ContDiff ℝ ⊤ (smoothControl ρ) := by
  rw [smoothControl_def]
  exact contDiff_const.mul smoothTarget_contDiff

/-- `smoothTarget` vanishes identically on `∂((0, 1)³)`. -/
theorem smoothTarget_eq_zero_of_mem_frontier {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier (unitCube : Set (EuclideanSpace ℝ (Fin 3)))) :
    smoothTarget x = 0 := by
  obtain ⟨m, hm | hm⟩ := frontier_unitCube_subset hx
  · fin_cases m <;> dsimp at hm <;> simp [smoothTarget_apply, hm]
  · fin_cases m <;> dsimp at hm <;> simp [smoothTarget_apply, hm]

/-- `smoothState ρ` vanishes identically on `∂((0, 1)³)`. -/
theorem smoothState_eq_zero_of_mem_frontier (ρ : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier (unitCube : Set (EuclideanSpace ℝ (Fin 3)))) :
    smoothState ρ x = 0 := by
  rw [smoothState_apply, smoothTarget_eq_zero_of_mem_frontier hx, mul_zero]

/-- `smoothAdjoint ρ` vanishes identically on `∂((0, 1)³)`. -/
theorem smoothAdjoint_eq_zero_of_mem_frontier (ρ : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier (unitCube : Set (EuclideanSpace ℝ (Fin 3)))) :
    smoothAdjoint ρ x = 0 := by
  rw [smoothAdjoint_apply, smoothTarget_eq_zero_of_mem_frontier hx, mul_zero]

/-- `smoothControl ρ` vanishes identically on `∂((0, 1)³)`. -/
theorem smoothControl_eq_zero_of_mem_frontier (ρ : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier (unitCube : Set (EuclideanSpace ℝ (Fin 3)))) :
    smoothControl ρ x = 0 := by
  rw [smoothControl_apply, smoothTarget_eq_zero_of_mem_frontier hx, mul_zero]

private def prodSin (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sin (a * x 0) * Real.sin (b * x 1) * Real.sin (c * x 2)

private lemma prodSin_contDiff (a b c : ℝ) : ContDiff ℝ ⊤ (prodSin a b c) := by
  have hc : ∀ m : Fin 3, ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) => x m) :=
    fun m => (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff
  change ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) =>
    Real.sin (a * x 0) * Real.sin (b * x 1) * Real.sin (c * x 2))
  fun_prop

private lemma hasDerivAt_sin_mul (k s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (k * t)) (k * Real.cos (k * s)) s := by
  convert ((hasDerivAt_id' s).const_mul k).sin using 1
  ring

private lemma hasDerivAt_mul_cos_mul (k s : ℝ) :
    HasDerivAt (fun t : ℝ => k * Real.cos (k * t)) (-(k ^ 2) * Real.sin (k * s)) s := by
  convert (((hasDerivAt_id' s).const_mul k).cos).const_mul k using 1
  ring

private lemma hasDerivAt_basisLine (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    (EuclideanSpace.basisFun (Fin 3) ℝ i)).const_add y

private lemma hasDerivAt_coordShift (s : ℝ) : HasDerivAt (fun t : ℝ => s + t) 1 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).const_add s

private lemma fderiv_prodSin_basis (a b c : ℝ) (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (prodSin a b c) y (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      match i with
      | 0 => a * Real.cos (a * y 0) * Real.sin (b * y 1) * Real.sin (c * y 2)
      | 1 => Real.sin (a * y 0) * (b * Real.cos (b * y 1)) * Real.sin (c * y 2)
      | 2 => Real.sin (a * y 0) * Real.sin (b * y 1) * (c * Real.cos (c * y 2)) := by
  have hcomp1 := HasFDerivAt.comp_hasDerivAt_of_eq 0
    ((prodSin_contDiff a b c).differentiable (by simp) y).hasFDerivAt
    (hasDerivAt_basisLine y i) (by simp)
  fin_cases i
  · have hcomp2 := ((HasDerivAt.comp_of_eq 0 (hasDerivAt_sin_mul a (y 0))
      (hasDerivAt_coordShift (y 0)) (by simp)).mul_const
      (Real.sin (b * y 1))).mul_const (Real.sin (c * y 2))
    rw [mul_one] at hcomp2
    refine (hcomp1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).unique hcomp2
    simp [prodSin, EuclideanSpace.basisFun_apply]
  · have hcomp2 := ((HasDerivAt.comp_of_eq 0 (hasDerivAt_sin_mul b (y 1))
      (hasDerivAt_coordShift (y 1)) (by simp)).const_mul
      (Real.sin (a * y 0))).mul_const (Real.sin (c * y 2))
    rw [mul_one] at hcomp2
    refine (hcomp1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).unique hcomp2
    simp [prodSin, EuclideanSpace.basisFun_apply]
  · have hcomp2 := (HasDerivAt.comp_of_eq 0 (hasDerivAt_sin_mul c (y 2))
      (hasDerivAt_coordShift (y 2)) (by simp)).const_mul
      (Real.sin (a * y 0) * Real.sin (b * y 1))
    rw [mul_one] at hcomp2
    refine (hcomp1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).unique hcomp2
    simp [prodSin, EuclideanSpace.basisFun_apply]

private lemma laplacian_prodSin (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (prodSin a b c) x = -(a ^ 2 + b ^ 2 + c ^ 2) * prodSin a b c x := by
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ (prodSin a b c)) x :=
    (((prodSin_contDiff a b c).of_le (by norm_num) : ContDiff ℝ 2 _).fderiv_right (m := 1)
      (by norm_num)).differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hdf2,
    Fin.sum_univ_three]
  have hdir : ∀ i : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ (prodSin a b c) y (EuclideanSpace.basisFun (Fin 3) ℝ i)) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      -(match i with | 0 => a ^ 2 | 1 => b ^ 2 | 2 => c ^ 2) * prodSin a b c x := by
    intro i
    have hcomp1 := HasFDerivAt.comp_hasDerivAt_of_eq 0
      (hdf2.clm_apply (differentiableAt_const (EuclideanSpace.basisFun (Fin 3) ℝ i))).hasFDerivAt
      (hasDerivAt_basisLine x i) (by simp)
    fin_cases i
    · have hcomp2 := ((HasDerivAt.comp_of_eq 0 (hasDerivAt_mul_cos_mul a (x 0))
        (hasDerivAt_coordShift (x 0)) (by simp)).mul_const
        (Real.sin (b * x 1))).mul_const (Real.sin (c * x 2))
      rw [mul_one] at hcomp2
      have huniq := (hcomp1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).unique hcomp2
      · rw [huniq]; simp only [prodSin]; ring
      · change _ = fderiv ℝ (prodSin a b c) (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 0)
          (EuclideanSpace.basisFun (Fin 3) ℝ 0)
        rw [fderiv_prodSin_basis a b c 0]; simp [EuclideanSpace.basisFun_apply]
    · have hcomp2 := ((HasDerivAt.comp_of_eq 0 (hasDerivAt_mul_cos_mul b (x 1))
        (hasDerivAt_coordShift (x 1)) (by simp)).const_mul
        (Real.sin (a * x 0))).mul_const (Real.sin (c * x 2))
      rw [mul_one] at hcomp2
      have huniq := (hcomp1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).unique hcomp2
      · rw [huniq]; simp only [prodSin]; ring
      · change _ = fderiv ℝ (prodSin a b c) (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 1)
          (EuclideanSpace.basisFun (Fin 3) ℝ 1)
        rw [fderiv_prodSin_basis a b c 1]; simp [EuclideanSpace.basisFun_apply]
    · have hcomp2 := (HasDerivAt.comp_of_eq 0 (hasDerivAt_mul_cos_mul c (x 2))
        (hasDerivAt_coordShift (x 2)) (by simp)).const_mul
        (Real.sin (a * x 0) * Real.sin (b * x 1))
      rw [mul_one] at hcomp2
      have huniq := (hcomp1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).unique hcomp2
      · rw [huniq]; simp only [prodSin]; ring
      · change _ = fderiv ℝ (prodSin a b c) (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 2)
          (EuclideanSpace.basisFun (Fin 3) ℝ 2)
        rw [fderiv_prodSin_basis a b c 2]; simp [EuclideanSpace.basisFun_apply]
  rw [hdir 0, hdir 1, hdir 2]; dsimp only; ring

/-- Eigenfunction Laplacian identity `Δ uBar = -3 π² uBar` for `smoothTarget`. -/
theorem laplacian_smoothTarget (x : EuclideanSpace ℝ (Fin 3)) :
    Δ smoothTarget x = -(3 * Real.pi ^ 2) * smoothTarget x := by
  have heq : smoothTarget = prodSin Real.pi Real.pi Real.pi := rfl
  rw [heq, laplacian_prodSin]
  ring

/-- Pointwise Laplacian of `smoothState ρ`. -/
theorem laplacian_smoothState (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (smoothState ρ) x = -(3 * Real.pi ^ 2 / (3 * ρ * Real.pi ^ 2 + 1)) * smoothTarget x := by
  have heq : smoothState ρ = ((3 * ρ * Real.pi ^ 2 + 1)⁻¹ : ℝ) • smoothTarget := by
    ext y; simp [smoothState_apply, smul_eq_mul]
  rw [heq, InnerProductSpace.laplacian_smul _
      ((smoothTarget_contDiff.of_le (by norm_num)).contDiffAt),
    laplacian_smoothTarget, smul_eq_mul]
  ring

/-- Strong state equation `-Δ u_ρ = z_ρ` (`\eqref{eq:state}`). -/
theorem neg_laplacian_smoothState (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    -Δ (smoothState ρ) x = smoothControl ρ x := by
  rw [laplacian_smoothState, smoothControl_apply]
  ring

private lemma denom_pos_of_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < 3 * ρ * Real.pi ^ 2 + 1 := by
  positivity

/-- Strong reduced optimality equation `-ρ Δ u_ρ + u_ρ = uBar` (`\eqref{eq:sigular}`, line 655). -/
theorem reactionDiffusion_smoothState {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin 3)) :
    -ρ * Δ (smoothState ρ) x + smoothState ρ x = smoothTarget x := by
  have hd : 3 * ρ * Real.pi ^ 2 + 1 ≠ 0 := (denom_pos_of_pos hρ).ne'
  rw [laplacian_smoothState, smoothState_apply]
  field_simp

/-- Strong adjoint equation `-Δ p_ρ = u_ρ - uBar` (`\eqref{eq:adjoint}`, line 130). -/
theorem neg_laplacian_smoothAdjoint {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin 3)) :
    -Δ (smoothAdjoint ρ) x = smoothState ρ x - smoothTarget x := by
  have hd : 3 * ρ * Real.pi ^ 2 + 1 ≠ 0 := (denom_pos_of_pos hρ).ne'
  have heq : smoothAdjoint ρ = (-(ρ / (3 * ρ * Real.pi ^ 2 + 1)) : ℝ) • smoothTarget := by
    ext y; simp [smoothAdjoint_apply, smul_eq_mul]
  rw [heq, InnerProductSpace.laplacian_smul _
      ((smoothTarget_contDiff.of_le (by norm_num)).contDiffAt),
    laplacian_smoothTarget, smoothState_apply, smul_eq_mul]
  field_simp
  ring

/-- Strong gradient optimality equation `p_ρ + ρ u_ρ = 0` (`\eqref{eq:grad}`, line 135). -/
theorem smoothAdjoint_add_mul_smoothState (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    smoothAdjoint ρ x + ρ * smoothState ρ x = 0 := by
  rw [smoothAdjoint_apply, smoothState_apply]
  ring

private lemma exists_smoothTargetWkp :
    ∃ W : TauCeti.Wkp volume unitCube 2 2,
      (TauCeti.Wkp.value 2 W : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict
        (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] smoothTarget :=
  TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact 2 isOpen_univ
    (smoothTarget_contDiff.of_le (by norm_num)).contDiffOn
    unitCube_isBounded.isCompact_closure subset_closure (Set.subset_univ _)

/-- The smooth target `uBar(x) = sin(π x₁) sin(π x₂) sin(π x₃)` realized in `H²((0, 1)³)`. -/
def smoothTargetWkp : TauCeti.Wkp volume unitCube 2 2 :=
  Classical.choose exists_smoothTargetWkp

/-- Almost-everywhere agreement of `smoothTargetWkp` with `smoothTarget` on `(0, 1)³`. -/
theorem value_smoothTargetWkp_ae :
    (TauCeti.Wkp.value 2 smoothTargetWkp : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] smoothTarget :=
  Classical.choose_spec exists_smoothTargetWkp

/-- `smoothTargetWkp` lies in `H¹₀((0, 1)³) ∩ H²((0, 1)³)` (Table 3 caption, line 766). -/
theorem smoothTargetWkp_mem_w1p0 :
    TauCeti.Wkp.lowerOrder 1 smoothTargetWkp ∈ TauCeti.w1p0Submodule volume unitCube 2 := by
  rw [← TauCeti.Wkp.firstOrder_one]
  refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
    unitCube_isBounded smoothTarget_contDiff.continuous.continuousOn
    (fun x hx => smoothTarget_eq_zero_of_mem_frontier hx) ?_
  rw [TauCeti.Wkp.value_firstOrder]
  exact value_smoothTargetWkp_ae

private lemma dirichletInner_eq_inner_gradient
    {mu : Measure (EuclideanSpace ℝ (Fin 3))} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))} (u v : TauCeti.W1p0 mu Ω 2) :
    dirichletInner u v =
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Ω 2)⟫_ℝ := by
  rw [← weakNegLaplacian_apply, weakNegLaplacian_apply_eq_setIntegral,
    ← L2.inner_def (E := EuclideanSpace ℝ (Fin 3))]

private lemma isWeakReactionDiffusion_of_eigenfunction
    {mu : Measure (EuclideanSpace ℝ (Fin 3))} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {ρ : ℝ} (hρ : 0 < ρ)
    (uBar : Lp ℝ 2 (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))
    (u : TauCeti.W1p0 mu Ω 2)
    (hval_eq : TauCeti.W1p.value (u : TauCeti.W1p mu Ω 2) =
      (3 * ρ * Real.pi ^ 2 + 1)⁻¹ • uBar)
    (heig : ∀ v : TauCeti.W1p0 mu Ω 2,
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Ω 2)⟫_ℝ =
        (3 * Real.pi ^ 2) *
          ⟪TauCeti.W1p.value (u : TauCeti.W1p mu Ω 2),
            TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2)⟫_ℝ) :
    IsWeakReactionDiffusion ρ uBar u := by
  have hd : 3 * ρ * Real.pi ^ 2 + 1 ≠ 0 := (denom_pos_of_pos hρ).ne'
  have hadj : weakNegLaplacian ((-ρ) • u) =
      TauCeti.PDE.dirichletForcing
        (TauCeti.W1p.value (u : TauCeti.W1p mu Ω 2) - uBar) := by
    refine (weakNegLaplacian_eq_iff ((-ρ) • u) _).mpr fun v => ?_
    rw [dirichletInner_smul_left, dirichletInner_eq_inner_gradient, heig v, hval_eq,
      TauCeti.PDE.dirichletForcing_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real]
    set I := ⟪uBar, TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2)⟫_ℝ
    calc -ρ * (3 * Real.pi ^ 2 * ((3 * ρ * Real.pi ^ 2 + 1)⁻¹ * I))
        = ((1 - (3 * ρ * Real.pi ^ 2 + 1)) * (3 * ρ * Real.pi ^ 2 + 1)⁻¹) * I := by ring
      _ = (1 * (3 * ρ * Real.pi ^ 2 + 1)⁻¹ -
            (3 * ρ * Real.pi ^ 2 + 1) * (3 * ρ * Real.pi ^ 2 + 1)⁻¹) * I := by ring
      _ = (3 * ρ * Real.pi ^ 2 + 1)⁻¹ * I - I := by
            rw [one_mul, mul_inv_cancel₀ hd, sub_mul, one_mul]
  exact ((optimalitySystem_iff_isWeakReactionDiffusion ρ
    uBar u ((-ρ) • u) (weakNegLaplacian u)).mp
    ⟨rfl, hadj, by module⟩).1

private lemma exists_smoothStateW1p0 {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ u : TauCeti.W1p0 volume unitCube 2,
      (TauCeti.W1p.value (u : TauCeti.W1p volume unitCube 2) : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] smoothState ρ ∧
      IsWeakReactionDiffusion ρ (TauCeti.Wkp.value 2 smoothTargetWkp) u ∧
      ∀ v : TauCeti.W1p0 volume unitCube 2, dirichletInner u v = (3 * Real.pi ^ 2) *
        ⟪TauCeti.W1p.value (u : TauCeti.W1p volume unitCube 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume unitCube 2)⟫_ℝ := by
  obtain ⟨u, hu_ae, heig⟩ := TauCeti.PDE.exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (Omega := unitCube)
    (kappa := 3 * Real.pi ^ 2)
    unitCube_isBounded ((smoothState_contDiff ρ).of_le (by norm_num)).contDiffOn
    (smoothState_contDiff ρ).continuous.continuousOn
    (fun x hx => smoothState_eq_zero_of_mem_frontier ρ hx)
    fun x _ => by
      rw [laplacian_smoothState, smoothState_apply]
      ring
  refine ⟨u, hu_ae, ?_, fun v => ?_⟩
  · have hval_eq : TauCeti.W1p.value (u : TauCeti.W1p volume unitCube 2) =
        (3 * ρ * Real.pi ^ 2 + 1)⁻¹ • TauCeti.Wkp.value 2 smoothTargetWkp := by
      apply Lp.ext
      filter_upwards [hu_ae,
        Lp.coeFn_smul ((3 * ρ * Real.pi ^ 2 + 1)⁻¹ : ℝ) (TauCeti.Wkp.value 2 smoothTargetWkp),
        value_smoothTargetWkp_ae] with x h1 h2 h3
      rw [h1, smoothState_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
    refine isWeakReactionDiffusion_of_eigenfunction hρ (TauCeti.Wkp.value 2 smoothTargetWkp) u
      hval_eq fun v => ?_
    have hv := heig v
    rwa [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner] at hv
  · have hv := heig v
    rwa [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, ← dirichletInner_eq_inner_gradient] at hv

/-- The manufactured smooth state `u_ρ` realized in `H¹₀((0, 1)³)`. -/
def smoothStateW1p0 {ρ : ℝ} (hρ : 0 < ρ) : TauCeti.W1p0 volume unitCube 2 :=
  Classical.choose (exists_smoothStateW1p0 hρ)

/-- Almost-everywhere agreement of `smoothStateW1p0 hρ` with `smoothState ρ` on `(0, 1)³`. -/
theorem value_smoothStateW1p0_ae {ρ : ℝ} (hρ : 0 < ρ) :
    (TauCeti.W1p.value (smoothStateW1p0 hρ : TauCeti.W1p volume unitCube 2) :
      EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] smoothState ρ :=
  (Classical.choose_spec (exists_smoothStateW1p0 hρ)).1

/-- On `unitCube = (0, 1)³`, the manufactured state `smoothStateW1p0 hρ` coincides with the unique
variational state `continuousState hρ (TauCeti.Wkp.value 2 smoothTargetWkp)`. -/
theorem smoothStateW1p0_eq_continuousState {ρ : ℝ} (hρ : 0 < ρ) :
    smoothStateW1p0 hρ = continuousState hρ (TauCeti.Wkp.value 2 smoothTargetWkp) :=
  eq_continuousState_of_isWeakReactionDiffusion hρ
    (Classical.choose_spec (exists_smoothStateW1p0 hρ)).2.1

private lemma abs_smoothTarget_le_one (x : EuclideanSpace ℝ (Fin 3)) : |smoothTarget x| ≤ 1 := by
  have h1 := Real.abs_sin_le_one (Real.pi * x 0)
  have h2 := Real.abs_sin_le_one (Real.pi * x 1)
  have h3 := Real.abs_sin_le_one (Real.pi * x 2)
  have hp12 : |Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (by linarith)
  rw [smoothTarget_apply, abs_mul]
  exact (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans (by linarith)

/-- `smoothTarget` lies in `L²((0, 1)³)`. -/
theorem smoothTarget_memLp :
    MemLp smoothTarget 2 (volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have : IsFiniteMeasure (volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isFiniteMeasure_restrict.2 unitCube_isBounded.measure_lt_top.ne
  refine MemLp.of_bound smoothTarget_contDiff.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_smoothTarget_le_one x

/-- `smoothControl ρ` lies in `L²((0, 1)³)` for every `ρ : ℝ`. -/
theorem smoothControl_memLp (ρ : ℝ) :
    MemLp (smoothControl ρ) 2 (volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have heq : smoothControl ρ =
      (3 * Real.pi ^ 2 / (3 * ρ * Real.pi ^ 2 + 1)) • smoothTarget := by
    ext x
    simp [smoothControl_apply, smul_eq_mul]
  rw [heq]
  exact smoothTarget_memLp.const_smul _

private lemma weakNegLaplacian_smoothStateW1p0 {ρ : ℝ} (hρ : 0 < ρ) :
    weakNegLaplacian (smoothStateW1p0 hρ) =
      TauCeti.PDE.dirichletForcing ((smoothControl_memLp ρ).toLp (smoothControl ρ)) := by
  rw [weakNegLaplacian_eq_iff]
  intro v
  have heig : dirichletInner (smoothStateW1p0 hρ) v = (3 * Real.pi ^ 2) *
      ⟪TauCeti.W1p.value (smoothStateW1p0 hρ : TauCeti.W1p volume unitCube 2),
        TauCeti.W1p.value (v : TauCeti.W1p volume unitCube 2)⟫_ℝ :=
    (Classical.choose_spec (exists_smoothStateW1p0 hρ)).2.2 v
  refine heig.trans ?_
  rw [TauCeti.W1p.inner_value_eq_setIntegral, ← integral_const_mul,
    TauCeti.PDE.dirichletForcing_apply_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [value_smoothStateW1p0_ae hρ, (smoothControl_memLp ρ).coeFn_toLp] with x hst hctrl
  have hd : 3 * ρ * Real.pi ^ 2 + 1 ≠ 0 := (denom_pos_of_pos hρ).ne'
  rw [hst, hctrl, smoothState_apply, smoothControl_apply]
  field_simp

/-- For `ρ > 0`, the weak negative Laplacian `-Δ u_ρ` of
`continuousState hρ (TauCeti.Wkp.value 2 smoothTargetWkp)` coincides with the `L²((0, 1)³)` forcing
functional induced by `smoothControl ρ x = (3 π² / (3 ρ π² + 1)) sin(π x₁) sin(π x₂) sin(π x₃)`
(lines 673–675). -/
theorem weakNegLaplacian_continuousState_smoothTarget {ρ : ℝ} (hρ : 0 < ρ) :
    weakNegLaplacian (continuousState hρ (TauCeti.Wkp.value 2 smoothTargetWkp)) =
      TauCeti.PDE.dirichletForcing ((smoothControl_memLp ρ).toLp (smoothControl ρ)) :=
  (congrArg weakNegLaplacian (smoothStateW1p0_eq_continuousState hρ).symm).trans
    (weakNegLaplacian_smoothStateW1p0 hρ)

/-- For `ρ > 0`, the variational optimal control `continuousControl` on `smoothTargetWkp`
coincides with the `L²((0, 1)³)` forcing functional induced by `smoothControl ρ`
(lines 673–675). -/
theorem continuousControl_smoothTarget {ρ : ℝ} (hρ : 0 < ρ) :
    continuousControl hρ (TauCeti.Wkp.value 2 smoothTargetWkp) =
      TauCeti.PDE.dirichletForcing ((smoothControl_memLp ρ).toLp (smoothControl ρ)) := by
  rw [continuousControl_def]
  exact weakNegLaplacian_continuousState_smoothTarget hρ

end SmoothTarget

/-! ### Subsection 4.1 Adjoint Formula Erratum Counterexample & Repaired Statement -/

section AdjointFormulaErratum

/-- The second expression displayed in lines 667–669 of `arXiv:2102.03515v1` for the adjoint
state `p_ρ(x)`: `-(1 / (ρ (3 ρ π² + 1))) sin(π x₁) sin(π x₂) sin(π x₃)` (missing a factor of `ρ²`
relative to `-ρ u_ρ(x)`). -/
@[expose]
def displayedAdjoint (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(1 / (ρ * (3 * ρ * Real.pi ^ 2 + 1))) * smoothTarget x

/-- The first expression displayed in line 667 of `arXiv:2102.03515v1`:
`-u_ρ(x) / (ρ (3 ρ π² + 1))`. -/
@[expose]
def displayedAdjointFirst (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(smoothState ρ x / (ρ * (3 * ρ * Real.pi ^ 2 + 1)))

/-- **Erratum counterexample and repaired statement for Subsection 4.1 (lines 667–669).**
At `ρ = 2 > 0` and the interior point `x₀ = (1/2, 1/2, 1/2) ∈ unitCube`:
1. the displayed formula `displayedAdjoint 2 x₀` violates the gradient optimality condition
   `p_ρ + ρ u_ρ = 0` (`\eqref{eq:grad}`), yielding `3 / (2 (6 π² + 1)) > 0`;
2. the two expressions `displayedAdjointFirst 2 x₀` and `displayedAdjoint 2 x₀` printed as equal
   in line 667 disagree;
3. the repaired formula `smoothAdjoint ρ x = -(ρ / (3 ρ π² + 1)) sin(π x₁) sin(π x₂) sin(π x₃)`
   satisfies `smoothAdjoint ρ x + ρ * smoothState ρ x = 0` for all `ρ` and `x`, and its Sobolev
   realization `p_ρ = (-ρ) • continuousState hρ uBar` agrees a.e. on `unitCube` with
   `smoothAdjoint ρ`. -/
theorem smoothAdjoint_displayed_formula_erratum_counterexample :
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ : Fin 3 => (1 / 2 : ℝ)
    x₀ ∈ unitCube ∧
    smoothTarget x₀ = 1 ∧
    displayedAdjoint 2 x₀ + 2 * smoothState 2 x₀ = 3 / (2 * (6 * Real.pi ^ 2 + 1)) ∧
    0 < displayedAdjoint 2 x₀ + 2 * smoothState 2 x₀ ∧
    displayedAdjoint 2 x₀ + 2 * smoothState 2 x₀ ≠ 0 ∧
    displayedAdjointFirst 2 x₀ ≠ displayedAdjoint 2 x₀ ∧
    smoothAdjoint 2 x₀ + 2 * smoothState 2 x₀ = 0 ∧
    ∀ {ρ : ℝ} (hρ : 0 < ρ),
      (TauCeti.W1p.value
          ((((-ρ) • continuousState hρ (TauCeti.Wkp.value 2 smoothTargetWkp) :
            TauCeti.W1p0 volume unitCube 2) : TauCeti.W1p volume unitCube 2)) :
        EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] smoothAdjoint ρ := by
  intro x₀
  have hx₀ : x₀ ∈ unitCube := fun _ => ⟨by norm_num, by norm_num⟩
  have htarget : smoothTarget x₀ = 1 := by
    have hsin : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [smoothTarget_apply]
    change Real.sin (Real.pi * (1 / 2 : ℝ)) * Real.sin (Real.pi * (1 / 2 : ℝ)) *
      Real.sin (Real.pi * (1 / 2 : ℝ)) = 1
    rw [hsin]; norm_num
  have hdiff : displayedAdjoint 2 x₀ + 2 * smoothState 2 x₀ = 3 / (2 * (6 * Real.pi ^ 2 + 1)) := by
    rw [displayedAdjoint, smoothState_apply, htarget]; field_simp; ring
  have hpos : 0 < displayedAdjoint 2 x₀ + 2 * smoothState 2 x₀ := by rw [hdiff]; positivity
  have hne_pair : displayedAdjointFirst 2 x₀ ≠ displayedAdjoint 2 x₀ := by
    rw [displayedAdjointFirst, displayedAdjoint, smoothState_apply, htarget]
    have h6 : 6 * Real.pi ^ 2 + 1 ≠ 0 := by positivity
    intro h_eq
    have hclear : (-(1 : ℝ) : ℝ) = -(6 * Real.pi ^ 2 + 1) := by field_simp at h_eq; linarith
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    linarith
  refine ⟨hx₀, htarget, hdiff, hpos, hpos.ne', hne_pair,
    smoothAdjoint_add_mul_smoothState 2 x₀, fun {ρ} hρ => ?_⟩
  have hadj_eq :
      (((-ρ) • continuousState hρ (TauCeti.Wkp.value 2 smoothTargetWkp) :
        TauCeti.W1p0 volume unitCube 2) : TauCeti.W1p volume unitCube 2) =
      (-ρ) • (smoothStateW1p0 hρ : TauCeti.W1p volume unitCube 2) := by
    rw [← smoothStateW1p0_eq_continuousState hρ, Submodule.coe_smul]
  rw [hadj_eq, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  filter_upwards [Lp.coeFn_smul (-ρ)
      (TauCeti.W1p.value (smoothStateW1p0 hρ : TauCeti.W1p volume unitCube 2)),
    value_smoothStateW1p0_ae hρ] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, smoothState_apply, smoothAdjoint_apply]; ring

end AdjointFormulaErratum

/-! ### Subsections 4.2 and 4.3: Discontinuous and Non-Homogeneous Boundary Targets -/

section DiscontinuousAndNonHomogTargets

/-- Discontinuous target `uBar(x) = 1` on `(1/4, 3/4)³` and `0` elsewhere
(``, lines 836–842). -/
@[expose]
def discontinuousTarget (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ∀ m : Fin 3, (1 / 4 : ℝ) < x m ∧ x m < (3 / 4 : ℝ) then 1 else 0

/-- Definitional expansion of `discontinuousTarget`. -/
theorem discontinuousTarget_def :
    discontinuousTarget = fun x : EuclideanSpace ℝ (Fin 3) =>
      if ∀ m : Fin 3, (1 / 4 : ℝ) < x m ∧ x m < (3 / 4 : ℝ) then 1 else 0 := rfl

/-- Pointwise evaluation of `discontinuousTarget`. -/
@[simp, grind =]
theorem discontinuousTarget_apply (x : EuclideanSpace ℝ (Fin 3)) :
    discontinuousTarget x =
      if ∀ m : Fin 3, (1 / 4 : ℝ) < x m ∧ x m < (3 / 4 : ℝ) then 1 else 0 := rfl

/-- `discontinuousTarget` lies in `L²((0, 1)³)`, so the continuous optimal state `continuousState`
is well-defined and unique for every `ρ > 0`. -/
theorem discontinuousTarget_memLp :
    MemLp discontinuousTarget 2
      (volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have : IsFiniteMeasure (volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isFiniteMeasure_restrict.2 unitCube_isBounded.measure_lt_top.ne
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) |
      ∀ m : Fin 3, (1 / 4 : ℝ) < x m ∧ x m < (3 / 4 : ℝ)} :=
    (TauCeti.polyhedronBox (fun _ : Fin 3 => (1 / 4 : ℝ))
      (fun _ : Fin 3 => (3 / 4 : ℝ))).isOpen
  have hmeas : Measurable discontinuousTarget := by
    rw [discontinuousTarget_def]
    exact Measurable.ite hopen.measurableSet measurable_const measurable_const
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  rw [discontinuousTarget_apply, Real.norm_eq_abs]
  split_ifs <;> norm_num

private lemma dist_toLp_first_coord (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a, c, d] : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 ![b, c, d]) =
      |a - b| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- `discontinuousTarget` is discontinuous at the interior interface point
`(1/4, 1/2, 1/2) ∈ unitCube`. -/
theorem not_continuousAt_discontinuousTarget :
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 1 / 2, 1 / 2]
    x₀ ∈ unitCube ∧ ¬ ContinuousAt discontinuousTarget x₀ := by
  intro x₀
  refine ⟨fun m => by fin_cases m <;> simp [x₀] <;> norm_num, fun hcont => ?_⟩
  have hval0 : discontinuousTarget x₀ = 0 := by
    rw [discontinuousTarget_apply, ite_eq_right_iff]
    intro h; have h0 := (h 0).1; change (1 / 4 : ℝ) < 1 / 4 at h0; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hcont (1 / 2) (by norm_num)
  let r : ℝ := min (δ / 2) (1 / 4)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by norm_num)
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4 + r, 1 / 2, 1 / 2]
  have hy : discontinuousTarget y = 1 := by
    rw [discontinuousTarget_apply, ite_eq_left_iff]
    refine fun hnot => False.elim (hnot fun m => ?_)
    fin_cases m <;> dsimp [y] <;> constructor <;> linarith [min_le_right (δ / 2) (1 / 4 : ℝ)]
  have hlt := hδ (by
    dsimp [y, x₀]; rw [dist_toLp_first_coord, show 1 / 4 + r - 1 / 4 = r by ring,
      abs_of_pos hr_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  rw [Real.dist_eq, hy, hval0, sub_zero, abs_one] at hlt; norm_num at hlt

/-- The discontinuous target `discontinuousTarget` of Subsection 4.2 admits no `H²((0, 1)³)`
representative, so Theorem 1's `uBar ∈ H¹₀(Ω) ∩ H²(Ω)` hypothesis fails (line 637). -/
theorem not_exists_wkp_two_discontinuousTarget :
    ¬ ∃ W : TauCeti.Wkp volume unitCube 2 2,
      (TauCeti.Wkp.value 2 W : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] discontinuousTarget := by
  rintro ⟨W, hW_ae⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) < 2 * 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  obtain ⟨w, hw_cont, hw_ae⟩ := TauCeti.Wkp.exists_continuousOn_ae_eq hdim W
  have hweq := hw_ae.symm.trans hW_ae
  let U₁ : Opens (EuclideanSpace ℝ (Fin 3)) :=
    TauCeti.polyhedronBox (fun _ : Fin 3 => (1 / 4 : ℝ)) (fun _ : Fin 3 => (3 / 4 : ℝ))
  let U₀ : Opens (EuclideanSpace ℝ (Fin 3)) :=
    TauCeti.polyhedronBox ![0, 1 / 4, 1 / 4] ![1 / 4, 3 / 4, 3 / 4]
  have hU₁_sub : (U₁ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ unitCube := fun _ hx =>
    (mem_unitCube_iff).2 fun m =>
      let hm := (TauCeti.mem_polyhedronBox_iff.1 hx) m; ⟨by linarith, by linarith⟩
  have hU₀_sub : (U₀ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ unitCube := fun _ hx =>
    (mem_unitCube_iff).2 fun m => by
      have hm := (TauCeti.mem_polyhedronBox_iff.1 hx) m
      fin_cases m <;> dsimp [U₀] at hm ⊢ <;> constructor <;> linarith
  have hw_one : EqOn w (fun _ => (1 : ℝ)) (U₁ : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ U₁.isOpen (hw_cont.mono hU₁_sub)
      continuousOn_const
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hU₁_sub hweq,
      ae_restrict_mem U₁.isOpen.measurableSet] with x hx hxU
    rw [hx, discontinuousTarget_apply, ite_eq_left_iff]; exact fun hnot => False.elim (hnot hxU)
  have hw_zero : EqOn w (fun _ => (0 : ℝ)) (U₀ : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ U₀.isOpen (hw_cont.mono hU₀_sub)
      continuousOn_const
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hU₀_sub hweq,
      ae_restrict_mem U₀.isOpen.measurableSet] with x hx hxU
    rw [hx, discontinuousTarget_apply, ite_eq_right_iff]
    intro hmem; have h0 := (hxU 0).2; have h0' := (hmem 0).1; dsimp [U₀] at h0; linarith
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 1 / 2, 1 / 2]
  have hx₀ : x₀ ∈ (unitCube : Set (EuclideanSpace ℝ (Fin 3))) :=
    (mem_unitCube_iff).2 fun m => by fin_cases m <;> simp [x₀] <;> norm_num
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1
    (hw_cont.continuousAt (unitCube.isOpen.mem_nhds hx₀)) (1 / 4) (by norm_num)
  let r : ℝ := min (δ / 2) (1 / 8)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by norm_num)
  have hr_lt_quarter : r < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let y₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4 + r, 1 / 2, 1 / 2]
  let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4 - r, 1 / 2, 1 / 2]
  have hy₁ : y₁ ∈ (U₁ : Set (EuclideanSpace ℝ (Fin 3))) := (TauCeti.mem_polyhedronBox_iff).2
    fun m => by fin_cases m <;> dsimp [U₁, y₁] <;> constructor <;> linarith
  have hy₀ : y₀ ∈ (U₀ : Set (EuclideanSpace ℝ (Fin 3))) := (TauCeti.mem_polyhedronBox_iff).2
    fun m => by fin_cases m <;> dsimp [U₀, y₀] <;> constructor <;> linarith
  have h1 := hδ (by
    dsimp [y₁, x₀]; rw [dist_toLp_first_coord, show 1 / 4 + r - 1 / 4 = r by ring,
      abs_of_pos hr_pos]; exact hr_lt_δ)
  have h0 := hδ (by
    dsimp [y₀, x₀]; rw [dist_toLp_first_coord, show 1 / 4 - r - 1 / 4 = -r by ring,
      abs_neg, abs_of_pos hr_pos]; exact hr_lt_δ)
  rw [Real.dist_eq, hw_one hy₁] at h1
  rw [Real.dist_eq, hw_zero hy₀] at h0
  linarith [(abs_lt.1 h1).2, (abs_lt.1 h0).1]

/-- Smooth target `uBar(x) = 1 + sin(π x₁) sin(π x₂) sin(π x₃)` violating homogeneous Dirichlet
boundary conditions (``, lines 950–954). -/
@[expose]
def nonHomogTarget (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + smoothTarget x

/-- Definitional expansion of `nonHomogTarget`. -/
theorem nonHomogTarget_def :
    nonHomogTarget = fun x : EuclideanSpace ℝ (Fin 3) => 1 + smoothTarget x := rfl

/-- Pointwise evaluation of `nonHomogTarget`. -/
@[simp, grind =]
theorem nonHomogTarget_apply (x : EuclideanSpace ℝ (Fin 3)) :
    nonHomogTarget x = 1 + smoothTarget x := rfl

/-- `nonHomogTarget` is infinitely differentiable on `ℝ³` (`uBar ∈ C^∞(\overline{Ω})`, line 962). -/
theorem nonHomogTarget_contDiff : ContDiff ℝ ⊤ nonHomogTarget := by
  rw [nonHomogTarget_def]
  exact contDiff_const.add smoothTarget_contDiff

/-- `nonHomogTarget` takes the non-zero boundary value `1` on `∂((0, 1)³)` (`uBar ∉ H¹₀(Ω)`). -/
theorem nonHomogTarget_eq_one_of_mem_frontier {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier (unitCube : Set (EuclideanSpace ℝ (Fin 3)))) :
    nonHomogTarget x = 1 := by
  rw [nonHomogTarget_apply, smoothTarget_eq_zero_of_mem_frontier hx, add_zero]

/-- `nonHomogTarget` lies in `L²((0, 1)³)`. -/
theorem nonHomogTarget_memLp :
    MemLp nonHomogTarget 2 (volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have : IsFiniteMeasure (volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isFiniteMeasure_restrict.2 unitCube_isBounded.measure_lt_top.ne
  refine MemLp.of_bound nonHomogTarget_contDiff.continuous.aestronglyMeasurable 2
    (Eventually.of_forall fun x => ?_)
  rw [nonHomogTarget_apply, Real.norm_eq_abs]
  linarith [abs_add_le (1 : ℝ) (smoothTarget x), abs_one (α := ℝ), abs_smoothTarget_le_one x]

private lemma exists_nonHomogTargetWkp :
    ∃ W : TauCeti.Wkp volume unitCube 2 2,
      (TauCeti.Wkp.value 2 W : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict
        (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] nonHomogTarget :=
  TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact 2 isOpen_univ
    (nonHomogTarget_contDiff.of_le (by norm_num)).contDiffOn
    unitCube_isBounded.isCompact_closure subset_closure (Set.subset_univ _)

/-- The smooth non-homogeneous target `uBar(x) = 1 + sin(π x₁) sin(π x₂) sin(π x₃)` realized in
`H²((0, 1)³)`. -/
def nonHomogTargetWkp : TauCeti.Wkp volume unitCube 2 2 :=
  Classical.choose exists_nonHomogTargetWkp

/-- Almost-everywhere agreement of `nonHomogTargetWkp` with `nonHomogTarget` on `(0, 1)³`. -/
theorem value_nonHomogTargetWkp_ae :
    (TauCeti.Wkp.value 2 nonHomogTargetWkp : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] nonHomogTarget :=
  Classical.choose_spec exists_nonHomogTargetWkp

private lemma convex_unitCube :
    Convex ℝ (unitCube : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro x hx y hy a b ha hb hab
  rw [SetLike.mem_coe, mem_unitCube_iff] at hx hy ⊢
  intro m
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    convex_Ioo (0 : ℝ) 1 (Set.mem_Ioo.2 (hx m)) (Set.mem_Ioo.2 (hy m)) ha hb hab

/-- The `H¹((0, 1)³)` realization of `nonHomogTarget` does not belong to `H¹₀((0, 1)³)`
(`uBar ∈ C^∞(\overline{Ω}), uBar ∉ H¹₀(Ω)`, lines 962–963). -/
theorem nonHomogTargetW1p_notMem_w1p0 :
    TauCeti.Wkp.lowerOrder 1 nonHomogTargetWkp ∉ TauCeti.w1p0Submodule volume unitCube 2 := by
  intro hmem
  let e₀ := TauCeti.PDE.euclideanSplitEquiv (by norm_num : 0 < 3)
  let e := e₀.toAffineIsometryEquiv
  let Ω_prod : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :=
    ⟨e '' (unitCube : Set (EuclideanSpace ℝ (Fin 3))),
      e.toHomeomorph.isOpenMap _ unitCube.isOpen⟩
  have hΩ_pre : (Ω_prod : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) =
      e.symm ⁻¹' (unitCube : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => by simpa [← hxy] using hx,
      fun hy => ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  have hb_prod : Bornology.IsBounded
      (Ω_prod : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) :=
    e.isometry.lipschitzWith.isBounded_image unitCube_isBounded
  obtain ⟨L, hLip⟩ := Convex.exists_isLipschitzDomainWith_image_of_isBounded
    convex_unitCube unitCube.isOpen unitCube_isBounded e
  let u_prod := TauCeti.W1p.compAffineIsometryEquivL e.symm hΩ_pre
    (TauCeti.Wkp.lowerOrder 1 nonHomogTargetWkp)
  have hu_mem : u_prod ∈ TauCeti.w1p0Submodule volume Ω_prod 2 :=
    TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule e.symm hΩ_pre hmem
  have hmp : MeasurePreserving e.symm
      (volume.restrict (Ω_prod : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))))
      (volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))) :=
    hΩ_pre ▸ e₀.symm.measurePreserving.restrict_preimage unitCube.isOpen.measurableSet
  have hu_ae : (TauCeti.W1p.value u_prod : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ)
      =ᵐ[volume.restrict (Ω_prod : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))))]
        nonHomogTarget ∘ e.symm := by
    have hae : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 nonHomogTargetWkp) :
        EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] nonHomogTarget := by
      rw [TauCeti.Wkp.value_lowerOrder_one]; exact value_nonHomogTargetWkp_ae
    exact (TauCeti.W1p.value_compAffineIsometryEquivL_ae e.symm hΩ_pre _).trans
      (hmp.quasiMeasurePreserving.ae hae)
  have hg_cont : ContinuousOn (nonHomogTarget ∘ e.symm)
      (closure (Ω_prod : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))))) :=
    (nonHomogTarget_contDiff.continuous.comp e.symm.continuous).continuousOn
  have hg_zero := DoublePhase.continuousOn_closure_eq_zero_frontier_of_mem_w1p0
    (u := ⟨u_prod, hu_mem⟩) ENNReal.ofNat_ne_top hLip hb_prod hg_cont hu_ae
  let x_bd : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1 / 2, 1 / 2]
  have hx_not : x_bd ∉ (unitCube : Set (EuclideanSpace ℝ (Fin 3))) := fun hx => by
    have h0 := ((mem_unitCube_iff.1 hx) 0).1; change (0 : ℝ) < 0 at h0; exact lt_irrefl 0 h0
  have hx_cl : x_bd ∈ closure (unitCube : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨WithLp.toLp 2 ![δ, 1 / 2, 1 / 2], (mem_unitCube_iff).2 fun m => ?_, ?_⟩
    · fin_cases m <;> dsimp <;> constructor <;> linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]
    · rw [dist_comm]; dsimp [x_bd]; rw [dist_toLp_first_coord, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hx_fr : x_bd ∈ frontier (unitCube : Set (EuclideanSpace ℝ (Fin 3))) :=
    unitCube.isOpen.frontier_eq.symm ▸ ⟨hx_cl, hx_not⟩
  have he_fr : e x_bd ∈ frontier (Ω_prod : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) :=
    e.toHomeomorph.image_frontier (unitCube : Set (EuclideanSpace ℝ (Fin 3))) ▸
      mem_image_of_mem e hx_fr
  have h0 : nonHomogTarget x_bd = 0 := by
    simpa [Function.comp, e.symm_apply_apply] using hg_zero (e x_bd) he_fr
  linarith [nonHomogTarget_eq_one_of_mem_frontier hx_fr]

end DiscontinuousAndNonHomogTargets

/-! ### Joint Intended-Domain Non-Vacuity Witness on `Ω = (0, 1)³` -/

section JointIntendedDomainWitness

private lemma isWeakSolutionDirichlet_of_isWeakReactionDiffusion_quarter
    {mu : Measure (EuclideanSpace ℝ (Fin 3))} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (uBar : Lp ℝ 2 (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))
    (u : TauCeti.W1p0 mu Ω 2)
    (hu : IsWeakReactionDiffusion (1 / 4 : ℝ) uBar u) :
    TauCeti.PDE.IsWeakSolutionDirichlet (mu := mu) (fun _ => 1) 0 0
      ((1 / 4 : ℝ)⁻¹ • (uBar - TauCeti.W1p.value (u : TauCeti.W1p mu Ω 2))) u := by
  have hw := weakNegLaplacian_eq_inv_smul_dirichletForcing_of_isWeakReactionDiffusion
    (by norm_num : (1 / 4 : ℝ) ≠ 0) hu
  rw [TauCeti.PDE.isWeakSolutionDirichlet_iff]
  intro v
  have hwv := DFunLike.congr_fun hw v
  rw [weakNegLaplacian_apply, dirichletInner_eq_inner_gradient,
    smul_apply, smul_eq_mul,
    TauCeti.PDE.dirichletForcing_apply_eq_setIntegral, ← integral_const_mul] at hwv
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, hwv]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul ((1 / 4 : ℝ)⁻¹)
    (uBar - TauCeti.W1p.value (u : TauCeti.W1p mu Ω 2))] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

private def secondMode (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  prodSin (2 * Real.pi) Real.pi Real.pi x

private lemma secondMode_contDiff : ContDiff ℝ ⊤ secondMode :=
  prodSin_contDiff (2 * Real.pi) Real.pi Real.pi

private lemma secondMode_eq_zero_of_mem_frontier {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier (unitCube : Set (EuclideanSpace ℝ (Fin 3)))) : secondMode x = 0 := by
  obtain ⟨m, hm | hm⟩ := frontier_unitCube_subset hx
  · fin_cases m <;> dsimp at hm <;> simp [secondMode, prodSin, hm]
  · fin_cases m <;> dsimp at hm <;> simp [secondMode, prodSin, hm, Real.sin_two_pi]

private lemma laplacian_secondMode (x : EuclideanSpace ℝ (Fin 3)) :
    Δ secondMode x = -(6 * Real.pi ^ 2) * secondMode x := by
  have heq : secondMode = prodSin (2 * Real.pi) Real.pi Real.pi := rfl
  rw [heq, laplacian_prodSin]; ring

private lemma volume_unitCube_eq_one :
    volume (unitCube : Set (EuclideanSpace ℝ (Fin 3))) = 1 := by
  let Φ : EuclideanSpace ℝ (Fin 3) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp : MeasurePreserving Φ volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  let S : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1
  have hpre : Φ ⁻¹' S = (unitCube : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x
    simp [Φ, S, mem_unitCube_iff]
  rw [← hpre,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Ioo]

private lemma setIntegral_sq_smoothTarget_lt_one :
    ∫ x in (unitCube : Set (EuclideanSpace ℝ (Fin 3))), (smoothTarget x) ^ 2 < 1 := by
  let B : Set (EuclideanSpace ℝ (Fin 3)) :=
    (TauCeti.polyhedronBox (0 : Fin 3 → ℝ) (fun _ : Fin 3 => (1 / 8 : ℝ)) :
      Set (EuclideanSpace ℝ (Fin 3)))
  have hB_open : IsOpen B := (TauCeti.polyhedronBox _ _).isOpen
  have hB_sub : B ⊆ (unitCube : Set (EuclideanSpace ℝ (Fin 3))) := fun x hx =>
    (mem_unitCube_iff).2 fun m =>
      let hm := (TauCeti.mem_polyhedronBox_iff.1 hx) m; ⟨hm.1, hm.2.trans (by norm_num)⟩
  have hB_vol_pos : 0 < volume.real B := ENNReal.toReal_pos
    (hB_open.measure_pos volume (TauCeti.nonempty_polyhedronBox fun _ => by norm_num)).ne'
    (TauCeti.isBounded_polyhedronBox _ _).measure_lt_top.ne
  have hpt_le : ∀ x : EuclideanSpace ℝ (Fin 3), (smoothTarget x) ^ 2 ≤ 1 := fun x => by
    nlinarith [abs_smoothTarget_le_one x, abs_nonneg (smoothTarget x), sq_abs (smoothTarget x)]
  have hpt_B : ∀ x ∈ B, (smoothTarget x) ^ 2 ≤ 1 / 2 := fun x hxB => by
    have hs : ∀ m : Fin 3, |Real.sin (Real.pi * x m)| ≤ 1 / 2 := fun m => by
      have hm := (TauCeti.mem_polyhedronBox_iff.1 hxB) m; dsimp at hm
      have hpi4 := Real.pi_lt_four
      calc |Real.sin (Real.pi * x m)| ≤ |Real.pi * x m| := Real.abs_sin_le_abs
        _ = Real.pi * x m := abs_of_nonneg (mul_nonneg Real.pi_pos.le hm.1.le)
        _ ≤ 1 / 2 := by nlinarith
    have h12 : |Real.sin (Real.pi * x 0)| * |Real.sin (Real.pi * x 1)| ≤ 1 / 4 :=
      (mul_le_mul (hs 0) (hs 1) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have habs : |smoothTarget x| ≤ 1 / 8 := by
      rw [smoothTarget_apply, abs_mul, abs_mul]
      exact (mul_le_mul h12 (hs 2) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    nlinarith [abs_nonneg (smoothTarget x), sq_abs (smoothTarget x)]
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => 1 - (1 / 2 : ℝ) * B.indicator (fun _ => 1) x
  have hmono : ∀ x ∈ (unitCube : Set (EuclideanSpace ℝ (Fin 3))), (smoothTarget x) ^ 2 ≤ g x :=
    fun x _ => by
      dsimp only [g]
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB]; linarith [hpt_B x hxB]
      · rw [Set.indicator_of_notMem hxB]; linarith [hpt_le x]
  have hint_sq : IntegrableOn (fun x => (smoothTarget x) ^ 2)
      (unitCube : Set (EuclideanSpace ℝ (Fin 3))) :=
    ((smoothTarget_contDiff.continuous.pow 2).continuousOn.integrableOn_compact
      unitCube_isBounded.isCompact_closure).mono_set subset_closure
  have hint_one : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ))
      (unitCube : Set (EuclideanSpace ℝ (Fin 3))) :=
    integrableOn_const (C := 1) (hs := unitCube_isBounded.measure_lt_top.ne)
  have hint_ind : IntegrableOn (fun x => (1 / 2 : ℝ) * B.indicator (fun _ => 1) x)
      (unitCube : Set (EuclideanSpace ℝ (Fin 3))) :=
    (hint_one.indicator hB_open.measurableSet).const_mul (1 / 2)
  have hle := setIntegral_mono_on hint_sq (hint_one.sub hint_ind)
    unitCube.isOpen.measurableSet hmono
  change ∫ x in (unitCube : Set (EuclideanSpace ℝ (Fin 3))), (smoothTarget x) ^ 2 ≤
    ∫ x in (unitCube : Set (EuclideanSpace ℝ (Fin 3))), g x at hle
  have hval_g : ∫ x in (unitCube : Set (EuclideanSpace ℝ (Fin 3))), g x =
      1 - (1 / 2 : ℝ) * volume.real B := by
    dsimp only [g]
    rw [integral_sub hint_one hint_ind, integral_const_mul,
      setIntegral_indicator hB_open.measurableSet, Set.inter_eq_right.2 hB_sub]
    simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_unitCube_eq_one,
      ENNReal.toReal_one]
  linarith

private lemma unitCube_eigenmode_exists_and_ne_zero
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_cd : ContDiff ℝ ⊤ f)
    (hf0 : ∀ x ∈ frontier (unitCube : Set (EuclideanSpace ℝ (Fin 3))), f x = 0)
    {kappa : ℝ} (hΔ : ∀ x, Δ f x = -kappa * f x)
    {x_pt : EuclideanSpace ℝ (Fin 3)} (hx_pt : x_pt ∈ unitCube) (hfx : f x_pt ≠ 0) :
    ∃ u : TauCeti.W1p0 volume unitCube 2,
      (TauCeti.W1p.value (u : TauCeti.W1p volume unitCube 2) : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] f ∧
      TauCeti.W1p.value (u : TauCeti.W1p volume unitCube 2) ≠ 0 ∧
      ∀ v : TauCeti.W1p0 volume unitCube 2,
        dirichletInner u v =
          kappa * ⟪TauCeti.W1p.value (u : TauCeti.W1p volume unitCube 2),
            TauCeti.W1p.value (v : TauCeti.W1p volume unitCube 2)⟫_ℝ := by
  obtain ⟨u, hu_ae, heig⟩ := TauCeti.PDE.exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (Omega := unitCube) (kappa := kappa)
    unitCube_isBounded (hf_cd.of_le (by norm_num)).contDiffOn
    hf_cd.continuous.continuousOn hf0 fun x _ => hΔ x
  have hval_ne : TauCeti.W1p.value (u : TauCeti.W1p volume unitCube 2) ≠ 0 := fun h0 => by
    have hae0 : f =ᵐ[volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] 0 := by
      filter_upwards [hu_ae, Lp.coeFn_zero ℝ 2
        (volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3))))] with x hx1 hx2
      rw [← hx1, h0, hx2, Pi.zero_apply]
    exact hfx (Measure.eqOn_open_of_ae_eq hae0 unitCube.isOpen
      hf_cd.continuous.continuousOn continuous_const.continuousOn hx_pt)
  refine ⟨u, hu_ae, hval_ne, fun v => ?_⟩
  have hv := heig v
  rwa [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, ← dirichletInner_eq_inner_gradient] at hv

private lemma diag2_posDef {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : 0 < A 0 0) (h11 : 0 < A 1 1) (h01 : A 0 1 = 0) (h10 : A 1 0 = 0) : A.PosDef := by
  have hsymm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have hquad : x ⬝ᵥ (A *ᵥ x) = A 0 0 * x 0 ^ 2 + A 1 1 * x 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01, h10]; ring
  rw [star_trivial, hquad]
  by_cases hx0 : x 0 = 0
  · exact add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos h11 (sq_pos_of_ne_zero fun h1 => hx (funext fun i => by fin_cases i <;> assumption)))
  · exact add_pos_of_pos_of_nonneg (mul_pos h00 (sq_pos_of_ne_zero hx0)) (by positivity)

private lemma diag2_matrix_preconditioner_properties
    {ρ : ℝ} (hρ : 0 < ρ) {K M : Matrix (Fin 2) (Fin 2) ℝ}
    (hK00 : 0 < K 0 0) (hK11 : 0 < K 1 1) (hK01 : K 0 1 = 0) (hK10 : K 1 0 = 0)
    (hM00 : 0 < M 0 0) (hM11 : 0 < M 1 1) (hM01 : M 0 1 = 0) (hM10 : M 1 0 = 0)
    (hM00_lt : M 0 0 < 1) :
    K ≠ 0 ∧ K.PosSemidef ∧ K.PosDef ∧ M ≠ 1 ∧ M.PosDef ∧
    (reactionDiffusionMatrix ρ K M).PosDef ∧ 0 < min (M 0 0) (M 1 1) ∧
    ∀ {ρ' : ℝ}, ρ' ∈ Set.Ioc (0 : ℝ) 1 → ∀ (x : Fin 2 → ℝ), x ≠ 0 →
      min (M 0 0) (M 1 1) ≤ (x ⬝ᵥ (reactionDiffusionMatrix ρ' K M *ᵥ x)) / (x ⬝ᵥ x) ∧
      (x ⬝ᵥ (reactionDiffusionMatrix ρ' K M *ᵥ x)) / (x ⬝ᵥ x) ≤
        max ((K + M) 0 0) ((K + M) 1 1) := by
  have hK_ne : K ≠ 0 := fun h0 => by simp [h0] at hK00
  have hK_pd : K.PosDef := diag2_posDef hK00 hK11 hK01 hK10
  have hM_ne : M ≠ 1 := fun h1 => by
    have := congr_fun (congr_fun h1 0) 0; simp only [Matrix.one_apply_eq] at this; linarith
  have hM_pd : M.PosDef := diag2_posDef hM00 hM11 hM01 hM10
  refine ⟨hK_ne, hK_pd.posSemidef, hK_pd, hM_ne, hM_pd,
    posDef_reactionDiffusionMatrix hρ hK_pd.posSemidef hM_pd, lt_min hM00 hM11, fun hρ' x hx => ?_⟩
  have hxx : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two]; ring
  have hM_low : min (M 0 0) (M 1 1) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
    have hq : x ⬝ᵥ (M *ᵥ x) = M 0 0 * x 0 ^ 2 + M 1 1 * x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hM01, hM10]; ring
    rw [hq, hxx, mul_add]; exact add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hKM_high : x ⬝ᵥ ((K + M) *ᵥ x) ≤ max ((K + M) 0 0) ((K + M) 1 1) * (x ⬝ᵥ x) := by
    have hq : x ⬝ᵥ ((K + M) *ᵥ x) = (K + M) 0 0 * x 0 ^ 2 + (K + M) 1 1 * x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hK01, hK10, hM01, hM10]; ring
    rw [hq, hxx, mul_add]; exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  exact reactionDiffusionMatrix_rayleigh_quotient_bounds hK_pd.posSemidef hx hM_low hKM_high hρ'

private lemma coe_add_w1p0
    {mu : Measure (EuclideanSpace ℝ (Fin 3))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))} (u v : TauCeti.W1p0 mu Omega 2) :
    ((u + v : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
      (u : TauCeti.W1p mu Omega 2) + (v : TauCeti.W1p mu Omega 2) :=
  Submodule.coe_add u v

private lemma coe_smul_w1p0
    {mu : Measure (EuclideanSpace ℝ (Fin 3))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))} (c : ℝ) (u : TauCeti.W1p0 mu Omega 2) :
    ((c • u : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
      c • (u : TauCeti.W1p mu Omega 2) :=
  Submodule.coe_smul c u

private lemma linearIndependent_of_orthogonal_pos
    {mu : Measure (EuclideanSpace ℝ (Fin 3))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    (φ : Fin 2 → TauCeti.W1p0 mu Omega 2)
    (hM01 : ⟪TauCeti.W1p.value (φ 0 : TauCeti.W1p mu Omega 2),
      TauCeti.W1p.value (φ 1 : TauCeti.W1p mu Omega 2)⟫_ℝ = 0)
    (hM00 : 0 < ⟪TauCeti.W1p.value (φ 0 : TauCeti.W1p mu Omega 2),
      TauCeti.W1p.value (φ 0 : TauCeti.W1p mu Omega 2)⟫_ℝ)
    (hM11 : 0 < ⟪TauCeti.W1p.value (φ 1 : TauCeti.W1p mu Omega 2),
      TauCeti.W1p.value (φ 1 : TauCeti.W1p mu Omega 2)⟫_ℝ) :
    LinearIndependent ℝ φ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have hcoe : g 0 • (φ 0 : TauCeti.W1p mu Omega 2) +
      g 1 • (φ 1 : TauCeti.W1p mu Omega 2) = 0 := by
    have h0 : ((g 0 • φ 0 + g 1 • φ 1 : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) = 0 := by
      rw [hg, Submodule.coe_zero]
    rwa [coe_add_w1p0, coe_smul_w1p0, coe_smul_w1p0] at h0
  have hval_eq : TauCeti.W1p.value (g 0 • (φ 0 : TauCeti.W1p mu Omega 2) +
      g 1 • (φ 1 : TauCeti.W1p mu Omega 2)) = 0 := by
    rw [hcoe, ← TauCeti.W1p.valueL_apply, map_zero]
  have hzero_ae : (TauCeti.W1p.value (g 0 • (φ 0 : TauCeti.W1p mu Omega 2) +
      g 1 • (φ 1 : TauCeti.W1p mu Omega 2)) : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] 0 := by
    rw [hval_eq]; exact Lp.coeFn_zero ℝ 2 _
  have hval_ae : (fun x => g 0 * TauCeti.W1p.value (φ 0 : TauCeti.W1p mu Omega 2) x +
      g 1 * TauCeti.W1p.value (φ 1 : TauCeti.W1p mu Omega 2) x)
      =ᵐ[mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] 0 := by
    filter_upwards [hzero_ae,
      TauCeti.W1p.value_add_ae (g 0 • (φ 0 : TauCeti.W1p mu Omega 2))
        (g 1 • (φ 1 : TauCeti.W1p mu Omega 2)),
      TauCeti.W1p.value_smul_ae (g 0) (φ 0 : TauCeti.W1p mu Omega 2),
      TauCeti.W1p.value_smul_ae (g 1) (φ 1 : TauCeti.W1p mu Omega 2)] with x hz ha h0 h1
    rw [← hz, ha, Pi.add_apply, h0, h1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hint_zero : ∀ v : TauCeti.W1p0 mu Omega 2,
      g 0 * ⟪TauCeti.W1p.value (φ 0 : TauCeti.W1p mu Omega 2),
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)⟫_ℝ +
      g 1 * ⟪TauCeti.W1p.value (φ 1 : TauCeti.W1p mu Omega 2),
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)⟫_ℝ = 0 := fun v => by
    have hi : ∀ u : TauCeti.W1p0 mu Omega 2, Integrable (fun x =>
        TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x)
        (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) := fun u => by
      have h := L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2))
        (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2))
      simp only [RCLike.inner_apply, RCLike.conj_to_real] at h; exact h
    rw [TauCeti.W1p.inner_value_eq_setIntegral, TauCeti.W1p.inner_value_eq_setIntegral,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi (φ 0)).const_mul _) ((hi (φ 1)).const_mul _)]
    have hae_mul : (fun x => g 0 * (TauCeti.W1p.value (φ 0 : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) +
        g 1 * (TauCeti.W1p.value (φ 1 : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x))
        =ᵐ[mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))] fun _ => (0 : ℝ) := by
      filter_upwards [hval_ae] with x hx
      rw [Pi.zero_apply] at hx
      have hfac : ∀ a b c d e : ℝ, a * (b * e) + c * (d * e) = (a * b + c * d) * e :=
        fun _ _ _ _ _ => by ring
      rw [hfac, hx, zero_mul]
    rw [integral_congr_ae hae_mul, integral_zero]
  have hg0 : g 0 = 0 := by
    have hM10 : ⟪TauCeti.W1p.value (φ 1 : TauCeti.W1p mu Omega 2),
        TauCeti.W1p.value (φ 0 : TauCeti.W1p mu Omega 2)⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans hM01
    have hin := hint_zero (φ 0)
    rw [hM10, mul_zero, add_zero] at hin
    exact (mul_eq_zero.mp hin).resolve_right hM00.ne'
  have hg1 : g 1 = 0 := by
    have hin := hint_zero (φ 1)
    rw [hM01, mul_zero, zero_add] at hin
    exact (mul_eq_zero.mp hin).resolve_right hM11.ne'
  intro i; fin_cases i <;> assumption

private lemma existsUnique_wkp_two_continuousState_quarter (hρ : (0 : ℝ) < 1 / 4) :
    ∃! W : TauCeti.Wkp volume unitCube 2 2,
      TauCeti.Wkp.lowerOrder 1 W =
        (continuousState hρ (TauCeti.Wkp.value 2 smoothTargetWkp) :
          TauCeti.W1p volume unitCube 2) :=
  TauCeti.PDE.existsUnique_wkp_two_of_isWeakSolutionDirichlet_polyhedronBox (fun _ => zero_lt_one)
    (isWeakSolutionDirichlet_of_isWeakReactionDiffusion_quarter _ _
      (isWeakReactionDiffusion_continuousState hρ _))

private lemma sin_pi_half_eq_one : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]

private lemma continuousState_quarter_smoothTarget_ne_zero (hρ : (0 : ℝ) < 1 / 4) :
    continuousState hρ (TauCeti.Wkp.value 2 smoothTargetWkp) ≠ 0 := by
  rw [(smoothStateW1p0_eq_continuousState hρ).symm]
  intro hu0
  have hval0 : TauCeti.W1p.value (smoothStateW1p0 hρ : TauCeti.W1p volume unitCube 2) = 0 := by
    rw [← TauCeti.W1p0.valueL_apply, hu0, map_zero]
  have hae0 : (smoothState (1 / 4) : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] 0 := by
    filter_upwards [value_smoothStateW1p0_ae hρ, Lp.coeFn_zero ℝ 2
      (volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3))))] with x hx1 hx2
    rw [← hx1, hval0, hx2, Pi.zero_apply]
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ : Fin 3 => (1 / 2 : ℝ)
  have h0 : smoothState (1 / 4) x₀ = 0 := Measure.eqOn_open_of_ae_eq hae0 unitCube.isOpen
    (smoothState_contDiff (1 / 4)).continuous.continuousOn continuous_const.continuousOn
    fun _ => ⟨by norm_num, by norm_num⟩
  have hpos_val : 0 < smoothState (1 / 4) x₀ := by
    rw [smoothState_apply, smoothTarget_apply, sin_pi_half_eq_one]; positivity
  linarith

private lemma exists_firstModeW1p0 :
    ∃ u : TauCeti.W1p0 volume unitCube 2,
      (TauCeti.W1p.value (u : TauCeti.W1p volume unitCube 2) : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] smoothTarget ∧
      TauCeti.W1p.value (u : TauCeti.W1p volume unitCube 2) ≠ 0 ∧
      ∀ v : TauCeti.W1p0 volume unitCube 2, dirichletInner u v = (3 * Real.pi ^ 2) *
        ⟪TauCeti.W1p.value (u : TauCeti.W1p volume unitCube 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume unitCube 2)⟫_ℝ := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ : Fin 3 => (1 / 2 : ℝ)
  refine unitCube_eigenmode_exists_and_ne_zero smoothTarget_contDiff
    (fun _ hx => smoothTarget_eq_zero_of_mem_frontier hx) laplacian_smoothTarget
    (x_pt := x₀) (fun _ => ⟨by norm_num, by norm_num⟩) ?_
  rw [smoothTarget_apply, sin_pi_half_eq_one]; norm_num

private def firstModeW1p0 : TauCeti.W1p0 volume unitCube 2 :=
  Classical.choose exists_firstModeW1p0

private lemma firstModeW1p0_spec :
    (TauCeti.W1p.value (firstModeW1p0 : TauCeti.W1p volume unitCube 2) :
      EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] smoothTarget ∧
    TauCeti.W1p.value (firstModeW1p0 : TauCeti.W1p volume unitCube 2) ≠ 0 ∧
    ∀ v : TauCeti.W1p0 volume unitCube 2, dirichletInner firstModeW1p0 v = (3 * Real.pi ^ 2) *
      ⟪TauCeti.W1p.value (firstModeW1p0 : TauCeti.W1p volume unitCube 2),
        TauCeti.W1p.value (v : TauCeti.W1p volume unitCube 2)⟫_ℝ :=
  Classical.choose_spec exists_firstModeW1p0

private lemma exists_secondModeW1p0 :
    ∃ u : TauCeti.W1p0 volume unitCube 2,
      (TauCeti.W1p.value (u : TauCeti.W1p volume unitCube 2) : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] secondMode ∧
      TauCeti.W1p.value (u : TauCeti.W1p volume unitCube 2) ≠ 0 ∧
      ∀ v : TauCeti.W1p0 volume unitCube 2, dirichletInner u v = (6 * Real.pi ^ 2) *
        ⟪TauCeti.W1p.value (u : TauCeti.W1p volume unitCube 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume unitCube 2)⟫_ℝ := by
  let x₁ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun i : Fin 3 => if i = 0 then (1 / 4 : ℝ) else 1 / 2
  have hsin2 : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  refine unitCube_eigenmode_exists_and_ne_zero secondMode_contDiff
    (fun _ hx => secondMode_eq_zero_of_mem_frontier hx) laplacian_secondMode
    (x_pt := x₁) (fun m => by by_cases hm : m = 0 <;> simp [x₁, hm] <;> norm_num) ?_
  have hx : x₁ 0 = 1 / 4 ∧ x₁ 1 = 1 / 2 ∧ x₁ 2 = 1 / 2 := by simp [x₁]
  change Real.sin (2 * Real.pi * x₁ 0) * Real.sin (Real.pi * x₁ 1) * Real.sin (Real.pi * x₁ 2) ≠ 0
  rw [hx.1, hx.2.1, hx.2.2, hsin2, sin_pi_half_eq_one]; norm_num

private def secondModeW1p0 : TauCeti.W1p0 volume unitCube 2 :=
  Classical.choose exists_secondModeW1p0

private lemma secondModeW1p0_spec :
    (TauCeti.W1p.value (secondModeW1p0 : TauCeti.W1p volume unitCube 2) :
      EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (unitCube : Set (EuclideanSpace ℝ (Fin 3)))] secondMode ∧
    TauCeti.W1p.value (secondModeW1p0 : TauCeti.W1p volume unitCube 2) ≠ 0 ∧
    ∀ v : TauCeti.W1p0 volume unitCube 2, dirichletInner secondModeW1p0 v = (6 * Real.pi ^ 2) *
      ⟪TauCeti.W1p.value (secondModeW1p0 : TauCeti.W1p volume unitCube 2),
        TauCeti.W1p.value (v : TauCeti.W1p volume unitCube 2)⟫_ℝ :=
  Classical.choose_spec exists_secondModeW1p0

private def galerkinPhi (i : Fin 2) : TauCeti.W1p0 volume unitCube 2 :=
  if i = 0 then firstModeW1p0 else secondModeW1p0

private lemma galerkinPhi_zero : galerkinPhi 0 = firstModeW1p0 := by simp [galerkinPhi]
private lemma galerkinPhi_one : galerkinPhi 1 = secondModeW1p0 := by simp [galerkinPhi]

private def galerkinK : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => dirichletInner (galerkinPhi i) (galerkinPhi j)

private def galerkinM : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  ⟪TauCeti.W1p.value (galerkinPhi i : TauCeti.W1p volume unitCube 2),
    TauCeti.W1p.value (galerkinPhi j : TauCeti.W1p volume unitCube 2)⟫_ℝ

private lemma inner_value_self_eq_norm_sq (u : TauCeti.W1p volume unitCube 2) :
    ⟪TauCeti.W1p.value u, TauCeti.W1p.value u⟫_ℝ = ‖TauCeti.W1p.value u‖ ^ 2 := by
  rw [TauCeti.W1p.inner_value_eq_setIntegral, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
  simp_rw [sq]

private lemma galerkin_modes_orthogonal :
    ⟪TauCeti.W1p.value (firstModeW1p0 : TauCeti.W1p volume unitCube 2),
      TauCeti.W1p.value (secondModeW1p0 : TauCeti.W1p volume unitCube 2)⟫_ℝ = 0 := by
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hdiff : (3 * Real.pi ^ 2) *
      ⟪TauCeti.W1p.value (firstModeW1p0 : TauCeti.W1p volume unitCube 2),
        TauCeti.W1p.value (secondModeW1p0 : TauCeti.W1p volume unitCube 2)⟫_ℝ =
      (6 * Real.pi ^ 2) *
      ⟪TauCeti.W1p.value (firstModeW1p0 : TauCeti.W1p volume unitCube 2),
        TauCeti.W1p.value (secondModeW1p0 : TauCeti.W1p volume unitCube 2)⟫_ℝ := by
    rw [← firstModeW1p0_spec.2.2 secondModeW1p0, dirichletInner_comm firstModeW1p0,
      secondModeW1p0_spec.2.2 firstModeW1p0, real_inner_comm]
  nlinarith

private lemma galerkin_KM_properties (hρ : (0 : ℝ) < 1 / 4) :
    LinearIndependent ℝ galerkinPhi ∧
    galerkinK ≠ 0 ∧ galerkinK.PosSemidef ∧ galerkinK.PosDef ∧
    galerkinM ≠ 1 ∧ galerkinM.PosDef ∧
    (reactionDiffusionMatrix (1 / 4) galerkinK galerkinM).PosDef ∧
    0 < min (galerkinM 0 0) (galerkinM 1 1) ∧
    ∀ {ρ' : ℝ}, ρ' ∈ Set.Ioc (0 : ℝ) 1 → ∀ (x : Fin 2 → ℝ), x ≠ 0 →
      min (galerkinM 0 0) (galerkinM 1 1) ≤
        (x ⬝ᵥ (reactionDiffusionMatrix ρ' galerkinK galerkinM *ᵥ x)) / (x ⬝ᵥ x) ∧
      (x ⬝ᵥ (reactionDiffusionMatrix ρ' galerkinK galerkinM *ᵥ x)) / (x ⬝ᵥ x) ≤
        max ((galerkinK + galerkinM) 0 0) ((galerkinK + galerkinM) 1 1) := by
  have hM01_in : galerkinM 0 1 = 0 := by
    change ⟪TauCeti.W1p.value (galerkinPhi 0 : TauCeti.W1p volume unitCube 2),
      TauCeti.W1p.value (galerkinPhi 1 : TauCeti.W1p volume unitCube 2)⟫_ℝ = 0
    rw [galerkinPhi_zero, galerkinPhi_one]; exact galerkin_modes_orthogonal
  have hM10 : galerkinM 1 0 = 0 := by
    change ⟪TauCeti.W1p.value (galerkinPhi 1 : TauCeti.W1p volume unitCube 2),
      TauCeti.W1p.value (galerkinPhi 0 : TauCeti.W1p volume unitCube 2)⟫_ℝ = 0
    rw [real_inner_comm]; exact hM01_in
  have hK01 : galerkinK 0 1 = 0 := by
    change dirichletInner (galerkinPhi 0) (galerkinPhi 1) = 0
    rw [galerkinPhi_zero, galerkinPhi_one, firstModeW1p0_spec.2.2 secondModeW1p0,
      galerkin_modes_orthogonal, mul_zero]
  have hK10 : galerkinK 1 0 = 0 := by
    change dirichletInner (galerkinPhi 1) (galerkinPhi 0) = 0; rw [dirichletInner_comm]; exact hK01
  have hM00_in : 0 < galerkinM 0 0 := by
    change 0 < ⟪TauCeti.W1p.value (galerkinPhi 0 : TauCeti.W1p volume unitCube 2),
      TauCeti.W1p.value (galerkinPhi 0 : TauCeti.W1p volume unitCube 2)⟫_ℝ
    rw [galerkinPhi_zero, inner_value_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr firstModeW1p0_spec.2.1)
  have hM11_in : 0 < galerkinM 1 1 := by
    change 0 < ⟪TauCeti.W1p.value (galerkinPhi 1 : TauCeti.W1p volume unitCube 2),
      TauCeti.W1p.value (galerkinPhi 1 : TauCeti.W1p volume unitCube 2)⟫_ℝ
    rw [galerkinPhi_one, inner_value_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr secondModeW1p0_spec.2.1)
  have hK00_pos : 0 < galerkinK 0 0 := by
    change 0 < dirichletInner (galerkinPhi 0) (galerkinPhi 0)
    rw [galerkinPhi_zero, firstModeW1p0_spec.2.2 firstModeW1p0]
    exact mul_pos (by positivity) (by rw [← galerkinPhi_zero]; exact hM00_in)
  have hK11_pos : 0 < galerkinK 1 1 := by
    change 0 < dirichletInner (galerkinPhi 1) (galerkinPhi 1)
    rw [galerkinPhi_one, secondModeW1p0_spec.2.2 secondModeW1p0]
    exact mul_pos (by positivity) (by rw [← galerkinPhi_one]; exact hM11_in)
  have hM00_lt : galerkinM 0 0 < 1 := by
    have hM_int : galerkinM 0 0 =
        ∫ x in (unitCube : Set (EuclideanSpace ℝ (Fin 3))), (smoothTarget x) ^ 2 := by
      change ⟪TauCeti.W1p.value (galerkinPhi 0 : TauCeti.W1p volume unitCube 2),
        TauCeti.W1p.value (galerkinPhi 0 : TauCeti.W1p volume unitCube 2)⟫_ℝ = _
      rw [galerkinPhi_zero, TauCeti.W1p.inner_value_eq_setIntegral]
      exact integral_congr_ae (by filter_upwards [firstModeW1p0_spec.1] with x hx; rw [hx, sq])
    rw [hM_int]; exact setIntegral_sq_smoothTarget_lt_one
  exact ⟨linearIndependent_of_orthogonal_pos galerkinPhi hM01_in hM00_in hM11_in,
    diag2_matrix_preconditioner_properties hρ hK00_pos hK11_pos hK01 hK10
      hM00_in hM11_in hM01_in hM10 hM00_lt⟩

/-- **Joint intended-domain non-vacuity witness on `Ω = (0, 1)³`.**
Instantiates the full optimal control, polyhedral `H²` regularity, and reaction-diffusion
preconditioner pipeline on `unitCube = (0, 1)³` with `uBar = smoothTargetWkp ∈ H¹₀(Ω) ∩ H²(Ω)`
and `ρ = 1 / 4 ∈ (0, 1]`:
1. `u_ρ = continuousState hρ (TauCeti.Wkp.value 2 uBar)` is nonzero in `H¹₀(Ω)`;
2. `u_ρ` admits a unique global `W^{2,2}(Ω)` regularity lift `W_ρ` via
   `TauCeti.PDE.existsUnique_wkp_two_of_isWeakSolutionDirichlet_polyhedronBox`;
3. there exist linearly independent `H¹₀(Ω)` modes `φ : Fin 2 → TauCeti.W1p0 volume unitCube 2`
   whose genuine `Fin 2` Galerkin stiffness and mass matrices `K, M : Matrix (Fin 2) (Fin 2) ℝ`
   satisfy `K ≠ 0`, `K.PosSemidef`, `K.PosDef`, `M ≠ 1`, `M.PosDef`,
   `(reactionDiffusionMatrix (1 / 4) K M).PosDef`, and uniform Rayleigh-quotient bounds on
   `[min (M 0 0) (M 1 1), max ((K + M) 0 0) ((K + M) 1 1)]` with `0 < min (M 0 0) (M 1 1)` for
   all `ρ' ∈ (0, 1]` and nonzero `x : Fin 2 → ℝ`. -/
theorem exists_intendedDomain_unitCube_joint_witness :
    ∃ (hρ : (0 : ℝ) < 1 / 4)
      (φ : Fin 2 → TauCeti.W1p0 volume unitCube 2)
      (K M : Matrix (Fin 2) (Fin 2) ℝ),
      let u_ρ := continuousState hρ (TauCeti.Wkp.value 2 smoothTargetWkp)
      ((1 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) ∧
      (TauCeti.Wkp.lowerOrder 1 smoothTargetWkp ∈ TauCeti.w1p0Submodule volume unitCube 2) ∧
      (u_ρ ≠ 0) ∧
      (∃! W_ρ : TauCeti.Wkp volume unitCube 2 2,
        TauCeti.Wkp.lowerOrder 1 W_ρ = (u_ρ : TauCeti.W1p volume unitCube 2)) ∧
      LinearIndependent ℝ φ ∧
      (∀ i j : Fin 2, K i j = dirichletInner (φ i) (φ j)) ∧
      (∀ i j : Fin 2, M i j =
        ⟪TauCeti.W1p.value (φ i : TauCeti.W1p volume unitCube 2),
          TauCeti.W1p.value (φ j : TauCeti.W1p volume unitCube 2)⟫_ℝ) ∧
      K ≠ 0 ∧ K.PosSemidef ∧ K.PosDef ∧ M ≠ 1 ∧ M.PosDef ∧
      (reactionDiffusionMatrix (1 / 4) K M).PosDef ∧
      0 < min (M 0 0) (M 1 1) ∧
      ∀ {ρ' : ℝ}, ρ' ∈ Set.Ioc (0 : ℝ) 1 → ∀ (x : Fin 2 → ℝ), x ≠ 0 →
        min (M 0 0) (M 1 1) ≤ (x ⬝ᵥ (reactionDiffusionMatrix ρ' K M *ᵥ x)) / (x ⬝ᵥ x) ∧
        (x ⬝ᵥ (reactionDiffusionMatrix ρ' K M *ᵥ x)) / (x ⬝ᵥ x) ≤
          max ((K + M) 0 0) ((K + M) 1 1) := by
  have hρ : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨hlin, hKM⟩ := galerkin_KM_properties hρ
  exact ⟨hρ, galerkinPhi, galerkinK, galerkinM, ⟨by norm_num, by norm_num⟩,
    smoothTargetWkp_mem_w1p0, continuousState_quarter_smoothTarget_ne_zero hρ,
    existsUnique_wkp_two_continuousState_quarter hρ, hlin,
    fun _ _ => rfl, fun _ _ => rfl, hKM⟩

end JointIntendedDomainWitness

end Papers.arxiv_2102_03515
