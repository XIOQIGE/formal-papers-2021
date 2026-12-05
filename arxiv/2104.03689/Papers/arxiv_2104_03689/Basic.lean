/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Grafke, Sebastian Scholtes, Alfred
   Wagner, Maria G. Westdickenberg, "Numerics and analysis of Cahn--Hilliard critical points",
   arXiv:2104.03689v2, https://arxiv.org/abs/2104.03689. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.CahnHilliard.Soliton
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cahn–Hilliard Critical Points on the Flat Torus: Core Definitions

Foundational definitions for the Cahn–Hilliard energy landscape in the critical droplet-nucleation
regime on the `d`-dimensional flat torus `𝕋_{φL} = (ℝ / (φL)ℤ)^d` (`Fin d → AddCircle (φ * L)`),
including double-well potentials `G`, smooth phase cutoffs `χ`, the droplet volume functional `ν`,
the renormalized Cahn–Hilliard energy `ℰ_φ^ξ`, the sharp-interface limit functional `f_ξ`, the
Euler–Lagrange equation `Δ u = f(u)`, the String Method normal projection, cited uniform bounds,
and Steiner symmetry at the origin.

## Main declarations

* `TorusDomain`, `toTorus`, `fundamentalCube`, `IsTorusPeriodic`, `liftFromTorus`: the
  `d`-dimensional flat torus of period `p = φ * L` and its open fundamental cell `(-p/2, p/2)^d`.
* `IsDoubleWellPotential`, `isDoubleWellPotential_doubleWellPotential`: non-degenerate double-well
  potential conditions and verification for `CahnHilliard.doubleWellPotential`.
* `IsPhaseCutoff`, `dropletVolume`, `hasPrescribedMean`, `AdmissiblePhaseSpace`,
  `constant_mem_admissiblePhaseSpace`, `VolumeConstrainedSpace`, `renormalizedEnergy`,
  `sharpInterfaceEnergy`: renormalized and volume-constrained `H¹ ∩ L⁴` spaces and energies.
* `elNonlinearity`, `SatisfiesCahnHilliardEL`, `satisfiesCahnHilliardEL_iff_laplacian_eq`:
  Euler–Lagrange equation `-φ Δ u + φ⁻¹ G'(u) + λ_φ + λ_ω χ'(u) = 0` rewritten as `Δ u = f(u)`.
* `normalGradComponent`, `inner_normalGradComponent_self`, `normalGradComponent_eq_zero_iff`:
  normal component of a gradient field orthogonal to a unit tangent vector in the String Method.
* `SatisfiesUniformBounds`, `IsSteinerSymmetricAtOrigin`, `gaussianBump`,
  `isSteinerSymmetricAtOrigin_gaussianBump`: cited uniform bounds and Steiner symmetry /
  ray-monotonicity properties on the fundamental cell, with a concrete Gaussian bump witness.

## Source correspondence

* `GSWW_arxiv_v2.tex` (`arXiv:2104.03689v2`):
  * `\label{ephi}`, `\label{nu}`: `renormalizedEnergy`,
    `AdmissiblePhaseSpace`, `dropletVolume`.
  * `\label{rem:G}`: `IsDoubleWellPotential`, `isDoubleWellPotential_doubleWellPotential`.
  * `\label{f}`: `sharpInterfaceEnergy`.
  * `\label{ss:string}`: `normalGradComponent`.
  * `\label{X-phi}`, `\label{rhs}`:
    `VolumeConstrainedSpace`, `SatisfiesUniformBounds`, `SatisfiesCahnHilliardEL`,
    `IsSteinerSymmetricAtOrigin`, `elNonlinearity`.

## Formalization notes

None in this module; see `Papers/arxiv_2104_03689/README.md` for Section 4.1 notes.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2104_03689

/-! ### Flat Torus and Fundamental Cell -/

/-- The `d`-dimensional flat torus `𝕋_p = (ℝ / pℤ)^d` of side length `p`. -/
abbrev TorusDomain (d : ℕ) (p : ℝ) : Type :=
  Fin d → AddCircle p

/-- The canonical covering projection `ℝ^d → 𝕋_p` sending `x` to `([xᵢ])ᵢ`. -/
def toTorus (d : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : TorusDomain d p :=
  fun i ↦ (x i : AddCircle p)

/-- Coordinate evaluation of `toTorus`. -/
@[simp]
theorem toTorus_apply (d : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    toTorus d p x i = (x i : AddCircle p) :=
  rfl

/-- `toTorus` maps `0` to `0`. -/
@[simp]
theorem toTorus_zero (d : ℕ) (p : ℝ) : toTorus d p 0 = 0 :=
  funext fun _ ↦ AddCircle.coe_zero (p := p)

/-- The open fundamental cube `(-p/2, p/2)^d ⊆ ℝ^d` centered at the origin. -/
def fundamentalCube (d : ℕ) (p : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i| < p / 2}

/-- Membership in `fundamentalCube d p`. -/
@[simp]
theorem mem_fundamentalCube_iff {d : ℕ} {p : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ fundamentalCube d p ↔ ∀ i : Fin d, |x i| < p / 2 :=
  Iff.rfl

/-- The fundamental cube is open. -/
theorem isOpen_fundamentalCube (d : ℕ) (p : ℝ) : IsOpen (fundamentalCube d p) := by
  have heq : fundamentalCube d p =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i| < p / 2} := by
    ext x
    simp
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  exact isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const

/-- The fundamental cube is convex. -/
theorem convex_fundamentalCube (d : ℕ) (p : ℝ) : Convex ℝ (fundamentalCube d p) := by
  intro x hx y hy a b ha hb hab i
  simp only [mem_fundamentalCube_iff] at hx hy ⊢
  have hcoord : (a • x + b • y) i = a * x i + b * y i := by simp
  rw [hcoord]
  calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * (p / 2) + b * (p / 2) := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp only [zero_mul, zero_add] at hab ⊢
          simpa [hab] using hy i
        · have h1 : a * |x i| < a * (p / 2) := mul_lt_mul_of_pos_left (hx i) ha'
          have h2 : b * |y i| ≤ b * (p / 2) := mul_le_mul_of_nonneg_left (hy i).le hb
          linarith
    _ = p / 2 := by linear_combination (p / 2) * hab

/-- The origin belongs to `fundamentalCube d p` whenever `0 < p`. -/
theorem zero_mem_fundamentalCube {d : ℕ} {p : ℝ} (hp : 0 < p) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ fundamentalCube d p := fun _ ↦ by
  simp [half_pos hp]

/-- Coordinate reflection preserves `fundamentalCube d p`. -/
theorem update_neg_mem_fundamentalCube {d : ℕ} {p : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ fundamentalCube d p) (i : Fin d) :
    WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (-(WithLp.ofLp x i))) ∈
      fundamentalCube d p := by
  intro j
  by_cases hij : j = i
  · subst hij
    simpa using hx j
  · simpa [Function.update_of_ne hij] using hx j

/-- Periodicity with respect to the lattice `(pℤ)^d` in `ℝ^d`. -/
def IsTorusPeriodic (d : ℕ) (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ),
    u (x + WithLp.toLp 2 (fun i ↦ (m i : ℝ) * p)) = u x

/-- Lift a function on the flat torus `𝕋_p` to a `p`-periodic function on `ℝ^d`. -/
def liftFromTorus (d : ℕ) (p : ℝ) (U : TorusDomain d p → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  U ∘ toTorus d p

/-- Evaluation of `liftFromTorus`. -/
@[simp]
theorem liftFromTorus_apply (d : ℕ) (p : ℝ) (U : TorusDomain d p → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    liftFromTorus d p U x = U (toTorus d p x) :=
  rfl

/-- Every function lifted from `𝕋_p` is `(pℤ)^d`-periodic. -/
theorem isTorusPeriodic_liftFromTorus (d : ℕ) (p : ℝ) (U : TorusDomain d p → ℝ) :
    IsTorusPeriodic d p (liftFromTorus d p U) := by
  intro x m
  simp only [liftFromTorus_apply]
  congr 1
  ext i
  simp only [toTorus_apply, WithLp.ofLp_add, Pi.add_apply, ← zsmul_eq_mul,
    AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-! ### Double-Well Potential and Phase Cutoffs -/

/-- Non-degenerate double-well potential `G : ℝ → ℝ` with strict global minima `0` at `± 1`,
monotonicity on `[-1, 0]` and `[0, 1]`, and positive second derivatives at `± 1`. -/
def IsDoubleWellPotential (G : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ G ∧
  (∀ x : ℝ, x ≠ -1 → x ≠ 1 → 0 < G x) ∧
  G (-1) = 0 ∧ G 1 = 0 ∧
  (∀ x ∈ Icc (-1 : ℝ) 0, 0 ≤ deriv G x) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, deriv G x ≤ 0) ∧
  0 < deriv (deriv G) (-1) ∧ 0 < deriv (deriv G) 1

/-- The canonical quartic potential `CahnHilliard.doubleWellPotential` (`(u^2 - 1)^2 / 4`)
satisfies `IsDoubleWellPotential`. -/
theorem isDoubleWellPotential_doubleWellPotential :
    IsDoubleWellPotential CahnHilliard.doubleWellPotential := by
  refine ⟨CahnHilliard.contDiff_doubleWellPotential, ?_,
    CahnHilliard.doubleWellPotential_neg_one, CahnHilliard.doubleWellPotential_one,
    ?_, ?_, ?_, ?_⟩
  · intro x hxm1 hx1
    exact (CahnHilliard.doubleWellPotential_pos_iff x).mpr ⟨hx1, hxm1⟩
  · intro x hx
    rw [CahnHilliard.deriv_doubleWellPotential]
    have h1 : x ≤ 0 := hx.2
    have h2 : x ^ 2 - 1 ≤ 0 := by nlinarith [hx.1, hx.2]
    nlinarith
  · intro x hx
    rw [CahnHilliard.deriv_doubleWellPotential]
    have h1 : 0 ≤ x := hx.1
    have h2 : x ^ 2 - 1 ≤ 0 := by nlinarith [hx.1, hx.2]
    nlinarith
  · have hder : deriv CahnHilliard.doubleWellPotential = fun x : ℝ ↦ x * (x ^ 2 - 1) :=
      funext CahnHilliard.deriv_doubleWellPotential
    have h2 : deriv (deriv CahnHilliard.doubleWellPotential) (-1) = 2 := by
      rw [hder]
      have hd : HasDerivAt (fun x : ℝ ↦ x * (x ^ 2 - 1)) 2 (-1) :=
        ((hasDerivAt_id (-1 : ℝ)).fun_mul ((hasDerivAt_pow 2 (-1 : ℝ)).sub_const 1)).congr_deriv
          (by simp only [id_eq]; ring)
      exact hd.deriv
    linarith
  · have hder : deriv CahnHilliard.doubleWellPotential = fun x : ℝ ↦ x * (x ^ 2 - 1) :=
      funext CahnHilliard.deriv_doubleWellPotential
    have h2 : deriv (deriv CahnHilliard.doubleWellPotential) 1 = 2 := by
      rw [hder]
      have hd : HasDerivAt (fun x : ℝ ↦ x * (x ^ 2 - 1)) 2 1 :=
        ((hasDerivAt_id (1 : ℝ)).fun_mul ((hasDerivAt_pow 2 (1 : ℝ)).sub_const 1)).congr_deriv
          (by simp only [id_eq]; ring)
      exact hd.deriv
    linarith

/-- Smooth phase indicator `χ : ℝ → ℝ` for `φ > 0` vanishing for `s ≤ 1 - 2 φ^{1/3}` and equal
to `1` for `s ≥ 1 - φ^{1/3}`. -/
def IsPhaseCutoff (φ : ℝ) (χ : ℝ → ℝ) : Prop :=
  0 < φ ∧
  ContDiff ℝ ∞ χ ∧
  (∀ s : ℝ, s ≤ 1 - 2 * φ ^ ((1 : ℝ) / 3) → χ s = 0) ∧
  (∀ s : ℝ, 1 - φ ^ ((1 : ℝ) / 3) ≤ s → χ s = 1)

/-! ### Function Spaces, Renormalized Energy, and Euler–Lagrange Equation -/

/-- Droplet "volume" `ν(u) := ∫_{𝕋_p} χ(u) dx`. -/
def dropletVolume {d : ℕ} (p : ℝ) [Fact (0 < p)] (χ : ℝ → ℝ) (U : TorusDomain d p → ℝ) : ℝ :=
  ∫ x : TorusDomain d p, χ (U x)

/-- Definitional unfolding lemma for `dropletVolume`. -/
theorem dropletVolume_def {d : ℕ} (p : ℝ) [Fact (0 < p)] (χ : ℝ → ℝ)
    (U : TorusDomain d p → ℝ) :
    dropletVolume p χ U = ∫ x : TorusDomain d p, χ (U x) :=
  rfl

/-- Mean value constraint `⨍_{𝕋_p} u dx = -1 + φ`. -/
def hasPrescribedMean {d : ℕ} (p : ℝ) [Fact (0 < p)] (φ : ℝ) (U : TorusDomain d p → ℝ) : Prop :=
  (⨍ x : TorusDomain d p, U x) = -1 + φ

/-- Membership characterization for `hasPrescribedMean`. -/
theorem hasPrescribedMean_iff {d : ℕ} {p : ℝ} [Fact (0 < p)] {φ : ℝ}
    {U : TorusDomain d p → ℝ} :
    hasPrescribedMean p φ U ↔ (⨍ x : TorusDomain d p, U x) = -1 + φ :=
  Iff.rfl

/-- Admissible phase space `X_φ` of functions on `𝕋_p` in `H¹ ∩ L⁴` with mean `-1 + φ`,
where `H¹(𝕋_p)` regularity is expressed via an `L²`-integrable global weak Fréchet derivative
`TauCeti.HasWeakFDerivOn` of the periodic lift `liftFromTorus d p U` on `ℝ^d`. -/
def AdmissiblePhaseSpace {d : ℕ} (p : ℝ) [Fact (0 < p)] (φ : ℝ) : Set (TorusDomain d p → ℝ) :=
  {U | MemLp U 2 volume ∧ MemLp U 4 volume ∧
    (∃ D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      TauCeti.HasWeakFDerivOn volume ⊤ (liftFromTorus d p U) D ∧
      MemLp D 2 (volume.restrict (fundamentalCube d p))) ∧
    hasPrescribedMean p φ U}

/-- Membership characterization for `AdmissiblePhaseSpace`. -/
@[simp]
theorem mem_admissiblePhaseSpace_iff {d : ℕ} {p : ℝ} [Fact (0 < p)] {φ : ℝ}
    {U : TorusDomain d p → ℝ} :
    U ∈ AdmissiblePhaseSpace p φ ↔
      MemLp U 2 volume ∧ MemLp U 4 volume ∧
      (∃ D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
        TauCeti.HasWeakFDerivOn volume ⊤ (liftFromTorus d p U) D ∧
        MemLp D 2 (volume.restrict (fundamentalCube d p))) ∧
      hasPrescribedMean p φ U :=
  Iff.rfl

/-- Any continuous function `U : TorusDomain d p → ℝ` whose periodic lift is `C¹` and has mean
`-1 + φ` belongs to `AdmissiblePhaseSpace p φ`. -/
theorem mem_admissiblePhaseSpace_of_continuous_contDiff {d : ℕ} {p : ℝ} [hp : Fact (0 < p)]
    {φ : ℝ} {U : TorusDomain d p → ℝ} (hU_cont : Continuous U)
    (hU_cd : ContDiff ℝ 1 (liftFromTorus d p U)) (hmean : hasPrescribedMean p φ U) :
    U ∈ AdmissiblePhaseSpace p φ := by
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_norm.comp hU_cont).continuousOn
  have hmem2 : MemLp U 2 volume :=
    MemLp.of_bound hU_cont.aestronglyMeasurable ‖U x₀‖
      (ae_of_all _ fun x ↦ hx₀_max (mem_univ x))
  have hmem4 : MemLp U 4 volume :=
    MemLp.of_bound hU_cont.aestronglyMeasurable ‖U x₀‖
      (ae_of_all _ fun x ↦ hx₀_max (mem_univ x))
  refine ⟨hmem2, hmem4, ⟨fderiv ℝ (liftFromTorus d p U), ?_, ?_⟩, hmean⟩
  · exact TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hU_cd.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ hU_cd.differentiable one_ne_zero x
  · have hcomp : IsCompact (closure (fundamentalCube d p)) := by
      refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, ?_⟩
      rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
      refine ⟨Real.sqrt d * p, fun x hx ↦ ?_⟩
      obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hx
      have hle : ∀ n, ‖seq n‖ ≤ Real.sqrt d * p := fun n ↦ by
        have hsq : ‖seq n‖ ^ 2 ≤ (Real.sqrt d * p) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          calc ∑ i : Fin d, ‖seq n i‖ ^ 2
              ≤ ∑ _i : Fin d, p ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                  rw [Real.norm_eq_abs]
                  have hi : |seq n i| < p / 2 := hseq_mem n i
                  have hp_pos : 0 < p := hp.out
                  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
            _ = (d : ℝ) * p ^ 2 := by simp
        nlinarith [norm_nonneg (seq n), mul_nonneg (Real.sqrt_nonneg d) hp.out.le]
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hseq_lim)
        (Eventually.of_forall hle)
    have hcont : Continuous (fderiv ℝ (liftFromTorus d p U)) := hU_cd.continuous_fderiv one_ne_zero
    obtain ⟨y₀, _, hy₀_max⟩ := hcomp.exists_isMaxOn
      ⟨0, subset_closure (zero_mem_fundamentalCube hp.out)⟩
      (continuous_norm.comp hcont).continuousOn
    have : IsFiniteMeasure (volume.restrict (fundamentalCube d p)) :=
      ⟨by simpa using lt_of_le_of_lt (measure_mono subset_closure) hcomp.isBounded.measure_lt_top⟩
    exact MemLp.of_bound hcont.aestronglyMeasurable ‖fderiv ℝ (liftFromTorus d p U) y₀‖
      (ae_restrict_of_forall_mem (isOpen_fundamentalCube d p).measurableSet fun x hx ↦
        hy₀_max (subset_closure hx))

/-- The constant background state `u ≡ -1 + φ` belongs to `AdmissiblePhaseSpace p φ`. -/
theorem constant_mem_admissiblePhaseSpace {d : ℕ} (p : ℝ) [hp : Fact (0 < p)] (φ : ℝ) :
    (fun _ : TorusDomain d p ↦ -1 + φ) ∈ AdmissiblePhaseSpace p φ := by
  refine mem_admissiblePhaseSpace_of_continuous_contDiff continuous_const contDiff_const ?_
  unfold hasPrescribedMean
  exact MeasureTheory.average_const (volume : Measure (TorusDomain d p)) (-1 + φ)

/-- Volume-constrained phase space `X_{φ,ω} = {u ∈ X_φ : ν(u) = ω}` with integrability guard
on `χ ∘ U`. -/
def VolumeConstrainedSpace {d : ℕ} (p : ℝ) [Fact (0 < p)] (φ vol : ℝ) (χ : ℝ → ℝ) :
    Set (TorusDomain d p → ℝ) :=
  {U | U ∈ AdmissiblePhaseSpace p φ ∧ Integrable (fun x ↦ χ (U x)) volume ∧
    dropletVolume p χ U = vol}

/-- Membership characterization for `VolumeConstrainedSpace`. -/
@[simp]
theorem mem_volumeConstrainedSpace_iff {d : ℕ} {p : ℝ} [Fact (0 < p)] {φ vol : ℝ}
    {χ : ℝ → ℝ} {U : TorusDomain d p → ℝ} :
    U ∈ VolumeConstrainedSpace p φ vol χ ↔
      U ∈ AdmissiblePhaseSpace p φ ∧ Integrable (fun x ↦ χ (U x)) volume ∧
        dropletVolume p χ U = vol :=
  Iff.rfl

/-- Renormalized Cahn–Hilliard energy `ℰ_φ^ξ(u)` evaluated on a function `u : ℝ^d → ℝ` over the
fundamental cube `Q_p = (-p/2, p/2)^d`. -/
def renormalizedEnergy {d : ℕ} (p φ : ℝ) (G : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in fundamentalCube d p,
    ((φ / 2) * ‖fderiv ℝ u x‖ ^ 2 + (1 / φ) * (G (u x) - G (-1 + φ)))

/-- The constant state `u ≡ -1 + φ` has zero renormalized energy. -/
theorem renormalizedEnergy_const_background (d : ℕ) (p φ : ℝ) (G : ℝ → ℝ) :
    renormalizedEnergy p φ G (fun _ : EuclideanSpace ℝ (Fin d) ↦ -1 + φ) = 0 := by
  simp [renormalizedEnergy]

/-- Sharp-interface limit energy `f_ξ(ν) := C̄₁ ν^{(d-1)/d} - 4ν + 4 ξ^{-(d+1)} ν^2`. -/
def sharpInterfaceEnergy (d : ℕ) (c₀ σ_d ξ ν : ℝ) : ℝ :=
  (c₀ * σ_d ^ ((1 : ℝ) / (d : ℝ)) * (d : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) *
    ν ^ (((d : ℝ) - 1) / (d : ℝ)) - 4 * ν + 4 * ξ ^ (-(d + 1 : ℤ)) * ν ^ 2

/-- The Euler–Lagrange nonlinearity
`f(s) := φ⁻² G'(s) + φ⁻¹ λ_φ + φ⁻¹ λ_ω χ'(s)`. -/
def elNonlinearity (φ lamPhi lamOmega : ℝ) (G χ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / φ ^ 2) * deriv G s + lamPhi / φ + (lamOmega / φ) * deriv χ s

/-- Unfolding lemma for `elNonlinearity`. -/
theorem elNonlinearity_def (φ lamPhi lamOmega : ℝ) (G χ : ℝ → ℝ) (s : ℝ) :
    elNonlinearity φ lamPhi lamOmega G χ s =
      (1 / φ ^ 2) * deriv G s + lamPhi / φ + (lamOmega / φ) * deriv χ s :=
  rfl

/-- Euler–Lagrange equation `-φ Δ u + φ⁻¹ G'(u) + λ_φ + λ_ω χ'(u) = 0` on `Q_p`. -/
def SatisfiesCahnHilliardEL {d : ℕ} (p φ lamPhi lamOmega : ℝ) (G χ : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x ∈ fundamentalCube d p,
    -φ * Δ u x + (1 / φ) * deriv G (u x) + lamPhi + lamOmega * deriv χ (u x) = 0

/-- For `φ ≠ 0`, `-φ Δ u + φ⁻¹ G'(u) + λ_φ + λ_ω χ'(u) = 0` is equivalent to `Δ u = f(u)`. -/
theorem satisfiesCahnHilliardEL_iff_laplacian_eq {d : ℕ} {p φ lamPhi lamOmega : ℝ}
    (hφ : φ ≠ 0) {G χ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    SatisfiesCahnHilliardEL p φ lamPhi lamOmega G χ u ↔
      ∀ x ∈ fundamentalCube d p, Δ u x = elNonlinearity φ lamPhi lamOmega G χ (u x) := by
  constructor
  · intro h x hx
    have h0 := h x hx
    unfold elNonlinearity
    field_simp [hφ] at h0 ⊢
    linarith
  · intro h x hx
    have h0 := h x hx
    unfold elNonlinearity at h0
    rw [h0]
    field_simp [hφ]
    ring

/-! ### String Method Normal Projection -/

/-- The component of a gradient vector `gradV` normal to a unit tangent vector `tauHat`:
`(∇V)^⊥ = ∇V - ⟪∇V, τ̂⟫ τ̂`. -/
def normalGradComponent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradV tauHat : E) : E :=
  gradV - inner ℝ gradV tauHat • tauHat

/-- The normal gradient component is orthogonal to the unit tangent vector `tauHat`. -/
theorem inner_normalGradComponent_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradV : E) {tauHat : E} (htau : ‖tauHat‖ = 1) :
    inner ℝ (normalGradComponent gradV tauHat) tauHat = 0 := by
  simp only [normalGradComponent, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, htau, one_pow, mul_one, sub_self]

/-- The normal gradient component vanishes if and only if `gradV` is proportional to `tauHat`. -/
theorem normalGradComponent_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradV tauHat : E) :
    normalGradComponent gradV tauHat = 0 ↔ gradV = inner ℝ gradV tauHat • tauHat :=
  sub_eq_zero

/-! ### Cited Uniform Bounds and Steiner Symmetry -/

/-- Uniform `L^∞` bounds for volume-constrained minimizers on `Q_p` (`p > 0`, `φ > 0`, bounded
on `Q_p` to guard `sInf`/`sSup`):
`-1 - φ^{1/3} ≤ inf u ≤ -1 + φ ≤ 1 - 2 φ^{1/3} ≤ sup u ≤ 1 + φ^{1/3}`. -/
def SatisfiesUniformBounds {d : ℕ} (p φ : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < p ∧ 0 < φ ∧
  BddBelow (u '' fundamentalCube d p) ∧ BddAbove (u '' fundamentalCube d p) ∧
  -1 - φ ^ ((1 : ℝ) / 3) ≤ sInf (u '' fundamentalCube d p) ∧
  sInf (u '' fundamentalCube d p) ≤ -1 + φ ∧
  -1 + φ ≤ 1 - 2 * φ ^ ((1 : ℝ) / 3) ∧
  1 - 2 * φ ^ ((1 : ℝ) / 3) ≤ sSup (u '' fundamentalCube d p) ∧
  sSup (u '' fundamentalCube d p) ≤ 1 + φ ^ ((1 : ℝ) / 3)

/-- Steiner symmetry and ray-monotonicity properties of a smooth function `u` with unique maximum
at `0` on the fundamental cell `Q_p = (-p/2, p/2)^d`. -/
def IsSteinerSymmetricAtOrigin {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ u (fundamentalCube d p) ∧
  (∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)), x ∈ fundamentalCube d p →
    u (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (-(WithLp.ofLp x i)))) = u x) ∧
  (∀ x ∈ fundamentalCube d p, x ≠ 0 → u x < u 0) ∧
  (∀ (e : EuclideanSpace ℝ (Fin d)), ‖e‖ = 1 → ∀ (s t : ℝ),
    0 ≤ s → s < t → t • e ∈ fundamentalCube d p → u (t • e) < u (s • e)) ∧
  (∀ (e : EuclideanSpace ℝ (Fin d)), ‖e‖ = 1 → (∀ i : Fin d, 0 < e i) →
    ∀ x ∈ fundamentalCube d p, (∀ i : Fin d, 0 < x i) → fderiv ℝ u x e < 0) ∧
  (∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)), x ∈ fundamentalCube d p →
    0 < x i → fderiv ℝ u x (EuclideanSpace.single i 1) < 0) ∧
  (∀ x ∈ fundamentalCube d p, fderiv ℝ u x = 0 ↔ x = 0 ∨ ∀ y ∈ fundamentalCube d p, u x ≤ u y)

/-- Concrete radial Gaussian bump `x ↦ exp(-‖x‖^2)` on `ℝ^d`. -/
def gaussianBump (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x‖ ^ 2)

/-- The radial Gaussian bump `x ↦ exp(-‖x‖^2)` satisfies `IsSteinerSymmetricAtOrigin` on
`fundamentalCube d p` for every `p > 0`. -/
theorem isSteinerSymmetricAtOrigin_gaussianBump {d : ℕ} {p : ℝ} (_hp : 0 < p) :
    IsSteinerSymmetricAtOrigin p (gaussianBump d) := by
  have hcd : ContDiff ℝ ∞ (gaussianBump d) :=
    ((contDiff_id.norm_sq ℝ).neg).exp
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (gaussianBump d) x =
        (-2 * Real.exp (-‖x‖ ^ 2)) • innerSL ℝ x := by
    intro x
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ x) x := by
      simpa [id_eq, ContinuousLinearMap.comp_id] using (hasFDerivAt_id x).norm_sq
    have h2 : HasFDerivAt (gaussianBump d)
        (Real.exp (-‖x‖ ^ 2) • (-((2 : ℕ) • innerSL ℝ x))) x :=
      h1.neg.exp
    rw [h2.fderiv]
    ext v
    simp only [smul_apply, neg_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul]
    ring
  refine ⟨hcd.contDiffOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x _
    simp only [gaussianBump, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : j = i
    · subst hij
      simp
    · simp [Function.update_of_ne hij]
  · intro x _ hx0
    simp only [gaussianBump, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, Real.exp_zero, Real.exp_lt_one_iff]
    have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    nlinarith [sq_pos_of_pos hnpos]
  · intro e he s t hs hst _
    simp only [gaussianBump, norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_nonneg hs,
      abs_of_nonneg (hs.trans hst.le), Real.exp_lt_exp]
    nlinarith
  · intro e he hepos x _ hxpos
    rw [hfderiv x]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hne : Nonempty (Fin d) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have he0 : e = 0 := PiLp.ext fun i ↦ isEmptyElim i
      rw [he0, norm_zero] at he
      norm_num at he
    have hinner : 0 < inner ℝ x e := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial]
      exact Finset.sum_pos (fun i _ ↦ mul_pos (hepos i) (hxpos i)) Finset.univ_nonempty
    have hexp : 0 < Real.exp (-‖x‖ ^ 2) := Real.exp_pos _
    nlinarith
  · intro i x _ hxi
    rw [hfderiv x]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      EuclideanSpace.inner_single_right, RCLike.conj_to_real]
    have hexp : 0 < Real.exp (-‖x‖ ^ 2) := Real.exp_pos _
    nlinarith
  · intro x hx
    constructor
    · intro hfd
      left
      by_contra hx0
      have hval := congrFun (congrArg DFunLike.coe hfd) x
      rw [hfderiv x] at hval
      simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
        zero_apply] at hval
      have hexp : 0 < Real.exp (-‖x‖ ^ 2) := Real.exp_pos _
      have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      nlinarith [sq_pos_of_pos hnpos]
    · rintro (rfl | hmin)
      · rw [hfderiv 0]
        ext v
        simp
      · by_cases hempty : Nonempty (Fin d)
        · exfalso
          let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦
            if 0 ≤ x i then (x i + p / 2) / 2 else (x i - p / 2) / 2
          have hy : y ∈ fundamentalCube d p := by
            intro i
            have hxi := abs_lt.mp (hx i)
            simp only [y]
            split_ifs with h0
            · rw [abs_lt]
              constructor <;> linarith
            · push Not at h0
              rw [abs_lt]
              constructor <;> linarith
          have hnorm_lt : ‖x‖ ^ 2 < ‖y‖ ^ 2 := by
            simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
            refine Finset.sum_lt_sum (fun i _ ↦ ?_)
              ⟨Classical.arbitrary (Fin d), Finset.mem_univ _, ?_⟩
            · have hxi := abs_lt.mp (hx i)
              simp only [y]
              split_ifs with h0
              · have h1 : |x i| = x i := abs_of_nonneg h0
                have h2 : |(x i + p / 2) / 2| = (x i + p / 2) / 2 :=
                  abs_of_nonneg (by linarith)
                rw [h1, h2]
                nlinarith
              · push Not at h0
                have h1 : |x i| = -x i := abs_of_neg h0
                have h2 : |(x i - p / 2) / 2| = -(x i - p / 2) / 2 := by
                  rw [abs_of_neg (by linarith)]
                  ring
                rw [h1, h2]
                nlinarith
            · have hxi := abs_lt.mp (hx (Classical.arbitrary (Fin d)))
              simp only [y]
              split_ifs with h0
              · have h1 : |x (Classical.arbitrary (Fin d))| = x (Classical.arbitrary (Fin d)) :=
                  abs_of_nonneg h0
                have h2 : |(x (Classical.arbitrary (Fin d)) + p / 2) / 2| =
                    (x (Classical.arbitrary (Fin d)) + p / 2) / 2 := abs_of_nonneg (by linarith)
                rw [h1, h2]
                nlinarith
              · push Not at h0
                have h1 : |x (Classical.arbitrary (Fin d))| = -x (Classical.arbitrary (Fin d)) :=
                  abs_of_neg h0
                have h2 : |(x (Classical.arbitrary (Fin d)) - p / 2) / 2| =
                    -(x (Classical.arbitrary (Fin d)) - p / 2) / 2 := by
                  rw [abs_of_neg (by linarith)]
                  ring
                rw [h1, h2]
                nlinarith
          have hlt : gaussianBump d y < gaussianBump d x := by
            simp only [gaussianBump, Real.exp_lt_exp]
            linarith
          exact not_le_of_gt hlt (hmin y hy)
        · rw [not_nonempty_iff] at hempty
          have hx0 : x = 0 := PiLp.ext fun i ↦ isEmptyElim i
          rw [hx0, hfderiv 0]
          ext v
          simp

end Papers.arxiv_2104_03689
