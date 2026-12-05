module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Numerical solution
   of the heat conduction problem with memory", arXiv:2111.14090 (v1),
   https://arxiv.org/abs/2111.14090. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlocal Heat Conduction Models with Flux and Heat-Capacity Memory

This module formalizes the continuum heat conduction hierarchy of Petr N. Vabishchevich,
*Numerical solution of the heat conduction problem with memory*, `arXiv:2111.14090v1`, Section 2,
under standard Lean axioms. All spatial differential operators are formulated coordinate-free
over an arbitrary finite-dimensional real Hilbert space `X` (encompassing `EuclideanSpace ℝ (Fin d)`
for every spatial dimension `d`), using `gradient`, `Laplacian.laplacian`, `fderiv`, `deriv`,
`iteratedDeriv`, `LinearMap.trace`, and Bochner interval integrals `∫ s in (0 : ℝ)..t, ...`.

## Main declarations

* Coordinate-free spatial divergence and Laplacian bridge:
  * `Papers.arxiv_2111_14090.spatialDiv`: spatial divergence
    $\mathrm{div}\,F(x) = \mathrm{tr}(D F(x))$ of a vector field $F : X \to X$, with linearity
    lemmas (`spatialDiv_const`, `spatialDiv_add`, `spatialDiv_sub`, `spatialDiv_smul`,
    `spatialDiv_neg`).
  * `Papers.arxiv_2111_14090.spatialDiv_gradient_eq_laplacian`: fundamental identity
    $\mathrm{div}(\mathrm{grad}\,g)(x) = \Delta g(x)$ for $C^2$ scalar fields.
* Classical Fourier heat conduction:
  * `Papers.arxiv_2111_14090.fourierHeatFlux`: classical Fourier heat flux
    $q(x, t) = -k\,\mathrm{grad}\,T(x, t)$.
  * `Papers.arxiv_2111_14090.IsEnergyConservationLaw`: continuum energy balance
    $\partial_t e + \mathrm{div}\,q = r$.
  * `Papers.arxiv_2111_14090.caloricEnergy`: linear caloric state equation
    $e(x, t) = c\,T(x, t) + e_0(x)$.
  * `Papers.arxiv_2111_14090.fourier_heat_conduction_eq`: parabolic Fourier heat equation
    $c\,\partial_t T - k\,\Delta T = r$.
* Gurtin–Pipkin heat flux memory:
  * `Papers.arxiv_2111_14090.memoryHeatFlux`: hereditary heat flux
    $q(x, t) = -\int_0^t \alpha(t - s)\,\mathrm{grad}\,T(x, s)\,ds$.
  * `Papers.arxiv_2111_14090.spatialDiv_memoryHeatFlux` and
    `Papers.arxiv_2111_14090.gurtin_pipkin_heat_eq`: Leibniz differentiation of `spatialDiv`
    under the Bochner history integral and derivation of the Gurtin–Pipkin integrodifferential
    equation $c\,\partial_t T - \int_0^t \alpha(t - s)\,\Delta T(x, s)\,ds = r(x, t)$.
* Exponential relaxation, Maxwell–Cattaneo law, and hyperbolic heat conduction:
  * `Papers.arxiv_2111_14090.expRelaxationKernel`: single-relaxation-time kernel
    $\alpha(t) = (k / \tau_q) \exp(-t / \tau_q)$, with positivity (`expRelaxationKernel_pos`)
    and strict decrease (`strictAnti_expRelaxationKernel`).
  * `Papers.arxiv_2111_14090.IsMaxwellCattaneoFlux` and
    `Papers.arxiv_2111_14090.maxwell_cattaneo_flux_iff`: two-way equivalence between the
    exponential memory flux integral and the Maxwell–Cattaneo differential law
    $\tau_q\,\partial_t q + q = -k\,\mathrm{grad}\,T$ with zero initial flux $q(x, 0) = 0$.
  * `Papers.arxiv_2111_14090.deriv_spatialDiv_comm` and
    `Papers.arxiv_2111_14090.hyperbolic_heat_conduction_eq`: space-time Schwarz commutation of
    $\partial_t$ and $\mathrm{div}$ and derivation of the damped wave / telegrapher heat equation
    $c\,\tau_q\,\partial_t^2 T + c\,\partial_t T - k\,\Delta T = r + \tau_q\,\partial_t r$.
* Nunziato heat conduction with flux and heat-capacity memory and Dirichlet IBVP:
  * `Papers.arxiv_2111_14090.nunziatoHeatFlux` and
    `Papers.arxiv_2111_14090.nunziatoInternalEnergy`: instantaneous-plus-memory constitutive
    laws corresponding to $\alpha(t) = k\,\delta(t) + \tilde{\alpha}(t)$ and
    $\beta(t) = c\,\delta(t) + \tilde{\beta}(t)$.
  * `Papers.arxiv_2111_14090.hasDerivAt_volterraConvolution`,
    `Papers.arxiv_2111_14090.nunziato_heat_memory_eq`, and
    `Papers.arxiv_2111_14090.nunziato_heat_memory_expanded_eq`: Volterra Leibniz rule and
    full heat-memory equation.
  * `Papers.arxiv_2111_14090.IsDirichletMemoryIBVPSolution` and
    `Papers.arxiv_2111_14090.radialUnitBall_isDirichletMemoryIBVPSolution`: homogeneous Dirichlet
    initial-boundary value problem on bounded domains and a concrete non-degenerate radial exact
    solution witness on the open unit ball in `EuclideanSpace ℝ (Fin d)` for every $d \ge 1$.

## Source correspondence

* Section 2 (`\label{s:2}`, lines 83–164 of `arxiv.tex`):
  * Eq. `\label{2.1}`: `fourierHeatFlux`
  * Eq. `\label{2.2}`: `IsEnergyConservationLaw`
  * Eq. `\label{2.3}`: `caloricEnergy`
  * Eq. `\label{2.4}`: `fourier_heat_conduction_eq`, `fourier_heat_conduction_iff`
  * Eq. `\label{2.5}`: `memoryHeatFlux`
  * Eq. `\label{2.6}`: `spatialDiv_memoryHeatFlux`, `gurtin_pipkin_heat_eq`
  * Eq. `\label{2.7}`: `expRelaxationKernel`, `expRelaxationKernel_pos`,
    `strictAnti_expRelaxationKernel`
  * Eq. `\label{2.8}`: `IsMaxwellCattaneoFlux`, `maxwell_cattaneo_flux_iff`
  * Eq. `\label{2.9}`: `deriv_spatialDiv_comm`, `hyperbolic_heat_conduction_eq`
  * Eq. `\label{2.10}`: `nunziatoHeatFlux`, `nunziatoHeatFlux_zero_memory`
  * Eqs. `\label{2.11}`–`\label{2.12}`: `nunziatoInternalEnergy`,
    `nunziatoInternalEnergy_zero_memory`
  * Eq. `\label{2.13}`: `nunziato_heat_memory_eq_of_differentiableAt`,
    `nunziato_heat_memory_eq`, `nunziato_heat_memory_expanded_eq`
  * Eqs. `\label{2.13}`–`\label{2.15}`: `IsDirichletMemoryIBVPSolution` (with the initial
    condition `\label{2.15}` formulated on the domain `x ∈ Ω`),
    `isDirichletMemoryIBVPSolution_of_energyConservation`,
    `radialUnitBall_isDirichletMemoryIBVPSolution`

## Formalization Notes

None in Section 2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_14090

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology Interval

/-! ### 1. Coordinate-Free Spatial Divergence and Laplacian Bridge -/

section SpatialDivergence

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Coordinate-free spatial divergence $\mathrm{div}\,F(x) = \mathrm{tr}(D F(x))$ of a vector
field $F : X \to X$ on a real inner product space. -/
def spatialDiv (F : X → X) (x : X) : ℝ :=
  LinearMap.trace ℝ X (fderiv ℝ F x).toLinearMap

/-- Unfolding identity for `spatialDiv`. -/
theorem spatialDiv_def (F : X → X) (x : X) :
    spatialDiv F x = LinearMap.trace ℝ X (fderiv ℝ F x).toLinearMap :=
  rfl

/-- Evaluation formula for `spatialDiv`. -/
@[grind =]
theorem spatialDiv_apply (F : X → X) (x : X) :
    spatialDiv F x = LinearMap.trace ℝ X (fderiv ℝ F x).toLinearMap :=
  rfl

/-- Spatial divergence depends only on the local germ of the vector field at `x`. -/
theorem spatialDiv_congr_nhds {F G : X → X} {x : X} (h : F =ᶠ[𝓝 x] G) :
    spatialDiv F x = spatialDiv G x := by
  simp only [spatialDiv, h.fderiv_eq]

/-- The zero vector field has zero spatial divergence everywhere. -/
@[simp]
theorem spatialDiv_zero (x : X) : spatialDiv (0 : X → X) x = 0 := by
  simp [spatialDiv]

/-- Every spatially constant vector field has zero spatial divergence everywhere. -/
@[simp]
theorem spatialDiv_const (c : X) (x : X) : spatialDiv (fun _ : X ↦ c) x = 0 := by
  simp [spatialDiv]

/-- Spatial divergence of a sum of Fréchet-differentiable vector fields. -/
theorem spatialDiv_add {F G : X → X} {x : X}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    spatialDiv (fun y ↦ F y + G y) x = spatialDiv F x + spatialDiv G x := by
  rw [spatialDiv_def, spatialDiv_def, spatialDiv_def, fderiv_fun_add hF hG,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- Spatial divergence of a difference of Fréchet-differentiable vector fields. -/
theorem spatialDiv_sub {F G : X → X} {x : X}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    spatialDiv (fun y ↦ F y - G y) x = spatialDiv F x - spatialDiv G x := by
  rw [spatialDiv_def, spatialDiv_def, spatialDiv_def, fderiv_fun_sub hF hG,
    ContinuousLinearMap.toLinearMap_sub, map_sub]

/-- Spatial divergence commutes with constant real scalar multiplication at a differentiability
point. -/
theorem spatialDiv_smul (c : ℝ) {F : X → X} {x : X} (hF : DifferentiableAt ℝ F x) :
    spatialDiv (fun y ↦ c • F y) x = c * spatialDiv F x := by
  have hsmul : fderiv ℝ (fun y ↦ c • F y) x = c • fderiv ℝ F x :=
    (hF.hasFDerivAt.const_smul c).fderiv
  rw [spatialDiv_def, spatialDiv_def, hsmul,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

/-- Spatial divergence commutes with negation at a differentiability point. -/
theorem spatialDiv_neg {F : X → X} {x : X} (hF : DifferentiableAt ℝ F x) :
    spatialDiv (fun y ↦ -F y) x = -spatialDiv F x := by
  have hneg : fderiv ℝ (fun y ↦ -F y) x = -fderiv ℝ F x := hF.hasFDerivAt.neg.fderiv
  rw [spatialDiv_def, spatialDiv_def, hneg, ContinuousLinearMap.toLinearMap_neg, map_neg]

/-- If a scalar field $g : X \to \mathbb{R}$ is $C^2$ at $x$, then its gradient vector field
$\mathrm{grad}\,g$ is Fréchet-differentiable at $x$. -/
theorem differentiableAt_gradient [CompleteSpace X] {g : X → ℝ} {x : X}
    (hg : ContDiffAt ℝ 2 g x) : DifferentiableAt ℝ (gradient g) x := by
  let L : StrongDual ℝ X →L[ℝ] X :=
    (InnerProductSpace.toDual ℝ X).symm.toLinearIsometry.toContinuousLinearMap
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact L.differentiableAt.comp x hfd

/-- Fundamental coordinate-free vector calculus identity: for any scalar field
$g : X \to \mathbb{R}$ that is $C^2$ at $x$ on a finite-dimensional real Hilbert space $X$,
the spatial divergence of the gradient equals the Laplacian,
$\mathrm{div}(\mathrm{grad}\,g)(x) = \Delta g(x)$. -/
theorem spatialDiv_gradient_eq_laplacian [FiniteDimensional ℝ X] {g : X → ℝ} {x : X}
    (hg : ContDiffAt ℝ 2 g x) :
    spatialDiv (gradient g) x = Laplacian.laplacian g x := by
  let L : StrongDual ℝ X →L[ℝ] X :=
    (InnerProductSpace.toDual ℝ X).symm.toLinearIsometry.toContinuousLinearMap
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hgrad_eq : gradient g = L ∘ fderiv ℝ g := rfl
  have hfderiv_grad : fderiv ℝ (gradient g) x = L.comp (fderiv ℝ (fderiv ℝ g) x) := by
    rw [hgrad_eq, fderiv_comp x L.differentiableAt hfd, L.fderiv]
  let b := stdOrthonormalBasis ℝ X
  rw [spatialDiv_def, hfderiv_grad, LinearMap.trace_eq_sum_inner _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪b i, (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (fderiv ℝ g) x (b i))⟫_ℝ =
    iteratedFDeriv ℝ 2 g x ![b i, b i]
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, iteratedFDeriv_two_apply]
  rfl

end SpatialDivergence

/-! ### 2. Classical Fourier Heat Conduction -/

section FourierConduction

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Classical Fourier heat flux $q(x, t) = -k\,\mathrm{grad}\,T(x, t)$ for isotropic thermal
conductivity $k \in \mathbb{R}$ and temperature field $T : X \to \mathbb{R} \to \mathbb{R}$. -/
def fourierHeatFlux [FiniteDimensional ℝ X] (k : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) : X :=
  -k • gradient (fun y ↦ T y t) x

/-- Unfolding identity for `fourierHeatFlux`. -/
theorem fourierHeatFlux_def [FiniteDimensional ℝ X] (k : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) :
    fourierHeatFlux k T x t = -k • gradient (fun y ↦ T y t) x :=
  rfl

/-- Evaluation formula for `fourierHeatFlux`. -/
@[simp, grind =]
theorem fourierHeatFlux_apply [FiniteDimensional ℝ X] (k : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) :
    fourierHeatFlux k T x t = -k • gradient (fun y ↦ T y t) x :=
  rfl

/-- Vanishing thermal conductivity produces zero Fourier heat flux. -/
theorem fourierHeatFlux_zero_conductivity [FiniteDimensional ℝ X] (T : X → ℝ → ℝ)
    (x : X) (t : ℝ) : fourierHeatFlux 0 T x t = 0 := by
  simp [fourierHeatFlux]

/-- A spatially uniform temperature field produces zero Fourier heat flux. -/
theorem fourierHeatFlux_const_temp [FiniteDimensional ℝ X] (k : ℝ) (θ : ℝ → ℝ)
    (x : X) (t : ℝ) : fourierHeatFlux k (fun _ s ↦ θ s) x t = 0 := by
  simp [fourierHeatFlux]

/-- Additivity of `fourierHeatFlux` in the temperature field at a common spatial differentiability
point. -/
theorem fourierHeatFlux_add [FiniteDimensional ℝ X] (k : ℝ) {T₁ T₂ : X → ℝ → ℝ} {x : X} {t : ℝ}
    (h₁ : DifferentiableAt ℝ (fun y ↦ T₁ y t) x)
    (h₂ : DifferentiableAt ℝ (fun y ↦ T₂ y t) x) :
    fourierHeatFlux k (fun y s ↦ T₁ y s + T₂ y s) x t =
      fourierHeatFlux k T₁ x t + fourierHeatFlux k T₂ x t := by
  have hg : gradient (fun y ↦ T₁ y t + T₂ y t) x =
      gradient (fun y ↦ T₁ y t) x + gradient (fun y ↦ T₂ y t) x := by
    simp only [gradient, fderiv_fun_add h₁ h₂, map_add]
  simp only [fourierHeatFlux, hg, smul_add]

/-- Homogeneity of `fourierHeatFlux` with respect to scalar scaling of temperature. -/
theorem fourierHeatFlux_smul_temp [FiniteDimensional ℝ X] (k a : ℝ) {T : X → ℝ → ℝ} {x : X}
    {t : ℝ} (hT : DifferentiableAt ℝ (fun y ↦ T y t) x) :
    fourierHeatFlux k (fun y s ↦ a * T y s) x t = a • fourierHeatFlux k T x t := by
  have hg : gradient (fun y ↦ a * T y t) x = a • gradient (fun y ↦ T y t) x := by
    have hf : fderiv ℝ (fun y ↦ a • T y t) x = a • fderiv ℝ (fun y ↦ T y t) x :=
      (hT.hasFDerivAt.const_smul a).fderiv
    change (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (fun y ↦ a • T y t) x) = _
    rw [hf, map_smul]
    rfl
  rw [fourierHeatFlux, fourierHeatFlux, hg, smul_comm (-k) a]

/-- Continuum internal energy balance $\partial_t e(x, t) + \mathrm{div}\,q(x, t) = r(x, t)$ for
internal energy density $e$, heat flux $q$, and distributed heat source $r$ at $(x, t)$. -/
def IsEnergyConservationLaw (e : X → ℝ → ℝ) (q : X → ℝ → X) (r : X → ℝ → ℝ)
    (x : X) (t : ℝ) : Prop :=
  deriv (e x) t + spatialDiv (fun y ↦ q y t) x = r x t

/-- Unfolding identity for `IsEnergyConservationLaw`. -/
theorem isEnergyConservationLaw_def (e : X → ℝ → ℝ) (q : X → ℝ → X) (r : X → ℝ → ℝ)
    (x : X) (t : ℝ) :
    IsEnergyConservationLaw e q r x t ↔
      deriv (e x) t + spatialDiv (fun y ↦ q y t) x = r x t :=
  Iff.rfl

/-- Characterization of `IsEnergyConservationLaw`. -/
@[simp, grind =]
theorem isEnergyConservationLaw_iff (e : X → ℝ → ℝ) (q : X → ℝ → X) (r : X → ℝ → ℝ)
    (x : X) (t : ℝ) :
    IsEnergyConservationLaw e q r x t ↔
      deriv (e x) t + spatialDiv (fun y ↦ q y t) x = r x t :=
  Iff.rfl

/-- Linear caloric constitutive relation $e(x, t) = c\,T(x, t) + e_0(x)$ with constant heat
capacity $c \in \mathbb{R}$ and time-independent reference energy $e_0 : X \to \mathbb{R}$. -/
def caloricEnergy (c : ℝ) (eConst : X → ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) : ℝ :=
  c * T x t + eConst x

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
/-- Unfolding identity for `caloricEnergy`. -/
theorem caloricEnergy_def (c : ℝ) (eConst : X → ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) :
    caloricEnergy c eConst T x t = c * T x t + eConst x :=
  rfl

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
/-- Evaluation formula for `caloricEnergy`. -/
@[simp, grind =]
theorem caloricEnergy_apply (c : ℝ) (eConst : X → ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) :
    caloricEnergy c eConst T x t = c * T x t + eConst x :=
  rfl

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
/-- Time derivative of the linear caloric internal energy at a temporal differentiability point. -/
theorem deriv_caloricEnergy {c : ℝ} {eConst : X → ℝ} {T : X → ℝ → ℝ} {x : X} {t : ℝ}
    (hTt : DifferentiableAt ℝ (T x) t) :
    deriv (caloricEnergy c eConst T x) t = c * deriv (T x) t :=
  ((hTt.hasDerivAt.const_mul c).add_const (eConst x)).deriv

/-- Spatial divergence of the classical Fourier heat flux equals $-k\,\Delta T(x, t)$ when $T$ is
spatially $C^2$ at $x$. -/
theorem spatialDiv_fourierHeatFlux [FiniteDimensional ℝ X] {k : ℝ} {T : X → ℝ → ℝ} {x : X}
    {t : ℝ} (hTx : ContDiffAt ℝ 2 (fun y ↦ T y t) x) :
    spatialDiv (fun y ↦ fourierHeatFlux k T y t) x =
      -k * Laplacian.laplacian (fun y ↦ T y t) x := by
  have hgrad : DifferentiableAt ℝ (gradient fun y ↦ T y t) x := differentiableAt_gradient hTx
  have hEq : (fun y ↦ fourierHeatFlux k T y t) = fun y ↦ (-k) • gradient (fun z ↦ T z t) y := by
    ext y
    simp [fourierHeatFlux, neg_smul]
  rw [hEq, spatialDiv_smul (-k) hgrad, spatialDiv_gradient_eq_laplacian hTx]

/-- Two-way equivalence between continuum energy balance under the linear caloric and Fourier
constitutive laws and the parabolic heat conduction equation
$c\,\partial_t T - k\,\Delta T = r$. -/
theorem fourier_heat_conduction_iff [FiniteDimensional ℝ X]
    {c k : ℝ} {eConst : X → ℝ} {T r : X → ℝ → ℝ} {x : X} {t : ℝ}
    (hTx : ContDiffAt ℝ 2 (fun y ↦ T y t) x)
    (hTt : DifferentiableAt ℝ (T x) t) :
    IsEnergyConservationLaw (caloricEnergy c eConst T) (fourierHeatFlux k T) r x t ↔
      c * deriv (T x) t - k * Laplacian.laplacian (fun y ↦ T y t) x = r x t := by
  rw [isEnergyConservationLaw_def, deriv_caloricEnergy hTt, spatialDiv_fourierHeatFlux hTx]
  constructor <;> intro h <;> linarith

/-- Classical parabolic Fourier heat conduction equation: substituting the Fourier flux law and
caloric energy relation into the energy conservation equation yields
$c\,\partial_t T(x, t) - k\,\Delta T(x, t) = r(x, t)$. -/
theorem fourier_heat_conduction_eq [FiniteDimensional ℝ X]
    {c k : ℝ} {eConst : X → ℝ} {T r : X → ℝ → ℝ} {x : X} {t : ℝ}
    (hTx : ContDiffAt ℝ 2 (fun y ↦ T y t) x)
    (hTt : DifferentiableAt ℝ (T x) t)
    (hbal : IsEnergyConservationLaw (caloricEnergy c eConst T) (fourierHeatFlux k T) r x t) :
    c * deriv (T x) t - k * Laplacian.laplacian (fun y ↦ T y t) x = r x t :=
  (fourier_heat_conduction_iff hTx hTt).mp hbal

end FourierConduction

/-! ### 3. Gurtin–Pipkin Heat Flux Memory and Integrodifferential Heat Equation -/

section GurtinPipkinMemory

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- Gurtin–Pipkin hereditary heat flux with difference-type relaxation kernel $\alpha$:
$q(x, t) = -\int_0^t \alpha(t - s)\,\mathrm{grad}\,T(x, s)\,ds$. -/
def memoryHeatFlux (α : ℝ → ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) : X :=
  -∫ s in (0 : ℝ)..t, α (t - s) • gradient (fun y ↦ T y s) x

/-- Unfolding identity for `memoryHeatFlux`. -/
theorem memoryHeatFlux_def (α : ℝ → ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) :
    memoryHeatFlux α T x t = -∫ s in (0 : ℝ)..t, α (t - s) • gradient (fun y ↦ T y s) x :=
  rfl

/-- Evaluation formula for `memoryHeatFlux`. -/
@[grind =]
theorem memoryHeatFlux_apply (α : ℝ → ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) :
    memoryHeatFlux α T x t = -∫ s in (0 : ℝ)..t, α (t - s) • gradient (fun y ↦ T y s) x :=
  rfl

/-- At the initial instant $t = 0$, the hereditary heat flux vanishes identically. -/
@[simp]
theorem memoryHeatFlux_zero (α : ℝ → ℝ) (T : X → ℝ → ℝ) (x : X) :
    memoryHeatFlux α T x 0 = 0 := by
  simp [memoryHeatFlux]

/-- A vanishing relaxation kernel produces identically zero memory heat flux. -/
theorem memoryHeatFlux_zero_kernel (T : X → ℝ → ℝ) (x : X) (t : ℝ) :
    memoryHeatFlux 0 T x t = 0 := by
  simp [memoryHeatFlux]

/-- Joint $C^1$ regularity of the spatial gradient map
$(y, s) \mapsto \mathrm{grad}(T(\cdot, s))(y)$ when $T$ is jointly $C^2$ on $X \times \mathbb{R}$.
-/
private lemma contDiff_uncurry_spatialGradient {T : X → ℝ → ℝ}
    (hT : ContDiff ℝ 2 (Function.uncurry T)) :
    ContDiff ℝ 1 (fun p : X × ℝ ↦ gradient (fun z ↦ T z p.2) p.1) := by
  let L₁ : StrongDual ℝ (X × ℝ) →L[ℝ] StrongDual ℝ X :=
    (ContinuousLinearMap.compL ℝ X (X × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ X ℝ)
  let L₂ : StrongDual ℝ X →L[ℝ] X :=
    (InnerProductSpace.toDual ℝ X).symm.toLinearIsometry.toContinuousLinearMap
  have hfd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry T)) :=
    (contDiff_succ_iff_fderiv (n := 1)).mp hT |>.2.2
  have hEq : (fun p : X × ℝ ↦ gradient (fun z ↦ T z p.2) p.1) =
      fun p ↦ L₂ (L₁ (fderiv ℝ (Function.uncurry T) p)) := by
    ext ⟨y, s⟩
    have hdiff : DifferentiableAt ℝ (Function.uncurry T) (y, s) :=
      (hT.contDiffAt.of_le (by norm_num)).differentiableAt one_ne_zero
    have hprod : HasFDerivAt (fun z : X ↦ (z, s)) (ContinuousLinearMap.inl ℝ X ℝ) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
    have hcomp : HasFDerivAt ((Function.uncurry T) ∘ fun z : X ↦ (z, s))
        ((fderiv ℝ (Function.uncurry T) (y, s)).comp (ContinuousLinearMap.inl ℝ X ℝ)) y :=
      hdiff.hasFDerivAt.comp y hprod
    have hfderiv : fderiv ℝ (fun z ↦ T z s) y =
        (fderiv ℝ (Function.uncurry T) (y, s)).comp (ContinuousLinearMap.inl ℝ X ℝ) :=
      hcomp.fderiv
    simp [gradient, L₁, L₂, hfderiv]
  rw [hEq]
  exact (L₂.comp L₁).contDiff.comp hfd

/-- Trace of a Bochner interval integral of continuous linear endomorphisms equals the interval
integral of their pointwise traces. -/
private lemma trace_intervalIntegral_eq {ψ : ℝ → X →L[ℝ] X} {a b : ℝ} (hψ : Continuous ψ) :
    LinearMap.trace ℝ X (∫ s in a..b, ψ s).toLinearMap =
      ∫ s in a..b, LinearMap.trace ℝ X (ψ s).toLinearMap := by
  let e := stdOrthonormalBasis ℝ X
  rw [LinearMap.trace_eq_sum_inner _ e]
  have hterm : ∀ i, ⟪e i, (∫ s in a..b, ψ s) (e i)⟫_ℝ =
      ∫ s in a..b, ⟪e i, ψ s (e i)⟫_ℝ := fun i ↦ by
    let evalCLM : (X →L[ℝ] X) →L[ℝ] ℝ :=
      (innerSL ℝ (e i)).comp (ContinuousLinearMap.apply ℝ X (e i))
    exact (evalCLM.intervalIntegral_comp_comm (hψ.intervalIntegrable a b)).symm
  have hsum : (∑ i, ⟪e i, (∫ s in a..b, ψ s).toLinearMap (e i)⟫_ℝ) =
      ∑ i, ∫ s in a..b, ⟪e i, ψ s (e i)⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum, ← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [LinearMap.trace_eq_sum_inner _ e]
    rfl
  · intro i _
    exact (continuous_const.inner (hψ.clm_apply continuous_const)).intervalIntegrable a b

/-- Spatial Fréchet derivative of the Gurtin–Pipkin memory flux under the Bochner history
integral, bundled with continuity of the integrand spatial derivative. -/
private lemma hasFDerivAt_memoryHeatFlux {α : ℝ → ℝ} {T : X → ℝ → ℝ}
    (hα : Continuous α) (hT : ContDiff ℝ 2 (Function.uncurry T)) (x : X) (t : ℝ) :
    Continuous (fun s : ℝ ↦ fderiv ℝ (fun y ↦ α (t - s) • gradient (fun z ↦ T z s) y) x) ∧
      HasFDerivAt (fun y ↦ memoryHeatFlux α T y t)
        (-(∫ s in (0 : ℝ)..t,
          fderiv ℝ (fun y ↦ α (t - s) • gradient (fun z ↦ T z s) y) x)) x := by
  let g : X × ℝ → X := fun p ↦ gradient (fun z ↦ T z p.2) p.1
  have hg : ContDiff ℝ 1 g := contDiff_uncurry_spatialGradient hT
  let f : X → ℝ → X := fun y s ↦ α (t - s) • g (y, s)
  have hf_cont : Continuous f.uncurry :=
    (hα.comp (continuous_const.sub continuous_snd)).smul hg.continuous
  have hf_diff : ∀ s ∈ [[(0 : ℝ), t]], DifferentiableOn ℝ (fun y ↦ f y s) univ := by
    intro s _
    have hg_s : Differentiable ℝ (fun y ↦ g (y, s)) :=
      (hg.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
    exact (hg_s.const_smul (α (t - s))).differentiableOn
  have hfderiv_eq : ∀ p : X × ℝ, fderiv ℝ (fun y ↦ f y p.2) p.1 =
      α (t - p.2) • (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ X ℝ) := by
    intro ⟨y, s⟩
    have hg_at : DifferentiableAt ℝ g (y, s) := hg.contDiffAt.differentiableAt one_ne_zero
    have hprod : HasFDerivAt (fun z : X ↦ (z, s)) (ContinuousLinearMap.inl ℝ X ℝ) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
    have hcomp : HasFDerivAt (g ∘ fun z : X ↦ (z, s))
        ((fderiv ℝ g (y, s)).comp (ContinuousLinearMap.inl ℝ X ℝ)) y :=
      hg_at.hasFDerivAt.comp y hprod
    exact (hcomp.const_smul (α (t - s))).fderiv
  have hfderiv_cont : Continuous (fun p : X × ℝ ↦ fderiv ℝ (fun y ↦ f y p.2) p.1) := by
    simp_rw [hfderiv_eq]
    let compInl : (X × ℝ →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
      (ContinuousLinearMap.compL ℝ X (X × ℝ) X).flip (ContinuousLinearMap.inl ℝ X ℝ)
    exact (hα.comp (continuous_const.sub continuous_snd)).smul
      (compInl.continuous.comp (hg.continuous_fderiv one_ne_zero))
  have hIntFDeriv : HasFDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, f y s)
      (∫ s in (0 : ℝ)..t, fderiv ℝ (fun y ↦ f y s) x) x :=
    intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) univ_mem
      hf_cont.continuousOn hf_diff hfderiv_cont.continuousOn
  exact ⟨hfderiv_cont.comp (continuous_const.prodMk continuous_id), hIntFDeriv.neg⟩

/-- Leibniz differentiation of `spatialDiv` under the Bochner history integral: for jointly $C^2$
temperature $T$ and continuous relaxation kernel $\alpha$, the spatial divergence of the
Gurtin–Pipkin memory flux equals $-\int_0^t \alpha(t - s)\,\Delta T(x, s)\,ds$. -/
theorem spatialDiv_memoryHeatFlux {α : ℝ → ℝ} {T : X → ℝ → ℝ}
    (hα : Continuous α) (hT : ContDiff ℝ 2 (Function.uncurry T)) (x : X) (t : ℝ) :
    spatialDiv (fun y ↦ memoryHeatFlux α T y t) x =
      -∫ s in (0 : ℝ)..t, α (t - s) * Laplacian.laplacian (fun y ↦ T y s) x := by
  obtain ⟨hψ_cont, hMemFD⟩ := hasFDerivAt_memoryHeatFlux hα hT x t
  rw [spatialDiv_def, hMemFD.fderiv, ContinuousLinearMap.toLinearMap_neg, map_neg,
    trace_intervalIntegral_eq hψ_cont]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hTs : ContDiff ℝ 2 (fun y ↦ T y s) := hT.comp (contDiff_id.prodMk contDiff_const)
  change spatialDiv (fun y ↦ α (t - s) • gradient (fun z ↦ T z s) y) x =
    α (t - s) * Laplacian.laplacian (fun y ↦ T y s) x
  rw [spatialDiv_smul (α (t - s)) (differentiableAt_gradient hTs.contDiffAt),
    spatialDiv_gradient_eq_laplacian hTs.contDiffAt]

/-- Gurtin–Pipkin integrodifferential heat conduction equation: for jointly $C^2$ temperature $T$
and continuous relaxation kernel $\alpha$, substituting the hereditary heat flux and caloric
internal energy into continuum energy balance yields
$c\,\partial_t T(x, t) - \int_0^t \alpha(t - s)\,\Delta T(x, s)\,ds = r(x, t)$. -/
theorem gurtin_pipkin_heat_eq {c : ℝ} {eConst : X → ℝ} {α : ℝ → ℝ} {T r : X → ℝ → ℝ}
    {x : X} {t : ℝ}
    (hα : Continuous α) (hT : ContDiff ℝ 2 (Function.uncurry T))
    (hbal : IsEnergyConservationLaw (caloricEnergy c eConst T) (memoryHeatFlux α T) r x t) :
    c * deriv (T x) t -
      (∫ s in (0 : ℝ)..t, α (t - s) * Laplacian.laplacian (fun y ↦ T y s) x) = r x t := by
  have hTt : DifferentiableAt ℝ (T x) t := by
    have hslice : T x = (Function.uncurry T) ∘ fun s ↦ (x, s) := rfl
    rw [hslice]
    exact ((hT.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by norm_num)).differentiableAt
  rw [isEnergyConservationLaw_def, deriv_caloricEnergy hTt,
    spatialDiv_memoryHeatFlux hα hT x t] at hbal
  linarith

end GurtinPipkinMemory

/-! ### 4. Exponential Relaxation, Maxwell–Cattaneo Law, and Hyperbolic Heat Equation -/

section MaxwellCattaneoHyperbolic

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- Single-exponential heat flux relaxation kernel
$\alpha(t) = (k / \tau_q) \exp(-t / \tau_q)$ with thermal conductivity $k$ and relaxation time
$\tau_q$. -/
def expRelaxationKernel (k τq : ℝ) (t : ℝ) : ℝ :=
  (k / τq) * Real.exp (-t / τq)

/-- Unfolding identity for `expRelaxationKernel`. -/
theorem expRelaxationKernel_def (k τq : ℝ) (t : ℝ) :
    expRelaxationKernel k τq t = (k / τq) * Real.exp (-t / τq) :=
  rfl

/-- Evaluation formula for `expRelaxationKernel`. -/
@[grind =]
theorem expRelaxationKernel_apply (k τq : ℝ) (t : ℝ) :
    expRelaxationKernel k τq t = (k / τq) * Real.exp (-t / τq) :=
  rfl

/-- Value of the exponential relaxation kernel at $t = 0$. -/
@[simp]
theorem expRelaxationKernel_zero (k τq : ℝ) :
    expRelaxationKernel k τq 0 = k / τq := by
  simp [expRelaxationKernel]

/-- Smoothness of the exponential relaxation kernel on $\mathbb{R}$. -/
theorem contDiff_expRelaxationKernel (k τq : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (expRelaxationKernel k τq) := by
  unfold expRelaxationKernel
  fun_prop

/-- Continuity of the exponential relaxation kernel on $\mathbb{R}$. -/
theorem continuous_expRelaxationKernel (k τq : ℝ) :
    Continuous (expRelaxationKernel k τq) :=
  (contDiff_expRelaxationKernel k τq (n := 0)).continuous

/-- For positive thermal conductivity $k > 0$ and positive relaxation time $\tau_q > 0$, the
exponential relaxation kernel is strictly positive for all $t \in \mathbb{R}$. -/
theorem expRelaxationKernel_pos {k τq : ℝ} (hk : 0 < k) (hτ : 0 < τq) (t : ℝ) :
    0 < expRelaxationKernel k τq t :=
  mul_pos (div_pos hk hτ) (Real.exp_pos _)

/-- For positive thermal conductivity $k > 0$ and positive relaxation time $\tau_q > 0$, the
exponential relaxation kernel is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_expRelaxationKernel {k τq : ℝ} (hk : 0 < k) (hτ : 0 < τq) :
    StrictAnti (expRelaxationKernel k τq) := by
  intro t₁ t₂ ht
  unfold expRelaxationKernel
  refine mul_lt_mul_of_pos_left ?_ (div_pos hk hτ)
  exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg ht) hτ)

/-- Maxwell–Cattaneo differential relaxation law for the heat flux at $(x, t)$:
$\tau_q\,\partial_t q(x, t) + q(x, t) = -k\,\mathrm{grad}\,T(x, t)$. -/
def IsMaxwellCattaneoFlux (k τq : ℝ) (T : X → ℝ → ℝ) (q : X → ℝ → X) (x : X) (t : ℝ) : Prop :=
  τq • deriv (q x) t + q x t = -k • gradient (fun y ↦ T y t) x

/-- Unfolding identity for `IsMaxwellCattaneoFlux`. -/
theorem isMaxwellCattaneoFlux_def (k τq : ℝ) (T : X → ℝ → ℝ) (q : X → ℝ → X) (x : X) (t : ℝ) :
    IsMaxwellCattaneoFlux k τq T q x t ↔
      τq • deriv (q x) t + q x t = -k • gradient (fun y ↦ T y t) x :=
  Iff.rfl

/-- Characterization of `IsMaxwellCattaneoFlux`. -/
@[simp, grind =]
theorem isMaxwellCattaneoFlux_iff (k τq : ℝ) (T : X → ℝ → ℝ) (q : X → ℝ → X) (x : X) (t : ℝ) :
    IsMaxwellCattaneoFlux k τq T q x t ↔
      τq • deriv (q x) t + q x t = -k • gradient (fun y ↦ T y t) x :=
  Iff.rfl

/-- Factoring identity separating the $t$- and $s$-dependence of `memoryHeatFlux` for the
exponential relaxation kernel. -/
private lemma memoryHeatFlux_expRelaxationKernel_eq (k τq : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) :
    memoryHeatFlux (expRelaxationKernel k τq) T x t =
      (-Real.exp (-t / τq)) •
        ∫ s in (0 : ℝ)..t, ((k / τq) * Real.exp (s / τq)) • gradient (fun y ↦ T y s) x := by
  rw [memoryHeatFlux_def, ← neg_one_smul ℝ (∫ s in (0 : ℝ)..t, _),
    ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [smul_smul, smul_smul, expRelaxationKernel_def]
  congr 1
  have hexp : Real.exp (-(t - s) / τq) = Real.exp (-t / τq) * Real.exp (s / τq) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Exact two-way equivalence between the Gurtin–Pipkin hereditary heat flux with exponential
relaxation kernel $\alpha(t) = (k / \tau_q) \exp(-t / \tau_q)$ ($\tau_q > 0$) and the Cauchy
problem for the local Maxwell–Cattaneo differential law
$\tau_q\,\partial_t q(x, t) + q(x, t) = -k\,\mathrm{grad}\,T(x, t)$ with zero initial flux
$q(x, 0) = 0$. -/
theorem maxwell_cattaneo_flux_iff {k τq : ℝ} {T : X → ℝ → ℝ} {q : X → ℝ → X} {x : X}
    (hτ : 0 < τq) (hG : Continuous (fun s ↦ gradient (fun y ↦ T y s) x)) :
    (∀ t, q x t = memoryHeatFlux (expRelaxationKernel k τq) T x t) ↔
      Differentiable ℝ (q x) ∧ q x 0 = 0 ∧ ∀ t, IsMaxwellCattaneoFlux k τq T q x t := by
  have hτ_ne : τq ≠ 0 := hτ.ne'
  let G : ℝ → X := fun s ↦ gradient (fun y ↦ T y s) x
  let h : ℝ → X := fun s ↦ ((k / τq) * Real.exp (s / τq)) • G s
  have hh_cont : Continuous h := by
    have hc : Continuous (fun s : ℝ ↦ (k / τq) * Real.exp (s / τq)) := by fun_prop
    exact hc.smul hG
  let I : ℝ → X := fun t ↦ ∫ s in (0 : ℝ)..t, h s
  have hI_deriv : ∀ t, HasDerivAt I (h t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 t)
      hh_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hh_cont.continuousAt
  have hMemDeriv : ∀ t, HasDerivAt (fun τ ↦ memoryHeatFlux (expRelaxationKernel k τq) T x τ)
      ((-Real.exp (-t / τq)) • h t + (1 / τq * Real.exp (-t / τq)) • I t) t := by
    intro t
    have hEq : (fun τ ↦ memoryHeatFlux (expRelaxationKernel k τq) T x τ) =
        fun τ ↦ (-Real.exp (-τ / τq)) • I τ :=
      funext (memoryHeatFlux_expRelaxationKernel_eq k τq T x)
    rw [hEq]
    have hexp_d : HasDerivAt (fun τ : ℝ ↦ -Real.exp (-τ / τq))
        (1 / τq * Real.exp (-t / τq)) t := by
      have hd1 : HasDerivAt (fun τ : ℝ ↦ -τ / τq) (-1 / τq) t := by
        simpa [neg_div] using (hasDerivAt_id t).neg.div_const τq
      exact hd1.exp.neg.congr_deriv (by ring)
    exact hexp_d.smul (hI_deriv t)
  constructor
  · intro hq_eq
    have hq_fun : q x = fun τ ↦ memoryHeatFlux (expRelaxationKernel k τq) T x τ := funext hq_eq
    refine ⟨?_, ?_, ?_⟩
    · rw [hq_fun]
      exact fun t ↦ (hMemDeriv t).differentiableAt
    · rw [hq_eq 0, memoryHeatFlux_zero]
    · intro t
      rw [isMaxwellCattaneoFlux_def, hq_fun, (hMemDeriv t).deriv]
      dsimp only
      rw [memoryHeatFlux_expRelaxationKernel_eq]
      have hexp_cancel : Real.exp (-t / τq) * ((k / τq) * Real.exp (t / τq)) = k / τq := by
        have hz : -t / τq + t / τq = 0 := by ring
        calc Real.exp (-t / τq) * ((k / τq) * Real.exp (t / τq))
            = (k / τq) * (Real.exp (-t / τq) * Real.exp (t / τq)) := by ring
          _ = (k / τq) * Real.exp (-t / τq + t / τq) := by rw [← Real.exp_add]
          _ = k / τq := by rw [hz, Real.exp_zero, mul_one]
      simp only [h, smul_add, smul_smul]
      have hc1 : τq * (1 / τq * Real.exp (-t / τq)) = Real.exp (-t / τq) := by
        field_simp [hτ_ne]
      have hc2 : τq * (-Real.exp (-t / τq) * (k / τq * Real.exp (t / τq))) = -k := by
        calc τq * (-Real.exp (-t / τq) * (k / τq * Real.exp (t / τq)))
            = -(τq * (Real.exp (-t / τq) * ((k / τq) * Real.exp (t / τq)))) := by ring
          _ = -(τq * (k / τq)) := by rw [hexp_cancel]
          _ = -k := by field_simp [hτ_ne]
      rw [hc1, hc2, add_assoc]
      have hcancel : Real.exp (-t / τq) • I t + (-Real.exp (-t / τq)) • I t = 0 := by
        rw [← add_smul, add_neg_cancel, zero_smul]
      rw [hcancel, add_zero]
  · rintro ⟨hq_diff, hq0, hmc⟩ t
    let H : ℝ → X := fun s ↦ Real.exp (s / τq) • q x s
    have hH_deriv : ∀ s, HasDerivAt H (-h s) s := by
      intro s
      have hexp_s : HasDerivAt (fun τ : ℝ ↦ Real.exp (τ / τq))
          ((1 / τq) * Real.exp (s / τq)) s := by
        have hd1 : HasDerivAt (fun τ : ℝ ↦ τ / τq) (1 / τq) s := by
          simpa using (hasDerivAt_id s).div_const τq
        exact hd1.exp.congr_deriv (by ring)
      refine (hexp_s.smul (hq_diff s).hasDerivAt).congr_deriv ?_
      have hode := (isMaxwellCattaneoFlux_iff k τq T q x s).mp (hmc s)
      have hderiv_q : deriv (q x) s = -(1 / τq) • q x s - (k / τq) • G s := by
        have hsmul : (1 / τq) • (τq • deriv (q x) s + q x s) =
            (1 / τq) • (-k • G s) := congrArg ((1 / τq) • ·) hode
        simp only [smul_add, smul_smul, one_div_mul_cancel hτ_ne, one_smul] at hsmul
        have hsub := eq_sub_of_add_eq hsmul
        rw [hsub]
        have hk : 1 / τq * -k = -(k / τq) := by ring
        rw [hk, neg_smul, neg_smul]
        abel
      rw [hderiv_q]
      simp only [h, smul_sub, smul_neg, smul_smul, neg_smul]
      have hc : Real.exp (s / τq) * (1 / τq) = 1 / τq * Real.exp (s / τq) := mul_comm _ _
      have hk : Real.exp (s / τq) * (k / τq) = k / τq * Real.exp (s / τq) := mul_comm _ _
      rw [hc, hk]
      abel
    have hftc : ∫ s in (0 : ℝ)..t, -h s = H t - H 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hH_deriv s)
        (hh_cont.neg.intervalIntegrable 0 t)
    have hH0 : H 0 = 0 := by simp [H, hq0]
    rw [hH0, sub_zero, intervalIntegral.integral_neg] at hftc
    have hHt : H t = -I t := hftc.symm
    have hqt : q x t = Real.exp (-t / τq) • H t := by
      simp only [H, smul_smul, ← Real.exp_add, neg_div]
      have hz : -(t / τq) + t / τq = 0 := neg_add_cancel (t / τq)
      rw [hz, Real.exp_zero, one_smul]
    rw [hqt, hHt, memoryHeatFlux_expRelaxationKernel_eq]
    simp [I, h, G, neg_smul]

omit [FiniteDimensional ℝ X] in
/-- Local germ representation of $y \mapsto \partial_t q(y, t)$ as the directional Fréchet
derivative along $(0, 1)$. -/
private lemma eventuallyEq_timeDeriv_fderiv {q : X → ℝ → X} {x : X} {t : ℝ}
    (hq : ContDiffAt ℝ 2 (Function.uncurry q) (x, t)) :
    (fun y ↦ deriv (q y) t) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ (Function.uncurry q) (y, t) (0, 1) := by
  have hQ_ev : ∀ᶠ p in 𝓝 (x, t), DifferentiableAt ℝ (Function.uncurry q) p := by
    filter_upwards [hq.eventually (by simp)] with p hp
    exact hp.differentiableAt two_ne_zero
  have hemb : ContinuousAt (fun y : X ↦ (y, t)) x := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hemb.eventually hQ_ev] with y hQy
  have hpath : HasDerivAt (fun τ : ℝ ↦ (y, τ)) (0, 1) t :=
    (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
  exact (hQy.hasFDerivAt.comp_hasDerivAt t hpath).deriv

/-- Space-time Schwarz commutation of $\partial_t$ and $\mathrm{div}$: for any vector field
$q : X \to \mathbb{R} \to X$ that is jointly $C^2$ at $(x, t)$, the function
$\tau \mapsto \mathrm{div}(q(\cdot, \tau))(x)$ has derivative
$\mathrm{div}(\partial_t q(\cdot, t))(x)$ at $\tau = t$, so
$\partial_t(\mathrm{div}\,q) = \mathrm{div}(\partial_t q)$. -/
theorem hasDerivAt_spatialDiv {q : X → ℝ → X} {x : X} {t : ℝ}
    (hq : ContDiffAt ℝ 2 (Function.uncurry q) (x, t)) :
    HasDerivAt (fun τ ↦ spatialDiv (fun y ↦ q y τ) x)
      (spatialDiv (fun y ↦ deriv (q y) t) x) t := by
  let Q : X × ℝ → X := Function.uncurry q
  let b := stdOrthonormalBasis ℝ X
  have hQ1 : ContDiffAt ℝ 1 (fderiv ℝ Q) (x, t) := hq.fderiv_right (m := 1) le_rfl
  have hQ_ev : ∀ᶠ p in 𝓝 (x, t), DifferentiableAt ℝ Q p := by
    filter_upwards [hq.eventually (by simp)] with p hp
    exact hp.differentiableAt two_ne_zero
  have hdiv_ev : (fun τ ↦ spatialDiv (fun y ↦ q y τ) x) =ᶠ[𝓝 t]
      fun τ ↦ ∑ i, ⟪b i, fderiv ℝ Q (x, τ) (b i, 0)⟫_ℝ := by
    have hemb : ContinuousAt (fun τ : ℝ ↦ (x, τ)) t := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hemb.eventually hQ_ev] with τ hQτ
    rw [spatialDiv_def, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprod : HasFDerivAt (fun y : X ↦ (y, τ)) (ContinuousLinearMap.inl ℝ X ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const τ x)
    have hcomp : HasFDerivAt (Q ∘ fun y : X ↦ (y, τ))
        ((fderiv ℝ Q (x, τ)).comp (ContinuousLinearMap.inl ℝ X ℝ)) x :=
      hQτ.hasFDerivAt.comp x hprod
    have hf : fderiv ℝ (fun y ↦ q y τ) x =
        (fderiv ℝ Q (x, τ)).comp (ContinuousLinearMap.inl ℝ X ℝ) := hcomp.fderiv
    simp [hf]
  have hQ2_diff : DifferentiableAt ℝ (fderiv ℝ Q) (x, t) := hQ1.differentiableAt one_ne_zero
  have hsum_deriv : HasDerivAt (fun τ ↦ ∑ i, ⟪b i, fderiv ℝ Q (x, τ) (b i, 0)⟫_ℝ)
      (∑ i, ⟪b i, fderiv ℝ (fderiv ℝ Q) (x, t) (0, 1) (b i, 0)⟫_ℝ) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hpath : HasDerivAt (fun τ : ℝ ↦ (x, τ)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hfd_t : HasDerivAt (fun τ : ℝ ↦ fderiv ℝ Q (x, τ))
        (fderiv ℝ (fderiv ℝ Q) (x, t) (0, 1)) t :=
      hQ2_diff.hasFDerivAt.comp_hasDerivAt t hpath
    let evalBi : (X × ℝ →L[ℝ] X) →L[ℝ] ℝ :=
      (innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ X (b i, 0))
    exact evalBi.hasFDerivAt.comp_hasDerivAt t hfd_t
  have hrhs : spatialDiv (fun y ↦ deriv (q y) t) x =
      ∑ i, ⟪b i, fderiv ℝ (fderiv ℝ Q) (x, t) (b i, 0) (0, 1)⟫_ℝ := by
    rw [spatialDiv_congr_nhds (eventuallyEq_timeDeriv_fderiv hq), spatialDiv_def,
      LinearMap.trace_eq_sum_inner _ b]
    have hprod : HasFDerivAt (fun y : X ↦ (y, t)) (ContinuousLinearMap.inl ℝ X ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    let eval01 : (X × ℝ →L[ℝ] X) →L[ℝ] X := ContinuousLinearMap.apply ℝ X (0, 1)
    have hcomp : HasFDerivAt (fun y : X ↦ fderiv ℝ Q (y, t) (0, 1))
        (eval01.comp ((fderiv ℝ (fderiv ℝ Q) (x, t)).comp (ContinuousLinearMap.inl ℝ X ℝ))) x :=
      eval01.hasFDerivAt.comp x (hQ2_diff.hasFDerivAt.comp x hprod)
    rw [hcomp.fderiv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [eval01]
  have hsymm : IsSymmSndFDerivAt ℝ Q (x, t) := hq.isSymmSndFDerivAt (by simp)
  have hsum_eq : (∑ i, ⟪b i, fderiv ℝ (fderiv ℝ Q) (x, t) (0, 1) (b i, 0)⟫_ℝ) =
      spatialDiv (fun y ↦ deriv (q y) t) x := by
    rw [hrhs]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsymm.eq (0, 1) (b i, 0)]
  rw [← hsum_eq]
  exact hsum_deriv.congr_of_eventuallyEq hdiv_ev

/-- Space-time Schwarz commutation identity
$\partial_t(\mathrm{div}\,q) = \mathrm{div}(\partial_t q)$ for jointly $C^2$ vector fields
$q : X \to \mathbb{R} \to X$. -/
theorem deriv_spatialDiv_comm {q : X → ℝ → X} (hq : ContDiff ℝ 2 (Function.uncurry q))
    (x : X) (t : ℝ) :
    deriv (fun τ ↦ spatialDiv (fun y ↦ q y τ) x) t =
      spatialDiv (fun y ↦ deriv (q y) t) x :=
  (hasDerivAt_spatialDiv hq.contDiffAt).deriv

omit [FiniteDimensional ℝ X] in
/-- Spatial differentiability of the temporal derivative field $y \mapsto \partial_t q(y, t)$ for a
jointly $C^2$ vector field $q$. -/
private lemma differentiableAt_timeDeriv_space {q : X → ℝ → X} {x : X} {t : ℝ}
    (hq : ContDiffAt ℝ 2 (Function.uncurry q) (x, t)) :
    DifferentiableAt ℝ (fun y ↦ deriv (q y) t) x := by
  have hQ2_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry q)) (x, t) :=
    (hq.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let eval01 : (X × ℝ →L[ℝ] X) →L[ℝ] X := ContinuousLinearMap.apply ℝ X (0, 1)
  have hprod : DifferentiableAt ℝ (fun y : X ↦ (y, t)) x :=
    differentiableAt_id.prodMk (differentiableAt_const t)
  exact (eval01.differentiableAt.comp x (hQ2_diff.comp x hprod)).congr_of_eventuallyEq
    (eventuallyEq_timeDeriv_fderiv hq)

/-- Hyperbolic (telegrapher / Cattaneo–Vernotte) heat conduction equation: for jointly $C^2$
temperature $T$ and heat flux $q$ satisfying the linear caloric energy conservation law and the
Maxwell–Cattaneo differential flux law on a neighborhood of $(x, t)$, eliminating $q$ yields
$c\,\tau_q\,\partial_t^2 T(x, t) + c\,\partial_t T(x, t) - k\,\Delta T(x, t) =
r(x, t) + \tau_q\,\partial_t r(x, t)$. -/
theorem hyperbolic_heat_conduction_eq
    {c k τq : ℝ} {eConst : X → ℝ} {T r : X → ℝ → ℝ} {q : X → ℝ → X} {x : X} {t : ℝ}
    (hT : ContDiff ℝ 2 (Function.uncurry T))
    (hq : ContDiff ℝ 2 (Function.uncurry q))
    (hbal : ∀ᶠ p in 𝓝 (x, t),
      IsEnergyConservationLaw (caloricEnergy c eConst T) q r p.1 p.2)
    (hmc : ∀ᶠ p in 𝓝 (x, t), IsMaxwellCattaneoFlux k τq T q p.1 p.2) :
    c * τq * iteratedDeriv 2 (T x) t + c * deriv (T x) t -
      k * Laplacian.laplacian (fun y ↦ T y t) x = r x t + τq * deriv (r x) t := by
  have hTx_cd : ContDiff ℝ 2 (T x) := hT.comp (contDiff_const.prodMk contDiff_id)
  have hTy_cd : ContDiff ℝ 2 (fun y ↦ T y t) := hT.comp (contDiff_id.prodMk contDiff_const)
  have hbal_xt : c * deriv (T x) t + spatialDiv (fun y ↦ q y t) x = r x t := by
    have h0 := hbal.self_of_nhds
    rwa [isEnergyConservationLaw_def,
      deriv_caloricEnergy ((hTx_cd.differentiable two_ne_zero).differentiableAt)] at h0
  have hbal_t : (r x) =ᶠ[𝓝 t]
      fun τ ↦ c * deriv (T x) τ + spatialDiv (fun y ↦ q y τ) x := by
    have hpath : ContinuousAt (fun τ : ℝ ↦ (x, τ)) t :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hpath.eventually hbal] with τ hτ
    have hTτ : DifferentiableAt ℝ (T x) τ :=
      (hTx_cd.differentiable two_ne_zero).differentiableAt
    rw [isEnergyConservationLaw_def, deriv_caloricEnergy hTτ] at hτ
    exact hτ.symm
  have hdT2 : HasDerivAt (fun τ ↦ c * deriv (T x) τ) (c * iteratedDeriv 2 (T x) t) t := by
    have hd1 : ContDiff ℝ 1 (deriv (T x)) := (contDiff_succ_iff_deriv (n := 1)).mp hTx_cd |>.2.2
    have hd_at : HasDerivAt (deriv (T x)) (deriv (deriv (T x)) t) t :=
      (hd1.differentiable one_ne_zero).differentiableAt.hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hd_at.const_mul c
  have hdr : deriv (r x) t = c * iteratedDeriv 2 (T x) t +
      spatialDiv (fun y ↦ deriv (q y) t) x := by
    rw [hbal_t.deriv_eq]
    exact (hdT2.add (hasDerivAt_spatialDiv hq.contDiffAt)).deriv
  have hmc_x : (fun y ↦ τq • deriv (q y) t + q y t) =ᶠ[𝓝 x]
      fun y ↦ fourierHeatFlux k T y t := by
    have hpath : ContinuousAt (fun y : X ↦ (y, t)) x :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hpath.eventually hmc] with y hy
    exact hy
  have hqy_diff : DifferentiableAt ℝ (fun y ↦ q y t) x :=
    ((hq.comp (contDiff_id.prodMk contDiff_const)).differentiable two_ne_zero).differentiableAt
  have hqdt_diff : DifferentiableAt ℝ (fun y ↦ deriv (q y) t) x :=
    differentiableAt_timeDeriv_space hq.contDiffAt
  have hqdt_smul : DifferentiableAt ℝ (fun y ↦ τq • deriv (q y) t) x :=
    (hqdt_diff.hasFDerivAt.const_smul τq).differentiableAt
  have hdiv_mc : τq * spatialDiv (fun y ↦ deriv (q y) t) x + spatialDiv (fun y ↦ q y t) x =
      -k * Laplacian.laplacian (fun y ↦ T y t) x := by
    have h1 := spatialDiv_congr_nhds hmc_x
    rw [spatialDiv_add hqdt_smul hqy_diff,
      spatialDiv_smul τq hqdt_diff, spatialDiv_fourierHeatFlux hTy_cd.contDiffAt] at h1
    exact h1
  linear_combination hbal_xt - hdiv_mc - τq * hdr

end MaxwellCattaneoHyperbolic

/-! ### 5. Nunziato Heat Conduction with Flux and Heat-Capacity Memory and Dirichlet IBVP -/

section NunziatoMemoryIBVP

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- Nunziato instantaneous-plus-memory heat flux corresponding to the distributional relaxation
kernel $\alpha(t) = k\,\delta(t) + \tilde{\alpha}(t)$:
$q(x, t) = -k\,\mathrm{grad}\,T(x, t) - \int_0^t \tilde{\alpha}(t - s)\,\mathrm{grad}\,T(x, s)\,ds$.
-/
def nunziatoHeatFlux (k : ℝ) (αTilde : ℝ → ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) : X :=
  -k • gradient (fun y ↦ T y t) x -
    ∫ s in (0 : ℝ)..t, αTilde (t - s) • gradient (fun y ↦ T y s) x

/-- Unfolding identity for `nunziatoHeatFlux`. -/
theorem nunziatoHeatFlux_def (k : ℝ) (αTilde : ℝ → ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) :
    nunziatoHeatFlux k αTilde T x t =
      -k • gradient (fun y ↦ T y t) x -
        ∫ s in (0 : ℝ)..t, αTilde (t - s) • gradient (fun y ↦ T y s) x :=
  rfl

/-- Evaluation formula for `nunziatoHeatFlux`. -/
@[grind =]
theorem nunziatoHeatFlux_apply (k : ℝ) (αTilde : ℝ → ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) :
    nunziatoHeatFlux k αTilde T x t =
      -k • gradient (fun y ↦ T y t) x -
        ∫ s in (0 : ℝ)..t, αTilde (t - s) • gradient (fun y ↦ T y s) x :=
  rfl

/-- Decomposition of `nunziatoHeatFlux` into classical `fourierHeatFlux` plus Gurtin–Pipkin
`memoryHeatFlux`. -/
theorem nunziatoHeatFlux_eq_add (k : ℝ) (αTilde : ℝ → ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) :
    nunziatoHeatFlux k αTilde T x t = fourierHeatFlux k T x t + memoryHeatFlux αTilde T x t := by
  simp [nunziatoHeatFlux, fourierHeatFlux, memoryHeatFlux, sub_eq_add_neg]

/-- When the smooth flux-memory kernel vanishes ($\tilde{\alpha} = 0$), `nunziatoHeatFlux` reduces
to the classical `fourierHeatFlux`. -/
@[simp]
theorem nunziatoHeatFlux_zero_memory (k : ℝ) (T : X → ℝ → ℝ) :
    nunziatoHeatFlux k 0 T = fourierHeatFlux k T := by
  ext x t
  simp [nunziatoHeatFlux_eq_add, memoryHeatFlux_zero_kernel]

/-- When the instantaneous conductivity vanishes ($k = 0$), `nunziatoHeatFlux` reduces to the pure
Gurtin–Pipkin `memoryHeatFlux`. -/
@[simp]
theorem nunziatoHeatFlux_zero_conductivity (αTilde : ℝ → ℝ) (T : X → ℝ → ℝ) :
    nunziatoHeatFlux 0 αTilde T = memoryHeatFlux αTilde T := by
  ext x t
  simp [nunziatoHeatFlux_eq_add]

/-- At $t = 0$, `nunziatoHeatFlux` agrees with the instantaneous `fourierHeatFlux`. -/
@[simp]
theorem nunziatoHeatFlux_at_zero (k : ℝ) (αTilde : ℝ → ℝ) (T : X → ℝ → ℝ) (x : X) :
    nunziatoHeatFlux k αTilde T x 0 = fourierHeatFlux k T x 0 := by
  simp [nunziatoHeatFlux_eq_add]

/-- Nunziato internal energy with instantaneous heat capacity $c$ and smooth heat-capacity memory
kernel $\tilde{\beta}$, corresponding to $\beta(t) = c\,\delta(t) + \tilde{\beta}(t)$:
$e(x, t) = c\,T(x, t) + \int_0^t \tilde{\beta}(t - s)\,T(x, s)\,ds + e_0(x)$. -/
def nunziatoInternalEnergy (c : ℝ) (βTilde : ℝ → ℝ) (eConst : X → ℝ) (T : X → ℝ → ℝ)
    (x : X) (t : ℝ) : ℝ :=
  c * T x t + (∫ s in (0 : ℝ)..t, βTilde (t - s) * T x s) + eConst x

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
/-- Unfolding identity for `nunziatoInternalEnergy`. -/
theorem nunziatoInternalEnergy_def (c : ℝ) (βTilde : ℝ → ℝ) (eConst : X → ℝ) (T : X → ℝ → ℝ)
    (x : X) (t : ℝ) :
    nunziatoInternalEnergy c βTilde eConst T x t =
      c * T x t + (∫ s in (0 : ℝ)..t, βTilde (t - s) * T x s) + eConst x :=
  rfl

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
/-- Evaluation formula for `nunziatoInternalEnergy`. -/
@[grind =]
theorem nunziatoInternalEnergy_apply (c : ℝ) (βTilde : ℝ → ℝ) (eConst : X → ℝ) (T : X → ℝ → ℝ)
    (x : X) (t : ℝ) :
    nunziatoInternalEnergy c βTilde eConst T x t =
      c * T x t + (∫ s in (0 : ℝ)..t, βTilde (t - s) * T x s) + eConst x :=
  rfl

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
/-- When the heat-capacity memory kernel vanishes ($\tilde{\beta} = 0$), `nunziatoInternalEnergy`
reduces to the classical `caloricEnergy`. -/
@[simp]
theorem nunziatoInternalEnergy_zero_memory (c : ℝ) (eConst : X → ℝ) (T : X → ℝ → ℝ) :
    nunziatoInternalEnergy c 0 eConst T = caloricEnergy c eConst T := by
  ext x t
  simp [nunziatoInternalEnergy, caloricEnergy]

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
/-- At $t = 0$, `nunziatoInternalEnergy` agrees with `caloricEnergy`. -/
@[simp]
theorem nunziatoInternalEnergy_at_zero (c : ℝ) (βTilde : ℝ → ℝ) (eConst : X → ℝ)
    (T : X → ℝ → ℝ) (x : X) :
    nunziatoInternalEnergy c βTilde eConst T x 0 = caloricEnergy c eConst T x 0 := by
  simp [nunziatoInternalEnergy, caloricEnergy]

/-- Spatial divergence of `nunziatoHeatFlux` for jointly $C^2$ temperature $T$ and continuous flux
memory kernel $\tilde{\alpha}$. -/
theorem spatialDiv_nunziatoHeatFlux {k : ℝ} {αTilde : ℝ → ℝ} {T : X → ℝ → ℝ}
    (hα : Continuous αTilde) (hT : ContDiff ℝ 2 (Function.uncurry T)) (x : X) (t : ℝ) :
    spatialDiv (fun y ↦ nunziatoHeatFlux k αTilde T y t) x =
      -k * Laplacian.laplacian (fun y ↦ T y t) x -
        ∫ s in (0 : ℝ)..t, αTilde (t - s) * Laplacian.laplacian (fun y ↦ T y s) x := by
  have hTy : ContDiff ℝ 2 (fun y ↦ T y t) := hT.comp (contDiff_id.prodMk contDiff_const)
  have hf_diff : DifferentiableAt ℝ (fun y ↦ fourierHeatFlux k T y t) x := by
    have hEq : (fun y ↦ fourierHeatFlux k T y t) =
        fun y ↦ (-k) • gradient (fun z ↦ T z t) y := by
      ext y; simp [fourierHeatFlux, neg_smul]
    rw [hEq]
    exact ((differentiableAt_gradient hTy.contDiffAt).hasFDerivAt.const_smul (-k)).differentiableAt
  have hm_diff : DifferentiableAt ℝ (fun y ↦ memoryHeatFlux αTilde T y t) x :=
    (hasFDerivAt_memoryHeatFlux hα hT x t).2.differentiableAt
  have hEq : (fun y ↦ nunziatoHeatFlux k αTilde T y t) =
      fun y ↦ fourierHeatFlux k T y t + memoryHeatFlux αTilde T y t :=
    funext fun y ↦ nunziatoHeatFlux_eq_add k αTilde T y t
  rw [hEq, spatialDiv_add hf_diff hm_diff, spatialDiv_fourierHeatFlux hTy.contDiffAt,
    spatialDiv_memoryHeatFlux hα hT x t, sub_eq_add_neg]

/-- Diagonal-limit helper for the Volterra Leibniz rule: for continuous $\tilde{\beta}$ and $f$,
the function $\tau \mapsto \int_t^\tau \tilde{\beta}(\tau - s)\,f(s)\,ds$ has derivative
$\tilde{\beta}(0)\,f(t)$ at $\tau = t$. -/
private lemma hasDerivAt_volterra_diag {βTilde f : ℝ → ℝ} (hβ : Continuous βTilde)
    (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s in t..τ, βTilde (τ - s) * f s) (βTilde 0 * f t) t := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [intervalIntegral.integral_same, sub_zero, smul_eq_mul]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let F : ℝ × ℝ → ℝ := fun p ↦ βTilde (p.1 - p.2) * f p.2
  have hF_cont : Continuous F :=
    (hβ.comp (continuous_fst.sub continuous_snd)).mul (hf.comp continuous_snd)
  have hFt : F (t, t) = βTilde 0 * f t := by simp [F]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds t hδ_pos] with τ hτ
  have hτ_lt : |τ - t| < δ := by simpa [Real.dist_eq] using hτ
  have hsub_eq : (∫ s in t..τ, βTilde (τ - s) * f s) - (τ - t) * (βTilde 0 * f t) =
      ∫ s in t..τ, (βTilde (τ - s) * f s - βTilde 0 * f t) := by
    have hint1 : IntervalIntegrable (fun s ↦ βTilde (τ - s) * f s) volume t τ :=
      ((hβ.comp (continuous_const.sub continuous_id)).mul hf).intervalIntegrable t τ
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ βTilde 0 * f t) volume t τ :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, smul_eq_mul]
  rw [hsub_eq]
  have hbound : ∀ s ∈ Ι t τ, ‖βTilde (τ - s) * f s - βTilde 0 * f t‖ ≤ ε := by
    intro s hs
    have hs_cc : s ∈ uIcc t τ := uIoc_subset_uIcc hs
    have hst : |s - t| ≤ |τ - t| := abs_sub_left_of_mem_uIcc hs_cc
    have hdist : dist (τ, s) (t, t) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hτ_lt (hst.trans_lt hτ_lt)
    have hlt := hδ hdist
    rw [hFt, Real.dist_eq] at hlt
    exact hlt.le
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Explicit Volterra Leibniz differentiation rule: for $C^1$ kernel $\tilde{\beta}$ and continuous
function $f$, the Volterra convolution $\tau \mapsto \int_0^\tau \tilde{\beta}(\tau - s)\,f(s)\,ds$
is differentiable at every $t \in \mathbb{R}$ with derivative
$\tilde{\beta}(0)\,f(t) + \int_0^t \tilde{\beta}'(t - s)\,f(s)\,ds$. -/
theorem hasDerivAt_volterraConvolution {βTilde f : ℝ → ℝ}
    (hβ : ContDiff ℝ 1 βTilde) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) * f s)
      (βTilde 0 * f t + ∫ s in (0 : ℝ)..t, deriv βTilde (t - s) * f s) t := by
  let g : ℝ → ℝ → ℝ := fun τ s ↦ βTilde (τ - s) * f s
  have hg_cont : Continuous g.uncurry :=
    ((hβ.continuous.comp (continuous_fst.sub continuous_snd)).mul (hf.comp continuous_snd))
  have hg_diff : ∀ s ∈ [[(0 : ℝ), t]], DifferentiableOn ℝ (fun τ ↦ g τ s) univ := by
    intro s _
    have hd : Differentiable ℝ (fun τ ↦ βTilde (τ - s) * f s) :=
      ((hβ.differentiable one_ne_zero).comp (differentiable_id.sub_const s)).mul_const (f s)
    exact hd.differentiableOn
  have hg_deriv_eq : ∀ p : ℝ × ℝ,
      fderiv ℝ (fun τ ↦ g τ p.2) p.1 =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv βTilde (p.1 - p.2) * f p.2) := by
    intro ⟨τ, s⟩
    have hdβ : HasDerivAt βTilde (deriv βTilde (τ - s)) (τ - s) :=
      (hβ.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hdsub : HasDerivAt (fun u : ℝ ↦ u - s) 1 τ := by
      simpa using (hasDerivAt_id τ).sub_const s
    have hd : HasDerivAt (fun u ↦ βTilde (u - s) * f s) (deriv βTilde (τ - s) * f s) τ := by
      simpa using (hdβ.comp τ hdsub).mul_const (f s)
    exact hd.hasFDerivAt.fderiv
  have hg_fderiv_cont : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fun τ ↦ g τ p.2) p.1) := by
    simp_rw [hg_deriv_eq]
    have hd_cont : Continuous (deriv βTilde) :=
      ((contDiff_succ_iff_deriv (n := 0)).mp hβ |>.2.2).continuous
    have hscalar : Continuous (fun p : ℝ × ℝ ↦ deriv βTilde (p.1 - p.2) * f p.2) :=
      (hd_cont.comp (continuous_fst.sub continuous_snd)).mul (hf.comp continuous_snd)
    let smulCLM : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
    exact smulCLM.continuous.comp hscalar
  have hFixedFDeriv :=
    intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) univ_mem
      hg_cont.continuousOn hg_diff hg_fderiv_cont.continuousOn (x₀ := t) (a := 0) (b := t)
  have hFixedDeriv : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..t, g τ s)
      (∫ s in (0 : ℝ)..t, deriv βTilde (t - s) * f s) t := by
    have hd := hFixedFDeriv.hasDerivAt
    refine hd.congr_deriv ?_
    let applyOne : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
    have hInt : IntervalIntegrable (fun s ↦ fderiv ℝ (fun τ ↦ g τ s) t) volume 0 t :=
      (hg_fderiv_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t
    change applyOne (∫ s in (0 : ℝ)..t, fderiv ℝ (fun τ ↦ g τ s) t) = _
    rw [← applyOne.intervalIntegral_comp_comm hInt]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have heq := hg_deriv_eq (t, s)
    simp [applyOne, heq]
  have hDiag := hasDerivAt_volterra_diag hβ.continuous hf t
  have hSplit : ∀ τ, (∫ s in (0 : ℝ)..τ, g τ s) =
      (∫ s in (0 : ℝ)..t, g τ s) + ∫ s in t..τ, g τ s := by
    intro τ
    have hint0t : IntervalIntegrable (g τ) volume 0 t :=
      ((hβ.continuous.comp (continuous_const.sub continuous_id)).mul hf).intervalIntegrable 0 t
    have hinttτ : IntervalIntegrable (g τ) volume t τ :=
      ((hβ.continuous.comp (continuous_const.sub continuous_id)).mul hf).intervalIntegrable t τ
    exact (intervalIntegral.integral_add_adjacent_intervals hint0t hinttτ).symm
  have hEv : (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) * f s) =ᶠ[𝓝 t]
      ((fun τ ↦ ∫ s in t..τ, βTilde (τ - s) * f s) + fun τ ↦ ∫ s in (0 : ℝ)..t, g τ s) :=
    Eventually.of_forall fun τ ↦ by
      change (∫ s in (0 : ℝ)..τ, g τ s) = (∫ s in t..τ, g τ s) + ∫ s in (0 : ℝ)..t, g τ s
      rw [hSplit τ, add_comm]
  exact (hDiag.add hFixedDeriv).congr_of_eventuallyEq hEv

/-- Nunziato heat conduction equation with flux and heat-capacity memory (general
convolution-differentiable form): for jointly $C^2$ temperature $T$, continuous $\tilde{\alpha}$,
and Volterra energy convolution differentiable at $t$, continuum energy conservation yields
$c\,\partial_t T + \partial_t \int_0^t \tilde{\beta}(t - s)\,T(x, s)\,ds
- k\,\Delta T - \int_0^t \tilde{\alpha}(t - s)\,\Delta T(x, s)\,ds = r$. -/
theorem nunziato_heat_memory_eq_of_differentiableAt
    {c k : ℝ} {eConst : X → ℝ} {αTilde βTilde : ℝ → ℝ} {T r : X → ℝ → ℝ} {x : X} {t : ℝ}
    (hα : Continuous αTilde)
    (hT : ContDiff ℝ 2 (Function.uncurry T))
    (hβConv : DifferentiableAt ℝ (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) * T x s) t)
    (hbal : IsEnergyConservationLaw (nunziatoInternalEnergy c βTilde eConst T)
      (nunziatoHeatFlux k αTilde T) r x t) :
    c * deriv (T x) t + deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) * T x s) t -
      k * Laplacian.laplacian (fun y ↦ T y t) x -
      (∫ s in (0 : ℝ)..t, αTilde (t - s) * Laplacian.laplacian (fun y ↦ T y s) x) = r x t := by
  have hTt : DifferentiableAt ℝ (T x) t :=
    ((hT.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero).differentiableAt
  have he_deriv : deriv (nunziatoInternalEnergy c βTilde eConst T x) t =
      c * deriv (T x) t + deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) * T x s) t :=
    (((hTt.hasDerivAt.const_mul c).add hβConv.hasDerivAt).add_const (eConst x)).deriv
  rw [isEnergyConservationLaw_def, he_deriv, spatialDiv_nunziatoHeatFlux hα hT x t] at hbal
  linarith

/-- Nunziato heat conduction equation with flux and heat-capacity memory: for jointly $C^2$
temperature $T$, continuous $\tilde{\alpha}$, and $C^1$ heat-capacity relaxation kernel
$\tilde{\beta}$, continuum energy conservation yields
$c\,\partial_t T + \partial_t \int_0^t \tilde{\beta}(t - s)\,T(x, s)\,ds
- k\,\Delta T - \int_0^t \tilde{\alpha}(t - s)\,\Delta T(x, s)\,ds = r$. -/
theorem nunziato_heat_memory_eq
    {c k : ℝ} {eConst : X → ℝ} {αTilde βTilde : ℝ → ℝ} {T r : X → ℝ → ℝ} {x : X} {t : ℝ}
    (hα : Continuous αTilde) (hβ : ContDiff ℝ 1 βTilde)
    (hT : ContDiff ℝ 2 (Function.uncurry T))
    (hbal : IsEnergyConservationLaw (nunziatoInternalEnergy c βTilde eConst T)
      (nunziatoHeatFlux k αTilde T) r x t) :
    c * deriv (T x) t + deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) * T x s) t -
      k * Laplacian.laplacian (fun y ↦ T y t) x -
      (∫ s in (0 : ℝ)..t, αTilde (t - s) * Laplacian.laplacian (fun y ↦ T y s) x) = r x t := by
  have hTx_cont : Continuous (T x) :=
    (hT.comp (contDiff_const.prodMk contDiff_id)).continuous
  exact nunziato_heat_memory_eq_of_differentiableAt hα hT
    (hasDerivAt_volterraConvolution hβ hTx_cont t).differentiableAt hbal

/-- Expanded Volterra form of the Nunziato heat conduction equation after evaluating the time
derivative of the heat-capacity memory integral via `hasDerivAt_volterraConvolution`. -/
theorem nunziato_heat_memory_expanded_eq
    {c k : ℝ} {eConst : X → ℝ} {αTilde βTilde : ℝ → ℝ} {T r : X → ℝ → ℝ} {x : X} {t : ℝ}
    (hα : Continuous αTilde) (hβ : ContDiff ℝ 1 βTilde)
    (hT : ContDiff ℝ 2 (Function.uncurry T))
    (hbal : IsEnergyConservationLaw (nunziatoInternalEnergy c βTilde eConst T)
      (nunziatoHeatFlux k αTilde T) r x t) :
    c * deriv (T x) t + βTilde 0 * T x t +
      (∫ s in (0 : ℝ)..t, deriv βTilde (t - s) * T x s) -
      k * Laplacian.laplacian (fun y ↦ T y t) x -
      (∫ s in (0 : ℝ)..t, αTilde (t - s) * Laplacian.laplacian (fun y ↦ T y s) x) = r x t := by
  have hTx_cont : Continuous (T x) :=
    (hT.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hEq := nunziato_heat_memory_eq hα hβ hT hbal
  rw [(hasDerivAt_volterraConvolution hβ hTx_cont t).deriv] at hEq
  linarith

/-- Classical solution predicate for the homogeneous Dirichlet initial-boundary value problem of
heat conduction with flux and heat-capacity memory on a bounded spatial domain $\Omega \subseteq X$:
$\Omega$ is bounded, $T$ is jointly $C^2$, $T$ satisfies the Nunziato integrodifferential heat
equation on $\Omega \times [0, \infty)$, vanishes on $\partial\Omega \times [0, \infty)$, and
matches the initial thermal state $T_0$ on $\Omega$ at $t = 0$. -/
def IsDirichletMemoryIBVPSolution (Ω : Set X) (c k : ℝ) (αTilde βTilde : ℝ → ℝ)
    (T₀ : X → ℝ) (r T : X → ℝ → ℝ) : Prop :=
  Bornology.IsBounded Ω ∧
    ContDiff ℝ 2 (Function.uncurry T) ∧
    (∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t →
      c * deriv (T x) t + deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) * T x s) t -
        k * Laplacian.laplacian (fun y ↦ T y t) x -
        (∫ s in (0 : ℝ)..t, αTilde (t - s) * Laplacian.laplacian (fun y ↦ T y s) x) = r x t) ∧
    (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 ≤ t → T x t = 0) ∧
    (∀ x ∈ Ω, T x 0 = T₀ x)

/-- Unfolding characterization of `IsDirichletMemoryIBVPSolution`. -/
theorem isDirichletMemoryIBVPSolution_def (Ω : Set X) (c k : ℝ) (αTilde βTilde : ℝ → ℝ)
    (T₀ : X → ℝ) (r T : X → ℝ → ℝ) :
    IsDirichletMemoryIBVPSolution Ω c k αTilde βTilde T₀ r T ↔
      Bornology.IsBounded Ω ∧
        ContDiff ℝ 2 (Function.uncurry T) ∧
        (∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t →
          c * deriv (T x) t + deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) * T x s) t -
            k * Laplacian.laplacian (fun y ↦ T y t) x -
            (∫ s in (0 : ℝ)..t, αTilde (t - s) * Laplacian.laplacian (fun y ↦ T y s) x) =
              r x t) ∧
        (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 ≤ t → T x t = 0) ∧
        (∀ x ∈ Ω, T x 0 = T₀ x) :=
  Iff.rfl

/-- Characterization of `IsDirichletMemoryIBVPSolution`. -/
@[simp, grind =]
theorem isDirichletMemoryIBVPSolution_iff (Ω : Set X) (c k : ℝ) (αTilde βTilde : ℝ → ℝ)
    (T₀ : X → ℝ) (r T : X → ℝ → ℝ) :
    IsDirichletMemoryIBVPSolution Ω c k αTilde βTilde T₀ r T ↔
      Bornology.IsBounded Ω ∧
        ContDiff ℝ 2 (Function.uncurry T) ∧
        (∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t →
          c * deriv (T x) t + deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) * T x s) t -
            k * Laplacian.laplacian (fun y ↦ T y t) x -
            (∫ s in (0 : ℝ)..t, αTilde (t - s) * Laplacian.laplacian (fun y ↦ T y s) x) =
              r x t) ∧
        (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 ≤ t → T x t = 0) ∧
        (∀ x ∈ Ω, T x 0 = T₀ x) :=
  Iff.rfl

/-- Bridge from continuum energy conservation under the Nunziato constitutive laws to
`IsDirichletMemoryIBVPSolution` on a bounded domain $\Omega$. -/
theorem isDirichletMemoryIBVPSolution_of_energyConservation
    {Ω : Set X} {c k : ℝ} {eConst T₀ : X → ℝ} {αTilde βTilde : ℝ → ℝ} {r T : X → ℝ → ℝ}
    (hΩ : Bornology.IsBounded Ω)
    (hα : Continuous αTilde) (hβ : ContDiff ℝ 1 βTilde)
    (hT : ContDiff ℝ 2 (Function.uncurry T))
    (hbal : ∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t →
      IsEnergyConservationLaw (nunziatoInternalEnergy c βTilde eConst T)
        (nunziatoHeatFlux k αTilde T) r x t)
    (hbc : ∀ x ∈ frontier Ω, ∀ t : ℝ, 0 ≤ t → T x t = 0)
    (hic : ∀ x ∈ Ω, T x 0 = T₀ x) :
    IsDirichletMemoryIBVPSolution Ω c k αTilde βTilde T₀ r T :=
  ⟨hΩ, hT, fun x hx t ht ↦ nunziato_heat_memory_eq hα hβ hT (hbal x hx t ht), hbc, hic⟩

end NunziatoMemoryIBVP

/-! ### 6. Concrete Non-Degenerate Exact Solution Witness on the $d$-Dimensional Unit Ball -/

section UnitBallWitness

/-- Radial parabolic-decay temperature profile $T(x, t) = (1 - \|x\|^2) e^{-t}$ on an inner product
space, vanishing on the unit sphere $\|x\| = 1$ and strictly positive inside the open unit ball. -/
def radialBallTemperature {X : Type*} [NormedAddCommGroup X] (x : X) (t : ℝ) : ℝ :=
  (1 - ‖x‖ ^ 2) * Real.exp (-t)

/-- Initial temperature profile $T_0(x) = 1 - \|x\|^2$ for `radialBallTemperature`. -/
def radialBallInitialTemp {X : Type*} [NormedAddCommGroup X] (x : X) : ℝ :=
  1 - ‖x‖ ^ 2

/-- Closed-form distributed heat source matching `radialBallTemperature` under exponential memory
kernels $\tilde{\alpha}(t) = \alpha_1 e^{-t}$ and $\tilde{\beta}(t) = \beta_1 e^{-t}$ in spatial
dimension $d$:
$r(x, t) = \big((\beta_1 (1 - t) - c)(1 - \|x\|^2) + 2 d (k + \alpha_1 t)\big) e^{-t}$. -/
def radialBallHeatSource (d : ℕ) (c k α₁ β₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ((β₁ * (1 - t) - c) * (1 - ‖x‖ ^ 2) + 2 * (d : ℝ) * (k + α₁ * t)) * Real.exp (-t)

/-- Gradient of the radial profile $x \mapsto 1 - \|x\|^2$ equals $-2x$ on any real Hilbert
space. -/
private lemma gradient_one_sub_norm_sq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (x : X) :
    gradient (fun y : X ↦ (1 - ‖y‖ ^ 2 : ℝ)) x = (-2 : ℝ) • x := by
  have hEq : (fun y : X ↦ (1 - ‖y‖ ^ 2 : ℝ)) = fun y : X ↦ 1 - ⟪y, y⟫_ℝ := by
    ext y
    rw [real_inner_self_eq_norm_sq]
  rw [hEq]
  have hid : HasFDerivAt (fun y : X ↦ y) (ContinuousLinearMap.id ℝ X) x := hasFDerivAt_id x
  have hinner : HasFDerivAt (fun y : X ↦ ⟪y, y⟫_ℝ) (InnerProductSpace.toDual ℝ X ((2 : ℝ) • x))
      x := by
    have hd := hid.inner ℝ hid
    refine hd.congr_fderiv ?_
    ext v
    change ⟪x, v⟫_ℝ + ⟪v, x⟫_ℝ = InnerProductSpace.toDual ℝ X ((2 : ℝ) • x) v
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, real_inner_comm v x]
    ring
  have hsub : HasFDerivAt (fun y : X ↦ 1 - ⟪y, y⟫_ℝ)
      (InnerProductSpace.toDual ℝ X ((-2 : ℝ) • x)) x := by
    have hd := (hasFDerivAt_const (1 : ℝ) x).sub hinner
    refine hd.congr_fderiv ?_
    ext v
    simp [neg_smul]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsub).gradient

/-- Smoothness of the radial profile $y \mapsto 1 - \|y\|^2$ on any real inner product space. -/
private lemma contDiff_one_sub_norm_sq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    ContDiff ℝ 2 (fun y : X ↦ (1 - ‖y‖ ^ 2 : ℝ)) := by
  have hEq : (fun y : X ↦ (1 - ‖y‖ ^ 2 : ℝ)) = fun y : X ↦ 1 - ⟪y, y⟫_ℝ :=
    funext fun _ ↦ by rw [real_inner_self_eq_norm_sq]
  rw [hEq]
  have hid : ContDiff ℝ 2 (fun y : X ↦ y) := contDiff_id
  exact contDiff_const.sub (hid.inner ℝ hid)

/-- Laplacian of $x \mapsto 1 - \|x\|^2$ on a finite-dimensional real Hilbert space $X$ equals
$-2\,\mathrm{finrank}_{\mathbb{R}}(X)$. -/
private lemma laplacian_one_sub_norm_sq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (x : X) :
    Laplacian.laplacian (fun y : X ↦ (1 - ‖y‖ ^ 2 : ℝ)) x = -2 * (Module.finrank ℝ X : ℝ) := by
  rw [← spatialDiv_gradient_eq_laplacian contDiff_one_sub_norm_sq.contDiffAt]
  have hgrad : gradient (fun y : X ↦ (1 - ‖y‖ ^ 2 : ℝ)) = fun y : X ↦ (-2 : ℝ) • y :=
    funext gradient_one_sub_norm_sq
  have hid_diff : DifferentiableAt ℝ (fun y : X ↦ y) x := differentiableAt_id
  rw [hgrad, spatialDiv_smul (-2 : ℝ) hid_diff, spatialDiv_def, fderiv_fun_id]
  change (-2 : ℝ) * LinearMap.trace ℝ X LinearMap.id = -2 * (Module.finrank ℝ X : ℝ)
  rw [LinearMap.trace_id]

/-- Concrete non-degenerate instantiation of the homogeneous Dirichlet heat-memory IBVP on the open
unit ball $\Omega = \{x \in \mathbb{R}^d \mid \|x\| < 1\}$ (`EuclideanSpace ℝ (Fin d)`) for every
spatial dimension $d \ge 1$ and positive physical parameters $c, k, \alpha_1, \beta_1 > 0$:
the domain is bounded and nonempty with nonempty boundary, both relaxation kernels
$\tilde{\alpha}(t) = \alpha_1 e^{-t}$ and $\tilde{\beta}(t) = \beta_1 e^{-t}$ are strictly positive
and strictly decreasing, the temperature $T(x, t) = (1 - \|x\|^2) e^{-t}$ is strictly positive at
the origin, and `IsDirichletMemoryIBVPSolution` holds with exact closed-form source
`radialBallHeatSource`. -/
theorem radialUnitBall_isDirichletMemoryIBVPSolution (d : ℕ) [NeZero d]
    {c k α₁ β₁ : ℝ} (hc : 0 < c) (hk : 0 < k) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
    let αTilde : ℝ → ℝ := expRelaxationKernel α₁ 1
    let βTilde : ℝ → ℝ := expRelaxationKernel β₁ 1
    (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω ∧
      (frontier Ω).Nonempty ∧
      0 < radialBallTemperature (0 : EuclideanSpace ℝ (Fin d)) 0 ∧
      0 < c * k ∧
      (∀ t, 0 < αTilde t ∧ 0 < βTilde t) ∧
      StrictAnti αTilde ∧ StrictAnti βTilde ∧
      IsDirichletMemoryIBVPSolution Ω c k αTilde βTilde
        radialBallInitialTemp (radialBallHeatSource d c k α₁ β₁)
        (radialBallTemperature (X := EuclideanSpace ℝ (Fin d))) := by
  intro Ω αTilde βTilde
  let Euc := EuclideanSpace ℝ (Fin d)
  have h0_mem : (0 : Euc) ∈ Ω := Metric.mem_ball_self zero_lt_one
  have hfront_ne : (frontier Ω).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ), ?_⟩
    rw [frontier_ball (0 : Euc) one_ne_zero, Metric.mem_sphere, dist_zero_right,
      PiLp.norm_single, Real.norm_eq_abs, abs_one]
  have hT0_pos : 0 < radialBallTemperature (0 : Euc) 0 := by simp [radialBallTemperature]
  have hα_pos : ∀ t, 0 < αTilde t := expRelaxationKernel_pos hα₁ zero_lt_one
  have hβ_pos : ∀ t, 0 < βTilde t := expRelaxationKernel_pos hβ₁ zero_lt_one
  have hT_cd : ContDiff ℝ 2 (Function.uncurry (radialBallTemperature (X := Euc))) := by
    have hEq : Function.uncurry (radialBallTemperature (X := Euc)) =
        fun p : Euc × ℝ ↦ (1 - ⟪p.1, p.1⟫_ℝ) * Real.exp (-p.2) := by
      ext ⟨x, t⟩
      simp only [Function.uncurry_apply_pair, radialBallTemperature, real_inner_self_eq_norm_sq]
    rw [hEq]
    have hfst : ContDiff ℝ 2 (Prod.fst : Euc × ℝ → Euc) := contDiff_fst
    exact (contDiff_const.sub (hfst.inner ℝ hfst)).mul
      (Real.contDiff_exp.comp contDiff_snd.neg)
  have hLap : ∀ s : ℝ, ∀ x : Euc,
      Laplacian.laplacian (fun y : Euc ↦ radialBallTemperature y s) x =
        -2 * (d : ℝ) * Real.exp (-s) := by
    intro s x
    have hfun : (fun y : Euc ↦ radialBallTemperature y s) =
        Real.exp (-s) • fun y : Euc ↦ (1 - ‖y‖ ^ 2 : ℝ) := by
      ext y; simp [radialBallTemperature, mul_comm]
    rw [hfun, InnerProductSpace.laplacian_smul (Real.exp (-s)) contDiff_one_sub_norm_sq.contDiffAt,
      laplacian_one_sub_norm_sq, finrank_euclideanSpace_fin, smul_eq_mul]
    ring
  refine ⟨h0_mem, hfront_ne, hT0_pos, mul_pos hc hk, fun t ↦ ⟨hα_pos t, hβ_pos t⟩,
    strictAnti_expRelaxationKernel hα₁ zero_lt_one,
    strictAnti_expRelaxationKernel hβ₁ zero_lt_one, ?_⟩
  refine ⟨Metric.isBounded_ball, hT_cd, ?_, ?_, ?_⟩
  · intro x _ t _
    have hexp_neg : ∀ τ : ℝ, HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-τ)) τ :=
      fun τ ↦ (hasDerivAt_neg τ).exp.congr_deriv (by ring)
    have hdT : deriv (radialBallTemperature x) t = -(1 - ‖x‖ ^ 2) * Real.exp (-t) := by
      have hfun : radialBallTemperature x = fun τ : ℝ ↦ (1 - ‖x‖ ^ 2) * Real.exp (-τ) := rfl
      rw [hfun, ((hexp_neg t).const_mul (1 - ‖x‖ ^ 2)).deriv]
      ring
    have hβ_conv_eq : (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) * radialBallTemperature x s) =
        fun τ : ℝ ↦ β₁ * (1 - ‖x‖ ^ 2) * (τ * Real.exp (-τ)) := by
      ext τ
      have hcongr : ∀ s, βTilde (τ - s) * radialBallTemperature x s =
          β₁ * (1 - ‖x‖ ^ 2) * Real.exp (-τ) := by
        intro s
        simp only [βTilde, expRelaxationKernel, radialBallTemperature, div_one]
        calc β₁ * Real.exp (-(τ - s)) * ((1 - ‖x‖ ^ 2) * Real.exp (-s))
            = β₁ * (1 - ‖x‖ ^ 2) * (Real.exp (-(τ - s)) * Real.exp (-s)) := by ring
          _ = β₁ * (1 - ‖x‖ ^ 2) * Real.exp (-(τ - s) + -s) := by rw [← Real.exp_add]
          _ = β₁ * (1 - ‖x‖ ^ 2) * Real.exp (-τ) := by congr 2; ring
      simp_rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have hdβ_conv : deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, βTilde (τ - s) * radialBallTemperature x s)
        t = β₁ * (1 - t) * (1 - ‖x‖ ^ 2) * Real.exp (-t) := by
      rw [hβ_conv_eq]
      have hmul : HasDerivAt (fun τ : ℝ ↦ τ * Real.exp (-τ))
          (1 * Real.exp (-t) + t * (-Real.exp (-t))) t :=
        (hasDerivAt_id t).mul (hexp_neg t)
      rw [(hmul.const_mul (β₁ * (1 - ‖x‖ ^ 2))).deriv]
      ring
    have hα_int : (∫ s in (0 : ℝ)..t,
        αTilde (t - s) * Laplacian.laplacian (fun y : Euc ↦ radialBallTemperature y s) x) =
        -2 * (d : ℝ) * α₁ * t * Real.exp (-t) := by
      have hcongr : ∀ s,
          αTilde (t - s) * Laplacian.laplacian (fun y : Euc ↦ radialBallTemperature y s) x =
            -2 * (d : ℝ) * α₁ * Real.exp (-t) := by
        intro s
        rw [hLap s x]
        simp only [αTilde, expRelaxationKernel, div_one]
        calc α₁ * Real.exp (-(t - s)) * (-2 * (d : ℝ) * Real.exp (-s))
            = -2 * (d : ℝ) * α₁ * (Real.exp (-(t - s)) * Real.exp (-s)) := by ring
          _ = -2 * (d : ℝ) * α₁ * Real.exp (-(t - s) + -s) := by rw [← Real.exp_add]
          _ = -2 * (d : ℝ) * α₁ * Real.exp (-t) := by congr 2; ring
      simp_rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    rw [hdT, hdβ_conv, hLap t x, hα_int, radialBallHeatSource]
    ring
  · intro x hx t _
    have hx_le : ‖x‖ ≤ 1 := by
      have hcl : x ∈ Metric.closedBall (0 : Euc) 1 :=
        Metric.closure_ball_subset_closedBall hx.1
      simpa using hcl
    have hx_ge : 1 ≤ ‖x‖ := by
      have hnot : x ∉ Metric.ball (0 : Euc) 1 := by
        simpa [Ω, Metric.isOpen_ball.interior_eq] using hx.2
      simpa [Metric.mem_ball, not_lt] using hnot
    have hx_eq : ‖x‖ = 1 := le_antisymm hx_le hx_ge
    simp [radialBallTemperature, hx_eq]
  · intro x _
    simp [radialBallTemperature, radialBallInitialTemp]

end UnitBallWitness

end Papers.arxiv_2111_14090
