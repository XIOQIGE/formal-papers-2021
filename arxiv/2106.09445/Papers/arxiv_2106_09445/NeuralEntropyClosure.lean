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

public import Papers.arxiv_2106_09445.InputConvexNet
public import Papers.arxiv_2106_09445.MinimalEntropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Neural Entropy Closure, Sobolev Loss, and Structure-Preservation Theorems

This module formalizes under standard Lean axioms Section 3.1 (lines 348–381, excluding
commented draft blocks) of `main.tex` (`arXiv:2106.09445v1`),
building on `Papers.arxiv-2106.09445.MinimalEntropy` and
`Papers.arxiv-2106.09445.InputConvexNet`.

## Main declarations

* **Neural entropy closure & Sobolev training loss**:
  `Papers.arxiv_2106_09445.neuralMultiplier`,
  `Papers.arxiv_2106_09445.neuralReconstructedDensity`,
  `Papers.arxiv_2106_09445.neuralMoment`,
  `Papers.arxiv_2106_09445.neuralMomentFlux`,
  `Papers.arxiv_2106_09445.neuralEntropyFlux`,
  `Papers.arxiv_2106_09445.neuralSobolevLoss`,
  `Papers.arxiv_2106_09445.neuralSobolevLoss_nonneg`,
  `Papers.arxiv_2106_09445.neuralSobolevLoss_eq_zero_iff`,
  `Papers.arxiv_2106_09445.neuralSobolevLoss_mbMinEntropy_eq_zero`.
* **Invariant range & conservation**:
  `Papers.arxiv_2106_09445.neuralMoment_mem_mbRealizableSet`,
  `Papers.arxiv_2106_09445.neuralMoment_icnn_mem_mbRealizableSet`,
  `Papers.arxiv_2106_09445.IsNeuralMomentSol`,
  `Papers.arxiv_2106_09445.neural_component_conservation`,
  `Papers.arxiv_2106_09445.neural_vector_conservation`,
  `Papers.arxiv_2106_09445.icnn_component_conservation`,
  `Papers.arxiv_2106_09445.icnn_vector_conservation`.
* **Legendre entropy–entropy-flux pair & local entropy dissipation**:
  `Papers.arxiv_2106_09445.neuralEntropyFlux_eq_legendre`,
  `Papers.arxiv_2106_09445.neural_local_entropy_dissipation`,
  `Papers.arxiv_2106_09445.icnn_local_entropy_dissipation`,
  `Papers.arxiv_2106_09445.neural_linearBoltzmannOp_dissipation`,
  `Papers.arxiv_2106_09445.icnn_linearBoltzmannOp_dissipation`,
  `Papers.arxiv_2106_09445.icnn_local_entropy_dissipation_linearBoltzmannOp_nonpos`.
* **Symmetric hyperbolicity (Friedrichs symmetrizability) & neural H-theorem**:
  `Papers.arxiv_2106_09445.hasFDerivAt_neuralMomentFlux_icnn`,
  `Papers.arxiv_2106_09445.toMatrix_fderiv_neuralMomentFlux_icnn`,
  `Papers.arxiv_2106_09445.hasFDerivAt_sum_smul_neuralMomentFlux_icnn`,
  `Papers.arxiv_2106_09445.toMatrix_fderiv_sum_smul_neuralMomentFlux_icnn`,
  `Papers.arxiv_2106_09445.neuralMomentFlux_hyperbolic_icnn`,
  `Papers.arxiv_2106_09445.neural_hTheorem`,
  `Papers.arxiv_2106_09445.icnn_hTheorem`,
  `Papers.arxiv_2106_09445.m1OneDimFullArch_hyperbolic_witness`.

## Source correspondence

Read against `main.tex` (`arXiv:2106.09445v1`, lines 348–381):
* `\label{eq_u_theta}` (lines 350–356): `neuralMultiplier`, `neuralReconstructedDensity`,
  `neuralMoment`, `neuralMomentFlux`, `neuralEntropyFlux`.
* `\label{eq_nwLoss}` (lines 358–360): `neuralSobolevLoss`, `neuralSobolevLoss_nonneg`,
  `neuralSobolevLoss_eq_zero_iff`, `neuralSobolevLoss_mbMinEntropy_eq_zero`.
* Structure preservation of the softplus ICNN closure (lines 361–381):
  - Invariant range: `neuralMoment_mem_mbRealizableSet`, `neuralMoment_icnn_mem_mbRealizableSet`.
  - Conservation: `IsNeuralMomentSol`, `neural_component_conservation`,
    `neural_vector_conservation`, `icnn_component_conservation`, `icnn_vector_conservation`.
  - Entropy–entropy-flux pair & local dissipation: `neuralEntropyFlux_eq_legendre`,
    `neural_local_entropy_dissipation`, `icnn_local_entropy_dissipation`,
    `neural_linearBoltzmannOp_dissipation`, `icnn_linearBoltzmannOp_dissipation`.
  - Hyperbolicity (Friedrichs symmetrizability): `hasFDerivAt_neuralMomentFlux_icnn`,
    `toMatrix_fderiv_neuralMomentFlux_icnn`, `neuralMomentFlux_hyperbolic_icnn`.
  - Neural H-theorem: `neural_hTheorem`, `icnn_hTheorem`.

## Formalization Notes

None (the Section 2 conservation erratum at `\label{eq_momentRT_lhS}` applies identically here and
is handled faithfully in `neural_component_conservation` and `neural_vector_conservation`).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_09445

/-! ### 1. Neural Entropy Closure Operators and Sobolev Loss -/

section NeuralClosureDefs

variable {V : Type*} {d N : ℕ}

/-- Neural Lagrange multiplier $\alpha_\theta(u) = \nabla_u h_\theta(u)$. -/
def neuralMultiplier (hθ : MomentSpace N → ℝ) (u : MomentSpace N) : MomentSpace N :=
  gradient hθ u

/-- Definitional unfolding of `neuralMultiplier`. -/
theorem neuralMultiplier_def (hθ : MomentSpace N → ℝ) :
    neuralMultiplier hθ = gradient hθ :=
  rfl

/-- Pointwise evaluation equation for `neuralMultiplier`. -/
@[simp, grind =]
theorem neuralMultiplier_apply (hθ : MomentSpace N → ℝ) (u : MomentSpace N) :
    neuralMultiplier hθ u = gradient hθ u :=
  rfl

/-- Neural reconstructed Maxwell–Boltzmann kinetic density
$f_\theta(u)(v) = \exp\langle \alpha_\theta(u), m(v) \rangle$. -/
def neuralReconstructedDensity (m : V → MomentSpace N) (hθ : MomentSpace N → ℝ)
    (u : MomentSpace N) (v : V) : ℝ :=
  mbReconstructedDensity m (neuralMultiplier hθ u) v

/-- Definitional unfolding of `neuralReconstructedDensity`. -/
theorem neuralReconstructedDensity_def (m : V → MomentSpace N) (hθ : MomentSpace N → ℝ) :
    neuralReconstructedDensity m hθ =
      fun u v ↦ mbReconstructedDensity m (neuralMultiplier hθ u) v :=
  rfl

/-- Pointwise evaluation equation for `neuralReconstructedDensity`. -/
@[simp, grind =]
theorem neuralReconstructedDensity_apply (m : V → MomentSpace N) (hθ : MomentSpace N → ℝ)
    (u : MomentSpace N) (v : V) :
    neuralReconstructedDensity m hθ u v = mbReconstructedDensity m (neuralMultiplier hθ u) v :=
  rfl

/-- Every neural Maxwell–Boltzmann reconstructed density is strictly positive everywhere. -/
theorem neuralReconstructedDensity_pos (m : V → MomentSpace N) (hθ : MomentSpace N → ℝ)
    (u : MomentSpace N) (v : V) :
    0 < neuralReconstructedDensity m hθ u v :=
  mbReconstructedDensity_pos m (neuralMultiplier hθ u) v

variable [MeasurableSpace V]

/-- Reconstructed moment vector $u_\theta(u) = \langle m f_\theta(u) \rangle$. -/
def neuralMoment (μ : Measure V) (M : Set V) (m : V → MomentSpace N) (hθ : MomentSpace N → ℝ)
    (u : MomentSpace N) : MomentSpace N :=
  momentVec μ M m (neuralReconstructedDensity m hθ u)

/-- Definitional unfolding of `neuralMoment`. -/
theorem neuralMoment_def (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (hθ : MomentSpace N → ℝ) :
    neuralMoment μ M m hθ = fun u ↦ momentVec μ M m (neuralReconstructedDensity m hθ u) :=
  rfl

/-- Pointwise evaluation equation for `neuralMoment`. -/
@[simp, grind =]
theorem neuralMoment_apply (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (hθ : MomentSpace N → ℝ) (u : MomentSpace N) :
    neuralMoment μ M m hθ u = momentVec μ M m (neuralReconstructedDensity m hθ u) :=
  rfl

/-- Directional neural moment flux $F_{\theta,k}(u) = \langle v_k m f_\theta(u) \rangle$. -/
def neuralMomentFlux (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (M : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (hθ : MomentSpace N → ℝ) (k : Fin d) (u : MomentSpace N) : MomentSpace N :=
  momentVec μ M (fun v ↦ v.ofLp k • m v) (neuralReconstructedDensity m hθ u)

/-- Definitional unfolding of `neuralMomentFlux`. -/
theorem neuralMomentFlux_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (M : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (hθ : MomentSpace N → ℝ) (k : Fin d) :
    neuralMomentFlux μ M m hθ k =
      fun u ↦ momentVec μ M (fun v ↦ v.ofLp k • m v) (neuralReconstructedDensity m hθ u) :=
  rfl

/-- Pointwise evaluation equation for `neuralMomentFlux`. -/
@[simp, grind =]
theorem neuralMomentFlux_apply (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (M : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (hθ : MomentSpace N → ℝ) (k : Fin d) (u : MomentSpace N) :
    neuralMomentFlux μ M m hθ k u =
      momentVec μ M (fun v ↦ v.ofLp k • m v) (neuralReconstructedDensity m hθ u) :=
  rfl

/-- Directional neural entropy flux
$j_{\theta,k}(u) = \langle v_k \eta(f_\theta(u)) \rangle$. -/
def neuralEntropyFlux (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (M : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (hθ : MomentSpace N → ℝ) (k : Fin d) (u : MomentSpace N) : ℝ :=
  velAvg μ M (fun v ↦ v.ofLp k * mbEntropy (neuralReconstructedDensity m hθ u v))

/-- Definitional unfolding of `neuralEntropyFlux`. -/
theorem neuralEntropyFlux_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (M : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (hθ : MomentSpace N → ℝ) (k : Fin d) :
    neuralEntropyFlux μ M m hθ k =
      fun u ↦ velAvg μ M (fun v ↦ v.ofLp k * mbEntropy (neuralReconstructedDensity m hθ u v)) :=
  rfl

/-- Pointwise evaluation equation for `neuralEntropyFlux`. -/
@[simp, grind =]
theorem neuralEntropyFlux_apply (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (M : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (hθ : MomentSpace N → ℝ) (k : Fin d) (u : MomentSpace N) :
    neuralEntropyFlux μ M m hθ k u =
      velAvg μ M (fun v ↦ v.ofLp k * mbEntropy (neuralReconstructedDensity m hθ u v)) :=
  rfl

/-- Sobolev-type closure training loss: mean squared error over `samples`
in entropy `hθ`, Lagrange multiplier `neuralMultiplier hθ`, and reconstructed moment
`neuralMoment μ M m hθ`. -/
def neuralSobolevLoss {J : Type*} (samples : Finset J) (μ : Measure V) (M : Set V)
    (m : V → MomentSpace N) (u : J → MomentSpace N) (hVal : J → ℝ)
    (αVal : J → MomentSpace N) (hθ : MomentSpace N → ℝ) : ℝ :=
  sobolevClosureLoss samples u hVal αVal hθ (neuralMultiplier hθ) (neuralMoment μ M m hθ)

/-- Definitional unfolding of `neuralSobolevLoss`. -/
theorem neuralSobolevLoss_def {J : Type*} (samples : Finset J) (μ : Measure V) (M : Set V)
    (m : V → MomentSpace N) (u : J → MomentSpace N) (hVal : J → ℝ)
    (αVal : J → MomentSpace N) (hθ : MomentSpace N → ℝ) :
    neuralSobolevLoss samples μ M m u hVal αVal hθ =
      sobolevClosureLoss samples u hVal αVal hθ (neuralMultiplier hθ)
        (neuralMoment μ M m hθ) :=
  rfl

/-- Explicit sum representation of `neuralSobolevLoss`. -/
theorem neuralSobolevLoss_apply {J : Type*} (samples : Finset J) (μ : Measure V) (M : Set V)
    (m : V → MomentSpace N) (u : J → MomentSpace N) (hVal : J → ℝ)
    (αVal : J → MomentSpace N) (hθ : MomentSpace N → ℝ) :
    neuralSobolevLoss samples μ M m u hVal αVal hθ =
      (samples.card : ℝ)⁻¹ * ∑ j ∈ samples,
        (‖hVal j - hθ (u j)‖ ^ 2 +
          ‖αVal j - neuralMultiplier hθ (u j)‖ ^ 2 +
          ‖u j - neuralMoment μ M m hθ (u j)‖ ^ 2) :=
  sobolevClosureLoss_def samples u hVal αVal hθ (neuralMultiplier hθ) (neuralMoment μ M m hθ)

/-- Nonnegativity of `neuralSobolevLoss`. -/
theorem neuralSobolevLoss_nonneg {J : Type*} (samples : Finset J) (μ : Measure V) (M : Set V)
    (m : V → MomentSpace N) (u : J → MomentSpace N) (hVal : J → ℝ)
    (αVal : J → MomentSpace N) (hθ : MomentSpace N → ℝ) :
    0 ≤ neuralSobolevLoss samples μ M m u hVal αVal hθ :=
  sobolevClosureLoss_nonneg samples u hVal αVal hθ (neuralMultiplier hθ) (neuralMoment μ M m hθ)

/-- Zero-loss characterization on a nonempty sample set. -/
theorem neuralSobolevLoss_eq_zero_iff {J : Type*} {samples : Finset J} (hs : samples.Nonempty)
    (μ : Measure V) (M : Set V) (m : V → MomentSpace N) (u : J → MomentSpace N)
    (hVal : J → ℝ) (αVal : J → MomentSpace N) (hθ : MomentSpace N → ℝ) :
    neuralSobolevLoss samples μ M m u hVal αVal hθ = 0 ↔
      ∀ j ∈ samples,
        hθ (u j) = hVal j ∧
        neuralMultiplier hθ (u j) = αVal j ∧
        neuralMoment μ M m hθ (u j) = u j :=
  sobolevClosureLoss_eq_zero_iff hs u hVal αVal hθ (neuralMultiplier hθ) (neuralMoment μ M m hθ)

/-- Specialization of `neuralSobolevLoss` to a softplus ICNN `icnnEval net`. -/
def icnnSobolevLoss {J : Type*} {k widthN : ℕ} {width : Fin (k + 1) → ℕ}
    (samples : Finset J) (μ : Measure V) (M : Set V) (m : V → MomentSpace widthN)
    (u : J → MomentSpace widthN) (hVal : J → ℝ) (αVal : J → MomentSpace widthN)
    (net : Optimization.Ficnn (widthN + 1) 1 width) : ℝ :=
  neuralSobolevLoss samples μ M m u hVal αVal (icnnEval net)

/-- Nonnegativity of `icnnSobolevLoss`. -/
theorem icnnSobolevLoss_nonneg {J : Type*} {k widthN : ℕ} {width : Fin (k + 1) → ℕ}
    (samples : Finset J) (μ : Measure V) (M : Set V) (m : V → MomentSpace widthN)
    (u : J → MomentSpace widthN) (hVal : J → ℝ) (αVal : J → MomentSpace widthN)
    (net : Optimization.Ficnn (widthN + 1) 1 width) :
    0 ≤ icnnSobolevLoss samples μ M m u hVal αVal net :=
  neuralSobolevLoss_nonneg samples μ M m u hVal αVal (icnnEval net)

/-- Zero-loss characterization for `icnnSobolevLoss`. -/
theorem icnnSobolevLoss_eq_zero_iff {J : Type*} {k widthN : ℕ} {width : Fin (k + 1) → ℕ}
    {samples : Finset J} (hs : samples.Nonempty) (μ : Measure V) (M : Set V)
    (m : V → MomentSpace widthN) (u : J → MomentSpace widthN) (hVal : J → ℝ)
    (αVal : J → MomentSpace widthN) (net : Optimization.Ficnn (widthN + 1) 1 width) :
    icnnSobolevLoss samples μ M m u hVal αVal net = 0 ↔
      ∀ j ∈ samples,
        icnnEval net (u j) = hVal j ∧
        neuralMultiplier (icnnEval net) (u j) = αVal j ∧
        neuralMoment μ M m (icnnEval net) (u j) = u j :=
  neuralSobolevLoss_eq_zero_iff hs μ M m u hVal αVal (icnnEval net)

/-- **Exact consistency of the Sobolev training loss**: when the closure equals `mbMinEntropy` on
samples in `interior (mbRealizableSet μ M m)` paired with `mbOptimalMultiplier`, the Sobolev loss
vanishes identically. -/
theorem neuralSobolevLoss_mbMinEntropy_eq_zero {J : Type*} [TopologicalSpace V]
    [OpensMeasurableSpace V] {samples : Finset J} {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    (u : J → MomentSpace N) (hu : ∀ j ∈ samples, u j ∈ interior (mbRealizableSet μ M m)) :
    neuralSobolevLoss samples μ M m u (fun j ↦ mbMinEntropy μ M m (u j))
      (fun j ↦ mbOptimalMultiplier μ M m (u j)) (mbMinEntropy μ M m) = 0 := by
  rw [neuralSobolevLoss_apply]
  have hzero : ∀ j ∈ samples,
      ‖mbMinEntropy μ M m (u j) - mbMinEntropy μ M m (u j)‖ ^ 2 +
        ‖mbOptimalMultiplier μ M m (u j) -
          neuralMultiplier (mbMinEntropy μ M m) (u j)‖ ^ 2 +
        ‖u j - neuralMoment μ M m (mbMinEntropy μ M m) (u j)‖ ^ 2 = 0 := by
    intro j hj
    have hgrad : neuralMultiplier (mbMinEntropy μ M m) (u j) =
        mbOptimalMultiplier μ M m (u j) := by
      rw [neuralMultiplier_apply]
      exact (hasGradientAt_mbMinEntropy hM hM_meas hpos hm hspan (hu j hj)).gradient
    have hmom : neuralMoment μ M m (mbMinEntropy μ M m) (u j) = u j := by
      rw [neuralMoment_apply, neuralReconstructedDensity_def]
      dsimp only
      rw [hgrad]
      exact momentVec_mbReconstructedDensity_mbOptimalMultiplier
        hM hM_meas hpos hm hspan (hu j hj)
    rw [hgrad, hmom]
    simp
  rw [Finset.sum_eq_zero hzero, mul_zero]

end NeuralClosureDefs

/-! ### 2. Invariant Range and Local Conservation Laws -/

section RangeAndConservation

variable {V : Type*} [MeasurableSpace V] {d N : ℕ}

/-- Every moment vector reconstructed from a Maxwell–Boltzmann exponential density on compact `M`
with continuous moment basis `m` lies in `mbRealizableSet μ M m`. -/
theorem momentVec_mbReconstructedDensity_mem_mbRealizableSet [TopologicalSpace V]
    [OpensMeasurableSpace V] {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    {m : V → MomentSpace N} (hm : ContinuousOn m M) (α : MomentSpace N) :
    momentVec μ M m (mbReconstructedDensity m α) ∈ mbRealizableSet μ M m := by
  rw [← gradient_mbDualPotential hM hM_meas hm α]
  exact gradient_mbDualPotential_mem_mbRealizableSet hM hM_meas hm α

/-- **Invariant range of the neural entropy closure**: for any closure `hθ`, the reconstructed
moment `neuralMoment μ M m hθ u` always belongs to `mbRealizableSet μ M m`. -/
theorem neuralMoment_mem_mbRealizableSet [TopologicalSpace V] [OpensMeasurableSpace V]
    {μ : Measure V} {M : Set V} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hθ : MomentSpace N → ℝ) (u : MomentSpace N) :
    neuralMoment μ M m hθ u ∈ mbRealizableSet μ M m :=
  momentVec_mbReconstructedDensity_mem_mbRealizableSet hM hM_meas hm (neuralMultiplier hθ u)

/-- **Invariant range for softplus ICNNs**: `neuralMoment μ M m (icnnEval net) u` always belongs
to `mbRealizableSet μ M m`. -/
theorem neuralMoment_icnn_mem_mbRealizableSet [TopologicalSpace V] [OpensMeasurableSpace V]
    {μ : Measure V} {M : Set V} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] {m : V → MomentSpace N} (hm : ContinuousOn m M)
    {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn (N + 1) 1 width) (u : MomentSpace N) :
    neuralMoment μ M m (icnnEval net) u ∈ mbRealizableSet μ M m :=
  neuralMoment_mem_mbRealizableSet hM hM_meas hm (icnnEval net) u

/-- Classical space-time solution of the neural-closed moment system:
$\partial_t u_i(t, x) + \sum_k \partial_{x_k} F_{\theta,k,i}(u(t, x)) =
\langle m_i Q(f_\theta(u(t, x))) \rangle$. -/
def IsNeuralMomentSol (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T : Set ℝ) (X M : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hθ : MomentSpace N → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → MomentSpace N) : Prop :=
  ∀ t ∈ T, ∀ x ∈ X, ∀ i : Fin (N + 1),
    DifferentiableAt ℝ (fun τ ↦ (u τ x).ofLp i) t ∧
    (∀ k : Fin d, DifferentiableAt ℝ (fun y ↦
      (neuralMomentFlux μ M m hθ k (u t y)).ofLp i) x) ∧
    deriv (fun τ ↦ (u τ x).ofLp i) t +
      ∑ k : Fin d, (gradient (fun y ↦
        (neuralMomentFlux μ M m hθ k (u t y)).ofLp i) x).ofLp k =
        (momentVec μ M m (Q (neuralReconstructedDensity m hθ (u t x)))).ofLp i

/-- Characterization equivalence unfolding `IsNeuralMomentSol`. -/
@[grind =]
theorem isNeuralMomentSol_iff (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T : Set ℝ) (X M : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → MomentSpace N)
    (Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hθ : MomentSpace N → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → MomentSpace N) :
    IsNeuralMomentSol μ T X M m Q hθ u ↔
      ∀ t ∈ T, ∀ x ∈ X, ∀ i : Fin (N + 1),
        DifferentiableAt ℝ (fun τ ↦ (u τ x).ofLp i) t ∧
        (∀ k : Fin d, DifferentiableAt ℝ (fun y ↦
          (neuralMomentFlux μ M m hθ k (u t y)).ofLp i) x) ∧
        deriv (fun τ ↦ (u τ x).ofLp i) t +
          ∑ k : Fin d, (gradient (fun y ↦
            (neuralMomentFlux μ M m hθ k (u t y)).ofLp i) x).ofLp k =
            (momentVec μ M m (Q (neuralReconstructedDensity m hθ (u t x)))).ofLp i :=
  Iff.rfl

/-- **Componentwise conservation of the neural moment closure**: if `m_i` is a collision
invariant of `Q`, then the `i`-th component equation is a local conservation law. -/
theorem neural_component_conservation {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : Set ℝ} {X M : Set (EuclideanSpace ℝ (Fin d))}
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N}
    {dom : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {hθ : MomentSpace N → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → MomentSpace N}
    (hu : IsNeuralMomentSol μ T X M m Q hθ u) {i : Fin (N + 1)}
    (hinv : IsCollisionInvariant μ M dom Q (fun v ↦ (m v).ofLp i))
    (hdom : ∀ t ∈ T, ∀ x ∈ X, neuralReconstructedDensity m hθ (u t x) ∈ dom)
    (hInt : ∀ t ∈ T, ∀ x ∈ X, IntegrableOn
      (fun v ↦ Q (neuralReconstructedDensity m hθ (u t x)) v • m v) M μ) :
    ∀ t ∈ T, ∀ x ∈ X,
      deriv (fun τ ↦ (u τ x).ofLp i) t +
        ∑ k : Fin d, (gradient (fun y ↦
          (neuralMomentFlux μ M m hθ k (u t y)).ofLp i) x).ofLp k = 0 := by
  intro t ht x hx
  rw [(hu t ht x hx i).2.2, momentVec_ofLp_eq (hInt t ht x hx) i]
  simpa only [velAvg_def] using hinv _ (hdom t ht x hx)

/-- **Full vector conservation of the neural moment closure** when every basis component `m_i`
is a collision invariant of `Q`. -/
theorem neural_vector_conservation {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : Set ℝ} {X M : Set (EuclideanSpace ℝ (Fin d))}
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N}
    {dom : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {hθ : MomentSpace N → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → MomentSpace N}
    (hu : IsNeuralMomentSol μ T X M m Q hθ u)
    (hinv : ∀ i : Fin (N + 1), IsCollisionInvariant μ M dom Q (fun v ↦ (m v).ofLp i))
    (hdom : ∀ t ∈ T, ∀ x ∈ X, neuralReconstructedDensity m hθ (u t x) ∈ dom)
    (hInt : ∀ t ∈ T, ∀ x ∈ X, IntegrableOn
      (fun v ↦ Q (neuralReconstructedDensity m hθ (u t x)) v • m v) M μ) :
    ∀ t ∈ T, ∀ x ∈ X, ∀ i : Fin (N + 1),
      deriv (fun τ ↦ (u τ x).ofLp i) t +
        ∑ k : Fin d, (gradient (fun y ↦
          (neuralMomentFlux μ M m hθ k (u t y)).ofLp i) x).ofLp k = 0 :=
  fun t ht x hx i ↦ neural_component_conservation hu (hinv i) hdom hInt t ht x hx

/-- Specialization of `neural_component_conservation` to softplus ICNNs `icnnEval net`. -/
theorem icnn_component_conservation {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : Set ℝ} {X M : Set (EuclideanSpace ℝ (Fin d))}
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N}
    {dom : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn (N + 1) 1 width)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → MomentSpace N}
    (hu : IsNeuralMomentSol μ T X M m Q (icnnEval net) u) {i : Fin (N + 1)}
    (hinv : IsCollisionInvariant μ M dom Q (fun v ↦ (m v).ofLp i))
    (hdom : ∀ t ∈ T, ∀ x ∈ X, neuralReconstructedDensity m (icnnEval net) (u t x) ∈ dom)
    (hInt : ∀ t ∈ T, ∀ x ∈ X, IntegrableOn
      (fun v ↦ Q (neuralReconstructedDensity m (icnnEval net) (u t x)) v • m v) M μ) :
    ∀ t ∈ T, ∀ x ∈ X,
      deriv (fun τ ↦ (u τ x).ofLp i) t +
        ∑ j : Fin d, (gradient (fun y ↦
          (neuralMomentFlux μ M m (icnnEval net) j (u t y)).ofLp i) x).ofLp j = 0 :=
  neural_component_conservation hu hinv hdom hInt

/-- Specialization of `neural_vector_conservation` to softplus ICNNs `icnnEval net`. -/
theorem icnn_vector_conservation {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : Set ℝ} {X M : Set (EuclideanSpace ℝ (Fin d))}
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N}
    {dom : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn (N + 1) 1 width)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → MomentSpace N}
    (hu : IsNeuralMomentSol μ T X M m Q (icnnEval net) u)
    (hinv : ∀ i : Fin (N + 1), IsCollisionInvariant μ M dom Q (fun v ↦ (m v).ofLp i))
    (hdom : ∀ t ∈ T, ∀ x ∈ X, neuralReconstructedDensity m (icnnEval net) (u t x) ∈ dom)
    (hInt : ∀ t ∈ T, ∀ x ∈ X, IntegrableOn
      (fun v ↦ Q (neuralReconstructedDensity m (icnnEval net) (u t x)) v • m v) M μ) :
    ∀ t ∈ T, ∀ x ∈ X, ∀ i : Fin (N + 1),
      deriv (fun τ ↦ (u τ x).ofLp i) t +
        ∑ j : Fin d, (gradient (fun y ↦
          (neuralMomentFlux μ M m (icnnEval net) j (u t y)).ofLp i) x).ofLp j = 0 :=
  neural_vector_conservation hu hinv hdom hInt

end RangeAndConservation

/-! ### 3. Legendre Entropy–Entropy-Flux Pair and Local Entropy Dissipation -/

section NeuralEntropyDissipation

variable {d N : ℕ}

/-- Pointwise Legendre relation between the neural entropy flux and neural moment flux, valid for
any surrogate `hθ` without requiring moment reconstruction consistency `u_θ = u`:
$j_{\theta,k}(u) = \langle \alpha_\theta(u), F_{\theta,k}(u) \rangle -
j_{*,k}(\alpha_\theta(u))$. -/
theorem neuralEntropyFlux_eq_legendre {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (hθ : MomentSpace N → ℝ) (k : Fin d) (u : MomentSpace N) :
    neuralEntropyFlux μ M m hθ k u =
      ⟪neuralMultiplier hθ u, neuralMomentFlux μ M m hθ k u⟫_ℝ -
        mbFluxPotential μ M m k (neuralMultiplier hθ u) := by
  have hfin : μ M ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
  set β := neuralMultiplier hθ u
  have hcont1 : ContinuousOn (fun v : EuclideanSpace ℝ (Fin d) ↦
      v.ofLp k * (⟪β, m v⟫_ℝ * mbReconstructedDensity m β v)) M :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn).mul
      ((continuousOn_const.inner hm).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm)))
  have hcont2 : ContinuousOn (fun v : EuclideanSpace ℝ (Fin d) ↦
      v.ofLp k * Real.exp ⟪β, m v⟫_ℝ) M :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm))
  have hInt1 := hcont1.integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
  have hInt2 := hcont2.integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
  have hInt_flux : IntegrableOn
      (fun v : EuclideanSpace ℝ (Fin d) ↦ mbReconstructedDensity m β v • (v.ofLp k • m v)) M μ :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm)).smul
      (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousOn).smul
        hm)).integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin
  have hpt : ∀ v, v.ofLp k * mbEntropy (mbReconstructedDensity m β v) =
      v.ofLp k * (⟪β, m v⟫_ℝ * mbReconstructedDensity m β v) -
        v.ofLp k * Real.exp ⟪β, m v⟫_ℝ := fun v ↦ by
    simp only [mbEntropy_def, mbReconstructedDensity_apply, Real.log_exp]
    ring
  rw [neuralEntropyFlux_apply, velAvg_def]
  have hcongr : (∫ v in M, v.ofLp k * mbEntropy (neuralReconstructedDensity m hθ u v) ∂μ) =
      ∫ v in M, (v.ofLp k * (⟪β, m v⟫_ℝ * mbReconstructedDensity m β v) -
        v.ofLp k * Real.exp ⟪β, m v⟫_ℝ) ∂μ :=
    setIntegral_congr_fun hM_meas fun v _ ↦ by
      rw [neuralReconstructedDensity_apply]
      exact hpt v
  rw [hcongr, integral_sub hInt1 hInt2]
  have hinn : ⟪β, neuralMomentFlux μ M m hθ k u⟫_ℝ =
      ∫ v in M, v.ofLp k * (⟪β, m v⟫_ℝ * mbReconstructedDensity m β v) ∂μ := by
    rw [neuralMomentFlux_apply, neuralReconstructedDensity_def]
    dsimp only
    rw [inner_momentVec hInt_flux β]
    refine setIntegral_congr_fun hM_meas fun v _ ↦ ?_
    simp only [inner_smul_right]
    ring
  rw [hinn, mbFluxPotential_apply]

/-- Relation `neuralMomentFlux = gradient (mbFluxPotential) ∘ neuralMultiplier`. -/
theorem neuralMomentFlux_eq_gradient_mbFluxPotential
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    (hθ : MomentSpace N → ℝ) (k : Fin d) (u : MomentSpace N) :
    neuralMomentFlux μ M m hθ k u =
      gradient (mbFluxPotential μ M m k) (neuralMultiplier hθ u) := by
  rw [neuralMomentFlux_apply, neuralReconstructedDensity_def]
  exact (hasGradientAt_mbFluxPotential hM hM_meas hm k (neuralMultiplier hθ u)).gradient.symm

/-- **Semi-discrete local entropy dissipation identity** for any `C²` neural entropy surrogate
`hθ`: along a classical solution of the neural moment system,
$\partial_t h_\theta(u) + \sum_k \partial_{x_k} j_{\theta,k}(u) =
\langle \alpha_\theta(u) \cdot m \, Q(f_\theta(u)) \rangle$. -/
theorem neural_local_entropy_dissipation {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    {T : Set ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {hθ : MomentSpace N → ℝ} (hhθ : ContDiff ℝ 2 hθ)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → MomentSpace N}
    (hu : IsNeuralMomentSol μ T X M m Q hθ u)
    (hu_t : ∀ t ∈ T, ∀ x ∈ X, DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hu_x : ∀ t ∈ T, ∀ x ∈ X, DifferentiableAt ℝ (fun y ↦ u t y) x)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (ht : t ∈ T) (hx : x ∈ X)
    (hIntQ : IntegrableOn
      (fun v ↦ Q (neuralReconstructedDensity m hθ (u t x)) v • m v) M μ) :
    deriv (fun τ ↦ hθ (u τ x)) t +
      ∑ k : Fin d, (gradient (fun y ↦ neuralEntropyFlux μ M m hθ k (u t y)) x).ofLp k =
        velAvg μ M (fun v ↦ ⟪neuralMultiplier hθ (u t x), m v⟫_ℝ *
          Q (neuralReconstructedDensity m hθ (u t x)) v) := by
  set α := neuralMultiplier hθ (u t x)
  have hdiff_hθ : Differentiable ℝ hθ := hhθ.differentiable (by norm_num)
  have hdiff_grad : Differentiable ℝ (neuralMultiplier hθ) := fun w ↦ by
    rw [neuralMultiplier_def]
    exact (hhθ.contDiffAt (x := w)).hasStrictFDerivAt_gradient.hasFDerivAt.differentiableAt
  have hdt_h : HasDerivAt (fun τ ↦ hθ (u τ x))
      ⟪α, deriv (fun τ ↦ u τ x) t⟫_ℝ t := by
    have hgh := (hdiff_hθ (u t x)).hasGradientAt.hasFDerivAt
    have hd_u := (hu_t t ht x hx).hasDerivAt
    have hcomp := hgh.comp_hasDerivAt t hd_u
    refine hcomp.congr_deriv ?_
    rw [toDual_apply_apply]; rfl
  have hdx_flux : ∀ k : Fin d,
      DifferentiableAt ℝ (fun y ↦ neuralMomentFlux μ M m hθ k (u t y)) x := by
    intro k
    have hcomp : (fun y ↦ neuralMomentFlux μ M m hθ k (u t y)) =
        (fun z ↦ gradient (mbFluxPotential μ M m k) z) ∘
          (fun y ↦ neuralMultiplier hθ (u t y)) :=
      funext fun y ↦ neuralMomentFlux_eq_gradient_mbFluxPotential hM hM_meas hm hθ k (u t y)
    rw [hcomp]
    have hd1 := hu_x t ht x hx
    have hd2 := hdiff_grad (u t x)
    have hgrad_f : DifferentiableAt ℝ (gradient (mbFluxPotential μ M m k)) α :=
      (((contDiff_mbFluxPotential hM hM_meas hm k).contDiffAt (x := α)).of_le
        (by norm_num)).hasStrictFDerivAt_gradient.hasFDerivAt.differentiableAt
    exact hgrad_f.comp x (hd2.comp x hd1)
  have hflux_comp : ∀ k : Fin d,
      HasFDerivAt (fun y ↦ neuralEntropyFlux μ M m hθ k (u t y))
        ((toDual ℝ (MomentSpace N) α).comp
          (fderiv ℝ (fun y ↦ neuralMomentFlux μ M m hθ k (u t y)) x)) x := by
    intro k
    have heq_fn : (fun y ↦ neuralEntropyFlux μ M m hθ k (u t y)) =
        fun y ↦ ⟪neuralMultiplier hθ (u t y), neuralMomentFlux μ M m hθ k (u t y)⟫_ℝ -
          mbFluxPotential μ M m k (neuralMultiplier hθ (u t y)) :=
      funext fun y ↦ neuralEntropyFlux_eq_legendre hM hM_meas hm hθ k (u t y)
    rw [heq_fn]
    have hdα : DifferentiableAt ℝ (fun y ↦ neuralMultiplier hθ (u t y)) x :=
      (hdiff_grad (u t x)).comp x (hu_x t ht x hx)
    have hinner := HasFDerivAt.inner (𝕜 := ℝ) hdα.hasFDerivAt (hdx_flux k).hasFDerivAt
    have hpot := ((hasGradientAt_mbFluxPotential (μ := μ) hM hM_meas hm k α).hasFDerivAt).comp x
      hdα.hasFDerivAt
    have hsub := hinner.sub hpot
    refine hsub.congr_fderiv ?_
    ext ξ
    have hgrad_pot : momentVec μ M (fun v ↦ v.ofLp k • m v) (mbReconstructedDensity m α) =
        neuralMomentFlux μ M m hθ k (u t x) := rfl
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
      toDual_apply_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, hgrad_pot]
    change (⟪α, fderiv ℝ (fun y ↦ neuralMomentFlux μ M m hθ k (u t y)) x ξ⟫_ℝ +
        ⟪fderiv ℝ (fun y ↦ neuralMultiplier hθ (u t y)) x ξ,
          neuralMomentFlux μ M m hθ k (u t x)⟫_ℝ) -
        ⟪neuralMomentFlux μ M m hθ k (u t x),
          fderiv ℝ (fun y ↦ neuralMultiplier hθ (u t y)) x ξ⟫_ℝ =
      ⟪α, fderiv ℝ (fun y ↦ neuralMomentFlux μ M m hθ k (u t y)) x ξ⟫_ℝ
    rw [real_inner_comm (fderiv ℝ (fun y ↦ neuralMultiplier hθ (u t y)) x ξ)
      (neuralMomentFlux μ M m hθ k (u t x))]
    linarith
  have hgrad_flux : ∀ k : Fin d,
      (gradient (fun y ↦ neuralEntropyFlux μ M m hθ k (u t y)) x).ofLp k =
        ⟪α, WithLp.toLp 2 (fun i : Fin (N + 1) ↦
          (gradient (fun y ↦ (neuralMomentFlux μ M m hθ k (u t y)).ofLp i) x).ofLp k)⟫_ℝ := by
    intro k
    have hev : (gradient (fun y ↦ neuralEntropyFlux μ M m hθ k (u t y)) x).ofLp k =
        fderiv ℝ (fun y ↦ neuralEntropyFlux μ M m hθ k (u t y)) x
          (EuclideanSpace.single k 1) := by
      have hid : ⟪gradient (fun y ↦ neuralEntropyFlux μ M m hθ k (u t y)) x,
          EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
          fderiv ℝ (fun y ↦ neuralEntropyFlux μ M m hθ k (u t y)) x
            (EuclideanSpace.single k 1) := by
        rw [← toDual_apply_apply, toDual_gradient]
      rw [EuclideanSpace.inner_single_right] at hid
      simpa using hid
    rw [hev, (hflux_comp k).fderiv]
    simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply]
    have hcoord : ∀ i : Fin (N + 1),
        (fderiv ℝ (fun y ↦ neuralMomentFlux μ M m hθ k (u t y)) x
          (EuclideanSpace.single k 1)).ofLp i =
          (gradient (fun y ↦ (neuralMomentFlux μ M m hθ k (u t y)).ofLp i) x).ofLp k := by
      intro i
      have hfd_i : HasFDerivAt (fun y ↦ (neuralMomentFlux μ M m hθ k (u t y)).ofLp i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            (fderiv ℝ (fun y ↦ neuralMomentFlux μ M m hθ k (u t y)) x)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (hdx_flux k).hasFDerivAt
      have hid : ⟪gradient (fun y ↦ (neuralMomentFlux μ M m hθ k (u t y)).ofLp i) x,
          EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
          fderiv ℝ (fun y ↦ (neuralMomentFlux μ M m hθ k (u t y)).ofLp i) x
            (EuclideanSpace.single k 1) := by
        rw [← toDual_apply_apply, toDual_gradient]
      rw [EuclideanSpace.inner_single_right, hfd_i.fderiv] at hid
      simpa using hid.symm
    have heq_vec : fderiv ℝ (fun y ↦ neuralMomentFlux μ M m hθ k (u t y)) x
        (EuclideanSpace.single k 1) =
        WithLp.toLp 2 (fun i : Fin (N + 1) ↦
          (gradient (fun y ↦ (neuralMomentFlux μ M m hθ k (u t y)).ofLp i) x).ofLp k) := by
      ext i; exact hcoord i
    rw [heq_vec]
  rw [hdt_h.deriv]
  simp_rw [hgrad_flux]
  rw [← inner_sum]
  have hsum_vec : deriv (fun τ ↦ u τ x) t +
      ∑ k : Fin d, WithLp.toLp 2 (fun i : Fin (N + 1) ↦
        (gradient (fun y ↦ (neuralMomentFlux μ M m hθ k (u t y)).ofLp i) x).ofLp k) =
      momentVec μ M m (Q (neuralReconstructedDensity m hθ (u t x))) := by
    ext i
    have hi_dt : (deriv (fun τ ↦ u τ x) t).ofLp i = deriv (fun τ ↦ (u τ x).ofLp i) t := by
      have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
        (hu_t t ht x hx).hasDerivAt).deriv
      simpa [Function.comp_def] using hfd.symm
    rw [WithLp.ofLp_add, Pi.add_apply, hi_dt, WithLp.ofLp_sum]
    simp only [Finset.sum_apply]
    exact (hu t ht x hx i).2.2
  rw [← inner_add_right, hsum_vec, velAvg_def, inner_momentVec hIntQ α]

/-- Specialization of `neural_local_entropy_dissipation` to a softplus ICNN `icnnEval net`. -/
theorem icnn_local_entropy_dissipation {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    {T : Set ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {Q : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn (N + 1) 1 width)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → MomentSpace N}
    (hu : IsNeuralMomentSol μ T X M m Q (icnnEval net) u)
    (hu_t : ∀ t ∈ T, ∀ x ∈ X, DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hu_x : ∀ t ∈ T, ∀ x ∈ X, DifferentiableAt ℝ (fun y ↦ u t y) x)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (ht : t ∈ T) (hx : x ∈ X)
    (hIntQ : IntegrableOn
      (fun v ↦ Q (neuralReconstructedDensity m (icnnEval net) (u t x)) v • m v) M μ) :
    deriv (fun τ ↦ icnnEval net (u τ x)) t +
      ∑ j : Fin d, (gradient (fun y ↦
        neuralEntropyFlux μ M m (icnnEval net) j (u t y)) x).ofLp j =
        velAvg μ M (fun v ↦ ⟪neuralMultiplier (icnnEval net) (u t x), m v⟫_ℝ *
          Q (neuralReconstructedDensity m (icnnEval net) (u t x)) v) :=
  neural_local_entropy_dissipation hM hM_meas hm ((contDiff_icnnEval net).of_le (by norm_num))
    hu hu_t hu_x ht hx hIntQ

/-- **Linear Boltzmann dissipation for the neural entropy closure**: for any surrogate `hθ` and
any continuous symmetric nonnegative kernel `B` on compact `M`,
$\langle \alpha_\theta(u) \cdot m \, Q_{\mathrm{lin}}(B)(f_\theta(u)) \rangle \le 0$. -/
theorem neural_linearBoltzmannOp_dissipation {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB_cont : ContinuousOn (fun p ↦ B p.1 p.2) (M ×ˢ M))
    (hB_sym : ∀ vStar v, B vStar v = B v vStar)
    (hB_nonneg : ∀ vStar ∈ M, ∀ v ∈ M, 0 ≤ B vStar v)
    (hθ : MomentSpace N → ℝ) (u : MomentSpace N) :
    velAvg μ M (fun v ↦ ⟪neuralMultiplier hθ u, m v⟫_ℝ *
      linearBoltzmannOp μ M B (neuralReconstructedDensity m hθ u) v) ≤ 0 :=
  mn_linearBoltzmannOp_dissipation hM hM_meas hm hB_cont hB_sym hB_nonneg
    (neuralMultiplier hθ u)

/-- Specialization of `neural_linearBoltzmannOp_dissipation` to a softplus ICNN `icnnEval net`. -/
theorem icnn_linearBoltzmannOp_dissipation {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB_cont : ContinuousOn (fun p ↦ B p.1 p.2) (M ×ˢ M))
    (hB_sym : ∀ vStar v, B vStar v = B v vStar)
    (hB_nonneg : ∀ vStar ∈ M, ∀ v ∈ M, 0 ≤ B vStar v)
    {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn (N + 1) 1 width) (u : MomentSpace N) :
    velAvg μ M (fun v ↦ ⟪neuralMultiplier (icnnEval net) u, m v⟫_ℝ *
      linearBoltzmannOp μ M B (neuralReconstructedDensity m (icnnEval net) u) v) ≤ 0 :=
  neural_linearBoltzmannOp_dissipation hM hM_meas hm hB_cont hB_sym hB_nonneg (icnnEval net) u

/-- **Complete semi-discrete local entropy dissipation inequality** for softplus ICNN closures
coupled to `linearBoltzmannOp`:
$\partial_t h_\theta(u) + \sum_k \partial_{x_k} j_{\theta,k}(u) \le 0$. -/
theorem icnn_local_entropy_dissipation_linearBoltzmannOp_nonpos
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB_cont : ContinuousOn (fun p ↦ B p.1 p.2) (M ×ˢ M))
    (hB_sym : ∀ vStar v, B vStar v = B v vStar)
    (hB_nonneg : ∀ vStar ∈ M, ∀ v ∈ M, 0 ≤ B vStar v)
    {T : Set ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn (N + 1) 1 width)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → MomentSpace N}
    (hu : IsNeuralMomentSol μ T X M m (linearBoltzmannOp μ M B) (icnnEval net) u)
    (hu_t : ∀ t ∈ T, ∀ x ∈ X, DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hu_x : ∀ t ∈ T, ∀ x ∈ X, DifferentiableAt ℝ (fun y ↦ u t y) x)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (ht : t ∈ T) (hx : x ∈ X) :
    deriv (fun τ ↦ icnnEval net (u τ x)) t +
      ∑ j : Fin d, (gradient (fun y ↦
        neuralEntropyFlux μ M m (icnnEval net) j (u t y)) x).ofLp j ≤ 0 := by
  have hfin_prod : (μ.prod μ) (M ×ˢ M) ≠ ⊤ := by
    rw [Measure.prod_prod]
    have hM_fin : μ M ≠ ⊤ := by
      simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
    exact ENNReal.mul_ne_top hM_fin hM_fin
  set f := neuralReconstructedDensity m (icnnEval net) (u t x)
  have hf_cont : ContinuousOn f M :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm)
  have hH_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (B p.2 p.1 * (f p.2 - f p.1)) • m p.1) (M ×ˢ M) := by
    have hB_swap : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B p.2 p.1) (M ×ˢ M) :=
      hB_cont.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
    exact (hB_swap.mul ((hf_cont.comp continuousOn_snd
      (fun _ hp ↦ hp.2 : ∀ p ∈ M ×ˢ M, p.2 ∈ M)).sub
      (hf_cont.comp continuousOn_fst (fun _ hp ↦ hp.1 : ∀ p ∈ M ×ˢ M, p.1 ∈ M)))).smul
      (hm.comp continuousOn_fst (fun _ hp ↦ hp.1 : ∀ p ∈ M ×ˢ M, p.1 ∈ M))
  have hH_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (B p.2 p.1 * (f p.2 - f p.1)) • m p.1) ((μ.restrict M).prod (μ.restrict M)) := by
    rw [Measure.prod_restrict]
    exact hH_cont.integrableOn_of_subset_isCompact (hM.prod hM) (hM_meas.prod hM_meas)
      Subset.rfl hfin_prod
  have hIntQ : IntegrableOn (fun v ↦ linearBoltzmannOp μ M B f v • m v) M μ := by
    refine (hH_int.integral_prod_left).congr (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [integral_smul_const, linearBoltzmannOp_apply]
  rw [icnn_local_entropy_dissipation hM hM_meas hm net hu hu_t hu_x ht hx hIntQ]
  exact icnn_linearBoltzmannOp_dissipation hM hM_meas hm hB_cont hB_sym hB_nonneg net (u t x)

end NeuralEntropyDissipation

/-! ### 4. Symmetric Hyperbolicity (Friedrichs Symmetrizability) and Neural H-Theorem -/

section HyperbolicityAndHTheorem

variable {d N : ℕ}

/-- Fréchet derivative of the `k`-th neural moment flux `neuralMomentFlux μ M m (icnnEval net) k`
at `u`: the composition `D² j_{*,k}(α_θ(u)) ∘ D² h_θ(u)`. -/
theorem hasFDerivAt_neuralMomentFlux_icnn {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    {l : ℕ} {width : Fin (l + 1) → ℕ}
    (net : Optimization.Ficnn (N + 1) 1 width) (k : Fin d) (u : MomentSpace N) :
    HasFDerivAt (neuralMomentFlux μ M m (icnnEval net) k)
      ((TauCeti.hessianOperator (mbFluxPotential μ M m k)
        (neuralMultiplier (icnnEval net) u)).comp
        (TauCeti.hessianOperator (icnnEval net) u)) u := by
  have heq : neuralMomentFlux μ M m (icnnEval net) k =
      (gradient (mbFluxPotential μ M m k)) ∘ (neuralMultiplier (icnnEval net)) :=
    funext fun w ↦ neuralMomentFlux_eq_gradient_mbFluxPotential hM hM_meas hm (icnnEval net) k w
  rw [heq]
  have h1 : HasFDerivAt (gradient (mbFluxPotential μ M m k))
      (TauCeti.hessianOperator (mbFluxPotential μ M m k)
        (neuralMultiplier (icnnEval net) u))
      (neuralMultiplier (icnnEval net) u) :=
    (((contDiff_mbFluxPotential hM hM_meas hm k).contDiffAt.of_le
      (by norm_num)).hasStrictFDerivAt_gradient).hasFDerivAt
  have h2 : HasFDerivAt (neuralMultiplier (icnnEval net))
      (TauCeti.hessianOperator (icnnEval net) u) u := by
    rw [neuralMultiplier_def]
    exact (((contDiff_icnnEval net).contDiffAt.of_le
      (by norm_num)).hasStrictFDerivAt_gradient).hasFDerivAt
  exact h1.comp u h2

/-- Standard-basis Jacobian matrix of `neuralMomentFlux μ M m (icnnEval net) k` at `u` equals
`hessianMatrix b (mbFluxPotential μ M m k) (α_θ(u)) * hessianMatrix b (icnnEval net) u`. -/
theorem toMatrix_fderiv_neuralMomentFlux_icnn {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    {l : ℕ} {width : Fin (l + 1) → ℕ}
    (net : Optimization.Ficnn (N + 1) 1 width) (k : Fin d) (u : MomentSpace N) :
    let b := EuclideanSpace.basisFun (Fin (N + 1)) ℝ
    LinearMap.toMatrix b.toBasis b.toBasis
        (fderiv ℝ (neuralMomentFlux μ M m (icnnEval net) k) u).toLinearMap =
      TauCeti.hessianMatrix b (mbFluxPotential μ M m k) (neuralMultiplier (icnnEval net) u) *
        TauCeti.hessianMatrix b (icnnEval net) u := by
  intro b
  rw [(hasFDerivAt_neuralMomentFlux_icnn hM hM_meas hm net k u).fderiv,
    TauCeti.hessianMatrix_def, TauCeti.hessianMatrix_def,
    ← LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis]
  rfl

/-- Fréchet derivative of any directional flux combination
`u ↦ ∑ k : Fin d, c k • neuralMomentFlux μ M m (icnnEval net) k u`. -/
theorem hasFDerivAt_sum_smul_neuralMomentFlux_icnn {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    {l : ℕ} {width : Fin (l + 1) → ℕ}
    (net : Optimization.Ficnn (N + 1) 1 width) (c : Fin d → ℝ) (u : MomentSpace N) :
    HasFDerivAt (fun w ↦ ∑ k : Fin d, c k • neuralMomentFlux μ M m (icnnEval net) k w)
      (∑ k : Fin d, c k •
        ((TauCeti.hessianOperator (mbFluxPotential μ M m k)
          (neuralMultiplier (icnnEval net) u)).comp
          (TauCeti.hessianOperator (icnnEval net) u))) u :=
  HasFDerivAt.fun_sum fun k _ ↦
    (hasFDerivAt_neuralMomentFlux_icnn hM hM_meas hm net k u).const_smul (c k)

/-- Standard-basis Jacobian matrix of the directional flux combination
`u ↦ ∑ k : Fin d, c k • neuralMomentFlux μ M m (icnnEval net) k u` at `u` factors as
`(∑ k, c k • J_k(α_θ(u))) * H_θ(u)`. -/
theorem toMatrix_fderiv_sum_smul_neuralMomentFlux_icnn
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    {l : ℕ} {width : Fin (l + 1) → ℕ}
    (net : Optimization.Ficnn (N + 1) 1 width) (c : Fin d → ℝ) (u : MomentSpace N) :
    let b := EuclideanSpace.basisFun (Fin (N + 1)) ℝ
    LinearMap.toMatrix b.toBasis b.toBasis
        (fderiv ℝ (fun w ↦ ∑ k : Fin d, c k • neuralMomentFlux μ M m (icnnEval net) k w)
          u).toLinearMap =
      (∑ k : Fin d, c k •
        TauCeti.hessianMatrix b (mbFluxPotential μ M m k)
          (neuralMultiplier (icnnEval net) u)) *
        TauCeti.hessianMatrix b (icnnEval net) u := by
  intro b
  rw [(hasFDerivAt_sum_smul_neuralMomentFlux_icnn hM hM_meas hm net c u).fderiv,
    Finset.sum_mul]
  have hlin : (∑ k : Fin d, c k •
      ((TauCeti.hessianOperator (mbFluxPotential μ M m k)
        (neuralMultiplier (icnnEval net) u)).comp
        (TauCeti.hessianOperator (icnnEval net) u))).toLinearMap =
      ∑ k : Fin d, c k •
        ((TauCeti.hessianOperator (mbFluxPotential μ M m k)
          (neuralMultiplier (icnnEval net) u)).toLinearMap.comp
          (TauCeti.hessianOperator (icnnEval net) u).toLinearMap) := by
    ext v; simp
  rw [hlin, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
    TauCeti.hessianMatrix_def, TauCeti.hessianMatrix_def, Matrix.smul_mul]

/-- **Symmetric hyperbolicity (Friedrichs symmetrizability) of strictly convex softplus ICNN
closures**: for any `IsStrictlyConvexIcnn net` and any directional vector `c : Fin d → ℝ`, the
flux Jacobian matrix `A(u; c) = D_u (∑ k, c_k F_{θ,k}(u))` at every `u : MomentSpace N` is
similar over `ℝ` to a real diagonal matrix, and every complex spectrum element or eigenvector of
`A(u; c)` has imaginary part `0`. -/
theorem neuralMomentFlux_hyperbolic_icnn {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)]
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    {l : ℕ} {width : Fin (l + 1) → ℕ}
    {net : Optimization.Ficnn (N + 1) 1 width} (hnet : IsStrictlyConvexIcnn net)
    (c : Fin d → ℝ) (u : MomentSpace N) :
    let b := EuclideanSpace.basisFun (Fin (N + 1)) ℝ
    let A := LinearMap.toMatrix b.toBasis b.toBasis
      (fderiv ℝ (fun w ↦ ∑ k : Fin d, c k • neuralMomentFlux μ M m (icnnEval net) k w)
        u).toLinearMap
    (∃ (P : (Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)ˣ) (eig : Fin (N + 1) → ℝ),
      (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)⁻¹ * A * P = Matrix.diagonal eig) ∧
    (∀ μ₀ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ₀.im = 0) ∧
    (∀ (μ₀ : ℂ) (v : Fin (N + 1) → ℂ), v ≠ 0 →
      (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ₀ • v → μ₀.im = 0) := by
  intro b A
  let α := neuralMultiplier (icnnEval net) u
  let J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    ∑ k : Fin d, c k • TauCeti.hessianMatrix b (mbFluxPotential μ M m k) α
  let H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := TauCeti.hessianMatrix b (icnnEval net) u
  have hA_eq : A = J * H := toMatrix_fderiv_sum_smul_neuralMomentFlux_icnn hM hM_meas hm net c u
  have hJ_symm : J.IsSymm := by
    ext i j
    simp only [J, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsym_k := isSymm_hessianMatrix_mbFluxPotential_std (μ := μ) hM hM_meas hm k α
    have hij := congrArg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ ↦ M j i) hsym_k.eq
    rw [Matrix.transpose_apply] at hij
    rw [hij]
  have hH_pd : H.PosDef := posDef_hessianMatrix_icnnEval hnet u
  rw [hA_eq]
  refine ⟨(icnnHessian_friedrichs_diagonalizable hnet hJ_symm u).1, ?_, ?_⟩
  · intro μ₀ hμ₀
    exact im_eq_zero_of_mem_spectrum_complex_mul hJ_symm hH_pd hμ₀
  · intro μ₀ v hv heig
    exact icnnHessian_im_eq_zero_of_eigenvector hnet hJ_symm u hv heig

/-- **Neural H-theorem**: for `linearBoltzmannOp` with strictly positive continuous symmetric
kernel `B` on compact `M` where `μ` charges nonempty relative open sets, neural entropy dissipation
vanishes iff the collision integral vanishes on `M`, iff `f_θ(u)` is a positive constant on `M`. -/
theorem neural_hTheorem {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    (hM_ne : M.Nonempty) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB_cont : ContinuousOn (fun p ↦ B p.1 p.2) (M ×ˢ M))
    (hB_sym : ∀ vStar v, B vStar v = B v vStar)
    (hB_pos : ∀ vStar ∈ M, ∀ v ∈ M, 0 < B vStar v)
    (hθ : MomentSpace N → ℝ) (u : MomentSpace N) :
    (velAvg μ M (fun v ↦ ⟪neuralMultiplier hθ u, m v⟫_ℝ *
      linearBoltzmannOp μ M B (neuralReconstructedDensity m hθ u) v) = 0 ↔
      ∀ v ∈ M, linearBoltzmannOp μ M B (neuralReconstructedDensity m hθ u) v = 0) ∧
    ((∀ v ∈ M, linearBoltzmannOp μ M B (neuralReconstructedDensity m hθ u) v = 0) ↔
      ∃ c ∈ Set.Ioi (0 : ℝ), ∀ v ∈ M, neuralReconstructedDensity m hθ u v = c) :=
  mn_hTheorem hM hM_meas hM_ne hpos hm hB_cont hB_sym hB_pos (neuralMultiplier hθ u)

/-- Specialization of `neural_hTheorem` to a softplus ICNN `icnnEval net`. -/
theorem icnn_hTheorem {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    (hM_ne : M.Nonempty) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : EuclideanSpace ℝ (Fin d) → MomentSpace N} (hm : ContinuousOn m M)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB_cont : ContinuousOn (fun p ↦ B p.1 p.2) (M ×ˢ M))
    (hB_sym : ∀ vStar v, B vStar v = B v vStar)
    (hB_pos : ∀ vStar ∈ M, ∀ v ∈ M, 0 < B vStar v)
    {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn (N + 1) 1 width) (u : MomentSpace N) :
    (velAvg μ M (fun v ↦ ⟪neuralMultiplier (icnnEval net) u, m v⟫_ℝ *
      linearBoltzmannOp μ M B (neuralReconstructedDensity m (icnnEval net) u) v) = 0 ↔
      ∀ v ∈ M,
        linearBoltzmannOp μ M B (neuralReconstructedDensity m (icnnEval net) u) v = 0) ∧
    ((∀ v ∈ M,
        linearBoltzmannOp μ M B (neuralReconstructedDensity m (icnnEval net) u) v = 0) ↔
      ∃ c ∈ Set.Ioi (0 : ℝ),
        ∀ v ∈ M, neuralReconstructedDensity m (icnnEval net) u v = c) :=
  neural_hTheorem hM hM_meas hM_ne hpos hm hB_cont hB_sym hB_pos (icnnEval net) u

/-- Concrete 1D $M_1$ witness: the full-moment `10 × 7` convex-block ICNN architecture
`m1OneDimFullArch` on `[-1, 1]` with monomial basis satisfies invariant range, nonpositive linear
Boltzmann dissipation, and symmetric hyperbolicity everywhere on `MomentSpace 1`. -/
theorem m1OneDimFullArch_hyperbolic_witness (u : MomentSpace 1) :
    let M : Set (EuclideanSpace ℝ (Fin 1)) :=
      {v : EuclideanSpace ℝ (Fin 1) | v.ofLp 0 ∈ Set.Icc (-1 : ℝ) 1}
    let m : EuclideanSpace ℝ (Fin 1) → MomentSpace 1 := fun v ↦ monomialBasis 1 (v.ofLp 0)
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let A := LinearMap.toMatrix b.toBasis b.toBasis
      (fderiv ℝ (fun w ↦ neuralMomentFlux (volume : Measure (EuclideanSpace ℝ (Fin 1))) M m
        (icnnEval m1OneDimFullArch) 0 w) u).toLinearMap
    neuralMoment (volume : Measure (EuclideanSpace ℝ (Fin 1))) M m
        (icnnEval m1OneDimFullArch) u ∈
      mbRealizableSet (volume : Measure (EuclideanSpace ℝ (Fin 1))) M m ∧
    (∃ (P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (eig : Fin 2 → ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * A * P = Matrix.diagonal eig) := by
  dsimp only
  set M : Set (EuclideanSpace ℝ (Fin 1)) :=
    {v : EuclideanSpace ℝ (Fin 1) | v.ofLp 0 ∈ Set.Icc (-1 : ℝ) 1}
  set m : EuclideanSpace ℝ (Fin 1) → MomentSpace 1 := fun v ↦ monomialBasis 1 (v.ofLp 0)
  let g : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun r ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ r)
  have hg_cont : Continuous g :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)
  have hM_comp : IsCompact M := by
    have himg : M = g '' Set.Icc (-1 : ℝ) 1 := by
      ext v
      simp only [M, mem_ofPred_eq, mem_image]
      refine ⟨fun hv ↦ ⟨v.ofLp 0, hv, ?_⟩, ?_⟩
      · ext i; fin_cases i; rfl
      · rintro ⟨r, hr, rfl⟩; exact hr
    rw [himg]
    exact isCompact_Icc.image hg_cont
  have hM_meas : MeasurableSet M := hM_comp.measurableSet
  have hfin : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict M) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact hM_comp.measure_lt_top⟩
  have hm_cont : ContinuousOn m M := by
    have hm_eq : m = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
        fun v (i : Fin 2) ↦ (v.ofLp 0) ^ (i : ℕ) := by
      ext v i; rfl
    rw [hm_eq]
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.pow
        (i : ℕ))).continuousOn
  refine ⟨neuralMoment_icnn_mem_mbRealizableSet hM_comp hM_meas hm_cont m1OneDimFullArch u, ?_⟩
  have hhyp := neuralMomentFlux_hyperbolic_icnn (μ := volume) hM_comp hM_meas hm_cont
    m1OneDimFullArch_isStrictlyConvex (fun _ ↦ 1) u
  have hfun : (fun w ↦ ∑ k : Fin 1, (1 : ℝ) • neuralMomentFlux
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) M m (icnnEval m1OneDimFullArch) k w) =
      fun w ↦ neuralMomentFlux (volume : Measure (EuclideanSpace ℝ (Fin 1))) M m
        (icnnEval m1OneDimFullArch) 0 w := by
    ext w i; simp
  have h1 := hhyp.1
  rw [hfun] at h1
  exact h1

end HyperbolicityAndHTheorem

end Papers.arxiv_2106_09445

end
