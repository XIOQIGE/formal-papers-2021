module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2104_00539.AcyclicAdequate
public import Papers.arxiv_2104_00539.AcyclicBackprop
public import Papers.arxiv_2104_00539.AugmentedObjective
public import Papers.arxiv_2104_00539.FeedForwardAdequate
public import Papers.arxiv_2104_00539.FeedForwardBackprop

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Almost-Sure Convergence of the Augmented Back-Propagation Algorithm

Formalization of the repaired augmented back-propagation convergence propositions for `l`-hidden
layer feed-forward neural networks (``) and finite acyclic neural networks
(``), together with concrete non-degenerate stochastic joint-satisfiability
witnesses on an infinite product probability space with a non-Dirac input distribution, from
Sections 2.3 and 3.3 of Hao Wu, *A Stochastic Gradient Descent Theorem and the Back-Propagation
Algorithm* (`main.tex`, lines 498–546 and 735–783,
`arXiv:2104.00539v1`).

## Main declarations

- `Papers.arxiv_2104_00539.FeedForwardNetwork.augBackprop_convergence`: repaired
  `` proving almost-sure convergence of `meanError + α`, `∇ meanError + ∇ α → 0`,
  and stationarity of all cluster points along `net.augBackpropIter`.
- `Papers.arxiv_2104_00539.AcyclicNetwork.augBackprop_convergence`: repaired
  `` proving the exact counterpart along `net.augBackpropIter` for any finite
  acyclic neural network `AcyclicNetwork`.
- `Papers.arxiv_2104_00539.isTwoSidedC2Bounded_sin`,
  `Papers.arxiv_2104_00539.FeedForwardNetwork.constAct_sin_isTwoSidedC2Bounded`,
  `Papers.arxiv_2104_00539.AcyclicNetwork.ofChain_sin_isTwoSidedC2Bounded`.
- `Papers.arxiv_2104_00539.FeedForwardNetwork.exists_augBackprop_convergence_witness`,
  `Papers.arxiv_2104_00539.AcyclicNetwork.exists_augBackprop_convergence_witness`: concrete
  non-degenerate stochastic joint-satisfiability witnesses for both convergence propositions.

## Source correspondence

- `` (`main.tex`, L498–546):
  `FeedForwardNetwork.augBackprop_convergence`,
  `FeedForwardNetwork.exists_augBackprop_convergence_witness`.
- `` (`main.tex`, L735–783):
  `AcyclicNetwork.augBackprop_convergence`,
  `AcyclicNetwork.exists_augBackprop_convergence_witness`.

## Formalization notes

See `Papers/arxiv_2104_00539/README.md` (`## Formalization Notes`) for the finite input-ball
radius `ρ : ℝ` (`μ (Metric.ball 0 ρ) = 1`) in place of `0 < ρ ≤ ∞`; Condition 1 is generalized to
`ContDiff ℝ 2` on hidden activations (every one-sided or two-sided `C^2`-bounded activation is
`C^2`, with corollaries `augBackprop_convergence_of_isTwoSidedC2Bounded` provided explicitly), and
Condition 4 uses the literal open target ball `IsErrorC2BoundedOn E G` together with `0 < G` and
joint continuity `Continuous (Function.uncurry E)` (strictly weakening the standing
differentiability assumption at `main.tex:335, 606`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Metric Set Topology
open scoped NNReal ENNReal MeasureTheory InnerProductSpace Gradient

namespace Papers.arxiv_2104_00539

/-! ### Repaired Proposition 2.4: Feed-forward augmented back-propagation convergence -/

namespace FeedForwardNetwork

/-- Repaired `` (`main.tex`, L498–546): on any finite open input ball
`Metric.ball 0 ρ` (`ρ : ℝ`), under `C^2` hidden activations (generalizing Condition 1), i.i.d.
inputs with law `μ` supported on `Metric.ball 0 ρ`, bounded measurable target `g`
(`‖g(x')‖ ≤ G` with `0 < G`), jointly continuous error `E` (`Continuous (Function.uncurry E)`,
strictly weakening the standing differentiability assumption at `main.tex:335, 606`) satisfying
`IsErrorC2BoundedOn E G`, ball-restricted adequate augmentation `α`
(`IsAdequateAugmentationOn E net.eval g α ρ`) and open-ball radial coercivity `hcoer`,
Robbins–Monro step sizes `η`, and gradient-bound parameter `φ ≥ sgdGradSup`, the augmented
back-propagation sequence `net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀` satisfies almost
surely:
1. `meanError μ ρ E net.eval g (Λ_k) + α (Λ_k)` converges to a finite limit;
2. `gradient (meanError μ ρ E net.eval g) (Λ_k) + gradient α (Λ_k)` converges to `0`;
3. every cluster point of `{Λ_k}` is a stationary point of `meanError μ ρ E net.eval g + α`.
Note that `0 < ρ` holds automatically from `hμ : μ (Metric.ball 0 ρ) = 1` via
`pos_of_measure_ball_eq_one`. -/
theorem augBackprop_convergence {Ω : Type*} [MeasurableSpace Ω]
    {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
    {ρ G R₀ φ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.ball 0 ρ) = 1)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin (w (Fin.last (l + 1))))}
    (hx_meas : ∀ k, Measurable (x k)) (hx_mem : ∀ k ω, x k ω ∈ Metric.ball 0 ρ)
    (hx_indep : iIndepFun x P) (hx_map : ∀ k, Measure.map (x k) P = μ)
    (hnet : ∀ i j, ContDiff ℝ 2 (net.act i j))
    {g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0))}
    (hg_meas : AEStronglyMeasurable g μ) (hG : 0 < G)
    (hg_bdd : ∀ x' ∈ Metric.ball 0 ρ, ‖g x'‖ ≤ G)
    {E : EuclideanSpace ℝ (Fin (w 0)) → EuclideanSpace ℝ (Fin (w 0)) → ℝ}
    (hE : Continuous (Function.uncurry E)) (hE_bd : IsErrorC2BoundedOn E G)
    {α : EuclideanSpace ℝ (Fin (weightCount w)) → ℝ}
    (hα : IsAdequateAugmentationOn E net.eval g α ρ) (hR₀ : 0 < R₀)
    (hcoer : ∀ x' ∈ Metric.ball 0 ρ, ∀ Λ, R₀ ≤ ‖Λ‖ →
      0 ≤ ⟪Λ, gradient (fun w' ↦ E (net.eval x' w') (g x') + α w') Λ⟫_ℝ)
    {η : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_ns : ¬ Summable η) (hη_sq : Summable (fun k ↦ η k ^ 2))
    {Λ₀ : EuclideanSpace ℝ (Fin (weightCount w))} (hφ_pos : 0 < φ)
    (hφ_ge : sgdGradSup (fun Λ x' ↦ E (net.eval x' Λ) (g x') + α Λ)
      (sgdRadius Λ₀ η R₀) (ENNReal.ofReal ρ) ≤ φ) :
    (∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun k ↦ meanError μ ρ E net.eval g
        (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) +
        α (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k)) atTop (𝓝 L)) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun k ↦ gradient (meanError μ ρ E net.eval g)
        (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) +
        gradient α (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∀ ΛStar : EuclideanSpace ℝ (Fin (weightCount w)),
      MapClusterPt ΛStar atTop
        (fun k ↦ net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) →
        gradient (fun w' ↦ meanError μ ρ E net.eval g w' + α w') ΛStar = 0) := by
  have hact_diff : ∀ i j, Differentiable ℝ (net.act i j) :=
    fun i j ↦ (hnet i j).differentiable (by decide)
  have hF : ContDiff ℝ 2 (Function.uncurry net.eval) := net.contDiff_eval hnet
  have hα_diff : Differentiable ℝ α := ((isAdequateAugmentationOn_iff E net.eval g α ρ).mp hα).1
  have hiter_eq : ∀ ω k, net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k =
      sgdIter (fun Λ' x' ↦ E (net.eval x' Λ') (g x') + α Λ') η φ (fun j ↦ x j ω) Λ₀ k := by
    intro ω k
    refine net.augBackpropIter_eq_sgdIter hact_diff hα_diff η φ (fun j ↦ x j ω) Λ₀ (fun j ↦ ?_) k
    exact (contDiff_one_error_slice_of_isErrorC2BoundedOn hE hG hE_bd
      (mem_closedBall_zero_iff.mpr (hg_bdd _ (hx_mem j ω)))).differentiable one_ne_zero _
  obtain ⟨h1, h2, h3⟩ := augObjective_convergence hμ hF hx_meas hx_mem hx_indep hx_map
    hg_meas hG hg_bdd hE hE_bd hα hR₀ hcoer hη_pos hη_ns hη_sq hφ_pos hφ_ge
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1] with ω ⟨L, hL⟩
    exact ⟨L, hL.congr fun k ↦ by rw [← hiter_eq ω k]⟩
  · filter_upwards [h2] with ω hω
    exact hω.congr fun k ↦ by rw [← hiter_eq ω k]
  · filter_upwards [h3] with ω hω ΛStar hΛStar
    rw [funext (hiter_eq ω)] at hΛStar
    exact hω ΛStar hΛStar

/-- Specialization of `FeedForwardNetwork.augBackprop_convergence` under two-sided uniform
`C^2`-boundedness `net.IsTwoSidedC2Bounded` (`` Condition 1, L501). -/
theorem augBackprop_convergence_of_isTwoSidedC2Bounded {Ω : Type*} [MeasurableSpace Ω]
    {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
    {ρ G R₀ φ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.ball 0 ρ) = 1)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin (w (Fin.last (l + 1))))}
    (hx_meas : ∀ k, Measurable (x k)) (hx_mem : ∀ k ω, x k ω ∈ Metric.ball 0 ρ)
    (hx_indep : iIndepFun x P) (hx_map : ∀ k, Measure.map (x k) P = μ)
    (hnet : net.IsTwoSidedC2Bounded)
    {g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0))}
    (hg_meas : AEStronglyMeasurable g μ) (hG : 0 < G)
    (hg_bdd : ∀ x' ∈ Metric.ball 0 ρ, ‖g x'‖ ≤ G)
    {E : EuclideanSpace ℝ (Fin (w 0)) → EuclideanSpace ℝ (Fin (w 0)) → ℝ}
    (hE : Continuous (Function.uncurry E)) (hE_bd : IsErrorC2BoundedOn E G)
    {α : EuclideanSpace ℝ (Fin (weightCount w)) → ℝ}
    (hα : IsAdequateAugmentationOn E net.eval g α ρ) (hR₀ : 0 < R₀)
    (hcoer : ∀ x' ∈ Metric.ball 0 ρ, ∀ Λ, R₀ ≤ ‖Λ‖ →
      0 ≤ ⟪Λ, gradient (fun w' ↦ E (net.eval x' w') (g x') + α w') Λ⟫_ℝ)
    {η : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_ns : ¬ Summable η) (hη_sq : Summable (fun k ↦ η k ^ 2))
    {Λ₀ : EuclideanSpace ℝ (Fin (weightCount w))} (hφ_pos : 0 < φ)
    (hφ_ge : sgdGradSup (fun Λ x' ↦ E (net.eval x' Λ) (g x') + α Λ)
      (sgdRadius Λ₀ η R₀) (ENNReal.ofReal ρ) ≤ φ) :
    (∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun k ↦ meanError μ ρ E net.eval g
        (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) +
        α (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k)) atTop (𝓝 L)) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun k ↦ gradient (meanError μ ρ E net.eval g)
        (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) +
        gradient α (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∀ ΛStar : EuclideanSpace ℝ (Fin (weightCount w)),
      MapClusterPt ΛStar atTop
        (fun k ↦ net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) →
        gradient (fun w' ↦ meanError μ ρ E net.eval g w' + α w') ΛStar = 0) :=
  net.augBackprop_convergence hμ hx_meas hx_mem hx_indep hx_map
    ((net.isTwoSidedC2Bounded_iff).mp hnet).1 hg_meas hG hg_bdd hE hE_bd
    hα hR₀ hcoer hη_pos hη_ns hη_sq hφ_pos hφ_ge

end FeedForwardNetwork

/-! ### Repaired Proposition 3.5: Acyclic augmented back-propagation convergence -/

namespace AcyclicNetwork

/-- Repaired `` (`main.tex`, L735–783): on any finite open input ball
`Metric.ball 0 ρ` (`ρ : ℝ`), under `C^2` hidden-vertex activations (generalizing Condition 1),
i.i.d. inputs with law `μ` supported on `Metric.ball 0 ρ`, bounded measurable target `g`
(`‖g(x')‖ ≤ G` with `0 < G`), jointly continuous error `E` (`Continuous (Function.uncurry E)`,
strictly weakening the standing differentiability assumption at `main.tex:335, 606`) satisfying
`IsErrorC2BoundedOn E G`, ball-restricted adequate augmentation `α`
(`IsAdequateAugmentationOn E net.eval g α ρ`) and open-ball radial coercivity `hcoer`,
Robbins–Monro step sizes `η`, and gradient-bound parameter `φ ≥ sgdGradSup`, the augmented
back-propagation sequence `net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀` on a finite
acyclic neural network satisfies almost surely:
1. `meanError μ ρ E net.eval g (Λ_k) + α (Λ_k)` converges to a finite limit;
2. `gradient (meanError μ ρ E net.eval g) (Λ_k) + gradient α (Λ_k)` converges to `0`;
3. every cluster point of `{Λ_k}` is a stationary point of `meanError μ ρ E net.eval g + α`.
Note that `0 < ρ` holds automatically from `hμ : μ (Metric.ball 0 ρ) = 1` via
`pos_of_measure_ball_eq_one`. -/
theorem augBackprop_convergence {Ω : Type*} [MeasurableSpace Ω]
    {V : Type*} [Fintype V] [DecidableEq V] {nIn nOut edgeCount : ℕ}
    (net : AcyclicNetwork V nIn nOut edgeCount)
    {ρ G R₀ φ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin nIn))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.ball 0 ρ) = 1)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin nIn)}
    (hx_meas : ∀ k, Measurable (x k)) (hx_mem : ∀ k ω, x k ω ∈ Metric.ball 0 ρ)
    (hx_indep : iIndepFun x P) (hx_map : ∀ k, Measure.map (x k) P = μ)
    (hnet : ∀ v ∈ net.hiddenVertices, ContDiff ℝ 2 (net.act v))
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    (hg_meas : AEStronglyMeasurable g μ) (hG : 0 < G)
    (hg_bdd : ∀ x' ∈ Metric.ball 0 ρ, ‖g x'‖ ≤ G)
    {E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ}
    (hE : Continuous (Function.uncurry E)) (hE_bd : IsErrorC2BoundedOn E G)
    {α : EuclideanSpace ℝ (Fin edgeCount) → ℝ}
    (hα : IsAdequateAugmentationOn E net.eval g α ρ) (hR₀ : 0 < R₀)
    (hcoer : ∀ x' ∈ Metric.ball 0 ρ, ∀ Λ, R₀ ≤ ‖Λ‖ →
      0 ≤ ⟪Λ, gradient (fun w' ↦ E (net.eval x' w') (g x') + α w') Λ⟫_ℝ)
    {η : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_ns : ¬ Summable η) (hη_sq : Summable (fun k ↦ η k ^ 2))
    {Λ₀ : EuclideanSpace ℝ (Fin edgeCount)} (hφ_pos : 0 < φ)
    (hφ_ge : sgdGradSup (fun Λ x' ↦ E (net.eval x' Λ) (g x') + α Λ)
      (sgdRadius Λ₀ η R₀) (ENNReal.ofReal ρ) ≤ φ) :
    (∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun k ↦ meanError μ ρ E net.eval g
        (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) +
        α (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k)) atTop (𝓝 L)) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun k ↦ gradient (meanError μ ρ E net.eval g)
        (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) +
        gradient α (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∀ ΛStar : EuclideanSpace ℝ (Fin edgeCount),
      MapClusterPt ΛStar atTop
        (fun k ↦ net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) →
        gradient (fun w' ↦ meanError μ ρ E net.eval g w' + α w') ΛStar = 0) := by
  have hact_diff : ∀ v ∈ net.hiddenVertices, Differentiable ℝ (net.act v) :=
    fun v hv ↦ (hnet v hv).differentiable (by decide)
  have hF : ContDiff ℝ 2 (Function.uncurry net.eval) := net.contDiff_eval hnet
  have hα_diff : Differentiable ℝ α := ((isAdequateAugmentationOn_iff E net.eval g α ρ).mp hα).1
  have hiter_eq : ∀ ω k, net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k =
      sgdIter (fun Λ' x' ↦ E (net.eval x' Λ') (g x') + α Λ') η φ (fun j ↦ x j ω) Λ₀ k := by
    intro ω k
    refine net.augBackpropIter_eq_sgdIter η φ (fun j ↦ x j ω) Λ₀ hact_diff (fun j _ ↦ ?_) hα_diff k
    exact (contDiff_one_error_slice_of_isErrorC2BoundedOn hE hG hE_bd
      (mem_closedBall_zero_iff.mpr (hg_bdd _ (hx_mem j ω)))).differentiable one_ne_zero _
  obtain ⟨h1, h2, h3⟩ := augObjective_convergence hμ hF hx_meas hx_mem hx_indep hx_map
    hg_meas hG hg_bdd hE hE_bd hα hR₀ hcoer hη_pos hη_ns hη_sq hφ_pos hφ_ge
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1] with ω ⟨L, hL⟩
    exact ⟨L, hL.congr fun k ↦ by rw [← hiter_eq ω k]⟩
  · filter_upwards [h2] with ω hω
    exact hω.congr fun k ↦ by rw [← hiter_eq ω k]
  · filter_upwards [h3] with ω hω ΛStar hΛStar
    rw [funext (hiter_eq ω)] at hΛStar
    exact hω ΛStar hΛStar

/-- Specialization of `AcyclicNetwork.augBackprop_convergence` under two-sided uniform
`C^2`-boundedness `net.IsTwoSidedC2Bounded` (`` Condition 1, L738). -/
theorem augBackprop_convergence_of_isTwoSidedC2Bounded {Ω : Type*} [MeasurableSpace Ω]
    {V : Type*} [Fintype V] [DecidableEq V] {nIn nOut edgeCount : ℕ}
    (net : AcyclicNetwork V nIn nOut edgeCount)
    {ρ G R₀ φ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin nIn))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.ball 0 ρ) = 1)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin nIn)}
    (hx_meas : ∀ k, Measurable (x k)) (hx_mem : ∀ k ω, x k ω ∈ Metric.ball 0 ρ)
    (hx_indep : iIndepFun x P) (hx_map : ∀ k, Measure.map (x k) P = μ)
    (hnet : net.IsTwoSidedC2Bounded)
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    (hg_meas : AEStronglyMeasurable g μ) (hG : 0 < G)
    (hg_bdd : ∀ x' ∈ Metric.ball 0 ρ, ‖g x'‖ ≤ G)
    {E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ}
    (hE : Continuous (Function.uncurry E)) (hE_bd : IsErrorC2BoundedOn E G)
    {α : EuclideanSpace ℝ (Fin edgeCount) → ℝ}
    (hα : IsAdequateAugmentationOn E net.eval g α ρ) (hR₀ : 0 < R₀)
    (hcoer : ∀ x' ∈ Metric.ball 0 ρ, ∀ Λ, R₀ ≤ ‖Λ‖ →
      0 ≤ ⟪Λ, gradient (fun w' ↦ E (net.eval x' w') (g x') + α w') Λ⟫_ℝ)
    {η : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_ns : ¬ Summable η) (hη_sq : Summable (fun k ↦ η k ^ 2))
    {Λ₀ : EuclideanSpace ℝ (Fin edgeCount)} (hφ_pos : 0 < φ)
    (hφ_ge : sgdGradSup (fun Λ x' ↦ E (net.eval x' Λ) (g x') + α Λ)
      (sgdRadius Λ₀ η R₀) (ENNReal.ofReal ρ) ≤ φ) :
    (∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun k ↦ meanError μ ρ E net.eval g
        (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) +
        α (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k)) atTop (𝓝 L)) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun k ↦ gradient (meanError μ ρ E net.eval g)
        (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) +
        gradient α (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∀ ΛStar : EuclideanSpace ℝ (Fin edgeCount),
      MapClusterPt ΛStar atTop
        (fun k ↦ net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) →
        gradient (fun w' ↦ meanError μ ρ E net.eval g w' + α w') ΛStar = 0) :=
  net.augBackprop_convergence hμ hx_meas hx_mem hx_indep hx_map
    ((net.isTwoSidedC2Bounded_iff).mp hnet).1 hg_meas hG hg_bdd hE hE_bd
    hα hR₀ hcoer hη_pos hη_ns hη_sq hφ_pos hφ_ge

end AcyclicNetwork

/-! ### Non-degenerate sinusoidal networks and stochastic joint-satisfiability witnesses -/

section Witnesses

/-- The sine activation `Real.sin` satisfies two-sided uniform `C^2`-boundedness with bound `M = 1`.
-/
theorem isTwoSidedC2Bounded_sin : IsTwoSidedC2Bounded Real.sin := by
  rw [isTwoSidedC2Bounded_iff]
  refine ⟨Real.contDiff_sin, 1, zero_lt_one, fun t ↦ ?_⟩
  have h2 : iteratedDeriv 2 Real.sin t = -Real.sin t := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin,
      Real.deriv_cos]
  rw [Real.deriv_sin, h2, abs_neg]
  exact ⟨Real.abs_sin_le_one t, Real.abs_cos_le_one t, Real.abs_sin_le_one t⟩

/-- Every single-width feed-forward network `FeedForwardNetwork.constAct l Real.sin` satisfies
`FeedForwardNetwork.IsTwoSidedC2Bounded`. -/
theorem FeedForwardNetwork.constAct_sin_isTwoSidedC2Bounded (l : ℕ) :
    (FeedForwardNetwork.constAct l Real.sin).IsTwoSidedC2Bounded := by
  obtain ⟨hcd, M, hM, hb⟩ :=
    (Papers.arxiv_2104_00539.isTwoSidedC2Bounded_iff Real.sin).mp isTwoSidedC2Bounded_sin
  rw [FeedForwardNetwork.isTwoSidedC2Bounded_iff]
  exact ⟨fun i j ↦ by rw [FeedForwardNetwork.constAct_act]; exact hcd,
    M, hM, fun i j t ↦ by rw [FeedForwardNetwork.constAct_act]; exact hb t⟩

/-- Every sinusoidal chain acyclic network `AcyclicNetwork.ofChain l (fun _ ↦ Real.sin)` satisfies
`AcyclicNetwork.IsTwoSidedC2Bounded`. -/
theorem AcyclicNetwork.ofChain_sin_isTwoSidedC2Bounded (l : ℕ) :
    (AcyclicNetwork.ofChain l fun _ ↦ Real.sin).IsTwoSidedC2Bounded := by
  obtain ⟨hcd, M, hM, hb⟩ :=
    (Papers.arxiv_2104_00539.isTwoSidedC2Bounded_iff Real.sin).mp isTwoSidedC2Bounded_sin
  rw [AcyclicNetwork.isTwoSidedC2Bounded_iff]
  have hact_eq : ∀ v ∈ (AcyclicNetwork.ofChain l fun _ ↦ Real.sin).hiddenVertices,
      (AcyclicNetwork.ofChain l fun _ ↦ Real.sin).act v = Real.sin := by
    intro v hv
    rw [AcyclicNetwork.ofChain_hiddenVertices] at hv
    rw [AcyclicNetwork.ofChain_act, dite_eq_left_of_eq_true (eq_true hv)]
  exact ⟨fun v hv ↦ by rw [hact_eq v hv]; exact hcd,
    M, hM, fun v hv t ↦ by rw [hact_eq v hv]; exact hb t⟩

private lemma norm_euclideanSpace_fin_one_eq (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma exists_twoPoint_ball_one_iid :
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
    let Ω : Type := ℕ → ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
    ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure μ)
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      μ (Metric.ball 0 1) = 1 ∧ (∀ z : EuclideanSpace ℝ (Fin 1), μ ≠ Measure.dirac z) ∧
      (∀ k, Measurable (x k)) ∧ (∀ k ω, x k ω ∈ Metric.ball 0 1) ∧
      iIndepFun x P ∧ (∀ k, Measure.map (x k) P = μ) := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let x₁ : E₁ := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  let μ : Measure E₁ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
  let B := ↥(Metric.ball (0 : E₁) 1)
  have hx₁_norm : ‖x₁‖ = 1 / 2 := by rw [norm_euclideanSpace_fin_one_eq]; norm_num [x₁]
  have h0_mem : (0 : E₁) ∈ Metric.ball (0 : E₁) 1 := mem_ball_self zero_lt_one
  have hx₁_mem : x₁ ∈ Metric.ball (0 : E₁) 1 := by rw [mem_ball_zero_iff, hx₁_norm]; norm_num
  let b₀ : B := ⟨0, h0_mem⟩
  let b₁ : B := ⟨x₁, hx₁_mem⟩
  let ν : Measure B := (2⁻¹ : ℝ≥0∞) • Measure.dirac b₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac b₁
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]⟩
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]⟩
  have hmap_ν : Measure.map Subtype.val ν = μ := by
    dsimp only [ν, μ]
    rw [Measure.map_add _ _ measurable_subtype_coe, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' measurable_subtype_coe b₀,
      Measure.map_dirac' measurable_subtype_coe b₁] <;>
      exact measurable_subtype_coe.aemeasurable
  have hμ_ball : μ (Metric.ball 0 1) = 1 := by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      Set.indicator_of_mem h0_mem, Set.indicator_of_mem hx₁_mem, Pi.one_apply, smul_eq_mul,
      mul_one, ENNReal.inv_two_add_inv_two]
  have hμ_non_dirac : ∀ z : E₁, μ ≠ Measure.dirac z := fun z hz ↦ by
    have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ by
      have hn : ‖x₁‖ = 0 := by simp [h0]
      linarith [hx₁_norm]
    have hval := congrArg (fun m : Measure E₁ ↦ m ({0} : Set E₁)) hz
    have h0_not : x₁ ∉ ({0} : Set E₁) := Set.mem_singleton_iff.not.mpr hx₁_ne
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton (0 : E₁)),
      Set.indicator_of_mem (Set.mem_singleton (0 : E₁)), Set.indicator_of_notMem h0_not,
      Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero] at hval
    by_cases hz0 : z = 0
    · subst hz0
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply] at hval
      have hmul := congrArg ((2 : ℝ≥0∞) * ·) hval
      rw [ENNReal.mul_inv_cancel two_ne_zero (by simp), mul_one] at hmul; norm_num at hmul
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hz0)] at hval
      have htop : (2 : ℝ≥0∞) = ⊤ := ENNReal.inv_eq_zero.mp hval; simp at htop
  let P : Measure (ℕ → B) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let x : ℕ → (ℕ → B) → E₁ := fun k ω ↦ (ω k : E₁)
  have hx_meas : ∀ k, Measurable (x k) := fun k ↦
    measurable_subtype_coe.comp (measurable_pi_apply k)
  have hx_mem : ∀ k ω, x k ω ∈ Metric.ball 0 1 := fun k ω ↦ (ω k).2
  have hx_indep : iIndepFun x P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ (b : B) ↦ (b : E₁))
      (fun _ ↦ measurable_subtype_coe)
  have hx_map : ∀ k, Measure.map (x k) P = μ := fun k ↦ by
    change Measure.map (Subtype.val ∘ fun ω : ℕ → B ↦ ω k) P = μ
    rw [← Measure.map_map measurable_subtype_coe (measurable_pi_apply k)]
    dsimp only [P]; rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k, hmap_ν]
  exact ⟨P, inferInstance, hμ_prob, x, hμ_ball, hμ_non_dirac, hx_meas, hx_mem, hx_indep, hx_map⟩

/-- Concrete non-degenerate stochastic joint-satisfiability witness for
`FeedForwardNetwork.augBackprop_convergence` (``): `1`-hidden-layer sinusoidal
network `FeedForwardNetwork.constAct 1 Real.sin`, `squaredError`, `radialPowerAug 1 4`, non-constant
target `g = id`, non-Dirac two-point probability measure `μ` on `Metric.ball 0 1`, infinite product
probability space `Ω = ℕ → ↥(Metric.ball 0 1)` with `Measure.infinitePi`, harmonic Robbins–Monro
step sizes `η k = 1 / ((k : ℝ) + 1)`, and nonzero initial weights `Λ₀ ≠ 0`. -/
theorem FeedForwardNetwork.exists_augBackprop_convergence_witness :
    let net := FeedForwardNetwork.constAct 1 Real.sin
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let E := squaredError (n := 1)
    let α : EuclideanSpace ℝ (Fin (FeedForwardNetwork.weightCount (fun _ : Fin 3 ↦ 1))) → ℝ :=
      radialPowerAug 1 4
    let η : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let Ω : Type := ℕ → ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
    ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure μ)
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (R₀ φ : ℝ)
      (Λ₀ : EuclideanSpace ℝ (Fin (FeedForwardNetwork.weightCount (fun _ : Fin 3 ↦ 1)))),
      μ (Metric.ball 0 1) = 1 ∧ (∀ z : EuclideanSpace ℝ (Fin 1), μ ≠ Measure.dirac z) ∧
      Λ₀ ≠ 0 ∧ (∀ k, Measurable (x k)) ∧ (∀ k ω, x k ω ∈ Metric.ball 0 1) ∧
      iIndepFun x P ∧ (∀ k, Measure.map (x k) P = μ) ∧
      (∀ i j, ContDiff ℝ 2 (net.act i j)) ∧
      0 < (1 : ℝ) ∧ AEStronglyMeasurable g μ ∧ (∀ x' ∈ Metric.ball 0 1, ‖g x'‖ ≤ 1) ∧
      Continuous (Function.uncurry E) ∧ IsErrorC2BoundedOn E 1 ∧
      IsAdequateAugmentationOn E net.eval g α 1 ∧ 0 < R₀ ∧
      (∀ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ Λ, R₀ ≤ ‖Λ‖ →
        0 ≤ ⟪Λ, gradient (fun w' ↦ E (net.eval x' w') (g x') + α w') Λ⟫_ℝ) ∧
      (∀ k, 0 < η k) ∧ ¬ Summable η ∧ Summable (fun k ↦ η k ^ 2) ∧ 0 < φ ∧
      sgdGradSup (fun Λ x' ↦ E (net.eval x' Λ) (g x') + α Λ)
        (sgdRadius Λ₀ η R₀) (ENNReal.ofReal 1) ≤ φ ∧
      (∀ᵐ ω ∂P, ∃ L : ℝ,
        Tendsto (fun k ↦ meanError μ 1 E net.eval g
          (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) +
          α (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k)) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun k ↦ gradient (meanError μ 1 E net.eval g)
          (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) +
          gradient α (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ∀ ΛStar,
        MapClusterPt ΛStar atTop
          (fun k ↦ net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) →
          gradient (fun w' ↦ meanError μ 1 E net.eval g w' + α w') ΛStar = 0) := by
  intro net x₁ μ g E α η Ω
  obtain ⟨P, hP, hμ_prob, x, hμ_ball, hμ_non_dirac, hx_meas, hx_mem, hx_indep, hx_map⟩ :=
    exists_twoPoint_ball_one_iid
  have hnet_two : net.IsTwoSidedC2Bounded := FeedForwardNetwork.constAct_sin_isTwoSidedC2Bounded 1
  have hnet : ∀ i j, ContDiff ℝ 2 (net.act i j) := ((net.isTwoSidedC2Bounded_iff).mp hnet_two).1
  have hg_meas : AEStronglyMeasurable g μ := continuous_id.aestronglyMeasurable
  have hg_bdd : ∀ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖g x'‖ ≤ 1 :=
    fun _ hx' ↦ (mem_ball_zero_iff.mp hx').le
  have hE : Continuous (Function.uncurry E) := differentiable_uncurry_squaredError.continuous
  have hE_bd : IsErrorC2BoundedOn E 1 := squaredError_isErrorC2BoundedOn zero_le_one
  have hα : IsAdequateAugmentationOn E net.eval g α 1 :=
    FeedForwardNetwork.isAdequateAugmentationOn_radialPowerAug net hnet_two.isTwoSidedC1Bounded
      1 1 hg_bdd zero_lt_one (by norm_num)
  obtain ⟨R₀, hR₀, hcoer_raw⟩ := hα.exists_radius_ball
  have hcoer : ∀ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ Λ, R₀ ≤ ‖Λ‖ →
      0 ≤ ⟪Λ, gradient (fun w' ↦ E (net.eval x' w') (g x') + α w') Λ⟫_ℝ :=
    fun x' hx' Λ hΛ ↦ hcoer_raw x' Λ hx' hΛ
  have hrm : IsRobbinsMonroStepSize η := isRobbinsMonroStepSize_one_div_succ
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp only [η]; positivity
  have hη_ns : ¬ Summable η := hrm.not_summable
  have hη_sq : Summable (fun k ↦ η k ^ 2) := hrm.summable_sq
  let Λ₀ : EuclideanSpace ℝ (Fin (FeedForwardNetwork.weightCount (fun _ : Fin 3 ↦ 1))) :=
    WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hΛ₀_ne : Λ₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v ↦ v 0) h0; norm_num [Λ₀] at h
  have hR₁_pos : 0 < sgdRadius Λ₀ η R₀ :=
    sgdRadius_pos Λ₀ hR₀ (fun k ↦ (hη_pos k).le) hη_sq
  have hF : ContDiff ℝ 2 (Function.uncurry net.eval) := net.contDiff_eval hnet
  obtain ⟨φ, hφ_pos, hφ_ge⟩ :=
    exists_pos_ge_sgdGradSup_augLoss hF hg_bdd hE zero_lt_one hE_bd zero_lt_one hR₁_pos hα
  have hconv := net.augBackprop_convergence hμ_ball hx_meas hx_mem hx_indep hx_map hnet hg_meas
    zero_lt_one hg_bdd hE hE_bd hα hR₀ hcoer hη_pos hη_ns hη_sq hφ_pos hφ_ge
  exact ⟨P, hP, hμ_prob, x, R₀, φ, Λ₀, hμ_ball, hμ_non_dirac, hΛ₀_ne, hx_meas, hx_mem, hx_indep,
    hx_map, hnet, zero_lt_one, hg_meas, hg_bdd, hE, hE_bd, hα, hR₀, hcoer, hη_pos, hη_ns,
    hη_sq, hφ_pos, hφ_ge, hconv.1, hconv.2.1, hconv.2.2⟩

/-- Concrete non-degenerate stochastic joint-satisfiability witness for
`AcyclicNetwork.augBackprop_convergence` (``): `3`-vertex chain sinusoidal
acyclic network `AcyclicNetwork.ofChain 1 (fun _ ↦ Real.sin)`, `squaredError`,
`radialPowerAug 1 4`, non-constant target `g = id`, non-Dirac two-point probability measure `μ` on
`Metric.ball 0 1`, infinite product probability space `Ω = ℕ → ↥(Metric.ball 0 1)` with
`Measure.infinitePi`, harmonic Robbins–Monro step sizes `η k = 1 / ((k : ℝ) + 1)`, and nonzero
initial weights `Λ₀ ≠ 0`. -/
theorem AcyclicNetwork.exists_augBackprop_convergence_witness :
    let net := AcyclicNetwork.ofChain 1 (fun _ ↦ Real.sin)
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let E := squaredError (n := 1)
    let α : EuclideanSpace ℝ (Fin 2) → ℝ := radialPowerAug 1 4
    let η : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let Ω : Type := ℕ → ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
    ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure μ)
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (R₀ φ : ℝ)
      (Λ₀ : EuclideanSpace ℝ (Fin 2)),
      μ (Metric.ball 0 1) = 1 ∧ (∀ z : EuclideanSpace ℝ (Fin 1), μ ≠ Measure.dirac z) ∧
      Λ₀ ≠ 0 ∧ (∀ k, Measurable (x k)) ∧ (∀ k ω, x k ω ∈ Metric.ball 0 1) ∧
      iIndepFun x P ∧ (∀ k, Measure.map (x k) P = μ) ∧
      (∀ v ∈ net.hiddenVertices, ContDiff ℝ 2 (net.act v)) ∧
      0 < (1 : ℝ) ∧ AEStronglyMeasurable g μ ∧ (∀ x' ∈ Metric.ball 0 1, ‖g x'‖ ≤ 1) ∧
      Continuous (Function.uncurry E) ∧ IsErrorC2BoundedOn E 1 ∧
      IsAdequateAugmentationOn E net.eval g α 1 ∧ 0 < R₀ ∧
      (∀ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ Λ, R₀ ≤ ‖Λ‖ →
        0 ≤ ⟪Λ, gradient (fun w' ↦ E (net.eval x' w') (g x') + α w') Λ⟫_ℝ) ∧
      (∀ k, 0 < η k) ∧ ¬ Summable η ∧ Summable (fun k ↦ η k ^ 2) ∧ 0 < φ ∧
      sgdGradSup (fun Λ x' ↦ E (net.eval x' Λ) (g x') + α Λ)
        (sgdRadius Λ₀ η R₀) (ENNReal.ofReal 1) ≤ φ ∧
      (∀ᵐ ω ∂P, ∃ L : ℝ,
        Tendsto (fun k ↦ meanError μ 1 E net.eval g
          (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) +
          α (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k)) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun k ↦ gradient (meanError μ 1 E net.eval g)
          (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) +
          gradient α (net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ∀ ΛStar,
        MapClusterPt ΛStar atTop
          (fun k ↦ net.augBackpropIter E g α η φ (fun j ↦ x j ω) Λ₀ k) →
          gradient (fun w' ↦ meanError μ 1 E net.eval g w' + α w') ΛStar = 0) := by
  intro net x₁ μ g E α η Ω
  obtain ⟨P, hP, hμ_prob, x, hμ_ball, hμ_non_dirac, hx_meas, hx_mem, hx_indep, hx_map⟩ :=
    exists_twoPoint_ball_one_iid
  have hnet_two : net.IsTwoSidedC2Bounded := AcyclicNetwork.ofChain_sin_isTwoSidedC2Bounded 1
  have hnet : ∀ v ∈ net.hiddenVertices, ContDiff ℝ 2 (net.act v) :=
    ((net.isTwoSidedC2Bounded_iff).mp hnet_two).1
  have hg_meas : AEStronglyMeasurable g μ := continuous_id.aestronglyMeasurable
  have hg_bdd : ∀ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖g x'‖ ≤ 1 :=
    fun _ hx' ↦ (mem_ball_zero_iff.mp hx').le
  have hE : Continuous (Function.uncurry E) := differentiable_uncurry_squaredError.continuous
  have hE_bd : IsErrorC2BoundedOn E 1 := squaredError_isErrorC2BoundedOn zero_le_one
  have ht_lt : (net.height : ℝ) + 1 < 4 := by
    rw [show net.height = 2 from AcyclicNetwork.ofChain_height 1 (fun _ ↦ Real.sin)]
    norm_num
  have hα : IsAdequateAugmentationOn E net.eval g α 1 :=
    AcyclicNetwork.isAdequateAugmentationOn_radialPowerAug net hnet_two.isTwoSidedC1Bounded
      1 1 hg_bdd zero_lt_one ht_lt
  obtain ⟨R₀, hR₀, hcoer_raw⟩ := hα.exists_radius_ball
  have hcoer : ∀ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ Λ, R₀ ≤ ‖Λ‖ →
      0 ≤ ⟪Λ, gradient (fun w' ↦ E (net.eval x' w') (g x') + α w') Λ⟫_ℝ :=
    fun x' hx' Λ hΛ ↦ hcoer_raw x' Λ hx' hΛ
  have hrm : IsRobbinsMonroStepSize η := isRobbinsMonroStepSize_one_div_succ
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp only [η]; positivity
  have hη_ns : ¬ Summable η := hrm.not_summable
  have hη_sq : Summable (fun k ↦ η k ^ 2) := hrm.summable_sq
  let Λ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hΛ₀_ne : Λ₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v ↦ v 0) h0; norm_num [Λ₀] at h
  have hR₁_pos : 0 < sgdRadius Λ₀ η R₀ :=
    sgdRadius_pos Λ₀ hR₀ (fun k ↦ (hη_pos k).le) hη_sq
  have hF : ContDiff ℝ 2 (Function.uncurry net.eval) := net.contDiff_eval hnet
  obtain ⟨φ, hφ_pos, hφ_ge⟩ :=
    exists_pos_ge_sgdGradSup_augLoss hF hg_bdd hE zero_lt_one hE_bd zero_lt_one hR₁_pos hα
  have hconv := net.augBackprop_convergence hμ_ball hx_meas hx_mem hx_indep hx_map hnet hg_meas
    zero_lt_one hg_bdd hE hE_bd hα hR₀ hcoer hη_pos hη_ns hη_sq hφ_pos hφ_ge
  exact ⟨P, hP, hμ_prob, x, R₀, φ, Λ₀, hμ_ball, hμ_non_dirac, hΛ₀_ne, hx_meas, hx_mem, hx_indep,
    hx_map, hnet, zero_lt_one, hg_meas, hg_bdd, hE, hE_bd, hα, hR₀, hcoer, hη_pos, hη_ns,
    hη_sq, hφ_pos, hφ_ge, hconv.1, hconv.2.1, hconv.2.2⟩

end Witnesses

end Papers.arxiv_2104_00539
