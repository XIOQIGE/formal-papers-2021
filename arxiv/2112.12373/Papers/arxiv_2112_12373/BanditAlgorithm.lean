module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navjot Singh, Xuanyu Cao, Suhas Diggavi,
   Tamer Basar, "Decentralized Multi-Task Stochastic Optimization With Compressed
   Communications", arXiv:2112.12373, https://arxiv.org/abs/2112.12373. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.DualNormMoments
public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2112_12373.Problem

import PaperLib.MeasureTheory.Constructions.CaratheodoryJoint
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.InfinitePi

/-!
# Bandit Feedback Setup, Algorithm 2, and Second-Moment Error Bounds

Formalization of the bandit-feedback geometry, ball-smoothing facts, stochastic noise filtration,
Algorithm 2 iterates, and second-moment error bounds for compressed decentralized multi-task
stochastic optimization.

## Main declarations

- **Shrunk set & smoothing (`Facts 4–5`)**: `shrunkSet`, `shrunkSet_subset`, `nonempty_shrunkSet`,
  `convex_shrunkSet`, `isClosed_shrunkSet`, `add_smul_mem_domain_of_mem_shrunkSet`,
  `sub_smul_mem_domain_of_mem_shrunkSet`, `stackConst`, `fact4_convexOn`,
  `convexOn_ballSmoothedFun_shrunkSet`, `fact4_hasGradientAt`, `fact4_gradient`,
  `fact5_cost_diff_sq_bound`.
- **Stochastic source & Algorithm 2**: `caratheodory_cost_measurable`, `banditNoiseSigma`,
  `BanditStochasticSource`, `banditPastSigma`, `banditStepSigma`, `mkCanonicalBanditSource`,
  `exists_banditStochasticSource_qcqpWitness`, `banditGradEst`, `banditLagrangian`,
  `primalGradBanditL`, `dualGradBanditL`, `banditSurrogate`, `banditRawState`, `banditCommUpdate`,
  `banditCopyState`, `banditPrimalState`, `banditDualState`, `banditAvgState`, `banditRunningAvg`,
  `banditIterates_measurable`, `tonelli_comp_contraction`, `tonelli_cost_diff_sq_bound`.

## Source correspondence

Anchored to `objective_bandit.tex`, `algo_bandit.tex`,
`proof_bandit.tex`, and `appendix_bandit.tex` (, , ,
, , ).

## Formalization Notes

See `README.md#formalization-notes` (extraneous `u` factor in `\tilde{\phi}` in
`objective_bandit.tex`). Note: `proof_bandit.tex` writes `\widetilde{\mathcal{L}}` as
shorthand for `\nabla_x \widetilde{\mathcal{L}}` in `\mathcal{H}_t`.
-/

@[expose] public section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2112_12373

/-! ### 1. Shrunk Admissible Set and Geometry -/

section ShrunkSet
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]

/-- Shrunk admissible parameter set `((1 - ζ / r) • X + (ζ / r) • y₀)`. -/
def shrunkSet {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (y₀ : EuclideanSpace ℝ (Fin d))
    (r ζ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  { z | ∃ x ∈ X, z = (1 - ζ / r) • x + (ζ / r) • y₀ }
theorem shrunkSet_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (y₀ : EuclideanSpace ℝ (Fin d)) (r ζ : ℝ) :
    shrunkSet X y₀ r ζ = { z | ∃ x ∈ X, z = (1 - ζ / r) • x + (ζ / r) • y₀ } := rfl
@[simp, grind =] theorem mem_shrunkSet_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ shrunkSet X y₀ r ζ ↔ ∃ x ∈ X, z = (1 - ζ / r) • x + (ζ / r) • y₀ := Iff.rfl
theorem shrunkSet_eq_image {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (y₀ : EuclideanSpace ℝ (Fin d)) (r ζ : ℝ) :
    shrunkSet X y₀ r ζ = (fun x ↦ (1 - ζ / r) • x + (ζ / r) • y₀) '' X := by
  ext z; exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.symm⟩⟩
/-- When `0 ≤ ζ ≤ r`, `shrunkSet P.domain y₀ r ζ ⊆ P.domain`. -/
theorem shrunkSet_subset {P : MultiTaskProblem n d G Ξ} {R : ℝ} (hA1 : AssumpA1 P R)
    {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} (hA5 : AssumpA5 P y₀ r)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) : shrunkSet P.domain y₀ r ζ ⊆ P.domain := by
  rintro z ⟨x, hx, rfl⟩
  exact hA1.2.2.1 hx hA5.center_mem (sub_nonneg.mpr ((div_le_one hA5.1).mpr hζr))
    (div_nonneg hζ0 hA5.1.le) (sub_add_cancel 1 (ζ / r))
/-- The interior ball center `y₀` lies in `shrunkSet P.domain y₀ r ζ`. -/
theorem center_mem_shrunkSet {P : MultiTaskProblem n d G Ξ} {y₀ : EuclideanSpace ℝ (Fin d)}
    {r ζ : ℝ} (hA5 : AssumpA5 P y₀ r) : y₀ ∈ shrunkSet P.domain y₀ r ζ :=
  ⟨y₀, hA5.center_mem, by rw [← add_smul, sub_add_cancel, one_smul]⟩
theorem nonempty_shrunkSet {P : MultiTaskProblem n d G Ξ} {y₀ : EuclideanSpace ℝ (Fin d)}
    {r ζ : ℝ} (hA5 : AssumpA5 P y₀ r) : (shrunkSet P.domain y₀ r ζ).Nonempty :=
  ⟨y₀, center_mem_shrunkSet hA5⟩
theorem convex_shrunkSet {P : MultiTaskProblem n d G Ξ} {R : ℝ} (hA1 : AssumpA1 P R)
    (y₀ : EuclideanSpace ℝ (Fin d)) (r ζ : ℝ) : Convex ℝ (shrunkSet P.domain y₀ r ζ) := by
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
  refine ⟨a • x₁ + b • x₂, hA1.2.2.1 hx₁ hx₂ ha hb hab, ?_⟩
  calc a • ((1 - ζ / r) • x₁ + (ζ / r) • y₀) + b • ((1 - ζ / r) • x₂ + (ζ / r) • y₀)
      = (1 - ζ / r) • (a • x₁ + b • x₂) + (a + b) • ((ζ / r) • y₀) := by module
    _ = (1 - ζ / r) • (a • x₁ + b • x₂) + (ζ / r) • y₀ := by rw [hab, one_smul]
theorem isClosed_shrunkSet {P : MultiTaskProblem n d G Ξ} {R : ℝ} (hA1 : AssumpA1 P R)
    (y₀ : EuclideanSpace ℝ (Fin d)) (r ζ : ℝ) : IsClosed (shrunkSet P.domain y₀ r ζ) := by
  have hcomp := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    (R / Real.sqrt n)).of_isClosed_subset hA1.2.1 fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hA1.2.2.2.2 x hx
  rw [shrunkSet_eq_image]
  exact (hcomp.image ((continuous_const_smul (1 - ζ / r)).add continuous_const)).isClosed
/-- Perturbing `z ∈ shrunkSet P.domain y₀ r ζ` by `ζ • u` (`‖u‖ ≤ 1`) stays in `P.domain`. -/
theorem add_smul_mem_domain_of_mem_shrunkSet {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} (hA5 : AssumpA5 P y₀ r)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {z u : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ shrunkSet P.domain y₀ r ζ) (hu : ‖u‖ ≤ 1) : z + ζ • u ∈ P.domain := by
  rcases hz with ⟨x, hx, rfl⟩
  have hy_ball : y₀ + r • u ∈ P.domain := hA5.2 <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hA5.1.le]
    exact (mul_le_mul_of_nonneg_left hu hA5.1.le).trans_eq (mul_one r)
  rw [show (1 - ζ / r) • x + (ζ / r) • y₀ + ζ • u = (1 - ζ / r) • x + (ζ / r) • (y₀ + r • u) by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hA5.1.ne', add_assoc]]
  exact hA1.2.2.1 hx hy_ball (sub_nonneg.mpr ((div_le_one hA5.1).mpr hζr))
    (div_nonneg hζ0 hA5.1.le) (sub_add_cancel 1 (ζ / r))
/-- Subtracting `ζ • u` from `z ∈ shrunkSet P.domain y₀ r ζ` (`‖u‖ ≤ 1`) stays in `P.domain`. -/
theorem sub_smul_mem_domain_of_mem_shrunkSet {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} (hA5 : AssumpA5 P y₀ r)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {z u : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ shrunkSet P.domain y₀ r ζ) (hu : ‖u‖ ≤ 1) : z - ζ • u ∈ P.domain := by
  rw [sub_eq_add_neg, ← smul_neg]
  exact add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr hz (by rwa [norm_neg])
/-- Stacked constant vector `\tilde{y}_0` repeating `y₀` across all `n` nodes. -/
def stackConst {n d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d)) : PrimalVec n d := WithLp.toLp 2 fun _ ↦ y₀
theorem stackConst_def {n d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d)) :
    stackConst (n := n) y₀ = WithLp.toLp 2 fun _ ↦ y₀ := rfl
@[simp, grind =] theorem stackConst_apply {n d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    stackConst (n := n) y₀ i = y₀ := rfl
theorem stackConst_mem_primalSet {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ X) :
    stackConst (n := n) y₀ ∈ primalSet X := fun _ ↦ hy₀
theorem convexComb_stackConst_mem_primalSet_shrunkSet {P : MultiTaskProblem n d G Ξ}
    {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} {x : PrimalVec n d} (hx : x ∈ primalSet P.domain) :
    (1 - ζ / r) • x + (ζ / r) • stackConst y₀ ∈ primalSet (shrunkSet P.domain y₀ r ζ) :=
  fun i ↦ ⟨x i, hx i, rfl⟩
theorem nonempty_primalSet_shrunkSet {P : MultiTaskProblem n d G Ξ} {y₀ : EuclideanSpace ℝ (Fin d)}
    {r ζ : ℝ} (hA5 : AssumpA5 P y₀ r) : (primalSet (n := n) (shrunkSet P.domain y₀ r ζ)).Nonempty :=
  nonempty_primalSet (nonempty_shrunkSet hA5)
theorem isClosed_primalSet_shrunkSet {P : MultiTaskProblem n d G Ξ} {R : ℝ} (hA1 : AssumpA1 P R)
    (y₀ : EuclideanSpace ℝ (Fin d)) (r ζ : ℝ) :
    IsClosed (primalSet (n := n) (shrunkSet P.domain y₀ r ζ)) :=
  isClosed_primalSet (isClosed_shrunkSet hA1 y₀ r ζ)
theorem convex_primalSet_shrunkSet {P : MultiTaskProblem n d G Ξ} {R : ℝ} (hA1 : AssumpA1 P R)
    (y₀ : EuclideanSpace ℝ (Fin d)) (r ζ : ℝ) :
    Convex ℝ (primalSet (n := n) (shrunkSet P.domain y₀ r ζ)) :=
  convex_primalSet (convex_shrunkSet hA1 y₀ r ζ)
end ShrunkSet

/-! ### 2. Fact 4 (Ball Smoothing) and Fact 5 (Cost Difference Second Moment) -/
section Facts4And5
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
/-- Fact 4 (i): Global convexity is preserved by uniform ball smoothing. -/
theorem fact4_convexOn {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (ζ : ℝ) : ConvexOn ℝ Set.univ (NonsmoothOptimization.ballSmoothedFun ζ φ) :=
  NonsmoothOptimization.convexOn_ballSmoothedFun
    (continuousOn_univ.mp (hconv.continuousOn isOpen_univ)) hconv ζ
private lemma integrable_ball_shift_of_mem_shrunkSet {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} (hA5 : AssumpA5 P y₀ r)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) (hReg : IsRegularProblem P) (i : Fin n) (ξ : Ξ i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ shrunkSet P.domain y₀ r ζ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ P.cost i (x + ζ • u) ξ)
      (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hcont_on : ContinuousOn (fun u : EuclideanSpace ℝ (Fin d) ↦ P.cost i (x + ζ • u) ξ)
      (Metric.closedBall 0 1) := fun u hu ↦
    ((hReg.2.2.1 i ξ (x + ζ • u) (add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr hx
      (by simpa using hu))).continuousAt.tendsto.comp
        ((continuous_const.add (continuous_id.const_smul ζ)).continuousAt (x := u))).mono_left
          nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn hcont_on
  have hasm : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦ P.cost i (x + ζ • u) ξ)
      ((uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1).restrict (Metric.closedBall 0 1)) :=
    hcont_on.aestronglyMeasurable_of_isCompact (isCompact_closedBall 0 1) measurableSet_closedBall
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_closedBall_uniformBallMeasure 0 1)] at hasm
  exact Integrable.of_bound hasm C
    (by filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1]
      with u hu; exact hC u hu)
/-- Local convexity of `ballSmoothedFun ζ (P.cost i · ξ)` on `shrunkSet P.domain y₀ r ζ`. -/
theorem convexOn_ballSmoothedFun_shrunkSet {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} (hA5 : AssumpA5 P y₀ r)
    (hA2 : AssumpA2 P) (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r)
    (i : Fin n) (ξ : Ξ i) : ConvexOn ℝ (shrunkSet P.domain y₀ r ζ)
      (fun x ↦ NonsmoothOptimization.ballSmoothedFun ζ (fun z ↦ P.cost i z ξ) x) := by
  refine ⟨convex_shrunkSet hA1 y₀ r ζ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [NonsmoothOptimization.ballSmoothedFun_def, smul_eq_mul]
  have hix := integrable_ball_shift_of_mem_shrunkSet hA1 hA5 hζ0 hζr hReg i ξ hx
  have hiy := integrable_ball_shift_of_mem_shrunkSet hA1 hA5 hζ0 hζr hReg i ξ hy
  have hixy := integrable_ball_shift_of_mem_shrunkSet hA1 hA5 hζ0 hζr hReg i ξ
    ((convex_shrunkSet hA1 y₀ r ζ) hx hy ha hb hab)
  have hint := integral_mono_ae hixy ((hix.const_mul a).add (hiy.const_mul b)) (by
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1]
      with u hu
    have hu1 : ‖u‖ ≤ 1 := by simpa using hu
    have hconv := (hA2.1 i ξ).2 (add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr hx hu1)
      (add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr hy hu1) ha hb hab
    simp only [smul_eq_mul] at hconv
    rwa [show a • (x + ζ • u) + b • (y + ζ • u) = (a • x + b • y) + ζ • u by
      calc a • (x + ζ • u) + b • (y + ζ • u) = (a • x + b • y) + (a + b) • (ζ • u) := by module
        _ = (a • x + b • y) + ζ • u := by rw [hab, one_smul]] at hconv)
  change ∫ u, P.cost i (a • x + b • y + ζ • u) ξ ∂uniformBallMeasure 0 1 ≤
      ∫ u, (a * P.cost i (x + ζ • u) ξ + b * P.cost i (y + ζ • u) ξ) ∂uniformBallMeasure 0 1 at hint
  rwa [integral_add (hix.const_mul a) (hiy.const_mul b), integral_const_mul,
    integral_const_mul] at hint
/-- Fact 4 (ii) (`HasGradientAt` form). -/
theorem fact4_hasGradientAt {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    {ζ : ℝ} (hζ : 0 < ζ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (NonsmoothOptimization.ballSmoothedFun ζ φ)
      (((d : ℝ) / ζ) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        φ (x + ζ • (u : EuclideanSpace ℝ (Fin d))) • (u : EuclideanSpace ℝ (Fin d))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) x := by
  simpa [finrank_euclideanSpace_fin] using
    NonsmoothOptimization.hasGradientAt_ballSmoothedFun_onePoint_of_continuous hφ hζ x
/-- Fact 4 (ii) (`gradient` form). -/
theorem fact4_gradient {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    {ζ : ℝ} (hζ : 0 < ζ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (NonsmoothOptimization.ballSmoothedFun ζ φ) x =
      ((d : ℝ) / ζ) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        φ (x + ζ • (u : EuclideanSpace ℝ (Fin d))) • (u : EuclideanSpace ℝ (Fin d))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
  (fact4_hasGradientAt hφ hζ x).gradient
private lemma cost_sub_sq_le {P : MultiTaskProblem n d G Ξ} (hA2 : AssumpA2 P)
    (hReg : IsRegularProblem P) {i : Fin n} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ P.domain) (hv : v ∈ P.domain) (ξ : Ξ i) :
    (P.cost i u ξ - P.cost i v ξ) ^ 2 ≤ 2 * (‖gradient (fun z ↦ P.cost i z ξ) u‖ ^ 2 +
        ‖gradient (fun z ↦ P.cost i z ξ) v‖ ^ 2) * ‖u - v‖ ^ 2 := by
  have hsq : (P.cost i u ξ - P.cost i v ξ) ^ 2 ≤ (‖gradient (fun z ↦ P.cost i z ξ) u‖ +
      ‖gradient (fun z ↦ P.cost i z ξ) v‖) ^ 2 * ‖u - v‖ ^ 2 := by
    rw [← sq_abs (P.cost i u ξ - P.cost i v ξ), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_cost_sub_le hA2 hReg hu hv ξ) 2
  have h2 : (‖gradient (fun z ↦ P.cost i z ξ) u‖ + ‖gradient (fun z ↦ P.cost i z ξ) v‖) ^ 2 ≤
      2 * (‖gradient (fun z ↦ P.cost i z ξ) u‖ ^ 2 +
        ‖gradient (fun z ↦ P.cost i z ξ) v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖gradient (fun z ↦ P.cost i z ξ) u‖ -
      ‖gradient (fun z ↦ P.cost i z ξ) v‖)]
  exact hsq.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
theorem integrable_cost_sub_sq {P : MultiTaskProblem n d G Ξ} (hA2 : AssumpA2 P)
    (hA3 : AssumpA3 P) (hReg : IsRegularProblem P) {i : Fin n}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ P.domain) (hv : v ∈ P.domain) :
    Integrable (fun ξ ↦ (P.cost i u ξ - P.cost i v ξ) ^ 2) (P.sampleLaw i) :=
  ((((hA3.2.1 i u hu).1.add (hA3.2.1 i v hv).1).const_mul 2).mul_const (‖u - v‖ ^ 2)).mono'
    ((((hReg.2.1 i u hu).1.sub (hReg.2.1 i v hv).1).pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact cost_sub_sq_le hA2 hReg hu hv ξ)
/-- Fact 5 (`prop:bound_f_diff`): expected squared cost difference is at most
`4 * P.objectiveBound i ^ 2 * ‖u - v‖ ^ 2`. -/
theorem fact5_cost_diff_sq_bound {P : MultiTaskProblem n d G Ξ} (hA2 : AssumpA2 P)
    (hA3 : AssumpA3 P) (hReg : IsRegularProblem P) {i : Fin n}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ P.domain) (hv : v ∈ P.domain) :
    ∫ ξ, (P.cost i u ξ - P.cost i v ξ) ^ 2 ∂P.sampleLaw i ≤
      4 * P.objectiveBound i ^ 2 * ‖u - v‖ ^ 2 := by
  have hint := integral_mono (integrable_cost_sub_sq hA2 hA3 hReg hu hv)
    ((((hA3.2.1 i u hu).1.add (hA3.2.1 i v hv).1).const_mul 2).mul_const (‖u - v‖ ^ 2))
    (cost_sub_sq_le hA2 hReg hu hv)
  change _ ≤ ∫ ξ, 2 * (‖gradient (fun z ↦ P.cost i z ξ) u‖ ^ 2 +
      ‖gradient (fun z ↦ P.cost i z ξ) v‖ ^ 2) * ‖u - v‖ ^ 2 ∂P.sampleLaw i at hint
  rw [integral_mul_const, integral_const_mul,
    integral_add (hA3.2.1 i u hu).1 (hA3.2.1 i v hv).1] at hint
  have hbound : 2 * ((∫ ξ, ‖gradient (fun z ↦ P.cost i z ξ) u‖ ^ 2 ∂P.sampleLaw i) +
      ∫ ξ, ‖gradient (fun z ↦ P.cost i z ξ) v‖ ^ 2 ∂P.sampleLaw i) * ‖u - v‖ ^ 2 ≤
      2 * (P.objectiveBound i ^ 2 + P.objectiveBound i ^ 2) * ‖u - v‖ ^ 2 := by
    gcongr; exacts [(hA3.2.1 i u hu).2, (hA3.2.1 i v hv).2]
  exact hint.trans (hbound.trans_eq (by ring))
end Facts4And5

/-! ### 3. Carathéodory Measurability and Bandit Stochastic Source -/
section StochasticSource
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
/-- Joint measurability of `(p : P.domain × Ξ i) ↦ P.cost i p.1 p.2` from `IsRegularProblem P`. -/
theorem caratheodory_cost_measurable {P : MultiTaskProblem n d G Ξ} (hReg : IsRegularProblem P)
    (i : Fin n) :
    Measurable (fun p : P.domain × Ξ i ↦ P.cost i (p.1 : EuclideanSpace ℝ (Fin d)) p.2) := by
  by_cases hne : IsEmpty P.domain
  · have : IsEmpty (P.domain × Ξ i) := ⟨fun p ↦ hne.false p.1⟩
    intro s _; simp [Set.eq_empty_of_isEmpty]
  have : Nonempty P.domain := not_isEmpty_iff.mp hne
  exact MeasureTheory.measurable_of_continuous_left_of_measurable_denseSeq
    (TopologicalSpace.denseRange_denseSeq P.domain)
    (fun ξ ↦ continuous_iff_continuousAt.2 fun x ↦
      (hReg.2.2.1 i ξ x.1 x.2).continuousAt.comp continuous_subtype_val.continuousAt)
    (fun k ↦ (hReg.2.1 i _ (TopologicalSpace.denseSeq P.domain k).2).1)

/-- Indexed family of sub-σ-algebras for the bandit feedback stochastic sources. -/
@[instance_reducible]
def banditNoiseSigma {n d : ℕ} {Γ : Type*} {Ξ : Fin n → Type*} [MeasurableSpace Γ]
    [∀ i, MeasurableSpace (Ξ i)] {Ω : Type*} (initRaw : Ω → PrimalVec n d)
    (compSeed : ℕ → Fin n → Ω → Γ) (sample : ℕ → ∀ i, Ω → Ξ i)
    (dir : ℕ → Fin n → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Option (ℕ × (Fin n ⊕ Fin n ⊕ Fin n)) → MeasurableSpace Ω
  | none => MeasurableSpace.comap initRaw inferInstance
  | some (t, Sum.inl i) => MeasurableSpace.comap (compSeed t i) inferInstance
  | some (t, Sum.inr (Sum.inl i)) => MeasurableSpace.comap (sample t i) inferInstance
  | some (t, Sum.inr (Sum.inr i)) => MeasurableSpace.comap (dir t i) inferInstance

section BanditNoiseSimp
variable {n d : ℕ} {Γ : Type*} {Ξ : Fin n → Type*} [MeasurableSpace Γ]
  [∀ i, MeasurableSpace (Ξ i)] {Ω : Type*} (initRaw : Ω → PrimalVec n d)
  (compSeed : ℕ → Fin n → Ω → Γ) (sample : ℕ → ∀ i, Ω → Ξ i)
  (dir : ℕ → Fin n → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℕ) (i : Fin n)
@[simp, grind =] theorem banditNoiseSigma_none : banditNoiseSigma initRaw compSeed sample dir none =
    MeasurableSpace.comap initRaw inferInstance := rfl
@[simp, grind =] theorem banditNoiseSigma_comp :
    banditNoiseSigma initRaw compSeed sample dir (some (t, Sum.inl i)) =
      MeasurableSpace.comap (compSeed t i) inferInstance := rfl
@[simp, grind =] theorem banditNoiseSigma_sample :
    banditNoiseSigma initRaw compSeed sample dir (some (t, Sum.inr (Sum.inl i))) =
      MeasurableSpace.comap (sample t i) inferInstance := rfl
@[simp, grind =] theorem banditNoiseSigma_dir :
    banditNoiseSigma initRaw compSeed sample dir (some (t, Sum.inr (Sum.inr i))) =
      MeasurableSpace.comap (dir t i) inferInstance := rfl
end BanditNoiseSimp

/-- Complete probability space and mutually independent stochastic noise sources for Algorithm 2. -/
structure BanditStochasticSource (P : MultiTaskProblem n d G Ξ) (Γ : Type*) [MeasurableSpace Γ]
    (ν : Measure Γ) (y₀ : EuclideanSpace ℝ (Fin d)) (r ζ : ℝ) (Ω : Type*)
    [MeasurableSpace Ω] where
  /-- Underlying probability measure. -/ prob : Measure Ω
  /-- Proof that `prob` is a probability measure. -/ isProb : IsProbabilityMeasure prob
  /-- Initial raw primal iterate in `primalSet (shrunkSet P.domain y₀ r ζ)`. -/
  initRaw : Ω → PrimalVec n d
  /-- Compression randomness seed at round `t` and node `i`. -/ compSeed : ℕ → Fin n → Ω → Γ
  /-- Local stochastic cost sample at round `t` and node `i`. -/ sample : ℕ → ∀ i, Ω → Ξ i
  /-- Unit-sphere perturbation direction at round `t` and node `i`. -/
  dir : ℕ → Fin n → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  /-- Initial raw iterates lie in `primalSet (shrunkSet P.domain y₀ r ζ)`. -/
  initRaw_mem : ∀ ω, initRaw ω ∈ primalSet (shrunkSet P.domain y₀ r ζ)
  /-- Measurability of `initRaw`. -/ initRaw_meas : Measurable initRaw
  /-- Measurability of `compSeed t i`. -/ compSeed_meas : ∀ t i, Measurable (compSeed t i)
  /-- Measurability of `sample t i`. -/ sample_meas : ∀ t i, Measurable (sample t i)
  /-- Measurability of `dir t i`. -/ dir_meas : ∀ t i, Measurable (dir t i)
  /-- Marginal law of each compression seed is `ν`. -/
  compSeed_law : ∀ t i, prob.map (compSeed t i) = ν
  /-- Marginal law of each local sample is `P.sampleLaw i`. -/
  sample_law : ∀ t i, prob.map (sample t i) = P.sampleLaw i
  /-- Marginal law of each perturbation direction is uniform on the unit sphere. -/
  dir_law : ∀ t i, prob.map (dir t i) = uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  /-- Mutual independence across initial raw state, compression seeds, samples, and directions. -/
  indep : ProbabilityTheory.iIndep (banditNoiseSigma initRaw compSeed sample dir) prob
attribute [instance] BanditStochasticSource.isProb

section BanditFiltration
variable {P : MultiTaskProblem n d G Ξ} {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}
  {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
/-- Past σ-algebra generated by `initRaw` and all noise variables strictly before round `t`. -/
@[instance_reducible]
def banditPastSigma (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ k ∈ { k : Option (ℕ × (Fin n ⊕ Fin n ⊕ Fin n)) | Option.elim k True (fun p ↦ p.1 < t) },
    banditNoiseSigma src.initRaw src.compSeed src.sample src.dir k
/-- σ-algebra after round-`t` compression exchange (adding `compSeed t i`). -/
@[instance_reducible]
def banditStepSigma (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (t : ℕ) : MeasurableSpace Ω :=
  banditPastSigma src t ⊔
    ⨆ i : Fin n, banditNoiseSigma src.initRaw src.compSeed src.sample src.dir (some (t, Sum.inl i))
lemma banditNoiseSigma_le (src : BanditStochasticSource P Γ ν y₀ r ζ Ω)
    (k : Option (ℕ × (Fin n ⊕ Fin n ⊕ Fin n))) :
    banditNoiseSigma src.initRaw src.compSeed src.sample src.dir k ≤ mΩ := by
  rcases k with _ | ⟨t, i | i | i⟩
  exacts [src.initRaw_meas.comap_le, (src.compSeed_meas t i).comap_le,
    (src.sample_meas t i).comap_le, (src.dir_meas t i).comap_le]
lemma banditPastSigma_le (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (t : ℕ) :
    banditPastSigma src t ≤ mΩ := iSup₂_le fun k _ ↦ banditNoiseSigma_le src k
lemma banditStepSigma_le (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (t : ℕ) :
    banditStepSigma src t ≤ mΩ :=
  sup_le (banditPastSigma_le src t) (iSup_le fun _ ↦ banditNoiseSigma_le src _)
lemma banditPastSigma_mono {src : BanditStochasticSource P Γ ν y₀ r ζ Ω} {s t : ℕ} (hst : s ≤ t) :
    banditPastSigma src s ≤ banditPastSigma src t :=
  iSup₂_le fun k hk ↦ le_biSup (banditNoiseSigma src.initRaw src.compSeed src.sample src.dir)
    (by cases k with | none => trivial | some p => exact lt_of_lt_of_le hk hst)
lemma banditStepSigma_le_past_succ (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (t : ℕ) :
    banditStepSigma src t ≤ banditPastSigma src (t + 1) :=
  sup_le (banditPastSigma_mono (Nat.le_succ t)) (iSup_le fun i ↦ le_biSup
    (banditNoiseSigma src.initRaw src.compSeed src.sample src.dir)
    (show Option.elim (some (t, Sum.inl i)) True (fun p ↦ p.1 < t + 1) from Nat.lt_succ_self t))
lemma initRaw_measurable_past (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (t : ℕ) :
    Measurable[banditPastSigma src t] src.initRaw :=
  (measurable_iff_comap_le (m₁ := banditNoiseSigma src.initRaw src.compSeed src.sample src.dir
    none).mpr le_rfl).mono (le_biSup (banditNoiseSigma src.initRaw src.compSeed src.sample src.dir)
      (show Option.elim (none : Option (ℕ × (Fin n ⊕ Fin n ⊕ Fin n))) True (fun p ↦ p.1 < t) from
        trivial)) le_rfl
lemma compSeed_measurable_step (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (t : ℕ) (i : Fin n) :
    Measurable[banditStepSigma src t] (src.compSeed t i) :=
  (measurable_iff_comap_le (m₁ := banditNoiseSigma src.initRaw src.compSeed src.sample src.dir
    (some (t, Sum.inl i))).mpr le_rfl).mono (le_sup_of_le_right (le_iSup (fun j ↦
      banditNoiseSigma src.initRaw src.compSeed src.sample src.dir (some (t, Sum.inl j))) i)) le_rfl
private lemma indep_noise_of_notMem (src : BanditStochasticSource P Γ ν y₀ r ζ Ω)
    (k₀ : Option (ℕ × (Fin n ⊕ Fin n ⊕ Fin n)))
    (T : Set (Option (ℕ × (Fin n ⊕ Fin n ⊕ Fin n)))) (hk₀ : k₀ ∉ T) :
    Indep (banditNoiseSigma src.initRaw src.compSeed src.sample src.dir k₀)
      (⨆ k ∈ T, banditNoiseSigma src.initRaw src.compSeed src.sample src.dir k) src.prob :=
  indep_of_indep_of_le (indep_iSup_of_disjoint (banditNoiseSigma_le src) src.indep
    (Set.disjoint_singleton_left.mpr hk₀)) (le_biSup _ (Set.mem_singleton k₀)) le_rfl
lemma indep_compSeed_banditPastSigma (src : BanditStochasticSource P Γ ν y₀ r ζ Ω)
    (t : ℕ) (i : Fin n) : Indep (MeasurableSpace.comap (src.compSeed t i) inferInstance)
      (banditPastSigma src t) src.prob :=
  indep_noise_of_notMem src (some (t, Sum.inl i)) _ (Nat.lt_irrefl t)
lemma indep_sample_banditStepSigma_sup_dir (src : BanditStochasticSource P Γ ν y₀ r ζ Ω)
    (t : ℕ) (i : Fin n) : Indep (MeasurableSpace.comap (src.sample t i) inferInstance)
      (banditStepSigma src t ⊔ MeasurableSpace.comap (src.dir t i) inferInstance) src.prob := by
  let m := banditNoiseSigma src.initRaw src.compSeed src.sample src.dir
  let T : Set (Option (ℕ × (Fin n ⊕ Fin n ⊕ Fin n))) :=
    { k | Option.elim k True (fun p ↦ p.1 < t) } ∪
      Set.range (fun j : Fin n ↦ some (t, Sum.inl j)) ∪ {some (t, Sum.inr (Sum.inr i))}
  have hk₀ : some (t, Sum.inr (Sum.inl i)) ∉ T := by
    rintro ((ht | ⟨_, hj⟩) | h) <;> [exact Nat.lt_irrefl t ht; cases hj; cases h]
  exact indep_of_indep_of_le (indep_noise_of_notMem src _ T hk₀) le_rfl
    (sup_le (sup_le (iSup₂_le fun k hk ↦ le_biSup m (show k ∈ T from Or.inl (Or.inl hk)))
      (iSup_le fun j ↦ le_biSup m (show _ ∈ T from Or.inl (Or.inr ⟨j, rfl⟩))))
      (le_biSup m (show _ ∈ T from Or.inr rfl)))
lemma indep_dir_banditStepSigma_sup_sample (src : BanditStochasticSource P Γ ν y₀ r ζ Ω)
    (t : ℕ) (i : Fin n) : Indep (MeasurableSpace.comap (src.dir t i) inferInstance)
      (banditStepSigma src t ⊔
        ⨆ j : Fin n, MeasurableSpace.comap (src.sample t j) inferInstance) src.prob := by
  let m := banditNoiseSigma src.initRaw src.compSeed src.sample src.dir
  let T : Set (Option (ℕ × (Fin n ⊕ Fin n ⊕ Fin n))) :=
    { k | Option.elim k True (fun p ↦ p.1 < t) } ∪
      Set.range (fun j : Fin n ↦ some (t, Sum.inl j)) ∪
      Set.range (fun j : Fin n ↦ some (t, Sum.inr (Sum.inl j)))
  have hk₀ : some (t, Sum.inr (Sum.inr i)) ∉ T := by
    rintro ((ht | ⟨_, hj⟩) | ⟨_, hj⟩) <;> [exact Nat.lt_irrefl t ht; cases hj; cases hj]
  exact indep_of_indep_of_le (indep_noise_of_notMem src _ T hk₀) le_rfl
    (sup_le (sup_le (iSup₂_le fun k hk ↦ le_biSup m (show k ∈ T from Or.inl (Or.inl hk)))
      (iSup_le fun j ↦ le_biSup m (show _ ∈ T from Or.inl (Or.inr ⟨j, rfl⟩))))
      (iSup_le fun j ↦ le_biSup m (show _ ∈ T from Or.inr ⟨j, rfl⟩)))
end BanditFiltration

section CanonicalSource
universe u₁ u₂
/-- Coordinate space at noise index `k` for `Measure.infinitePi`. -/
@[reducible] def BanditCoordSpace (n d : ℕ) (Γ : Type u₂) (Ξ : Fin n → Type u₁) :
    Option (ℕ × (Fin n ⊕ Fin n ⊕ Fin n)) → Type (max u₁ u₂)
  | none => ULift.{max u₁ u₂, 0} (PrimalVec n d) | some (_, Sum.inl _) => ULift.{u₁, u₂} Γ
  | some (_, Sum.inr (Sum.inl i)) => ULift.{u₂, u₁} (Ξ i)
  | some (_, Sum.inr (Sum.inr _)) =>
      ULift.{max u₁ u₂, 0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
@[reducible] instance BanditCoordSpace.instMeasurableSpace (n d : ℕ) (Γ : Type u₂)
    (Ξ : Fin n → Type u₁) [MeasurableSpace Γ] [∀ i, MeasurableSpace (Ξ i)] :
    ∀ k, MeasurableSpace (BanditCoordSpace n d Γ Ξ k)
  | none => ULift.instMeasurableSpace | some (_, Sum.inl _) => ULift.instMeasurableSpace
  | some (_, Sum.inr (Sum.inl _)) => ULift.instMeasurableSpace
  | some (_, Sum.inr (Sum.inr _)) => ULift.instMeasurableSpace
/-- Coordinate probability measures on `BanditCoordSpace`. -/
noncomputable def canonicalBanditMeasure {n d : ℕ} {G : SimpleGraph (Fin n)}
    {Ξ : Fin n → Type u₁} [∀ i, MeasurableSpace (Ξ i)] (P : MultiTaskProblem n d G Ξ)
    (Γ : Type u₂) [MeasurableSpace Γ] (ν : Measure Γ) (y₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ k, Measure (BanditCoordSpace n d Γ Ξ k)
  | none => (Measure.dirac (stackConst y₀)).map ULift.up | some (_, Sum.inl _) => ν.map ULift.up
  | some (_, Sum.inr (Sum.inl i)) => (P.sampleLaw i).map ULift.up
  | some (_, Sum.inr (Sum.inr _)) => (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map ULift.up
private lemma isProb_map_ulift {α : Type u₁} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.map (ULift.up : α → ULift.{u₂, u₁} α)) :=
  ⟨by change (μ.map (MeasurableEquiv.ulift.{u₁, u₂}.symm : α → ULift.{u₂, u₁} α)) .univ = 1
      rw [Measure.map_apply MeasurableEquiv.ulift.{u₁, u₂}.symm.measurable .univ]; simp⟩
lemma canonicalBanditMeasure_isProbabilityMeasure {n d : ℕ} {G : SimpleGraph (Fin n)}
    {Ξ : Fin n → Type u₁} [∀ i, MeasurableSpace (Ξ i)] {P : MultiTaskProblem n d G Ξ}
    (hd : 1 ≤ d) (hReg : IsRegularProblem P) {Γ : Type u₂} [MeasurableSpace Γ]
    {ν : Measure Γ} (hν : IsProbabilityMeasure ν) (y₀ : EuclideanSpace ℝ (Fin d))
    (k : Option (ℕ × (Fin n ⊕ Fin n ⊕ Fin n))) :
    IsProbabilityMeasure (canonicalBanditMeasure P Γ ν y₀ k) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rcases k with _ | ⟨_, _ | i | _⟩
  · exact isProb_map_ulift.{0, max u₁ u₂} (Measure.dirac (stackConst y₀))
  · exact isProb_map_ulift.{u₂, u₁} ν
  · have : IsProbabilityMeasure (P.sampleLaw i) := hReg.1 i
    exact isProb_map_ulift.{u₁, u₂} (P.sampleLaw i)
  · exact isProb_map_ulift.{0, max u₁ u₂} (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
lemma map_equiv_infinitePi {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (k : ι) {α : Type*}
    [MeasurableSpace α] (e : X k ≃ᵐ α) (ν₀ : Measure α) (hμk : μ k = ν₀.map e.symm) :
    (Measure.infinitePi μ).map (fun ω ↦ e (ω k)) = ν₀ := by
  change (Measure.infinitePi μ).map ((e : X k → α) ∘ (fun ω ↦ ω k)) = ν₀
  rw [← Measure.map_map e.measurable (measurable_pi_apply k), Measure.infinitePi_map_eval _ k, hμk,
    Measure.map_map e.measurable e.symm.measurable,
    show (e : X k → α) ∘ (e.symm : α → X k) = id from by ext x; simp, Measure.map_id]
/-- Canonical construction of `BanditStochasticSource` on the infinite product space. -/
noncomputable def mkCanonicalBanditSource {n d : ℕ} {G : SimpleGraph (Fin n)}
    {Ξ : Fin n → Type u₁} [∀ i, MeasurableSpace (Ξ i)] {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hd : 1 ≤ d) (hA1 : AssumpA1 P R) {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ}
    (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
    {Γ : Type u₂} [MeasurableSpace Γ] {ν : Measure Γ} (hν : IsProbabilityMeasure ν) :
    BanditStochasticSource P Γ ν y₀ r ζ (∀ k, BanditCoordSpace n d Γ Ξ k) :=
  have : ∀ k, IsProbabilityMeasure (canonicalBanditMeasure P Γ ν y₀ k) :=
    canonicalBanditMeasure_isProbabilityMeasure hd hReg hν y₀
  { prob := Measure.infinitePi (canonicalBanditMeasure P Γ ν y₀), isProb := inferInstance
    initRaw ω := Optimization.metricProj (primalSet (shrunkSet P.domain y₀ r ζ))
      (ULift.down (ω none))
    compSeed t i ω := ULift.down (ω (some (t, Sum.inl i)))
    sample t i ω := ULift.down (ω (some (t, Sum.inr (Sum.inl i))))
    dir t i ω := ULift.down (ω (some (t, Sum.inr (Sum.inr i))))
    initRaw_mem ω := Optimization.metricProj_mem (nonempty_primalSet_shrunkSet hA5)
      (isClosed_primalSet_shrunkSet hA1 y₀ r ζ) (convex_primalSet_shrunkSet hA1 y₀ r ζ) _
    initRaw_meas := (Optimization.continuous_metricProj _).measurable.comp
      (MeasurableEquiv.ulift.measurable.comp (measurable_pi_apply none))
    compSeed_meas t i := MeasurableEquiv.ulift.measurable.comp
      (measurable_pi_apply (some (t, Sum.inl i)))
    sample_meas t i := MeasurableEquiv.ulift.measurable.comp
      (measurable_pi_apply (some (t, Sum.inr (Sum.inl i))))
    dir_meas t i := MeasurableEquiv.ulift.measurable.comp
      (measurable_pi_apply (some (t, Sum.inr (Sum.inr i))))
    compSeed_law t i := map_equiv_infinitePi (canonicalBanditMeasure P Γ ν y₀)
      (some (t, Sum.inl i)) MeasurableEquiv.ulift ν rfl
    sample_law t i := map_equiv_infinitePi (canonicalBanditMeasure P Γ ν y₀)
      (some (t, Sum.inr (Sum.inl i))) MeasurableEquiv.ulift (P.sampleLaw i) rfl
    dir_law t i := map_equiv_infinitePi (canonicalBanditMeasure P Γ ν y₀)
      (some (t, Sum.inr (Sum.inr i))) MeasurableEquiv.ulift
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) rfl
    indep := by
      have hind := (ProbabilityTheory.iIndepFun_infinitePi
        (P := canonicalBanditMeasure P Γ ν y₀) (X := fun _ x ↦ x) fun _ ↦ measurable_id).iIndep
      refine ProbabilityTheory.iIndep_of_iIndep_of_le hind fun k ↦ ?_
      rcases k with _ | ⟨t, i | i | i⟩
      · exact MeasurableSpace.comap_comp.symm.trans_le (MeasurableSpace.comap_mono
          ((Optimization.continuous_metricProj _).measurable.comp
            MeasurableEquiv.ulift.measurable).comap_le)
      all_goals
        exact MeasurableSpace.comap_comp.symm.trans_le
          (MeasurableSpace.comap_mono MeasurableEquiv.ulift.measurable.comap_le) }
/-- Concrete non-vacuous witness instantiating `BanditStochasticSource` on `qcqpWitnessProblem`
and `randCoordComp 2` with `uniformFinMeasure 2`. -/
theorem exists_banditStochasticSource_qcqpWitness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω), Nonempty (BanditStochasticSource qcqpWitnessProblem
      (Fin 2) (uniformFinMeasure 2) 0 2 (1 / 2) Ω) := by
  obtain ⟨_, hReg, hA1, _, _, _, hA5, _, hComp⟩ := qcqpWitnessProblem_joint_witness
  have hν := (isCompressionOp_def (uniformFinMeasure 2) (1 / 2) (randCoordComp 2)).1 hComp |>.1
  exact ⟨∀ k, BanditCoordSpace 2 2 (Fin 2) (fun _ ↦ Unit) k, inferInstance,
    ⟨mkCanonicalBanditSource (by norm_num : 1 ≤ 2) hA1 hA5 hReg hν⟩⟩
end CanonicalSource
end StochasticSource

/-! ### 4. Bandit Gradient Estimate, Modified Lagrangian, and Surrogate -/

section LagrangianAndSurrogate

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]

/-- Two-point bandit gradient estimate `p^{(t)}`. -/
noncomputable def banditGradEst (P : MultiTaskProblem n d G Ξ) (ζ : ℝ)
    (u : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ i, Ξ i) (x : PrimalVec n d) (lam : DualVec G) : PrimalVec n d :=
  WithLp.toLp 2 fun i ↦ ((d : ℝ) / (2 * ζ)) • ((P.cost i (x i + ζ •
      (u i : EuclideanSpace ℝ (Fin d))) (ξ i) - P.cost i (x i - ζ •
        (u i : EuclideanSpace ℝ (Fin d))) (ξ i)) • (u i : EuclideanSpace ℝ (Fin d))) +
    (2 : ℝ) • ∑ e : DirEdge G,
      if e.src = i then lam e • gradient (fun z ↦ P.constr e z (x e.dst)) (x i) else 0
theorem banditGradEst_def (P : MultiTaskProblem n d G Ξ) (ζ : ℝ)
    (u : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (ξ : ∀ i, Ξ i)
    (x : PrimalVec n d) (lam : DualVec G) : banditGradEst P ζ u ξ x lam = WithLp.toLp 2 fun i ↦
      ((d : ℝ) / (2 * ζ)) • ((P.cost i (x i + ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i) -
          P.cost i (x i - ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i)) •
            (u i : EuclideanSpace ℝ (Fin d))) + (2 : ℝ) • ∑ e : DirEdge G,
        if e.src = i then lam e • gradient (fun z ↦ P.constr e z (x e.dst)) (x i) else 0 := rfl
@[simp, grind =] theorem banditGradEst_apply (P : MultiTaskProblem n d G Ξ) (ζ : ℝ)
    (u : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (ξ : ∀ i, Ξ i)
    (x : PrimalVec n d) (lam : DualVec G) (i : Fin n) : banditGradEst P ζ u ξ x lam i =
      ((d : ℝ) / (2 * ζ)) • ((P.cost i (x i + ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i) -
          P.cost i (x i - ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i)) •
            (u i : EuclideanSpace ℝ (Fin d))) + (2 : ℝ) • ∑ e : DirEdge G,
        if e.src = i then lam e • gradient (fun z ↦ P.constr e z (x e.dst)) (x i) else 0 := rfl
/-- Global continuity of `z ↦ P.cost i (Optimization.metricProj P.domain z) ξ` under `A.1` and
regularity. -/
theorem continuous_cost_metricProj {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hReg : IsRegularProblem P) (i : Fin n) (ξ : Ξ i) :
    Continuous (fun z ↦ P.cost i (Optimization.metricProj P.domain z) ξ) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (hReg.2.2.1 i ξ _ (Optimization.metricProj_mem hA1.1 hA1.2.1 hA1.2.2.1 z)).continuousAt.comp
      (Optimization.continuous_metricProj P.domain).continuousAt
/-- On `shrunkSet P.domain y₀ r ζ`, smoothing `P.cost i (metricProj P.domain z) ξ` agrees
identically with smoothing `P.cost i z ξ`. -/
theorem ballSmoothedFun_cost_metricProj_eq {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} (hA5 : AssumpA5 P y₀ r)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) (i : Fin n) (ξ : Ξ i) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ shrunkSet P.domain y₀ r ζ) :
    NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) ξ) y =
      NonsmoothOptimization.ballSmoothedFun ζ (fun z ↦ P.cost i z ξ) y := by
  rw [NonsmoothOptimization.ballSmoothedFun_def, NonsmoothOptimization.ballSmoothedFun_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1] with u hu
  rw [Optimization.metricProj_eq_self (add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr hy
    (by simpa only [mem_closedBall_zero_iff] using hu))]
/-- Regularized smoothed Lagrangian `\widetilde{\mathcal{L}}(x, λ)` for bandit feedback. -/
noncomputable def banditLagrangian (P : MultiTaskProblem n d G Ξ) (δ η ζ : ℝ)
    (ξ : ∀ i, Ξ i) (x : PrimalVec n d) (lam : DualVec G) : ℝ :=
  (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
    (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (ξ i)) (x i)) +
    ∑ e : DirEdge G, (lam e * P.constr e (x e.src) (x e.dst) - (δ * η / 2) * lam e ^ 2)
theorem banditLagrangian_def (P : MultiTaskProblem n d G Ξ) (δ η ζ : ℝ) (ξ : ∀ i, Ξ i)
    (x : PrimalVec n d) (lam : DualVec G) : banditLagrangian P δ η ζ ξ x lam =
      (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (ξ i)) (x i)) +
        ∑ e : DirEdge G, (lam e * P.constr e (x e.src) (x e.dst) - (δ * η / 2) * lam e ^ 2) :=
  rfl
/-- Primal gradient `\nabla_x \widetilde{\mathcal{L}}(x, λ)`. -/
noncomputable def primalGradBanditL (P : MultiTaskProblem n d G Ξ) (ζ : ℝ)
    (ξ : ∀ i, Ξ i) (x : PrimalVec n d) (lam : DualVec G) : PrimalVec n d :=
  WithLp.toLp 2 fun i ↦ gradient (NonsmoothOptimization.ballSmoothedFun ζ
      (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (ξ i))) (x i) +
      ∑ e : DirEdge G,
        ((if e.src = i then lam e • gradient (fun z ↦ P.constr e z (x e.dst)) (x i) else 0) +
         (if e.dst = i then lam e • gradient (fun z ↦ P.constr e (x e.src) z) (x i) else 0))
theorem primalGradBanditL_def (P : MultiTaskProblem n d G Ξ) (ζ : ℝ) (ξ : ∀ i, Ξ i)
    (x : PrimalVec n d) (lam : DualVec G) :
    primalGradBanditL P ζ ξ x lam = WithLp.toLp 2 fun i ↦ gradient
      (NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (ξ i))) (x i) +
        ∑ e : DirEdge G,
          ((if e.src = i then lam e • gradient (fun z ↦ P.constr e z (x e.dst)) (x i) else 0) +
           (if e.dst = i then lam e • gradient (fun z ↦ P.constr e (x e.src) z) (x i)
            else 0)) := rfl
@[simp, grind =] theorem primalGradBanditL_apply (P : MultiTaskProblem n d G Ξ) (ζ : ℝ)
    (ξ : ∀ i, Ξ i) (x : PrimalVec n d) (lam : DualVec G) (i : Fin n) :
    primalGradBanditL P ζ ξ x lam i = gradient (NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (ξ i))) (x i) +
        ∑ e : DirEdge G,
          ((if e.src = i then lam e • gradient (fun z ↦ P.constr e z (x e.dst)) (x i) else 0) +
           (if e.dst = i then lam e • gradient (fun z ↦ P.constr e (x e.src) z) (x i)
            else 0)) := rfl
/-- Under symmetry of constraints and multipliers, `primalGradBanditL` simplifies to factor `2`. -/
theorem primalGradBanditL_eq_of_symm {P : MultiTaskProblem n d G Ξ}
    (hSymm : IsSymmetricConstr P) (ζ : ℝ) (ξ : ∀ i, Ξ i) (x : PrimalVec n d)
    {lam : DualVec G} (hlam : ∀ e : DirEdge G, lam e.swap = lam e) (i : Fin n) :
    primalGradBanditL P ζ ξ x lam i = gradient (NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (ξ i))) (x i) +
        (2 : ℝ) • ∑ e : DirEdge G,
          if e.src = i then lam e • gradient (fun z ↦ P.constr e z (x e.dst)) (x i) else 0 := by
  rw [primalGradBanditL_apply, Finset.sum_add_distrib]
  have hsecond : (∑ e : DirEdge G, if e.dst = i then
      lam e • gradient (fun z ↦ P.constr e (x e.src) z) (x i) else 0) =
      ∑ e : DirEdge G, if e.src = i then
        lam e • gradient (fun z ↦ P.constr e z (x e.dst)) (x i) else 0 := by
    refine Fintype.sum_equiv ⟨DirEdge.swap, DirEdge.swap, DirEdge.swap_swap, DirEdge.swap_swap⟩
      _ _ fun e ↦ ?_
    dsimp only [Equiv.coe_fn_mk]; rw [DirEdge.src_swap, DirEdge.dst_swap, hlam e,
      ← gradient_constr_swap_right hSymm e.swap (x i) (x e.src), DirEdge.swap_swap]
  rw [hsecond, ← two_smul ℝ]
/-- Dual gradient `\nabla_λ \widetilde{\mathcal{L}}(x, λ) = g(x) - δ η λ`. -/
noncomputable def dualGradBanditL (P : MultiTaskProblem n d G Ξ) (δ η : ℝ)
    (x : PrimalVec n d) (lam : DualVec G) : DualVec G :=
  WithLp.toLp 2 fun e ↦ P.constr e (x e.src) (x e.dst) - (δ * η) * lam e
theorem dualGradBanditL_def (P : MultiTaskProblem n d G Ξ) (δ η : ℝ) (x : PrimalVec n d)
    (lam : DualVec G) : dualGradBanditL P δ η x lam =
      WithLp.toLp 2 fun e ↦ P.constr e (x e.src) (x e.dst) - (δ * η) * lam e := rfl
@[simp, grind =] theorem dualGradBanditL_apply (P : MultiTaskProblem n d G Ξ) (δ η : ℝ)
    (x : PrimalVec n d) (lam : DualVec G) (e : DirEdge G) :
    dualGradBanditL P δ η x lam e = P.constr e (x e.src) (x e.dst) - (δ * η) * lam e := rfl
/-- Linearized surrogate `\mathcal{H}_t(x, λ)`. -/
noncomputable def banditSurrogate (P : MultiTaskProblem n d G Ξ) (δ η ζ : ℝ)
    (pVal : PrimalVec n d) (ξ : ∀ i, Ξ i) (x₀ : PrimalVec n d) (lam₀ : DualVec G)
    (x : PrimalVec n d) (lam : DualVec G) : ℝ :=
  banditLagrangian P δ η ζ ξ x lam + ⟪pVal - primalGradBanditL P ζ ξ x₀ lam₀, x⟫_ℝ
theorem banditSurrogate_def (P : MultiTaskProblem n d G Ξ) (δ η ζ : ℝ) (pVal : PrimalVec n d)
    (ξ : ∀ i, Ξ i) (x₀ : PrimalVec n d) (lam₀ : DualVec G) (x : PrimalVec n d)
    (lam : DualVec G) : banditSurrogate P δ η ζ pVal ξ x₀ lam₀ x lam =
      banditLagrangian P δ η ζ ξ x lam + ⟪pVal - primalGradBanditL P ζ ξ x₀ lam₀, x⟫_ℝ := rfl
theorem banditSurrogate_sub_eq (P : MultiTaskProblem n d G Ξ) (δ η ζ : ℝ) (pVal : PrimalVec n d)
    (ξ : ∀ i, Ξ i) (x₀ : PrimalVec n d) (lam₀ : DualVec G) (xStar : PrimalVec n d)
    (lam : DualVec G) : banditSurrogate P δ η ζ pVal ξ x₀ lam₀ x₀ lam -
        banditSurrogate P δ η ζ pVal ξ x₀ lam₀ xStar lam₀ =
      (banditLagrangian P δ η ζ ξ x₀ lam - banditLagrangian P δ η ζ ξ xStar lam₀) +
        ⟪pVal - primalGradBanditL P ζ ξ x₀ lam₀, x₀ - xStar⟫_ℝ := by
  simp only [banditSurrogate_def, inner_sub_right]; ring
/-- Primal gradient of `banditLagrangian` at `x ∈ primalSet P.domain`. -/
theorem hasGradientAt_banditLagrangian_primal {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hReg : IsRegularProblem P) (δ η : ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (ξ : ∀ i, Ξ i) {x : PrimalVec n d} (hx : x ∈ primalSet P.domain) (lam : DualVec G) :
    HasGradientAt (fun x' ↦ banditLagrangian P δ η ζ ξ x' lam)
      (primalGradBanditL P ζ ξ x lam) x := by
  let proj (i : Fin n) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) i
  have hcost (i : Fin n) : HasFDerivAt
      (fun x' ↦ NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (ξ i)) (x' i))
      ((InnerProductSpace.toDual ℝ _ (gradient (NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (ξ i))) (x i))).comp
          (proj i)) x := by
    have hg := NonsmoothOptimization.hasGradientAt_ballSmoothedFun_onePoint_of_continuous
      (continuous_cost_metricProj hA1 hReg i (ξ i)) hζ (x i)
    rw [← hg.gradient] at hg; exact hg.hasFDerivAt.comp x (proj i).hasFDerivAt
  let pairMap (e : DirEdge G) : PrimalVec n d →L[ℝ] PairVec d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp ((proj e.src).prod (proj e.dst))
  have hconstr (e : DirEdge G) : HasFDerivAt
      (fun x' ↦ lam e * P.constr e (x' e.src) (x' e.dst) - (δ * η / 2) * lam e ^ 2)
      (lam e • ((InnerProductSpace.toDual ℝ (PairVec d) (gradient
        (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (x e.src, x e.dst)))).comp
          (pairMap e))) x := by
    have hd := (hReg.2.2.2.2 e (x e.src) (hx e.src) (x e.dst) (hx e.dst)).hasFDerivAt
    rw [← toDual_gradient] at hd
    exact ((hd.comp x (pairMap e).hasFDerivAt).const_mul (lam e)).sub_const
      ((δ * η / 2) * lam e ^ 2)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hcost i).add
    (HasFDerivAt.sum (u := Finset.univ) fun e _ ↦ hconstr e)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun x' ↦ by simp [banditLagrangian])
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, proj, PiLp.proj_apply, pairMap,
    ContinuousLinearMap.prod_apply]
  change (∑ i : Fin n, ⟪gradient (NonsmoothOptimization.ballSmoothedFun ζ
      (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (ξ i))) (x i), v i⟫_ℝ) +
      ∑ e : DirEdge G, lam e * ⟪gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd)
        (WithLp.toLp 2 (x e.src, x e.dst)), (WithLp.toLp 2 (v e.src, v e.dst) : PairVec d)⟫_ℝ =
      ⟪primalGradBanditL P ζ ξ x lam, v⟫_ℝ
  rw [PiLp.inner_apply]
  have hpair (e : DirEdge G) : lam e * ⟪gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd)
      (WithLp.toLp 2 (x e.src, x e.dst)), (WithLp.toLp 2 (v e.src, v e.dst) : PairVec d)⟫_ℝ =
      lam e * ⟪gradient (fun z ↦ P.constr e z (x e.dst)) (x e.src), v e.src⟫_ℝ +
        lam e * ⟪gradient (fun z ↦ P.constr e (x e.src) z) (x e.dst), v e.dst⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    change lam e * (⟪(gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd)
        (WithLp.toLp 2 (x e.src, x e.dst))).fst, v e.src⟫_ℝ + ⟪(gradient (fun z : PairVec d ↦
        P.constr e z.fst z.snd) (WithLp.toLp 2 (x e.src, x e.dst))).snd, v e.dst⟫_ℝ) = _
    rw [gradient_constr_fst hReg e (hx e.src) (hx e.dst),
      gradient_constr_snd hReg e (hx e.src) (hx e.dst), mul_add]
  have hsplit (i : Fin n) : ⟪primalGradBanditL P ζ ξ x lam i, v i⟫_ℝ =
      ⟪gradient (NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (ξ i))) (x i), v i⟫_ℝ +
        ((∑ e : DirEdge G, if e.src = i then
          lam e * ⟪gradient (fun z ↦ P.constr e z (x e.dst)) (x i), v i⟫_ℝ else 0) +
        (∑ e : DirEdge G, if e.dst = i then
          lam e * ⟪gradient (fun z ↦ P.constr e (x e.src) z) (x i), v i⟫_ℝ else 0)) := by
    simp only [primalGradBanditL_apply, inner_add_left, sum_inner, Finset.sum_add_distrib]
    congr 1; congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_ <;>
      · split_ifs <;> simp [real_inner_smul_left]
  simp_rw [hpair, Finset.sum_add_distrib, hsplit, Finset.sum_add_distrib]
  rw [show (∑ i : Fin n, ∑ e : DirEdge G, if e.src = i then
      lam e * ⟪gradient (fun z ↦ P.constr e z (x e.dst)) (x i), v i⟫_ℝ else 0) =
      ∑ e : DirEdge G, lam e * ⟪gradient (fun z ↦ P.constr e z (x e.dst)) (x e.src), v e.src⟫_ℝ
    from by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦
      (Finset.sum_eq_single_of_mem e.src (Finset.mem_univ _) fun i _ hi ↦
        ite_eq_right hi.symm).trans (ite_eq_left rfl),
    show (∑ i : Fin n, ∑ e : DirEdge G, if e.dst = i then
      lam e * ⟪gradient (fun z ↦ P.constr e (x e.src) z) (x i), v i⟫_ℝ else 0) =
      ∑ e : DirEdge G, lam e * ⟪gradient (fun z ↦ P.constr e (x e.src) z) (x e.dst), v e.dst⟫_ℝ
    from by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦
      (Finset.sum_eq_single_of_mem e.dst (Finset.mem_univ _) fun i _ hi ↦
        ite_eq_right hi.symm).trans (ite_eq_left rfl)]
/-- Dual gradient of `banditLagrangian` at any `(x, lam)`. -/
theorem hasGradientAt_banditLagrangian_dual (P : MultiTaskProblem n d G Ξ) (δ η ζ : ℝ)
    (ξ : ∀ i, Ξ i) (x : PrimalVec n d) (lam : DualVec G) :
    HasGradientAt (fun lam' ↦ banditLagrangian P δ η ζ ξ x lam')
      (dualGradBanditL P δ η x lam) lam := by
  let proj (e : DirEdge G) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : DirEdge G ↦ ℝ) e
  have hterm (e : DirEdge G) : HasFDerivAt
      (fun lam' : DualVec G ↦ lam' e * P.constr e (x e.src) (x e.dst) - (δ * η / 2) * lam' e ^ 2)
      ((P.constr e (x e.src) (x e.dst) - (δ * η) * lam e) • (proj e)) lam :=
    (((((proj e).hasFDerivAt (x := lam)).mul_const (P.constr e (x e.src) (x e.dst))).sub
      ((((proj e).hasFDerivAt (x := lam)).pow 2).const_mul (δ * η / 2))).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [proj]; ring))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_const (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
      (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (ξ i)) (x i)) lam).add
      (HasFDerivAt.sum (u := Finset.univ) fun e _ ↦ hterm e)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun lam' ↦ by simp [banditLagrangian])
  simp only [zero_add, sum_apply, smul_apply, proj, PiLp.proj_apply, smul_eq_mul]
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun e _ ↦ by simp [RCLike.inner_apply, conj_trivial]; ring
/-- Primal convexity of `banditLagrangian` on `primalSet (shrunkSet P.domain y₀ r ζ)`. -/
theorem convexOn_banditLagrangian_primal {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} (hA5 : AssumpA5 P y₀ r)
    (hA2 : AssumpA2 P) (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) (δ η : ℝ)
    (ξ : ∀ i, Ξ i) {lam : DualVec G} (hlam : lam ∈ DualNonneg G) :
    ConvexOn ℝ (primalSet (shrunkSet P.domain y₀ r ζ))
      (fun x ↦ banditLagrangian P δ η ζ ξ x lam) := by
  refine ⟨convex_primalSet_shrunkSet hA1 y₀ r ζ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ primalSet (shrunkSet P.domain y₀ r ζ) :=
    convex_primalSet_shrunkSet hA1 y₀ r ζ hx hy ha hb hab
  dsimp only [banditLagrangian_def]; simp only [smul_eq_mul, mul_add, Finset.mul_sum]
  simp_rw [ballSmoothedFun_cost_metricProj_eq hA1 hA5 hζ0 hζr _ _ (hxy _),
    ballSmoothedFun_cost_metricProj_eq hA1 hA5 hζ0 hζr _ _ (hx _),
    ballSmoothedFun_cost_metricProj_eq hA1 hA5 hζ0 hζr _ _ (hy _)]
  calc (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ (fun z ↦ P.cost i z (ξ i))
        ((a • x + b • y) i)) +
      ∑ e : DirEdge G, (lam e * P.constr e ((a • x + b • y) e.src) ((a • x + b • y) e.dst) -
        (δ * η / 2) * lam e ^ 2)
    ≤ (∑ i : Fin n, (a * NonsmoothOptimization.ballSmoothedFun ζ (fun z ↦ P.cost i z (ξ i)) (x i) +
        b * NonsmoothOptimization.ballSmoothedFun ζ (fun z ↦ P.cost i z (ξ i)) (y i))) +
      ∑ e : DirEdge G, (a * (lam e * P.constr e (x e.src) (x e.dst) - (δ * η / 2) * lam e ^ 2) +
        b * (lam e * P.constr e (y e.src) (y e.dst) - (δ * η / 2) * lam e ^ 2)) := by
        refine add_le_add (Finset.sum_le_sum fun i _ ↦ (convexOn_ballSmoothedFun_shrunkSet hA1 hA5
          hA2 hReg hζ0 hζr i (ξ i)).2 (hx i) (hy i) ha hb hab) (Finset.sum_le_sum fun e _ ↦ ?_)
        have hsub := shrunkSet_subset hA1 hA5 hζ0 hζr
        have hconv_g := (hA2.2 e).2 (x := WithLp.toLp 2 (x e.src, x e.dst)) ⟨hsub (hx e.src),
          hsub (hx e.dst)⟩ (y := WithLp.toLp 2 (y e.src, y e.dst)) ⟨hsub (hy e.src),
          hsub (hy e.dst)⟩ ha hb hab
        rw [show (a • (WithLp.toLp 2 (x e.src, x e.dst) : PairVec d) +
            b • WithLp.toLp 2 (y e.src, y e.dst)) =
            WithLp.toLp 2 ((a • x + b • y) e.src, (a • x + b • y) e.dst) from rfl] at hconv_g
        simp only [smul_eq_mul, WithLp.fst, WithLp.snd] at hconv_g
        have h1 := mul_le_mul_of_nonneg_left hconv_g (hlam e)
        have h2 : a * ((δ * η / 2) * lam e ^ 2) + b * ((δ * η / 2) * lam e ^ 2) =
            (δ * η / 2) * lam e ^ 2 := by rw [← add_mul, hab, one_mul]
        linarith
    _ = _ := by simp only [Finset.sum_add_distrib]; ring
/-- Dual concavity of `banditLagrangian` on `Set.univ` whenever `0 ≤ δ * η`. -/
theorem concaveOn_banditLagrangian_dual (P : MultiTaskProblem n d G Ξ) {δ η : ℝ}
    (hδη : 0 ≤ δ * η) (ζ : ℝ) (ξ : ∀ i, Ξ i) (x : PrimalVec n d) :
    ConcaveOn ℝ Set.univ (fun lam ↦ banditLagrangian P δ η ζ ξ x lam) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  simp only [banditLagrangian, smul_eq_mul, mul_add, Finset.mul_sum]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun i _ ↦ by rw [← add_mul, hab, one_mul]]
  refine add_le_add_right (Finset.sum_le_sum fun e _ ↦ ?_) _
  have hsq : (a * lam₁ e + b * lam₂ e) ^ 2 ≤ a * lam₁ e ^ 2 + b * lam₂ e ^ 2 := by
    have : a * lam₁ e ^ 2 + b * lam₂ e ^ 2 - (a * lam₁ e + b * lam₂ e) ^ 2 =
        a * b * (lam₁ e - lam₂ e) ^ 2 := by
      rw [← mul_one (a * lam₁ e ^ 2 + b * lam₂ e ^ 2)]; linear_combination -(a * lam₁ e ^ 2 +
        b * lam₂ e ^ 2) * hab
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (lam₁ e - lam₂ e))]
  change _ ≤ (a * lam₁ e + b * lam₂ e) * P.constr e (x e.src) (x e.dst) -
      (δ * η / 2) * (a * lam₁ e + b * lam₂ e) ^ 2
  nlinarith
/-- Primal gradient of `banditSurrogate` at `(x₀, lam₀)` equals `pVal`. -/
theorem hasGradientAt_banditSurrogate_primal {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hReg : IsRegularProblem P) (δ η : ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (pVal : PrimalVec n d) (ξ : ∀ i, Ξ i) {x₀ : PrimalVec n d}
    (hx₀ : x₀ ∈ primalSet P.domain) (lam₀ : DualVec G) :
    HasGradientAt (fun x ↦ banditSurrogate P δ η ζ pVal ξ x₀ lam₀ x lam₀) pVal x₀ := by
  have hL := (hasGradientAt_banditLagrangian_primal hA1 hReg δ η hζ ξ hx₀ lam₀).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hL.add ((innerSL ℝ (pVal - primalGradBanditL P ζ ξ x₀ lam₀)).hasFDerivAt
    (x := x₀))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  simp only [add_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, ← inner_add_left,
    add_sub_cancel]
/-- Dual gradient of `banditSurrogate` equals `dualGradBanditL`. -/
theorem hasGradientAt_banditSurrogate_dual (P : MultiTaskProblem n d G Ξ) (δ η ζ : ℝ)
    (pVal : PrimalVec n d) (ξ : ∀ i, Ξ i) (x₀ : PrimalVec n d) (lam₀ : DualVec G)
    (x : PrimalVec n d) (lam : DualVec G) :
    HasGradientAt (fun lam' ↦ banditSurrogate P δ η ζ pVal ξ x₀ lam₀ x lam')
      (dualGradBanditL P δ η x lam) lam :=
  ((hasGradientAt_banditLagrangian_dual P δ η ζ ξ x lam).add_const
    ⟪pVal - primalGradBanditL P ζ ξ x₀ lam₀, x⟫_ℝ).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
/-- Primal convexity of `banditSurrogate` on `primalSet (shrunkSet P.domain y₀ r ζ)`. -/
theorem convexOn_banditSurrogate_primal {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} (hA5 : AssumpA5 P y₀ r)
    (hA2 : AssumpA2 P) (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) (δ η : ℝ)
    (pVal : PrimalVec n d) (ξ : ∀ i, Ξ i) (x₀ : PrimalVec n d) (lam₀ : DualVec G)
    {lam : DualVec G} (hlam : lam ∈ DualNonneg G) :
    ConvexOn ℝ (primalSet (shrunkSet P.domain y₀ r ζ))
      (fun x ↦ banditSurrogate P δ η ζ pVal ξ x₀ lam₀ x lam) := by
  have hL := convexOn_banditLagrangian_primal hA1 hA5 hA2 hReg hζ0 hζr δ η ξ hlam
  refine ⟨hL.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [banditSurrogate_def, smul_eq_mul, inner_add_right, real_inner_smul_right]
  have hL2 := hL.2 hx hy ha hb hab; simp only [smul_eq_mul] at hL2; linarith
/-- Dual concavity of `banditSurrogate` on `Set.univ` whenever `0 ≤ δ * η`. -/
theorem concaveOn_banditSurrogate_dual (P : MultiTaskProblem n d G Ξ) {δ η : ℝ}
    (hδη : 0 ≤ δ * η) (ζ : ℝ) (pVal : PrimalVec n d) (ξ : ∀ i, Ξ i)
    (x₀ : PrimalVec n d) (lam₀ : DualVec G) (x : PrimalVec n d) :
    ConcaveOn ℝ Set.univ (fun lam ↦ banditSurrogate P δ η ζ pVal ξ x₀ lam₀ x lam) := by
  have hL := concaveOn_banditLagrangian_dual P hδη ζ ξ x
  refine ⟨hL.1, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  simp only [banditSurrogate_def, smul_eq_mul]
  have hc : (a + b) * ⟪pVal - primalGradBanditL P ζ ξ x₀ lam₀, x⟫_ℝ =
      ⟪pVal - primalGradBanditL P ζ ξ x₀ lam₀, x⟫_ℝ := by rw [hab, one_mul]
  have hL2 := hL.2 (Set.mem_univ lam₁) (Set.mem_univ lam₂) ha hb hab
  simp only [smul_eq_mul] at hL2; linarith
/-- Single-node unbiasedness of the two-point bandit gradient estimator on `shrunkSet`. -/
theorem integral_banditGradEst_single_eq {P : MultiTaskProblem n d G Ξ} {R : ℝ} (hd : 1 ≤ d)
    (hSymm : IsSymmetricConstr P) (hA1 : AssumpA1 P R) {y₀ : EuclideanSpace ℝ (Fin d)}
    {r ζ : ℝ} (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P) (hζ : 0 < ζ) (hζr : ζ ≤ r)
    {i : Fin n} (ξ : ∀ j, Ξ j) {x : PrimalVec n d}
    (hx : x ∈ primalSet (shrunkSet P.domain y₀ r ζ)) {lam : DualVec G}
    (hlam : ∀ e : DirEdge G, lam e.swap = lam e) :
    ∫ u_i : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (((d : ℝ) / (2 * ζ)) • ((P.cost i (x i + ζ • (u_i : EuclideanSpace ℝ (Fin d))) (ξ i) -
          P.cost i (x i - ζ • (u_i : EuclideanSpace ℝ (Fin d))) (ξ i)) •
            (u_i : EuclideanSpace ℝ (Fin d))) +
          (2 : ℝ) • ∑ e : DirEdge G,
            if e.src = i then lam e • gradient (fun z ↦ P.constr e z (x e.dst)) (x i) else 0)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = primalGradBanditL P ζ ξ x lam i := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hprob := isProbabilityMeasure_uniformSphereMeasure (E := EuclideanSpace ℝ (Fin d))
  let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ P.cost i (Optimization.metricProj P.domain z) (ξ i)
  have hφ : Continuous φ := continuous_cost_metricProj hA1 hReg i (ξ i)
  have htwo_cont : Continuous (fun u_i : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      NonsmoothOptimization.twoPointEstimator φ ζ (x i) (u_i : EuclideanSpace ℝ (Fin d))) := by
    simp only [NonsmoothOptimization.twoPointEstimator_def]
    exact (((hφ.comp (continuous_const.add (continuous_subtype_val.const_smul ζ))).sub
      (hφ.comp (continuous_const.sub (continuous_subtype_val.const_smul ζ)))).smul
      continuous_subtype_val).const_smul ((finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / (2 * ζ))
  have hpt (u_i : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      ((d : ℝ) / (2 * ζ)) • ((P.cost i (x i + ζ • (u_i : EuclideanSpace ℝ (Fin d))) (ξ i) -
        P.cost i (x i - ζ • (u_i : EuclideanSpace ℝ (Fin d))) (ξ i)) •
          (u_i : EuclideanSpace ℝ (Fin d))) =
        NonsmoothOptimization.twoPointEstimator φ ζ (x i) (u_i : EuclideanSpace ℝ (Fin d)) := by
    have hu1 : ‖(u_i : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp u_i.2).le
    simp only [NonsmoothOptimization.twoPointEstimator_def, finrank_euclideanSpace_fin, φ,
      Optimization.metricProj_eq_self (add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ.le hζr
        (hx i) hu1), Optimization.metricProj_eq_self (sub_smul_mem_domain_of_mem_shrunkSet
          hA1 hA5 hζ.le hζr (hx i) hu1), smul_smul]
  obtain ⟨B, hB⟩ := (isCompact_iff_isCompact_univ.1 (isCompact_sphere
    (0 : EuclideanSpace ℝ (Fin d)) 1)).exists_bound_of_continuousOn htwo_cont.continuousOn
  have hint1 : Integrable (fun u_i : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ((d : ℝ) / (2 * ζ)) • ((P.cost i (x i + ζ • (u_i : EuclideanSpace ℝ (Fin d))) (ξ i) -
        P.cost i (x i - ζ • (u_i : EuclideanSpace ℝ (Fin d))) (ξ i)) •
          (u_i : EuclideanSpace ℝ (Fin d)))) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    (Integrable.of_bound (μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
      htwo_cont.aestronglyMeasurable B (Eventually.of_forall fun u ↦ hB u trivial)).congr
      (Eventually.of_forall fun u ↦ (hpt u).symm)
  rw [integral_add hint1 (integrable_const _), show (∫ u_i : Metric.sphere
      (0 : EuclideanSpace ℝ (Fin d)) 1, ((d : ℝ) / (2 * ζ)) • ((P.cost i (x i + ζ •
        (u_i : EuclideanSpace ℝ (Fin d))) (ξ i) - P.cost i (x i - ζ •
        (u_i : EuclideanSpace ℝ (Fin d))) (ξ i)) • (u_i : EuclideanSpace ℝ (Fin d)))
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      gradient (NonsmoothOptimization.ballSmoothedFun ζ φ) (x i) from by
    simp_rw [hpt]; exact (NonsmoothOptimization.gradient_ballSmoothedFun_of_continuous hφ hζ
      (x i)).symm,
    integral_const, probReal_univ, one_smul, primalGradBanditL_eq_of_symm hSymm ζ ξ x hlam i]
end LagrangianAndSurrogate
/-! ### 5. Algorithm 2 Iterates, Measurability, Tonelli Lemmas, and L² Integrability -/
section BanditAlgorithmIterates
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
lemma norm_dualPosPart_le (lam : DualVec G) : ‖dualPosPart lam‖ ≤ ‖lam‖ := by
  simpa [metricProj_dualNonneg, Optimization.metricProj_eq_self (zero_mem_dualNonneg G),
    zero_sub, norm_neg] using fact1_proj_bound (zero_mem_dualNonneg G) (y := lam)
lemma continuous_dualPosPart : Continuous (dualPosPart : DualVec G → DualVec G) :=
  (Optimization.continuous_metricProj (DualNonneg G)).congr fun lam ↦ metricProj_dualNonneg G lam
lemma dualPosPart_symm {lam : DualVec G} (hlam : ∀ e : DirEdge G, lam e.swap = lam e) :
    ∀ e : DirEdge G, dualPosPart lam e.swap = dualPosPart lam e := by
  intro e; simp [dualPosPart_apply, hlam e]
section IteratesDef
variable {P : MultiTaskProblem n d G Ξ} {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}
  {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
/-- Recursive 5-tuple state `(raw, dual, comm, copy, primal)` for Algorithm 2 (`t = 0` is round `1`
with uncompressed communication `x̂^{(1)} = x̃^{(1)}`). -/
noncomputable def banditStep (C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) :
    ℕ → Ω → PrimalVec n d × DualVec G × PrimalVec n d × PrimalVec n d × PrimalVec n d
  | 0, ω =>
      let r0 := src.initRaw ω
      (r0, 0, r0, r0, Optimization.metricProj (primalSet (shrunkSet P.domain y₀ r ζ)) r0)
  | t + 1, ω =>
      let s := banditStep C src δ η t ω
      let rNext := Optimization.metricProj (primalSet (shrunkSet P.domain y₀ r ζ)) (s.1 - η •
        banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω) s.2.2.2.2 s.2.1)
      let cNext : PrimalVec n d :=
        WithLp.toLp 2 fun i ↦ C.eval (src.compSeed (t + 1) i ω) (rNext i - s.2.2.2.1 i)
      (rNext, dualPosPart (s.2.1 + η • dualGradBanditL P δ η s.2.2.2.2 s.2.1), cNext,
        s.2.2.2.1 + cNext,
        Optimization.metricProj (primalSet (shrunkSet P.domain y₀ r ζ)) (s.2.2.2.1 + cNext))

/-- Raw primal iterate `x̃^{(t)}` of Algorithm 2. -/
noncomputable def banditRawState (C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (t : ℕ) (ω : Ω) :
    PrimalVec n d := (banditStep C src δ η t ω).1
/-- Dual iterate `λ^{(t)}` of Algorithm 2. -/
noncomputable def banditDualState (C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (t : ℕ) (ω : Ω) :
    DualVec G := (banditStep C src δ η t ω).2.1
/-- Compressed communication update `q^{(t)}` of Algorithm 2. -/
noncomputable def banditCommUpdate (C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (t : ℕ) (ω : Ω) :
    PrimalVec n d := (banditStep C src δ η t ω).2.2.1
/-- Copy primal iterate `x̂^{(t)}` of Algorithm 2. -/
noncomputable def banditCopyState (C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (t : ℕ) (ω : Ω) :
    PrimalVec n d := (banditStep C src δ η t ω).2.2.2.1
/-- Projected primal iterate `x^{(t)}` of Algorithm 2. -/
noncomputable def banditPrimalState (C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (t : ℕ) (ω : Ω) :
    PrimalVec n d := (banditStep C src δ η t ω).2.2.2.2

section StepSimp
variable (C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ)
  (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (t : ℕ) (ω : Ω)
@[simp, grind =] theorem banditRawState_zero : banditRawState C src δ η 0 ω = src.initRaw ω := rfl
@[simp, grind =] theorem banditRawState_succ : banditRawState C src δ η (t + 1) ω =
    Optimization.metricProj (primalSet (shrunkSet P.domain y₀ r ζ))
      (banditRawState C src δ η t ω - η • banditGradEst P ζ (fun i ↦ src.dir t i ω)
        (fun i ↦ src.sample t i ω) (banditPrimalState C src δ η t ω)
        (banditDualState C src δ η t ω)) := rfl
@[simp, grind =] theorem banditDualState_zero : banditDualState C src δ η 0 ω = 0 := rfl
@[simp, grind =] theorem banditDualState_succ : banditDualState C src δ η (t + 1) ω =
    dualPosPart (banditDualState C src δ η t ω + η • dualGradBanditL P δ η
      (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)) := rfl
@[simp, grind =] theorem banditCommUpdate_zero :
    banditCommUpdate C src δ η 0 ω = src.initRaw ω := rfl
@[simp, grind =] theorem banditCommUpdate_succ : banditCommUpdate C src δ η (t + 1) ω =
    WithLp.toLp 2 fun i ↦ C.eval (src.compSeed (t + 1) i ω)
      (banditRawState C src δ η (t + 1) ω i - banditCopyState C src δ η t ω i) := rfl
@[simp, grind =] theorem banditCopyState_zero : banditCopyState C src δ η 0 ω = src.initRaw ω := rfl
@[simp, grind =] theorem banditCopyState_succ : banditCopyState C src δ η (t + 1) ω =
    banditCopyState C src δ η t ω + banditCommUpdate C src δ η (t + 1) ω := rfl
@[simp, grind =] theorem banditPrimalState_zero : banditPrimalState C src δ η 0 ω =
    Optimization.metricProj (primalSet (shrunkSet P.domain y₀ r ζ))
      (banditCopyState C src δ η 0 ω) := rfl
@[simp, grind =] theorem banditPrimalState_succ : banditPrimalState C src δ η (t + 1) ω =
    Optimization.metricProj (primalSet (shrunkSet P.domain y₀ r ζ))
      (banditCopyState C src δ η (t + 1) ω) := rfl
theorem banditPrimalState_zero_eq_rawState : banditPrimalState C src δ η 0 ω =
    banditRawState C src δ η 0 ω := Optimization.metricProj_eq_self (src.initRaw_mem ω)
end StepSimp
/-- Time-averaged primal iterate `x̄^{(T)} = T⁻¹ ∑_{t < T} x^{(t)}`. -/
noncomputable def banditAvgState (C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (T : ℕ) (ω : Ω) : PrimalVec n d :=
  (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, banditPrimalState C src δ η t ω
theorem banditAvgState_def (C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (T : ℕ) (ω : Ω) :
    banditAvgState C src δ η T ω =
      (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, banditPrimalState C src δ η t ω := rfl
@[simp, grind =] theorem banditAvgState_apply (C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (T : ℕ) (ω : Ω) (i : Fin n) :
    banditAvgState C src δ η T ω i =
      (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, banditPrimalState C src δ η t ω i := by
  simp [banditAvgState, Finset.sum_apply]
/-- Recursive running average `x̄^{(t+1)} = (t+1)⁻¹ x^{(t)} + t/(t+1) x̄^{(t)}`. -/
noncomputable def banditRunningAvg (C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) : ℕ → Ω → PrimalVec n d
  | 0, _ => 0
  | t + 1, ω => (1 / ((t + 1 : ℕ) : ℝ)) • banditPrimalState C src δ η t ω +
      ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) • banditRunningAvg C src δ η t ω
/-- Equivalence between `banditRunningAvg` and `banditAvgState`. -/
theorem banditRunningAvg_eq_banditAvgState (C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (T : ℕ) (ω : Ω) :
    banditRunningAvg C src δ η T ω = banditAvgState C src δ η T ω := by
  induction T with
  | zero => simp [banditRunningAvg, banditAvgState]
  | succ t ih =>
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp [banditRunningAvg, banditAvgState]
      · have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
        rw [banditRunningAvg, ih, banditAvgState, banditAvgState, Finset.sum_range_succ, smul_add,
          smul_smul, add_comm]
        congr 1; congr 1; field_simp [ht_ne]
section IteratesAPI
variable {R : ℝ} (C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ)
  (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ)
theorem banditRawState_mem (hA1 : AssumpA1 P R) (hA5 : AssumpA5 P y₀ r) (t : ℕ) (ω : Ω) :
    banditRawState C src δ η t ω ∈ primalSet (shrunkSet P.domain y₀ r ζ) := by
  cases t
  · exact src.initRaw_mem ω
  · exact Optimization.metricProj_mem (nonempty_primalSet_shrunkSet hA5)
      (isClosed_primalSet_shrunkSet hA1 y₀ r ζ) (convex_primalSet_shrunkSet hA1 y₀ r ζ) _
theorem banditPrimalState_mem (hA1 : AssumpA1 P R) (hA5 : AssumpA5 P y₀ r) (t : ℕ) (ω : Ω) :
    banditPrimalState C src δ η t ω ∈ primalSet (shrunkSet P.domain y₀ r ζ) := by
  cases t <;> exact Optimization.metricProj_mem (nonempty_primalSet_shrunkSet hA5)
    (isClosed_primalSet_shrunkSet hA1 y₀ r ζ) (convex_primalSet_shrunkSet hA1 y₀ r ζ) _
theorem banditPrimalState_mem_domain (hA1 : AssumpA1 P R) (hA5 : AssumpA5 P y₀ r) (hζ0 : 0 ≤ ζ)
    (hζr : ζ ≤ r) (t : ℕ) (ω : Ω) : banditPrimalState C src δ η t ω ∈ primalSet P.domain :=
  fun i ↦ shrunkSet_subset hA1 hA5 hζ0 hζr (banditPrimalState_mem C src δ η hA1 hA5 t ω i)
theorem banditAvgState_mem (hA1 : AssumpA1 P R) (hA5 : AssumpA5 P y₀ r) {T : ℕ} (hT : 1 ≤ T)
    (ω : Ω) : banditAvgState C src δ η T ω ∈ primalSet (shrunkSet P.domain y₀ r ζ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  simpa [banditAvgState, Finset.smul_sum] using (convex_primalSet_shrunkSet hA1 y₀ r ζ).sum_mem
    (t := Finset.range T) (w := fun _ ↦ (1 : ℝ) / T) (z := fun t ↦ banditPrimalState C src δ η t ω)
    (fun _ _ ↦ by positivity) (by simp [Finset.sum_const, nsmul_eq_mul, hTpos.ne'])
    (fun t _ ↦ banditPrimalState_mem C src δ η hA1 hA5 t ω)
theorem banditDualState_mem_dualNonneg (t : ℕ) (ω : Ω) :
    banditDualState C src δ η t ω ∈ DualNonneg G := by
  cases t with | zero => exact zero_mem_dualNonneg G | succ _ => exact dualPosPart_mem_dualNonneg _
theorem banditDualState_symm (hSymm : IsSymmetricConstr P) (t : ℕ) (ω : Ω) :
    ∀ e : DirEdge G, banditDualState C src δ η t ω e.swap = banditDualState C src δ η t ω e := by
  induction t with
  | zero => intro e; simp
  | succ t ih =>
      intro e; rw [banditDualState_succ]; refine dualPosPart_symm (fun e' ↦ ?_) e
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dualGradBanditL_apply,
        DirEdge.src_swap, DirEdge.dst_swap, hSymm e', ih e']
theorem norm_banditRawState_le (hA1 : AssumpA1 P R) (hA5 : AssumpA5 P y₀ r) (hζ0 : 0 ≤ ζ)
    (hζr : ζ ≤ r) (t : ℕ) (ω : Ω) : ‖banditRawState C src δ η t ω‖ ≤ R :=
  norm_primalVec_le hA1 fun i ↦ shrunkSet_subset hA1 hA5 hζ0 hζr
    (banditRawState_mem C src δ η hA1 hA5 t ω i)
theorem norm_banditPrimalState_le (hA1 : AssumpA1 P R) (hA5 : AssumpA5 P y₀ r) (hζ0 : 0 ≤ ζ)
    (hζr : ζ ≤ r) (t : ℕ) (ω : Ω) : ‖banditPrimalState C src δ η t ω‖ ≤ R :=
  norm_primalVec_le hA1 (banditPrimalState_mem_domain C src δ η hA1 hA5 hζ0 hζr t ω)
theorem norm_constrVec_le {x : PrimalVec n d} (hx : x ∈ primalSet P.domain) (hA4 : AssumpA4 P) :
    ‖constrVec P x‖ ≤ Real.sqrt (constrValNormSq P) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), PiLp.norm_sq_eq_of_L2,
    Real.sq_sqrt (constrValNormSq_nonneg P)]
  refine Finset.sum_le_sum fun e _ ↦ ?_; rw [constrVec_apply, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hA4.2 e (x e.src) (hx e.src) (x e.dst) (hx e.dst)) 2
theorem norm_dualGradBanditL_le {x : PrimalVec n d} (hx : x ∈ primalSet P.domain)
    (hA4 : AssumpA4 P) (lam : DualVec G) :
    ‖dualGradBanditL P δ η x lam‖ ≤ Real.sqrt (constrValNormSq P) + |δ * η| * ‖lam‖ := by
  rw [show dualGradBanditL P δ η x lam = constrVec P x - (δ * η) • lam from by
    ext e; simp [dualGradBanditL_apply, constrVec_apply]]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_constrVec_le hx hA4) (by rw [norm_smul, Real.norm_eq_abs]))
theorem norm_banditDualState_le (hA1 : AssumpA1 P R) (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) (t : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω, ‖banditDualState C src δ η t ω‖ ≤ B := by
  induction t with
  | zero => exact ⟨0, le_rfl, fun ω ↦ by simp⟩
  | succ t ih =>
      obtain ⟨B, hB0, hB⟩ := ih; have hc0 : 0 ≤ Real.sqrt (constrValNormSq P) := Real.sqrt_nonneg _
      refine ⟨B + |η| * (Real.sqrt (constrValNormSq P) + |δ * η| * B), by positivity, fun ω ↦ ?_⟩
      rw [banditDualState_succ]; refine (norm_dualPosPart_le _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have hd := norm_dualGradBanditL_le δ η
        (banditPrimalState_mem_domain C src δ η hA1 hA5 hζ0 hζr t ω) hA4
        (banditDualState C src δ η t ω)
      exact add_le_add (hB ω) (mul_le_mul_of_nonneg_left
        (hd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg _))))
        (abs_nonneg η))
end IteratesAPI
end IteratesDef
section MeasurabilityAndMemLp
variable {P : MultiTaskProblem n d G Ξ} {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}
  {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} {Ω : Type*}
private lemma measurable_pi_at {α ι : Type*} {β : ι → Type*} {m : MeasurableSpace α}
    [∀ i, MeasurableSpace (β i)] {f : α → ∀ i, β i} (hf : ∀ i, Measurable[m] fun a ↦ f a i) :
    Measurable[m] f := (@measurable_pi_iff α ι β m _ _).mpr hf
private lemma measurable_sub_at {α E : Type*} {m : MeasurableSpace α} [TopologicalSpace E] [Sub E]
    [ContinuousSub E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f g : α → E}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] (fun a ↦ f a - g a) :=
  continuous_sub.measurable.comp (hf.prodMk hg)
private lemma measurable_add_at {α E : Type*} {m : MeasurableSpace α} [TopologicalSpace E] [Add E]
    [ContinuousAdd E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f g : α → E}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] (fun a ↦ f a + g a) :=
  continuous_add.measurable.comp (hf.prodMk hg)
private lemma measurable_const_smul_at {α E : Type*} {m : MeasurableSpace α} [TopologicalSpace E]
    [SMul ℝ E] [ContinuousConstSMul ℝ E] [MeasurableSpace E] [BorelSpace E] (c : ℝ) {f : α → E}
    (hf : Measurable[m] f) : Measurable[m] (fun a ↦ c • f a) :=
  (continuous_const_smul c).measurable.comp hf
private lemma constr_pair_measurable (hReg : IsRegularProblem P) (e : DirEdge G)
    {m : MeasurableSpace Ω} {f₁ f₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hf₁ : Measurable[m] f₁) (hf₂ : Measurable[m] f₂)
    (hf₁m : ∀ ω, f₁ ω ∈ P.domain) (hf₂m : ∀ ω, f₂ ω ∈ P.domain) :
    Measurable[m] (fun ω ↦ P.constr e (f₁ ω) (f₂ ω)) := by
  have hg_cont : Continuous (fun z : pairDomain P.domain ↦ P.constr e z.1.fst z.1.snd) := by
    refine continuous_iff_continuousAt.mpr fun ⟨z, hz⟩ ↦ ?_
    have hcat : ContinuousAt (fun w : PairVec d ↦ P.constr e w.fst w.snd) z :=
      (hReg.2.2.2.2 e z.fst hz.1 z.snd hz.2).continuousAt
    exact hcat.comp (continuous_subtype_val.continuousAt (x := ⟨z, hz⟩))
  exact hg_cont.measurable.comp (((WithLp.measurable_toLp 2 _).comp (hf₁.prodMk hf₂)).subtype_mk
    (h := fun ω ↦ ⟨hf₁m ω, hf₂m ω⟩))
private lemma gradient_constr_fst_measurable (hReg : IsRegularProblem P) (e : DirEdge G)
    {m : MeasurableSpace Ω} {f₁ f₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hf₁ : Measurable[m] f₁) (hf₂ : Measurable[m] f₂)
    (hf₁m : ∀ ω, f₁ ω ∈ P.domain) (hf₂m : ∀ ω, f₂ ω ∈ P.domain) :
    Measurable[m] (fun ω ↦ gradient (fun z ↦ P.constr e z (f₂ ω)) (f₁ ω)) := by
  rw [show (fun ω ↦ gradient (fun z ↦ P.constr e z (f₂ ω)) (f₁ ω)) = fun ω ↦
      (gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (f₁ ω, f₂ ω))).fst
    from by ext1 ω; exact (gradient_constr_fst hReg e (hf₁m ω) (hf₂m ω)).symm]
  have hg_meas : Measurable (gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd)) := by
    borelize (PairVec d →L[ℝ] ℝ)
    exact (InnerProductSpace.toDual ℝ (PairVec d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ _)
  exact ((continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))).continuous).measurable.comp hg_meas).comp
    ((WithLp.measurable_toLp 2 _).comp (hf₁.prodMk hf₂))
theorem banditGradEst_measurable {R : ℝ} (hA1 : AssumpA1 P R) (hA5 : AssumpA5 P y₀ r)
    (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {m : MeasurableSpace Ω}
    {u : Ω → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {ξ : Ω → ∀ i, Ξ i}
    {x : Ω → PrimalVec n d} {lam : Ω → DualVec G} (hu : ∀ i, Measurable[m] (fun ω ↦ u ω i))
    (hξ : ∀ i, Measurable[m] (fun ω ↦ ξ ω i)) (hx : Measurable[m] x)
    (hx_mem : ∀ ω, x ω ∈ primalSet (shrunkSet P.domain y₀ r ζ)) (hlam : Measurable[m] lam) :
    Measurable[m] (fun ω ↦ banditGradEst P ζ (u ω) (ξ ω) (x ω) (lam ω)) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_at fun i ↦ ?_)
  have hxi := (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hx)
  have hui := continuous_subtype_val.measurable.comp (hu i)
  have hu_norm (ω : Ω) : ‖(u ω i : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
    rw [mem_sphere_zero_iff_norm.mp (u ω i).2]
  have ht1 := measurable_const_smul_at ((d : ℝ) / (2 * ζ)) (continuous_smul.measurable.comp
    ((measurable_sub_at ((caratheodory_cost_measurable hReg i).comp (((measurable_add_at hxi
      (measurable_const_smul_at ζ hui)).subtype_mk (h := fun ω ↦
        add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr (hx_mem ω i) (hu_norm ω))).prodMk
        (hξ i))) ((caratheodory_cost_measurable hReg i).comp (((measurable_sub_at hxi
      (measurable_const_smul_at ζ hui)).subtype_mk (h := fun ω ↦
        sub_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr (hx_mem ω i) (hu_norm ω))).prodMk
        (hξ i)))).prodMk hui))
  have ht2 : Measurable[m] (fun ω ↦ (2 : ℝ) • ∑ e : DirEdge G,
      if e.src = i then lam ω e • gradient (fun z ↦ P.constr e z (x ω e.dst)) (x ω i) else 0) :=
    measurable_const_smul_at (2 : ℝ) (Finset.measurable_sum _ fun e _ ↦ by
      by_cases he : e.src = i
      · simp only [he, ↓reduceIte]
        exact continuous_smul.measurable.comp
          (((measurable_pi_apply e).comp ((WithLp.measurable_ofLp 2 _).comp hlam)).prodMk
            (gradient_constr_fst_measurable hReg e hxi
              ((measurable_pi_apply e.dst).comp ((WithLp.measurable_ofLp 2 _).comp hx))
              (fun ω ↦ shrunkSet_subset hA1 hA5 hζ0 hζr (hx_mem ω i))
              (fun ω ↦ shrunkSet_subset hA1 hA5 hζ0 hζr (hx_mem ω e.dst))))
      · simp only [he, ↓reduceIte]; exact measurable_const)
  exact measurable_add_at ht1 ht2
/-- Simultaneous filtration measurability of all five Algorithm 2 iterate sequences. -/
theorem banditIterates_measurable [MeasurableSpace Ω] {R : ℝ} (hA1 : AssumpA1 P R)
    (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r)
    {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (t : ℕ) :
    Measurable[banditPastSigma src t] (banditRawState C src δ η t) ∧
    Measurable[banditPastSigma src t] (banditDualState C src δ η t) ∧
    Measurable[banditStepSigma src t] (banditCopyState C src δ η t) ∧
    Measurable[banditStepSigma src t] (banditPrimalState C src δ η t) ∧
    Measurable[banditStepSigma src t] (banditCommUpdate C src δ η t) := by
  induction t with
  | zero =>
      have h0 := initRaw_measurable_past src 0
      have h0s := h0.mono (le_sup_left : banditPastSigma src 0 ≤ banditStepSigma src 0) le_rfl
      exact ⟨h0, measurable_const, h0s, (Optimization.continuous_metricProj _).measurable.comp h0s,
        h0s⟩
  | succ t ih =>
      rcases ih with ⟨hraw_t, hdual_t, hcopy_t, hprim_t, _⟩
      have hprim_p1 := hprim_t.mono (banditStepSigma_le_past_succ src t) le_rfl
      have hdual_p1 := hdual_t.mono (banditPastSigma_mono (Nat.le_succ t)) le_rfl
      have hraw_p1 := hraw_t.mono (banditPastSigma_mono (Nat.le_succ t)) le_rfl
      have hcopy_p1 := hcopy_t.mono (banditStepSigma_le_past_succ src t) le_rfl
      have hle_p1 (k : Option (ℕ × (Fin n ⊕ Fin n ⊕ Fin n)))
          (hk : Option.elim k True (·.1 < t + 1)) :
          banditNoiseSigma src.initRaw src.compSeed src.sample src.dir k ≤
            banditPastSigma src (t + 1) := le_biSup _ hk
      have hraw_s : Measurable[banditPastSigma src (t + 1)] (banditRawState C src δ η (t + 1)) :=
        (Optimization.continuous_metricProj _).measurable.comp (measurable_sub_at hraw_p1
          (measurable_const_smul_at η (banditGradEst_measurable hA1 hA5 hReg hζ0 hζr
            (fun i ↦ (measurable_iff_comap_le.mpr le_rfl).mono
              (hle_p1 (some (t, Sum.inr (Sum.inr i))) (Nat.lt_succ_self t)) le_rfl)
            (fun i ↦ (measurable_iff_comap_le.mpr le_rfl).mono
              (hle_p1 (some (t, Sum.inr (Sum.inl i))) (Nat.lt_succ_self t)) le_rfl)
            hprim_p1 (banditPrimalState_mem C src δ η hA1 hA5 t) hdual_p1)))
      have hdual_s := continuous_dualPosPart.measurable.comp (measurable_add_at hdual_p1
        (measurable_const_smul_at η ((WithLp.measurable_toLp 2 _).comp (measurable_pi_at fun e ↦
          measurable_sub_at (constr_pair_measurable hReg e
              ((measurable_pi_apply e.src).comp ((WithLp.measurable_ofLp 2 _).comp hprim_p1))
              ((measurable_pi_apply e.dst).comp ((WithLp.measurable_ofLp 2 _).comp hprim_p1))
              (fun ω ↦ banditPrimalState_mem_domain C src δ η hA1 hA5 hζ0 hζr t ω e.src)
              (fun ω ↦ banditPrimalState_mem_domain C src δ η hA1 hA5 hζ0 hζr t ω e.dst))
            ((continuous_const_mul (δ * η)).measurable.comp
              ((measurable_pi_apply e).comp ((WithLp.measurable_ofLp 2 _).comp hdual_p1)))))))
      have hcopy_st := hcopy_p1.mono (le_sup_left :
        banditPastSigma src (t + 1) ≤ banditStepSigma src (t + 1)) le_rfl
      have hcomm_st : Measurable[banditStepSigma src (t + 1)]
          (banditCommUpdate C src δ η (t + 1)) :=
        (WithLp.measurable_toLp 2 _).comp (measurable_pi_at fun i ↦ hC.2.2.2.1.comp
          ((compSeed_measurable_step src (t + 1) i).prodMk (measurable_sub_at
            ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp (hraw_s.mono
              (le_sup_left : banditPastSigma src (t + 1) ≤ banditStepSigma src (t + 1)) le_rfl)))
            ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hcopy_st)))))
      have hcopy_s := measurable_add_at hcopy_st hcomm_st
      exact ⟨hraw_s, hdual_s, hcopy_s,
        (Optimization.continuous_metricProj _).measurable.comp hcopy_s, hcomm_st⟩
section MeasurableProj
variable [MeasurableSpace Ω] {R : ℝ} (hA1 : AssumpA1 P R) (hA5 : AssumpA5 P y₀ r)
  (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {ωc : ℝ}
  {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
  (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ)
include hA1 hA5 hReg hζ0 hζr hC
lemma banditRawState_measurable (t : ℕ) : Measurable (banditRawState C src δ η t) :=
  (banditIterates_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t).1.mono
    (banditPastSigma_le src t) le_rfl
lemma banditDualState_measurable (t : ℕ) : Measurable (banditDualState C src δ η t) :=
  (banditIterates_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t).2.1.mono
    (banditPastSigma_le src t) le_rfl
lemma banditCopyState_measurable (t : ℕ) : Measurable (banditCopyState C src δ η t) :=
  (banditIterates_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t).2.2.1.mono
    (banditStepSigma_le src t) le_rfl
lemma banditPrimalState_measurable (t : ℕ) : Measurable (banditPrimalState C src δ η t) :=
  (banditIterates_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t).2.2.2.1.mono
    (banditStepSigma_le src t) le_rfl
lemma banditCommUpdate_measurable (t : ℕ) : Measurable (banditCommUpdate C src δ η t) :=
  (banditIterates_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t).2.2.2.2.mono
    (banditStepSigma_le src t) le_rfl
end MeasurableProj
/-- Tonelli contraction lemma for an independent randomized compression step. -/
lemma tonelli_comp_contraction {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {ωc : ℝ} {C : CompressionOp E Γ} (hC : IsCompressionOp ν ωc C)
    {seed : Ω' → Γ} (hseed_meas : Measurable seed) (hseed_law : μ.map seed = ν)
    {z : Ω' → E} (hz_meas : Measurable z) (hz_memLp : MemLp z 2 μ) (hind : seed ⟂ᵢ[μ] z) :
    Integrable (fun ω ↦ ‖z ω - C.eval (seed ω) (z ω)‖ ^ 2) μ ∧
      ∫ ω, ‖z ω - C.eval (seed ω) (z ω)‖ ^ 2 ∂μ ≤ (1 - ωc) * ∫ ω, ‖z ω‖ ^ 2 ∂μ := by
  have : IsProbabilityMeasure ν := hC.1
  let φ : Γ × E → ℝ := fun p ↦ ‖p.2 - C.eval p.1 p.2‖ ^ 2
  have hφ_meas : Measurable φ :=
    (continuous_sub.measurable.comp (measurable_snd.prodMk hC.2.2.2.1)).norm.pow_const 2
  have hpair_meas : Measurable (fun ω ↦ (seed ω, z ω)) := hseed_meas.prodMk hz_meas
  have h1ω : 0 ≤ 1 - ωc := by linarith [hC.2.2.1]
  have hlint_le : (∫⁻ ω, ENNReal.ofReal (φ (seed ω, z ω)) ∂μ) ≤
      ENNReal.ofReal ((1 - ωc) * ∫ ω, ‖z ω‖ ^ 2 ∂μ) := by
    change ∫⁻ ω, (ENNReal.ofReal ∘ φ) (seed ω, z ω) ∂μ ≤ _
    rw [← lintegral_map (ENNReal.measurable_ofReal.comp hφ_meas) hpair_meas,
      hind.map_prod_eq_prod_map_map hseed_meas.aemeasurable hz_meas.aemeasurable, hseed_law,
      lintegral_prod_symm _ (ENNReal.measurable_ofReal.comp hφ_meas).aemeasurable]
    calc ∫⁻ x, ∫⁻ γ, ENNReal.ofReal (φ (γ, x)) ∂ν ∂(μ.map z)
        = ∫⁻ x, ENNReal.ofReal (∫ γ, φ (γ, x) ∂ν) ∂(μ.map z) :=
          lintegral_congr fun x ↦ (ofReal_integral_eq_lintegral_ofReal (hC.2.2.2.2.2.1 x)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal ((1 - ωc) * ‖x‖ ^ 2) ∂(μ.map z) :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hC.2.2.2.2.2.2 x)
      _ = ∫⁻ ω, ENNReal.ofReal ((1 - ωc) * ‖z ω‖ ^ 2) ∂μ :=
          lintegral_map (ENNReal.measurable_ofReal.comp
            (measurable_const.mul (continuous_norm.measurable.pow_const 2))) hz_meas
      _ = ENNReal.ofReal ((1 - ωc) * ∫ ω, ‖z ω‖ ^ 2 ∂μ) := by
          rw [← ofReal_integral_eq_lintegral_ofReal ((hz_memLp.integrable_norm_pow
            (by norm_num)).const_mul (1 - ωc)) (Eventually.of_forall fun ω ↦
              mul_nonneg h1ω (sq_nonneg _)), integral_const_mul]
  have hint : Integrable (fun ω ↦ φ (seed ω, z ω)) μ :=
    ⟨(hφ_meas.comp hpair_meas).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm, show (fun ω ↦ ‖φ (seed ω, z ω)‖ₑ) =
          fun ω ↦ ENNReal.ofReal (φ (seed ω, z ω)) from funext fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]]
      exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    at hlint_le
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h1ω
    (integral_nonneg fun _ ↦ sq_nonneg _))).1 hlint_le⟩
section TonelliHelpers
variable {R : ℝ} (hA1 : AssumpA1 P R) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
  (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r)
include hA1 hA5 hReg hζ0 hζr
private lemma measurable_costDiffSq (i : Fin n) :
    Measurable (fun p : Ξ i × (shrunkSet P.domain y₀ r ζ ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
      (P.cost i ((p.2.1 : EuclideanSpace ℝ (Fin d)) + ζ • (p.2.2 : EuclideanSpace ℝ (Fin d))) p.1 -
        P.cost i ((p.2.1 : EuclideanSpace ℝ (Fin d)) -
          ζ • (p.2.2 : EuclideanSpace ℝ (Fin d))) p.1) ^ 2) := by
  have hq1 : Measurable (fun p : Ξ i × (shrunkSet P.domain y₀ r ζ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦ (p.2.1 : EuclideanSpace ℝ (Fin d))) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  have hq2 : Measurable (fun p : Ξ i × (shrunkSet P.domain y₀ r ζ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦ (p.2.2 : EuclideanSpace ℝ (Fin d))) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
  exact (measurable_sub_at ((caratheodory_cost_measurable hReg i).comp (((measurable_add_at hq1
    (measurable_const_smul_at ζ hq2)).subtype_mk (h := fun p ↦
      add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr p.2.1.2
        (by rw [mem_sphere_zero_iff_norm.mp p.2.2.2]))).prodMk measurable_fst))
    ((caratheodory_cost_measurable hReg i).comp (((measurable_sub_at hq1
    (measurable_const_smul_at ζ hq2)).subtype_mk (h := fun p ↦
      sub_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr p.2.1.2
        (by rw [mem_sphere_zero_iff_norm.mp p.2.2.2]))).prodMk measurable_fst))).pow_const 2
private lemma cost_ball_shift_diff_integrable (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (i : Fin n)
    (q : shrunkSet P.domain y₀ r ζ × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Integrable (fun ξ₀ ↦ (P.cost i ((q.1 : EuclideanSpace ℝ (Fin d)) +
        ζ • (q.2 : EuclideanSpace ℝ (Fin d))) ξ₀ - P.cost i ((q.1 : EuclideanSpace ℝ (Fin d)) -
        ζ • (q.2 : EuclideanSpace ℝ (Fin d))) ξ₀) ^ 2) (P.sampleLaw i) :=
  integrable_cost_sub_sq hA2 hA3 hReg
    (add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr q.1.2
      (by rw [mem_sphere_zero_iff_norm.mp q.2.2]))
    (sub_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr q.1.2
      (by rw [mem_sphere_zero_iff_norm.mp q.2.2]))
private lemma cost_ball_shift_diff_bound (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (i : Fin n)
    (q : shrunkSet P.domain y₀ r ζ × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ ξ₀, (P.cost i ((q.1 : EuclideanSpace ℝ (Fin d)) + ζ • (q.2 : EuclideanSpace ℝ (Fin d))) ξ₀ -
      P.cost i ((q.1 : EuclideanSpace ℝ (Fin d)) -
        ζ • (q.2 : EuclideanSpace ℝ (Fin d))) ξ₀) ^ 2 ∂P.sampleLaw i ≤
      16 * P.objectiveBound i ^ 2 * ζ ^ 2 := by
  have hq : ‖(q.2 : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by rw [mem_sphere_zero_iff_norm.mp q.2.2]
  have hf := fact5_cost_diff_sq_bound (i := i) hA2 hA3 hReg
    (add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr q.1.2 hq)
    (sub_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr q.1.2 hq)
  rw [show ((q.1 : EuclideanSpace ℝ (Fin d)) + ζ • (q.2 : EuclideanSpace ℝ (Fin d))) -
      ((q.1 : EuclideanSpace ℝ (Fin d)) - ζ • (q.2 : EuclideanSpace ℝ (Fin d))) =
      (2 * ζ) • (q.2 : EuclideanSpace ℝ (Fin d)) by module,
    norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) hζ0),
    mem_sphere_zero_iff_norm.mp q.2.2, mul_one] at hf
  exact hf.trans_eq (by ring)
end TonelliHelpers
private lemma indepFun_pair_subtype {Ω' A B C : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {S : Set B}
    {ξ : Ω' → A} {x : Ω' → B} {u : Ω' → C} (hx : ∀ ω, x ω ∈ S)
    (h : ξ ⟂ᵢ[μ] fun ω ↦ (x ω, u ω)) : ξ ⟂ᵢ[μ] fun ω ↦ ((⟨x ω, hx ω⟩ : S), u ω) := by
  refine indep_of_indep_of_le h le_rfl ?_
  change MeasurableSpace.comap (fun ω ↦ ((⟨x ω, hx ω⟩ : S), u ω))
    (MeasurableSpace.comap Prod.fst (MeasurableSpace.comap Subtype.val inferInstance) ⊔
      MeasurableSpace.comap Prod.snd inferInstance) ≤
    MeasurableSpace.comap (fun ω ↦ (x ω, u ω))
      (MeasurableSpace.comap Prod.fst inferInstance ⊔ MeasurableSpace.comap Prod.snd inferInstance)
  simp only [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]; rfl
/-- Tonelli bound for the expected squared two-point objective difference. -/
lemma tonelli_cost_diff_sq_bound {R : ℝ} (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P)
    (hA3 : AssumpA3 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {i : Fin n} {ξ : Ω' → Ξ i} (hξ_meas : Measurable ξ)
    (hξ_law : μ.map ξ = P.sampleLaw i) {x : Ω' → EuclideanSpace ℝ (Fin d)}
    (hx_meas : Measurable x) (hx_mem : ∀ ω, x ω ∈ shrunkSet P.domain y₀ r ζ)
    {u : Ω' → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hu_meas : Measurable u)
    (hind : ξ ⟂ᵢ[μ] fun ω ↦ (x ω, u ω)) :
    Integrable (fun ω ↦ (P.cost i (x ω + ζ • (u ω : EuclideanSpace ℝ (Fin d))) (ξ ω) -
        P.cost i (x ω - ζ • (u ω : EuclideanSpace ℝ (Fin d))) (ξ ω)) ^ 2) μ ∧
      ∫ ω, (P.cost i (x ω + ζ • (u ω : EuclideanSpace ℝ (Fin d))) (ξ ω) -
          P.cost i (x ω - ζ • (u ω : EuclideanSpace ℝ (Fin d))) (ξ ω)) ^ 2 ∂μ ≤
        16 * P.objectiveBound i ^ 2 * ζ ^ 2 := by
  have : IsProbabilityMeasure (P.sampleLaw i) := hReg.1 i
  let S := shrunkSet P.domain y₀ r ζ
  let Y : Ω' → S × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun ω ↦ (⟨x ω, hx_mem ω⟩, u ω)
  have hY_meas : Measurable Y := hx_meas.subtype_mk.prodMk hu_meas
  have hY_prob : IsProbabilityMeasure (μ.map Y) := ⟨by rw [Measure.map_apply hY_meas .univ]; simp⟩
  let ψ : Ξ i × (S × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ := fun p ↦
    (P.cost i ((p.2.1 : EuclideanSpace ℝ (Fin d)) + ζ • (p.2.2 : EuclideanSpace ℝ (Fin d))) p.1 -
      P.cost i ((p.2.1 : EuclideanSpace ℝ (Fin d)) -
        ζ • (p.2.2 : EuclideanSpace ℝ (Fin d))) p.1) ^ 2
  have hψ_meas : Measurable ψ := measurable_costDiffSq hA1 hA5 hReg hζ0 hζr i
  have hlint : ∫⁻ ω, ENNReal.ofReal (ψ (ξ ω, Y ω)) ∂μ ≤
      ENNReal.ofReal (16 * P.objectiveBound i ^ 2 * ζ ^ 2) := by
    change ∫⁻ ω, (ENNReal.ofReal ∘ ψ) (ξ ω, Y ω) ∂μ ≤ _
    rw [← lintegral_map (ENNReal.measurable_ofReal.comp hψ_meas) (hξ_meas.prodMk hY_meas),
      (indepFun_pair_subtype hx_mem hind).map_prod_eq_prod_map_map hξ_meas.aemeasurable
        hY_meas.aemeasurable, hξ_law,
      lintegral_prod_symm _ (ENNReal.measurable_ofReal.comp hψ_meas).aemeasurable]
    calc ∫⁻ q, ∫⁻ ξ₀, ENNReal.ofReal (ψ (ξ₀, q)) ∂(P.sampleLaw i) ∂(μ.map Y)
        = ∫⁻ q, ENNReal.ofReal (∫ ξ₀, ψ (ξ₀, q) ∂P.sampleLaw i) ∂(μ.map Y) :=
          lintegral_congr fun q ↦ (ofReal_integral_eq_lintegral_ofReal
            (cost_ball_shift_diff_integrable hA1 hA5 hReg hζ0 hζr hA2 hA3 i q)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      _ ≤ ∫⁻ _, ENNReal.ofReal (16 * P.objectiveBound i ^ 2 * ζ ^ 2) ∂(μ.map Y) :=
          lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal
            (cost_ball_shift_diff_bound hA1 hA5 hReg hζ0 hζr hA2 hA3 i q)
      _ = ENNReal.ofReal (16 * P.objectiveBound i ^ 2 * ζ ^ 2) := by simp
  have hI : Integrable (fun ω ↦ ψ (ξ ω, Y ω)) μ :=
    ⟨(hψ_meas.comp (hξ_meas.prodMk hY_meas)).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm, show (fun ω ↦ ‖ψ (ξ ω, Y ω)‖ₑ) =
          fun ω ↦ ENNReal.ofReal (ψ (ξ ω, Y ω)) from funext fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]]
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hlint
  exact ⟨hI, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlint⟩
section MemLpIterates
variable [MeasurableSpace Ω] {R : ℝ} (hA1 : AssumpA1 P R) (hA5 : AssumpA5 P y₀ r)
  (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {ωc : ℝ}
  {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
  (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ)
include hA1 hA5 hReg hζ0 hζr hC
lemma memLp_banditRawState (t : ℕ) : MemLp (banditRawState C src δ η t) 2 src.prob :=
  MemLp.of_bound (banditRawState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t).aestronglyMeasurable
    R (Eventually.of_forall fun ω ↦ norm_banditRawState_le C src δ η hA1 hA5 hζ0 hζr t ω)
lemma memLp_banditPrimalState (t : ℕ) : MemLp (banditPrimalState C src δ η t) 2 src.prob :=
  MemLp.of_bound
    (banditPrimalState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t).aestronglyMeasurable
    R (Eventually.of_forall fun ω ↦ norm_banditPrimalState_le C src δ η hA1 hA5 hζ0 hζr t ω)
lemma memLp_banditDualState (hA4 : AssumpA4 P) (t : ℕ) :
    MemLp (banditDualState C src δ η t) 2 src.prob := by
  obtain ⟨B, _, hB⟩ := norm_banditDualState_le C src δ η hA1 hA4 hA5 hζ0 hζr t
  exact MemLp.of_bound
    (banditDualState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t).aestronglyMeasurable B
    (Eventually.of_forall hB)
lemma memLp_banditCopyState (t : ℕ) : MemLp (banditCopyState C src δ η t) 2 src.prob := by
  induction t with
  | zero =>
      exact MemLp.of_bound
        (banditCopyState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η 0).aestronglyMeasurable
        R (Eventually.of_forall fun ω ↦ norm_banditRawState_le C src δ η hA1 hA5 hζ0 hζr 0 ω)
  | succ t ih =>
      have hdiff_mem := (memLp_banditRawState hA1 hA5 hReg hζ0 hζr hC src δ η (t + 1)).sub ih
      have hcomm_coord (i : Fin n) : MemLp (fun ω ↦ C.eval (src.compSeed (t + 1) i ω)
          (banditRawState C src δ η (t + 1) ω i - banditCopyState C src δ η t ω i)) 2 src.prob := by
        let w := fun ω ↦ banditRawState C src δ η (t + 1) ω - banditCopyState C src δ η t ω
        let z := fun ω ↦ w ω i
        have hcoord : MemLp z 2 src.prob := hdiff_mem.mono ((PiLp.continuous_apply 2 _
          i).comp_aestronglyMeasurable hdiff_mem.aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ PiLp.norm_apply_le (w ω) i)
        have hz_past : Measurable[banditPastSigma src (t + 1)] z :=
          ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp
            (banditIterates_measurable hA1 hA5 hReg hζ0 hζr hC src δ η (t + 1)).1)).sub
            ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp
              ((banditIterates_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t).2.2.1.mono
                (banditStepSigma_le_past_succ src t) le_rfl)))
        have hz_meas := hz_past.mono (banditPastSigma_le src (t + 1)) le_rfl
        obtain ⟨hd, _⟩ := tonelli_comp_contraction hC (src.compSeed_meas (t + 1) i)
          (src.compSeed_law (t + 1) i) hz_meas hcoord (indep_of_indep_of_le
            (indep_compSeed_banditPastSigma src (t + 1) i) le_rfl
            (measurable_iff_comap_le.mp hz_past))
        change MemLp (fun ω ↦ C.eval (src.compSeed (t + 1) i ω) (z ω)) 2 src.prob
        rw [show (fun ω ↦ C.eval (src.compSeed (t + 1) i ω) (z ω)) =
            fun ω ↦ z ω - (z ω - C.eval (src.compSeed (t + 1) i ω) (z ω)) from by ext ω; abel_nf]
        exact hcoord.sub ((memLp_two_iff_integrable_sq_norm (hz_meas.sub (hC.2.2.2.1.comp
          ((src.compSeed_meas (t + 1) i).prodMk hz_meas))).aestronglyMeasurable).mpr hd)
      have hcomm_memLp : MemLp (banditCommUpdate C src δ η (t + 1)) 2 src.prob := by
        rw [memLp_two_iff_integrable_sq_norm (banditCommUpdate_measurable hA1 hA5 hReg hζ0 hζr hC
          src δ η (t + 1) |>.aestronglyMeasurable), show (fun ω ↦
            ‖banditCommUpdate C src δ η (t + 1) ω‖ ^ 2) = fun ω ↦ ∑ i : Fin n, ‖C.eval
              (src.compSeed (t + 1) i ω) (banditRawState C src δ η (t + 1) ω i -
                banditCopyState C src δ η t ω i)‖ ^ 2 from by ext ω; simp [PiLp.norm_sq_eq_of_L2]]
        exact integrable_finsetSum Finset.univ fun i _ ↦
          (hcomm_coord i).integrable_norm_pow (by norm_num)
      exact ih.add hcomm_memLp
end MemLpIterates
end MeasurabilityAndMemLp
end BanditAlgorithmIterates
end Papers.arxiv_2112_12373
