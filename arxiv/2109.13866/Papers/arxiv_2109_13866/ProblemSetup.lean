module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Shen, Yan Zhang, Scott Nivison, Zachary
   I. Bell, Michael M. Zavlanos, "Asynchronous Zeroth-Order Distributed Optimization with
   Residual Feedback", arXiv:2109.13866, https://arxiv.org/abs/2109.13866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.Moments.GaussianMoments
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Problem Setup and Asynchronous Trajectory for Residual-Feedback Zeroth-Order Optimization

Foundational spaces, smoothness assumptions, canonical probability space, and stochastic trajectory
for asynchronous distributed zeroth-order optimization with one-point residual feedback.

## Main declarations

* `Papers.arxiv_2109_13866.BlockEuclidean`,
  `Papers.arxiv_2109_13866.UniformBlockEuclidean`,
  `Papers.arxiv_2109_13866.blockEmbed`,
  `Papers.arxiv_2109_13866.blockGradProj`:
  block-partitioned Euclidean space `∏_{i=1}^N ℝ^{n_i}` equipped with the `ℓ²` inner product,
  isometric block coordinate embeddings, adjoint projections, and block gradient projections
  `\nabla_i f(x)`.
* `Papers.arxiv_2109_13866.IsSmoothLipschitzBoundedBelow`,
  `Papers.arxiv_2109_13866.abs_sub_sub_inner_le_of_assumption`,
  `Papers.arxiv_2109_13866.hasLipschitzGrad_iff_abs_sub_sub_inner_le`:
  standing `L₀`-Lipschitz, `L₁`-smooth, and lower-bounded objective assumption together with the
  full equivalence between `TauCeti.HasLipschitzGrad` and the quadratic Taylor sandwich.
* `Papers.arxiv_2109_13866.AsyncSampleSpace`,
  `Papers.arxiv_2109_13866.stepMeasure`,
  `Papers.arxiv_2109_13866.asyncMeasure`,
  `Papers.arxiv_2109_13866.selectedAgent`,
  `Papers.arxiv_2109_13866.samplePerturb`:
  canonical infinite-product probability space
  `(ℕ → Fin N × ∀ i, ℝ^{n_i}, (p ⊗ ∏_i N(0, I_{n_i}))^ℕ)` with marginal laws and mutual
  independence of step selections and blockwise Gaussian perturbations.
* `Papers.arxiv_2109_13866.asyncState`,
  `Papers.arxiv_2109_13866.asyncIterate`,
  `Papers.arxiv_2109_13866.asyncPrevQuery`,
  `Papers.arxiv_2109_13866.asyncGradEst`,
  `Papers.arxiv_2109_13866.memLp_two_asyncIterate_and_prevQuery`:
  asynchronous residual-feedback trajectory, prefix factorization through
  `(Finset.range k).restrict`, independence from current and future steps, and inductive `L²`
  integrability of iterates, stored query points, and gradient estimators on general heterogeneous
  `BlockEuclidean N n`.

## Source correspondence

Formalizes Section 2 and Algorithm 1 of Yi Shen, Yan Zhang, Scott Nivison, Zachary I. Bell, and
Michael M. Zavlanos, "Asynchronous Zeroth-Order Distributed Optimization with Residual Feedback"
(`arXiv:2109.13866v1`, `root.tex`):

* Section 2, joint decision vector and block projections `\nabla_i f(x)`:
  `BlockEuclidean`, `UniformBlockEuclidean`, `blockEmbed`, `adjoint_blockEmbed_apply`,
  `norm_sq_eq_sum_adjoint_blockEmbed`, `blockGradProj`, `norm_blockGradProj`,
  `norm_sq_eq_sum_blockGradProj`, `inner_blockGradProj_right`,
  `inner_eq_inner_blockGradProj_of_mem_range`.
* Assumption 1 (`root.tex`, lines 143–153) and quadratic smoothness equivalence
  (Eq. (6)): `IsSmoothLipschitzBoundedBelow`,
  `abs_sub_sub_inner_le_of_assumption`, `hasLipschitzGrad_iff_abs_sub_sub_inner_le`.
* Definition 1 (`root.tex`, lines 200–203), residual-feedback estimator (Eq. (10)), update rule
  (Eq. (11)), and Algorithm 1 (`root.tex`, lines 281–295): `AsyncSampleSpace`, `stepMeasure`,
  `asyncMeasure`, `selectedAgent`, `samplePerturb`, `asyncState`, `asyncIterate`, `asyncPrevQuery`,
  `asyncGradEst`, and `memLp_two_asyncIterate_and_prevQuery`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2109_13866

/-! ### Section 1: Block Euclidean Space and Block Projections -/

section BlockSpace

/-- Block-partitioned Euclidean space `∏_{i : Fin N} ℝ^{n i}` endowed with the `ℓ²` inner
product and norm. -/
abbrev BlockEuclidean (N : ℕ) (n : Fin N → ℕ) : Type :=
  PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (n i)))

/-- Uniform block-partitioned Euclidean space `(ℝ^d)^N` where every agent has local dimension `d`.
-/
abbrev UniformBlockEuclidean (N d : ℕ) : Type :=
  BlockEuclidean N (fun _ ↦ d)

/-- Canonical isometric embedding of the `i`-th local Euclidean block `ℝ^{n i}` into
`BlockEuclidean N n`, placing zeros in all blocks `j ≠ i`. -/
@[expose]
noncomputable def blockEmbed {N : ℕ} {n : Fin N → ℕ} (i : Fin N) :
    EuclideanSpace ℝ (Fin (n i)) →ₗᵢ[ℝ] BlockEuclidean N n where
  toLinearMap :=
    (WithLp.linearEquiv 2 ℝ (∀ j : Fin N, EuclideanSpace ℝ (Fin (n j)))).symm.toLinearMap ∘ₗ
      LinearMap.single ℝ (fun j : Fin N ↦ EuclideanSpace ℝ (Fin (n j))) i
  norm_map' u := by
    have hsq :
        ‖((WithLp.linearEquiv 2 ℝ (∀ j : Fin N, EuclideanSpace ℝ (Fin (n j)))).symm.toLinearMap ∘ₗ
          LinearMap.single ℝ (fun j : Fin N ↦ EuclideanSpace ℝ (Fin (n j))) i) u‖ ^ 2 =
          ‖u‖ ^ 2 := by
      change ‖(PiLp.single 2 i u : BlockEuclidean N n)‖ ^ 2 = ‖u‖ ^ 2
      rw [PiLp.norm_sq_eq_of_L2]
      refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
      · simp [PiLp.single_eq_of_ne (β := fun k : Fin N ↦ EuclideanSpace ℝ (Fin (n k))) 2 hj]
      · simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Pointwise evaluation of `blockEmbed i u` as `PiLp.single 2 i u`. -/
theorem blockEmbed_apply {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (u : EuclideanSpace ℝ (Fin (n i))) :
    blockEmbed i u = (PiLp.single 2 i u : BlockEuclidean N n) := rfl

/-- Evaluating `blockEmbed i u` at its own block `i` recovers `u`. -/
@[simp]
theorem blockEmbed_apply_same {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (u : EuclideanSpace ℝ (Fin (n i))) :
    blockEmbed i u i = u :=
  PiLp.single_eq_same (β := fun k : Fin N ↦ EuclideanSpace ℝ (Fin (n k))) 2 i u

/-- Evaluating `blockEmbed i u` at any other block `j ≠ i` yields `0`. -/
@[simp]
theorem blockEmbed_apply_ne {N : ℕ} {n : Fin N → ℕ} {i j : Fin N} (hij : j ≠ i)
    (u : EuclideanSpace ℝ (Fin (n i))) :
    blockEmbed i u j = 0 :=
  PiLp.single_eq_of_ne (β := fun k : Fin N ↦ EuclideanSpace ℝ (Fin (n k))) 2 hij u

/-- Inner product of `v : BlockEuclidean N n` with an embedded block vector `blockEmbed i u`. -/
theorem inner_blockEmbed_eq {N : ℕ} {n : Fin N → ℕ} (v : BlockEuclidean N n) (i : Fin N)
    (u : EuclideanSpace ℝ (Fin (n i))) :
    ⟪v, blockEmbed i u⟫ = ⟪v i, u⟫ := by
  rw [PiLp.inner_apply]
  refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  · rw [blockEmbed_apply_ne hj, inner_zero_right]
  · rw [blockEmbed_apply_same]

/-- Inner product of an embedded block vector `blockEmbed i u` with `v : BlockEuclidean N n`. -/
theorem inner_blockEmbed_left {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (u : EuclideanSpace ℝ (Fin (n i))) (v : BlockEuclidean N n) :
    ⟪blockEmbed i u, v⟫ = ⟪u, v i⟫ := by
  rw [real_inner_comm, inner_blockEmbed_eq, real_inner_comm]

/-- The adjoint of `blockEmbed i` extracts the `i`-th coordinate block `v i`. -/
theorem adjoint_blockEmbed_apply {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (v : BlockEuclidean N n) :
    (blockEmbed i).adjoint v = v i := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [LinearMap.adjoint_inner_left]
  exact inner_blockEmbed_eq v i u

/-- Pythagorean decomposition of `‖v‖ ^ 2` across the adjoints of the block embeddings. -/
theorem norm_sq_eq_sum_adjoint_blockEmbed {N : ℕ} {n : Fin N → ℕ} :
    ∀ v : BlockEuclidean N n, ‖v‖ ^ 2 = ∑ i : Fin N, ‖(blockEmbed i).adjoint v‖ ^ 2 := by
  intro v
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adjoint_blockEmbed_apply]

/-- Orthogonal projection onto the `i`-th coordinate block in `BlockEuclidean N n`, zeroing out
all coordinates outside block `i` (representing `\nabla_i f(x)` in the ambient space). -/
@[expose]
noncomputable def blockGradProj {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (v : BlockEuclidean N n) : BlockEuclidean N n :=
  blockEmbed i ((blockEmbed i).adjoint v)

/-- Defining formula for `blockGradProj`. -/
theorem blockGradProj_def {N : ℕ} {n : Fin N → ℕ} (i : Fin N) (v : BlockEuclidean N n) :
    blockGradProj i v = blockEmbed i ((blockEmbed i).adjoint v) := rfl

/-- Coordinate representation of `blockGradProj i v` as `PiLp.single 2 i (v i)`. -/
theorem blockGradProj_eq_single {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (v : BlockEuclidean N n) :
    blockGradProj i v = (PiLp.single 2 i (v i) : BlockEuclidean N n) := by
  rw [blockGradProj_def, adjoint_blockEmbed_apply, blockEmbed_apply]

/-- On block `i`, `blockGradProj i v` agrees with `v i`. -/
@[simp]
theorem blockGradProj_apply_same {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (v : BlockEuclidean N n) :
    blockGradProj i v i = v i := by
  rw [blockGradProj_def, adjoint_blockEmbed_apply, blockEmbed_apply_same]

/-- Off block `i` (`j ≠ i`), `blockGradProj i v` vanishes. -/
@[simp]
theorem blockGradProj_apply_ne {N : ℕ} {n : Fin N → ℕ} {i j : Fin N} (hij : j ≠ i)
    (v : BlockEuclidean N n) :
    blockGradProj i v j = 0 := by
  rw [blockGradProj_def, blockEmbed_apply_ne hij]

/-- `blockGradProj i` fixes every embedded vector `blockEmbed i u`. -/
@[simp]
theorem blockGradProj_blockEmbed {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (u : EuclideanSpace ℝ (Fin (n i))) :
    blockGradProj i (blockEmbed i u) = blockEmbed i u := by
  rw [blockGradProj_def, adjoint_blockEmbed_apply, blockEmbed_apply_same]

/-- Norm of the `i`-th block projection equals the norm of the `i`-th coordinate block. -/
theorem norm_blockGradProj {N : ℕ} {n : Fin N → ℕ} (i : Fin N) (v : BlockEuclidean N n) :
    ‖blockGradProj i v‖ = ‖v i‖ := by
  rw [blockGradProj_def, (blockEmbed i).norm_map, adjoint_blockEmbed_apply]

/-- Norm of `blockGradProj i v` equals `‖(blockEmbed i).adjoint v‖`. -/
theorem norm_blockGradProj_eq_norm_adjoint {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (v : BlockEuclidean N n) :
    ‖blockGradProj i v‖ = ‖(blockEmbed i).adjoint v‖ := by
  rw [blockGradProj_def, (blockEmbed i).norm_map]

/-- Pythagorean decomposition `‖v‖ ^ 2 = ∑ i : Fin N, ‖blockGradProj i v‖ ^ 2`. -/
theorem norm_sq_eq_sum_blockGradProj {N : ℕ} {n : Fin N → ℕ} :
    ∀ v : BlockEuclidean N n, ‖v‖ ^ 2 = ∑ i : Fin N, ‖blockGradProj i v‖ ^ 2 := by
  intro v
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_blockGradProj]

/-- Self-adjointness of `blockGradProj i`: `⟪v, blockGradProj i w⟫ = ⟪blockGradProj i v, w⟫`. -/
theorem inner_blockGradProj_right {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (v w : BlockEuclidean N n) :
    ⟪v, blockGradProj i w⟫ = ⟪blockGradProj i v, w⟫ := by
  simp_rw [blockGradProj_def, inner_blockEmbed_eq, inner_blockEmbed_left,
    adjoint_blockEmbed_apply]

/-- Self-adjointness of `blockGradProj i` (left variant):
`⟪blockGradProj i v, w⟫ = ⟪v, blockGradProj i w⟫`. -/
theorem inner_blockGradProj_left {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (v w : BlockEuclidean N n) :
    ⟪blockGradProj i v, w⟫ = ⟪v, blockGradProj i w⟫ :=
  (inner_blockGradProj_right i v w).symm

/-- Inner product against `blockGradProj i w` reduces to the `i`-th coordinate inner product
`⟪v i, w i⟫`. -/
theorem inner_blockGradProj_eq_inner_coord {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (v w : BlockEuclidean N n) :
    ⟪v, blockGradProj i w⟫ = ⟪v i, w i⟫ := by
  rw [blockGradProj_def, inner_blockEmbed_eq, adjoint_blockEmbed_apply]

/-- For any vector `w` supported in block `i` (`w ∈ Set.range (blockEmbed i)`),
`⟪v, w⟫ = ⟪blockGradProj i v, w⟫`. -/
theorem inner_eq_inner_blockGradProj_of_mem_range {N : ℕ} {n : Fin N → ℕ} {i : Fin N}
    (v : BlockEuclidean N n) {w : BlockEuclidean N n}
    (hw : w ∈ Set.range (blockEmbed i)) :
    ⟪v, w⟫ = ⟪blockGradProj i v, w⟫ := by
  obtain ⟨u, rfl⟩ := hw
  nth_rw 1 [← blockGradProj_blockEmbed i u]
  exact inner_blockGradProj_right i v (blockEmbed i u)

/-- Linear-range variant of `inner_eq_inner_blockGradProj_of_mem_range`. -/
theorem inner_eq_inner_blockGradProj_of_mem_linearRange {N : ℕ} {n : Fin N → ℕ} {i : Fin N}
    (v : BlockEuclidean N n) {w : BlockEuclidean N n}
    (hw : w ∈ LinearMap.range (blockEmbed i).toLinearMap) :
    ⟪v, w⟫ = ⟪blockGradProj i v, w⟫ :=
  inner_eq_inner_blockGradProj_of_mem_range v hw

/-- `blockGradProj i` maps `0` to `0`. -/
@[simp]
theorem blockGradProj_zero {N : ℕ} {n : Fin N → ℕ} (i : Fin N) :
    blockGradProj i (0 : BlockEuclidean N n) = 0 := by
  simp [blockGradProj_def]

/-- `blockGradProj i` is additive. -/
theorem blockGradProj_add {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (v w : BlockEuclidean N n) :
    blockGradProj i (v + w) = blockGradProj i v + blockGradProj i w := by
  simp [blockGradProj_def]

/-- `blockGradProj i` is `ℝ`-homogeneous. -/
theorem blockGradProj_smul {N : ℕ} {n : Fin N → ℕ} (i : Fin N) (c : ℝ)
    (v : BlockEuclidean N n) :
    blockGradProj i (c • v) = c • blockGradProj i v := by
  simp [blockGradProj_def]

/-- `blockGradProj i` is idempotent: `blockGradProj i (blockGradProj i v) = blockGradProj i v`. -/
@[simp]
theorem blockGradProj_idem {N : ℕ} {n : Fin N → ℕ} (i : Fin N) (v : BlockEuclidean N n) :
    blockGradProj i (blockGradProj i v) = blockGradProj i v := by
  rw [blockGradProj_def, adjoint_blockEmbed_apply, blockGradProj_apply_same,
    ← adjoint_blockEmbed_apply, ← blockGradProj_def]

end BlockSpace

/-! ### Section 2: Objective Regularity Assumption and Quadratic Smoothness Equivalence -/

section SmoothnessAssumption

/-- Standing regularity assumptions on the objective `f : E → ℝ` with gradient `gradf : E → E`:
`0 ≤ L₀`, global `L₀`-Lipschitz continuity of `f`, global `L₁`-Lipschitz continuity of `gradf`
(`TauCeti.HasLipschitzGrad L₁ f gradf`), and global lower boundedness `fStar ≤ f x`. -/
@[expose]
def IsSmoothLipschitzBoundedBelow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L₀ L₁ fStar : ℝ) (f : E → ℝ) (gradf : E → E) : Prop :=
  0 ≤ L₀ ∧ (∀ x y : E, |f x - f y| ≤ L₀ * ‖x - y‖) ∧
    TauCeti.HasLipschitzGrad L₁ f gradf ∧ (∀ x : E, fStar ≤ f x)

/-- Defining formula for `IsSmoothLipschitzBoundedBelow`. -/
theorem isSmoothLipschitzBoundedBelow_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L₀ L₁ fStar : ℝ) (f : E → ℝ) (gradf : E → E) :
    IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf =
      (0 ≤ L₀ ∧ (∀ x y : E, |f x - f y| ≤ L₀ * ‖x - y‖) ∧
        TauCeti.HasLipschitzGrad L₁ f gradf ∧ (∀ x : E, fStar ≤ f x)) := rfl

/-- Characterization of `IsSmoothLipschitzBoundedBelow`. -/
@[simp, grind =]
theorem isSmoothLipschitzBoundedBelow_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L₀ L₁ fStar : ℝ} {f : E → ℝ} {gradf : E → E} :
    IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf ↔
      0 ≤ L₀ ∧ (∀ x y : E, |f x - f y| ≤ L₀ * ‖x - y‖) ∧
        TauCeti.HasLipschitzGrad L₁ f gradf ∧ (∀ x : E, fStar ≤ f x) := Iff.rfl

namespace IsSmoothLipschitzBoundedBelow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L₀ L₁ fStar : ℝ} {f : E → ℝ} {gradf : E → E}

/-- Nonnegativity of the objective Lipschitz constant `L₀`. -/
theorem nonneg_lip (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf) : 0 ≤ L₀ := h.1

/-- Global `L₀`-Lipschitz bound `|f x - f y| ≤ L₀ * ‖x - y‖`. -/
theorem lipschitz_bound (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf) (x y : E) :
    |f x - f y| ≤ L₀ * ‖x - y‖ := h.2.1 x y

/-- Coordinate-free `L₁`-smoothness `TauCeti.HasLipschitzGrad L₁ f gradf`. -/
theorem hasLipschitzGrad (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf) :
    TauCeti.HasLipschitzGrad L₁ f gradf := h.2.2.1

/-- Global lower bound `fStar ≤ f x`. -/
theorem le_apply (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf) (x : E) :
    fStar ≤ f x := h.2.2.2 x

/-- Continuity of `f` under `IsSmoothLipschitzBoundedBelow`. -/
theorem continuous (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf) :
    Continuous f :=
  (LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal L₀ h.nonneg_lip, Real.dist_eq, dist_eq_norm]
    exact h.lipschitz_bound x y).continuous

/-- Borel measurability of `f` under `IsSmoothLipschitzBoundedBelow`. -/
theorem measurable [MeasurableSpace E] [BorelSpace E]
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf) :
    Measurable f :=
  h.continuous.measurable

end IsSmoothLipschitzBoundedBelow

/-- Quadratic Taylor sandwich `|f y - f x - ⟪gradf x, y - x⟫| ≤ L₁ / 2 * ‖x - y‖ ^ 2`
implied by `IsSmoothLipschitzBoundedBelow`. -/
theorem abs_sub_sub_inner_le_of_assumption {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L₀ L₁ fStar : ℝ} {f : E → ℝ} {gradf : E → E}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf) (x y : E) :
    |f y - f x - ⟪gradf x, y - x⟫| ≤ L₁ / 2 * ‖x - y‖ ^ 2 := by
  simpa only [norm_sub_rev] using h.hasLipschitzGrad.abs_sub_sub_inner_le x y

/-- Full equivalence between coordinate-free `L₁`-smoothness `TauCeti.HasLipschitzGrad L₁ f gradf`
and the quadratic Taylor sandwich `|f y - f x - ⟪gradf x, y - x⟫| ≤ L₁ / 2 * ‖x - y‖ ^ 2`
(established on any real inner product space via the four-point parallelogram identity). -/
theorem hasLipschitzGrad_iff_abs_sub_sub_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L₁ : ℝ} {f : E → ℝ} {gradf : E → E} :
    TauCeti.HasLipschitzGrad L₁ f gradf ↔
      0 ≤ L₁ ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
        ∀ x y : E, |f y - f x - ⟪gradf x, y - x⟫| ≤ L₁ / 2 * ‖x - y‖ ^ 2 := by
  refine ⟨fun h ↦ ⟨h.nonneg, h.hasFDerivAt, fun x y ↦ ?_⟩, ?_⟩
  · simpa only [norm_sub_rev] using h.abs_sub_sub_inner_le x y
  · rintro ⟨hL, hf, hquad⟩
    refine ⟨hL, hf, fun x y ↦ ?_⟩
    set d : E := gradf x - gradf y
    by_cases hd0 : d = 0
    · rw [show ‖gradf x - gradf y‖ = ‖d‖ from rfl, hd0, norm_zero]
      exact mul_nonneg hL (norm_nonneg _)
    · have hxy_ne : x ≠ y := by
        rintro rfl
        exact hd0 (sub_self (gradf x))
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy_ne)
      set m : E := (1 / 2 : ℝ) • (x + y)
      set h : E := (1 / 2 : ℝ) • (y - x)
      set v : E := (‖h‖ / ‖d‖) • d
      set p : E := m - v
      set q : E := m + v
      have hxp_norm : ‖x - p‖ ^ 2 = ‖h - v‖ ^ 2 := by
        rw [norm_sub_rev x p, show p - x = h - v by dsimp [p, m, h]; module]
      have hyp_norm : ‖y - p‖ ^ 2 = ‖h + v‖ ^ 2 := by
        rw [show y - p = h + v by dsimp [p, m, h]; module]
      have hyq_norm : ‖y - q‖ ^ 2 = ‖h - v‖ ^ 2 := by
        rw [norm_sub_rev y q, show q - y = -(h - v) by dsimp [q, m, h]; module, norm_neg]
      have hxq_norm : ‖x - q‖ ^ 2 = ‖h + v‖ ^ 2 := by
        rw [show x - q = -(h + v) by dsimp [q, m, h]; module, norm_neg]
      have h1 : f p - f x - ⟪gradf x, p - x⟫ ≤ L₁ / 2 * ‖h - v‖ ^ 2 := by
        simpa [hxp_norm] using (abs_le.1 (hquad x p)).2
      have h2 : -(L₁ / 2 * ‖h + v‖ ^ 2) ≤ f p - f y - ⟪gradf y, p - y⟫ := by
        simpa [hyp_norm] using (abs_le.1 (hquad y p)).1
      have h3 : f q - f y - ⟪gradf y, q - y⟫ ≤ L₁ / 2 * ‖h - v‖ ^ 2 := by
        simpa [hyq_norm] using (abs_le.1 (hquad y q)).2
      have h4 : -(L₁ / 2 * ‖h + v‖ ^ 2) ≤ f q - f x - ⟪gradf x, q - x⟫ := by
        simpa [hxq_norm] using (abs_le.1 (hquad x q)).1
      have hinner : -⟪gradf x, p - x⟫ + ⟪gradf y, p - y⟫ - ⟪gradf y, q - y⟫ +
          ⟪gradf x, q - x⟫ = 2 * ⟪d, v⟫ := by
        have hqx : q - x = (p - x) + (2 : ℝ) • v := by dsimp [p, q]; module
        have hqy : q - y = (p - y) + (2 : ℝ) • v := by dsimp [p, q]; module
        have hsx : ⟪gradf x, (2 : ℝ) • v⟫ = 2 * ⟪gradf x, v⟫ := by
          simpa using real_inner_smul_right (gradf x) v (2 : ℝ)
        have hsy : ⟪gradf y, (2 : ℝ) • v⟫ = 2 * ⟪gradf y, v⟫ := by
          simpa using real_inner_smul_right (gradf y) v (2 : ℝ)
        rw [hqx, hqy, inner_add_right, inner_add_right, hsx, hsy, inner_sub_left]
        ring
      have hpara : ‖h + v‖ ^ 2 + ‖h - v‖ ^ 2 = 2 * ‖h‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
        linarith [norm_add_sq_real h v, norm_sub_sq_real h v]
      have hsum : 2 * ⟪d, v⟫ ≤ L₁ * (‖h + v‖ ^ 2 + ‖h - v‖ ^ 2) := by
        linarith
      have h2dv : 2 * ⟪d, v⟫ ≤ 2 * L₁ * (‖h‖ ^ 2 + ‖v‖ ^ 2) := by
        rw [hpara] at hsum
        linarith
      have hh_norm : ‖h‖ = ‖x - y‖ / 2 := by
        dsimp only [h]
        rw [norm_smul, norm_sub_rev, Real.norm_of_nonneg (by positivity)]
        ring
      have hh_pos : 0 < ‖h‖ := by linarith
      have hv_norm : ‖v‖ = ‖h‖ := by
        dsimp only [v]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd_pos.ne']
      have hdv : ⟪d, v⟫ = ‖h‖ * ‖d‖ := by
        dsimp only [v]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          div_mul_cancel₀ _ hd_pos.ne']
      rw [hdv, hv_norm] at h2dv
      have hmul : (2 * ‖h‖) * ‖d‖ ≤ (2 * ‖h‖) * (2 * L₁ * ‖h‖) := by
        linarith
      have hd_le : ‖d‖ ≤ 2 * L₁ * ‖h‖ :=
        le_of_mul_le_mul_left hmul (by positivity)
      calc ‖gradf x - gradf y‖
          = ‖d‖ := rfl
        _ ≤ 2 * L₁ * ‖h‖ := hd_le
        _ = L₁ * ‖x - y‖ := by rw [hh_norm]; ring

end SmoothnessAssumption

/-! ### Section 3: Canonical Asynchronous Sample Space and Algorithm 1 Trajectory -/

section AsyncTrajectory

/-- Canonical sample space `ℕ → Fin N × ((i : Fin N) → ℝ^{n i})` for asynchronous
residual-feedback optimization: each step `t : ℕ` draws an active agent `i_t : Fin N` and
independent local Gaussian directions `u_t i : ℝ^{n i}` for every agent `i : Fin N`. -/
abbrev AsyncSampleSpace (N : ℕ) (n : Fin N → ℕ) : Type :=
  ℕ → (Fin N × ((i : Fin N) → EuclideanSpace ℝ (Fin (n i))))

/-- Single-step product measure
`p.toMeasure ⊗ Measure.pi (fun i ↦ stdGaussian (EuclideanSpace ℝ (Fin (n i))))`. -/
@[expose]
noncomputable def stepMeasure {N : ℕ} (p : PMF (Fin N)) (n : Fin N → ℕ) :
    Measure (Fin N × ((i : Fin N) → EuclideanSpace ℝ (Fin (n i)))) :=
  p.toMeasure.prod
    (Measure.pi fun i : Fin N ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i))))

/-- Defining formula for `stepMeasure`. -/
theorem stepMeasure_def {N : ℕ} (p : PMF (Fin N)) (n : Fin N → ℕ) :
    stepMeasure p n =
      p.toMeasure.prod
        (Measure.pi fun i : Fin N ↦
          ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))) := rfl

/-- Canonical infinite-product probability measure on `AsyncSampleSpace N n`. -/
@[expose]
noncomputable def asyncMeasure {N : ℕ} (p : PMF (Fin N)) (n : Fin N → ℕ) :
    Measure (AsyncSampleSpace N n) :=
  Measure.infinitePi (fun _ : ℕ ↦ stepMeasure p n)

/-- Defining formula for `asyncMeasure`. -/
theorem asyncMeasure_def {N : ℕ} (p : PMF (Fin N)) (n : Fin N → ℕ) :
    asyncMeasure p n = Measure.infinitePi (fun _ : ℕ ↦ stepMeasure p n) := rfl

instance instIsProbabilityMeasureStepMeasure {N : ℕ} (p : PMF (Fin N)) (n : Fin N → ℕ) :
    IsProbabilityMeasure (stepMeasure p n) := by
  rw [stepMeasure_def]
  infer_instance

/-- `stepMeasure p n` is a probability measure. -/
theorem isProbabilityMeasure_stepMeasure {N : ℕ} (p : PMF (Fin N)) (n : Fin N → ℕ) :
    IsProbabilityMeasure (stepMeasure p n) :=
  inferInstance

instance instIsProbabilityMeasureAsyncMeasure {N : ℕ} (p : PMF (Fin N)) (n : Fin N → ℕ) :
    IsProbabilityMeasure (asyncMeasure p n) := by
  rw [asyncMeasure_def]
  infer_instance

/-- `asyncMeasure p n` is a probability measure. -/
theorem isProbabilityMeasure_asyncMeasure {N : ℕ} (p : PMF (Fin N)) (n : Fin N → ℕ) :
    IsProbabilityMeasure (asyncMeasure p n) :=
  inferInstance

/-- Active agent index `i_t : Fin N` selected at iteration `t`. -/
@[expose]
def selectedAgent {N : ℕ} {n : Fin N → ℕ} (t : ℕ) (ω : AsyncSampleSpace N n) : Fin N :=
  (ω t).1

/-- Defining formula for `selectedAgent`. -/
theorem selectedAgent_def {N : ℕ} {n : Fin N → ℕ} (t : ℕ) (ω : AsyncSampleSpace N n) :
    selectedAgent t ω = (ω t).1 := rfl

/-- Block perturbation tuple `((i : Fin N) → ℝ^{n i})` sampled at iteration `t`. -/
@[expose]
def samplePerturbAll {N : ℕ} {n : Fin N → ℕ} (t : ℕ) (ω : AsyncSampleSpace N n) :
    (i : Fin N) → EuclideanSpace ℝ (Fin (n i)) :=
  (ω t).2

/-- Local Gaussian perturbation `u_{t, i} : EuclideanSpace ℝ (Fin (n i))` for agent `i` at
iteration `t`. -/
@[expose]
def samplePerturb {N : ℕ} {n : Fin N → ℕ} (t : ℕ) (ω : AsyncSampleSpace N n) (i : Fin N) :
    EuclideanSpace ℝ (Fin (n i)) :=
  (ω t).2 i

/-- Defining formula for `samplePerturbAll`. -/
theorem samplePerturbAll_def {N : ℕ} {n : Fin N → ℕ} (t : ℕ) (ω : AsyncSampleSpace N n) :
    samplePerturbAll t ω = (ω t).2 := rfl

/-- Defining formula for `samplePerturb`. -/
theorem samplePerturb_def {N : ℕ} {n : Fin N → ℕ} (t : ℕ) (ω : AsyncSampleSpace N n)
    (i : Fin N) :
    samplePerturb t ω i = (ω t).2 i := rfl

/-- Measurability of `selectedAgent t`. -/
@[fun_prop]
theorem measurable_selectedAgent {N : ℕ} {n : Fin N → ℕ} (t : ℕ) :
    Measurable (selectedAgent (N := N) (n := n) t) :=
  measurable_fst.comp (measurable_pi_apply t)

/-- Measurability of `samplePerturbAll t`. -/
@[fun_prop]
theorem measurable_samplePerturbAll {N : ℕ} {n : Fin N → ℕ} (t : ℕ) :
    Measurable (samplePerturbAll (N := N) (n := n) t) :=
  measurable_snd.comp (measurable_pi_apply t)

/-- Measurability of `fun ω ↦ samplePerturb t ω i`. -/
@[fun_prop]
theorem measurable_samplePerturb {N : ℕ} {n : Fin N → ℕ} (t : ℕ) (i : Fin N) :
    Measurable (fun ω : AsyncSampleSpace N n ↦ samplePerturb t ω i) :=
  (measurable_pi_apply i).comp (measurable_samplePerturbAll t)

/-- Marginal distribution of `selectedAgent t` under `asyncMeasure p n` is `p.toMeasure`. -/
theorem selectedAgent_hasLaw {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N)) (t : ℕ) :
    ProbabilityTheory.HasLaw (selectedAgent (n := n) t) p.toMeasure (asyncMeasure p n) := by
  refine ⟨(measurable_selectedAgent t).aemeasurable, ?_⟩
  change (asyncMeasure p n).map (Prod.fst ∘ fun ω ↦ ω t) = p.toMeasure
  rw [← Measure.map_map measurable_fst (measurable_pi_apply t), asyncMeasure_def,
    Measure.infinitePi_map_eval, stepMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- Marginal distribution of `samplePerturbAll t` under `asyncMeasure p n` is the product measure
`Measure.pi fun i ↦ stdGaussian (EuclideanSpace ℝ (Fin (n i)))`. -/
theorem samplePerturbAll_hasLaw {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N)) (t : ℕ) :
    ProbabilityTheory.HasLaw (samplePerturbAll (N := N) (n := n) t)
      (Measure.pi fun i : Fin N ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i))))
      (asyncMeasure p n) := by
  refine ⟨(measurable_samplePerturbAll t).aemeasurable, ?_⟩
  change (asyncMeasure p n).map (Prod.snd ∘ fun ω ↦ ω t) =
    Measure.pi fun i : Fin N ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))
  rw [← Measure.map_map measurable_snd (measurable_pi_apply t), asyncMeasure_def,
    Measure.infinitePi_map_eval, stepMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- Marginal distribution of `fun ω ↦ samplePerturb t ω i` under `asyncMeasure p n` is
`stdGaussian (EuclideanSpace ℝ (Fin (n i)))`. -/
theorem samplePerturb_hasLaw {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N)) (t : ℕ) (i : Fin N) :
    ProbabilityTheory.HasLaw (fun ω : AsyncSampleSpace N n ↦ samplePerturb t ω i)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))) (asyncMeasure p n) := by
  refine ⟨(measurable_samplePerturb t i).aemeasurable, ?_⟩
  have heq : (fun ω : AsyncSampleSpace N n ↦ samplePerturb t ω i) =
      (fun v : (j : Fin N) → EuclideanSpace ℝ (Fin (n j)) ↦ v i) ∘
        samplePerturbAll (N := N) (n := n) t := rfl
  rw [heq, ← Measure.map_map (measurable_pi_apply i) (measurable_samplePerturbAll t),
    (samplePerturbAll_hasLaw p t).map_eq]
  exact (MeasureTheory.measurePreserving_eval
    (fun j : Fin N ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n j)))) i).map_eq

/-- Mutual independence of the step pairs `ω ↦ ω t` across `t : ℕ` under `asyncMeasure p n`. -/
theorem iIndepFun_step {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N)) :
    ProbabilityTheory.iIndepFun (fun t (ω : AsyncSampleSpace N n) ↦ ω t)
      (asyncMeasure p n) := by
  rw [asyncMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ stepMeasure p n)
    (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

/-- Independence of `selectedAgent t` and `samplePerturbAll t` at any step `t` under
`asyncMeasure p n`. -/
theorem indepFun_selectedAgent_samplePerturbAll {N : ℕ} {n : Fin N → ℕ}
    (p : PMF (Fin N)) (t : ℕ) :
    ProbabilityTheory.IndepFun (selectedAgent (n := n) t)
      (samplePerturbAll (N := N) (n := n) t) (asyncMeasure p n) := by
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_selectedAgent t).aemeasurable (measurable_samplePerturbAll t).aemeasurable,
    (selectedAgent_hasLaw p t).map_eq, (samplePerturbAll_hasLaw p t).map_eq]
  have hpair : (fun ω : AsyncSampleSpace N n ↦ (selectedAgent t ω, samplePerturbAll t ω)) =
      fun ω ↦ ω t := rfl
  rw [hpair, asyncMeasure_def, Measure.infinitePi_map_eval, stepMeasure_def]

/-- Independence of `selectedAgent t` and `fun ω ↦ samplePerturb t ω i` at any step `t` and
agent `i` under `asyncMeasure p n`. -/
theorem indepFun_selectedAgent_samplePerturb {N : ℕ} {n : Fin N → ℕ}
    (p : PMF (Fin N)) (t : ℕ) (i : Fin N) :
    ProbabilityTheory.IndepFun (selectedAgent (n := n) t)
      (fun ω : AsyncSampleSpace N n ↦ samplePerturb t ω i) (asyncMeasure p n) :=
  (indepFun_selectedAgent_samplePerturbAll p t).comp measurable_id (measurable_pi_apply i)

/-- Joint state `(x_t, y_t)` of Algorithm 1 at iteration `t`, where `x_t` is the joint decision
vector in `BlockEuclidean N n` and `y_t i` is the most recent queried point
`x_{t - M} + μ_i • blockEmbed i u_{t - M}` for agent `i` (initialized to `x₀` at `t = 0`). -/
@[expose]
noncomputable def asyncState {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) :
    ℕ → AsyncSampleSpace N n → BlockEuclidean N n × (Fin N → BlockEuclidean N n)
  | 0, _ => (x₀, fun _ ↦ x₀)
  | t + 1, ω =>
    let st := asyncState f μ α x₀ t ω
    let i := selectedAgent t ω
    let u := samplePerturb t ω i
    let q := st.1 + μ i • blockEmbed i u
    let g := ((f q - f (st.2 i)) / μ i) • blockEmbed i u
    (st.1 - α i • g, Function.update st.2 i q)

/-- Joint decision iterate `x_t` produced by Algorithm 1 at time `t`. -/
@[expose]
noncomputable def asyncIterate {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (t : ℕ)
    (ω : AsyncSampleSpace N n) : BlockEuclidean N n :=
  (asyncState f μ α x₀ t ω).1

/-- Defining formula for `asyncIterate`. -/
theorem asyncIterate_def {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (t : ℕ)
    (ω : AsyncSampleSpace N n) :
    asyncIterate f μ α x₀ t ω = (asyncState f μ α x₀ t ω).1 := rfl

/-- Stored previous query vector `y_{t, i} = x_{t - M} + μ_i • blockEmbed i u_{t - M}` for
agent `i` at time `t`. -/
@[expose]
noncomputable def asyncPrevQuery {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (t : ℕ)
    (ω : AsyncSampleSpace N n) : Fin N → BlockEuclidean N n :=
  (asyncState f μ α x₀ t ω).2

/-- Defining formula for `asyncPrevQuery`. -/
theorem asyncPrevQuery_def {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (t : ℕ)
    (ω : AsyncSampleSpace N n) :
    asyncPrevQuery f μ α x₀ t ω = (asyncState f μ α x₀ t ω).2 := rfl

/-- Asynchronous residual-feedback zeroth-order gradient estimator `G_{μ_i}(x_t)` for agent `i`
at time `t`. -/
@[expose]
noncomputable def asyncGradEst {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (i : Fin N) (t : ℕ)
    (ω : AsyncSampleSpace N n) : BlockEuclidean N n :=
  ((f (asyncIterate f μ α x₀ t ω + μ i • blockEmbed i (samplePerturb t ω i)) -
    f (asyncPrevQuery f μ α x₀ t ω i)) / μ i) • blockEmbed i (samplePerturb t ω i)

/-- Defining formula for `asyncGradEst`. -/
theorem asyncGradEst_def {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (i : Fin N) (t : ℕ)
    (ω : AsyncSampleSpace N n) :
    asyncGradEst f μ α x₀ i t ω =
      ((f (asyncIterate f μ α x₀ t ω + μ i • blockEmbed i (samplePerturb t ω i)) -
        f (asyncPrevQuery f μ α x₀ t ω i)) / μ i) • blockEmbed i (samplePerturb t ω i) := rfl

/-- Initial iterate `asyncIterate f μ α x₀ 0 ω = x₀`. -/
@[simp]
theorem asyncIterate_zero {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (ω : AsyncSampleSpace N n) :
    asyncIterate f μ α x₀ 0 ω = x₀ := rfl

/-- Initial stored query points `asyncPrevQuery f μ α x₀ 0 ω = fun _ ↦ x₀`. -/
@[simp]
theorem asyncPrevQuery_zero {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (ω : AsyncSampleSpace N n) :
    asyncPrevQuery f μ α x₀ 0 ω = fun _ ↦ x₀ := rfl

/-- One-step update rule for `asyncIterate`:
`x_{t + 1} = x_t - α_{i_t} • G_{μ_{i_t}}(x_t)`. -/
theorem asyncIterate_succ {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (t : ℕ)
    (ω : AsyncSampleSpace N n) :
    asyncIterate f μ α x₀ (t + 1) ω =
      asyncIterate f μ α x₀ t ω -
        α (selectedAgent t ω) • asyncGradEst f μ α x₀ (selectedAgent t ω) t ω := rfl

/-- One-step update rule for `asyncPrevQuery`. -/
theorem asyncPrevQuery_succ {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (t : ℕ)
    (ω : AsyncSampleSpace N n) :
    asyncPrevQuery f μ α x₀ (t + 1) ω =
      Function.update (asyncPrevQuery f μ α x₀ t ω) (selectedAgent t ω)
        (asyncIterate f μ α x₀ t ω +
          μ (selectedAgent t ω) •
            blockEmbed (selectedAgent t ω) (samplePerturb t ω (selectedAgent t ω))) := rfl

/-- For the active agent `selectedAgent t ω`, `asyncPrevQuery` updates to the new query point
`x_t + μ_{i_t} • blockEmbed i_t (u_t i_t)`. -/
@[simp]
theorem asyncPrevQuery_succ_self {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (t : ℕ)
    (ω : AsyncSampleSpace N n) :
    asyncPrevQuery f μ α x₀ (t + 1) ω (selectedAgent t ω) =
      asyncIterate f μ α x₀ t ω +
        μ (selectedAgent t ω) •
          blockEmbed (selectedAgent t ω) (samplePerturb t ω (selectedAgent t ω)) := by
  rw [asyncPrevQuery_succ, Function.update_self]

/-- For every inactive agent `j ≠ selectedAgent t ω`, `asyncPrevQuery` remains unchanged. -/
@[simp]
theorem asyncPrevQuery_succ_ne {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (t : ℕ)
    (ω : AsyncSampleSpace N n) {j : Fin N} (hj : j ≠ selectedAgent t ω) :
    asyncPrevQuery f μ α x₀ (t + 1) ω j = asyncPrevQuery f μ α x₀ t ω j := by
  rw [asyncPrevQuery_succ, Function.update_of_ne hj]

/-! #### Prefix Factorization, Measurability, and Independence -/

/-- Deterministic prefix map computing `asyncState` at step `k` from the first `k` sample pairs
`(Finset.range k).restrict ω`. -/
noncomputable def asyncStatePrefix {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) :
    (k : ℕ) → (Finset.range k → Fin N × ((i : Fin N) → EuclideanSpace ℝ (Fin (n i)))) →
      BlockEuclidean N n × (Fin N → BlockEuclidean N n)
  | 0, _ => (x₀, fun _ ↦ x₀)
  | k + 1, η =>
    let ηPrev : Finset.range k → Fin N × ((i : Fin N) → EuclideanSpace ℝ (Fin (n i))) :=
      fun s ↦ η ⟨s.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 s.2))⟩
    let st := asyncStatePrefix f μ α x₀ k ηPrev
    let step := η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩
    let i := step.1
    let u := step.2 i
    let q := st.1 + μ i • blockEmbed i u
    let g := ((f q - f (st.2 i)) / μ i) • blockEmbed i u
    (st.1 - α i • g, Function.update st.2 i q)

/-- `asyncState` at time `k` depends on `ω` solely through `(Finset.range k).restrict ω`. -/
theorem asyncState_eq_asyncStatePrefix {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (k : ℕ)
    (ω : AsyncSampleSpace N n) :
    asyncState f μ α x₀ k ω = asyncStatePrefix f μ α x₀ k ((Finset.range k).restrict ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [asyncState, asyncStatePrefix]
    have hprev :
        (fun s : Finset.range k ↦
          (Finset.range (k + 1)).restrict ω
            ⟨s.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 s.2))⟩) =
          (Finset.range k).restrict ω := rfl
    have hstep :
        (Finset.range (k + 1)).restrict ω ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩ =
          ω k := rfl
    rw [hprev, hstep, ← ih]
    rfl

/-- Prefix factorization for `asyncIterate`: `asyncIterate f μ α x₀ k` factors through
`(Finset.range k).restrict`. -/
theorem asyncIterate_eq_prefix {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (k : ℕ) :
    asyncIterate f μ α x₀ k =
      (fun η ↦ (asyncStatePrefix f μ α x₀ k η).1) ∘ (Finset.range k).restrict := by
  funext ω
  exact congrArg Prod.fst (asyncState_eq_asyncStatePrefix f μ α x₀ k ω)

/-- Prefix factorization for `asyncPrevQuery`: `asyncPrevQuery f μ α x₀ k` factors through
`(Finset.range k).restrict`. -/
theorem asyncPrevQuery_eq_prefix {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (k : ℕ) :
    asyncPrevQuery f μ α x₀ k =
      (fun η ↦ (asyncStatePrefix f μ α x₀ k η).2) ∘ (Finset.range k).restrict := by
  funext ω
  exact congrArg Prod.snd (asyncState_eq_asyncStatePrefix f μ α x₀ k ω)

private lemma measurable_select {Ω E : Type*} {N : ℕ} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {idx : Ω → Fin N} (hidx : Measurable idx) {g : Fin N → Ω → E}
    (hg : ∀ i : Fin N, Measurable (g i)) :
    Measurable (fun ω ↦ g (idx ω) ω) := by
  have hsum : (fun ω ↦ g (idx ω) ω) =
      fun ω ↦ ∑ i : Fin N, if i = idx ω then g i ω else 0 := by
    ext ω
    simp
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hset : MeasurableSet {ω : Ω | i = idx ω} := by
    convert hidx (measurableSet_singleton i) using 1
    ext ω
    simp [eq_comm]
  exact Measurable.ite hset (hg i) measurable_const

/-- Measurability of the deterministic prefix map `asyncStatePrefix f μ α x₀ k` when `f` is
measurable. -/
theorem measurable_asyncStatePrefix {N : ℕ} {n : Fin N → ℕ} {f : BlockEuclidean N n → ℝ}
    (hf : Measurable f) (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (k : ℕ) :
    Measurable (asyncStatePrefix f μ α x₀ k) := by
  induction k with
  | zero =>
    simpa [asyncStatePrefix] using
      (measurable_const : Measurable
        (fun _ : Finset.range 0 →
          Fin N × ((i : Fin N) → EuclideanSpace ℝ (Fin (n i))) ↦ (x₀, fun _ : Fin N ↦ x₀)))
  | succ k ih =>
    let Step := Fin N × ((i : Fin N) → EuclideanSpace ℝ (Fin (n i)))
    let prevMap : (Finset.range (k + 1) → Step) → (Finset.range k → Step) :=
      fun η s ↦ η ⟨s.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 s.2))⟩
    have hprev : Measurable prevMap :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hst : Measurable (fun η ↦ asyncStatePrefix f μ α x₀ k (prevMap η)) := ih.comp hprev
    have hst1 : Measurable (fun η ↦ (asyncStatePrefix f μ α x₀ k (prevMap η)).1) :=
      measurable_fst.comp hst
    have hst2 : Measurable (fun η ↦ (asyncStatePrefix f μ α x₀ k (prevMap η)).2) :=
      measurable_snd.comp hst
    have hstep : Measurable (fun η : Finset.range (k + 1) → Step ↦
        η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩) := measurable_pi_apply _
    have hi : Measurable (fun η : Finset.range (k + 1) → Step ↦
        (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1) := measurable_fst.comp hstep
    have huAll : Measurable (fun η : Finset.range (k + 1) → Step ↦
        (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).2) := measurable_snd.comp hstep
    let emb : Fin N → (Finset.range (k + 1) → Step) → BlockEuclidean N n :=
      fun i η ↦ blockEmbed i ((η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).2 i)
    have hemb : Measurable (fun η : Finset.range (k + 1) → Step ↦
        blockEmbed (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1
          ((η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).2
            (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1)) :=
      measurable_select (g := emb) hi fun i ↦
        (blockEmbed i).continuous.measurable.comp ((measurable_pi_apply i).comp huAll)
    have hμi : Measurable (fun η : Finset.range (k + 1) → Step ↦
        μ (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1) :=
      (Measurable.of_discrete (f := μ)).comp hi
    have hαi : Measurable (fun η : Finset.range (k + 1) → Step ↦
        α (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1) :=
      (Measurable.of_discrete (f := α)).comp hi
    have hq : Measurable (fun η : Finset.range (k + 1) → Step ↦
        (asyncStatePrefix f μ α x₀ k (prevMap η)).1 +
          μ (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1 •
            blockEmbed (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1
              ((η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).2
                (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1)) :=
      hst1.add (hμi.smul hemb)
    have hprev_i : Measurable (fun η : Finset.range (k + 1) → Step ↦
        (asyncStatePrefix f μ α x₀ k (prevMap η)).2
          (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1) :=
      measurable_select hi fun i ↦ (measurable_pi_apply i).comp hst2
    have hg : Measurable (fun η : Finset.range (k + 1) → Step ↦
        ((f ((asyncStatePrefix f μ α x₀ k (prevMap η)).1 +
          μ (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1 •
            blockEmbed (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1
              ((η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).2
                (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1)) -
          f ((asyncStatePrefix f μ α x₀ k (prevMap η)).2
            (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1)) /
          μ (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1) •
          blockEmbed (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1
            ((η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).2
              (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1)) :=
      (((hf.comp hq).sub (hf.comp hprev_i)).div hμi).smul hemb
    have hupd : Measurable (fun η : Finset.range (k + 1) → Step ↦
        Function.update (asyncStatePrefix f μ α x₀ k (prevMap η)).2
          (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1
          ((asyncStatePrefix f μ α x₀ k (prevMap η)).1 +
            μ (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1 •
              blockEmbed (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1
                ((η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).2
                  (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1))) := by
      refine Measurable.of_eval fun j ↦ ?_
      simp only [Function.update_apply]
      have hset : MeasurableSet {η : Finset.range (k + 1) → Step |
          j = (η ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩).1} := by
        convert hi (measurableSet_singleton j) using 1
        ext η
        simp [eq_comm]
      exact Measurable.ite hset hq ((measurable_pi_apply j).comp hst2)
    exact (hst1.sub (hαi.smul hg)).prodMk hupd

/-- `asyncIterate f μ α x₀ k` factors through a measurable map on `(Finset.range k).restrict`. -/
theorem exists_measurable_factor_asyncIterate {N : ℕ} {n : Fin N → ℕ}
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) :
    ∃ g : (Finset.range k → Fin N × ((i : Fin N) → EuclideanSpace ℝ (Fin (n i)))) →
        BlockEuclidean N n,
      Measurable g ∧ asyncIterate f μ α x₀ k = g ∘ (Finset.range k).restrict :=
  ⟨fun η ↦ (asyncStatePrefix f μ α x₀ k η).1,
    measurable_fst.comp (measurable_asyncStatePrefix hf μ α x₀ k),
    asyncIterate_eq_prefix f μ α x₀ k⟩

/-- `asyncPrevQuery f μ α x₀ k` factors through a measurable map on `(Finset.range k).restrict`.
-/
theorem exists_measurable_factor_asyncPrevQuery {N : ℕ} {n : Fin N → ℕ}
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) :
    ∃ g : (Finset.range k → Fin N × ((i : Fin N) → EuclideanSpace ℝ (Fin (n i)))) →
        (Fin N → BlockEuclidean N n),
      Measurable g ∧ asyncPrevQuery f μ α x₀ k = g ∘ (Finset.range k).restrict :=
  ⟨fun η ↦ (asyncStatePrefix f μ α x₀ k η).2,
    measurable_snd.comp (measurable_asyncStatePrefix hf μ α x₀ k),
    asyncPrevQuery_eq_prefix f μ α x₀ k⟩

/-- Measurability of `asyncState f μ α x₀ k` when `f` is measurable. -/
@[fun_prop]
theorem measurable_asyncState {N : ℕ} {n : Fin N → ℕ} {f : BlockEuclidean N n → ℝ}
    (hf : Measurable f) (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (k : ℕ) :
    Measurable (asyncState f μ α x₀ k) := by
  have heq : asyncState f μ α x₀ k =
      asyncStatePrefix f μ α x₀ k ∘ (Finset.range k).restrict :=
    funext (asyncState_eq_asyncStatePrefix f μ α x₀ k)
  rw [heq]
  exact (measurable_asyncStatePrefix hf μ α x₀ k).comp (Finset.measurable_restrict _)

/-- Measurability of `asyncIterate f μ α x₀ k` when `f` is measurable. -/
@[fun_prop]
theorem measurable_asyncIterate {N : ℕ} {n : Fin N → ℕ} {f : BlockEuclidean N n → ℝ}
    (hf : Measurable f) (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (k : ℕ) :
    Measurable (asyncIterate f μ α x₀ k) :=
  measurable_fst.comp (measurable_asyncState hf μ α x₀ k)

/-- Measurability of `asyncPrevQuery f μ α x₀ k` when `f` is measurable. -/
@[fun_prop]
theorem measurable_asyncPrevQuery {N : ℕ} {n : Fin N → ℕ} {f : BlockEuclidean N n → ℝ}
    (hf : Measurable f) (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (k : ℕ) :
    Measurable (asyncPrevQuery f μ α x₀ k) :=
  measurable_snd.comp (measurable_asyncState hf μ α x₀ k)

/-- Measurability of `asyncGradEst f μ α x₀ i k` when `f` is measurable. -/
@[fun_prop]
theorem measurable_asyncGradEst {N : ℕ} {n : Fin N → ℕ} {f : BlockEuclidean N n → ℝ}
    (hf : Measurable f) (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (i : Fin N)
    (k : ℕ) :
    Measurable (asyncGradEst f μ α x₀ i k) := by
  have hemb : Measurable (fun ω : AsyncSampleSpace N n ↦ blockEmbed i (samplePerturb k ω i)) :=
    (blockEmbed i).continuous.measurable.comp (measurable_samplePerturb k i)
  have hq : Measurable (fun ω : AsyncSampleSpace N n ↦
      asyncIterate f μ α x₀ k ω + μ i • blockEmbed i (samplePerturb k ω i)) :=
    (measurable_asyncIterate hf μ α x₀ k).add (hemb.const_smul (μ i))
  have hy : Measurable (fun ω : AsyncSampleSpace N n ↦ asyncPrevQuery f μ α x₀ k ω i) :=
    (measurable_pi_apply i).comp (measurable_asyncPrevQuery hf μ α x₀ k)
  exact (((hf.comp hq).sub (hf.comp hy)).div_const (μ i)).smul hemb

/-- The prefix block `(Finset.range k).restrict ω` is independent of step `k` (`ω ↦ ω k`) under
`asyncMeasure p n`. -/
theorem indepFun_restrict_range_step {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N)) (k : ℕ) :
    ProbabilityTheory.IndepFun (fun ω : AsyncSampleSpace N n ↦ (Finset.range k).restrict ω)
      (fun ω : AsyncSampleSpace N n ↦ ω k) (asyncMeasure p n) := by
  have hfin := (iIndepFun_step (n := n) p).indepFun_finset (Finset.range k) {k}
    (Finset.disjoint_singleton_right.2 Finset.notMem_range_self)
    (fun t ↦ measurable_pi_apply t)
  exact hfin.comp measurable_id (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩)

/-- The prefix block `(Finset.range k).restrict ω` is independent of the future block
`(Finset.Ico k m).restrict ω` under `asyncMeasure p n`. -/
theorem indepFun_restrict_range_Ico {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N)) (k m : ℕ) :
    ProbabilityTheory.IndepFun (fun ω : AsyncSampleSpace N n ↦ (Finset.range k).restrict ω)
      (fun ω : AsyncSampleSpace N n ↦ (Finset.Ico k m).restrict ω) (asyncMeasure p n) := by
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k m) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    exact absurd (Finset.mem_range.1 ht1) (not_lt.2 (Finset.mem_Ico.1 ht2).1)
  exact (iIndepFun_step (n := n) p).indepFun_finset (Finset.range k) (Finset.Ico k m) hdisj
    (fun t ↦ measurable_pi_apply t)

/-- `asyncState f μ α x₀ k` is independent of step `k` (`ω ↦ ω k`) under `asyncMeasure p n`. -/
theorem indepFun_asyncState_step {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) :
    ProbabilityTheory.IndepFun (asyncState f μ α x₀ k)
      (fun ω : AsyncSampleSpace N n ↦ ω k) (asyncMeasure p n) := by
  have heq : asyncState f μ α x₀ k =
      asyncStatePrefix f μ α x₀ k ∘ (Finset.range k).restrict :=
    funext (asyncState_eq_asyncStatePrefix f μ α x₀ k)
  rw [heq]
  exact (indepFun_restrict_range_step p k).comp
    (measurable_asyncStatePrefix hf μ α x₀ k) measurable_id

/-- `asyncIterate f μ α x₀ k` is independent of step `k` (`ω ↦ ω k`) under `asyncMeasure p n`.
-/
theorem indepFun_asyncIterate_step {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) :
    ProbabilityTheory.IndepFun (asyncIterate f μ α x₀ k)
      (fun ω : AsyncSampleSpace N n ↦ ω k) (asyncMeasure p n) :=
  (indepFun_asyncState_step p hf μ α x₀ k).comp measurable_fst measurable_id

/-- `asyncPrevQuery f μ α x₀ k` is independent of step `k` (`ω ↦ ω k`) under
`asyncMeasure p n`. -/
theorem indepFun_asyncPrevQuery_step {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) :
    ProbabilityTheory.IndepFun (asyncPrevQuery f μ α x₀ k)
      (fun ω : AsyncSampleSpace N n ↦ ω k) (asyncMeasure p n) :=
  (indepFun_asyncState_step p hf μ α x₀ k).comp measurable_snd measurable_id

/-- `asyncState f μ α x₀ k` is independent of `samplePerturbAll k` under `asyncMeasure p n`. -/
theorem indepFun_asyncState_samplePerturbAll {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) :
    ProbabilityTheory.IndepFun (asyncState f μ α x₀ k)
      (samplePerturbAll (N := N) (n := n) k) (asyncMeasure p n) :=
  (indepFun_asyncState_step p hf μ α x₀ k).comp measurable_id measurable_snd

/-- `asyncState f μ α x₀ k` is independent of `fun ω ↦ samplePerturb k ω i` under
`asyncMeasure p n`. -/
theorem indepFun_asyncState_samplePerturb {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) (i : Fin N) :
    ProbabilityTheory.IndepFun (asyncState f μ α x₀ k)
      (fun ω : AsyncSampleSpace N n ↦ samplePerturb k ω i) (asyncMeasure p n) :=
  (indepFun_asyncState_samplePerturbAll p hf μ α x₀ k).comp measurable_id (measurable_pi_apply i)

/-- `asyncState f μ α x₀ k` is independent of `selectedAgent k` under `asyncMeasure p n`. -/
theorem indepFun_asyncState_selectedAgent {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) :
    ProbabilityTheory.IndepFun (asyncState f μ α x₀ k)
      (selectedAgent (N := N) (n := n) k) (asyncMeasure p n) :=
  (indepFun_asyncState_step p hf μ α x₀ k).comp measurable_id measurable_fst

/-- `asyncIterate f μ α x₀ k` is independent of `fun ω ↦ samplePerturb k ω i` under
`asyncMeasure p n`. -/
theorem indepFun_asyncIterate_samplePerturb {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) (i : Fin N) :
    ProbabilityTheory.IndepFun (asyncIterate f μ α x₀ k)
      (fun ω : AsyncSampleSpace N n ↦ samplePerturb k ω i) (asyncMeasure p n) :=
  (indepFun_asyncIterate_step p hf μ α x₀ k).comp measurable_id
    ((measurable_pi_apply i).comp measurable_snd)

/-- `asyncIterate f μ α x₀ k` is independent of `selectedAgent k` under `asyncMeasure p n`. -/
theorem indepFun_asyncIterate_selectedAgent {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) :
    ProbabilityTheory.IndepFun (asyncIterate f μ α x₀ k)
      (selectedAgent (N := N) (n := n) k) (asyncMeasure p n) :=
  (indepFun_asyncIterate_step p hf μ α x₀ k).comp measurable_id measurable_fst

/-- `asyncPrevQuery f μ α x₀ k` is independent of `fun ω ↦ samplePerturb k ω i` under
`asyncMeasure p n`. -/
theorem indepFun_asyncPrevQuery_samplePerturb {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) (i : Fin N) :
    ProbabilityTheory.IndepFun (asyncPrevQuery f μ α x₀ k)
      (fun ω : AsyncSampleSpace N n ↦ samplePerturb k ω i) (asyncMeasure p n) :=
  (indepFun_asyncPrevQuery_step p hf μ α x₀ k).comp measurable_id
    ((measurable_pi_apply i).comp measurable_snd)

/-- `asyncPrevQuery f μ α x₀ k` is independent of `selectedAgent k` under `asyncMeasure p n`. -/
theorem indepFun_asyncPrevQuery_selectedAgent {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) :
    ProbabilityTheory.IndepFun (asyncPrevQuery f μ α x₀ k)
      (selectedAgent (N := N) (n := n) k) (asyncMeasure p n) :=
  (indepFun_asyncPrevQuery_step p hf μ α x₀ k).comp measurable_id measurable_fst

/-- `asyncState f μ α x₀ k` is independent of `(Finset.Ico k m).restrict` under
`asyncMeasure p n`. -/
theorem indepFun_asyncState_restrict_Ico {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k m : ℕ) :
    ProbabilityTheory.IndepFun (asyncState f μ α x₀ k)
      (fun ω : AsyncSampleSpace N n ↦ (Finset.Ico k m).restrict ω) (asyncMeasure p n) := by
  have heq : asyncState f μ α x₀ k =
      asyncStatePrefix f μ α x₀ k ∘ (Finset.range k).restrict :=
    funext (asyncState_eq_asyncStatePrefix f μ α x₀ k)
  rw [heq]
  exact (indepFun_restrict_range_Ico p k m).comp
    (measurable_asyncStatePrefix hf μ α x₀ k) measurable_id

/-- `asyncIterate f μ α x₀ k` is independent of `(Finset.Ico k m).restrict` under
`asyncMeasure p n`. -/
theorem indepFun_asyncIterate_restrict_Ico {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k m : ℕ) :
    ProbabilityTheory.IndepFun (asyncIterate f μ α x₀ k)
      (fun ω : AsyncSampleSpace N n ↦ (Finset.Ico k m).restrict ω) (asyncMeasure p n) :=
  (indepFun_asyncState_restrict_Ico p hf μ α x₀ k m).comp measurable_fst measurable_id

/-- `asyncPrevQuery f μ α x₀ k` is independent of `(Finset.Ico k m).restrict` under
`asyncMeasure p n`. -/
theorem indepFun_asyncPrevQuery_restrict_Ico {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f) (μ α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k m : ℕ) :
    ProbabilityTheory.IndepFun (asyncPrevQuery f μ α x₀ k)
      (fun ω : AsyncSampleSpace N n ↦ (Finset.Ico k m).restrict ω) (asyncMeasure p n) :=
  (indepFun_asyncState_restrict_Ico p hf μ α x₀ k m).comp measurable_snd measurable_id

/-! #### `L²` Integrability of the Trajectory and Gradient Estimator -/

private lemma measurable_of_lipschitz {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : E, |f x - f y| ≤ L₀ * dist x y) : Measurable f := by
  have hlip : LipschitzWith (Real.toNNReal (max L₀ 0)) f :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal (max L₀ 0) (le_max_right L₀ 0), Real.dist_eq]
      exact (hf x y).trans (mul_le_mul_of_nonneg_right (le_max_left L₀ 0) dist_nonneg)
  exact hlip.continuous.measurable

private lemma memLp_finset_sum {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι)
    {f : ι → Ω → E} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Square-integrability of `ω ↦ ‖samplePerturb t ω i‖` under `asyncMeasure p n`. -/
theorem memLp_two_norm_samplePerturb {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N)) (t : ℕ)
    (i : Fin N) :
    MemLp (fun ω : AsyncSampleSpace N n ↦ ‖samplePerturb t ω i‖) 2 (asyncMeasure p n) := by
  have h2 : Integrable (fun u : EuclideanSpace ℝ (Fin (n i)) ↦ ‖u‖ ^ 2)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))) :=
    ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner (EuclideanSpace ℝ (Fin (n i))) 2
  rw [← (samplePerturb_hasLaw (N := N) (n := n) p t i).map_eq] at h2
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin (n i)) ↦ ‖u‖ ^ 2) := by fun_prop
  have hint : Integrable (fun ω : AsyncSampleSpace N n ↦ ‖samplePerturb t ω i‖ ^ 2)
      (asyncMeasure p n) :=
    (integrable_map_measure hcont.aestronglyMeasurable
      (measurable_samplePerturb t i).aemeasurable).1 h2
  exact (memLp_two_iff_integrable_sq (by fun_prop)).2 hint

/-- Square-integrability of `ω ↦ ‖samplePerturb t ω i‖ ^ 2` under `asyncMeasure p n`. -/
theorem memLp_two_norm_sq_samplePerturb {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N)) (t : ℕ)
    (i : Fin N) :
    MemLp (fun ω : AsyncSampleSpace N n ↦ ‖samplePerturb t ω i‖ ^ 2) 2 (asyncMeasure p n) := by
  have h4 : Integrable (fun u : EuclideanSpace ℝ (Fin (n i)) ↦ ‖u‖ ^ 4)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))) :=
    ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner (EuclideanSpace ℝ (Fin (n i))) 4
  have hpow : (fun u : EuclideanSpace ℝ (Fin (n i)) ↦ ‖u‖ ^ 4) =
      fun u : EuclideanSpace ℝ (Fin (n i)) ↦ (‖u‖ ^ 2) ^ 2 := funext fun u ↦ by ring
  rw [hpow, ← (samplePerturb_hasLaw (N := N) (n := n) p t i).map_eq] at h4
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin (n i)) ↦ (‖u‖ ^ 2) ^ 2) := by fun_prop
  have hint : Integrable (fun ω : AsyncSampleSpace N n ↦ (‖samplePerturb t ω i‖ ^ 2) ^ 2)
      (asyncMeasure p n) :=
    (integrable_map_measure hcont.aestronglyMeasurable
      (measurable_samplePerturb t i).aemeasurable).1 h4
  exact (memLp_two_iff_integrable_sq (by fun_prop)).2 hint

private lemma norm_smul_div_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L₀ : ℝ} (hf : ∀ x y : E, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : ℝ} (hμ : μ ≠ 0) (x y v : E) (u : ℝ) (hv : ‖v‖ = u) :
    ‖((f (x + μ • v) - f y) / μ) • v‖ ≤
      (max L₀ 0 / |μ|) * (‖x - y‖ * u) + max L₀ 0 * (u ^ 2) := by
  set L₀' : ℝ := max L₀ 0
  have hL₀' : 0 ≤ L₀' := le_max_right L₀ 0
  have hμ_pos : 0 < |μ| := abs_pos.2 hμ
  rw [norm_smul, Real.norm_eq_abs, abs_div, hv]
  have hdiff : |f (x + μ • v) - f y| ≤ L₀' * (‖x - y‖ + |μ| * u) := by
    calc |f (x + μ • v) - f y|
        ≤ L₀ * ‖(x + μ • v) - y‖ := hf _ _
      _ ≤ L₀' * ‖(x - y) + μ • v‖ := by
          rw [show (x + μ • v) - y = (x - y) + μ • v by abel]
          exact mul_le_mul_of_nonneg_right (le_max_left L₀ 0) (norm_nonneg _)
      _ ≤ L₀' * (‖x - y‖ + |μ| * u) := by
          refine mul_le_mul_of_nonneg_left ?_ hL₀'
          calc ‖(x - y) + μ • v‖
              ≤ ‖x - y‖ + ‖μ • v‖ := norm_add_le _ _
            _ = ‖x - y‖ + |μ| * u := by rw [norm_smul, Real.norm_eq_abs, hv]
  have hdiv : |f (x + μ • v) - f y| / |μ| ≤ (L₀' / |μ|) * (‖x - y‖ + |μ| * u) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hdiff hμ_pos.le
  calc (|f (x + μ • v) - f y| / |μ|) * u
      ≤ (L₀' / |μ|) * (‖x - y‖ + |μ| * u) * u :=
        mul_le_mul_of_nonneg_right hdiv (hv ▸ norm_nonneg v)
    _ = (L₀' / |μ|) * (‖x - y‖ * u) + L₀' * (u ^ 2) := by
        have hμ_ne : |μ| ≠ 0 := hμ_pos.ne'
        field_simp

private lemma memLp_two_asyncGradEst_step {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : BlockEuclidean N n, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ)
    (hxk : MemLp (asyncIterate f μ α x₀ k) 2 (asyncMeasure p n))
    (hyk : ∀ j : Fin N, MemLp (fun ω ↦ asyncPrevQuery f μ α x₀ k ω j) 2 (asyncMeasure p n))
    (i : Fin N) :
    MemLp (asyncGradEst f μ α x₀ i k) 2 (asyncMeasure p n) := by
  have hf_meas : Measurable f :=
    measurable_of_lipschitz (fun x y ↦ by simpa only [dist_eq_norm] using hf x y)
  let X : AsyncSampleSpace N n → ℝ :=
    fun ω ↦ ‖asyncIterate f μ α x₀ k ω - asyncPrevQuery f μ α x₀ k ω i‖
  let U : AsyncSampleSpace N n → ℝ := fun ω ↦ ‖samplePerturb k ω i‖
  have hX_mem : MemLp X 2 (asyncMeasure p n) := (hxk.sub (hyk i)).norm
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) (asyncMeasure p n) := hX_mem.integrable_sq
  have hU_mem : MemLp U 2 (asyncMeasure p n) := memLp_two_norm_samplePerturb p k i
  have hU2_int : Integrable (fun ω ↦ U ω ^ 2) (asyncMeasure p n) := hU_mem.integrable_sq
  have hU2_mem : MemLp (fun ω ↦ U ω ^ 2) 2 (asyncMeasure p n) :=
    memLp_two_norm_sq_samplePerturb p k i
  have hindep : ProbabilityTheory.IndepFun (fun ω ↦ X ω ^ 2) (fun ω ↦ U ω ^ 2)
      (asyncMeasure p n) := by
    have hφ : Measurable (fun st : BlockEuclidean N n ×
        (Fin N → BlockEuclidean N n) ↦ ‖st.1 - st.2 i‖ ^ 2) := by fun_prop
    have hψ : Measurable (fun u : EuclideanSpace ℝ (Fin (n i)) ↦ ‖u‖ ^ 2) := by fun_prop
    exact (indepFun_asyncState_samplePerturb p hf_meas μ α x₀ k i).comp hφ hψ
  have hXU2_int : Integrable (fun ω ↦ (X ω * U ω) ^ 2) (asyncMeasure p n) := by
    have heq : (fun ω ↦ (X ω * U ω) ^ 2) = fun ω ↦ X ω ^ 2 * U ω ^ 2 :=
      funext fun ω ↦ mul_pow (X ω) (U ω) 2
    rw [heq]
    exact hindep.integrable_mul hX2_int hU2_int
  have hXU_meas : AEStronglyMeasurable (fun ω ↦ X ω * U ω) (asyncMeasure p n) :=
    ((measurable_asyncIterate hf_meas μ α x₀ k).sub
      ((measurable_pi_apply i).comp (measurable_asyncPrevQuery hf_meas μ α x₀ k))).norm.mul
      (measurable_samplePerturb k i).norm |>.aestronglyMeasurable
  have hXU_mem : MemLp (fun ω ↦ X ω * U ω) 2 (asyncMeasure p n) :=
    (memLp_two_iff_integrable_sq hXU_meas).2 hXU2_int
  have hdom_mem : MemLp (fun ω ↦ (max L₀ 0 / |μ i|) * (X ω * U ω) + max L₀ 0 * (U ω ^ 2))
      2 (asyncMeasure p n) :=
    (hXU_mem.const_mul (max L₀ 0 / |μ i|)).add (hU2_mem.const_mul (max L₀ 0))
  refine hdom_mem.mono' (measurable_asyncGradEst hf_meas μ α x₀ i k).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  exact norm_smul_div_le hf (hμ i) _ _ _ _ ((blockEmbed (n := n) i).norm_map _)

/-- Inductive `L²` integrability (`MemLp ... 2`) of both `asyncIterate f μ α x₀ k` and every
coordinate `asyncPrevQuery f μ α x₀ k · i` for all `k : ℕ`, under global `L₀`-Lipschitzness of
`f` and nonzero smoothing parameters `μ i ≠ 0`. -/
theorem memLp_two_asyncIterate_and_prevQuery {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : BlockEuclidean N n, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) :
    MemLp (asyncIterate f μ α x₀ k) 2 (asyncMeasure p n) ∧
      ∀ i : Fin N, MemLp (fun ω ↦ asyncPrevQuery f μ α x₀ k ω i) 2 (asyncMeasure p n) := by
  have hf_meas : Measurable f :=
    measurable_of_lipschitz (fun x y ↦ by simpa only [dist_eq_norm] using hf x y)
  induction k with
  | zero =>
    exact ⟨memLp_const x₀, fun _ ↦ memLp_const x₀⟩
  | succ k ih =>
    rcases ih with ⟨hxk, hyk⟩
    have hgrad : ∀ i : Fin N, MemLp (asyncGradEst f μ α x₀ i k) 2 (asyncMeasure p n) :=
      memLp_two_asyncGradEst_step p hf hμ α x₀ k hxk hyk
    have hstep_mem : MemLp
        (fun ω ↦ α (selectedAgent k ω) • asyncGradEst f μ α x₀ (selectedAgent k ω) k ω)
        2 (asyncMeasure p n) := by
      have hmeas : Measurable
          (fun ω ↦ α (selectedAgent k ω) • asyncGradEst f μ α x₀ (selectedAgent k ω) k ω) :=
        measurable_select (measurable_selectedAgent k) fun i ↦
          (measurable_asyncGradEst hf_meas μ α x₀ i k).const_smul (α i)
      have hterm : ∀ i : Fin N, MemLp (fun ω ↦ |α i| * ‖asyncGradEst f μ α x₀ i k ω‖)
          2 (asyncMeasure p n) := fun i ↦ by
        simpa only [smul_eq_mul] using (hgrad i).norm.const_mul |α i|
      have hsum_mem : MemLp (fun ω ↦ ∑ i : Fin N, |α i| * ‖asyncGradEst f μ α x₀ i k ω‖)
          2 (asyncMeasure p n) :=
        memLp_finset_sum Finset.univ fun i _ ↦ hterm i
      refine hsum_mem.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg (asyncGradEst f μ α x₀ i k ω)))
        (Finset.mem_univ (selectedAgent k ω))
    have hx_succ : MemLp (asyncIterate f μ α x₀ (k + 1)) 2 (asyncMeasure p n) := by
      have heq : asyncIterate f μ α x₀ (k + 1) =
          asyncIterate f μ α x₀ k -
            fun ω ↦ α (selectedAgent k ω) • asyncGradEst f μ α x₀ (selectedAgent k ω) k ω :=
        funext (asyncIterate_succ f μ α x₀ k)
      rw [heq]
      exact hxk.sub hstep_mem
    refine ⟨hx_succ, fun j ↦ ?_⟩
    have hy_meas : Measurable (fun ω ↦ asyncPrevQuery f μ α x₀ (k + 1) ω j) :=
      (measurable_pi_apply j).comp (measurable_asyncPrevQuery hf_meas μ α x₀ (k + 1))
    have hpert_j : MemLp (fun ω : AsyncSampleSpace N n ↦
        μ j • (blockEmbed (n := n) j) (samplePerturb k ω j)) 2 (asyncMeasure p n) := by
      have hmeas : Measurable (fun ω : AsyncSampleSpace N n ↦
          μ j • (blockEmbed (n := n) j) (samplePerturb k ω j)) :=
        ((blockEmbed (n := n) j).continuous.measurable.comp
          (measurable_samplePerturb (N := N) (n := n) k j)).const_smul (μ j)
      refine ((memLp_two_norm_samplePerturb p k j).const_mul |μ j|).mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, (blockEmbed (n := n) j).norm_map]
    have hdom_j : MemLp (fun ω ↦
        ‖asyncIterate f μ α x₀ k ω +
            μ j • (blockEmbed (n := n) j) (samplePerturb k ω j)‖ +
          ‖asyncPrevQuery f μ α x₀ k ω j‖) 2 (asyncMeasure p n) :=
      (hxk.add hpert_j).norm.add (hyk j).norm
    refine hdom_j.mono' hy_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    by_cases hij : j = selectedAgent k ω
    · subst hij
      rw [asyncPrevQuery_succ_self]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [asyncPrevQuery_succ_ne f μ α x₀ k ω hij]
      exact le_add_of_nonneg_left (norm_nonneg _)

/-- `MemLp ... 2` membership for `asyncIterate f μ α x₀ k`. -/
theorem memLp_two_asyncIterate {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : BlockEuclidean N n, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) :
    MemLp (asyncIterate f μ α x₀ k) 2 (asyncMeasure p n) :=
  (memLp_two_asyncIterate_and_prevQuery p hf hμ α x₀ k).1

/-- `MemLp ... 2` membership for `asyncPrevQuery f μ α x₀ k · i`. -/
theorem memLp_two_asyncPrevQuery {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : BlockEuclidean N n, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) (i : Fin N) :
    MemLp (fun ω ↦ asyncPrevQuery f μ α x₀ k ω i) 2 (asyncMeasure p n) :=
  (memLp_two_asyncIterate_and_prevQuery p hf hμ α x₀ k).2 i

/-- `MemLp ... 2` membership for `asyncGradEst f μ α x₀ i k`. -/
theorem memLp_two_asyncGradEst {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : BlockEuclidean N n, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (i : Fin N) (k : ℕ) :
    MemLp (asyncGradEst f μ α x₀ i k) 2 (asyncMeasure p n) :=
  memLp_two_asyncGradEst_step p hf hμ α x₀ k
    (memLp_two_asyncIterate p hf hμ α x₀ k)
    (memLp_two_asyncPrevQuery p hf hμ α x₀ k) i

/-- Bochner integrability of `asyncGradEst f μ α x₀ i k` under `asyncMeasure p n`. -/
theorem integrable_asyncGradEst {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : BlockEuclidean N n, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (i : Fin N) (k : ℕ) :
    Integrable (asyncGradEst f μ α x₀ i k) (asyncMeasure p n) :=
  (memLp_two_asyncGradEst p hf hμ α x₀ i k).integrable one_le_two

/-- Bochner integrability of `asyncIterate f μ α x₀ k` under `asyncMeasure p n`. -/
theorem integrable_asyncIterate {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : BlockEuclidean N n, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) :
    Integrable (asyncIterate f μ α x₀ k) (asyncMeasure p n) :=
  (memLp_two_asyncIterate p hf hμ α x₀ k).integrable one_le_two

/-- Bochner integrability of `asyncPrevQuery f μ α x₀ k · i` under `asyncMeasure p n`. -/
theorem integrable_asyncPrevQuery {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {f : BlockEuclidean N n → ℝ} {L₀ : ℝ}
    (hf : ∀ x y : BlockEuclidean N n, |f x - f y| ≤ L₀ * ‖x - y‖)
    {μ : Fin N → ℝ} (hμ : ∀ i : Fin N, μ i ≠ 0) (α : Fin N → ℝ)
    (x₀ : BlockEuclidean N n) (k : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ asyncPrevQuery f μ α x₀ k ω i) (asyncMeasure p n) :=
  (memLp_two_asyncPrevQuery p hf hμ α x₀ k i).integrable one_le_two

/-- Every block gradient estimator `asyncGradEst f μ α x₀ i t ω` lies in the range of the `i`-th
block embedding `blockEmbed i`. -/
theorem asyncGradEst_mem_range {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (i : Fin N) (t : ℕ)
    (ω : AsyncSampleSpace N n) :
    asyncGradEst f μ α x₀ i t ω ∈ Set.range (blockEmbed (n := n) i) := by
  rw [asyncGradEst_def, ← (blockEmbed (n := n) i).map_smul]
  exact Set.mem_range_self _

/-- Concrete benchmark witness for `IsSmoothLipschitzBoundedBelow`: for any unit vector
`v : E` (`‖v‖ = 1`), `x ↦ Real.cos ⟪v, x⟫` is `1`-Lipschitz, `1`-smooth with gradient
`x ↦ (-Real.sin ⟪v, x⟫) • v`, and globally bounded below by `-1`. -/
theorem isSmoothLipschitzBoundedBelow_cos_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) :
    IsSmoothLipschitzBoundedBelow 1 1 (-1)
      (fun x : E ↦ Real.cos ⟪v, x⟫) (fun x : E ↦ (-Real.sin ⟪v, x⟫) • v) := by
  refine ⟨zero_le_one, fun x y ↦ ?_, ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩,
    fun x ↦ Real.neg_one_le_cos _⟩
  · calc |Real.cos ⟪v, x⟫ - Real.cos ⟪v, y⟫|
        ≤ |⟪v, x⟫ - ⟪v, y⟫| := Real.abs_cos_sub_cos_le _ _
      _ = |⟪v, x - y⟫| := by rw [inner_sub_right]
      _ ≤ ‖v‖ * ‖x - y‖ := abs_real_inner_le_norm v (x - y)
      _ = 1 * ‖x - y‖ := by rw [hv]
  · have hcomp : HasFDerivAt (fun z : E ↦ Real.cos ⟪v, z⟫)
        ((-Real.sin ⟪v, x⟫) • innerSL ℝ v) x :=
      (innerSL ℝ v).hasFDerivAt.cos
    rwa [← map_smul (innerSL ℝ)] at hcomp
  · calc ‖(-Real.sin ⟪v, x⟫) • v - (-Real.sin ⟪v, y⟫) • v‖
        = ‖(Real.sin ⟪v, y⟫ - Real.sin ⟪v, x⟫) • v‖ := by
          congr 1
          rw [← sub_smul]
          congr 1
          ring
      _ = |Real.sin ⟪v, y⟫ - Real.sin ⟪v, x⟫| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |⟪v, y⟫ - ⟪v, x⟫| * 1 := by
          rw [hv]
          exact mul_le_mul_of_nonneg_right (Real.abs_sin_sub_sin_le _ _) zero_le_one
      _ = |⟪v, y - x⟫| := by rw [inner_sub_right, mul_one]
      _ ≤ ‖v‖ * ‖y - x‖ := abs_real_inner_le_norm v (y - x)
      _ = 1 * ‖x - y‖ := by rw [hv, norm_sub_rev]

/-- Non-vacuity witness on heterogeneous `BlockEuclidean 2 ![2, 3]`: there exist a non-constant
smooth Lipschitz bounded-below objective `f`, a uniform agent distribution `p`, and positive
parameters `(μ, α)` for which `asyncMeasure p ![2, 3]` is a probability measure and
`asyncIterate f μ α 0 k` is square-integrable for every `k : ℕ`. -/
theorem exists_uniformBlock_trajectory_witness :
    ∃ (p : PMF (Fin 2)) (f : BlockEuclidean 2 ![2, 3] → ℝ)
      (gradf : BlockEuclidean 2 ![2, 3] → BlockEuclidean 2 ![2, 3])
      (μ α : Fin 2 → ℝ),
      IsSmoothLipschitzBoundedBelow 1 1 (-1) f gradf ∧
        IsProbabilityMeasure (asyncMeasure p ![2, 3]) ∧
        ∀ k : ℕ, MemLp (asyncIterate f μ α 0 k) 2 (asyncMeasure p ![2, 3]) := by
  let v : BlockEuclidean 2 ![2, 3] :=
    blockEmbed (n := ![2, 3]) 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hv : ‖v‖ = 1 := by
    rw [(blockEmbed (n := ![2, 3]) 0).norm_map]
    exact (PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (1 : ℝ)).trans norm_one
  let p : PMF (Fin 2) :=
    PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞)) (by simp [ENNReal.mul_inv_cancel])
  let f : BlockEuclidean 2 ![2, 3] → ℝ := fun x ↦ Real.cos ⟪v, x⟫
  let gradf : BlockEuclidean 2 ![2, 3] → BlockEuclidean 2 ![2, 3] :=
    fun x ↦ (-Real.sin ⟪v, x⟫) • v
  have hreg := isSmoothLipschitzBoundedBelow_cos_inner hv
  refine ⟨p, f, gradf, fun _ ↦ 1, fun _ ↦ 1 / 2, hreg, inferInstance, fun k ↦ ?_⟩
  exact memLp_two_asyncIterate p hreg.lipschitz_bound (fun _ ↦ one_ne_zero) _ 0 k

end AsyncTrajectory

end Papers.arxiv_2109_13866

end
