module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Yang, Prasanna Balaprakash, Sven
   Leyffer, "Modeling Design and Control Problems Involving Neural Network Surrogates",
   arXiv:2111.10489, https://arxiv.org/abs/2111.10489. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10489.PropConvexHull

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Embedded Formulation Stationarity and Multi-Layer Non-Equivalence

This module formalizes the Embedded Stationarity Theorem from Section 3.2 of Dominic Yang,
Prasanna Balaprakash, and Sven Leyffer, *Modeling Design and Control Problems Involving Neural
Network Surrogates* (`arXiv:2111.10489v1`), proving:

1. Exact Clarke generalized subdifferential formula for the embedded Lagrangian
   `clarkeGradSubdiff_embeddedLagrangian_eq` and convex-hull characterization
   `isEmbeddedClarkeStationary_iff_exists_convexHull`.
2. Arbitrary-depth sufficiency `isEmbeddedClarkeStationary_of_isEmbeddedFactoredStationary`
   (the stated `if` direction of the Embedded Stationarity Theorem) and exact `L = 1` equivalence
   `isEmbeddedClarkeStationary_iff_factored_one_layer`.
3. A depth-`2` counterexample (`counterexampleTwoLayer_program_properties` and
   `exists_embeddedClarkeStationary_not_factored_counterexample`) satisfying
   `SatisfiesGeneralAssumption`, strict interior feasibility,
   `IsZeroNeuronHyperplanesGeneralPosition`, and strictly positive output gradient `∇_y f^* > 0`,
   where `IsEmbeddedClarkeStationary` holds while `IsEmbeddedFactoredStationary` fails.

## Main declarations

* `Papers.arxiv_2111_10489.embeddedLagrangian`,
  `Papers.arxiv_2111_10489.IsEmbeddedClarkeStationary`,
  `Papers.arxiv_2111_10489.IsEmbeddedFactoredStationary`.
* `Papers.arxiv_2111_10489.gradient_partial_lagrangian_x`,
  `Papers.arxiv_2111_10489.gradient_partial_lagrangian_y`,
  `Papers.arxiv_2111_10489.clarkeGradSubdiff_embeddedLagrangian_eq`.
* `Papers.arxiv_2111_10489.isEmbeddedClarkeStationary_iff_exists_convexHull`,
  `Papers.arxiv_2111_10489.isEmbeddedClarkeStationary_of_isEmbeddedFactoredStationary`,
  `Papers.arxiv_2111_10489.isEmbeddedClarkeStationary_iff_factored_one_layer`.
* `Papers.arxiv_2111_10489.counterexampleTwoLayerObj`,
  `Papers.arxiv_2111_10489.counterexampleTwoLayerConstr`,
  `Papers.arxiv_2111_10489.counterexampleTwoLayerDomain`,
  `Papers.arxiv_2111_10489.counterexampleTwoLayer_program_properties`,
  `Papers.arxiv_2111_10489.exists_embeddedClarkeStationary_not_factored_counterexample`.

## Source correspondence

* Section 3.2 (`embedded.tex`, lines 222–237), Embedded Stationarity Theorem:
  `embeddedLagrangian`, `IsEmbeddedClarkeStationary`, `IsEmbeddedFactoredStationary`,
  `isEmbeddedClarkeStationary_of_isEmbeddedFactoredStationary`,
  `isEmbeddedClarkeStationary_iff_exists_convexHull`,
  `isEmbeddedClarkeStationary_iff_factored_one_layer`,
  `exists_embeddedClarkeStationary_not_factored_counterexample`.

## Formalization notes

See `Papers/arxiv_2111_10489/README.md#formalization-notes` for why the converse of the
Embedded Stationarity Theorem (requiring a single factored product
`W^1 diag(κ^1) ⋯ W^L diag(κ^L)` rather than an element of `conv(S)`) holds for `L = 1` and
fails for `L ≥ 2`.
-/

public section

namespace Papers.arxiv_2111_10489

open Matrix Filter Set VariationalAnalysis
open scoped Topology NNReal InnerProductSpace RealInnerProductSpace Matrix

section EmbeddedStationaritySection

variable {L m : ℕ} {width : Fin (L + 1) → ℕ}

/-- Embedded Lagrangian $\mathcal{L}(x, \mu) = f(x, \mathrm{DNN}(x)) + \langle \mu,
c(x, \mathrm{DNN}(x)) \rangle$. -/
noncomputable def embeddedLagrangian
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) : ℝ :=
  f (x, net.evalEuclidean x) + inner ℝ μ (c (x, net.evalEuclidean x))

/-- Definitional unfolding of `embeddedLagrangian`. -/
lemma embeddedLagrangian_def
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    embeddedLagrangian f c μ net x =
      f (x, net.evalEuclidean x) + inner ℝ μ (c (x, net.evalEuclidean x)) := by rfl

/-- Clarke generalized stationarity for the embedded formulation: primal feasibility
$c(x, \mathrm{DNN}(x)) \le 0$ together with nonnegative multipliers $\mu \ge 0$ satisfying
complementary slackness $\langle \mu, c(x, \mathrm{DNN}(x)) \rangle = 0$ and
$0 \in \partial_C \mathcal{L}(\cdot, \mu)(x)$. -/
def IsEmbeddedClarkeStationary (net : FeedforwardNet L width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin (width 0))) : Prop :=
  (∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0) ∧
    ∃ μ : EuclideanSpace ℝ (Fin m),
      (∀ k : Fin m, 0 ≤ μ k) ∧
      inner ℝ μ (c (x, net.evalEuclidean x)) = 0 ∧
      (0 : EuclideanSpace ℝ (Fin (width 0))) ∈
        clarkeGradSubdiff (embeddedLagrangian f c μ net) x

/-- Definitional unfolding of `IsEmbeddedClarkeStationary`. -/
lemma isEmbeddedClarkeStationary_def (net : FeedforwardNet L width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    IsEmbeddedClarkeStationary net f c x =
      ((∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0) ∧
        ∃ μ : EuclideanSpace ℝ (Fin m),
          (∀ k : Fin m, 0 ≤ μ k) ∧
          inner ℝ μ (c (x, net.evalEuclidean x)) = 0 ∧
          (0 : EuclideanSpace ℝ (Fin (width 0))) ∈
            clarkeGradSubdiff (embeddedLagrangian f c μ net) x) := by rfl

@[grind =]
lemma isEmbeddedClarkeStationary_iff (net : FeedforwardNet L width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    IsEmbeddedClarkeStationary net f c x ↔
      (∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0) ∧
        ∃ μ : EuclideanSpace ℝ (Fin m),
          (∀ k : Fin m, 0 ≤ μ k) ∧
          inner ℝ μ (c (x, net.evalEuclidean x)) = 0 ∧
          (0 : EuclideanSpace ℝ (Fin (width 0))) ∈
            clarkeGradSubdiff (embeddedLagrangian f c μ net) x := by exact Iff.rfl

/-- Factored embedded stationarity using an admissible column scaling $\hat{W}^1 \cdots \hat{W}^L$
with $\hat{W}^\ell = W^\ell \mathrm{diag}(\kappa^\ell)$. -/
@[expose] def IsEmbeddedFactoredStationary (net : FeedforwardNet L width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin (width 0))) : Prop :=
  (∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0) ∧
    ∃ (μ : EuclideanSpace ℝ (Fin m)) (κ : (l : Fin L) → Fin (width l.succ) → ℝ),
      (∀ k : Fin m, 0 ≤ μ k) ∧
      inner ℝ μ (c (x, net.evalEuclidean x)) = 0 ∧
      IsAdmissibleScaling net x.ofLp κ ∧
      gradient (fun z ↦ f (z, net.evalEuclidean x) + inner ℝ μ (c (z, net.evalEuclidean x))) x +
        WithLp.toLp 2 (scaledJacobian net κ *ᵥ
          (gradient (fun w ↦ f (x, w) + inner ℝ μ (c (x, w))) (net.evalEuclidean x)).ofLp) =
        0

/-- Definitional unfolding of `IsEmbeddedFactoredStationary`. -/
lemma isEmbeddedFactoredStationary_def (net : FeedforwardNet L width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    IsEmbeddedFactoredStationary net f c x =
      ((∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0) ∧
        ∃ (μ : EuclideanSpace ℝ (Fin m)) (κ : (l : Fin L) → Fin (width l.succ) → ℝ),
          (∀ k : Fin m, 0 ≤ μ k) ∧
          inner ℝ μ (c (x, net.evalEuclidean x)) = 0 ∧
          IsAdmissibleScaling net x.ofLp κ ∧
          gradient (fun z ↦ f (z, net.evalEuclidean x) +
            inner ℝ μ (c (z, net.evalEuclidean x))) x +
            WithLp.toLp 2 (scaledJacobian net κ *ᵥ
              (gradient (fun w ↦ f (x, w) + inner ℝ μ (c (x, w)))
                (net.evalEuclidean x)).ofLp) = 0) := by rfl

@[grind =]
lemma isEmbeddedFactoredStationary_iff (net : FeedforwardNet L width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    IsEmbeddedFactoredStationary net f c x ↔
      (∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0) ∧
        ∃ (μ : EuclideanSpace ℝ (Fin m)) (κ : (l : Fin L) → Fin (width l.succ) → ℝ),
          (∀ k : Fin m, 0 ≤ μ k) ∧
          inner ℝ μ (c (x, net.evalEuclidean x)) = 0 ∧
          IsAdmissibleScaling net x.ofLp κ ∧
          gradient (fun z ↦ f (z, net.evalEuclidean x) +
            inner ℝ μ (c (z, net.evalEuclidean x))) x +
            WithLp.toLp 2 (scaledJacobian net κ *ᵥ
              (gradient (fun w ↦ f (x, w) + inner ℝ μ (c (x, w)))
                (net.evalEuclidean x)).ofLp) = 0 := by exact Iff.rfl

private lemma gradient_lagrangianLp_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {φ : E × F → ℝ} {x : E} {y : F} (hφ : DifferentiableAt ℝ φ (x, y)) :
    gradient (fun p : WithLp 2 (E × F) ↦ φ p.ofLp) (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (gradient (fun z ↦ φ (z, y)) x, gradient (fun w ↦ φ (x, w)) y) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun p : WithLp 2 (E × F) ↦ φ p.ofLp)
      ((fderiv ℝ φ (x, y)).comp e) (WithLp.toLp 2 (x, y)) :=
    hφ.hasFDerivAt.comp (WithLp.toLp 2 (x, y)) e.hasFDerivAt
  have hx : HasFDerivAt (fun z ↦ φ (z, y))
      ((fderiv ℝ φ (x, y)).comp (.inl ℝ E F)) x :=
    hφ.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  have hy : HasFDerivAt (fun w ↦ φ (x, w))
      ((fderiv ℝ φ (x, y)).comp (.inr ℝ E F)) y :=
    hφ.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  refine ext_inner_right ℝ fun uv ↦ ?_
  rw [hcomp.hasGradientAt.gradient, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply]
  change (fderiv ℝ φ (x, y)) uv.ofLp =
    inner ℝ (WithLp.toLp 2 (gradient (fun z ↦ φ (z, y)) x, gradient (fun w ↦ φ (x, w)) y)) uv
  rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp]
  rw [hx.hasGradientAt.gradient, InnerProductSpace.toDual_symm_apply,
    hy.hasGradientAt.gradient, InnerProductSpace.toDual_symm_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add]
  congr 1
  ext <;> simp

/-- Partial gradient decomposition `∇_x L = ∇_x f + (∇_x c)^* μ`. -/
theorem gradient_partial_lagrangian_x
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin (width 0))} {y : EuclideanSpace ℝ (Fin (width (Fin.last L)))}
    (hf : DifferentiableAt ℝ f (x, y)) (hc : DifferentiableAt ℝ c (x, y)) :
    gradient (fun z ↦ f (z, y) + inner ℝ μ (c (z, y))) x =
      gradient (fun z ↦ f (z, y)) x +
        (fderiv ℝ (fun z ↦ c (z, y)) x).adjoint μ := by
  have hfx : DifferentiableAt ℝ (fun z ↦ f (z, y)) x :=
    hf.comp x (differentiableAt_id.prodMk (differentiableAt_const y))
  have hcx : DifferentiableAt ℝ (fun z ↦ c (z, y)) x :=
    hc.comp x (differentiableAt_id.prodMk (differentiableAt_const y))
  have hsum : HasFDerivAt (fun z ↦ f (z, y) + inner ℝ μ (c (z, y)))
      (fderiv ℝ (fun z ↦ f (z, y)) x + (innerSL ℝ μ).comp (fderiv ℝ (fun z ↦ c (z, y)) x)) x :=
    hfx.hasFDerivAt.add ((innerSL ℝ μ).hasFDerivAt.comp x hcx.hasFDerivAt)
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [hsum.hasGradientAt.gradient, InnerProductSpace.toDual_symm_apply, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- Partial gradient decomposition `∇_y L = ∇_y f + (∇_y c)^* μ`. -/
theorem gradient_partial_lagrangian_y
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin (width 0))} {y : EuclideanSpace ℝ (Fin (width (Fin.last L)))}
    (hf : DifferentiableAt ℝ f (x, y)) (hc : DifferentiableAt ℝ c (x, y)) :
    gradient (fun w ↦ f (x, w) + inner ℝ μ (c (x, w))) y =
      gradient (fun w ↦ f (x, w)) y +
        (fderiv ℝ (fun w ↦ c (x, w)) y).adjoint μ := by
  have hfy : DifferentiableAt ℝ (fun w ↦ f (x, w)) y :=
    hf.comp y ((differentiableAt_const x).prodMk differentiableAt_id)
  have hcy : DifferentiableAt ℝ (fun w ↦ c (x, w)) y :=
    hc.comp y ((differentiableAt_const x).prodMk differentiableAt_id)
  have hsum : HasFDerivAt (fun w ↦ f (x, w) + inner ℝ μ (c (x, w)))
      (fderiv ℝ (fun w ↦ f (x, w)) y + (innerSL ℝ μ).comp (fderiv ℝ (fun w ↦ c (x, w)) y)) y :=
    hfy.hasFDerivAt.add ((innerSL ℝ μ).hasFDerivAt.comp y hcy.hasFDerivAt)
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [hsum.hasGradientAt.gradient, InnerProductSpace.toDual_symm_apply, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- Exact characterization of `clarkeGradSubdiff (embeddedLagrangian f c μ net) x` via
`clarkeJacobian net.evalEuclidean x`. -/
theorem clarkeGradSubdiff_embeddedLagrangian_eq (net : FeedforwardNet L width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin (width 0)))
    (hf : ContDiffAt ℝ 1 f (x, net.evalEuclidean x))
    (hc : ContDiffAt ℝ 1 c (x, net.evalEuclidean x)) :
    clarkeGradSubdiff (embeddedLagrangian f c μ net) x =
      (fun M : EuclideanSpace ℝ (Fin (width 0)) →L[ℝ]
          EuclideanSpace ℝ (Fin (width (Fin.last L))) ↦
        gradient (fun z ↦ f (z, net.evalEuclidean x) + inner ℝ μ (c (z, net.evalEuclidean x))) x +
          M.adjoint (gradient (fun w ↦ f (x, w) + inner ℝ μ (c (x, w)))
            (net.evalEuclidean x))) ''
        clarkeJacobian net.evalEuclidean x := by
  let E := EuclideanSpace ℝ (Fin (width 0))
  let F := EuclideanSpace ℝ (Fin (width (Fin.last L)))
  let φ : E × F → ℝ := fun p ↦ f p + inner ℝ μ (c p)
  let φLp : WithLp 2 (E × F) → ℝ := fun p ↦ φ p.ofLp
  let G : E → WithLp 2 (E × F) := fun z ↦ WithLp.toLp 2 (z, net.evalEuclidean z)
  have hcomp_eq : embeddedLagrangian f c μ net = φLp ∘ G := rfl
  obtain ⟨Knet, hKnet⟩ := FeedforwardNet.exists_lipschitzWith_evalEuclidean net
  let eInv : E × F →L[ℝ] WithLp 2 (E × F) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap
  have hpair_lip : LipschitzWith (max 1 Knet) (fun z : E ↦ (z, net.evalEuclidean z)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x₁ x₂
    have hnet := hKnet.dist_le_mul x₁ x₂
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨le_trans (le_mul_of_one_le_left dist_nonneg (by norm_num))
      (mul_le_mul_of_nonneg_right (le_max_left 1 Knet) dist_nonneg),
      hnet.trans (mul_le_mul_of_nonneg_right (le_max_right 1 Knet) dist_nonneg)⟩
  have hG_lip : LipschitzWith (‖eInv‖₊ * max 1 Knet) G :=
    eInv.lipschitzWith.comp hpair_lip
  have hφ_cd : ContDiffAt ℝ 1 φLp (G x) := by
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap
    have hfe : ContDiffAt ℝ 1 (fun p : WithLp 2 (E × F) ↦ f p.ofLp) (G x) :=
      hf.comp (G x) e.contDiff.contDiffAt
    have hce : ContDiffAt ℝ 1 (fun p : WithLp 2 (E × F) ↦ inner ℝ μ (c p.ofLp)) (G x) :=
      (innerSL ℝ μ).contDiff.contDiffAt.comp (G x) (hc.comp (G x) e.contDiff.contDiffAt)
    exact hfe.add hce
  rw [hcomp_eq,
    clarkeGradSubdiff_comp_eq_of_contDiffAt Filter.univ_mem hG_lip.lipschitzOnWith hφ_cd,
    clarkeJacobian_graphLp]
  have hφ_diff : DifferentiableAt ℝ φ (x, net.evalEuclidean x) :=
    hf.differentiableAt one_ne_zero |>.add
      ((innerSL ℝ μ).differentiableAt.comp (x, net.evalEuclidean x)
        (hc.differentiableAt one_ne_zero))
  have hgrad := gradient_lagrangianLp_eq hφ_diff
  ext g
  simp only [Set.mem_image, eq_comm]
  constructor
  · rintro ⟨N, ⟨M, hM, rfl⟩, rfl⟩
    refine ⟨M, hM, ?_⟩
    change (graphCLM M).adjoint (gradient φLp (G x)) = _
    rw [hgrad, graphCLM_adjoint_apply]
  · rintro ⟨M, hM, rfl⟩
    refine ⟨graphCLM M, ⟨M, hM, rfl⟩, ?_⟩
    change _ = (graphCLM M).adjoint (gradient φLp (G x))
    rw [hgrad, graphCLM_adjoint_apply]

/-- Convex-hull characterization of embedded Clarke stationarity: under `ContDiffAt ℝ 1` of `f, c`
and `IsZeroNeuronHyperplanesGeneralPosition net x`, `x` is embedded Clarke stationary iff there
exist multipliers `μ ≥ 0` with `⟪μ, c^*⟫ = 0` and an operator
`M ∈ convexHull ℝ (admissibleJacobianCLMs net x.ofLp)` such that
`∇_x L^* + M^* (∇_y L^*) = 0`. -/
theorem isEmbeddedClarkeStationary_iff_exists_convexHull (net : FeedforwardNet L width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (hf : ContDiffAt ℝ 1 f (x, net.evalEuclidean x))
    (hc : ContDiffAt ℝ 1 c (x, net.evalEuclidean x))
    (hgp : IsZeroNeuronHyperplanesGeneralPosition net x) :
    IsEmbeddedClarkeStationary net f c x ↔
      (∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0) ∧
        ∃ μ : EuclideanSpace ℝ (Fin m),
          (∀ k : Fin m, 0 ≤ μ k) ∧
          inner ℝ μ (c (x, net.evalEuclidean x)) = 0 ∧
          ∃ M ∈ convexHull ℝ (admissibleJacobianCLMs net x.ofLp),
            gradient (fun z ↦ f (z, net.evalEuclidean x) +
                inner ℝ μ (c (z, net.evalEuclidean x))) x +
              M.adjoint (gradient (fun w ↦ f (x, w) + inner ℝ μ (c (x, w)))
                (net.evalEuclidean x)) = 0 := by
  have hcj := clarkeJacobian_eq_convexHull_admissibleJacobianCLMs_of_isInGeneralPosition net x hgp
  simp only [isEmbeddedClarkeStationary_iff]
  refine and_congr_right fun _ ↦ exists_congr fun μ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [clarkeGradSubdiff_embeddedLagrangian_eq net f c μ x hf hc, hcj]
  simp only [Set.mem_image, eq_comm]

/-- Sufficiency of factored embedded stationarity at arbitrary depth `L`: under `ContDiffAt ℝ 1`
of `f, c` and `IsZeroNeuronHyperplanesGeneralPosition net x`, `IsEmbeddedFactoredStationary`
implies `IsEmbeddedClarkeStationary`. -/
theorem isEmbeddedClarkeStationary_of_isEmbeddedFactoredStationary (net : FeedforwardNet L width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (hf : ContDiffAt ℝ 1 f (x, net.evalEuclidean x))
    (hc : ContDiffAt ℝ 1 c (x, net.evalEuclidean x))
    (hgp : IsZeroNeuronHyperplanesGeneralPosition net x)
    (hfac : IsEmbeddedFactoredStationary net f c x) :
    IsEmbeddedClarkeStationary net f c x := by
  rw [isEmbeddedClarkeStationary_iff_exists_convexHull net f c x hf hc hgp]
  rcases hfac with ⟨hc_le, μ, κ, hμ_nonneg, hcomp, hκ_adm, hgrad⟩
  refine ⟨hc_le, μ, hμ_nonneg, hcomp, scaledJacobianCLM net κ,
    subset_convexHull ℝ _ ⟨κ, hκ_adm, rfl⟩, ?_⟩
  rwa [adjoint_scaledJacobianCLM_eq]

/-- Exact 1-layer Embedded Stationarity equivalence (`L = 1`): under `ContDiffAt ℝ 1` and
`IsZeroNeuronHyperplanesGeneralPosition net x`, embedded Clarke stationarity is equivalent to
factored embedded stationarity. -/
theorem isEmbeddedClarkeStationary_iff_factored_one_layer {width : Fin 2 → ℕ}
    (net : FeedforwardNet 1 width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last 1))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last 1))) →
      EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (hf : ContDiffAt ℝ 1 f (x, net.evalEuclidean x))
    (hc : ContDiffAt ℝ 1 c (x, net.evalEuclidean x))
    (hgp : IsZeroNeuronHyperplanesGeneralPosition net x) :
    IsEmbeddedClarkeStationary net f c x ↔ IsEmbeddedFactoredStationary net f c x := by
  rw [isEmbeddedClarkeStationary_iff_exists_convexHull net f c x hf hc hgp]
  have hconv := (convex_admissibleJacobianCLMs_one_layer net x.ofLp).convexHull_eq
  rw [hconv]
  simp only [isEmbeddedFactoredStationary_iff, mem_admissibleJacobianCLMs_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨μ, hμ, hcomp, _, ⟨κ, hκ, rfl⟩, hgrad⟩
    refine ⟨μ, κ, hμ, hcomp, hκ, ?_⟩
    rwa [← adjoint_scaledJacobianCLM_eq net κ]
  · rintro ⟨μ, κ, hμ, hcomp, hκ, hgrad⟩
    refine ⟨μ, hμ, hcomp, scaledJacobianCLM net κ, ⟨κ, hκ, rfl⟩, ?_⟩
    rwa [adjoint_scaledJacobianCLM_eq]

/-- Affine objective $f(x, y) = -\frac{1}{2} x_0 - \frac{3}{2} x_1 + y_0 + 3 y_1$ for the `L = 2`
stationarity counterexample. -/
noncomputable def counterexampleTwoLayerObj
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ (WithLp.toLp 2 ![-1 / 2, -3 / 2]) p.1 + inner ℝ (WithLp.toLp 2 ![1, 3]) p.2

/-- Constant interior constraint $c(x, y) = -1$ for the `L = 2` stationarity counterexample. -/
@[expose] noncomputable def counterexampleTwoLayerConstr
    (_p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![-1]

@[simp, grind =]
lemma counterexampleTwoLayerConstr_apply
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    counterexampleTwoLayerConstr p = WithLp.toLp 2 ![-1] := by rfl

/-- Convex compact domain $\overline{B}(0, 2) \subset \mathbb{R}^2$ for the `L = 2` stationarity
counterexample. -/
@[expose] noncomputable def counterexampleTwoLayerDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 2

/-- Properties of `(counterexampleTwoLayerNet, counterexampleTwoLayerObj,
counterexampleTwoLayerConstr, counterexampleTwoLayerDomain, counterexampleTwoLayerX)`: it
satisfies `SatisfiesGeneralAssumption`, interior feasibility,
`IsZeroNeuronHyperplanesGeneralPosition`, strictly positive output gradient `∇_y f^* > 0`, and
`IsEmbeddedClarkeStationary`, while failing `IsEmbeddedFactoredStationary`. -/
theorem counterexampleTwoLayer_program_properties :
    SatisfiesGeneralAssumption counterexampleTwoLayerObj counterexampleTwoLayerConstr
      counterexampleTwoLayerDomain ∧
    counterexampleTwoLayerX ∈ counterexampleTwoLayerDomain ∧
    (∀ j : Fin 2, 0 < gradient (fun w ↦ counterexampleTwoLayerObj (counterexampleTwoLayerX, w))
      (counterexampleTwoLayerNet.evalEuclidean counterexampleTwoLayerX) j) ∧
    IsEmbeddedClarkeStationary counterexampleTwoLayerNet counterexampleTwoLayerObj
      counterexampleTwoLayerConstr counterexampleTwoLayerX ∧
    ¬ IsEmbeddedFactoredStationary counterexampleTwoLayerNet counterexampleTwoLayerObj
      counterexampleTwoLayerConstr counterexampleTwoLayerX := by
  let cx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -3 / 2]
  let cy : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 3]
  let Lf : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (innerSL ℝ cx).comp (ContinuousLinearMap.fst ℝ _ _) +
      (innerSL ℝ cy).comp (ContinuousLinearMap.snd ℝ _ _)
  have hf_eq : counterexampleTwoLayerObj = ⇑Lf := by
    ext p
    simp [counterexampleTwoLayerObj, Lf, cx, cy]
  have hass : SatisfiesGeneralAssumption counterexampleTwoLayerObj counterexampleTwoLayerConstr
      counterexampleTwoLayerDomain := by
    refine ⟨hf_eq ▸ (Lf.contDiff : ContDiff ℝ 2 Lf),
      hf_eq ▸ Lf.toLinearMap.convexOn convex_univ, contDiff_const,
      fun _ ↦ convexOn_const _ convex_univ, convex_closedBall 0 2, isCompact_closedBall 0 2⟩
  have hx_mem : counterexampleTwoLayerX ∈ counterexampleTwoLayerDomain := by
    rw [counterexampleTwoLayerDomain, Metric.mem_closedBall, dist_zero_right,
      counterexampleTwoLayerX_norm]
    norm_num
  have hgrad_x : ∀ μ : EuclideanSpace ℝ (Fin 1),
      gradient (fun z ↦ counterexampleTwoLayerObj
          (z, counterexampleTwoLayerNet.evalEuclidean counterexampleTwoLayerX) +
        inner ℝ μ (counterexampleTwoLayerConstr
          (z, counterexampleTwoLayerNet.evalEuclidean counterexampleTwoLayerX)))
        counterexampleTwoLayerX = cx := by
    intro μ
    have hf_const : (fun z ↦ counterexampleTwoLayerObj
          (z, counterexampleTwoLayerNet.evalEuclidean counterexampleTwoLayerX) +
        inner ℝ μ (counterexampleTwoLayerConstr
          (z, counterexampleTwoLayerNet.evalEuclidean counterexampleTwoLayerX))) =
        fun z ↦ innerSL ℝ cx z +
          (inner ℝ cy (counterexampleTwoLayerNet.evalEuclidean counterexampleTwoLayerX) +
            inner ℝ μ (WithLp.toLp 2 ![-1])) := by
      ext z
      simp [counterexampleTwoLayerObj, counterexampleTwoLayerConstr, cx, cy, add_assoc]
    rw [hf_const, (((innerSL ℝ cx).hasFDerivAt.add_const _).hasGradientAt).gradient]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
  have hgrad_y : ∀ μ : EuclideanSpace ℝ (Fin 1),
      gradient (fun w ↦ counterexampleTwoLayerObj (counterexampleTwoLayerX, w) +
        inner ℝ μ (counterexampleTwoLayerConstr (counterexampleTwoLayerX, w)))
        (counterexampleTwoLayerNet.evalEuclidean counterexampleTwoLayerX) = cy := by
    intro μ
    have hf_const : (fun w ↦ counterexampleTwoLayerObj (counterexampleTwoLayerX, w) +
        inner ℝ μ (counterexampleTwoLayerConstr (counterexampleTwoLayerX, w))) =
        fun w ↦ innerSL ℝ cy w +
          (inner ℝ cx counterexampleTwoLayerX + inner ℝ μ (WithLp.toLp 2 ![-1])) := by
      ext w
      simp [counterexampleTwoLayerObj, counterexampleTwoLayerConstr, cx, cy]
      ring
    rw [hf_const, (((innerSL ℝ cy).hasFDerivAt.add_const _).hasGradientAt).gradient]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
  have hgrad_f_y_pos : ∀ j : Fin 2,
      0 < gradient (fun w ↦ counterexampleTwoLayerObj (counterexampleTwoLayerX, w))
        (counterexampleTwoLayerNet.evalEuclidean counterexampleTwoLayerX) j := by
    have heq : gradient (fun w ↦ counterexampleTwoLayerObj (counterexampleTwoLayerX, w))
        (counterexampleTwoLayerNet.evalEuclidean counterexampleTwoLayerX) = cy := by
      simpa [counterexampleTwoLayerConstr] using hgrad_y 0
    rw [heq]
    intro j
    fin_cases j <;> norm_num [cy]
  have hpre := counterexampleTwoLayer_preAct
  have hclarke : IsEmbeddedClarkeStationary counterexampleTwoLayerNet counterexampleTwoLayerObj
      counterexampleTwoLayerConstr counterexampleTwoLayerX := by
    rw [isEmbeddedClarkeStationary_iff_exists_convexHull counterexampleTwoLayerNet
      counterexampleTwoLayerObj counterexampleTwoLayerConstr counterexampleTwoLayerX
      (hass.1.contDiffAt.of_le one_le_two) (hass.2.2.1.contDiffAt.of_le one_le_two)
      counterexampleTwoLayer_generalPosition]
    refine ⟨fun k ↦ by fin_cases k; simp [counterexampleTwoLayerConstr],
      0, fun _ ↦ le_rfl, by simp, ?_⟩
    let κ₁ : (l : Fin 2) → Fin 2 → ℝ := fun l j ↦ if l = 0 ∧ j = 0 then 0 else 1
    let κ₂ : (l : Fin 2) → Fin 2 → ℝ := fun l j ↦ if l = 1 ∧ j = 1 then 0 else 1
    have hκ₁ : IsAdmissibleScaling counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp κ₁ := by
      refine ⟨fun l i ha ↦ ?_, fun l i _ ↦ ?_, fun l i hi ↦ ?_⟩
      · rw [mem_activeNeurons_iff] at ha
        fin_cases l <;> fin_cases i
        · change 0 < counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 0 at ha
          linarith [hpre.1]
        · simp [κ₁]
        · simp [κ₁]
        · change 0 < counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 1 at ha
          linarith [hpre.2.2.2]
      · by_cases h : l = 0 ∧ i = 0 <;> simp [κ₁, h]
      · rw [mem_inactiveNeurons_iff] at hi
        fin_cases l <;> fin_cases i
        · change counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 0 < 0 at hi
          linarith [hpre.1]
        · change counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 1 < 0 at hi
          linarith [hpre.2.1]
        · change counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 0 < 0 at hi
          linarith [hpre.2.2.1]
        · change counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 1 < 0 at hi
          linarith [hpre.2.2.2]
    have hκ₂ : IsAdmissibleScaling counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp κ₂ := by
      refine ⟨fun l i ha ↦ ?_, fun l i _ ↦ ?_, fun l i hi ↦ ?_⟩
      · rw [mem_activeNeurons_iff] at ha
        fin_cases l <;> fin_cases i
        · change 0 < counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 0 at ha
          linarith [hpre.1]
        · simp [κ₂]
        · simp [κ₂]
        · change 0 < counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 1 at ha
          linarith [hpre.2.2.2]
      · by_cases h : l = 1 ∧ i = 1 <;> simp [κ₂, h]
      · rw [mem_inactiveNeurons_iff] at hi
        fin_cases l <;> fin_cases i
        · change counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 0 < 0 at hi
          linarith [hpre.1]
        · change counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 1 < 0 at hi
          linarith [hpre.2.1]
        · change counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 0 < 0 at hi
          linarith [hpre.2.2.1]
        · change counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 1 < 0 at hi
          linarith [hpre.2.2.2]
    let M := (1 / 2 : ℝ) • scaledJacobianCLM counterexampleTwoLayerNet κ₁ +
      (1 / 2 : ℝ) • scaledJacobianCLM counterexampleTwoLayerNet κ₂
    refine ⟨M, (convex_convexHull ℝ _)
      (subset_convexHull ℝ (admissibleJacobianCLMs counterexampleTwoLayerNet
        counterexampleTwoLayerX.ofLp) ⟨κ₁, hκ₁, rfl⟩)
      (subset_convexHull ℝ (admissibleJacobianCLMs counterexampleTwoLayerNet
        counterexampleTwoLayerX.ofLp) ⟨κ₂, hκ₂, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num), ?_⟩
    rw [hgrad_x 0, hgrad_y 0]
    apply WithLp.ofLp_injective 2
    have hM_adj : (M.adjoint cy).ofLp =
        (1 / 2 : ℝ) • (scaledJacobian counterexampleTwoLayerNet κ₁ *ᵥ cy.ofLp) +
          (1 / 2 : ℝ) • (scaledJacobian counterexampleTwoLayerNet κ₂ *ᵥ cy.ofLp) := by
      simp only [M, map_add, map_smul, add_apply, smul_apply]
      rw [adjoint_scaledJacobianCLM_eq counterexampleTwoLayerNet κ₁,
        adjoint_scaledJacobianCLM_eq counterexampleTwoLayerNet κ₂]
      rfl
    have hm1 := counterexampleTwoLayer_scaledJacobian_formula
      (by simp [κ₁] : κ₁ 0 1 = 1) (by simp [κ₁] : κ₁ 1 0 = 1)
    have hm2 := counterexampleTwoLayer_scaledJacobian_formula
      (by simp [κ₂] : κ₂ 0 1 = 1) (by simp [κ₂] : κ₂ 1 0 = 1)
    change cx.ofLp + (M.adjoint cy).ofLp = 0
    rw [hM_adj, hm1, hm2]
    ext i
    fin_cases i <;>
    · simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, cx, cy, κ₁, κ₂, smul_eq_mul,
        Pi.zero_apply]
      norm_num
  have hnot_fac : ¬ IsEmbeddedFactoredStationary counterexampleTwoLayerNet
      counterexampleTwoLayerObj counterexampleTwoLayerConstr counterexampleTwoLayerX := by
    rintro ⟨_, μ, κ, _, _, hκ, hstat⟩
    rw [hgrad_x μ, hgrad_y μ] at hstat
    have hstat_of := congrArg WithLp.ofLp hstat
    have h01 : κ 0 1 = 1 := hκ.1 0 1 (by rw [mem_activeNeurons_iff, hpre.2.1]; norm_num)
    have h10 : κ 1 0 = 1 := hκ.1 1 0 (by rw [mem_activeNeurons_iff, hpre.2.2.1]; norm_num)
    have hm := counterexampleTwoLayer_scaledJacobian_formula h01 h10
    have h00_icc := hκ.2.1 0 0 (by rw [mem_zeroNeurons_iff]; exact hpre.1)
    have he0 := congrFun hstat_of 0
    have he1 := congrFun hstat_of 1
    simp only [PiLp.add_apply, PiLp.zero_apply, hm, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, cx, cy]
      at he0 he1
    have hβ : κ 1 1 = 1 / 2 := by linarith
    rw [hβ] at he0
    have hα : κ 0 0 = -1 := by linarith
    linarith [h00_icc.1]
  exact ⟨hass, hx_mem, hgrad_f_y_pos, hclarke, hnot_fac⟩

/-- Multi-layer counterexample (`L = 2`) showing that embedded Clarke stationarity does not imply
factored embedded stationarity: there exists a 2-layer ReLU network and convex smooth program
`(f, c, X)` satisfying `SatisfiesGeneralAssumption`, interior feasibility,
`IsZeroNeuronHyperplanesGeneralPosition`, and strictly positive output gradient
`0 < (∇_y f^*) j` for every coordinate, such that `IsEmbeddedClarkeStationary` holds while
`IsEmbeddedFactoredStationary` fails. -/
theorem exists_embeddedClarkeStationary_not_factored_counterexample :
    ∃ (width : Fin 3 → ℕ) (net : FeedforwardNet 2 width)
      (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last 2))) → ℝ)
      (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last 2))) →
        EuclideanSpace ℝ (Fin 1))
      (X : Set (EuclideanSpace ℝ (Fin (width 0))))
      (x : EuclideanSpace ℝ (Fin (width 0))),
      SatisfiesGeneralAssumption f c X ∧
      x ∈ X ∧
      IsZeroNeuronHyperplanesGeneralPosition net x ∧
      (∀ j : Fin (width (Fin.last 2)),
        0 < gradient (fun w ↦ f (x, w)) (net.evalEuclidean x) j) ∧
      IsEmbeddedClarkeStationary net f c x ∧
      ¬ IsEmbeddedFactoredStationary net f c x :=
  let ⟨hass, hx, hpos, hcl, hnf⟩ := counterexampleTwoLayer_program_properties
  ⟨fun _ ↦ 2, counterexampleTwoLayerNet, counterexampleTwoLayerObj, counterexampleTwoLayerConstr,
    counterexampleTwoLayerDomain, counterexampleTwoLayerX, hass, hx,
    counterexampleTwoLayer_generalPosition, hpos, hcl, hnf⟩

end EmbeddedStationaritySection

end Papers.arxiv_2111_10489
