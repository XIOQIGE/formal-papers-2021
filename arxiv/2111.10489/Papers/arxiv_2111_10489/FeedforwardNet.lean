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

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Feedforward Neural Network Surrogates and Embedded Surrogate Program

This module formalizes the feedforward deep neural network (DNN) surrogate carrier, layerwise
forward pass, continuity and global Lipschitz regularity, the realization equivalence with
`TauCeti.Neuromanifold.MLPSpec`, the embedded surrogate optimization program, and global
compactness/attainment under the standing smoothness and convexity assumptions from Section 1 of
Dominic Yang, Prasanna Balaprakash, and Sven Leyffer, *Modeling Design and Control Problems
Involving Neural Network Surrogates* (`arXiv:2111.10489v1`).

## Main declarations

* `Papers.arxiv_2111_10489.FeedforwardNet`, `FeedforwardNet.layerAffine`,
  `FeedforwardNet.evalAct`, `FeedforwardNet.evalOutAct`, `FeedforwardNet.evalEuclideanAct`,
  `FeedforwardNet.evalLayer`, `FeedforwardNet.eval`, `FeedforwardNet.evalEuclidean`,
  `FeedforwardNet.preAct`, `FeedforwardNet.tail`.
* `FeedforwardNet.continuous_layerAffine`, `FeedforwardNet.continuous_evalAct`,
  `FeedforwardNet.continuous_evalOutAct`, `FeedforwardNet.continuous_evalEuclideanAct`,
  `FeedforwardNet.continuous_eval`, `FeedforwardNet.continuous_evalEuclidean`,
  `FeedforwardNet.continuous_preAct`, `FeedforwardNet.exists_lipschitzWith_evalEuclidean`,
  `FeedforwardNet.locallyLipschitz_evalEuclidean`.
* `FeedforwardNet.toMLPSpec`, `FeedforwardNet.toMLPParameters`,
  `FeedforwardNet.evalPrefix_toMLPSpec_castSucc`, `FeedforwardNet.realize_toMLPSpec`.
* `Papers.arxiv_2111_10489.IsEmbeddedFeasible`,
  `Papers.arxiv_2111_10489.SatisfiesGeneralAssumption`,
  `Papers.arxiv_2111_10489.isCompact_embeddedFeasible`,
  `Papers.arxiv_2111_10489.exists_isMinOn_embeddedFeasible`.

## Source correspondence

* Section 1 (`intro.tex`, lines 14–20), ``: `FeedforwardNet` and its forward
  evaluation, regularity, and `TauCeti.Neuromanifold.MLPSpec` realization API.
* Section 1 (`intro.tex`, lines 8–10, 33–40), ``, ``:
  `IsEmbeddedFeasible`, `SatisfiesGeneralAssumption`, `isCompact_embeddedFeasible`,
  `exists_isMinOn_embeddedFeasible`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace Papers.arxiv_2111_10489

/-! ### 1. Feedforward Neural Networks -/

/-- A feedforward neural network of depth `L` with layer widths `width : Fin (L + 1) → ℕ`,
storing weight matrices $W^\ell \in \mathbb{R}^{d_{\ell-1} \times d_\ell}$ and bias vectors
$b^\ell \in \mathbb{R}^{d_\ell}$ for each layer $\ell \in \{0, \dots, L - 1\}$. -/
@[ext]
structure FeedforwardNet (L : ℕ) (width : Fin (L + 1) → ℕ) where
  /-- Weight matrix $W^\ell \in \mathbb{R}^{\mathrm{width}(\ell) \times \mathrm{width}(\ell+1)}$
  at layer `l : Fin L`. -/
  weight : (l : Fin L) → Matrix (Fin (width l.castSucc)) (Fin (width l.succ)) ℝ
  /-- Bias vector $b^\ell \in \mathbb{R}^{\mathrm{width}(\ell+1)}$ at layer `l : Fin L`. -/
  bias : (l : Fin L) → Fin (width l.succ) → ℝ

namespace FeedforwardNet

section Basic

variable {L : ℕ} {width : Fin (L + 1) → ℕ}

/-- Affine pre-activation transformation $(W^\ell)^\top z + b^\ell$ at layer `l : Fin L`. -/
def layerAffine (net : FeedforwardNet L width) (l : Fin L)
    (z : Fin (width l.castSucc) → ℝ) : Fin (width l.succ) → ℝ :=
  (net.weight l)ᵀ *ᵥ z + net.bias l

/-- Definitional unfolding of `layerAffine`. -/
lemma layerAffine_def (net : FeedforwardNet L width) (l : Fin L)
    (z : Fin (width l.castSucc) → ℝ) :
    net.layerAffine l z = (net.weight l)ᵀ *ᵥ z + net.bias l := rfl

@[simp, grind =]
lemma layerAffine_apply (net : FeedforwardNet L width) (l : Fin L)
    (z : Fin (width l.castSucc) → ℝ) (j : Fin (width l.succ)) :
    net.layerAffine l z j = (fun k ↦ net.weight l k j) ⬝ᵥ z + net.bias l j := rfl

/-- Layerwise activation trajectory $x^0, \dots, x^L$ of `net` under scalar activation `σ`,
defined recursively by $x^0 = x$ and $x^{\ell+1}_j = \sigma((W^\ell)^\top x^\ell + b^\ell)_j$. -/
def evalAct (σ : ℝ → ℝ) (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    (i : Fin (L + 1)) → Fin (width i) → ℝ :=
  Fin.induction x fun l prev j ↦ σ (net.layerAffine l prev j)

/-- Definitional unfolding of `evalAct`. -/
lemma evalAct_def (σ : ℝ → ℝ) (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    net.evalAct σ x = Fin.induction x fun l prev j ↦ σ (net.layerAffine l prev j) := rfl

@[simp, grind =] lemma evalAct_zero (σ : ℝ → ℝ) (net : FeedforwardNet L width)
    (x : Fin (width 0) → ℝ) : net.evalAct σ x 0 = x := Fin.induction_zero ..

@[simp, grind =] lemma evalAct_succ (σ : ℝ → ℝ) (net : FeedforwardNet L width)
    (x : Fin (width 0) → ℝ) (l : Fin L) :
    net.evalAct σ x l.succ = fun j ↦ σ (net.layerAffine l (net.evalAct σ x l.castSucc) j) :=
  Fin.induction_succ ..

/-- Output layer evaluation $x^L = \mathrm{DNN}_\sigma(x)$ under scalar activation `σ`. -/
def evalOutAct (σ : ℝ → ℝ) (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    Fin (width (Fin.last L)) → ℝ := net.evalAct σ x (Fin.last L)

/-- Definitional unfolding of `evalOutAct`. -/
lemma evalOutAct_def (σ : ℝ → ℝ) (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    net.evalOutAct σ x = net.evalAct σ x (Fin.last L) := rfl

@[simp, grind =] lemma evalOutAct_zero_layers (σ : ℝ → ℝ) {w : Fin 1 → ℕ} (net : FeedforwardNet 0 w)
    (x : Fin (w 0) → ℝ) : net.evalOutAct σ x = x := net.evalAct_zero σ x

/-- One-layer evaluation formula for `evalOutAct`. -/
theorem evalOutAct_one_layer (σ : ℝ → ℝ) {w : Fin 2 → ℕ} (net : FeedforwardNet 1 w)
    (x : Fin (w 0) → ℝ) :
    net.evalOutAct σ x = fun j ↦ σ (net.layerAffine 0 x j) := net.evalAct_succ σ x 0

/-- Euclidean-space wrapper for `evalOutAct σ`: maps `EuclideanSpace ℝ (Fin (width 0))` to
`EuclideanSpace ℝ (Fin (width (Fin.last L)))`. -/
def evalEuclideanAct (σ : ℝ → ℝ) (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) : EuclideanSpace ℝ (Fin (width (Fin.last L))) :=
  WithLp.toLp 2 (net.evalOutAct σ x.ofLp)

/-- Definitional unfolding of `evalEuclideanAct`. -/
lemma evalEuclideanAct_def (σ : ℝ → ℝ) (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    net.evalEuclideanAct σ x = WithLp.toLp 2 (net.evalOutAct σ x.ofLp) := rfl

@[simp, grind =] lemma evalEuclideanAct_apply (σ : ℝ → ℝ) (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) (j : Fin (width (Fin.last L))) :
    net.evalEuclideanAct σ x j = net.evalOutAct σ x.ofLp j := rfl

/-- ReLU layerwise evaluation trajectory $x^0, \dots, x^L$ using `Real.relu`. -/
noncomputable def evalLayer (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    (i : Fin (L + 1)) → Fin (width i) → ℝ := net.evalAct Real.relu x

/-- Definitional unfolding of `evalLayer`. -/
lemma evalLayer_def (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    net.evalLayer x = net.evalAct Real.relu x := rfl

@[simp, grind =] lemma evalLayer_zero (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    net.evalLayer x 0 = x := net.evalAct_zero Real.relu x

@[simp, grind =] lemma evalLayer_succ (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ)
    (l : Fin L) :
    net.evalLayer x l.succ =
      fun j ↦ Real.relu (net.layerAffine l (net.evalLayer x l.castSucc) j) :=
  net.evalAct_succ Real.relu x l

/-- ReLU feedforward network output $\mathrm{DNN}(x) = x^L$ on `Fin (width 0) → ℝ`. -/
noncomputable def eval (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    Fin (width (Fin.last L)) → ℝ := net.evalOutAct Real.relu x

/-- Definitional unfolding of `eval`. -/
lemma eval_def (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    net.eval x = net.evalOutAct Real.relu x := rfl

/-- Last-layer identity relating `eval` and `evalLayer`. -/
lemma eval_eq_evalLayer_last (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    net.eval x = net.evalLayer x (Fin.last L) := rfl

@[simp, grind =] lemma eval_zero_layers {w : Fin 1 → ℕ} (net : FeedforwardNet 0 w)
    (x : Fin (w 0) → ℝ) : net.eval x = x := net.evalOutAct_zero_layers Real.relu x

/-- One-layer evaluation formula for ReLU `eval`. -/
theorem eval_one_layer {w : Fin 2 → ℕ} (net : FeedforwardNet 1 w) (x : Fin (w 0) → ℝ) :
    net.eval x = fun j ↦ Real.relu (net.layerAffine 0 x j) :=
  net.evalOutAct_one_layer Real.relu x

/-- ReLU feedforward network evaluation on `EuclideanSpace ℝ (Fin (width 0))`. -/
noncomputable def evalEuclidean (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) : EuclideanSpace ℝ (Fin (width (Fin.last L))) :=
  net.evalEuclideanAct Real.relu x

/-- Definitional unfolding of `evalEuclidean`. -/
lemma evalEuclidean_def (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    net.evalEuclidean x = net.evalEuclideanAct Real.relu x := rfl

@[simp, grind =] lemma evalEuclidean_apply (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) (j : Fin (width (Fin.last L))) :
    net.evalEuclidean x j = net.eval x.ofLp j := rfl

/-- Coordinatewise `ofLp` representation of `net.evalEuclidean x`. -/
@[simp, grind =] lemma ofLp_evalEuclidean (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    (net.evalEuclidean x).ofLp = net.eval x.ofLp := rfl

/-- Pre-activation vector $(W^\ell)^\top x^\ell + b^\ell$ at layer `l : Fin L` along the ReLU
forward pass of `net`. -/
noncomputable def preAct (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) (l : Fin L) :
    Fin (width l.succ) → ℝ := net.layerAffine l (net.evalLayer x l.castSucc)

/-- Definitional unfolding of `preAct`. -/
lemma preAct_def (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) (l : Fin L) :
    net.preAct x l = net.layerAffine l (net.evalLayer x l.castSucc) := rfl

@[simp, grind =] lemma preAct_apply (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ)
    (l : Fin L) (j : Fin (width l.succ)) :
    net.preAct x l j = (fun k ↦ net.weight l k j) ⬝ᵥ net.evalLayer x l.castSucc + net.bias l j :=
  rfl

@[simp, grind =] lemma evalLayer_succ_eq_relu_preAct (net : FeedforwardNet L width)
    (x : Fin (width 0) → ℝ) (l : Fin L) (j : Fin (width l.succ)) :
    net.evalLayer x l.succ j = Real.relu (net.preAct x l j) := rfl

end Basic

section Tail

/-- Tail subnetwork obtained by dropping the first layer (`l = 0`) of a depth-`(L + 1)`
feedforward network, with shifted widths `Fin.tail width`. -/
def tail {L : ℕ} {width : Fin (L + 2) → ℕ} (net : FeedforwardNet (L + 1) width) :
    FeedforwardNet L (Fin.tail width) where
  weight l := net.weight l.succ
  bias l := net.bias l.succ

/-- Definitional unfolding of `tail`. -/
lemma tail_def {L : ℕ} {width : Fin (L + 2) → ℕ} (net : FeedforwardNet (L + 1) width) :
    net.tail = ⟨fun l ↦ net.weight l.succ, fun l ↦ net.bias l.succ⟩ := rfl

@[simp, grind =] lemma tail_weight {L : ℕ} {width : Fin (L + 2) → ℕ}
    (net : FeedforwardNet (L + 1) width) (l : Fin L) : net.tail.weight l = net.weight l.succ := rfl

@[simp, grind =] lemma tail_bias {L : ℕ} {width : Fin (L + 2) → ℕ}
    (net : FeedforwardNet (L + 1) width) (l : Fin L) : net.tail.bias l = net.bias l.succ := rfl

@[simp, grind =] lemma tail_layerAffine {L : ℕ} {width : Fin (L + 2) → ℕ}
    (net : FeedforwardNet (L + 1) width) (l : Fin L) (z : Fin (width l.castSucc.succ) → ℝ) :
    net.tail.layerAffine l z = net.layerAffine l.succ z := rfl

/-- Step decomposition of `evalAct` via `net.tail`: evaluating layer `i.succ` on `x` equals
evaluating layer `i` of `net.tail` on the first-layer output `j ↦ σ (net.layerAffine 0 x j)`. -/
theorem evalAct_succ_eq_tail {L : ℕ} {width : Fin (L + 2) → ℕ} (σ : ℝ → ℝ)
    (net : FeedforwardNet (L + 1) width) (x : Fin (width 0) → ℝ) (i : Fin (L + 1)) :
    net.evalAct σ x i.succ =
      net.tail.evalAct σ (fun j ↦ σ (net.layerAffine 0 x j)) i := by
  induction i using Fin.induction with
  | zero => exact (net.evalAct_succ σ x 0).trans (net.tail.evalAct_zero σ _).symm
  | succ l ih => ext j; simp only [evalAct_succ]; rw [← ih]; rfl

/-- Step decomposition of `evalOutAct` via `net.tail`. -/
theorem evalOutAct_succ_eq_tail {L : ℕ} {width : Fin (L + 2) → ℕ} (σ : ℝ → ℝ)
    (net : FeedforwardNet (L + 1) width) (x : Fin (width 0) → ℝ) :
    net.evalOutAct σ x =
      net.tail.evalOutAct σ (fun j ↦ σ (net.layerAffine 0 x j)) :=
  net.evalAct_succ_eq_tail σ x (Fin.last L)

/-- Step decomposition of ReLU `evalLayer` via `net.tail`. -/
theorem evalLayer_succ_eq_tail {L : ℕ} {width : Fin (L + 2) → ℕ}
    (net : FeedforwardNet (L + 1) width) (x : Fin (width 0) → ℝ) (i : Fin (L + 1)) :
    net.evalLayer x i.succ =
      net.tail.evalLayer (fun j ↦ Real.relu (net.layerAffine 0 x j)) i :=
  net.evalAct_succ_eq_tail Real.relu x i

/-- Step decomposition of ReLU `eval` via `net.tail`. -/
theorem eval_succ_eq_tail {L : ℕ} {width : Fin (L + 2) → ℕ}
    (net : FeedforwardNet (L + 1) width) (x : Fin (width 0) → ℝ) :
    net.eval x = net.tail.eval (fun j ↦ Real.relu (net.layerAffine 0 x j)) :=
  net.evalOutAct_succ_eq_tail Real.relu x

end Tail

section Regularity

variable {L : ℕ} {width : Fin (L + 1) → ℕ}

/-- Each affine pre-activation map `net.layerAffine l` is continuous. -/
@[fun_prop] theorem continuous_layerAffine (net : FeedforwardNet L width) (l : Fin L) :
    Continuous (net.layerAffine l) := by
  rw [continuous_pi_iff]; intro j; simp only [layerAffine_apply, dotProduct]; fun_prop

/-- If the scalar activation `σ` is continuous, then `x ↦ net.evalAct σ x i` is continuous at
every layer `i : Fin (L + 1)`. -/
theorem continuous_evalAct {σ : ℝ → ℝ} (hσ : Continuous σ) (net : FeedforwardNet L width)
    (i : Fin (L + 1)) : Continuous (fun x ↦ net.evalAct σ x i) := by
  induction i using Fin.induction with
  | zero => exact continuous_id
  | succ l ih =>
    rw [continuous_pi_iff]; intro j; simp only [evalAct_succ]
    exact hσ.comp ((continuous_apply j).comp ((net.continuous_layerAffine l).comp ih))

/-- If `σ` is continuous, then `net.evalOutAct σ` is continuous. -/
theorem continuous_evalOutAct {σ : ℝ → ℝ} (hσ : Continuous σ) (net : FeedforwardNet L width) :
    Continuous (net.evalOutAct σ) := net.continuous_evalAct hσ (Fin.last L)

/-- If `σ` is continuous, then `net.evalEuclideanAct σ` is continuous. -/
theorem continuous_evalEuclideanAct {σ : ℝ → ℝ} (hσ : Continuous σ)
    (net : FeedforwardNet L width) : Continuous (net.evalEuclideanAct σ) :=
  (PiLp.continuous_toLp 2 _).comp ((net.continuous_evalOutAct hσ).comp (PiLp.continuous_ofLp 2 _))

/-- Forward evaluation `net.eval` of a ReLU feedforward network is continuous. -/
@[fun_prop] theorem continuous_eval (net : FeedforwardNet L width) : Continuous net.eval :=
  net.continuous_evalOutAct Real.continuous_relu

/-- Euclidean evaluation `net.evalEuclidean` of a ReLU feedforward network is continuous. -/
@[fun_prop] theorem continuous_evalEuclidean (net : FeedforwardNet L width) :
    Continuous net.evalEuclidean := net.continuous_evalEuclideanAct Real.continuous_relu

/-- Pre-activation `x ↦ net.preAct x l` at every layer `l : Fin L` is continuous. -/
@[fun_prop] theorem continuous_preAct (net : FeedforwardNet L width) (l : Fin L) :
    Continuous (fun x ↦ net.preAct x l) :=
  (net.continuous_layerAffine l).comp (net.continuous_evalAct Real.continuous_relu l.castSucc)

private lemma exists_lipschitzWith_layerAffine_euclidean (net : FeedforwardNet L width)
    (l : Fin L) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun z : EuclideanSpace ℝ (Fin (width l.castSucc)) ↦
        WithLp.toLp 2 (net.layerAffine l z.ofLp)) := by
  let linMap : EuclideanSpace ℝ (Fin (width l.castSucc)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (width l.succ)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (width l.succ) → ℝ)).symm.toLinearMap.comp
      ((Matrix.mulVecLin (net.weight l)ᵀ).comp
        (WithLp.linearEquiv 2 ℝ (Fin (width l.castSucc) → ℝ)).toLinearMap)
  let contLin := linMap.toContinuousLinearMap
  refine ⟨‖contLin‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hdiff : WithLp.toLp 2 (net.layerAffine l x.ofLp) -
      WithLp.toLp 2 (net.layerAffine l y.ofLp) = contLin (x - y) := by
    ext j
    change net.layerAffine l x.ofLp j - net.layerAffine l y.ofLp j =
      ((net.weight l)ᵀ *ᵥ (x.ofLp - y.ofLp)) j
    rw [layerAffine_def, layerAffine_def, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub,
      Matrix.mulVec_sub, Pi.sub_apply]
  rw [dist_eq_norm, hdiff, dist_eq_norm]
  exact contLin.le_opNorm (x - y)

private lemma lipschitzWith_one_relu_euclidean (d : ℕ) :
    LipschitzWith 1
      (fun z : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (fun j ↦ Real.relu (z.ofLp j))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Real.dist_eq, Real.dist_eq]
  change |Real.relu (x.ofLp j) - Real.relu (y.ofLp j)| ^ 2 ≤ |x.ofLp j - y.ofLp j| ^ 2
  have hle := Real.abs_relu_sub_relu_le (x.ofLp j) (y.ofLp j)
  exact sq_le_sq' (by linarith [abs_nonneg (Real.relu (x.ofLp j) - Real.relu (y.ofLp j))]) hle

/-- Every ReLU feedforward network is globally Lipschitz on `EuclideanSpace ℝ (Fin (width 0))`. -/
theorem exists_lipschitzWith_evalEuclidean (net : FeedforwardNet L width) :
    ∃ K : ℝ≥0, LipschitzWith K net.evalEuclidean := by
  suffices h : ∀ i : Fin (L + 1), ∃ K : ℝ≥0, LipschitzWith K
      (fun x : EuclideanSpace ℝ (Fin (width 0)) ↦ WithLp.toLp 2 (net.evalLayer x.ofLp i)) from
    h (Fin.last L)
  intro i
  induction i using Fin.induction with
  | zero => exact ⟨1, LipschitzWith.id⟩
  | succ l ih =>
    obtain ⟨K₁, hK₁⟩ := ih
    obtain ⟨K₂, hK₂⟩ := exists_lipschitzWith_layerAffine_euclidean net l
    refine ⟨1 * (K₂ * K₁), ?_⟩
    have hcomp := (lipschitzWith_one_relu_euclidean (width l.succ)).comp (hK₂.comp hK₁)
    simpa [Function.comp_def, evalLayer_succ] using hcomp

/-- Every ReLU feedforward network is locally Lipschitz on `EuclideanSpace ℝ (Fin (width 0))`. -/
theorem locallyLipschitz_evalEuclidean (net : FeedforwardNet L width) :
    LocallyLipschitz net.evalEuclidean :=
  let ⟨_, hK⟩ := net.exists_lipschitzWith_evalEuclidean
  hK.locallyLipschitz

end Regularity

section MLPSpecBridge

/-- Architecture specification `TauCeti.Neuromanifold.MLPSpec ℝ (L + 1)` associated with a
depth-`L` ReLU `FeedforwardNet` followed by an affine output head of dimension `nOut`. -/
noncomputable def toMLPSpec {L : ℕ} {width : Fin (L + 1) → ℕ}
    (_net : FeedforwardNet L width) (nOut : ℕ) :
    TauCeti.Neuromanifold.MLPSpec ℝ (L + 1) where
  width i := Fin.lastCases nOut width i
  activation _ := Real.relu

@[simp, grind =]
lemma toMLPSpec_width_castSucc {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (nOut : ℕ) (i : Fin (L + 1)) :
    (net.toMLPSpec nOut).width i.castSucc = width i := by
  simp [toMLPSpec]

@[simp, grind =]
lemma toMLPSpec_width_last {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (nOut : ℕ) :
    (net.toMLPSpec nOut).width (Fin.last (L + 1)) = nOut := by
  simp [toMLPSpec]

@[simp, grind =]
lemma toMLPSpec_activation {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (nOut : ℕ) (j : Fin L) :
    (net.toMLPSpec nOut).activation j = Real.relu := rfl

/-- Parameter bundle for `net.toMLPSpec nOut` formed by placing the transposed hidden weight
matrices `(net.weight l)ᵀ` and biases `net.bias l` at layers `0, …, L - 1` and appending the
transposed output head `(W_outᵀ, b_out)` at `Fin.last L`. -/
noncomputable def toMLPParameters {L nOut : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (W_out : Matrix (Fin (width (Fin.last L))) (Fin nOut) ℝ)
    (b_out : Fin nOut → ℝ) : (net.toMLPSpec nOut).Parameters :=
  Fin.lastCases
    (let h1 : (net.toMLPSpec nOut).width (Fin.last L).succ = nOut := by
        rw [Fin.succ_last, toMLPSpec_width_last]
      let h2 : (net.toMLPSpec nOut).width (Fin.last L).castSucc = width (Fin.last L) :=
        toMLPSpec_width_castSucc net nOut (Fin.last L)
      (Matrix.of fun j k ↦ W_out (Fin.cast h2 k) (Fin.cast h1 j),
        fun j ↦ b_out (Fin.cast h1 j)))
    (fun l ↦
      let h1 : (net.toMLPSpec nOut).width l.castSucc.succ = width l.succ := by
        rw [← Fin.castSucc_succ, toMLPSpec_width_castSucc]
      let h2 : (net.toMLPSpec nOut).width l.castSucc.castSucc = width l.castSucc :=
        toMLPSpec_width_castSucc net nOut l.castSucc
      (Matrix.of fun j k ↦ net.weight l (Fin.cast h2 k) (Fin.cast h1 j),
        fun j ↦ net.bias l (Fin.cast h1 j)))

/-- Prefix equivalence between `FeedforwardNet.evalLayer` and
`TauCeti.Neuromanifold.MLPSpec.evalPrefix` on all hidden layers `0, …, L`. -/
theorem evalPrefix_toMLPSpec_castSucc {L nOut : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (W_out : Matrix (Fin (width (Fin.last L))) (Fin nOut) ℝ)
    (b_out : Fin nOut → ℝ) (x : Fin (width 0) → ℝ) (i : Fin (L + 1)) :
    (net.toMLPSpec nOut).evalPrefix (net.toMLPParameters W_out b_out)
        (fun k ↦ x (Fin.cast (net.toMLPSpec_width_castSucc nOut 0) k)) i.castSucc =
      fun j ↦ net.evalLayer x i (Fin.cast (net.toMLPSpec_width_castSucc nOut i) j) := by
  induction i using Fin.induction with
  | zero => exact (net.toMLPSpec nOut).evalPrefix_zero (net.toMLPParameters W_out b_out) _
  | succ l ih =>
    ext j
    change (net.toMLPSpec nOut).evalPrefix (net.toMLPParameters W_out b_out) _ l.castSucc.succ j =
      net.evalLayer x l.succ (Fin.cast _ j)
    rw [(net.toMLPSpec nOut).evalPrefix_succ, (net.toMLPSpec nOut).layerActivation_castSucc,
      toMLPSpec_activation, ih, evalLayer_succ]
    dsimp only
    congr 1
    simp only [toMLPParameters, Fin.lastCases_castSucc, Matrix.mulVec, dotProduct, Matrix.of_apply,
      layerAffine_apply]
    congr 1
    let e : Fin ((net.toMLPSpec nOut).width l.castSucc.castSucc) ≃ Fin (width l.castSucc) :=
      finCongr (net.toMLPSpec_width_castSucc nOut l.castSucc)
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Realization bridge to `TauCeti.Neuromanifold.MLPSpec`: a ReLU `FeedforwardNet` of depth `L`
followed by an affine output head `(W_out, b_out)` realizes the depth-`(L + 1)` `MLPSpec`
`net.toMLPSpec nOut` at `net.toMLPParameters W_out b_out`. -/
theorem realize_toMLPSpec {L nOut : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (W_out : Matrix (Fin (width (Fin.last L))) (Fin nOut) ℝ)
    (b_out : Fin nOut → ℝ) (x : Fin (width 0) → ℝ) :
    (net.toMLPSpec nOut).realize (net.toMLPParameters W_out b_out)
        (fun k ↦ x (Fin.cast (net.toMLPSpec_width_castSucc nOut 0) k)) =
      fun j ↦ (W_outᵀ *ᵥ net.eval x + b_out) (Fin.cast (net.toMLPSpec_width_last nOut) j) := by
  ext j
  rw [TauCeti.Neuromanifold.MLPSpec.realize_succ,
    net.evalPrefix_toMLPSpec_castSucc W_out b_out x (Fin.last L)]
  simp only [toMLPParameters, Fin.lastCases_last, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Matrix.transpose_apply, eval_def, evalOutAct_def, evalLayer_def]
  congr 1
  let e : Fin ((net.toMLPSpec nOut).width (Fin.last L).castSucc) ≃ Fin (width (Fin.last L)) :=
    finCongr (net.toMLPSpec_width_castSucc nOut (Fin.last L))
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

end MLPSpecBridge

end FeedforwardNet

/-! ### 2. General Embedded Surrogate Program and Regularity Assumption -/

section EmbeddedProgram

/-- Feasibility predicate for the embedded surrogate program
$\min_{x \in X} f(x, \mathrm{DNN}(x))$ subject to $c(x, \mathrm{DNN}(x)) \le 0$. -/
def IsEmbeddedFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (x : EuclideanSpace ℝ (Fin (width 0))) : Prop :=
  x ∈ X ∧ ∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0

/-- Definitional unfolding of `IsEmbeddedFeasible`. -/
lemma isEmbeddedFeasible_def {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    IsEmbeddedFeasible net c X x = (x ∈ X ∧ ∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0) := rfl

@[simp, grind =]
lemma isEmbeddedFeasible_iff {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    IsEmbeddedFeasible net c X x ↔ x ∈ X ∧ ∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0 := Iff.rfl

/-- Standing regularity and convexity assumption for surrogate optimization programs:
the objective $f$ and constraint map $c$ are twice continuously differentiable and convex in
$(x, y)$, and the domain $X$ is convex and compact. -/
def SatisfiesGeneralAssumption {n₀ nL m : ℕ}
    (f : EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin nL) → ℝ)
    (c : EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin nL) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n₀))) : Prop :=
  ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧
    ContDiff ℝ 2 c ∧ (∀ k : Fin m, ConvexOn ℝ Set.univ (fun p ↦ c p k)) ∧
    Convex ℝ X ∧ IsCompact X

/-- Definitional unfolding of `SatisfiesGeneralAssumption`. -/
lemma satisfiesGeneralAssumption_def {n₀ nL m : ℕ}
    (f : EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin nL) → ℝ)
    (c : EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin nL) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n₀))) :
    SatisfiesGeneralAssumption f c X =
      (ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧
        ContDiff ℝ 2 c ∧ (∀ k : Fin m, ConvexOn ℝ Set.univ (fun p ↦ c p k)) ∧
        Convex ℝ X ∧ IsCompact X) := rfl

@[simp, grind =]
lemma satisfiesGeneralAssumption_iff {n₀ nL m : ℕ}
    (f : EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin nL) → ℝ)
    (c : EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin nL) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n₀))) :
    SatisfiesGeneralAssumption f c X ↔
      ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧
        ContDiff ℝ 2 c ∧ (∀ k : Fin m, ConvexOn ℝ Set.univ (fun p ↦ c p k)) ∧
        Convex ℝ X ∧ IsCompact X := Iff.rfl

/-- Under `SatisfiesGeneralAssumption f c X`, the embedded feasible set
`{x | IsEmbeddedFeasible net c X x}` is compact. -/
theorem isCompact_embeddedFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    {f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ}
    {c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin (width 0)))}
    (hass : SatisfiesGeneralAssumption f c X) :
    IsCompact {x | IsEmbeddedFeasible net c X x} := by
  have hc_cont : Continuous c := hass.2.2.1.continuous
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin (width 0)) |
      ∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0} := by
    have hset : {x : EuclideanSpace ℝ (Fin (width 0)) |
        ∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0} =
        ⋂ k : Fin m, {x | c (x, net.evalEuclidean x) k ≤ 0} := by ext x; simp
    rw [hset]
    refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
    exact ((PiLp.continuous_apply 2 _ k).comp
      (hc_cont.comp (continuous_id.prodMk net.continuous_evalEuclidean)))
  have heq : {x | IsEmbeddedFeasible net c X x} =
      X ∩ {x | ∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0} := rfl
  rw [heq]
  exact hass.2.2.2.2.2.inter_right hclosed

/-- Global minimizer attainment for the embedded ReLU surrogate optimization problem: if
`SatisfiesGeneralAssumption f c X` holds and the embedded feasible set is nonempty, then
`x ↦ f (x, net.evalEuclidean x)` attains its global minimum on
`{x | IsEmbeddedFeasible net c X x}`. -/
theorem exists_isMinOn_embeddedFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    {f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ}
    {c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin (width 0)))}
    (hass : SatisfiesGeneralAssumption f c X)
    (hne : {x | IsEmbeddedFeasible net c X x}.Nonempty) :
    ∃ x₀ ∈ {x | IsEmbeddedFeasible net c X x},
      IsMinOn (fun x ↦ f (x, net.evalEuclidean x)) {x | IsEmbeddedFeasible net c X x} x₀ := by
  have hcomp := isCompact_embeddedFeasible net hass
  have hf_cont : Continuous (fun x ↦ f (x, net.evalEuclidean x)) :=
    hass.1.continuous.comp (continuous_id.prodMk net.continuous_evalEuclidean)
  exact hcomp.exists_isMinOn hne hf_cont.continuousOn

end EmbeddedProgram

end Papers.arxiv_2111_10489
