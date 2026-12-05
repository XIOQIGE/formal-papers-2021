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

public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import Papers.arxiv_2111_10489.FeedforwardNet
public import Papers.arxiv_2111_10489.HyperplaneSignRegions

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull

/-!
# Clarke Generalized Jacobians: Neuron Partition, Regions, and General Position

This module formalizes the neuron-partition, affine-scaling, and hyperplane-arrangement
foundations from Section 3.2 of Dominic Yang, Prasanna Balaprakash, and Sven Leyffer,
*Modeling Design and Control Problems Involving Neural Network Surrogates* (`arXiv:2111.10489v1`),
covering the active/zero/inactive neuron partition, scaled affine forms and Jacobians, polyhedral
activation regions, `prop:general-position`, and `prop:regions`.

## Main declarations

* `Papers.arxiv_2111_10489.activeNeurons`, `Papers.arxiv_2111_10489.zeroNeurons`,
  `Papers.arxiv_2111_10489.inactiveNeurons`,
  `Papers.arxiv_2111_10489.activeNeurons_union_zeroNeurons_union_inactiveNeurons`.
* `Papers.arxiv_2111_10489.patternMask`, `Papers.arxiv_2111_10489.scaledWeight`,
  `Papers.arxiv_2111_10489.scaledBias`, `Papers.arxiv_2111_10489.scaledAffine`,
  `Papers.arxiv_2111_10489.scaledPrefix`, `Papers.arxiv_2111_10489.scaledEval`,
  `Papers.arxiv_2111_10489.patternPrefix`, `Papers.arxiv_2111_10489.patternPreAct`,
  `Papers.arxiv_2111_10489.patternEval`, `Papers.arxiv_2111_10489.patternEvalEuclidean`,
  `Papers.arxiv_2111_10489.eval_eq_patternEval_active`,
  `Papers.arxiv_2111_10489.scaledJacobianPrefix`, `Papers.arxiv_2111_10489.scaledJacobian`,
  `Papers.arxiv_2111_10489.scaledJacobianCLM`,
  `Papers.arxiv_2111_10489.hasFDerivAt_scaledEvalEuclidean`.
* `Papers.arxiv_2111_10489.activationRegion`, `Papers.arxiv_2111_10489.closedPolyRegion`,
  `Papers.arxiv_2111_10489.isOpen_activationRegion`,
  `Papers.arxiv_2111_10489.isClosed_closedPolyRegion`,
  `Papers.arxiv_2111_10489.convex_closedPolyRegion`,
  `Papers.arxiv_2111_10489.evalEuclidean_eq_patternEval_of_mem_closedPolyRegion`,
  `Papers.arxiv_2111_10489.hasFDerivAt_evalEuclidean_of_mem_activationRegion`,
  `Papers.arxiv_2111_10489.fderiv_evalEuclidean_of_mem_activationRegion`.
* `Papers.arxiv_2111_10489.patternPreActAffine`,
  `Papers.arxiv_2111_10489.IsZeroNeuronHyperplanesGeneralPosition`,
  `Papers.arxiv_2111_10489.mem_hyperplaneSet_patternPreActAffine_of_mem_zeroNeurons`,
  `Papers.arxiv_2111_10489.isInGeneralPosition_pattern_of_active`,
  `Papers.arxiv_2111_10489.nonempty_ball_inter_activationRegion_of_isInGeneralPosition`,
  `Papers.arxiv_2111_10489.nonempty_activationRegion_of_isInGeneralPosition`.

## Source correspondence

* Section 3.2 (`embedded.tex`, lines 103–130), activation patterns, regions, scaled affine forms,
  and Jacobians: `activeNeurons`, `zeroNeurons`, `inactiveNeurons`, `patternMask`,
  `scaledPrefix`, `patternEval`, `scaledJacobian`, `activationRegion`,
  `eval_eq_patternEval_active`, `hasFDerivAt_evalEuclidean_of_mem_activationRegion`.
* Section 3.2 (`embedded.tex`, lines 195–213), ``,
  ``: `IsZeroNeuronHyperplanesGeneralPosition`,
  `isInGeneralPosition_pattern_of_active`, `nonempty_activationRegion_of_isInGeneralPosition`.

## Formalization notes

None (see `Papers/arxiv_2111_10489/README.md#formalization-notes` for downstream
`` and stationarity results).
-/

public section

namespace Papers.arxiv_2111_10489

open Matrix Filter Set VariationalAnalysis
open scoped Topology NNReal InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Neuron Partition -/

section NeuronPartition

variable {L : ℕ} {width : Fin (L + 1) → ℕ}

/-- Strictly active neuron index set $I^+(x)$ where the ReLU pre-activation is strictly positive.
-/
@[expose] def activeNeurons (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    Set ((l : Fin L) × Fin (width l.succ)) :=
  {p | 0 < net.preAct x p.1 p.2}

/-- Definitional unfolding of `activeNeurons`. -/
lemma activeNeurons_def (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    activeNeurons net x = {p | 0 < net.preAct x p.1 p.2} := by rfl

@[simp, grind =]
lemma mem_activeNeurons_iff {net : FeedforwardNet L width} {x : Fin (width 0) → ℝ}
    {p : (l : Fin L) × Fin (width l.succ)} :
    p ∈ activeNeurons net x ↔ 0 < net.preAct x p.1 p.2 := by exact Iff.rfl

/-- Boundary (nonstrictly inactive) neuron index set $I^0(x)$ where the pre-activation vanishes. -/
@[expose] def zeroNeurons (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    Set ((l : Fin L) × Fin (width l.succ)) :=
  {p | net.preAct x p.1 p.2 = 0}

/-- Definitional unfolding of `zeroNeurons`. -/
lemma zeroNeurons_def (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    zeroNeurons net x = {p | net.preAct x p.1 p.2 = 0} := by rfl

@[simp, grind =]
lemma mem_zeroNeurons_iff {net : FeedforwardNet L width} {x : Fin (width 0) → ℝ}
    {p : (l : Fin L) × Fin (width l.succ)} :
    p ∈ zeroNeurons net x ↔ net.preAct x p.1 p.2 = 0 := by exact Iff.rfl

/-- Strictly inactive neuron index set $I^-(x)$ where the ReLU pre-activation is negative. -/
@[expose] def inactiveNeurons (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    Set ((l : Fin L) × Fin (width l.succ)) :=
  {p | net.preAct x p.1 p.2 < 0}

/-- Definitional unfolding of `inactiveNeurons`. -/
lemma inactiveNeurons_def (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    inactiveNeurons net x = {p | net.preAct x p.1 p.2 < 0} := by rfl

@[simp, grind =]
lemma mem_inactiveNeurons_iff {net : FeedforwardNet L width} {x : Fin (width 0) → ℝ}
    {p : (l : Fin L) × Fin (width l.succ)} :
    p ∈ inactiveNeurons net x ↔ net.preAct x p.1 p.2 < 0 := by exact Iff.rfl

/-- `activeNeurons net x` and `zeroNeurons net x` are disjoint. -/
theorem disjoint_activeNeurons_zeroNeurons (net : FeedforwardNet L width)
    (x : Fin (width 0) → ℝ) : Disjoint (activeNeurons net x) (zeroNeurons net x) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.ne' h2

/-- `activeNeurons net x` and `inactiveNeurons net x` are disjoint. -/
theorem disjoint_activeNeurons_inactiveNeurons (net : FeedforwardNet L width)
    (x : Fin (width 0) → ℝ) : Disjoint (activeNeurons net x) (inactiveNeurons net x) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    ((mem_inactiveNeurons_iff.mp h2).trans (mem_activeNeurons_iff.mp h1)).false

/-- `zeroNeurons net x` and `inactiveNeurons net x` are disjoint. -/
theorem disjoint_zeroNeurons_inactiveNeurons (net : FeedforwardNet L width)
    (x : Fin (width 0) → ℝ) : Disjoint (zeroNeurons net x) (inactiveNeurons net x) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.ne h1

/-- Every neuron index lies in `I^+(x) ∪ I^0(x) ∪ I^-(x)`. -/
theorem activeNeurons_union_zeroNeurons_union_inactiveNeurons (net : FeedforwardNet L width)
    (x : Fin (width 0) → ℝ) :
    activeNeurons net x ∪ zeroNeurons net x ∪ inactiveNeurons net x = Set.univ := by
  ext p
  simp only [Set.mem_union, mem_activeNeurons_iff, mem_zeroNeurons_iff, mem_inactiveNeurons_iff,
    Set.mem_univ, iff_true]
  rcases lt_trichotomy (net.preAct x p.1 p.2) 0 with h | h | h
  · exact Or.inr h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)

end NeuronPartition

/-! ### 2. Scaled Affine Forms and Jacobians -/

section ScaledForms

variable {L : ℕ} {width : Fin (L + 1) → ℕ}

/-- Binary mask $\kappa_N$ equal to `1` on `N` and `0` outside `N`. -/
@[expose] noncomputable def patternMask (N : Set ((l : Fin L) × Fin (width l.succ))) :
    (l : Fin L) → Fin (width l.succ) → ℝ :=
  fun l i ↦ Set.indicator N (fun _ ↦ (1 : ℝ)) ⟨l, i⟩

/-- Definitional unfolding of `patternMask`. -/
lemma patternMask_def (N : Set ((l : Fin L) × Fin (width l.succ))) :
    patternMask N = fun l i ↦ Set.indicator N (fun _ ↦ (1 : ℝ)) ⟨l, i⟩ := by rfl

@[simp, grind =]
lemma patternMask_apply_of_mem {N : Set ((l : Fin L) × Fin (width l.succ))} {l : Fin L}
    {i : Fin (width l.succ)} (h : ⟨l, i⟩ ∈ N) : patternMask N l i = 1 :=
  Set.indicator_of_mem h _

@[simp, grind =]
lemma patternMask_apply_of_notMem {N : Set ((l : Fin L) × Fin (width l.succ))} {l : Fin L}
    {i : Fin (width l.succ)} (h : ⟨l, i⟩ ∉ N) : patternMask N l i = 0 :=
  Set.indicator_of_notMem h _

/-- Scaled weight matrix $\hat{W}^\ell = W^\ell \mathrm{diag}(\kappa^\ell)$. -/
@[expose] def scaledWeight (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (l : Fin L) :
    Matrix (Fin (width l.castSucc)) (Fin (width l.succ)) ℝ :=
  net.weight l * Matrix.diagonal (κ l)

/-- Definitional unfolding of `scaledWeight`. -/
lemma scaledWeight_def (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (l : Fin L) :
    scaledWeight net κ l = net.weight l * Matrix.diagonal (κ l) := by rfl

@[simp, grind =]
lemma scaledWeight_apply (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (l : Fin L)
    (k : Fin (width l.castSucc)) (j : Fin (width l.succ)) :
    scaledWeight net κ l k j = net.weight l k j * κ l j := by
  simp [scaledWeight]

/-- Scaled bias vector $\hat{b}^\ell_i = \kappa^\ell_i b^\ell_i$. -/
@[expose] def scaledBias (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (l : Fin L) : Fin (width l.succ) → ℝ :=
  fun i ↦ κ l i * net.bias l i

/-- Definitional unfolding of `scaledBias`. -/
lemma scaledBias_def (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (l : Fin L) :
    scaledBias net κ l = fun i ↦ κ l i * net.bias l i := by rfl

@[simp, grind =]
lemma scaledBias_apply (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (l : Fin L) (i : Fin (width l.succ)) :
    scaledBias net κ l i = κ l i * net.bias l i := by rfl

/-- Scaled affine layer map $\hat{A}^\ell_\kappa(z) = (\hat{W}^\ell)^\top z + \hat{b}^\ell$. -/
@[expose] def scaledAffine (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (l : Fin L)
    (z : Fin (width l.castSucc) → ℝ) : Fin (width l.succ) → ℝ :=
  (scaledWeight net κ l)ᵀ *ᵥ z + scaledBias net κ l

/-- Definitional unfolding of `scaledAffine`. -/
lemma scaledAffine_def (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (l : Fin L)
    (z : Fin (width l.castSucc) → ℝ) :
    scaledAffine net κ l z = (scaledWeight net κ l)ᵀ *ᵥ z + scaledBias net κ l := by rfl

@[simp, grind =]
lemma scaledAffine_apply (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (l : Fin L)
    (z : Fin (width l.castSucc) → ℝ) (i : Fin (width l.succ)) :
    scaledAffine net κ l z i = κ l i * net.layerAffine l z i := by
  simp only [scaledAffine, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    scaledWeight_apply, scaledBias_apply, FeedforwardNet.layerAffine_apply]
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Layerwise prefix composition of scaled affine layers
$\hat{A}^i_\kappa \cdots \hat{A}^1_\kappa x$. -/
@[expose] def scaledPrefix (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (x : Fin (width 0) → ℝ) :
    (i : Fin (L + 1)) → Fin (width i) → ℝ :=
  Fin.induction x fun l prev ↦ scaledAffine net κ l prev

/-- Definitional unfolding of `scaledPrefix`. -/
lemma scaledPrefix_def (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (x : Fin (width 0) → ℝ) :
    scaledPrefix net κ x = Fin.induction x fun l prev ↦ scaledAffine net κ l prev := by rfl

@[simp, grind =]
lemma scaledPrefix_zero (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (x : Fin (width 0) → ℝ) :
    scaledPrefix net κ x 0 = x := Fin.induction_zero ..

@[simp, grind =]
lemma scaledPrefix_succ (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (x : Fin (width 0) → ℝ) (l : Fin L) :
    scaledPrefix net κ x l.succ = scaledAffine net κ l (scaledPrefix net κ x l.castSucc) :=
  Fin.induction_succ ..

/-- Output of the scaled affine network
$F_\kappa(x) = \hat{A}^L_\kappa \cdots \hat{A}^1_\kappa x$. -/
@[expose] def scaledEval (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (x : Fin (width 0) → ℝ) :
    Fin (width (Fin.last L)) → ℝ :=
  scaledPrefix net κ x (Fin.last L)

/-- Definitional unfolding of `scaledEval`. -/
lemma scaledEval_def (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (x : Fin (width 0) → ℝ) :
    scaledEval net κ x = scaledPrefix net κ x (Fin.last L) := by rfl

/-- Layerwise prefix evaluation $F_{N,i}(x)$ associated with activation pattern `N`. -/
@[expose] noncomputable def patternPrefix (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) (x : Fin (width 0) → ℝ) :
    (i : Fin (L + 1)) → Fin (width i) → ℝ :=
  scaledPrefix net (patternMask N) x

/-- Definitional unfolding of `patternPrefix`. -/
lemma patternPrefix_def (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) (x : Fin (width 0) → ℝ) :
    patternPrefix net N x = scaledPrefix net (patternMask N) x := by rfl

@[simp, grind =]
lemma patternPrefix_zero (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) (x : Fin (width 0) → ℝ) :
    patternPrefix net N x 0 = x := scaledPrefix_zero ..

@[simp, grind =]
lemma patternPrefix_succ (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) (x : Fin (width 0) → ℝ) (l : Fin L) :
    patternPrefix net N x l.succ =
      scaledAffine net (patternMask N) l (patternPrefix net N x l.castSucc) :=
  scaledPrefix_succ ..

/-- Pattern pre-activation $A^\ell \hat{A}^{\ell-1}_N \cdots \hat{A}^1_N x$ at layer `l`. -/
@[expose] noncomputable def patternPreAct (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) (x : Fin (width 0) → ℝ) (l : Fin L) :
    Fin (width l.succ) → ℝ :=
  net.layerAffine l (patternPrefix net N x l.castSucc)

/-- Definitional unfolding of `patternPreAct`. -/
lemma patternPreAct_def (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) (x : Fin (width 0) → ℝ) (l : Fin L) :
    patternPreAct net N x l = net.layerAffine l (patternPrefix net N x l.castSucc) := by rfl

@[simp, grind =]
lemma patternPreAct_apply (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) (x : Fin (width 0) → ℝ) (l : Fin L)
    (i : Fin (width l.succ)) :
    patternPreAct net N x l i =
      (fun k ↦ net.weight l k i) ⬝ᵥ patternPrefix net N x l.castSucc + net.bias l i := by rfl

/-- Affine network evaluation $F_N(x)$ associated with activation pattern `N`. -/
noncomputable def patternEval (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) (x : Fin (width 0) → ℝ) :
    Fin (width (Fin.last L)) → ℝ :=
  scaledEval net (patternMask N) x

/-- Definitional unfolding of `patternEval`. -/
lemma patternEval_def (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) (x : Fin (width 0) → ℝ) :
    patternEval net N x = scaledEval net (patternMask N) x := by rfl

/-- Euclidean-space wrapper for `patternEval net N`. -/
noncomputable def patternEvalEuclidean (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ)))
    (x : EuclideanSpace ℝ (Fin (width 0))) : EuclideanSpace ℝ (Fin (width (Fin.last L))) :=
  WithLp.toLp 2 (patternEval net N x.ofLp)

/-- Definitional unfolding of `patternEvalEuclidean`. -/
lemma patternEvalEuclidean_def (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ)))
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    patternEvalEuclidean net N x = WithLp.toLp 2 (patternEval net N x.ofLp) := by rfl

@[simp, grind =]
lemma patternEvalEuclidean_apply (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ)))
    (x : EuclideanSpace ℝ (Fin (width 0))) (j : Fin (width (Fin.last L))) :
    patternEvalEuclidean net N x j = patternEval net N x.ofLp j := by rfl

/-- If `I^+(x) ⊆ N ⊆ I^+(x) ∪ I^0(x)`, then the ReLU layer trajectory agrees with
`patternPrefix net N x` at every layer. -/
theorem evalLayer_eq_patternPrefix_of_subset (net : FeedforwardNet L width)
    {x : Fin (width 0) → ℝ} {N : Set ((l : Fin L) × Fin (width l.succ))}
    (hsub : activeNeurons net x ⊆ N)
    (hsup : N ⊆ activeNeurons net x ∪ zeroNeurons net x) (i : Fin (L + 1)) :
    net.evalLayer x i = patternPrefix net N x i := by
  induction i using Fin.induction with
  | zero => simp
  | succ l ih =>
    ext j
    rw [FeedforwardNet.evalLayer_succ_eq_relu_preAct, patternPrefix_succ, scaledAffine_apply]
    have hpre : net.preAct x l j = patternPreAct net N x l j := by
      rw [FeedforwardNet.preAct_def, patternPreAct_def, ih]
    by_cases hj : ⟨l, j⟩ ∈ N
    · have hnonneg : 0 ≤ net.preAct x l j := by
        rcases hsup hj with ha | hz
        · exact (mem_activeNeurons_iff.mp ha).le
        · exact (mem_zeroNeurons_iff.mp hz).symm.le
      rw [patternMask_apply_of_mem hj, one_mul, Real.relu_of_nonneg hnonneg,
        hpre, patternPreAct_def]
    · have hnonpos : net.preAct x l j ≤ 0 := by
        by_contra hlt
        exact hj (hsub (mem_activeNeurons_iff.mpr (lt_of_not_ge hlt)))
      rw [patternMask_apply_of_notMem hj, zero_mul, Real.relu_of_nonpos hnonpos]

/-- For any pattern `I^+(x) ⊆ N ⊆ I^+(x) ∪ I^0(x)`, the pattern pre-activations at `x` agree
with `net.preAct x`. -/
theorem patternPreAct_eq_preAct_of_subset (net : FeedforwardNet L width)
    {x : Fin (width 0) → ℝ} {N : Set ((l : Fin L) × Fin (width l.succ))}
    (hsub : activeNeurons net x ⊆ N)
    (hsup : N ⊆ activeNeurons net x ∪ zeroNeurons net x) (l : Fin L) :
    patternPreAct net N x l = net.preAct x l := by
  rw [patternPreAct_def, FeedforwardNet.preAct_def,
    ← evalLayer_eq_patternPrefix_of_subset net hsub hsup l.castSucc]

/-- At any input `x`, the ReLU layer trajectory agrees with `patternPrefix net (I^+(x)) x`. -/
theorem evalLayer_eq_patternPrefix_active (net : FeedforwardNet L width)
    (x : Fin (width 0) → ℝ) (i : Fin (L + 1)) :
    net.evalLayer x i = patternPrefix net (activeNeurons net x) x i :=
  evalLayer_eq_patternPrefix_of_subset net Subset.rfl Set.subset_union_left i

/-- The network output `net.eval x` equals the pattern-masked evaluation `patternEval net
(activeNeurons net x) x`. -/
theorem eval_eq_patternEval_active (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    net.eval x = patternEval net (activeNeurons net x) x := by
  rw [FeedforwardNet.eval_eq_evalLayer_last, patternEval_def, scaledEval_def, ← patternPrefix_def]
  exact evalLayer_eq_patternPrefix_active net x (Fin.last L)

/-- Prefix Jacobian matrix product $\hat{W}^1 \cdots \hat{W}^i$ along layers `0, …, i - 1`. -/
@[expose] def scaledJacobianPrefix (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) :
    (i : Fin (L + 1)) → Matrix (Fin (width 0)) (Fin (width i)) ℝ :=
  Fin.induction 1 fun _ prev ↦ prev * scaledWeight net κ _

/-- Definitional unfolding of `scaledJacobianPrefix`. -/
lemma scaledJacobianPrefix_def (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) :
    scaledJacobianPrefix net κ =
      Fin.induction 1 fun _ prev ↦ prev * scaledWeight net κ _ := by rfl

@[simp, grind =]
lemma scaledJacobianPrefix_zero (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) :
    scaledJacobianPrefix net κ 0 = 1 := Fin.induction_zero ..

@[simp, grind =]
lemma scaledJacobianPrefix_succ (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (l : Fin L) :
    scaledJacobianPrefix net κ l.succ =
      scaledJacobianPrefix net κ l.castSucc * scaledWeight net κ l :=
  Fin.induction_succ ..

/-- Transpose-convention scaled Jacobian $J_{F_\kappa} = W^1\mathrm{diag}(\kappa^1)\cdots
W^L\mathrm{diag}(\kappa^L)$. -/
@[expose] def scaledJacobian (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) :
    Matrix (Fin (width 0)) (Fin (width (Fin.last L))) ℝ :=
  scaledJacobianPrefix net κ (Fin.last L)

/-- Definitional unfolding of `scaledJacobian`. -/
lemma scaledJacobian_def (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) :
    scaledJacobian net κ = scaledJacobianPrefix net κ (Fin.last L) := by rfl

/-- Continuous linear map corresponding to `(scaledJacobian net κ)ᵀ`. -/
@[expose] noncomputable def scaledJacobianCLM (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) :
    EuclideanSpace ℝ (Fin (width 0)) →L[ℝ] EuclideanSpace ℝ (Fin (width (Fin.last L))) :=
  (euclideanCLMToMatrix (width 0) (width (Fin.last L))).symm (scaledJacobian net κ)ᵀ

/-- Definitional unfolding of `scaledJacobianCLM`. -/
lemma scaledJacobianCLM_def (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) :
    scaledJacobianCLM net κ =
      (euclideanCLMToMatrix (width 0) (width (Fin.last L))).symm (scaledJacobian net κ)ᵀ := by rfl

@[simp, grind =]
lemma euclideanCLMToMatrix_scaledJacobianCLM (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) :
    euclideanCLMToMatrix (width 0) (width (Fin.last L)) (scaledJacobianCLM net κ) =
      (scaledJacobian net κ)ᵀ :=
  (euclideanCLMToMatrix (width 0) (width (Fin.last L))).apply_symm_apply _

@[simp, grind =]
lemma ofLp_scaledJacobianCLM_apply (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ)
    (v : EuclideanSpace ℝ (Fin (width 0))) :
    (scaledJacobianCLM net κ v).ofLp = (scaledJacobian net κ)ᵀ *ᵥ v.ofLp :=
  ofLp_euclideanCLMToMatrix_symm_apply _ _

/-- Exact affine decomposition of `scaledPrefix net κ z i`. -/
theorem scaledPrefix_eq_transpose_mulVec_add (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (z : Fin (width 0) → ℝ) (i : Fin (L + 1)) :
    scaledPrefix net κ z i = (scaledJacobianPrefix net κ i)ᵀ *ᵥ z + scaledPrefix net κ 0 i := by
  induction i using Fin.induction with
  | zero => simp
  | succ l ih =>
    simp only [scaledPrefix_succ, scaledAffine_def, scaledJacobianPrefix_succ,
      Matrix.transpose_mul]
    rw [ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- Exact affine decomposition of `scaledEval net κ z`. -/
theorem scaledEval_eq_transpose_mulVec_add (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (z : Fin (width 0) → ℝ) :
    scaledEval net κ z = (scaledJacobian net κ)ᵀ *ᵥ z + scaledEval net κ 0 :=
  scaledPrefix_eq_transpose_mulVec_add net κ z (Fin.last L)

/-- Every scaled affine network `z ↦ WithLp.toLp 2 (scaledEval net κ z.ofLp)` is everywhere
Fréchet differentiable with derivative `scaledJacobianCLM net κ`. -/
theorem hasFDerivAt_scaledEvalEuclidean (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ)
    (z : EuclideanSpace ℝ (Fin (width 0))) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (width 0)) ↦
        WithLp.toLp 2 (scaledEval net κ w.ofLp))
      (scaledJacobianCLM net κ) z := by
  have heq : (fun w : EuclideanSpace ℝ (Fin (width 0)) ↦
      WithLp.toLp 2 (scaledEval net κ w.ofLp)) =
      fun w ↦ scaledJacobianCLM net κ w + WithLp.toLp 2 (scaledEval net κ 0) := by
    ext w j
    change scaledEval net κ w.ofLp j =
      (scaledJacobianCLM net κ w).ofLp j + scaledEval net κ 0 j
    rw [ofLp_scaledJacobianCLM_apply, scaledEval_eq_transpose_mulVec_add, Pi.add_apply]
  rw [heq]
  exact (scaledJacobianCLM net κ).hasFDerivAt.add_const _

end ScaledForms

/-! ### 3. Activation Regions and Polyhedral Cover -/

section Regions

variable {L : ℕ} {width : Fin (L + 1) → ℕ}

/-- Affine normal-rhs pair `(a, b)` for `patternPreAct net N z.ofLp l i = ⟪a, z⟫ - b`. -/
noncomputable def patternPreActAffine (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) (l : Fin L) (i : Fin (width l.succ)) :
    EuclideanSpace ℝ (Fin (width 0)) × ℝ :=
  (WithLp.toLp 2 (scaledJacobianPrefix net (patternMask N) l.castSucc *ᵥ
    fun k ↦ net.weight l k i), -patternPreAct net N 0 l i)

/-- Definitional unfolding of `patternPreActAffine`. -/
lemma patternPreActAffine_def (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) (l : Fin L) (i : Fin (width l.succ)) :
    patternPreActAffine net N l i =
      (WithLp.toLp 2 (scaledJacobianPrefix net (patternMask N) l.castSucc *ᵥ
        fun k ↦ net.weight l k i), -patternPreAct net N 0 l i) := by rfl

/-- Exact affine evaluation `patternPreAct net N z.ofLp l i = ⟪a, z⟫ - b`. -/
theorem patternPreAct_eq_inner_sub (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) (z : EuclideanSpace ℝ (Fin (width 0)))
    (l : Fin L) (i : Fin (width l.succ)) :
    patternPreAct net N z.ofLp l i =
      inner ℝ (patternPreActAffine net N l i).1 z - (patternPreActAffine net N l i).2 := by
  rw [patternPreActAffine_def]
  dsimp only
  rw [sub_neg_eq_add, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change patternPreAct net N z.ofLp l i =
    z.ofLp ⬝ᵥ (scaledJacobianPrefix net (patternMask N) l.castSucc *ᵥ
      fun k ↦ net.weight l k i) + patternPreAct net N 0 l i
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm _ (fun k ↦ net.weight l k i),
    patternPreAct_apply, patternPrefix_def, scaledPrefix_eq_transpose_mulVec_add,
    dotProduct_add, add_assoc]
  simp only [patternPreAct_apply, patternPrefix_def]

/-- Continuity of the pattern pre-activation function `z ↦ patternPreAct net N z.ofLp l i` on
`EuclideanSpace ℝ (Fin (width 0))`. -/
@[fun_prop]
lemma continuous_patternPreAct_euclidean (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) (l : Fin L) (i : Fin (width l.succ)) :
    Continuous (fun z : EuclideanSpace ℝ (Fin (width 0)) ↦ patternPreAct net N z.ofLp l i) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin (width 0)) ↦ patternPreAct net N z.ofLp l i) =
      fun z ↦ inner ℝ (patternPreActAffine net N l i).1 z - (patternPreActAffine net N l i).2 :=
    funext fun z ↦ patternPreAct_eq_inner_sub net N z l i
  rw [heq]
  exact (continuous_const.inner continuous_id).sub continuous_const

/-- Open activation region $R(N)$ where neurons in `N` have strictly positive pattern
pre-activation and all other neurons have strictly negative pattern pre-activation. -/
@[expose] def activationRegion (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) : Set (EuclideanSpace ℝ (Fin (width 0))) :=
  {z | (∀ l i, ⟨l, i⟩ ∈ N → 0 < patternPreAct net N z.ofLp l i) ∧
    (∀ l i, ⟨l, i⟩ ∉ N → patternPreAct net N z.ofLp l i < 0)}

/-- Definitional unfolding of `activationRegion`. -/
lemma activationRegion_def (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) :
    activationRegion net N =
      {z | (∀ l i, ⟨l, i⟩ ∈ N → 0 < patternPreAct net N z.ofLp l i) ∧
        (∀ l i, ⟨l, i⟩ ∉ N → patternPreAct net N z.ofLp l i < 0)} := by rfl

@[grind =]
lemma mem_activationRegion_iff {net : FeedforwardNet L width}
    {N : Set ((l : Fin L) × Fin (width l.succ))}
    {z : EuclideanSpace ℝ (Fin (width 0))} :
    z ∈ activationRegion net N ↔
      (∀ l i, ⟨l, i⟩ ∈ N → 0 < patternPreAct net N z.ofLp l i) ∧
        (∀ l i, ⟨l, i⟩ ∉ N → patternPreAct net N z.ofLp l i < 0) := by exact Iff.rfl

/-- Closed polyhedral region $C(N)$ defined by non-strict inequalities on `patternPreAct`. -/
@[expose] def closedPolyRegion (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) : Set (EuclideanSpace ℝ (Fin (width 0))) :=
  {z | (∀ l i, ⟨l, i⟩ ∈ N → 0 ≤ patternPreAct net N z.ofLp l i) ∧
    (∀ l i, ⟨l, i⟩ ∉ N → patternPreAct net N z.ofLp l i ≤ 0)}

/-- Definitional unfolding of `closedPolyRegion`. -/
lemma closedPolyRegion_def (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) :
    closedPolyRegion net N =
      {z | (∀ l i, ⟨l, i⟩ ∈ N → 0 ≤ patternPreAct net N z.ofLp l i) ∧
        (∀ l i, ⟨l, i⟩ ∉ N → patternPreAct net N z.ofLp l i ≤ 0)} := by rfl

@[grind =]
lemma mem_closedPolyRegion_iff {net : FeedforwardNet L width}
    {N : Set ((l : Fin L) × Fin (width l.succ))}
    {z : EuclideanSpace ℝ (Fin (width 0))} :
    z ∈ closedPolyRegion net N ↔
      (∀ l i, ⟨l, i⟩ ∈ N → 0 ≤ patternPreAct net N z.ofLp l i) ∧
        (∀ l i, ⟨l, i⟩ ∉ N → patternPreAct net N z.ofLp l i ≤ 0) := by exact Iff.rfl

/-- `activationRegion net N ⊆ closedPolyRegion net N`. -/
theorem activationRegion_subset_closedPolyRegion (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) :
    activationRegion net N ⊆ closedPolyRegion net N := fun _ hz ↦
  ⟨fun l i h ↦ (hz.1 l i h).le, fun l i h ↦ (hz.2 l i h).le⟩

/-- Every activation region $R(N)$ is open. -/
theorem isOpen_activationRegion (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) : IsOpen (activationRegion net N) := by
  classical
  have heq : activationRegion net N =
      ⋂ p : (l : Fin L) × Fin (width l.succ),
        if p ∈ N then {z | 0 < patternPreAct net N z.ofLp p.1 p.2}
        else {z | patternPreAct net N z.ofLp p.1 p.2 < 0} := by
    ext z
    simp only [mem_activationRegion_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩ ⟨l, i⟩
      by_cases h : ⟨l, i⟩ ∈ N
      · simpa [h] using h1 l i h
      · simpa [h] using h2 l i h
    · intro hz
      refine ⟨fun l i h ↦ ?_, fun l i h ↦ ?_⟩
      · simpa [h] using hz ⟨l, i⟩
      · simpa [h] using hz ⟨l, i⟩
  rw [heq]
  refine isOpen_iInter_of_finite fun p ↦ ?_
  by_cases hp : p ∈ N
  · simp only [hp, ↓reduceIte]
    exact isOpen_lt continuous_const (continuous_patternPreAct_euclidean net N p.1 p.2)
  · simp only [hp, ↓reduceIte]
    exact isOpen_lt (continuous_patternPreAct_euclidean net N p.1 p.2) continuous_const

/-- Every closed polyhedral region $C(N)$ is closed. -/
theorem isClosed_closedPolyRegion (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) : IsClosed (closedPolyRegion net N) := by
  classical
  have heq : closedPolyRegion net N =
      ⋂ p : (l : Fin L) × Fin (width l.succ),
        if p ∈ N then {z | 0 ≤ patternPreAct net N z.ofLp p.1 p.2}
        else {z | patternPreAct net N z.ofLp p.1 p.2 ≤ 0} := by
    ext z
    simp only [mem_closedPolyRegion_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩ ⟨l, i⟩
      by_cases h : ⟨l, i⟩ ∈ N
      · simpa [h] using h1 l i h
      · simpa [h] using h2 l i h
    · intro hz
      refine ⟨fun l i h ↦ ?_, fun l i h ↦ ?_⟩
      · simpa [h] using hz ⟨l, i⟩
      · simpa [h] using hz ⟨l, i⟩
  rw [heq]
  refine isClosed_iInter fun p ↦ ?_
  by_cases hp : p ∈ N
  · simp only [hp, ↓reduceIte]
    exact isClosed_le continuous_const (continuous_patternPreAct_euclidean net N p.1 p.2)
  · simp only [hp, ↓reduceIte]
    exact isClosed_le (continuous_patternPreAct_euclidean net N p.1 p.2) continuous_const

/-- Every closed polyhedral region $C(N)$ is convex. -/
theorem convex_closedPolyRegion (net : FeedforwardNet L width)
    (N : Set ((l : Fin L) × Fin (width l.succ))) : Convex ℝ (closedPolyRegion net N) := by
  have heq : closedPolyRegion net N =
      (⋂ l : Fin L, ⋂ i : Fin (width l.succ), ⋂ (_ : ⟨l, i⟩ ∈ N),
        {z | (patternPreActAffine net N l i).2 ≤ inner ℝ (patternPreActAffine net N l i).1 z}) ∩
      (⋂ l : Fin L, ⋂ i : Fin (width l.succ), ⋂ (_ : ⟨l, i⟩ ∉ N),
        {z | inner ℝ (patternPreActAffine net N l i).1 z ≤ (patternPreActAffine net N l i).2}) := by
    ext z
    simp only [mem_closedPolyRegion_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, patternPreAct_eq_inner_sub, sub_nonneg, sub_nonpos]
  rw [heq]
  refine Convex.inter ?_ ?_
  · refine convex_iInter fun l ↦ convex_iInter fun i ↦ convex_iInter fun _ ↦ ?_
    exact convex_halfSpace_ge
      ⟨fun u v ↦ inner_add_right _ u v, fun c u ↦ inner_smul_right _ u c⟩ _
  · refine convex_iInter fun l ↦ convex_iInter fun i ↦ convex_iInter fun _ ↦ ?_
    exact convex_halfSpace_le
      ⟨fun u v ↦ inner_add_right _ u v, fun c u ↦ inner_smul_right _ u c⟩ _

/-- On any closed polyhedral region $C(N)$, `net.evalEuclidean` coincides with
`patternEvalEuclidean net N`. -/
theorem evalEuclidean_eq_patternEval_of_mem_closedPolyRegion (net : FeedforwardNet L width)
    {N : Set ((l : Fin L) × Fin (width l.succ))}
    {z : EuclideanSpace ℝ (Fin (width 0))} (hz : z ∈ closedPolyRegion net N) :
    net.evalEuclidean z = patternEvalEuclidean net N z := by
  suffices h : ∀ i : Fin (L + 1), net.evalLayer z.ofLp i = patternPrefix net N z.ofLp i by
    ext j
    simp only [FeedforwardNet.evalEuclidean_apply, FeedforwardNet.eval_eq_evalLayer_last,
      patternEvalEuclidean_apply, patternEval_def, scaledEval_def, ← patternPrefix_def]
    exact congrFun (h (Fin.last L)) j
  intro i
  induction i using Fin.induction with
  | zero => simp
  | succ l ih =>
    ext j
    rw [FeedforwardNet.evalLayer_succ_eq_relu_preAct, patternPrefix_succ, scaledAffine_apply]
    have hpre : net.preAct z.ofLp l j = patternPreAct net N z.ofLp l j := by
      rw [FeedforwardNet.preAct_def, patternPreAct_def, ih]
    rw [hpre]
    by_cases hj : ⟨l, j⟩ ∈ N
    · rw [patternMask_apply_of_mem hj, one_mul, Real.relu_of_nonneg (hz.1 l j hj),
        patternPreAct_def]
    · rw [patternMask_apply_of_notMem hj, zero_mul, Real.relu_of_nonpos (hz.2 l j hj)]

/-- If `I^+(x) ⊆ N ⊆ I^+(x) ∪ I^0(x)`, then `x ∈ closedPolyRegion net N`. -/
theorem mem_closedPolyRegion_of_subset (net : FeedforwardNet L width)
    {x : EuclideanSpace ℝ (Fin (width 0))}
    {N : Set ((l : Fin L) × Fin (width l.succ))}
    (hsub : activeNeurons net x.ofLp ⊆ N)
    (hsup : N ⊆ activeNeurons net x.ofLp ∪ zeroNeurons net x.ofLp) :
    x ∈ closedPolyRegion net N := by
  rw [mem_closedPolyRegion_iff]
  refine ⟨fun l i h ↦ ?_, fun l i h ↦ ?_⟩
  · rw [patternPreAct_eq_preAct_of_subset net hsub hsup l]
    rcases hsup h with ha | hz
    · exact (mem_activeNeurons_iff.mp ha).le
    · exact (mem_zeroNeurons_iff.mp hz).symm.le
  · rw [patternPreAct_eq_preAct_of_subset net hsub hsup l]
    by_contra hlt
    exact h (hsub (mem_activeNeurons_iff.mpr (lt_of_not_ge hlt)))

/-- Every point `x` belongs to `closedPolyRegion net (activeNeurons net x.ofLp)`. -/
theorem mem_closedPolyRegion_activeNeurons (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    x ∈ closedPolyRegion net (activeNeurons net x.ofLp) :=
  mem_closedPolyRegion_of_subset net Subset.rfl Set.subset_union_left

/-- On the open activation region $R(N)$, `net.evalEuclidean` is Fréchet differentiable with
derivative `scaledJacobianCLM net (patternMask N)`. -/
theorem hasFDerivAt_evalEuclidean_of_mem_activationRegion (net : FeedforwardNet L width)
    {N : Set ((l : Fin L) × Fin (width l.succ))}
    {z : EuclideanSpace ℝ (Fin (width 0))} (hz : z ∈ activationRegion net N) :
    HasFDerivAt net.evalEuclidean (scaledJacobianCLM net (patternMask N)) z := by
  have hev : net.evalEuclidean =ᶠ[𝓝 z] patternEvalEuclidean net N := by
    refine Filter.mem_of_superset ((isOpen_activationRegion net N).mem_nhds hz) fun w hw ↦ ?_
    exact evalEuclidean_eq_patternEval_of_mem_closedPolyRegion net
      (activationRegion_subset_closedPolyRegion net N hw)
  exact (hasFDerivAt_scaledEvalEuclidean net (patternMask N) z).congr_of_eventuallyEq hev

/-- At any `z ∈ R(N)`, `fderiv ℝ net.evalEuclidean z = scaledJacobianCLM net (patternMask N)`. -/
theorem fderiv_evalEuclidean_of_mem_activationRegion (net : FeedforwardNet L width)
    {N : Set ((l : Fin L) × Fin (width l.succ))}
    {z : EuclideanSpace ℝ (Fin (width 0))} (hz : z ∈ activationRegion net N) :
    fderiv ℝ net.evalEuclidean z = scaledJacobianCLM net (patternMask N) :=
  (hasFDerivAt_evalEuclidean_of_mem_activationRegion net hz).fderiv

end Regions

/-! ### 4. General Position Preservation and Activation Region Nonemptiness -/

section GeneralPositionRegions

variable {L : ℕ} {width : Fin (L + 1) → ℕ}

/-- The arrangement of zero-neuron pre-activation hyperplanes
$\{H_{\ell,i} = \{z : A^\ell_i \hat{A}^{\ell-1}_{I^+(x)} \cdots \hat{A}^1_{I^+(x)} z = 0\} :
(\ell, i) \in I^0(x)\}$ at `x` is in general position. -/
@[expose] def IsZeroNeuronHyperplanesGeneralPosition (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) : Prop :=
  IsInGeneralPosition
    (fun p : zeroNeurons net x.ofLp ↦
      (patternPreActAffine net (activeNeurons net x.ofLp) p.1.1 p.1.2).1)
    (fun p : zeroNeurons net x.ofLp ↦
      (patternPreActAffine net (activeNeurons net x.ofLp) p.1.1 p.1.2).2)

/-- Definitional unfolding of `IsZeroNeuronHyperplanesGeneralPosition`. -/
lemma isZeroNeuronHyperplanesGeneralPosition_def (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    IsZeroNeuronHyperplanesGeneralPosition net x =
      IsInGeneralPosition
        (fun p : zeroNeurons net x.ofLp ↦
          (patternPreActAffine net (activeNeurons net x.ofLp) p.1.1 p.1.2).1)
        (fun p : zeroNeurons net x.ofLp ↦
          (patternPreActAffine net (activeNeurons net x.ofLp) p.1.1 p.1.2).2) := by rfl

@[simp, grind =]
lemma isZeroNeuronHyperplanesGeneralPosition_iff (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    IsZeroNeuronHyperplanesGeneralPosition net x ↔
      IsInGeneralPosition
        (fun p : zeroNeurons net x.ofLp ↦
          (patternPreActAffine net (activeNeurons net x.ofLp) p.1.1 p.1.2).1)
        (fun p : zeroNeurons net x.ofLp ↦
          (patternPreActAffine net (activeNeurons net x.ofLp) p.1.1 p.1.2).2) := by exact Iff.rfl

private noncomputable def patternPreActNormal (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (l : Fin L) (j : Fin (width l.succ)) :
    EuclideanSpace ℝ (Fin (width 0)) :=
  WithLp.toLp 2 (scaledJacobianPrefix net κ l.castSucc *ᵥ fun k ↦ net.weight l k j)

private noncomputable def scaledJacobianCol (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (i : Fin (L + 1)) (j : Fin (width i)) :
    EuclideanSpace ℝ (Fin (width 0)) :=
  WithLp.toLp 2 (fun r ↦ scaledJacobianPrefix net κ i r j)

private lemma patternPreActNormal_patternMask (net : FeedforwardNet L width)
    (P : Set ((l : Fin L) × Fin (width l.succ))) (l : Fin L) (j : Fin (width l.succ)) :
    patternPreActNormal net (patternMask P) l j = (patternPreActAffine net P l j).1 := by rfl

private lemma patternPreActNormal_eq_sum (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (l : Fin L) (j : Fin (width l.succ)) :
    patternPreActNormal net κ l j =
      ∑ k : Fin (width l.castSucc), net.weight l k j • scaledJacobianCol net κ l.castSucc k := by
  ext r
  change (scaledJacobianPrefix net κ l.castSucc *ᵥ fun k ↦ net.weight l k j) r =
    (∑ k : Fin (width l.castSucc), net.weight l k j • scaledJacobianCol net κ l.castSucc k).ofLp r
  simp only [Matrix.mulVec, dotProduct, scaledJacobianCol]
  have hsum : ∀ (S : Finset (Fin (width l.castSucc)))
      (f : Fin (width l.castSucc) → EuclideanSpace ℝ (Fin (width 0))),
      (∑ k ∈ S, f k).ofLp r = ∑ k ∈ S, (f k).ofLp r := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s has ih => simp [Finset.sum_insert has, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change scaledJacobianPrefix net κ l.castSucc r k * net.weight l k j =
    net.weight l k j * scaledJacobianPrefix net κ l.castSucc r k
  ring

private lemma scaledJacobianCol_succ (net : FeedforwardNet L width)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) (l : Fin L) (j : Fin (width l.succ)) :
    scaledJacobianCol net κ l.succ j = κ l j • patternPreActNormal net κ l j := by
  ext r
  change scaledJacobianPrefix net κ l.succ r j =
    κ l j * (scaledJacobianPrefix net κ l.castSucc *ᵥ fun k ↦ net.weight l k j) r
  rw [scaledJacobianPrefix_succ, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [scaledWeight_apply]
  ring

/-- Every hyperplane `(patternPreActAffine net P l i)` passes through `x` when
`I^+(x) ⊆ P ⊆ I^+(x) ∪ I^0(x)` and `⟨l, i⟩ ∈ I^0(x)`. -/
theorem mem_hyperplaneSet_patternPreActAffine_of_mem_zeroNeurons (net : FeedforwardNet L width)
    {x : EuclideanSpace ℝ (Fin (width 0))} {P : Set ((l : Fin L) × Fin (width l.succ))}
    (hsub : activeNeurons net x.ofLp ⊆ P)
    (hsup : P ⊆ activeNeurons net x.ofLp ∪ zeroNeurons net x.ofLp)
    (p : zeroNeurons net x.ofLp) :
    x ∈ hyperplaneSet (patternPreActAffine net P p.1.1 p.1.2).1
      (patternPreActAffine net P p.1.1 p.1.2).2 := by
  rw [mem_hyperplaneSet_iff]
  have hpre : patternPreAct net P x.ofLp p.1.1 p.1.2 = 0 := by
    rw [patternPreAct_eq_preAct_of_subset net hsub hsup p.1.1]
    exact mem_zeroNeurons_iff.mp p.2
  rw [patternPreAct_eq_inner_sub] at hpre
  linarith

/-- If the zero-neuron pre-activation hyperplanes under `I^+(x)` are in general position, then
for every `N ⊆ I^0(x)`, the zero-neuron pre-activation hyperplanes under `M = I^+(x) ∪ N` are also
in general position (and central at `x`). -/
theorem isInGeneralPosition_pattern_of_active (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (hgp : IsZeroNeuronHyperplanesGeneralPosition net x)
    {N : Set ((l : Fin L) × Fin (width l.succ))}
    (hN : N ⊆ zeroNeurons net x.ofLp) :
    IsInGeneralPosition
      (fun p : zeroNeurons net x.ofLp ↦
        (patternPreActAffine net (activeNeurons net x.ofLp ∪ N) p.1.1 p.1.2).1)
      (fun p : zeroNeurons net x.ofLp ↦
        (patternPreActAffine net (activeNeurons net x.ofLp ∪ N) p.1.1 p.1.2).2) := by
  classical
  let N₀ := activeNeurons net x.ofLp
  let M := N₀ ∪ N
  let a : zeroNeurons net x.ofLp → EuclideanSpace ℝ (Fin (width 0)) :=
    fun p ↦ (patternPreActAffine net N₀ p.1.1 p.1.2).1
  let b : zeroNeurons net x.ofLp → ℝ :=
    fun p ↦ (patternPreActAffine net N₀ p.1.1 p.1.2).2
  let a' : zeroNeurons net x.ofLp → EuclideanSpace ℝ (Fin (width 0)) :=
    fun p ↦ (patternPreActAffine net M p.1.1 p.1.2).1
  let b' : zeroNeurons net x.ofLp → ℝ :=
    fun p ↦ (patternPreActAffine net M p.1.1 p.1.2).2
  let level : zeroNeurons net x.ofLp → ℕ := fun p ↦ p.1.1.val
  let gradSpan (k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (width 0))) :=
    Submodule.span ℝ {v | ∃ q : zeroNeurons net x.ofLp, level q < k ∧ v = a q}
  have hspan_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → gradSpan k₁ ≤ gradSpan k₂ := fun hle ↦
    Submodule.span_mono fun _ ⟨q, hq, hv⟩ ↦ ⟨q, hq.trans_le hle, hv⟩
  have hcol_diff : ∀ (i : Fin (L + 1)) (j : Fin (width i)),
      scaledJacobianCol net (patternMask M) i j -
        scaledJacobianCol net (patternMask N₀) i j ∈ gradSpan i.val := by
    intro i
    induction i using Fin.induction with
    | zero =>
      intro j
      have h0 : scaledJacobianCol net (patternMask M) 0 j -
          scaledJacobianCol net (patternMask N₀) 0 j = 0 := by
        ext r
        simp [scaledJacobianCol]
      rw [h0]
      exact Submodule.zero_mem _
    | succ l ih =>
      intro j
      have hnorm : patternPreActNormal net (patternMask M) l j -
          patternPreActNormal net (patternMask N₀) l j ∈ gradSpan l.val := by
        have heq : patternPreActNormal net (patternMask M) l j -
            patternPreActNormal net (patternMask N₀) l j =
            ∑ k : Fin (width l.castSucc), net.weight l k j •
              (scaledJacobianCol net (patternMask M) l.castSucc k -
                scaledJacobianCol net (patternMask N₀) l.castSucc k) := by
          rw [patternPreActNormal_eq_sum, patternPreActNormal_eq_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
        rw [heq]
        refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
        simpa only [Fin.val_castSucc] using ih k
      have hsplit : scaledJacobianCol net (patternMask M) l.succ j -
          scaledJacobianCol net (patternMask N₀) l.succ j =
          patternMask M l j • (patternPreActNormal net (patternMask M) l j -
              patternPreActNormal net (patternMask N₀) l j) +
            (patternMask M l j - patternMask N₀ l j) •
              patternPreActNormal net (patternMask N₀) l j := by
        rw [scaledJacobianCol_succ, scaledJacobianCol_succ, smul_sub, sub_smul]
        abel
      rw [hsplit]
      refine Submodule.add_mem _ (hspan_mono (Nat.le_succ l.val) (Submodule.smul_mem _ _ hnorm)) ?_
      by_cases hj : ⟨l, j⟩ ∈ N
      · have hj0 : ⟨l, j⟩ ∈ zeroNeurons net x.ofLp := hN hj
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨⟨⟨l, j⟩, hj0⟩, Nat.lt_succ_self l.val, ?_⟩
        exact (patternPreActNormal_patternMask net N₀ l j).symm
      · have hmask : patternMask M l j = patternMask N₀ l j := by
          by_cases h0 : ⟨l, j⟩ ∈ N₀
          · have hM : ⟨l, j⟩ ∈ M := Or.inl h0
            rw [patternMask_apply_of_mem hM, patternMask_apply_of_mem h0]
          · have hM : ⟨l, j⟩ ∉ M := fun hm ↦ hm.elim h0 hj
            rw [patternMask_apply_of_notMem hM, patternMask_apply_of_notMem h0]
        rw [hmask, sub_self, zero_smul]
        exact Submodule.zero_mem _
  have hdiff : ∀ p : zeroNeurons net x.ofLp, a' p - a p ∈ gradSpan (level p) := by
    intro p
    have heq : a' p - a p =
        ∑ k : Fin (width p.1.1.castSucc), net.weight p.1.1 k p.1.2 •
          (scaledJacobianCol net (patternMask M) p.1.1.castSucc k -
            scaledJacobianCol net (patternMask N₀) p.1.1.castSucc k) := by
      change patternPreActNormal net (patternMask M) p.1.1 p.1.2 -
          patternPreActNormal net (patternMask N₀) p.1.1 p.1.2 = _
      rw [patternPreActNormal_eq_sum, patternPreActNormal_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
    rw [heq]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    simpa only [Fin.val_castSucc] using hcol_diff p.1.1.castSucc k
  have hsub : N₀ ⊆ M := Set.subset_union_left
  have hsup : M ⊆ N₀ ∪ zeroNeurons net x.ofLp := Set.union_subset_union_right N₀ hN
  have hx₀ : x ∈ ⋂ p : zeroNeurons net x.ofLp, hyperplaneSet (a p) (b p) :=
    Set.mem_iInter.mpr fun p ↦
      mem_hyperplaneSet_patternPreActAffine_of_mem_zeroNeurons net Subset.rfl
        Set.subset_union_left p
  have hx₀' : x ∈ ⋂ p : zeroNeurons net x.ofLp, hyperplaneSet (a' p) (b' p) :=
    Set.mem_iInter.mpr fun p ↦
      mem_hyperplaneSet_patternPreActAffine_of_mem_zeroNeurons net hsub hsup p
  exact isInGeneralPosition_of_graded_sub_mem_span level hx₀ hgp hx₀' hdiff

/-- Ball-localized nonemptiness of activation regions: under
`IsZeroNeuronHyperplanesGeneralPosition net x`, every open ball `Metric.ball x δ` (`δ > 0`) meets
the open activation region `activationRegion net (I^+(x) ∪ N)` for every `N ⊆ I^0(x)`. -/
theorem nonempty_ball_inter_activationRegion_of_isInGeneralPosition (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (hgp : IsZeroNeuronHyperplanesGeneralPosition net x)
    {N : Set ((l : Fin L) × Fin (width l.succ))}
    (hN : N ⊆ zeroNeurons net x.ofLp) {δ : ℝ} (hδ : 0 < δ) :
    (Metric.ball x δ ∩ activationRegion net (activeNeurons net x.ofLp ∪ N)).Nonempty := by
  classical
  let M := activeNeurons net x.ofLp ∪ N
  have hsub : activeNeurons net x.ofLp ⊆ M := Set.subset_union_left
  have hsup : M ⊆ activeNeurons net x.ofLp ∪ zeroNeurons net x.ofLp :=
    Set.union_subset_union_right _ hN
  let U : (l : Fin L) × Fin (width l.succ) → Set (EuclideanSpace ℝ (Fin (width 0))) := fun p ↦
    if p ∈ activeNeurons net x.ofLp then {z | 0 < patternPreAct net M z.ofLp p.1 p.2}
    else if p ∈ inactiveNeurons net x.ofLp then {z | patternPreAct net M z.ofLp p.1 p.2 < 0}
    else Set.univ
  have hU_open : IsOpen (⋂ p : (l : Fin L) × Fin (width l.succ), U p) := by
    refine isOpen_iInter_of_finite fun p ↦ ?_
    by_cases hp : p ∈ activeNeurons net x.ofLp
    · simp only [U, hp, ↓reduceIte]
      exact isOpen_lt continuous_const (continuous_patternPreAct_euclidean net M p.1 p.2)
    · by_cases hpi : p ∈ inactiveNeurons net x.ofLp
      · simp only [U, hp, hpi, ↓reduceIte]
        exact isOpen_lt (continuous_patternPreAct_euclidean net M p.1 p.2) continuous_const
      · simp only [U, hp, hpi, ↓reduceIte]
        exact isOpen_univ
  have hxU : x ∈ ⋂ p : (l : Fin L) × Fin (width l.succ), U p := by
    rw [Set.mem_iInter]
    intro p
    by_cases hp : p ∈ activeNeurons net x.ofLp
    · simp only [U, hp, ↓reduceIte, Set.mem_ofPred_eq]
      rw [patternPreAct_eq_preAct_of_subset net hsub hsup p.1]
      exact mem_activeNeurons_iff.mp hp
    · by_cases hpi : p ∈ inactiveNeurons net x.ofLp
      · simp only [U, hp, hpi, ↓reduceIte, Set.mem_ofPred_eq]
        rw [patternPreAct_eq_preAct_of_subset net hsub hsup p.1]
        exact mem_inactiveNeurons_iff.mp hpi
      · simp only [U, hp, hpi, ↓reduceIte, Set.mem_univ]
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU_open x hxU
  let δ' : ℝ := min δ r₁
  have hδ' : 0 < δ' := lt_min hδ hr₁
  let a' : zeroNeurons net x.ofLp → EuclideanSpace ℝ (Fin (width 0)) :=
    fun p ↦ (patternPreActAffine net M p.1.1 p.1.2).1
  let b' : zeroNeurons net x.ofLp → ℝ :=
    fun p ↦ (patternPreActAffine net M p.1.1 p.1.2).2
  let S : Set (zeroNeurons net x.ofLp) := {p | p.1 ∈ N}
  have hx₀' : ∀ p : zeroNeurons net x.ofLp, x ∈ hyperplaneSet (a' p) (b' p) := fun p ↦
    mem_hyperplaneSet_patternPreActAffine_of_mem_zeroNeurons net hsub hsup p
  have hgp' : IsInGeneralPosition a' b' := isInGeneralPosition_pattern_of_active net x hgp hN
  obtain ⟨z, hz_ball, hz_sign⟩ := nonempty_ball_inter_signRegion hx₀' hgp' S hδ'
  have hz_δ : z ∈ Metric.ball x δ :=
    Metric.ball_subset_ball (min_le_left δ r₁) hz_ball
  have hz_r₁ : z ∈ Metric.ball x r₁ :=
    Metric.ball_subset_ball (min_le_right δ r₁) hz_ball
  have hz_U : ∀ p : (l : Fin L) × Fin (width l.succ), z ∈ U p :=
    Set.mem_iInter.mp (hball₁ hz_r₁)
  refine ⟨z, hz_δ, mem_activationRegion_iff.mpr ⟨fun l i hli ↦ ?_, fun l i hli ↦ ?_⟩⟩
  · rcases hli with ha | hn
    · have hza := hz_U ⟨l, i⟩
      simp only [U, ha, ↓reduceIte, Set.mem_ofPred_eq] at hza
      exact hza
    · have h0 := hN hn
      have hz0 := (mem_signRegion_iff.mp hz_sign).1 ⟨⟨l, i⟩, h0⟩ hn
      rw [patternPreAct_eq_inner_sub]
      exact sub_pos.mpr hz0
  · rcases lt_trichotomy (net.preAct x.ofLp l i) 0 with hlt | heq | hgt
    · have hna : ⟨l, i⟩ ∉ activeNeurons net x.ofLp := fun ha ↦
        (Set.disjoint_left.mp (disjoint_activeNeurons_inactiveNeurons net x.ofLp) ha hlt)
      have hni : ⟨l, i⟩ ∈ inactiveNeurons net x.ofLp := hlt
      have hzi := hz_U ⟨l, i⟩
      simp only [U, hna, hni, ↓reduceIte, Set.mem_ofPred_eq] at hzi
      exact hzi
    · have h0 : ⟨l, i⟩ ∈ zeroNeurons net x.ofLp := heq
      have hn : (⟨⟨l, i⟩, h0⟩ : zeroNeurons net x.ofLp) ∉ S := fun hs ↦ hli (Or.inr hs)
      have hz0 := (mem_signRegion_iff.mp hz_sign).2 ⟨⟨l, i⟩, h0⟩ hn
      rw [patternPreAct_eq_inner_sub]
      exact sub_neg.mpr hz0
    · exact False.elim (hli (Or.inl hgt))

/-- Nonemptiness of activation regions: under `IsZeroNeuronHyperplanesGeneralPosition net x`, the
activation region `R(I^+(x) ∪ N)` is nonempty for every `N ⊆ I^0(x)`. -/
theorem nonempty_activationRegion_of_isInGeneralPosition (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (hgp : IsZeroNeuronHyperplanesGeneralPosition net x)
    {N : Set ((l : Fin L) × Fin (width l.succ))}
    (hN : N ⊆ zeroNeurons net x.ofLp) :
    (activationRegion net (activeNeurons net x.ofLp ∪ N)).Nonempty := by
  obtain ⟨z, _, hz⟩ :=
    nonempty_ball_inter_activationRegion_of_isInGeneralPosition net x hgp hN one_pos
  exact ⟨z, hz⟩

end GeneralPositionRegions

end Papers.arxiv_2111_10489
