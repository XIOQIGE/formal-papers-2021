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

public import PaperLib.Optimization.InputConvexNetwork.Basic
public import Papers.arxiv_2111_10489.FeedforwardNet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Mixed-Integer Big-$M$ Formulation of ReLU DNN Surrogate Programs

This module formalizes the mixed-integer nonlinear programming (MINLP) reformulation of ReLU
deep neural network (DNN) surrogate optimization problems from Section 4.1 of Dominic Yang,
Prasanna Balaprakash, and Sven Leyffer, *Modeling Design and Control Problems Involving Neural
Network Surrogates* (`arXiv:2111.10489v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_10489.IsReLUBigM`,
  `Papers.arxiv_2111_10489.isReLUBigM_iff_isReluBigMNeuron`,
  `Papers.arxiv_2111_10489.IsReLUBigM.eq_relu`,
  `Papers.arxiv_2111_10489.IsReLUBigM.slack_eq_relu_neg`,
  `Papers.arxiv_2111_10489.exists_isReLUBigM_of_bounds`.
* `Papers.arxiv_2111_10489.IsMIPFeasible`,
  `Papers.arxiv_2111_10489.evalLayer_eq_of_isMIPFeasible`,
  `Papers.arxiv_2111_10489.isEmbeddedFeasible_of_isMIPFeasible`,
  `Papers.arxiv_2111_10489.exists_isMIPFeasible_of_isEmbeddedFeasible`,
  `Papers.arxiv_2111_10489.exists_isMIPFeasible_iff_isEmbeddedFeasible`.
* `Papers.arxiv_2111_10489.IsReLUBigMRelaxed`,
  `Papers.arxiv_2111_10489.MIPVarSpace`,
  `Papers.arxiv_2111_10489.mipOutputProj`,
  `Papers.arxiv_2111_10489.IsMIPRelaxedFeasible`,
  `Papers.arxiv_2111_10489.isMIPRelaxedFeasible_of_isMIPFeasible`,
  `Papers.arxiv_2111_10489.convex_isMIPRelaxedFeasible`,
  `Papers.arxiv_2111_10489.convexOn_mip_objective`,
  `Papers.arxiv_2111_10489.convexOn_mip_constraint`.
* `Papers.arxiv_2111_10489.exists_concrete_mip_witness`.

## Source correspondence

* Section 4.1 (`formulation.tex`, lines 47–53), ``: `IsReLUBigM`,
  `isReLUBigM_iff_isReluBigMNeuron`, `IsReLUBigM.eq_relu`, `IsReLUBigM.slack_eq_relu_neg`,
  `exists_isReLUBigM_of_bounds`.
* Section 4.1 (`formulation.tex`, lines 56–64), ``: `IsMIPFeasible`,
  `evalLayer_eq_of_isMIPFeasible`, `isEmbeddedFeasible_of_isMIPFeasible`,
  `exists_isMIPFeasible_of_isEmbeddedFeasible`, `exists_isMIPFeasible_iff_isEmbeddedFeasible`.
* Section 4.1 (`formulation.tex`, lines 68–75), ``:
  `IsReLUBigMRelaxed`, `MIPVarSpace`, `mipOutputProj`, `IsMIPRelaxedFeasible`,
  `isMIPRelaxedFeasible_of_isMIPFeasible`, `convex_isMIPRelaxedFeasible`,
  `convexOn_mip_objective`, `convexOn_mip_constraint`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped NNReal Topology

namespace Papers.arxiv_2111_10489

/-! ### 1. Single-Neuron Big-$M$ ReLU Reformulation -/

section SingleNeuronBigM

/-- Single-neuron Big-$M$ MIP encoding of $y = \mathrm{ReLU}(a) = \max(0, a)$ with slack $s$ and
binary indicator $z \in \{0, 1\}$, where $z = 1$ selects the zero branch ($y = 0$) and $z = 0$
selects the positive branch ($s = 0$). -/
def IsReLUBigM (mY mS a y s z : ℝ) : Prop :=
  y - s = a ∧ 0 ≤ y ∧ y ≤ mY * (1 - z) ∧ 0 ≤ s ∧ s ≤ mS * z ∧ (z = 0 ∨ z = 1)

/-- Definitional unfolding of `IsReLUBigM`. -/
lemma isReLUBigM_def (mY mS a y s z : ℝ) :
    IsReLUBigM mY mS a y s z =
      (y - s = a ∧ 0 ≤ y ∧ y ≤ mY * (1 - z) ∧ 0 ≤ s ∧ s ≤ mS * z ∧ (z = 0 ∨ z = 1)) :=
  rfl

@[simp, grind =]
lemma isReLUBigM_iff (mY mS a y s z : ℝ) :
    IsReLUBigM mY mS a y s z ↔
      y - s = a ∧ 0 ≤ y ∧ y ≤ mY * (1 - z) ∧ 0 ≤ s ∧ s ≤ mS * z ∧ (z = 0 ∨ z = 1) :=
  Iff.rfl

/-- Exact correspondence between the Big-$M$ neuron predicate `IsReLUBigM` (with $z = 1$ on the zero
branch) and `Optimization.IsReluBigMNeuron (-mS) mY a y s (1 - z)`. -/
theorem isReLUBigM_iff_isReluBigMNeuron (mY mS a y s z : ℝ) :
    IsReLUBigM mY mS a y s z ↔ Optimization.IsReluBigMNeuron (-mS) mY a y s (1 - z) := by
  simp only [isReLUBigM_iff, Optimization.isReluBigMNeuron_iff]
  have hs_eq : -(-mS) * (1 - (1 - z)) = mS * z := by ring
  have hz_iff : (z = 0 ∨ z = 1) ↔ (1 - z = 0 ∨ 1 - z = 1) := by
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  rw [hs_eq, hz_iff]

/-- Soundness of the single-neuron Big-$M$ ReLU constraint: every feasible tuple satisfies
$y = \mathrm{ReLU}(a)$, unconditionally in the constants `mY` and `mS`. -/
theorem IsReLUBigM.eq_relu {mY mS a y s z : ℝ} (hbm : IsReLUBigM mY mS a y s z) :
    y = Real.relu a :=
  ((isReLUBigM_iff_isReluBigMNeuron mY mS a y s z).mp hbm).eq_relu

/-- Every feasible Big-$M$ ReLU tuple has slack $s = \mathrm{ReLU}(-a)$. -/
theorem IsReLUBigM.slack_eq_relu_neg {mY mS a y s z : ℝ} (hbm : IsReLUBigM mY mS a y s z) :
    s = Real.relu (-a) :=
  ((isReLUBigM_iff_isReluBigMNeuron mY mS a y s z).mp hbm).slack_eq_relu_neg

/-- Completeness of the single-neuron Big-$M$ ReLU encoding whenever `-mS ≤ a ≤ mY`. -/
theorem exists_isReLUBigM_of_bounds {mY mS a : ℝ} (hmS : -mS ≤ a) (hmY : a ≤ mY) :
    ∃ z, IsReLUBigM mY mS a (Real.relu a) (Real.relu (-a)) z := by
  obtain ⟨w, hw⟩ := Optimization.exists_isReluBigMNeuron_of_bounds hmS hmY
  refine ⟨1 - w, (isReLUBigM_iff_isReluBigMNeuron mY mS a _ _ (1 - w)).mpr ?_⟩
  simpa only [sub_sub_cancel] using hw

end SingleNeuronBigM

/-! ### 2. Multi-Layer Big-$M$ MIP Formulation -/

section MultiLayerMIP

/-- Feasibility predicate for the multi-layer mixed-integer reformulation of a ReLU
`FeedforwardNet` with big-$M$ constants `mY`, `mS`, constraint map `c`, domain `X`, input `x`, layer
variables `y`, slacks `s`, and binary indicators `z`. -/
def IsMIPFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (mY mS : (l : Fin L) → Fin (width l.succ) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (y : (i : Fin (L + 1)) → Fin (width i) → ℝ)
    (s z : (l : Fin L) → Fin (width l.succ) → ℝ) : Prop :=
  x ∈ X ∧
  (∀ k : Fin m, c (x, WithLp.toLp 2 (y (Fin.last L))) k ≤ 0) ∧
  y 0 = x.ofLp ∧
  ∀ (l : Fin L) (j : Fin (width l.succ)),
    IsReLUBigM (mY l j) (mS l j) (net.layerAffine l (y l.castSucc) j)
      (y l.succ j) (s l j) (z l j)

/-- Definitional unfolding of `IsMIPFeasible`. -/
lemma isMIPFeasible_def {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (mY mS : (l : Fin L) → Fin (width l.succ) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (y : (i : Fin (L + 1)) → Fin (width i) → ℝ)
    (s z : (l : Fin L) → Fin (width l.succ) → ℝ) :
    IsMIPFeasible net mY mS c X x y s z =
      (x ∈ X ∧
        (∀ k : Fin m, c (x, WithLp.toLp 2 (y (Fin.last L))) k ≤ 0) ∧
        y 0 = x.ofLp ∧
        ∀ (l : Fin L) (j : Fin (width l.succ)),
          IsReLUBigM (mY l j) (mS l j) (net.layerAffine l (y l.castSucc) j)
            (y l.succ j) (s l j) (z l j)) :=
  rfl

@[simp, grind =]
lemma isMIPFeasible_iff {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (mY mS : (l : Fin L) → Fin (width l.succ) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (y : (i : Fin (L + 1)) → Fin (width i) → ℝ)
    (s z : (l : Fin L) → Fin (width l.succ) → ℝ) :
    IsMIPFeasible net mY mS c X x y s z ↔
      x ∈ X ∧
      (∀ k : Fin m, c (x, WithLp.toLp 2 (y (Fin.last L))) k ≤ 0) ∧
      y 0 = x.ofLp ∧
      ∀ (l : Fin L) (j : Fin (width l.succ)),
        IsReLUBigM (mY l j) (mS l j) (net.layerAffine l (y l.castSucc) j)
          (y l.succ j) (s l j) (z l j) :=
  Iff.rfl

/-- Every MIP-feasible variable trajectory `y` equals the exact ReLU forward-pass trajectory
`net.evalLayer x.ofLp` at every layer `i : Fin (L + 1)`. -/
theorem evalLayer_eq_of_isMIPFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    {net : FeedforwardNet L width}
    {mY mS : (l : Fin L) → Fin (width l.succ) → ℝ}
    {c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin (width 0)))}
    {x : EuclideanSpace ℝ (Fin (width 0))}
    {y : (i : Fin (L + 1)) → Fin (width i) → ℝ}
    {s z : (l : Fin L) → Fin (width l.succ) → ℝ}
    (hfeas : IsMIPFeasible net mY mS c X x y s z) (i : Fin (L + 1)) :
    y i = net.evalLayer x.ofLp i := by
  induction i using Fin.induction with
  | zero => exact hfeas.2.2.1.trans (net.evalLayer_zero x.ofLp).symm
  | succ l ih =>
    ext j
    rw [net.evalLayer_succ, ← ih]
    exact (hfeas.2.2.2 l j).eq_relu

/-- Unconditional soundness of the MIP reformulation: every MIP-feasible point `(x, y, s, z)`
projects to an embedded-feasible input `x`. -/
theorem isEmbeddedFeasible_of_isMIPFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    {net : FeedforwardNet L width}
    {mY mS : (l : Fin L) → Fin (width l.succ) → ℝ}
    {c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin (width 0)))}
    {x : EuclideanSpace ℝ (Fin (width 0))}
    {y : (i : Fin (L + 1)) → Fin (width i) → ℝ}
    {s z : (l : Fin L) → Fin (width l.succ) → ℝ}
    (hfeas : IsMIPFeasible net mY mS c X x y s z) :
    IsEmbeddedFeasible net c X x := by
  refine ⟨hfeas.1, fun k ↦ ?_⟩
  have hlast : WithLp.toLp 2 (y (Fin.last L)) = net.evalEuclidean x := by
    rw [evalLayer_eq_of_isMIPFeasible hfeas (Fin.last L)]
    rfl
  rw [← hlast]
  exact hfeas.2.1 k

/-- Completeness of the MIP reformulation: whenever `x` is embedded-feasible and the pre-activations
`net.preAct x.ofLp l j` satisfy `-mS l j ≤ net.preAct x.ofLp l j ≤ mY l j`, there exist lifted
variables `(y, s, z)` witnessing `IsMIPFeasible`. -/
theorem exists_isMIPFeasible_of_isEmbeddedFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    {net : FeedforwardNet L width}
    {mY mS : (l : Fin L) → Fin (width l.succ) → ℝ}
    {c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin (width 0)))}
    {x : EuclideanSpace ℝ (Fin (width 0))}
    (hfeas : IsEmbeddedFeasible net c X x)
    (hbounds : ∀ (l : Fin L) (j : Fin (width l.succ)),
      -mS l j ≤ net.preAct x.ofLp l j ∧ net.preAct x.ofLp l j ≤ mY l j) :
    ∃ y s z, IsMIPFeasible net mY mS c X x y s z := by
  have hz : ∀ (l : Fin L) (j : Fin (width l.succ)), ∃ z,
      IsReLUBigM (mY l j) (mS l j) (net.preAct x.ofLp l j)
        (Real.relu (net.preAct x.ofLp l j)) (Real.relu (-(net.preAct x.ofLp l j))) z :=
    fun l j ↦ exists_isReLUBigM_of_bounds (hbounds l j).1 (hbounds l j).2
  choose z hz using hz
  refine ⟨net.evalLayer x.ofLp, fun l j ↦ Real.relu (-(net.preAct x.ofLp l j)), z,
    hfeas.1, ?_, net.evalLayer_zero x.ofLp, fun l j ↦ ?_⟩
  · intro k
    have heval : WithLp.toLp 2 (net.evalLayer x.ofLp (Fin.last L)) = net.evalEuclidean x := rfl
    rw [heval]
    exact hfeas.2 k
  · simpa only [FeedforwardNet.preAct_def, FeedforwardNet.evalLayer_succ_eq_relu_preAct]
      using hz l j

/-- Exact equivalence between the embedded formulation and the MIP formulation under valid big-$M$
pre-activation bounds at `x`. -/
theorem exists_isMIPFeasible_iff_isEmbeddedFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    {net : FeedforwardNet L width}
    {mY mS : (l : Fin L) → Fin (width l.succ) → ℝ}
    {c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin (width 0)))}
    {x : EuclideanSpace ℝ (Fin (width 0))}
    (hbounds : ∀ (l : Fin L) (j : Fin (width l.succ)),
      -mS l j ≤ net.preAct x.ofLp l j ∧ net.preAct x.ofLp l j ≤ mY l j) :
    (∃ y s z, IsMIPFeasible net mY mS c X x y s z) ↔ IsEmbeddedFeasible net c X x :=
  ⟨fun ⟨_, _, _, h⟩ ↦ isEmbeddedFeasible_of_isMIPFeasible h,
    fun h ↦ exists_isMIPFeasible_of_isEmbeddedFeasible h hbounds⟩

end MultiLayerMIP

/-! ### 3. Continuous Relaxation and Convexity (`prop:ConvexDNN`) -/

section ContinuousRelaxation

/-- Continuous relaxation of the single-neuron Big-$M$ constraints, relaxing $z \in \{0, 1\}$ to
$z \in [0, 1]$. -/
def IsReLUBigMRelaxed (mY mS a y s z : ℝ) : Prop :=
  y - s = a ∧ 0 ≤ y ∧ y ≤ mY * (1 - z) ∧ 0 ≤ s ∧ s ≤ mS * z ∧ z ∈ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `IsReLUBigMRelaxed`. -/
lemma isReLUBigMRelaxed_def (mY mS a y s z : ℝ) :
    IsReLUBigMRelaxed mY mS a y s z =
      (y - s = a ∧ 0 ≤ y ∧ y ≤ mY * (1 - z) ∧ 0 ≤ s ∧ s ≤ mS * z ∧ z ∈ Set.Icc (0 : ℝ) 1) :=
  rfl

@[simp, grind =]
lemma isReLUBigMRelaxed_iff (mY mS a y s z : ℝ) :
    IsReLUBigMRelaxed mY mS a y s z ↔
      y - s = a ∧ 0 ≤ y ∧ y ≤ mY * (1 - z) ∧ 0 ≤ s ∧ s ≤ mS * z ∧ 0 ≤ z ∧ z ≤ 1 :=
  Iff.rfl

/-- Every integer-feasible Big-$M$ neuron tuple satisfies the continuous relaxation. -/
theorem IsReLUBigM.isReLUBigMRelaxed {mY mS a y s z : ℝ} (hbm : IsReLUBigM mY mS a y s z) :
    IsReLUBigMRelaxed mY mS a y s z := by
  rcases hbm with ⟨h1, h2, h3, h4, h5, rfl | rfl⟩
  · exact ⟨h1, h2, h3, h4, h5, le_rfl, zero_le_one⟩
  · exact ⟨h1, h2, h3, h4, h5, zero_le_one, le_rfl⟩

/-- Ambient real vector space of lifted variables `(x, y, s, z)` for the continuous relaxation of
the multi-layer ReLU mixed-integer program. -/
abbrev MIPVarSpace (L : ℕ) (width : Fin (L + 1) → ℕ) : Type :=
  EuclideanSpace ℝ (Fin (width 0)) ×
    ((i : Fin (L + 1)) → Fin (width i) → ℝ) ×
    ((l : Fin L) → Fin (width l.succ) → ℝ) ×
    ((l : Fin L) → Fin (width l.succ) → ℝ)

/-- Linear projection `(x, y, s, z) ↦ (x, y_L)` from the lifted MIP variable space onto
`EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L)))`. -/
def mipOutputProj (L : ℕ) (width : Fin (L + 1) → ℕ) :
    MIPVarSpace L width →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) where
  toFun p := (p.1, WithLp.toLp 2 (p.2.1 (Fin.last L)))
  map_add' p q := by ext <;> rfl
  map_smul' r p := by ext <;> rfl

/-- Definitional unfolding of `mipOutputProj`. -/
lemma mipOutputProj_def (L : ℕ) (width : Fin (L + 1) → ℕ) :
    mipOutputProj L width =
      { toFun := fun p ↦ (p.1, WithLp.toLp 2 (p.2.1 (Fin.last L)))
        map_add' := fun p q ↦ by ext <;> rfl
        map_smul' := fun r p ↦ by ext <;> rfl } :=
  rfl

@[simp, grind =]
lemma mipOutputProj_apply (L : ℕ) (width : Fin (L + 1) → ℕ) (p : MIPVarSpace L width) :
    mipOutputProj L width p = (p.1, WithLp.toLp 2 (p.2.1 (Fin.last L))) :=
  rfl

/-- Feasibility predicate for the continuous relaxation of the multi-layer ReLU mixed-integer
program, replacing integrality $z^\ell_j \in \{0, 1\}$ with box bounds $z^\ell_j \in [0, 1]$. -/
def IsMIPRelaxedFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (mY mS : (l : Fin L) → Fin (width l.succ) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (p : MIPVarSpace L width) : Prop :=
  p.1 ∈ X ∧
  (∀ k : Fin m, c (p.1, WithLp.toLp 2 (p.2.1 (Fin.last L))) k ≤ 0) ∧
  p.2.1 0 = p.1.ofLp ∧
  ∀ (l : Fin L) (j : Fin (width l.succ)),
    IsReLUBigMRelaxed (mY l j) (mS l j) (net.layerAffine l (p.2.1 l.castSucc) j)
      (p.2.1 l.succ j) (p.2.2.1 l j) (p.2.2.2 l j)

/-- Definitional unfolding of `IsMIPRelaxedFeasible`. -/
lemma isMIPRelaxedFeasible_def {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (mY mS : (l : Fin L) → Fin (width l.succ) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (p : MIPVarSpace L width) :
    IsMIPRelaxedFeasible net mY mS c X p =
      (p.1 ∈ X ∧
        (∀ k : Fin m, c (p.1, WithLp.toLp 2 (p.2.1 (Fin.last L))) k ≤ 0) ∧
        p.2.1 0 = p.1.ofLp ∧
        ∀ (l : Fin L) (j : Fin (width l.succ)),
          IsReLUBigMRelaxed (mY l j) (mS l j) (net.layerAffine l (p.2.1 l.castSucc) j)
            (p.2.1 l.succ j) (p.2.2.1 l j) (p.2.2.2 l j)) :=
  rfl

@[simp, grind =]
lemma isMIPRelaxedFeasible_iff {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (mY mS : (l : Fin L) → Fin (width l.succ) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (p : MIPVarSpace L width) :
    IsMIPRelaxedFeasible net mY mS c X p ↔
      p.1 ∈ X ∧
      (∀ k : Fin m, c (p.1, WithLp.toLp 2 (p.2.1 (Fin.last L))) k ≤ 0) ∧
      p.2.1 0 = p.1.ofLp ∧
      ∀ (l : Fin L) (j : Fin (width l.succ)),
        IsReLUBigMRelaxed (mY l j) (mS l j) (net.layerAffine l (p.2.1 l.castSucc) j)
          (p.2.1 l.succ j) (p.2.2.1 l j) (p.2.2.2 l j) :=
  Iff.rfl

/-- Every integer MIP-feasible tuple `(x, y, s, z)` is feasible for the continuous relaxation. -/
theorem isMIPRelaxedFeasible_of_isMIPFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    {net : FeedforwardNet L width}
    {mY mS : (l : Fin L) → Fin (width l.succ) → ℝ}
    {c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin (width 0)))}
    {x : EuclideanSpace ℝ (Fin (width 0))}
    {y : (i : Fin (L + 1)) → Fin (width i) → ℝ}
    {s z : (l : Fin L) → Fin (width l.succ) → ℝ}
    (hfeas : IsMIPFeasible net mY mS c X x y s z) :
    IsMIPRelaxedFeasible net mY mS c X (x, y, s, z) :=
  ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, fun l j ↦ (hfeas.2.2.2 l j).isReLUBigMRelaxed⟩

/-- Under `SatisfiesGeneralAssumption f c X`, the lifted objective `(x, y, s, z) ↦ f (x, y_L)` is
globally convex on `MIPVarSpace L width`. -/
theorem convexOn_mip_objective {L m : ℕ} {width : Fin (L + 1) → ℕ}
    {f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ}
    {c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin (width 0)))}
    (hass : SatisfiesGeneralAssumption f c X) :
    ConvexOn ℝ Set.univ
      (fun p : MIPVarSpace L width ↦ f (p.1, WithLp.toLp 2 (p.2.1 (Fin.last L)))) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hpq := hass.2.1.2 (Set.mem_univ (mipOutputProj L width p))
    (Set.mem_univ (mipOutputProj L width q)) ha hb hab
  rw [← (mipOutputProj L width).map_smul, ← (mipOutputProj L width).map_smul,
    ← (mipOutputProj L width).map_add] at hpq
  simpa only [mipOutputProj_apply] using hpq

/-- Under `SatisfiesGeneralAssumption f c X`, each lifted constraint `(x, y, s, z) ↦ c (x, y_L) k`
is globally convex on `MIPVarSpace L width`. -/
theorem convexOn_mip_constraint {L m : ℕ} {width : Fin (L + 1) → ℕ}
    {f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ}
    {c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin (width 0)))}
    (hass : SatisfiesGeneralAssumption f c X) (k : Fin m) :
    ConvexOn ℝ Set.univ
      (fun p : MIPVarSpace L width ↦ c (p.1, WithLp.toLp 2 (p.2.1 (Fin.last L))) k) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hpq := (hass.2.2.2.1 k).2 (Set.mem_univ (mipOutputProj L width p))
    (Set.mem_univ (mipOutputProj L width q)) ha hb hab
  rw [← (mipOutputProj L width).map_smul, ← (mipOutputProj L width).map_smul,
    ← (mipOutputProj L width).map_add] at hpq
  simpa only [mipOutputProj_apply] using hpq

private lemma layerAffine_convex_comb {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (l : Fin L) {u v : Fin (width l.castSucc) → ℝ}
    {a b : ℝ} (hab : a + b = 1) (j : Fin (width l.succ)) :
    net.layerAffine l (a • u + b • v) j =
      a * net.layerAffine l u j + b * net.layerAffine l v j := by
  simp only [FeedforwardNet.layerAffine_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
  calc a * ((fun k ↦ net.weight l k j) ⬝ᵥ u) + b * ((fun k ↦ net.weight l k j) ⬝ᵥ v) +
        net.bias l j
      = a * ((fun k ↦ net.weight l k j) ⬝ᵥ u) + b * ((fun k ↦ net.weight l k j) ⬝ᵥ v) +
          (a + b) * net.bias l j := by rw [hab, one_mul]
    _ = a * ((fun k ↦ net.weight l k j) ⬝ᵥ u + net.bias l j) +
          b * ((fun k ↦ net.weight l k j) ⬝ᵥ v + net.bias l j) := by ring

/-- Under `SatisfiesGeneralAssumption f c X`, the feasible set of the continuous relaxation of
the multi-layer ReLU mixed-integer program is convex. -/
theorem convex_isMIPRelaxedFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (mY mS : (l : Fin L) → Fin (width l.succ) → ℝ)
    {f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) → ℝ}
    {c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin (width 0)))}
    (hass : SatisfiesGeneralAssumption f c X) :
    Convex ℝ {p : MIPVarSpace L width | IsMIPRelaxedFeasible net mY mS c X p} := by
  intro p hp q hq a b ha hb hab
  refine ⟨hass.2.2.2.2.1 hp.1 hq.1 ha hb hab, fun k ↦ ?_, ?_, fun l j ↦ ?_⟩
  · have hconv := (convexOn_mip_constraint hass k).2 (Set.mem_univ p) (Set.mem_univ q) ha hb hab
    have hp_le := hp.2.1 k
    have hq_le := hq.2.1 k
    simp only [smul_eq_mul] at hconv
    nlinarith
  · ext i
    change a * p.2.1 0 i + b * q.2.1 0 i = a * p.1.ofLp i + b * q.1.ofLp i
    rw [hp.2.2.1, hq.2.2.1]
  · obtain ⟨hp_eq, hp_y0, hp_yU, hp_s0, hp_sL, hp_z0, hp_z1⟩ := hp.2.2.2 l j
    obtain ⟨hq_eq, hq_y0, hq_yU, hq_s0, hq_sL, hq_z0, hq_z1⟩ := hq.2.2.2 l j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change a * p.2.1 l.succ j + b * q.2.1 l.succ j -
          (a * p.2.2.1 l j + b * q.2.2.1 l j) =
        net.layerAffine l (a • p.2.1 l.castSucc + b • q.2.1 l.castSucc) j
      rw [layerAffine_convex_comb net l hab j, ← hp_eq, ← hq_eq]
      ring
    · exact add_nonneg (mul_nonneg ha hp_y0) (mul_nonneg hb hq_y0)
    · change a * p.2.1 l.succ j + b * q.2.1 l.succ j ≤
        mY l j * (1 - (a * p.2.2.2 l j + b * q.2.2.2 l j))
      calc a * p.2.1 l.succ j + b * q.2.1 l.succ j
          ≤ a * (mY l j * (1 - p.2.2.2 l j)) + b * (mY l j * (1 - q.2.2.2 l j)) :=
            add_le_add (mul_le_mul_of_nonneg_left hp_yU ha) (mul_le_mul_of_nonneg_left hq_yU hb)
        _ = mY l j * ((a + b) - (a * p.2.2.2 l j + b * q.2.2.2 l j)) := by ring
        _ = mY l j * (1 - (a * p.2.2.2 l j + b * q.2.2.2 l j)) := by rw [hab]
    · exact add_nonneg (mul_nonneg ha hp_s0) (mul_nonneg hb hq_s0)
    · change a * p.2.2.1 l j + b * q.2.2.1 l j ≤ mS l j * (a * p.2.2.2 l j + b * q.2.2.2 l j)
      calc a * p.2.2.1 l j + b * q.2.2.1 l j
          ≤ a * (mS l j * p.2.2.2 l j) + b * (mS l j * q.2.2.2 l j) :=
            add_le_add (mul_le_mul_of_nonneg_left hp_sL ha) (mul_le_mul_of_nonneg_left hq_sL hb)
        _ = mS l j * (a * p.2.2.2 l j + b * q.2.2.2 l j) := by ring
    · exact add_nonneg (mul_nonneg ha hp_z0) (mul_nonneg hb hq_z0)
    · change a * p.2.2.2 l j + b * q.2.2.2 l j ≤ 1
      nlinarith

end ContinuousRelaxation

/-! ### 4. Non-Degenerate Two-Layer Witness and Strict Relaxation Gap -/

section Witness

/-- Non-degenerate 2-layer ReLU witness verifying `SatisfiesGeneralAssumption`, uniform big-$M$
bounds over `X`, an active/inactive integer feasible point matching `IsEmbeddedFeasible` with
nonzero output, and a strictly fractional relaxed point (`z = 1 / 2`) exhibiting a strict convex
relaxation gap (`f_frac < f_int` for every integer feasible point). -/
theorem exists_concrete_mip_witness :
    ∃ (width : Fin 3 → ℕ) (net : FeedforwardNet 2 width)
      (mY mS : (l : Fin 2) → Fin (width l.succ) → ℝ)
      (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last 2))) → ℝ)
      (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last 2))) →
        EuclideanSpace ℝ (Fin 1))
      (X : Set (EuclideanSpace ℝ (Fin (width 0))))
      (xInt : EuclideanSpace ℝ (Fin (width 0)))
      (yInt : (i : Fin 3) → Fin (width i) → ℝ)
      (sInt zInt : (l : Fin 2) → Fin (width l.succ) → ℝ)
      (xFrac : EuclideanSpace ℝ (Fin (width 0)))
      (yFrac : (i : Fin 3) → Fin (width i) → ℝ)
      (sFrac zFrac : (l : Fin 2) → Fin (width l.succ) → ℝ),
      SatisfiesGeneralAssumption f c X ∧
      (∀ x ∈ X, ∀ (l : Fin 2) (j : Fin (width l.succ)),
        -mS l j ≤ net.preAct x.ofLp l j ∧ net.preAct x.ofLp l j ≤ mY l j) ∧
      IsMIPFeasible net mY mS c X xInt yInt sInt zInt ∧
      IsEmbeddedFeasible net c X xInt ∧
      yInt (Fin.last 2) = net.eval xInt.ofLp ∧
      net.eval xInt.ofLp ≠ 0 ∧
      IsMIPRelaxedFeasible net mY mS c X (xFrac, yFrac, sFrac, zFrac) ∧
      ¬ IsMIPFeasible net mY mS c X xFrac yFrac sFrac zFrac ∧
      (∃ l j, zFrac l j = 1 / 2) ∧
      (∀ x y s z, IsMIPFeasible net mY mS c X x y s z →
        f (xFrac, WithLp.toLp 2 (yFrac (Fin.last 2))) <
          f (x, WithLp.toLp 2 (y (Fin.last 2)))) := by
  let width : Fin 3 → ℕ := fun _ ↦ 2
  let W0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let W1 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = j then 1 else 0
  let b0 : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else -1
  let b1 : Fin 2 → ℝ := fun _ ↦ 0
  let net : FeedforwardNet 2 width :=
    { weight := fun l ↦ if l = 0 then W0 else W1
      bias := fun l ↦ if l = 0 then b0 else b1 }
  let mY : (l : Fin 2) → Fin 2 → ℝ := fun _ _ ↦ 2
  let mS : (l : Fin 2) → Fin 2 → ℝ := fun _ _ ↦ 2
  let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -p.2 1
  let c : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ WithLp.toLp 2 (fun _ ↦ p.2 0 + p.2 1 - 1)
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let Lf : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    -(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).comp (ContinuousLinearMap.snd ℝ _ _)
  have hf_eq : f = ⇑Lf := by ext p; simp [f, Lf]
  have hass : SatisfiesGeneralAssumption f c X := by
    let Lc : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).comp (ContinuousLinearMap.snd ℝ _ _)
    have hc_eq_val : ∀ p, c p 0 = Lc p + (-1) := fun p ↦ by simp [c, Lc, sub_eq_add_neg]
    have hc_eq_fn : c = WithLp.toLp 2 ∘ fun p _ ↦ Lc p + (-1) := by
      ext p k
      simp [c, Lc, sub_eq_add_neg]
    have hc_cd : ContDiff ℝ 2 c := by
      rw [hc_eq_fn]
      exact (PiLp.contDiff_toLp (p := 2)).comp
        (contDiff_pi.2 fun _ ↦ (Lc.contDiff : ContDiff ℝ 2 Lc).add contDiff_const)
    refine ⟨hf_eq ▸ (Lf.contDiff : ContDiff ℝ 2 Lf),
      hf_eq ▸ Lf.toLinearMap.convexOn convex_univ, hc_cd,
      fun _ ↦ ?_, convex_closedBall 0 1, isCompact_closedBall 0 1⟩
    have hc_eq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        c p 0) = fun p ↦ Lc p + (-1) := funext hc_eq_val
    rw [show (fun p ↦ c p _) = fun p ↦ c p 0 from by ext p; rfl, hc_eq]
    exact (Lc.toLinearMap.convexOn convex_univ).add (convexOn_const _ convex_univ)
  have hcoord_le : ∀ x ∈ X, ∀ i : Fin 2, |x i| ≤ 1 := fun x hx i ↦ by
    have hnorm : ‖x‖ ≤ 1 := by simpa [X, Metric.mem_closedBall, dist_zero_right] using hx
    exact (PiLp.norm_apply_le x i).trans hnorm
  have hpre0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      net.preAct x.ofLp 0 0 = x 0 ∧ net.preAct x.ofLp 0 1 = x 1 - 1 := fun x ↦ by
    refine ⟨?_, ?_⟩
    · rw [FeedforwardNet.preAct_apply, show (0 : Fin 2).castSucc = 0 from rfl,
        FeedforwardNet.evalLayer_zero, dotProduct]
      dsimp only [width]
      rw [Fin.sum_univ_two]
      simp [net, W0, b0]
    · rw [FeedforwardNet.preAct_apply, show (0 : Fin 2).castSucc = 0 from rfl,
        FeedforwardNet.evalLayer_zero, dotProduct]
      dsimp only [width]
      rw [Fin.sum_univ_two]
      simp [net, W0, b0, sub_eq_add_neg]
  have heval1 : ∀ x ∈ X,
      net.evalLayer x.ofLp 1 0 = Real.relu (x 0) ∧ net.evalLayer x.ofLp 1 1 = 0 := by
    intro x hx
    have h1 := hcoord_le x hx 1
    have hx1 : x 1 - 1 ≤ 0 := by linarith [(abs_le.mp h1).2]
    refine ⟨?_, ?_⟩
    · rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
        FeedforwardNet.evalLayer_succ_eq_relu_preAct, (hpre0 x).1]
    · rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
        FeedforwardNet.evalLayer_succ_eq_relu_preAct, (hpre0 x).2, Real.relu_of_nonpos hx1]
  have hpre1 : ∀ x ∈ X,
      net.preAct x.ofLp 1 0 = Real.relu (x 0) ∧
        net.preAct x.ofLp 1 1 = -Real.relu (x 0) := by
    intro x hx
    obtain ⟨he0, he1⟩ := heval1 x hx
    constructor <;>
    · rw [FeedforwardNet.preAct_apply, show (1 : Fin 2).castSucc = 1 from rfl, dotProduct]
      dsimp only [width]
      rw [Fin.sum_univ_two]
      simp [net, W1, b1, he0, he1]
  have hbounds : ∀ x ∈ X, ∀ (l : Fin 2) (j : Fin 2),
      -mS l j ≤ net.preAct x.ofLp l j ∧ net.preAct x.ofLp l j ≤ mY l j := by
    intro x hx l j
    have h0 := abs_le.mp (hcoord_le x hx 0)
    have h1 := abs_le.mp (hcoord_le x hx 1)
    have hr_ge : 0 ≤ Real.relu (x 0) := Real.relu_nonneg (x 0)
    have hr_le : Real.relu (x 0) ≤ 1 := by
      rcases le_total 0 (x 0) with hx0 | hx0
      · rw [Real.relu_of_nonneg hx0]; exact h0.2
      · rw [Real.relu_of_nonpos hx0]; norm_num
    fin_cases l <;> fin_cases j <;> dsimp only [mY, mS]
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, (hpre0 x).1]; constructor <;> linarith
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
        show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, (hpre0 x).2]; constructor <;> linarith
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
        show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, (hpre1 x hx).1]; constructor <;> linarith
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, (hpre1 x hx).2]; constructor <;> linarith
  have heval2_one : ∀ x ∈ X, net.eval x.ofLp 1 = 0 := by
    intro x hx
    rw [FeedforwardNet.eval_eq_evalLayer_last, show Fin.last 2 = (1 : Fin 2).succ from rfl,
      FeedforwardNet.evalLayer_succ_eq_relu_preAct, (hpre1 x hx).2]
    exact Real.relu_of_nonpos (neg_nonpos.mpr (Real.relu_nonneg _))
  have heval2_zero : ∀ x ∈ X, net.eval x.ofLp 0 = Real.relu (x 0) := by
    intro x hx
    rw [FeedforwardNet.eval_eq_evalLayer_last, show Fin.last 2 = (1 : Fin 2).succ from rfl,
      FeedforwardNet.evalLayer_succ_eq_relu_preAct, (hpre1 x hx).1]
    exact Real.relu_of_nonneg (Real.relu_nonneg _)
  let xInt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hxInt_mem : xInt ∈ X := by
    simp only [X, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
      xInt, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs]
    norm_num
  have hxInt_emb : IsEmbeddedFeasible net c X xInt := by
    refine ⟨hxInt_mem, fun k ↦ ?_⟩
    fin_cases k
    simp only [c, FeedforwardNet.ofLp_evalEuclidean, heval2_zero xInt hxInt_mem,
      heval2_one xInt hxInt_mem]
    have hx0 : xInt 0 = 1 := rfl
    rw [hx0]
    norm_num [Real.relu_def]
  obtain ⟨yInt, sInt, zInt, hxInt_mip⟩ :=
    exists_isMIPFeasible_of_isEmbeddedFeasible hxInt_emb (hbounds xInt hxInt_mem)
  have hyInt_eval : yInt (Fin.last 2) = net.eval xInt.ofLp :=
    (evalLayer_eq_of_isMIPFeasible hxInt_mip (Fin.last 2)).trans
      (net.eval_eq_evalLayer_last xInt.ofLp).symm
  have hnet_ne : net.eval xInt.ofLp ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    rw [heval2_zero xInt hxInt_mem] at h00
    have hx0 : xInt 0 = 1 := rfl
    rw [hx0] at h00
    norm_num [Real.relu_def] at h00
  let xFrac : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hxFrac_mem : xFrac ∈ X := by
    simp only [X, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
      xFrac, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs]
    norm_num
  let yFrac : (i : Fin 3) → Fin 2 → ℝ := ![ ![0, 1], ![0, 1], ![0, 1] ]
  let sFrac : (l : Fin 2) → Fin 2 → ℝ := ![ ![0, 1], ![0, 0] ]
  let zFrac : (l : Fin 2) → Fin 2 → ℝ := ![ ![0, 1 / 2], ![0, 0] ]
  have hxFrac_rel : IsMIPRelaxedFeasible net mY mS c X (xFrac, yFrac, sFrac, zFrac) := by
    refine ⟨hxFrac_mem, fun k ↦ ?_, ?_, fun l j ↦ ?_⟩
    · fin_cases k
      simp [c, yFrac, Fin.last]
    · ext i
      fin_cases i <;> rfl
    · fin_cases l
      · fin_cases j
        · dsimp only [isReLUBigMRelaxed_iff, net, W0, W1, b0, b1, mY, mS, yFrac, sFrac, zFrac,
            width, FeedforwardNet.layerAffine_apply, dotProduct]
          rw [Fin.sum_univ_two]
          simp [isReLUBigMRelaxed_iff]
        · dsimp only [isReLUBigMRelaxed_iff, net, W0, W1, b0, b1, mY, mS, yFrac, sFrac, zFrac,
            width, FeedforwardNet.layerAffine_apply, dotProduct]
          rw [Fin.sum_univ_two]
          simp [isReLUBigMRelaxed_iff]
          norm_num
      · fin_cases j <;>
        · dsimp only [isReLUBigMRelaxed_iff, net, W0, W1, b0, b1, mY, mS, yFrac, sFrac, zFrac,
            width, FeedforwardNet.layerAffine_apply, dotProduct]
          rw [Fin.sum_univ_two]
          simp [isReLUBigMRelaxed_iff]
  have hxFrac_not_mip : ¬ IsMIPFeasible net mY mS c X xFrac yFrac sFrac zFrac := by
    intro hmip
    rcases (hmip.2.2.2 0 1).2.2.2.2.2 with h0 | h1
    · norm_num [zFrac] at h0
    · norm_num [zFrac] at h1
  have hgap : ∀ x y s z, IsMIPFeasible net mY mS c X x y s z →
      f (xFrac, WithLp.toLp 2 (yFrac (Fin.last 2))) <
        f (x, WithLp.toLp 2 (y (Fin.last 2))) := by
    intro x y s z hmip
    have hx_mem : x ∈ X := hmip.1
    have hy_last : y (Fin.last 2) = net.eval x.ofLp :=
      (evalLayer_eq_of_isMIPFeasible hmip (Fin.last 2)).trans
        (net.eval_eq_evalLayer_last x.ofLp).symm
    have hy1 : y (Fin.last 2) 1 = 0 := by rw [hy_last, heval2_one x hx_mem]
    have hfrac_val : f (xFrac, WithLp.toLp 2 (yFrac (Fin.last 2))) = -1 := by
      simp [f, yFrac, Fin.last]
    have hint_val : f (x, WithLp.toLp 2 (y (Fin.last 2))) = 0 := by
      simp only [f, neg_eq_zero]
      exact hy1
    linarith
  exact ⟨width, net, mY, mS, f, c, X, xInt, yInt, sInt, zInt, xFrac, yFrac, sFrac, zFrac,
    hass, hbounds, hxInt_mip, hxInt_emb, hyInt_eval, hnet_ne, hxFrac_rel, hxFrac_not_mip,
    ⟨0, 1, rfl⟩, hgap⟩

end Witness

end Papers.arxiv_2111_10489
