module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2104_00539.ErrorRegularityDefs
public import Papers.arxiv_2104_00539.SgdDefs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Backward Propagation, Chain-Rule Gradients, and Smoothness for Acyclic Neural Networks

Formalization of backward propagation (``), chain-rule gradient identity,
classical and augmented back-propagation iterate recurrences (``,
``, ``, ``),
and joint `C^n` smoothness of forward evaluation on finite acyclic neural networks
(`AcyclicNetwork`) from Section 3 of Hao Wu, *A Stochastic Gradient Descent Theorem and the
Back-Propagation Algorithm* (`main.tex`, lines 606–648 and 759–767,
`arXiv:2104.00539v1`).

## Main declarations

- `Papers.arxiv_2104_00539.AcyclicNetwork.weightedInSum`,
  `Papers.arxiv_2104_00539.AcyclicNetwork.actDerivFactor`: incoming weighted sum and activation
  derivative factor (with identity convention `1` at output vertices, `main.tex` L699).
- `Papers.arxiv_2104_00539.AcyclicNetwork.nodeSensitivity`,
  `Papers.arxiv_2104_00539.AcyclicNetwork.backpropGrad`: reverse-topological vertex sensitivities
  `∂E/∂z(v)` and edge-weight gradient vector `∂E/∂Λ` (``).
- `Papers.arxiv_2104_00539.AcyclicNetwork.hasGradientAt_eval_error`,
  `Papers.arxiv_2104_00539.AcyclicNetwork.gradient_eval_error`: exact chain-rule equality
  `∇_Λ E(F(x, Λ), y) = backpropGrad`.
- `Papers.arxiv_2104_00539.AcyclicNetwork.classicalBackpropIter`,
  `Papers.arxiv_2104_00539.AcyclicNetwork.augBackpropIter`,
  `Papers.arxiv_2104_00539.AcyclicNetwork.augBackpropIter_eq_sgdIter`: classical and augmented
  back-propagation weight-update sequences and agreement with `sgdIter`.
- `Papers.arxiv_2104_00539.AcyclicNetwork.contDiff_nodeValue`,
  `Papers.arxiv_2104_00539.AcyclicNetwork.contDiff_eval`: joint `ContDiff ℝ n` smoothness of
  forward node values and network evaluation in `(x, Λ)`.

## Source correspondence

- `` (`main.tex`, L606–613):
  `AcyclicNetwork.weightedInSum`, `AcyclicNetwork.actDerivFactor`,
  `AcyclicNetwork.nodeSensitivity`, `AcyclicNetwork.nodeSensitivity_output`,
  `AcyclicNetwork.nodeSensitivity_of_notMem_outputs`, `AcyclicNetwork.backpropGrad`,
  `AcyclicNetwork.hasGradientAt_eval_error`, `AcyclicNetwork.gradient_eval_error`.
- ``, ``, ``
  (`main.tex`, L615–647): `AcyclicNetwork.classicalBackpropIter`.
- `` (`main.tex`, L759–767):
  `AcyclicNetwork.augBackpropIter`, `AcyclicNetwork.augBackpropIter_eq_sgdIter`.

## Formalization Notes

In `main.tex` line 615, the target map is typed as `g : ℝ^n → ℝ^n` whereas line 617 specifies
`(x(k), y(k)) ∈ ℝ^n × ℝ^m` with `g(x(k)) = y(k)`; we type `g` with codomain
`EuclideanSpace ℝ (Fin nOut)`.
-/

public section

open Set
open scoped InnerProductSpace Gradient

namespace Papers.arxiv_2104_00539

namespace AcyclicNetwork

section BackpropDefs

variable {V : Type*} [Fintype V] [DecidableEq V] {nIn nOut edgeCount : ℕ}

/-- Incoming weighted sum `∑_{t(e) = v} λ(e) z(s(e))` at vertex `v` during forward propagation on
an acyclic neural network (``, ``). -/
noncomputable def weightedInSum (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount)) (v : V) : ℝ :=
  ∑ u : V, @dite ℝ (net.graph.Adj u v) (Classical.propDecidable _)
    (fun h ↦ Λ (net.edgeEquiv ⟨(u, v), h⟩) * net.nodeValue x Λ u) (fun _ ↦ 0)

/-- Definitional unfolding of `AcyclicNetwork.weightedInSum`. -/
theorem weightedInSum_def (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount)) (v : V) :
    net.weightedInSum x Λ v =
      ∑ u : V, @dite ℝ (net.graph.Adj u v) (Classical.propDecidable _)
        (fun h ↦ Λ (net.edgeEquiv ⟨(u, v), h⟩) * net.nodeValue x Λ u) (fun _ ↦ 0) := by rfl

/-- At any input (source) vertex `v ∈ Set.range net.inputs`, `weightedInSum` vanishes. -/
theorem weightedInSum_of_mem_inputs (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    {v : V} (hv : v ∈ Set.range net.inputs) :
    net.weightedInSum x Λ v = 0 := by
  have hsrc : net.graph.IsSource v := (net.mem_range_inputs_iff).mp hv
  rw [weightedInSum_def]
  exact Finset.sum_eq_zero fun u _ ↦
    dite_eq_right_of_eq_false (eq_false (Digraph.isSource_iff.mp hsrc u))

/-- At an output vertex `v ∈ Set.range net.outputs`, `nodeValue` equals `weightedInSum`. -/
theorem nodeValue_output_eq_weightedInSum (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    {v : V} (hv : v ∈ Set.range net.outputs) :
    net.nodeValue x Λ v = net.weightedInSum x Λ v := by
  rw [net.nodeValue_output x Λ hv, weightedInSum_def]

/-- At a hidden vertex `v ∈ net.hiddenVertices`, `nodeValue` applies `net.act v` to
`weightedInSum`. -/
theorem nodeValue_hidden_eq_act_weightedInSum (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    {v : V} (hv : v ∈ net.hiddenVertices) :
    net.nodeValue x Λ v = net.act v (net.weightedInSum x Λ v) := by
  rw [net.nodeValue_hidden x Λ hv, weightedInSum_def]

/-- Activation derivative factor at vertex `w`, equal to `1` on output vertices (matching the
convention `σ_u(z) = z` for `u ∈ V_out` in `main.tex`, L699) and `deriv (net.act w)` at
`net.weightedInSum x Λ w` otherwise (``). -/
noncomputable def actDerivFactor (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount)) (w : V) : ℝ :=
  @dite ℝ (w ∈ Set.range net.outputs) (Classical.propDecidable _)
    (fun _ ↦ 1) (fun _ ↦ deriv (net.act w) (net.weightedInSum x Λ w))

/-- Definitional unfolding of `AcyclicNetwork.actDerivFactor`. -/
theorem actDerivFactor_def (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount)) (w : V) :
    net.actDerivFactor x Λ w =
      @dite ℝ (w ∈ Set.range net.outputs) (Classical.propDecidable _)
        (fun _ ↦ 1) (fun _ ↦ deriv (net.act w) (net.weightedInSum x Λ w)) := by rfl

/-- On any output vertex `w ∈ Set.range net.outputs`, `actDerivFactor` equals `1`. -/
theorem actDerivFactor_of_mem_outputs (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    {w : V} (hw : w ∈ Set.range net.outputs) :
    net.actDerivFactor x Λ w = 1 := by
  rw [actDerivFactor_def, dite_eq_left_of_eq_true (eq_true hw)]

/-- At an indexed output vertex `net.outputs j`, `actDerivFactor` equals `1`. -/
@[simp]
theorem actDerivFactor_output (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount)) (j : Fin nOut) :
    net.actDerivFactor x Λ (net.outputs j) = 1 :=
  net.actDerivFactor_of_mem_outputs x Λ ⟨j, rfl⟩

/-- On any non-output vertex `w ∉ Set.range net.outputs`, `actDerivFactor` equals
`deriv (net.act w) (net.weightedInSum x Λ w)`. -/
theorem actDerivFactor_of_notMem_outputs (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    {w : V} (hw : w ∉ Set.range net.outputs) :
    net.actDerivFactor x Λ w = deriv (net.act w) (net.weightedInSum x Λ w) := by
  rw [actDerivFactor_def, dite_eq_right_of_eq_false (eq_false hw)]

/-- On any hidden vertex `w ∈ net.hiddenVertices`, `actDerivFactor` equals
`deriv (net.act w) (net.weightedInSum x Λ w)`. -/
theorem actDerivFactor_hidden (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    {w : V} (hw : w ∈ net.hiddenVertices) :
    net.actDerivFactor x Λ w = deriv (net.act w) (net.weightedInSum x Λ w) :=
  net.actDerivFactor_of_notMem_outputs x Λ ((net.mem_hiddenVertices_iff w).mp hw).2

/-- Vertex sensitivity `∂E(F(x, Λ), y)/∂z(v)` computed by reverse topological recursion along
`Function.swap net.graph.Adj` (``, first equation). -/
noncomputable def nodeSensitivity (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    (y : EuclideanSpace ℝ (Fin nOut)) : V → ℝ :=
  (wf_swap_adj net).fix fun v rec ↦
    @dite ℝ (v ∈ Set.range net.outputs) (Classical.propDecidable _)
      (fun hvOut ↦ gradient (fun z : EuclideanSpace ℝ (Fin nOut) ↦ E z y) (net.eval x Λ)
        hvOut.choose)
      (fun _ ↦ ∑ w : V, @dite ℝ (net.graph.Adj v w) (Classical.propDecidable _)
        (fun h ↦ rec w h * Λ (net.edgeEquiv ⟨(v, w), h⟩) * net.actDerivFactor x Λ w) (fun _ ↦ 0))

private lemma nodeSensitivity_eq_fix (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    (y : EuclideanSpace ℝ (Fin nOut)) (v : V) :
    net.nodeSensitivity E x Λ y v =
      @dite ℝ (v ∈ Set.range net.outputs) (Classical.propDecidable _)
        (fun hvOut ↦ gradient (fun z : EuclideanSpace ℝ (Fin nOut) ↦ E z y) (net.eval x Λ)
          hvOut.choose)
        (fun _ ↦ ∑ w : V, @dite ℝ (net.graph.Adj v w) (Classical.propDecidable _)
          (fun h ↦ net.nodeSensitivity E x Λ y w * Λ (net.edgeEquiv ⟨(v, w), h⟩) *
            net.actDerivFactor x Λ w) (fun _ ↦ 0)) :=
  WellFounded.fix_eq (wf_swap_adj net) _ v

/-- At the `j`-th output vertex `net.outputs j`, `nodeSensitivity` equals coordinate `j` of
`gradient (fun z ↦ E z y) (net.eval x Λ)`. -/
@[simp]
theorem nodeSensitivity_output (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    (y : EuclideanSpace ℝ (Fin nOut)) (j : Fin nOut) :
    net.nodeSensitivity E x Λ y (net.outputs j) =
      gradient (fun z : EuclideanSpace ℝ (Fin nOut) ↦ E z y) (net.eval x Λ) j := by
  rw [nodeSensitivity_eq_fix]
  have hmem : net.outputs j ∈ Set.range net.outputs := ⟨j, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hmem)]
  exact congrArg
    (fun k ↦ gradient (fun z : EuclideanSpace ℝ (Fin nOut) ↦ E z y) (net.eval x Λ) k)
    (net.outputs.injective hmem.choose_spec)

/-- Backward propagation recurrence at any non-output vertex `v ∉ Set.range net.outputs`
(``, first equation). -/
theorem nodeSensitivity_of_notMem_outputs (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    (y : EuclideanSpace ℝ (Fin nOut)) {v : V} (hv : v ∉ Set.range net.outputs) :
    net.nodeSensitivity E x Λ y v =
      ∑ w : V, @dite ℝ (net.graph.Adj v w) (Classical.propDecidable _)
        (fun h ↦ net.nodeSensitivity E x Λ y w * Λ (net.edgeEquiv ⟨(v, w), h⟩) *
          net.actDerivFactor x Λ w) (fun _ ↦ 0) := by
  rw [nodeSensitivity_eq_fix, dite_eq_right_of_eq_false (eq_false hv)]

/-- Edge-weight gradient vector `∂E(F(x, Λ), y)/∂Λ ∈ EuclideanSpace ℝ (Fin edgeCount)` computed by
backward propagation on an acyclic neural network (``, second equation). -/
noncomputable def backpropGrad (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    (y : EuclideanSpace ℝ (Fin nOut)) : EuclideanSpace ℝ (Fin edgeCount) :=
  WithLp.toLp 2 fun k : Fin edgeCount ↦
    let e := net.edgeEquiv.symm k
    net.nodeSensitivity E x Λ y e.1.2 * net.nodeValue x Λ e.1.1 * net.actDerivFactor x Λ e.1.2

/-- Definitional unfolding of `AcyclicNetwork.backpropGrad`. -/
theorem backpropGrad_def (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    (y : EuclideanSpace ℝ (Fin nOut)) :
    net.backpropGrad E x Λ y =
      WithLp.toLp 2 fun k : Fin edgeCount ↦
        let e := net.edgeEquiv.symm k
        net.nodeSensitivity E x Λ y e.1.2 * net.nodeValue x Λ e.1.1 *
          net.actDerivFactor x Λ e.1.2 := by rfl

/-- Coordinate formula for `AcyclicNetwork.backpropGrad` at flat edge index `k : Fin edgeCount`. -/
theorem backpropGrad_apply (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    (y : EuclideanSpace ℝ (Fin nOut)) (k : Fin edgeCount) :
    net.backpropGrad E x Λ y k =
      let e := net.edgeEquiv.symm k
      net.nodeSensitivity E x Λ y e.1.2 * net.nodeValue x Λ e.1.1 *
        net.actDerivFactor x Λ e.1.2 := by rfl

/-- Coordinate formula for `AcyclicNetwork.backpropGrad` at directed edge `(u, v)`
(``, second equation). -/
@[simp]
theorem backpropGrad_edgeEquiv (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    (y : EuclideanSpace ℝ (Fin nOut)) {u v : V} (h : net.graph.Adj u v) :
    net.backpropGrad E x Λ y (net.edgeEquiv ⟨(u, v), h⟩) =
      net.nodeSensitivity E x Λ y v * net.nodeValue x Λ u * net.actDerivFactor x Λ v := by
  simp [backpropGrad_def]

end BackpropDefs

section ChainRule

variable {V : Type*} [Fintype V] [DecidableEq V] {nIn nOut edgeCount : ℕ}

private noncomputable def nodeValueFDeriv (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount)) :
    V → (EuclideanSpace ℝ (Fin edgeCount) →L[ℝ] ℝ) :=
  (wf_adj net).fix fun v rec ↦
    @dite _ (v ∈ Set.range net.inputs) (Classical.propDecidable _) (fun _ ↦ 0)
      (fun _ ↦ net.actDerivFactor x Λ v •
        ∑ u : V, @dite _ (net.graph.Adj u v) (Classical.propDecidable _)
          (fun h ↦ net.nodeValue x Λ u • EuclideanSpace.proj (𝕜 := ℝ) (net.edgeEquiv ⟨(u, v), h⟩) +
            Λ (net.edgeEquiv ⟨(u, v), h⟩) • rec u h) (fun _ ↦ 0))

private lemma nodeValueFDeriv_eq_fix (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount)) (v : V) :
    nodeValueFDeriv net x Λ v =
      @dite _ (v ∈ Set.range net.inputs) (Classical.propDecidable _) (fun _ ↦ 0)
        (fun _ ↦ net.actDerivFactor x Λ v •
          ∑ u : V, @dite _ (net.graph.Adj u v) (Classical.propDecidable _)
            (fun h ↦
              net.nodeValue x Λ u • EuclideanSpace.proj (𝕜 := ℝ) (net.edgeEquiv ⟨(u, v), h⟩) +
                Λ (net.edgeEquiv ⟨(u, v), h⟩) • nodeValueFDeriv net x Λ u) (fun _ ↦ 0)) :=
  WellFounded.fix_eq (wf_adj net) _ v

private lemma nodeValueFDeriv_apply_eq (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ δΛ : EuclideanSpace ℝ (Fin edgeCount)) (w : V) :
    nodeValueFDeriv net x Λ w δΛ =
      net.actDerivFactor x Λ w *
        ∑ u : V, @dite ℝ (net.graph.Adj u w) (Classical.propDecidable _)
          (fun h ↦ net.nodeValue x Λ u * δΛ (net.edgeEquiv ⟨(u, w), h⟩) +
            Λ (net.edgeEquiv ⟨(u, w), h⟩) * nodeValueFDeriv net x Λ u δΛ) (fun _ ↦ 0) := by
  rw [nodeValueFDeriv_eq_fix]
  by_cases hwIn : w ∈ Set.range net.inputs
  · rw [dite_eq_left_of_eq_true (eq_true hwIn)]
    have hsrc : net.graph.IsSource w := (net.mem_range_inputs_iff).mp hwIn
    have hsum : (∑ u : V, @dite ℝ (net.graph.Adj u w) (Classical.propDecidable _)
        (fun h ↦ net.nodeValue x Λ u * δΛ (net.edgeEquiv ⟨(u, w), h⟩) +
          Λ (net.edgeEquiv ⟨(u, w), h⟩) * nodeValueFDeriv net x Λ u δΛ) (fun _ ↦ 0)) = 0 :=
      Finset.sum_eq_zero fun u _ ↦
        dite_eq_right_of_eq_false (eq_false (Digraph.isSource_iff.mp hsrc u))
    rw [hsum, mul_zero]; rfl
  · rw [dite_eq_right_of_eq_false (eq_false hwIn)]
    simp only [smul_apply, sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : net.graph.Adj u w
    · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
      simp [EuclideanSpace.proj]
    · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]; rfl

private lemma hasFDerivAt_nodeValue (net : AcyclicNetwork V nIn nOut edgeCount)
    {x : EuclideanSpace ℝ (Fin nIn)} {Λ : EuclideanSpace ℝ (Fin edgeCount)}
    (hact : ∀ v ∈ net.hiddenVertices, Differentiable ℝ (net.act v)) (v : V) :
    HasFDerivAt (fun Λ' ↦ net.nodeValue x Λ' v) (nodeValueFDeriv net x Λ v) Λ := by
  induction v using (wf_adj net).induction with
  | h v ih =>
    rw [nodeValueFDeriv_eq_fix]
    by_cases hvIn : v ∈ Set.range net.inputs
    · rw [dite_eq_left_of_eq_true (eq_true hvIn)]
      obtain ⟨i, rfl⟩ := hvIn
      have hconst : (fun Λ' ↦ net.nodeValue x Λ' (net.inputs i)) = fun _ ↦ x i :=
        funext fun Λ' ↦ net.nodeValue_input x Λ' i
      rw [hconst]; exact hasFDerivAt_const (x i) Λ
    · rw [dite_eq_right_of_eq_false (eq_false hvIn)]
      let S : EuclideanSpace ℝ (Fin edgeCount) →L[ℝ] ℝ :=
        ∑ u : V, @dite _ (net.graph.Adj u v) (Classical.propDecidable _)
          (fun h ↦ net.nodeValue x Λ u • EuclideanSpace.proj (𝕜 := ℝ) (net.edgeEquiv ⟨(u, v), h⟩) +
            Λ (net.edgeEquiv ⟨(u, v), h⟩) • nodeValueFDeriv net x Λ u) (fun _ ↦ 0)
      have hS : HasFDerivAt (fun Λ' ↦ net.weightedInSum x Λ' v) S Λ := by
        have hfun : (fun Λ' ↦ net.weightedInSum x Λ' v) =
            fun Λ' ↦ ∑ u : V, @dite ℝ (net.graph.Adj u v) (Classical.propDecidable _)
              (fun h ↦ Λ' (net.edgeEquiv ⟨(u, v), h⟩) * net.nodeValue x Λ' u) (fun _ ↦ 0) :=
          funext fun Λ' ↦ net.weightedInSum_def x Λ' v
        rw [hfun]
        refine HasFDerivAt.fun_sum fun u _ ↦ ?_
        by_cases h : net.graph.Adj u v
        · simp only [dite_eq_left_of_eq_true (eq_true h)]
          have hproj :=
            (EuclideanSpace.proj (𝕜 := ℝ) (net.edgeEquiv ⟨(u, v), h⟩)).hasFDerivAt (x := Λ)
          refine (hproj.mul (ih u h)).congr_fderiv ?_
          ext δΛ
          simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
          ring
        · simp only [dite_eq_right_of_eq_false (eq_false h)]; exact hasFDerivAt_const (0 : ℝ) Λ
      by_cases hvOut : v ∈ Set.range net.outputs
      · have hfun : (fun Λ' ↦ net.nodeValue x Λ' v) = fun Λ' ↦ net.weightedInSum x Λ' v :=
          funext fun Λ' ↦ net.nodeValue_output_eq_weightedInSum x Λ' hvOut
        rw [hfun, net.actDerivFactor_of_mem_outputs x Λ hvOut, one_smul]; exact hS
      · have hvHid : v ∈ net.hiddenVertices := (net.mem_hiddenVertices_iff v).mpr ⟨hvIn, hvOut⟩
        have hfun : (fun Λ' ↦ net.nodeValue x Λ' v) =
            fun Λ' ↦ net.act v (net.weightedInSum x Λ' v) :=
          funext fun Λ' ↦ net.nodeValue_hidden_eq_act_weightedInSum x Λ' hvHid
        rw [hfun, net.actDerivFactor_of_notMem_outputs x Λ hvOut]
        exact ((hact v hvHid (net.weightedInSum x Λ v)).hasDerivAt).comp_hasFDerivAt Λ hS

private lemma nodeSensitivity_universal_eq (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    (y : EuclideanSpace ℝ (Fin nOut)) (u : V) :
    net.nodeSensitivity E x Λ y u =
      @dite ℝ (u ∈ Set.range net.outputs) (Classical.propDecidable _)
        (fun huOut ↦ gradient (fun z : EuclideanSpace ℝ (Fin nOut) ↦ E z y) (net.eval x Λ)
          huOut.choose) (fun _ ↦ 0) +
      ∑ w : V, @dite ℝ (net.graph.Adj u w) (Classical.propDecidable _)
        (fun h ↦ net.nodeSensitivity E x Λ y w * Λ (net.edgeEquiv ⟨(u, w), h⟩) *
          net.actDerivFactor x Λ w) (fun _ ↦ 0) := by
  by_cases huOut : u ∈ Set.range net.outputs
  · rw [nodeSensitivity_eq_fix, dite_eq_left_of_eq_true (eq_true huOut),
      dite_eq_left_of_eq_true (eq_true huOut)]
    have hsink : net.graph.IsSink u := (net.mem_range_outputs_iff).mp huOut
    have hsum : (∑ w : V, @dite ℝ (net.graph.Adj u w) (Classical.propDecidable _)
        (fun h ↦ net.nodeSensitivity E x Λ y w * Λ (net.edgeEquiv ⟨(u, w), h⟩) *
          net.actDerivFactor x Λ w) (fun _ ↦ 0)) = 0 :=
      Finset.sum_eq_zero fun w _ ↦
        dite_eq_right_of_eq_false (eq_false (Digraph.isSink_iff.mp hsink w))
    rw [hsum, add_zero]
  · rw [net.nodeSensitivity_of_notMem_outputs E x Λ y huOut,
      dite_eq_right_of_eq_false (eq_false huOut), zero_add]

private lemma sum_dite_mem_range_outputs (net : AcyclicNetwork V nIn nOut edgeCount)
    (f : Fin nOut → ℝ) (g : V → ℝ) :
    (∑ u : V, @dite ℝ (u ∈ Set.range net.outputs) (Classical.propDecidable _)
      (fun hu ↦ f hu.choose * g u) (fun _ ↦ 0)) = ∑ j : Fin nOut, f j * g (net.outputs j) := by
  let s : Finset V := Finset.univ.map net.outputs
  have hsub : (∑ u : V, @dite ℝ (u ∈ Set.range net.outputs) (Classical.propDecidable _)
      (fun hu ↦ f hu.choose * g u) (fun _ ↦ 0)) =
      ∑ u ∈ s, @dite ℝ (u ∈ Set.range net.outputs) (Classical.propDecidable _)
        (fun hu ↦ f hu.choose * g u) (fun _ ↦ 0) := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun u _ hus ↦ ?_).symm
    have hnot : u ∉ Set.range net.outputs := by
      rintro ⟨j, rfl⟩; exact hus (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    exact dite_eq_right_of_eq_false (eq_false hnot)
  rw [hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmem : net.outputs j ∈ Set.range net.outputs := ⟨j, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hmem), net.outputs.injective hmem.choose_spec]

private lemma sum_edgeEquiv_eq_double_sum (net : AcyclicNetwork V nIn nOut edgeCount)
    (ϕ : (u : V) → (w : V) → net.graph.Adj u w → ℝ) :
    (∑ k : Fin edgeCount, let e := net.edgeEquiv.symm k; ϕ e.1.1 e.1.2 e.2) =
      ∑ w : V, ∑ u : V, @dite ℝ (net.graph.Adj u w) (Classical.propDecidable _)
        (fun h ↦ ϕ u w h) (fun _ ↦ 0) := by
  classical
  let ψ : V × V → ℝ := fun p ↦
    @dite ℝ (net.graph.Adj p.1 p.2) (Classical.propDecidable _) (fun h ↦ ϕ p.1 p.2 h) (fun _ ↦ 0)
  have h1 : (∑ k : Fin edgeCount, let e := net.edgeEquiv.symm k; ϕ e.1.1 e.1.2 e.2) =
      ∑ e : {p : V × V // net.graph.Adj p.1 p.2}, ψ e.1 := by
    rw [← net.edgeEquiv.symm.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [ψ]; rw [dite_eq_left_of_eq_true (eq_true (net.edgeEquiv.symm k).2)]
  let t : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ net.graph.Adj p.1 p.2
  have h2 : (∑ e : {p : V × V // net.graph.Adj p.1 p.2}, ψ e.1) = ∑ p ∈ t, ψ p :=
    (Finset.sum_subtype t (fun p ↦ by simp [t]) ψ).symm
  have h3 : (∑ p ∈ t, ψ p) = ∑ p : V × V, ψ p :=
    Finset.sum_subset (Finset.subset_univ t) fun p _ hpt ↦
      dite_eq_right_of_eq_false (eq_false (by simpa [t] using hpt))
  rw [h1, h2, h3, Fintype.sum_prod_type, Finset.sum_comm]

private lemma inner_outputGrad_eq_inner_backpropGrad (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ δΛ : EuclideanSpace ℝ (Fin edgeCount))
    (y : EuclideanSpace ℝ (Fin nOut)) :
    (∑ j : Fin nOut, gradient (fun z : EuclideanSpace ℝ (Fin nOut) ↦ E z y) (net.eval x Λ) j *
      nodeValueFDeriv net x Λ (net.outputs j) δΛ) = ⟪net.backpropGrad E x Λ y, δΛ⟫_ℝ := by
  let sens := net.nodeSensitivity E x Λ y
  let dz : V → ℝ := fun v ↦ nodeValueFDeriv net x Λ v δΛ
  let g₀ := gradient (fun z : EuclideanSpace ℝ (Fin nOut) ↦ E z y) (net.eval x Λ)
  have hway1 : (∑ w : V, sens w * dz w) =
      (∑ w : V, ∑ u : V, @dite ℝ (net.graph.Adj u w) (Classical.propDecidable _)
        (fun h ↦ sens w * net.nodeValue x Λ u * net.actDerivFactor x Λ w *
          δΛ (net.edgeEquiv ⟨(u, w), h⟩)) (fun _ ↦ 0)) +
      (∑ w : V, ∑ u : V, @dite ℝ (net.graph.Adj u w) (Classical.propDecidable _)
        (fun h ↦ sens w * Λ (net.edgeEquiv ⟨(u, w), h⟩) * net.actDerivFactor x Λ w * dz u)
        (fun _ ↦ 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show dz w = _ from nodeValueFDeriv_apply_eq net x Λ δΛ w, ← mul_assoc, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : net.graph.Adj u w
    · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h),
        dite_eq_left_of_eq_true (eq_true h)]; ring
    · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h),
        dite_eq_right_of_eq_false (eq_false h)]; ring
  have hway2 : (∑ u : V, sens u * dz u) =
      (∑ u : V, @dite ℝ (u ∈ Set.range net.outputs) (Classical.propDecidable _)
        (fun huOut ↦ g₀ huOut.choose * dz u) (fun _ ↦ 0)) +
      (∑ w : V, ∑ u : V, @dite ℝ (net.graph.Adj u w) (Classical.propDecidable _)
        (fun h ↦ sens w * Λ (net.edgeEquiv ⟨(u, w), h⟩) * net.actDerivFactor x Λ w * dz u)
        (fun _ ↦ 0)) := by
    rw [Finset.sum_comm (f := fun w u ↦ @dite ℝ (net.graph.Adj u w) (Classical.propDecidable _)
      (fun h ↦ sens w * Λ (net.edgeEquiv ⟨(u, w), h⟩) * net.actDerivFactor x Λ w * dz u)
      (fun _ ↦ 0)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show sens u = _ from nodeSensitivity_universal_eq net E x Λ y u, add_mul, Finset.sum_mul]
    congr 1
    · by_cases huOut : u ∈ Set.range net.outputs
      · rw [dite_eq_left_of_eq_true (eq_true huOut), dite_eq_left_of_eq_true (eq_true huOut)]
      · rw [dite_eq_right_of_eq_false (eq_false huOut), dite_eq_right_of_eq_false (eq_false huOut),
          zero_mul]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases h : net.graph.Adj u w
      · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
      · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h),
          zero_mul]
  have hcancel : (∑ u : V, @dite ℝ (u ∈ Set.range net.outputs) (Classical.propDecidable _)
      (fun huOut ↦ g₀ huOut.choose * dz u) (fun _ ↦ 0)) =
      ∑ w : V, ∑ u : V, @dite ℝ (net.graph.Adj u w) (Classical.propDecidable _)
        (fun h ↦ sens w * net.nodeValue x Λ u * net.actDerivFactor x Λ w *
          δΛ (net.edgeEquiv ⟨(u, w), h⟩)) (fun _ ↦ 0) := by linarith [hway1, hway2]
  change (∑ j : Fin nOut, g₀ j * dz (net.outputs j)) = _
  rw [← sum_dite_mem_range_outputs net (fun j ↦ g₀ j) dz, hcancel,
    ← sum_edgeEquiv_eq_double_sum net (fun u w h ↦
      sens w * net.nodeValue x Λ u * net.actDerivFactor x Λ w * δΛ (net.edgeEquiv ⟨(u, w), h⟩)),
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [sens]
  rw [Equiv.apply_symm_apply, net.backpropGrad_apply E x Λ y k]
  simp [mul_comm]

/-- Chain-rule `HasGradientAt` identity for acyclic neural networks: when every hidden activation
is differentiable and `z ↦ E z y` is differentiable at `net.eval x Λ`, the weight gradient of
`Λ' ↦ E (net.eval x Λ') y` at `Λ` is given by `net.backpropGrad E x Λ y` (``).
-/
theorem hasGradientAt_eval_error (net : AcyclicNetwork V nIn nOut edgeCount)
    {E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ}
    {x : EuclideanSpace ℝ (Fin nIn)} {Λ : EuclideanSpace ℝ (Fin edgeCount)}
    {y : EuclideanSpace ℝ (Fin nOut)}
    (hact : ∀ v ∈ net.hiddenVertices, Differentiable ℝ (net.act v))
    (hE : DifferentiableAt ℝ (fun z ↦ E z y) (net.eval x Λ)) :
    HasGradientAt (fun Λ' ↦ E (net.eval x Λ') y) (net.backpropGrad E x Λ y) Λ := by
  let L_pi : EuclideanSpace ℝ (Fin edgeCount) →L[ℝ] (Fin nOut → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin nOut ↦ nodeValueFDeriv net x Λ (net.outputs j)
  let eLp := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin nOut ↦ ℝ)
  let L_eval : EuclideanSpace ℝ (Fin edgeCount) →L[ℝ] EuclideanSpace ℝ (Fin nOut) :=
    eLp.symm.toContinuousLinearMap.comp L_pi
  have heval : HasFDerivAt (fun Λ' ↦ net.eval x Λ') L_eval Λ := by
    have hpi : HasFDerivAt
        (fun Λ' ↦ fun j : Fin nOut ↦ net.nodeValue x Λ' (net.outputs j)) L_pi Λ :=
      hasFDerivAt_pi.mpr fun j ↦ hasFDerivAt_nodeValue net hact (net.outputs j)
    have heq : (fun Λ' ↦ net.eval x Λ') =
        ⇑eLp.symm ∘ fun Λ' j ↦ net.nodeValue x Λ' (net.outputs j) := by
      ext Λ' j; exact net.eval_apply x Λ' j
    rw [heq]; exact eLp.symm.hasFDerivAt.comp Λ hpi
  have hE_fderiv : HasFDerivAt (fun z ↦ E z y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nOut))
        (gradient (fun z ↦ E z y) (net.eval x Λ))) (net.eval x Λ) :=
    hasGradientAt_iff_hasFDerivAt.mp hE.hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hE_fderiv.comp Λ heval).congr_fderiv ?_
  ext δΛ
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  have hsum : (∑ j : Fin nOut, ⟪gradient (fun z ↦ E z y) (net.eval x Λ) j, L_eval δΛ j⟫_ℝ) =
      ∑ j : Fin nOut, gradient (fun z ↦ E z y) (net.eval x Λ) j *
        nodeValueFDeriv net x Λ (net.outputs j) δΛ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change nodeValueFDeriv net x Λ (net.outputs j) δΛ *
        gradient (fun z ↦ E z y) (net.eval x Λ) j = _
    ring
  rw [hsum]; exact inner_outputGrad_eq_inner_backpropGrad net E x Λ δΛ y

/-- Explicit weight-gradient identity `∇_Λ E(F(x, Λ), y) = net.backpropGrad E x Λ y` on an
acyclic neural network (``). -/
theorem gradient_eval_error (net : AcyclicNetwork V nIn nOut edgeCount)
    {E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ}
    {x : EuclideanSpace ℝ (Fin nIn)} {Λ : EuclideanSpace ℝ (Fin edgeCount)}
    {y : EuclideanSpace ℝ (Fin nOut)}
    (hact : ∀ v ∈ net.hiddenVertices, Differentiable ℝ (net.act v))
    (hE : DifferentiableAt ℝ (fun z ↦ E z y) (net.eval x Λ)) :
    gradient (fun Λ' ↦ E (net.eval x Λ') y) Λ = net.backpropGrad E x Λ y :=
  (net.hasGradientAt_eval_error hact hE).gradient

end ChainRule

section Algorithms

variable {V : Type*} [Fintype V] [DecidableEq V] {nIn nOut edgeCount : ℕ}

/-- Classical back-propagation weight sequence on an acyclic neural network
(``, ``, ``):
`Λ_{k+1} = Λ_k - η_k • backpropGrad E (x_k) Λ_k (g(x_k))`. -/
noncomputable def classicalBackpropIter (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut))
    (η : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin nIn))
    (Λ₀ : EuclideanSpace ℝ (Fin edgeCount)) : ℕ → EuclideanSpace ℝ (Fin edgeCount)
  | 0 => Λ₀
  | k + 1 =>
    let Λk := net.classicalBackpropIter E g η x Λ₀ k
    Λk - η k • net.backpropGrad E (x k) Λk (g (x k))

/-- Structural pattern-matching characterization of `AcyclicNetwork.classicalBackpropIter`. -/
theorem classicalBackpropIter_def (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut))
    (η : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin nIn))
    (Λ₀ : EuclideanSpace ℝ (Fin edgeCount)) (k : ℕ) :
    net.classicalBackpropIter E g η x Λ₀ k =
      match k with
      | 0 => Λ₀
      | j + 1 =>
        let Λj := net.classicalBackpropIter E g η x Λ₀ j
        Λj - η j • net.backpropGrad E (x j) Λj (g (x j)) := by cases k <;> rfl

/-- Initial step of `AcyclicNetwork.classicalBackpropIter`. -/
@[simp]
theorem classicalBackpropIter_zero (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut))
    (η : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin nIn))
    (Λ₀ : EuclideanSpace ℝ (Fin edgeCount)) :
    net.classicalBackpropIter E g η x Λ₀ 0 = Λ₀ := by rfl

/-- One-step weight update for `AcyclicNetwork.classicalBackpropIter`
(``). -/
@[simp]
theorem classicalBackpropIter_succ (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut))
    (η : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin nIn))
    (Λ₀ : EuclideanSpace ℝ (Fin edgeCount)) (k : ℕ) :
    net.classicalBackpropIter E g η x Λ₀ (k + 1) =
      net.classicalBackpropIter E g η x Λ₀ k -
        η k • net.backpropGrad E (x k) (net.classicalBackpropIter E g η x Λ₀ k) (g (x k)) := by
  rfl

/-- Augmented back-propagation weight sequence on an acyclic neural network
(``, ``, ``):
`Λ_{k+1} = Λ_k - (η_k / φ) • (backpropGrad E (x_k) Λ_k (g(x_k)) + ∇ α(Λ_k))`. -/
noncomputable def augBackpropIter (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut))
    (α : EuclideanSpace ℝ (Fin edgeCount) → ℝ)
    (η : ℕ → ℝ) (φ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin nIn))
    (Λ₀ : EuclideanSpace ℝ (Fin edgeCount)) : ℕ → EuclideanSpace ℝ (Fin edgeCount)
  | 0 => Λ₀
  | k + 1 =>
    let Λk := net.augBackpropIter E g α η φ x Λ₀ k
    Λk - (η k / φ) • (net.backpropGrad E (x k) Λk (g (x k)) + gradient α Λk)

/-- Structural pattern-matching characterization of `AcyclicNetwork.augBackpropIter`. -/
theorem augBackpropIter_def (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut))
    (α : EuclideanSpace ℝ (Fin edgeCount) → ℝ)
    (η : ℕ → ℝ) (φ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin nIn))
    (Λ₀ : EuclideanSpace ℝ (Fin edgeCount)) (k : ℕ) :
    net.augBackpropIter E g α η φ x Λ₀ k =
      match k with
      | 0 => Λ₀
      | j + 1 =>
        let Λj := net.augBackpropIter E g α η φ x Λ₀ j
        Λj - (η j / φ) • (net.backpropGrad E (x j) Λj (g (x j)) + gradient α Λj) := by
  cases k <;> rfl

/-- Initial step of `AcyclicNetwork.augBackpropIter`. -/
@[simp]
theorem augBackpropIter_zero (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut))
    (α : EuclideanSpace ℝ (Fin edgeCount) → ℝ)
    (η : ℕ → ℝ) (φ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin nIn))
    (Λ₀ : EuclideanSpace ℝ (Fin edgeCount)) :
    net.augBackpropIter E g α η φ x Λ₀ 0 = Λ₀ := by rfl

/-- One-step weight update for `AcyclicNetwork.augBackpropIter` (``).
-/
@[simp]
theorem augBackpropIter_succ (net : AcyclicNetwork V nIn nOut edgeCount)
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut))
    (α : EuclideanSpace ℝ (Fin edgeCount) → ℝ)
    (η : ℕ → ℝ) (φ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin nIn))
    (Λ₀ : EuclideanSpace ℝ (Fin edgeCount)) (k : ℕ) :
    net.augBackpropIter E g α η φ x Λ₀ (k + 1) =
      net.augBackpropIter E g α η φ x Λ₀ k -
        (η k / φ) •
          (net.backpropGrad E (x k) (net.augBackpropIter E g α η φ x Λ₀ k) (g (x k)) +
            gradient α (net.augBackpropIter E g α η φ x Λ₀ k)) := by rfl

/-- Agreement between the augmented back-propagation sequence `augBackpropIter` and stochastic
gradient descent `sgdIter` applied to `f(Λ, x) = E(F(x, Λ), g(x)) + α(Λ)` (``,
`main.tex` L777–782). -/
theorem augBackpropIter_eq_sgdIter (net : AcyclicNetwork V nIn nOut edgeCount)
    {E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ}
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    {α : EuclideanSpace ℝ (Fin edgeCount) → ℝ}
    (η : ℕ → ℝ) (φ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin nIn))
    (Λ₀ : EuclideanSpace ℝ (Fin edgeCount))
    (hact : ∀ v ∈ net.hiddenVertices, Differentiable ℝ (net.act v))
    (hE : ∀ k Λ, DifferentiableAt ℝ (fun z ↦ E z (g (x k))) (net.eval (x k) Λ))
    (hα : Differentiable ℝ α) (k : ℕ) :
    net.augBackpropIter E g α η φ x Λ₀ k =
      sgdIter (fun Λ' x' ↦ E (net.eval x' Λ') (g x') + α Λ') η φ x Λ₀ k := by
  induction k with
  | zero => rw [augBackpropIter_zero, sgdIter_zero]
  | succ k ih =>
    rw [augBackpropIter_succ, sgdIter_succ, ih]
    set Λk := sgdIter (fun Λ' x' ↦ E (net.eval x' Λ') (g x') + α Λ') η φ x Λ₀ k
    have hgradE := hasGradientAt_iff_hasFDerivAt.mp (net.hasGradientAt_eval_error hact (hE k Λk))
    have hgradα := hasGradientAt_iff_hasFDerivAt.mp (hα Λk).hasGradientAt
    have hsum : HasGradientAt (fun Λ' ↦ E (net.eval (x k) Λ') (g (x k)) + α Λ')
        (net.backpropGrad E (x k) Λk (g (x k)) + gradient α Λk) Λk := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hgradE.add hgradα
    rw [hsum.gradient]

end Algorithms

section Smoothness

variable {V : Type*} [Fintype V] [DecidableEq V] {nIn nOut edgeCount : ℕ}

/-- Joint `ContDiff ℝ n` smoothness of `(x, Λ) ↦ net.nodeValue x Λ v` at every vertex `v` whenever
all hidden-vertex activations are `ContDiff ℝ n`. -/
theorem contDiff_nodeValue (net : AcyclicNetwork V nIn nOut edgeCount) {n : WithTop ℕ∞}
    (hact : ∀ v ∈ net.hiddenVertices, ContDiff ℝ n (net.act v)) (v : V) :
    ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin edgeCount) ↦
        net.nodeValue p.1 p.2 v) := by
  induction v using (wf_adj net).induction with
  | h v ih =>
    by_cases hvIn : v ∈ Set.range net.inputs
    · obtain ⟨i, rfl⟩ := hvIn
      have hfun : (fun p : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin edgeCount) ↦
          net.nodeValue p.1 p.2 (net.inputs i)) = fun p ↦ p.1 i :=
        funext fun p ↦ net.nodeValue_input p.1 p.2 i
      rw [hfun]; exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
    · have hwsum : ContDiff ℝ n
          (fun p : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin edgeCount) ↦
            net.weightedInSum p.1 p.2 v) := by
        have hfun : (fun p : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin edgeCount) ↦
            net.weightedInSum p.1 p.2 v) =
            fun p ↦ ∑ u : V, @dite ℝ (net.graph.Adj u v) (Classical.propDecidable _)
              (fun h ↦ p.2 (net.edgeEquiv ⟨(u, v), h⟩) * net.nodeValue p.1 p.2 u) (fun _ ↦ 0) :=
          funext fun p ↦ net.weightedInSum_def p.1 p.2 v
        rw [hfun]
        refine ContDiff.sum fun u _ ↦ ?_
        by_cases h : net.graph.Adj u v
        · simp only [dite_eq_left_of_eq_true (eq_true h)]
          exact ((EuclideanSpace.proj (𝕜 := ℝ) (net.edgeEquiv ⟨(u, v), h⟩)).contDiff.comp
            contDiff_snd).mul (ih u h)
        · simp only [dite_eq_right_of_eq_false (eq_false h)]; exact contDiff_const
      by_cases hvOut : v ∈ Set.range net.outputs
      · have hfun : (fun p : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin edgeCount) ↦
            net.nodeValue p.1 p.2 v) = fun p ↦ net.weightedInSum p.1 p.2 v :=
          funext fun p ↦ net.nodeValue_output_eq_weightedInSum p.1 p.2 hvOut
        rwa [hfun]
      · have hvHid : v ∈ net.hiddenVertices := (net.mem_hiddenVertices_iff v).mpr ⟨hvIn, hvOut⟩
        have hfun : (fun p : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin edgeCount) ↦
            net.nodeValue p.1 p.2 v) = fun p ↦ net.act v (net.weightedInSum p.1 p.2 v) :=
          funext fun p ↦ net.nodeValue_hidden_eq_act_weightedInSum p.1 p.2 hvHid
        rw [hfun]; exact (hact v hvHid).comp hwsum

/-- Joint `ContDiff ℝ n` smoothness of `(x, Λ) ↦ net.eval x Λ` whenever all hidden-vertex
activations are `ContDiff ℝ n`. -/
theorem contDiff_eval (net : AcyclicNetwork V nIn nOut edgeCount) {n : WithTop ℕ∞}
    (hact : ∀ v ∈ net.hiddenVertices, ContDiff ℝ n (net.act v)) :
    ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin edgeCount) ↦
        net.eval p.1 p.2) := by
  let eLp := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin nOut ↦ ℝ)
  have hpi : ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin edgeCount) ↦
        fun j : Fin nOut ↦ net.nodeValue p.1 p.2 (net.outputs j)) :=
    contDiff_pi.mpr fun j ↦ net.contDiff_nodeValue hact (net.outputs j)
  have heq : (fun p : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin edgeCount) ↦
      net.eval p.1 p.2) = ⇑eLp.symm ∘ fun p j ↦ net.nodeValue p.1 p.2 (net.outputs j) := by
    ext p j; exact net.eval_apply p.1 p.2 j
  rw [heq]; exact eLp.symm.contDiff.comp hpi

end Smoothness

end AcyclicNetwork

end Papers.arxiv_2104_00539
