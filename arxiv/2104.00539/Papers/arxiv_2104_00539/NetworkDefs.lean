module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Papers.arxiv_2104_00539.AcyclicGraph

/-!
# Feed-Forward and Acyclic Neural Network Carriers

Canonical Lean 4 representations of the feed-forward neural networks (Section 2.1,
``, ``) and finite acyclic digraph
neural networks (Section 3.1, ``) of Hao Wu, *A Stochastic Gradient Descent
Theorem and the Back-Propagation Algorithm* (`main.tex`,
`arXiv:2104.00539v1`).

## Main declarations

- `Papers.arxiv_2104_00539.FeedForwardNetwork`: `l`-hidden-layer feed-forward neural networks
  with layer widths `width` and hidden-node activations `act`, weight counts `weightCount`, tail
  sub-networks `tail`, layerwise forward propagation `layerValue`, and output map `eval`
  (``).
- `Papers.arxiv_2104_00539.FeedForwardNetwork.singleWidth`,
  `Papers.arxiv_2104_00539.FeedForwardNetwork.constAct`: width-`1` feed-forward networks and
  closed-form evaluations for `l = 1, 2`.
- `Papers.arxiv_2104_00539.AcyclicNetwork`: neural networks over a finite acyclic `Digraph V`
  (`acyclic : graph.IsAcyclic`) with disjoint input (source) and output (sink) vertex sets,
  recursive forward node values `nodeValue`, output evaluation `eval` (``),
  vertex height/depth, graph height, and the directed-chain embedding `ofChain`.

## Source correspondence

- ``, `` (`main.tex`, L298–333):
  `FeedForwardNetwork`, `FeedForwardNetwork.weightCount`, `FeedForwardNetwork.layerValue`,
  `FeedForwardNetwork.eval`.
- `` (`main.tex`, L591–604):
  `AcyclicNetwork`, `AcyclicNetwork.nodeValue`, `AcyclicNetwork.eval`.

## Formalization Notes

None.
-/

public section

open Metric Set

namespace Papers.arxiv_2104_00539

/-! ### Feed-forward neural networks -/

/-- A feed-forward neural network with `l` hidden layers (`l + 2` layers total, indexed from the
output layer `0` up to the input layer `l + 1`), layer widths `width`, and hidden-node activations
`act` at layers `1, …, l`. -/
@[ext]
structure FeedForwardNetwork (l : ℕ) (width : Fin (l + 2) → ℕ) where
  /-- Activation function at the `j`-th node of hidden layer `i + 1`. -/
  act : (i : Fin l) → Fin (width i.succ.castSucc) → ℝ → ℝ

namespace FeedForwardNetwork

/-- Total number of scalar edge weights `N = ∑_{i=1}^{l+1} n_i n_{i-1}` in a feed-forward
network with layer widths `w`, ordered top-down from input layer `l + 1` to output layer `0`. -/
abbrev weightCount : {l : ℕ} → (Fin (l + 2) → ℕ) → ℕ
  | 0, w => w 1 * w 0
  | l + 1, w =>
      w (Fin.last (l + 2)) * w (Fin.last (l + 1)).castSucc +
        weightCount (fun i : Fin (l + 2) ↦ w i.castSucc)

/-- Definitional equation for `FeedForwardNetwork.weightCount` with `0` hidden layers. -/
theorem weightCount_zero_def (w : Fin 2 → ℕ) : weightCount w = w 1 * w 0 := by rfl

/-- Definitional equation for `FeedForwardNetwork.weightCount` in the inductive step. -/
theorem weightCount_succ_def {l : ℕ} (w : Fin (l + 3) → ℕ) :
    weightCount w =
      w (Fin.last (l + 2)) * w (Fin.last (l + 1)).castSucc +
        weightCount (fun i : Fin (l + 2) ↦ w i.castSucc) := by rfl

/-- Sub-network obtained by removing the top input layer of a feed-forward network. -/
def tail {l : ℕ} {w : Fin (l + 3) → ℕ} (net : FeedForwardNetwork (l + 1) w) :
    FeedForwardNetwork l (fun i : Fin (l + 2) ↦ w i.castSucc) where
  act i := net.act i.castSucc

/-- Definitional unfolding of `(FeedForwardNetwork.tail net).act`. -/
@[simp]
theorem tail_act {l : ℕ} {w : Fin (l + 3) → ℕ} (net : FeedForwardNetwork (l + 1) w)
    (i : Fin l) : net.tail.act i = net.act i.castSucc := by rfl

/-- Flat weight index `j * b + j'` lies below `a * b`. -/
lemma layer_flat_lt {a b : ℕ} (j : Fin a) (j' : Fin b) : j.1 * b + j'.1 < a * b := by
  have hj : j.1 + 1 ≤ a := j.isLt
  calc
    j.1 * b + j'.1 < j.1 * b + b := Nat.add_lt_add_left j'.isLt _
    _ = (j.1 + 1) * b := by ring
    _ ≤ a * b := Nat.mul_le_mul_right b hj

/-- Top-layer activation step sending the input vector `x` at layer `l + 2` to the hidden-layer
vector `z^{l+1}` in a feed-forward network with `l + 1` hidden layers. -/
noncomputable def topHiddenStep {l : ℕ} {w : Fin (l + 3) → ℕ}
    (net : FeedForwardNetwork (l + 1) w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 2)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) :
    EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)).castSucc)) :=
  let nTail := weightCount (fun i : Fin (l + 2) ↦ w i.castSucc)
  WithLp.toLp 2 fun j' : Fin (w (Fin.last (l + 1)).castSucc) ↦
    net.act (Fin.last l) j'
      (∑ j : Fin (w (Fin.last (l + 2))),
        Λ (Fin.castAdd nTail ⟨j.1 * w (Fin.last (l + 1)).castSucc + j'.1, layer_flat_lt j j'⟩) *
          x j)

/-- Definitional coordinate formula for `FeedForwardNetwork.topHiddenStep`. -/
@[simp]
theorem topHiddenStep_apply {l : ℕ} {w : Fin (l + 3) → ℕ}
    (net : FeedForwardNetwork (l + 1) w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 2)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w)))
    (j' : Fin (w (Fin.last (l + 1)).castSucc)) :
    net.topHiddenStep x Λ j' =
      net.act (Fin.last l) j'
        (∑ j : Fin (w (Fin.last (l + 2))),
          Λ (Fin.castAdd (weightCount (fun i : Fin (l + 2) ↦ w i.castSucc))
            ⟨j.1 * w (Fin.last (l + 1)).castSucc + j'.1, layer_flat_lt j j'⟩) * x j) := by
  rfl

/-- Tail weight slice obtained by dropping the top-layer weights of a `(l + 1)`-hidden-layer
feed-forward network. -/
noncomputable def tailWeights {l : ℕ} (w : Fin (l + 3) → ℕ)
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) :
    EuclideanSpace ℝ (Fin (weightCount (fun i : Fin (l + 2) ↦ w i.castSucc))) :=
  WithLp.toLp 2 fun k ↦ Λ (Fin.natAdd (w (Fin.last (l + 2)) * w (Fin.last (l + 1)).castSucc) k)

/-- Definitional coordinate formula for `FeedForwardNetwork.tailWeights`. -/
@[simp]
theorem tailWeights_apply {l : ℕ} (w : Fin (l + 3) → ℕ)
    (Λ : EuclideanSpace ℝ (Fin (weightCount w)))
    (k : Fin (weightCount (fun i : Fin (l + 2) ↦ w i.castSucc))) :
    tailWeights w Λ k =
      Λ (Fin.natAdd (w (Fin.last (l + 2)) * w (Fin.last (l + 1)).castSucc) k) := by
  rfl

/-- Forward propagation map `F(x, Λ)` of a feed-forward network on `EuclideanSpace ℝ (Fin _)`. -/
noncomputable def eval : {l : ℕ} → {w : Fin (l + 2) → ℕ} → FeedForwardNetwork l w →
    EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) →
    EuclideanSpace ℝ (Fin (weightCount w)) →
    EuclideanSpace ℝ (Fin (w 0))
  | 0, w, _, x, Λ =>
      WithLp.toLp 2 fun j' : Fin (w 0) ↦
        ∑ j : Fin (w 1),
          Λ ⟨j.1 * w 0 + j'.1, layer_flat_lt j j'⟩ * x j
  | _ + 1, w, net, x, Λ =>
      net.tail.eval (net.topHiddenStep x Λ) (tailWeights w Λ)

/-- Definitional equation for `FeedForwardNetwork.eval` with `0` hidden layers. -/
theorem eval_zero_def {w : Fin 2 → ℕ} (net : FeedForwardNetwork 0 w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last 1))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) :
    net.eval x Λ =
      WithLp.toLp 2 fun j' : Fin (w 0) ↦
        ∑ j : Fin (w 1),
          Λ ⟨j.1 * w 0 + j'.1, layer_flat_lt j j'⟩ * x j := by rfl

/-- Coordinate formula for `FeedForwardNetwork.eval` with `0` hidden layers. -/
@[simp]
theorem eval_zero_apply {w : Fin 2 → ℕ} (net : FeedForwardNetwork 0 w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last 1))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (j' : Fin (w 0)) :
    net.eval x Λ j' =
      ∑ j : Fin (w 1), Λ ⟨j.1 * w 0 + j'.1, layer_flat_lt j j'⟩ * x j := by rfl

/-- Definitional equation for `FeedForwardNetwork.eval` in the inductive step. -/
theorem eval_succ_def {l : ℕ} {w : Fin (l + 3) → ℕ} (net : FeedForwardNetwork (l + 1) w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 2)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) :
    net.eval x Λ = net.tail.eval (net.topHiddenStep x Λ) (tailWeights w Λ) := by rfl

/-- Layerwise forward-propagation state `z^i ∈ ℝ^{n_i}` (``)
at every layer `i : Fin (l + 2)` from input layer `Fin.last (l + 1)` down to output layer `0`. -/
noncomputable def layerValue : {l : ℕ} → {w : Fin (l + 2) → ℕ} → FeedForwardNetwork l w →
    EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) →
    EuclideanSpace ℝ (Fin (weightCount w)) →
    (i : Fin (l + 2)) → EuclideanSpace ℝ (Fin (w i))
  | 0, _, net, x, Λ =>
      Fin.lastCases x (fun i₀ : Fin 1 ↦ Fin.cases (net.eval x Λ) (fun j : Fin 0 ↦ j.elim0) i₀)
  | l + 1, w, net, x, Λ =>
      Fin.lastCases x (fun i' : Fin (l + 2) ↦
        net.tail.layerValue (net.topHiddenStep x Λ) (tailWeights w Λ) i')

/-- At the input layer `Fin.last (l + 1)`, `layerValue` equals the input vector `x`. -/
@[simp]
theorem layerValue_last {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) :
    net.layerValue x Λ (Fin.last (l + 1)) = x := by
  cases l <;> { unfold layerValue; exact Fin.lastCases_last }

/-- Inductive relation on `layerValue` for non-input layers in a `(l + 1)`-hidden-layer network. -/
@[simp]
theorem layerValue_succ_castSucc {l : ℕ} {w : Fin (l + 3) → ℕ}
    (net : FeedForwardNetwork (l + 1) w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 2)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (i : Fin (l + 2)) :
    net.layerValue x Λ i.castSucc =
      net.tail.layerValue (net.topHiddenStep x Λ) (tailWeights w Λ) i := by
  conv_lhs => unfold layerValue
  exact Fin.lastCases_castSucc i

/-- At the output layer `0`, `layerValue` coincides with `FeedForwardNetwork.eval`. -/
@[simp]
theorem layerValue_zero {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) :
    net.layerValue x Λ 0 = net.eval x Λ := by
  induction l with
  | zero =>
    change net.layerValue x Λ (0 : Fin 1).castSucc = net.eval x Λ
    conv_lhs => unfold layerValue
    exact Fin.lastCases_castSucc (0 : Fin 1)
  | succ l ih =>
    change net.layerValue x Λ (0 : Fin (l + 2)).castSucc = net.eval x Λ
    rw [layerValue_succ_castSucc, eval_succ_def]
    exact ih net.tail (net.topHiddenStep x Λ) (tailWeights w Λ)

/-- Single-width (`width = 1` at every layer) feed-forward network with layerwise activations
`σ : Fin l → ℝ → ℝ`. -/
def singleWidth (l : ℕ) (σ : Fin l → ℝ → ℝ) : FeedForwardNetwork l (fun _ ↦ 1) where
  act i _ := σ i

/-- Uniform-activation single-width feed-forward network with `l` hidden layers. -/
def constAct (l : ℕ) (σ : ℝ → ℝ) : FeedForwardNetwork l (fun _ ↦ 1) :=
  singleWidth l fun _ ↦ σ

/-- Activation at layer `i` in `singleWidth l σ`. -/
@[simp]
theorem singleWidth_act (l : ℕ) (σ : Fin l → ℝ → ℝ) (i : Fin l) (j : Fin 1) :
    (singleWidth l σ).act i j = σ i := by rfl

/-- Definitional unfolding of `FeedForwardNetwork.constAct`. -/
theorem constAct_def (l : ℕ) (σ : ℝ → ℝ) :
    constAct l σ = singleWidth l fun _ ↦ σ := by rfl

/-- Activation at layer `i` in `constAct l σ`. -/
@[simp]
theorem constAct_act (l : ℕ) (σ : ℝ → ℝ) (i : Fin l) (j : Fin 1) :
    (constAct l σ).act i j = σ := by rfl

/-- Closed-form forward evaluation of a `1`-hidden-layer single-width feed-forward network. -/
@[simp]
theorem singleWidth_eval_one (σ : Fin 1 → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (Λ : EuclideanSpace ℝ (Fin 2)) :
    (singleWidth 1 σ).eval x Λ 0 = Λ 1 * σ 0 (Λ 0 * x 0) := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
    (eval_succ_def (w := fun _ ↦ 1) (singleWidth 1 σ) x Λ)
  rw [eval_zero_apply, Fin.sum_univ_one] at h
  have htw : tailWeights (l := 0) (fun _ ↦ 1) Λ
      ⟨(0 : Fin 1).1 * 1 + (0 : Fin 1).1, layer_flat_lt 0 0⟩ = Λ 1 := rfl
  have hth : (singleWidth 1 σ).topHiddenStep x Λ 0 = σ 0 (Λ 0 * x 0) := by
    rw [topHiddenStep_apply, Fin.sum_univ_one]
    rfl
  exact h.trans (by rw [htw, hth])

/-- Closed-form forward evaluation of a `2`-hidden-layer single-width feed-forward network. -/
@[simp]
theorem singleWidth_eval_two (σ : Fin 2 → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (Λ : EuclideanSpace ℝ (Fin 3)) :
    (singleWidth 2 σ).eval x Λ 0 = Λ 2 * σ 0 (Λ 1 * σ 1 (Λ 0 * x 0)) := by
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
    (eval_succ_def (w := fun _ ↦ 1) (singleWidth 2 σ) x Λ)
  have hrhs := singleWidth_eval_one (fun i ↦ σ i.castSucc)
    ((singleWidth 2 σ).topHiddenStep x Λ) (tailWeights (l := 1) (fun _ ↦ 1) Λ)
  have htw0 : tailWeights (l := 1) (fun _ ↦ 1) Λ 0 = Λ 1 := rfl
  have htw1 : tailWeights (l := 1) (fun _ ↦ 1) Λ 1 = Λ 2 := rfl
  have hth : (singleWidth 2 σ).topHiddenStep x Λ 0 = σ 1 (Λ 0 * x 0) := by
    rw [topHiddenStep_apply, Fin.sum_univ_one]
    rfl
  exact h1.trans (hrhs.trans (by rw [htw0, htw1, hth]; rfl))

end FeedForwardNetwork

/-! ### Acyclic neural networks -/

/-- An acyclic neural network underlying a finite acyclic `Digraph V`, modeling Section 3.1 of the
source paper (``, ``). Disjointness of input and
output vertex sets excludes isolated vertices so that input, hidden, and output vertices partition
`V` and all three clauses of `\eqref{eq-forward-G}` are mutually exclusive. -/
structure AcyclicNetwork (V : Type*) [Fintype V] [DecidableEq V] (nIn nOut edgeCount : ℕ) where
  /-- Directed graph of the network (loopless, at most one directed edge per ordered pair). -/
  graph : Digraph V
  /-- Acyclicity of `graph`. -/
  acyclic : graph.IsAcyclic
  /-- Ordered enumeration of input vertices. -/
  inputs : Fin nIn ↪ V
  /-- Ordered enumeration of output vertices. -/
  outputs : Fin nOut ↪ V
  /-- Input vertices are precisely the source vertices (`digraphInputVertices`). -/
  inputs_eq : Set.range inputs = digraphInputVertices graph
  /-- Output vertices are precisely the sink vertices (`digraphOutputVertices`). -/
  outputs_eq : Set.range outputs = digraphOutputVertices graph
  /-- Input and output vertex sets are disjoint (no isolated vertices). -/
  disjoint_io : Disjoint (Set.range inputs) (Set.range outputs)
  /-- Scalar activation function assigned to each vertex (used on hidden vertices). -/
  act : V → ℝ → ℝ
  /-- Ordering of directed edges identifying edge weights with `EuclideanSpace ℝ (Fin edgeCount)`.
  -/
  edgeEquiv : {e : V × V // graph.Adj e.1 e.2} ≃ Fin edgeCount

namespace AcyclicNetwork

section AcyclicEval

variable {V : Type*} [Fintype V] [DecidableEq V] {nIn nOut edgeCount : ℕ}

/-- Every acyclic network is loopless. -/
theorem irrefl (net : AcyclicNetwork V nIn nOut edgeCount) (v : V) : ¬ net.graph.Adj v v :=
  net.acyclic.isLoopless v

/-- Well-foundedness of `net.graph.Adj` for topological forward induction. -/
theorem wf_adj (net : AcyclicNetwork V nIn nOut edgeCount) : WellFounded net.graph.Adj := by
  have : IsStrictOrder V (Relation.TransGen net.graph.Adj) :=
    net.acyclic.isStrictOrder_transGen
  exact Subrelation.wf Relation.TransGen.single
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen net.graph.Adj))

/-- Well-foundedness of `Function.swap net.graph.Adj` for reverse topological induction. -/
theorem wf_swap_adj (net : AcyclicNetwork V nIn nOut edgeCount) :
    WellFounded (Function.swap net.graph.Adj) := by
  have : IsStrictOrder V (Relation.TransGen net.graph.reverse.Adj) :=
    net.acyclic.reverse.isStrictOrder_transGen
  exact Subrelation.wf Relation.TransGen.single
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen net.graph.reverse.Adj))

/-- Membership of `v` in `Set.range net.inputs` is equivalent to `net.graph.IsSource v`. -/
theorem mem_range_inputs_iff (net : AcyclicNetwork V nIn nOut edgeCount) {v : V} :
    v ∈ Set.range net.inputs ↔ net.graph.IsSource v := by
  rw [net.inputs_eq, mem_digraphInputVertices_iff]

/-- Membership of `v` in `Set.range net.outputs` is equivalent to `net.graph.IsSink v`. -/
theorem mem_range_outputs_iff (net : AcyclicNetwork V nIn nOut edgeCount) {v : V} :
    v ∈ Set.range net.outputs ↔ net.graph.IsSink v := by
  rw [net.outputs_eq, mem_digraphOutputVertices_iff]

/-- Output vertices of an acyclic network are never input vertices. -/
theorem notMem_range_inputs_of_mem_range_outputs (net : AcyclicNetwork V nIn nOut edgeCount)
    {v : V} (hv : v ∈ Set.range net.outputs) : v ∉ Set.range net.inputs :=
  Set.disjoint_right.mp net.disjoint_io hv

/-- Input vertices of an acyclic network are never output vertices. -/
theorem notMem_range_outputs_of_mem_range_inputs (net : AcyclicNetwork V nIn nOut edgeCount)
    {v : V} (hv : v ∈ Set.range net.inputs) : v ∉ Set.range net.outputs :=
  Set.disjoint_left.mp net.disjoint_io hv

/-- Set of hidden vertices `V \ (V_in ∪ V_out)` of an acyclic network. -/
def hiddenVertices (net : AcyclicNetwork V nIn nOut edgeCount) : Set V :=
  {v : V | v ∉ Set.range net.inputs ∧ v ∉ Set.range net.outputs}

/-- Definitional characterization of `AcyclicNetwork.hiddenVertices`. -/
@[simp]
theorem mem_hiddenVertices_iff (net : AcyclicNetwork V nIn nOut edgeCount) (v : V) :
    v ∈ net.hiddenVertices ↔ v ∉ Set.range net.inputs ∧ v ∉ Set.range net.outputs :=
  Iff.rfl

/-- Node value `z(v)` computed by forward propagation on an acyclic neural network (`eq-forward-G`).
-/
noncomputable def nodeValue (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount)) :
    V → ℝ :=
  (wf_adj net).fix fun v rec ↦
    @dite ℝ (v ∈ Set.range net.inputs) (Classical.propDecidable _)
      (fun hvIn ↦ x hvIn.choose)
      (fun _ ↦
        let weightedSum : ℝ :=
          ∑ u : V, @dite ℝ (net.graph.Adj u v) (Classical.propDecidable _)
            (fun h ↦ Λ (net.edgeEquiv ⟨(u, v), h⟩) * rec u h)
            (fun _ ↦ 0)
        @dite ℝ (v ∈ Set.range net.outputs) (Classical.propDecidable _)
          (fun _ ↦ weightedSum)
          (fun _ ↦ net.act v weightedSum))

private lemma nodeValue_eq_fix (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount)) (v : V) :
    net.nodeValue x Λ v =
      @dite ℝ (v ∈ Set.range net.inputs) (Classical.propDecidable _)
        (fun hvIn ↦ x hvIn.choose)
        (fun _ ↦
          let weightedSum : ℝ :=
            ∑ u : V, @dite ℝ (net.graph.Adj u v) (Classical.propDecidable _)
              (fun h ↦ Λ (net.edgeEquiv ⟨(u, v), h⟩) * net.nodeValue x Λ u)
              (fun _ ↦ 0)
          @dite ℝ (v ∈ Set.range net.outputs) (Classical.propDecidable _)
            (fun _ ↦ weightedSum)
            (fun _ ↦ net.act v weightedSum)) :=
  WellFounded.fix_eq (wf_adj net) _ v

/-- Forward value at an input vertex `net.inputs i` equals `x i` (``, first
clause). -/
@[simp]
theorem nodeValue_input (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    (i : Fin nIn) :
    net.nodeValue x Λ (net.inputs i) = x i := by
  rw [nodeValue_eq_fix]
  have hmem : net.inputs i ∈ Set.range net.inputs := ⟨i, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hmem)]
  exact congrArg x (net.inputs.injective hmem.choose_spec)

/-- Forward value at an output vertex `v ∈ Set.range net.outputs` (``, third
clause). -/
theorem nodeValue_output (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    {v : V} (hvOut : v ∈ Set.range net.outputs) :
    net.nodeValue x Λ v =
      ∑ u : V, @dite ℝ (net.graph.Adj u v) (Classical.propDecidable _)
        (fun h ↦ Λ (net.edgeEquiv ⟨(u, v), h⟩) * net.nodeValue x Λ u)
        (fun _ ↦ 0) := by
  have hvIn : v ∉ Set.range net.inputs := net.notMem_range_inputs_of_mem_range_outputs hvOut
  rw [nodeValue_eq_fix, dite_eq_right_of_eq_false (eq_false hvIn),
    dite_eq_left_of_eq_true (eq_true hvOut)]

/-- Forward value at a hidden vertex `v ∈ net.hiddenVertices` (``, second
clause). -/
theorem nodeValue_hidden (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    {v : V} (hv : v ∈ net.hiddenVertices) :
    net.nodeValue x Λ v =
      net.act v (∑ u : V, @dite ℝ (net.graph.Adj u v) (Classical.propDecidable _)
        (fun h ↦ Λ (net.edgeEquiv ⟨(u, v), h⟩) * net.nodeValue x Λ u)
        (fun _ ↦ 0)) := by
  rw [nodeValue_eq_fix, dite_eq_right_of_eq_false (eq_false hv.1),
    dite_eq_right_of_eq_false (eq_false hv.2)]

/-- Forward propagation map `F(x, Λ)` of an acyclic neural network, evaluated at the ordered
output vertices. -/
noncomputable def eval (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount)) :
    EuclideanSpace ℝ (Fin nOut) :=
  WithLp.toLp 2 fun j : Fin nOut ↦ net.nodeValue x Λ (net.outputs j)

/-- Definitional unfolding of `AcyclicNetwork.eval` at coordinate `j`. -/
@[simp]
theorem eval_apply (net : AcyclicNetwork V nIn nOut edgeCount)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    (j : Fin nOut) :
    net.eval x Λ j = net.nodeValue x Λ (net.outputs j) := by rfl

/-- Vertex height `h(v)` on an acyclic network (`digraphHeight net.graph`). -/
noncomputable def vertexHeight (net : AcyclicNetwork V nIn nOut edgeCount) : V → ℕ :=
  digraphHeight net.graph

/-- Definitional unfolding of `AcyclicNetwork.vertexHeight`. -/
theorem vertexHeight_def (net : AcyclicNetwork V nIn nOut edgeCount) (v : V) :
    net.vertexHeight v = digraphHeight net.graph v := by rfl

/-- Vertex depth `d(v)` on an acyclic network (`digraphDepth net.graph`). -/
noncomputable def vertexDepth (net : AcyclicNetwork V nIn nOut edgeCount) : V → ℕ :=
  digraphDepth net.graph

/-- Definitional unfolding of `AcyclicNetwork.vertexDepth`. -/
theorem vertexDepth_def (net : AcyclicNetwork V nIn nOut edgeCount) (v : V) :
    net.vertexDepth v = digraphDepth net.graph v := by rfl

/-- Height `h(v)` of an output vertex is `0`. -/
@[simp]
theorem vertexHeight_output (net : AcyclicNetwork V nIn nOut edgeCount) {v : V}
    (hv : v ∈ Set.range net.outputs) :
    net.vertexHeight v = 0 := by
  rw [vertexHeight_def, digraphHeight_eq_zero_iff net.acyclic]
  exact (net.mem_range_outputs_iff).mp hv

/-- Characterization of height-`0` vertices as output vertices. -/
theorem vertexHeight_eq_zero_iff (net : AcyclicNetwork V nIn nOut edgeCount) {v : V} :
    net.vertexHeight v = 0 ↔ v ∈ Set.range net.outputs := by
  rw [vertexHeight_def, digraphHeight_eq_zero_iff net.acyclic, net.mem_range_outputs_iff]

/-- Depth `d(v)` of an input vertex is `0`. -/
@[simp]
theorem vertexDepth_input (net : AcyclicNetwork V nIn nOut edgeCount) {v : V}
    (hv : v ∈ Set.range net.inputs) :
    net.vertexDepth v = 0 := by
  rw [vertexDepth_def, digraphDepth_eq_zero_iff net.acyclic]
  exact (net.mem_range_inputs_iff).mp hv

/-- Edge monotonicity for height: `net.vertexHeight w + 1 ≤ net.vertexHeight v` along `v → w`. -/
theorem vertexHeight_adj_add_one_le (net : AcyclicNetwork V nIn nOut edgeCount) {v w : V}
    (hvw : net.graph.Adj v w) : net.vertexHeight w + 1 ≤ net.vertexHeight v :=
  digraphHeight_adj_add_one_le net.acyclic hvw

/-- Edge monotonicity for depth: `net.vertexDepth v + 1 ≤ net.vertexDepth w` along `v → w`. -/
theorem vertexDepth_adj_add_one_le (net : AcyclicNetwork V nIn nOut edgeCount) {v w : V}
    (hvw : net.graph.Adj v w) : net.vertexDepth v + 1 ≤ net.vertexDepth w :=
  digraphDepth_adj_add_one_le net.acyclic hvw

/-- Graph height `H(G) = max {h(v) | v ∈ V}` of an acyclic neural network (`lemma-d-h-consecutive`).
-/
noncomputable def height (net : AcyclicNetwork V nIn nOut edgeCount) : ℕ :=
  Finset.univ.sup net.vertexHeight

/-- Definitional unfolding of `AcyclicNetwork.height`. -/
theorem height_def (net : AcyclicNetwork V nIn nOut edgeCount) :
    net.height = Finset.univ.sup net.vertexHeight := by rfl

/-- Agreement between `AcyclicNetwork.height` and `digraphGraphHeight net.graph` when `V` is
nonempty. -/
theorem height_eq_digraphGraphHeight [Nonempty V]
    (net : AcyclicNetwork V nIn nOut edgeCount) :
    net.height = digraphGraphHeight net.graph := by
  rw [height_def, digraphGraphHeight_def]
  exact (Finset.sup'_eq_sup Finset.univ_nonempty (digraphHeight net.graph)).symm

/-- Every vertex height is bounded by `net.height`. -/
theorem vertexHeight_le_height (net : AcyclicNetwork V nIn nOut edgeCount) (v : V) :
    net.vertexHeight v ≤ net.height :=
  Finset.le_sup (f := net.vertexHeight) (Finset.mem_univ v)

/-- Whenever `0 < edgeCount`, the network has at least one directed edge and therefore positive
graph height `1 ≤ net.height`. -/
theorem one_le_height_of_edgeCount_pos (net : AcyclicNetwork V nIn nOut edgeCount)
    (he : 0 < edgeCount) : 1 ≤ net.height := by
  let e := net.edgeEquiv.symm ⟨0, he⟩
  have h1 := net.vertexHeight_adj_add_one_le e.2
  have h2 := net.vertexHeight_le_height e.1.1
  omega

end AcyclicEval

section ChainNetwork

private def chainDigraph (l : ℕ) : Digraph (Fin (l + 2)) where
  Adj u v := v.1 + 1 = u.1

private lemma chainDigraph_acyclic (l : ℕ) : (chainDigraph l).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have hlt : ∀ {a b : Fin (l + 2)},
      Relation.TransGen (chainDigraph l).Adj a b → b.1 < a.1 := by
    intro a b hab
    induction hab with
    | single h => simp [chainDigraph] at h; omega
    | tail _ h ih => simp [chainDigraph] at h; omega
  intro v hv
  exact Nat.lt_irrefl v.1 (hlt hv)

/-- Single-width `l`-hidden-layer feed-forward network realized as an acyclic neural network on the
directed chain digraph `Fin (l + 2)` (`l + 1 → l → … → 0`). -/
def ofChain (l : ℕ) (σ : Fin l → ℝ → ℝ) : AcyclicNetwork (Fin (l + 2)) 1 1 (l + 1) where
  graph := chainDigraph l
  acyclic := chainDigraph_acyclic l
  inputs := ⟨fun _ ↦ Fin.last (l + 1), fun _ _ _ ↦ Subsingleton.elim _ _⟩
  outputs := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  inputs_eq := by
    ext v
    simp only [Set.mem_range, Fin.exists_fin_one, mem_digraphInputVertices_iff,
      Digraph.isSource_iff, chainDigraph]
    change Fin.last (l + 1) = v ↔ ∀ u : Fin (l + 2), ¬ v.1 + 1 = u.1
    constructor
    · rintro rfl u h
      have hu : u.1 < l + 2 := u.isLt
      have hlast : (Fin.last (l + 1)).1 = l + 1 := Fin.val_last (l + 1)
      omega
    · intro h
      by_contra hne
      have hv : v.1 < l + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.1 v.isLt)
        (fun eq ↦ hne (Fin.ext (by simpa [Fin.val_last] using eq.symm)))
      exact h ⟨v.1 + 1, by omega⟩ rfl
  outputs_eq := by
    ext v
    simp only [Set.mem_range, Fin.exists_fin_one, mem_digraphOutputVertices_iff,
      Digraph.isSink_iff, chainDigraph]
    change (0 : Fin (l + 2)) = v ↔ ∀ w : Fin (l + 2), ¬ w.1 + 1 = v.1
    constructor
    · rintro rfl w h
      have hzero : (0 : Fin (l + 2)).1 = 0 := rfl
      omega
    · intro h
      by_contra hne
      have hv : 0 < v.1 := Nat.pos_of_ne_zero (fun eq ↦ hne (Fin.ext eq.symm))
      exact h ⟨v.1 - 1, by omega⟩ (by dsimp; omega)
  disjoint_io := by
    rw [Set.disjoint_left]
    rintro v ⟨_, rfl⟩ ⟨_, h0⟩
    have hval := congrArg Fin.val h0
    change 0 = l + 1 at hval
    omega
  act v := if hv : 0 < v.1 ∧ v.1 ≤ l then σ ⟨v.1 - 1, by omega⟩ else id
  edgeEquiv :=
    { toFun := fun ⟨(u, _), h⟩ ↦ ⟨l + 1 - u.1, by simp [chainDigraph] at h; omega⟩
      invFun := fun i ↦ ⟨(⟨l + 1 - i.1, by omega⟩, ⟨l - i.1, by omega⟩), by
        simp [chainDigraph]; omega⟩
      left_inv := fun ⟨(u, v), h⟩ ↦ by
        simp [chainDigraph] at h
        ext <;> simp <;> omega
      right_inv := fun i ↦ by ext; simp; omega }

private lemma ofChain_graph_adj {l : ℕ} {σ : Fin l → ℝ → ℝ} {u v : Fin (l + 2)} :
    (ofChain l σ).graph.Adj u v ↔ v.1 + 1 = u.1 := Iff.rfl

private lemma ofChain_inputs_apply (l : ℕ) (σ : Fin l → ℝ → ℝ) (i : Fin 1) :
    (ofChain l σ).inputs i = Fin.last (l + 1) := rfl

private lemma ofChain_outputs_apply (l : ℕ) (σ : Fin l → ℝ → ℝ) (i : Fin 1) :
    (ofChain l σ).outputs i = 0 := rfl

private lemma ofChain_act_apply {l : ℕ} (σ : Fin l → ℝ → ℝ) {k : ℕ} (hk1 : 0 < k) (hk2 : k ≤ l) :
    (ofChain l σ).act ⟨k, by omega⟩ = σ ⟨k - 1, by omega⟩ := by
  change (if hv : 0 < k ∧ k ≤ l then σ ⟨k - 1, by omega⟩ else id) = σ ⟨k - 1, by omega⟩
  rw [dite_eq_left_of_eq_true (eq_true ⟨hk1, hk2⟩)]

/-- Definitional formula for vertex activations of `AcyclicNetwork.ofChain`. -/
theorem ofChain_act (l : ℕ) (σ : Fin l → ℝ → ℝ) (v : Fin (l + 2)) :
    (ofChain l σ).act v = if hv : 0 < v.1 ∧ v.1 ≤ l then σ ⟨v.1 - 1, by omega⟩ else id := by
  rfl

private lemma ofChain_edgeEquiv_apply {l : ℕ} (σ : Fin l → ℝ → ℝ) {u v : Fin (l + 2)}
    (h : (ofChain l σ).graph.Adj u v) :
    ((ofChain l σ).edgeEquiv ⟨(u, v), h⟩).1 = l + 1 - u.1 := rfl

/-- Hidden vertices of `ofChain l σ` are precisely indices `1 ≤ v.1 ≤ l`. -/
theorem ofChain_hiddenVertices (l : ℕ) (σ : Fin l → ℝ → ℝ) (v : Fin (l + 2)) :
    v ∈ (ofChain l σ).hiddenVertices ↔ 0 < v.1 ∧ v.1 ≤ l := by
  simp only [AcyclicNetwork.mem_hiddenVertices_iff, Set.mem_range, Fin.exists_fin_one,
    ofChain_inputs_apply, ofChain_outputs_apply]
  constructor
  · rintro ⟨h1, h2⟩
    have hv0 : v.1 ≠ 0 := fun eq ↦ h2 (Fin.ext (by simp [eq]))
    have hvl : v.1 ≠ l + 1 := fun eq ↦ h1 (Fin.ext (by simp [eq]))
    have hvlt : v.1 < l + 2 := v.isLt
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨fun eq ↦ by have h := congrArg Fin.val eq; simp at h; omega,
      fun eq ↦ by have h := congrArg Fin.val eq; simp at h; omega⟩

private lemma ofChain_nodeValue_succ {l : ℕ} (σ : Fin l → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (Λ : EuclideanSpace ℝ (Fin (l + 1)))
    (k : ℕ) (hk : k + 1 < l + 2) (hkpos : 0 < k) :
    (ofChain l σ).nodeValue x Λ ⟨k, by omega⟩ =
      (ofChain l σ).act ⟨k, by omega⟩
        (Λ ⟨l - k, by omega⟩ * (ofChain l σ).nodeValue x Λ ⟨k + 1, hk⟩) := by
  have hhid : (⟨k, by omega⟩ : Fin (l + 2)) ∈ (ofChain l σ).hiddenVertices :=
    (ofChain_hiddenVertices l σ ⟨k, by omega⟩).2 ⟨hkpos, by change k ≤ l; omega⟩
  rw [AcyclicNetwork.nodeValue_hidden _ _ _ hhid]
  let u₀ : Fin (l + 2) := ⟨k + 1, hk⟩
  have hsum : (∑ u : Fin (l + 2),
      @dite ℝ ((ofChain l σ).graph.Adj u ⟨k, by omega⟩) (Classical.propDecidable _)
        (fun h ↦ Λ ((ofChain l σ).edgeEquiv ⟨(u, ⟨k, by omega⟩), h⟩) *
          (ofChain l σ).nodeValue x Λ u)
        (fun _ ↦ 0)) =
      Λ ⟨l - k, by omega⟩ * (ofChain l σ).nodeValue x Λ u₀ := by
    rw [Finset.sum_eq_single u₀]
    · have hadj : (ofChain l σ).graph.Adj u₀ ⟨k, by omega⟩ := rfl
      rw [dite_eq_left_of_eq_true (eq_true hadj)]
      have hidx : (ofChain l σ).edgeEquiv ⟨(u₀, ⟨k, by omega⟩), hadj⟩ = ⟨l - k, by omega⟩ := by
        ext
        rw [ofChain_edgeEquiv_apply]
        change l + 1 - (k + 1) = l - k
        omega
      rw [hidx]
    · intro u _ hne
      have hnadj : ¬ (ofChain l σ).graph.Adj u ⟨k, by omega⟩ := by
        intro h
        apply hne
        ext
        exact h.symm
      rw [dite_eq_right_of_eq_false (eq_false hnadj)]
    · intro h
      exact absurd (Finset.mem_univ u₀) h
  rw [hsum]

private lemma ofChain_nodeValue_zero {l : ℕ} (σ : Fin l → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (Λ : EuclideanSpace ℝ (Fin (l + 1))) :
    (ofChain l σ).nodeValue x Λ 0 =
      Λ ⟨l, Nat.lt_succ_self l⟩ * (ofChain l σ).nodeValue x Λ ⟨1, by omega⟩ := by
  have hvOut : (0 : Fin (l + 2)) ∈ Set.range (ofChain l σ).outputs := ⟨0, rfl⟩
  rw [AcyclicNetwork.nodeValue_output _ _ _ hvOut]
  let u₀ : Fin (l + 2) := ⟨1, by omega⟩
  rw [Finset.sum_eq_single u₀]
  · have hadj : (ofChain l σ).graph.Adj u₀ 0 := rfl
    rw [dite_eq_left_of_eq_true (eq_true hadj)]
    have hidx : (ofChain l σ).edgeEquiv ⟨(u₀, 0), hadj⟩ = ⟨l, Nat.lt_succ_self l⟩ := by
      ext
      rw [ofChain_edgeEquiv_apply]
      have hu₀ : u₀.1 = 1 := rfl
      rw [hu₀]
      simp
    rw [hidx]
  · intro u _ hne
    have hnadj : ¬ (ofChain l σ).graph.Adj u 0 := by
      intro h
      apply hne
      ext
      exact h.symm
    rw [dite_eq_right_of_eq_false (eq_false hnadj)]
  · intro h
    exact absurd (Finset.mem_univ u₀) h

private lemma chainDigraph_arrowWalk_length_add {l : ℕ} (σ : Fin l → ℝ → ℝ) :
    ∀ {u w : Fin (l + 2)} (p : TauCeti.ArrowWalk (ofChain l σ).graph.AdjHom u w),
      @Quiver.Path.length (Fin (l + 2)) ⟨(ofChain l σ).graph.AdjHom⟩ u w p + w.1 = u.1 := by
  intro u w p
  induction p with
  | nil => simp
  | @cons x y p' e ih =>
    have hadj : y.1 + 1 = x.1 := ofChain_graph_adj.mp e.down
    have hlen : @Quiver.Path.length (Fin (l + 2)) ⟨(ofChain l σ).graph.AdjHom⟩ u y
        (@Quiver.Path.cons (Fin (l + 2)) ⟨(ofChain l σ).graph.AdjHom⟩ u x y p' e) =
        @Quiver.Path.length (Fin (l + 2)) ⟨(ofChain l σ).graph.AdjHom⟩ u x p' + 1 :=
      @Quiver.Path.length_cons (Fin (l + 2)) ⟨(ofChain l σ).graph.AdjHom⟩ u x y p' e
    change @Quiver.Path.length (Fin (l + 2)) ⟨(ofChain l σ).graph.AdjHom⟩ u y
        (@Quiver.Path.cons (Fin (l + 2)) ⟨(ofChain l σ).graph.AdjHom⟩ u x y p' e) + y.1 = u.1
    omega

/-- Vertex height on the chain network `ofChain l σ` equals the vertex index. -/
@[simp]
theorem ofChain_vertexHeight (l : ℕ) (σ : Fin l → ℝ → ℝ) (v : Fin (l + 2)) :
    (ofChain l σ).vertexHeight v = v.1 := by
  apply le_antisymm
  · obtain ⟨w, p, hp, -⟩ := exists_arrowWalk_length_eq_digraphHeight (ofChain l σ).acyclic v
    have hlen := chainDigraph_arrowWalk_length_add σ p
    have hp' : @Quiver.Path.length (Fin (l + 2)) ⟨(ofChain l σ).graph.AdjHom⟩ v w p =
        digraphHeight (ofChain l σ).graph v := hp
    rw [vertexHeight_def]
    omega
  · obtain ⟨k, hk⟩ := v
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hadj : (ofChain l σ).graph.Adj ⟨k + 1, hk⟩ ⟨k, by omega⟩ := rfl
      have hstep := vertexHeight_adj_add_one_le (ofChain l σ) hadj
      have ih' := ih (by omega)
      change (ofChain l σ).vertexHeight ⟨k, by omega⟩ + 1 ≤
        (ofChain l σ).vertexHeight ⟨k + 1, hk⟩ at hstep
      change k ≤ (ofChain l σ).vertexHeight ⟨k, by omega⟩ at ih'
      change k + 1 ≤ (ofChain l σ).vertexHeight ⟨k + 1, hk⟩
      omega

/-- Graph height of `ofChain l σ` equals `l + 1`. -/
@[simp]
theorem ofChain_height (l : ℕ) (σ : Fin l → ℝ → ℝ) :
    (ofChain l σ).height = l + 1 := by
  rw [height_def]
  apply le_antisymm
  · exact Finset.sup_le fun v _ ↦ by
      rw [ofChain_vertexHeight]
      exact Nat.lt_succ_iff.1 v.isLt
  · have hle := Finset.le_sup (f := (ofChain l σ).vertexHeight)
      (Finset.mem_univ (Fin.last (l + 1)))
    simpa [ofChain_vertexHeight] using hle

/-- Forward evaluation of `ofChain 1 σ` equals that of `FeedForwardNetwork.singleWidth 1 σ`. -/
@[simp]
theorem ofChain_eval_one (σ : Fin 1 → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (Λ : EuclideanSpace ℝ (Fin 2)) :
    (ofChain 1 σ).eval x Λ = (FeedForwardNetwork.singleWidth 1 σ).eval x Λ := by
  ext i
  rw [Subsingleton.elim i 0, AcyclicNetwork.eval_apply]
  change (ofChain 1 σ).nodeValue x Λ 0 = _
  rw [ofChain_nodeValue_zero, ofChain_nodeValue_succ _ _ _ 1 (by omega) (by omega)]
  have hin : (⟨2, by omega⟩ : Fin 3) = (ofChain 1 σ).inputs 0 := rfl
  rw [hin, AcyclicNetwork.nodeValue_input, ofChain_act_apply σ (by omega) (by omega)]
  rw [FeedForwardNetwork.singleWidth_eval_one]
  rfl

/-- Forward evaluation of `ofChain 2 σ` equals that of `FeedForwardNetwork.singleWidth 2 σ`. -/
@[simp]
theorem ofChain_eval_two (σ : Fin 2 → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (Λ : EuclideanSpace ℝ (Fin 3)) :
    (ofChain 2 σ).eval x Λ = (FeedForwardNetwork.singleWidth 2 σ).eval x Λ := by
  ext i
  rw [Subsingleton.elim i 0, AcyclicNetwork.eval_apply]
  change (ofChain 2 σ).nodeValue x Λ 0 = _
  rw [ofChain_nodeValue_zero, ofChain_nodeValue_succ _ _ _ 1 (by omega) (by omega),
    ofChain_nodeValue_succ _ _ _ 2 (by omega) (by omega)]
  have hin : (⟨3, by omega⟩ : Fin 4) = (ofChain 2 σ).inputs 0 := rfl
  rw [hin, AcyclicNetwork.nodeValue_input,
    ofChain_act_apply σ (by omega) (by omega), ofChain_act_apply σ (by omega) (by omega)]
  rw [FeedForwardNetwork.singleWidth_eval_two]
  rfl

end ChainNetwork

end AcyclicNetwork

end Papers.arxiv_2104_00539
