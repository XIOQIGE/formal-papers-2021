module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Papers.arxiv_2101_01302.NeuralNetworkPower

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Zhang, Kanapathippillai Cumanan,
   Jeyarajan Thiyagalingam, Yanqun Tang, Wei Wang, Zhiguo Ding, Octavia A. Dobre, "Exploiting
   Deep Learning for Secure Transmission in an Underlay Cognitive Radio Network",
   arXiv:2101.01302 (v1), https://arxiv.org/abs/2101.01302. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Feedforward Neural Network Calculus and Chain-Rule Backpropagation

This module formalizes the indexed feedforward neural network evaluation and chain-rule
backpropagation gradient derivation from Section IV (Proposition 3, Eqs. (24)--(29)) and
Appendix C (Eqs. (46)--(53)) of `arXiv:2101.01302v1`:

1. **Off-Zero ReLU Differentiability**:
   defines the indicator derivative `reluDeriv` and proves `HasDerivAt` for
   `NeuralNetwork.relu` on `(0, ∞)` (`hasDerivAt_relu_of_pos`), `(-∞, 0)`
   (`hasDerivAt_relu_of_neg`), and `ℝ \ {0}` (`hasDerivAt_relu_of_ne_zero`).
2. **Indexed Feedforward Architecture and ANN Realization Bridge**:
   defines `LayerParams L dims`, forward pre-activations `forwardPre`, post-activations
   `forwardAct`, linear output readout `forwardFinal`, layer tail `tail`, conversion `toANN`
   into `NeuralNetwork.ANN` with exact realization agreement `realize_toANN`, and bridges
   `batchMseLoss` to `mseLoss` (`Statistics.sampleMSE`) and `evalPowerANN` /
   `makeSectionVPowerANN` (`batchMseLoss_eq_mseLoss`, `batchMseLoss_eq_mseLoss_evalPowerANN`).
3. **Backward Sensitivity Recursion and Chain-Rule Gradients**:
   defines recursive per-sample sensitivities `sampleDelta` and batch-averaged sensitivities
   `batchDelta`, single-sample and batch MSE losses `sampleLoss` and `batchMseLoss`,
   single-entry parameter perturbation maps `updateWeight` and `updateBias`, suffix forward
   evaluation `forwardFromPre`, exact `HasDerivAt` gradient theorems for pre-activations
   (`hasDerivAt_sampleLoss_preAct`), weights (`hasDerivAt_sampleLoss_weight`,
   `hasDerivAt_batchMseLoss_weight`, `hasDerivAt_relu_batchMseLoss_weight`), and biases
   (`hasDerivAt_sampleLoss_bias`, `hasDerivAt_batchMseLoss_bias`,
   `hasDerivAt_relu_batchMseLoss_bias`) for nonempty batches (`0 < M`), plus a counterexample
   `prop3_double_avg_counterexample` to double-counting `1 / M` in Proposition 3.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_01302.reluDeriv`,
  `Papers.arxiv_2101_01302.reluDeriv_def`,
  `Papers.arxiv_2101_01302.hasDerivAt_relu_of_pos`,
  `Papers.arxiv_2101_01302.hasDerivAt_relu_of_neg`,
  `Papers.arxiv_2101_01302.hasDerivAt_relu_of_ne_zero`: ReLU off-zero differentiability.
* `Papers.arxiv_2101_01302.LayerParams`,
  `Papers.arxiv_2101_01302.LayerParams.forwardAct`,
  `Papers.arxiv_2101_01302.LayerParams.forwardAct_def`,
  `Papers.arxiv_2101_01302.LayerParams.forwardPre`,
  `Papers.arxiv_2101_01302.LayerParams.forwardPre_def`,
  `Papers.arxiv_2101_01302.LayerParams.forwardFinal`,
  `Papers.arxiv_2101_01302.LayerParams.forwardFinal_def`,
  `Papers.arxiv_2101_01302.LayerParams.tail`,
  `Papers.arxiv_2101_01302.LayerParams.tail_def`,
  `Papers.arxiv_2101_01302.LayerParams.toANN`,
  `Papers.arxiv_2101_01302.LayerParams.toANN_def`,
  `Papers.arxiv_2101_01302.LayerParams.realize_toANN`,
  `Papers.arxiv_2101_01302.LayerParams.batchMseLoss_eq_mseLoss`,
  `Papers.arxiv_2101_01302.LayerParams.batchMseLoss_eq_mseLoss_evalPowerANN`: indexed `L`-layer
  feedforward network and bridges to `NeuralNetwork.ANN`, `evalPowerANN`, and `mseLoss`.
* `Papers.arxiv_2101_01302.LayerParams.sampleDelta`,
  `Papers.arxiv_2101_01302.LayerParams.sampleDelta_def`,
  `Papers.arxiv_2101_01302.LayerParams.sampleDelta_last`,
  `Papers.arxiv_2101_01302.LayerParams.sampleDelta_succ`,
  `Papers.arxiv_2101_01302.LayerParams.batchDelta`,
  `Papers.arxiv_2101_01302.LayerParams.batchDelta_def`,
  `Papers.arxiv_2101_01302.LayerParams.sampleLoss`,
  `Papers.arxiv_2101_01302.LayerParams.sampleLoss_def`,
  `Papers.arxiv_2101_01302.LayerParams.batchMseLoss`,
  `Papers.arxiv_2101_01302.LayerParams.batchMseLoss_def`,
  `Papers.arxiv_2101_01302.LayerParams.updateWeight`,
  `Papers.arxiv_2101_01302.LayerParams.updateWeight_def`,
  `Papers.arxiv_2101_01302.LayerParams.updateBias`,
  `Papers.arxiv_2101_01302.LayerParams.updateBias_def`,
  `Papers.arxiv_2101_01302.LayerParams.forwardFromPre`,
  `Papers.arxiv_2101_01302.LayerParams.forwardFromPre_def`,
  `Papers.arxiv_2101_01302.LayerParams.lossFromPre`,
  `Papers.arxiv_2101_01302.LayerParams.lossFromPre_def`: backpropagation recursion and loss
  perturbation API.
* `Papers.arxiv_2101_01302.LayerParams.hasDerivAt_sampleLoss_preAct`,
  `Papers.arxiv_2101_01302.LayerParams.hasDerivAt_sampleLoss_weight`,
  `Papers.arxiv_2101_01302.LayerParams.hasDerivAt_sampleLoss_bias`,
  `Papers.arxiv_2101_01302.LayerParams.hasDerivAt_batchMseLoss_weight`,
  `Papers.arxiv_2101_01302.LayerParams.hasDerivAt_batchMseLoss_bias`,
  `Papers.arxiv_2101_01302.LayerParams.hasDerivAt_relu_batchMseLoss_weight`,
  `Papers.arxiv_2101_01302.LayerParams.hasDerivAt_relu_batchMseLoss_bias`,
  `Papers.arxiv_2101_01302.LayerParams.prop3_double_avg_counterexample`: chain-rule
  backpropagation gradient theorems and `1 / M` scaling counterexample.

## Source correspondence

* Section IV (`z^{(l+1)}`, `a^{(l+1)}`, Eqs. (24)--(25)): `LayerParams`, `forwardPre`,
  `forwardAct`, `forwardFinal`, `toANN`, `realize_toANN`, `batchMseLoss_eq_mseLoss`,
  `batchMseLoss_eq_mseLoss_evalPowerANN`.
* Section IV (`proposition:bp_proof`, Eqs. (28)--(29)) and Appendix C (`proof_of_propositio1`,
  Eqs. (46)--(53)): `reluDeriv`, `hasDerivAt_relu_of_ne_zero`, `sampleDelta`, `sampleDelta_last`,
  `sampleDelta_succ`, `batchDelta`, `hasDerivAt_sampleLoss_preAct`,
  `hasDerivAt_sampleLoss_weight`, `hasDerivAt_sampleLoss_bias`, `hasDerivAt_batchMseLoss_weight`,
  `hasDerivAt_batchMseLoss_bias`, `prop3_double_avg_counterexample`.

## Formalization Notes

* In Section IV (`proposition:bp_proof`, Eqs. (28)--(29), lines 404--407) and Appendix C
  (Eqs. (49)--(53), lines 822--838), defining `δ_m^(l+1) = ∂J / ∂z_m^(l+1)` with respect to the
  `1 / M`-averaged batch loss `J = (1 / M) ∑_m J_m` already incorporates the `1 / M` normalization,
  so retaining an explicit `1 / M` in front of `∑_m δ_m^(l+1) (a_m^(l))^T` double-counts `1 / M`
  (`prop3_double_avg_counterexample`); equivalently, `hasDerivAt_batchMseLoss_weight` and
  `hasDerivAt_batchMseLoss_bias` establish the exact gradient formulas with per-sample sensitivity
  `sampleDelta` and batch-averaged sensitivity `batchDelta`.
-/

@[expose] public section

namespace Papers.arxiv_2101_01302

/-! ### Off-Zero ReLU Differentiability -/

/-- Off-zero derivative of `NeuralNetwork.relu`: `1` on `(0, ∞)` and `0` on `(-∞, 0]`. -/
noncomputable def reluDeriv (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

/-- Definitional unfolding lemma for `reluDeriv`. -/
theorem reluDeriv_def (x : ℝ) : reluDeriv x = if 0 < x then 1 else 0 := rfl

/-- `NeuralNetwork.relu` has derivative `1` at every strictly positive point `0 < x`. -/
theorem hasDerivAt_relu_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt NeuralNetwork.relu 1 x := by
  refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  rw [NeuralNetwork.relu_def]
  exact max_eq_left hy.le

/-- `NeuralNetwork.relu` has derivative `0` at every strictly negative point `x < 0`. -/
theorem hasDerivAt_relu_of_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt NeuralNetwork.relu 0 x := by
  refine (hasDerivAt_const x 0).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
  rw [NeuralNetwork.relu_def]
  exact max_eq_right hy.le

/-- `NeuralNetwork.relu` has derivative `reluDeriv x` at every nonzero point `x ≠ 0`. -/
theorem hasDerivAt_relu_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt NeuralNetwork.relu (reluDeriv x) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [reluDeriv_def, ite_eq_right (not_lt.mpr hneg.le)]
    exact hasDerivAt_relu_of_neg hneg
  · rw [reluDeriv_def, ite_eq_left hpos]
    exact hasDerivAt_relu_of_pos hpos

/-! ### Indexed Feedforward Network Architecture and ANN Bridge -/

/-- Parameters `(W^(l), b^(l))_{l < L}` of an `L`-layer feedforward neural network with layer
dimensions `dims : Fin (L + 1) → ℕ`. -/
@[ext]
structure LayerParams (L : ℕ) (dims : Fin (L + 1) → ℕ) where
  /-- Weight matrix `W^(l)` mapping `ℝ^{dims l}` to `ℝ^{dims (l + 1)}`. -/
  weight : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ
  /-- Bias vector `b^(l) ∈ ℝ^{dims (l + 1)}`. -/
  bias : (l : Fin L) → Fin (dims l.succ) → ℝ

namespace LayerParams

/-- Recursive helper computing the post-activation vector at layer `k ≤ L`. -/
def forwardActAux {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) :
    (k : ℕ) → (hk : k ≤ L) → Fin (dims ⟨k, Nat.lt_succ_of_le hk⟩) → ℝ
  | 0, _, i => x (i.cast rfl)
  | k + 1, hk, i =>
    let prev := forwardActAux P act x k (Nat.le_of_succ_le hk)
    let l : Fin L := ⟨k, hk⟩
    act (((P.weight l).mulVec prev) i + P.bias l i)

/-- Post-activation vector `a^(k)` at layer index `k : Fin (L + 1)` under activation `act`. -/
def forwardAct {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) (k : Fin (L + 1)) : Fin (dims k) → ℝ :=
  forwardActAux P act x k.val (Nat.le_of_lt_succ k.isLt)

/-- Definitional unfolding lemma for `LayerParams.forwardAct`. -/
theorem forwardAct_def {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) (k : Fin (L + 1)) :
    P.forwardAct act x k = forwardActAux P act x k.val (Nat.le_of_lt_succ k.isLt) := rfl

/-- Pre-activation vector `z^(l+1) = W^(l) a^(l) + b^(l)` at layer `l : Fin L`. -/
def forwardPre {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) (l : Fin L) : Fin (dims l.succ) → ℝ :=
  (P.weight l).mulVec (P.forwardAct act x l.castSucc) + P.bias l

/-- Definitional unfolding lemma for `LayerParams.forwardPre`. -/
theorem forwardPre_def {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) (l : Fin L) :
    P.forwardPre act x l =
      (P.weight l).mulVec (P.forwardAct act x l.castSucc) + P.bias l := rfl

/-- Input-layer post-activation `a^(0)` equals the input vector `x`. -/
@[simp, grind =]
theorem forwardAct_zero {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) :
    P.forwardAct act x 0 = x := by
  ext i
  simp [forwardAct_def, forwardActAux]

/-- Post-activation recursion `a^(l+1) = act(z^(l+1))` at layer `l : Fin L`. -/
@[simp, grind =]
theorem forwardAct_succ {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) (l : Fin L) :
    P.forwardAct act x l.succ = NeuralNetwork.multidimAct act (P.forwardPre act x l) := by
  ext i
  simp [forwardAct_def, forwardActAux, forwardPre_def]

/-- Final network output vector in `ℝ^{dims L}` (linear readout without activation on the output
layer). -/
def forwardFinal {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) : Fin (dims (Fin.last L)) → ℝ :=
  match L with
  | 0 => fun i ↦ x (i.cast (congrArg dims (Fin.ext rfl)))
  | k + 1 => P.forwardPre act x (Fin.last k)

/-- Definitional unfolding lemma for `LayerParams.forwardFinal`. -/
theorem forwardFinal_def {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) :
    P.forwardFinal act x =
      match L with
      | 0 => fun i ↦ x (i.cast (congrArg dims (Fin.ext rfl)))
      | k + 1 => P.forwardPre act x (Fin.last k) := rfl

/-- Drop the first layer of an `(L + 1)`-layer parameter bundle. -/
def tail {L : ℕ} {dims : Fin (L + 2) → ℕ} (P : LayerParams (L + 1) dims) :
    LayerParams L (fun j ↦ dims j.succ) where
  weight l := P.weight l.succ
  bias l := P.bias l.succ

/-- Definitional unfolding lemma for `LayerParams.tail`. -/
theorem tail_def {L : ℕ} {dims : Fin (L + 2) → ℕ} (P : LayerParams (L + 1) dims) :
    P.tail = { weight := fun l ↦ P.weight l.succ, bias := fun l ↦ P.bias l.succ } := rfl

private lemma forwardAct_tail {L : ℕ} {dims : Fin (L + 2) → ℕ} (P : LayerParams (L + 1) dims)
    (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) (j : Fin (L + 1)) :
    P.tail.forwardAct act (P.forwardAct act x (Fin.succ 0)) j =
      P.forwardAct act x j.succ := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    have h0 : (⟨0, hj⟩ : Fin (L + 1)) = 0 := Fin.ext rfl
    rw [h0, forwardAct_zero]
  | succ j ih =>
    have hj' : j < L := Nat.succ_lt_succ_iff.mp hj
    let l : Fin L := ⟨j, hj'⟩
    have hcast : (⟨j + 1, hj⟩ : Fin (L + 1)) = l.succ := rfl
    rw [hcast, forwardAct_succ, forwardPre_def]
    have ih' := ih (Nat.lt_succ_of_lt hj')
    have hcast0 : (⟨j, Nat.lt_succ_of_lt hj'⟩ : Fin (L + 1)) = l.castSucc := rfl
    rw [hcast0] at ih'
    rw [ih']
    rfl

/-- Recursive helper converting `LayerParams L dims` into a `NeuralNetwork.ANNChain`. -/
def toANNChain :
    ∀ {L : ℕ} {dims : Fin (L + 1) → ℕ}, LayerParams L dims →
      NeuralNetwork.ANNChain (dims 0) (dims (Fin.last L))
  | 0, _, _ =>
    NeuralNetwork.ANNChain.single
      ⟨Matrix.of (fun i j ↦ if i.val = j.val then (1 : ℝ) else 0), 0⟩
  | 1, _, P => NeuralNetwork.ANNChain.single ⟨P.weight 0, P.bias 0⟩
  | _ + 2, _, P =>
    NeuralNetwork.ANNChain.cons ⟨P.weight 0, P.bias 0⟩ (toANNChain P.tail)

/-- Converts an indexed `LayerParams L dims` into a bundled `NeuralNetwork.ANN`. -/
def toANN {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims) : NeuralNetwork.ANN :=
  ⟨dims 0, dims (Fin.last L), P.toANNChain⟩

/-- Definitional unfolding lemma for `LayerParams.toANN`. -/
theorem toANN_def {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims) :
    P.toANN = ⟨dims 0, dims (Fin.last L), P.toANNChain⟩ := rfl

/-- Input dimension of `P.toANN`. -/
@[simp, grind =]
theorem inDim_toANN {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims) :
    P.toANN.inDim = dims 0 := rfl

/-- Output dimension of `P.toANN`. -/
@[simp, grind =]
theorem outDim_toANN {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims) :
    P.toANN.outDim = dims (Fin.last L) := rfl

private lemma realize_toANN_eq {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) :
    P.toANN.realize act x = P.toANNChain.realize act x :=
  NeuralNetwork.ANN.realize_mk (dims 0) (dims (Fin.last L)) P.toANNChain act x

/-- Realizing `P.toANN` under activation `act` agrees with `P.forwardFinal act`. -/
theorem realize_toANN {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) :
    P.toANN.realize act x = P.forwardFinal act x := by
  induction L with
  | zero =>
    change (toANNChain P).realize act x = P.forwardFinal act x
    ext i
    have hdim : dims (Fin.last 0) = dims 0 := congrArg dims (Fin.ext rfl)
    let i₀ : Fin (dims 0) := i.cast hdim
    have hsplit : ∀ j : Fin (dims 0),
        (if i.val = j.val then (1 : ℝ) else 0) * x j = if j = i₀ then x j else 0 := by
      intro j
      by_cases hj : j = i₀
      · subst hj; simp [i₀]
      · have hne : i.val ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
        simp [hne, hj]
    simp only [toANNChain, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply, add_zero, forwardFinal_def]
    simp_rw [hsplit]
    rw [Finset.sum_ite_eq']
    simp [i₀]
  | succ k ih =>
    cases k with
    | zero =>
      simp [toANN_def, toANNChain, forwardFinal_def, forwardPre_def,
        NeuralNetwork.AffineLayer.eval_def]
    | succ k' =>
      have hcons : P.toANN.realize act x =
          (toANNChain P.tail).realize act
            (NeuralNetwork.multidimAct act
              (NeuralNetwork.AffineLayer.eval ⟨P.weight 0, P.bias 0⟩ x)) := by
        rw [realize_toANN_eq, toANNChain, NeuralNetwork.ANNChain.realize_cons]
        rfl
      have hact1 : NeuralNetwork.multidimAct act
          (NeuralNetwork.AffineLayer.eval ⟨P.weight 0, P.bias 0⟩ x) =
          P.forwardAct act x (Fin.succ 0) := by
        ext i
        simp only [NeuralNetwork.multidimAct_apply, forwardAct_succ, forwardPre_def]
        rfl
      have htail := ih P.tail (P.forwardAct act x (Fin.succ 0))
      rw [realize_toANN_eq] at htail
      rw [hcons, hact1, htail, forwardFinal_def, forwardFinal_def]
      change P.tail.forwardPre act (P.forwardAct act x (Fin.succ 0)) (Fin.last k') =
        P.forwardPre act x (Fin.last (k' + 1))
      rw [forwardPre_def, forwardPre_def, forwardAct_tail]
      rfl

/-! ### Backpropagation Sensitivities and Chain-Rule Derivatives -/

/-- Auxiliary backward-recursion helper for `sampleDelta` indexed by remaining depth `d`. -/
noncomputable def sampleDeltaRev {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin (dims 0) → ℝ) (P_star : Fin (dims (Fin.last (k + 1))) → ℝ) :
    ℕ → (l : Fin (k + 1)) → Fin (dims l.succ) → ℝ
  | 0, l, i =>
    if h : l = Fin.last k then
      let i' : Fin (dims (Fin.last (k + 1))) := i.cast (by rw [h]; rfl)
      2 * (P.forwardPre act x l i - P_star i')
    else 0
  | d + 1, l, i =>
    if h : l.val + 1 < k + 1 then
      let l' : Fin (k + 1) := ⟨l.val + 1, h⟩
      have hcast : l.succ = l'.castSucc := Fin.ext rfl
      actDeriv (P.forwardPre act x l i) *
        ∑ r : Fin (dims l'.succ),
          P.weight l' r (i.cast (by rw [hcast])) *
            sampleDeltaRev P act actDeriv x P_star d l' r
    else 0

/-- Backpropagated per-sample sensitivity `δ^(l+1) = ∂(sampleLoss) / ∂(z^(l+1))` at layer
`l : Fin L`, defined by backward recursion from the output layer. -/
noncomputable def sampleDelta {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (P : LayerParams L dims) (act actDeriv : ℝ → ℝ)
    (x : Fin (dims 0) → ℝ) (P_star : Fin (dims (Fin.last L)) → ℝ) :
    (l : Fin L) → Fin (dims l.succ) → ℝ :=
  match L with
  | 0 => fun l ↦ Fin.elim0 l
  | k + 1 => fun l ↦ sampleDeltaRev P act actDeriv x P_star (k - l.val) l

/-- Definitional unfolding lemma for `LayerParams.sampleDelta`. -/
theorem sampleDelta_def {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (P : LayerParams L dims) (act actDeriv : ℝ → ℝ)
    (x : Fin (dims 0) → ℝ) (P_star : Fin (dims (Fin.last L)) → ℝ) :
    P.sampleDelta act actDeriv x P_star =
      match L with
      | 0 => fun l ↦ Fin.elim0 l
      | k + 1 => fun l ↦ sampleDeltaRev P act actDeriv x P_star (k - l.val) l := rfl

/-- Base case of backward recursion: at the output layer `Fin.last k`, `sampleDelta` equals
`2 * (z^(k+1) - P_star)`. -/
theorem sampleDelta_last {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin (dims 0) → ℝ) (P_star : Fin (dims (Fin.last (k + 1))) → ℝ)
    (i : Fin (dims (Fin.last (k + 1)))) :
    P.sampleDelta act actDeriv x P_star (Fin.last k) i =
      2 * (P.forwardPre act x (Fin.last k) i - P_star i) := by
  simp only [sampleDelta_def]
  rw [show k - (Fin.last k).val = 0 by simp]
  dsimp only [sampleDeltaRev]
  rw [dite_eq_left rfl]
  rfl

private lemma sampleDelta_step {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin (dims 0) → ℝ) (P_star : Fin (dims (Fin.last (k + 1))) → ℝ)
    (l : Fin (k + 1)) (hlt : l.val < k) (i : Fin (dims l.succ)) :
    P.sampleDelta act actDeriv x P_star l i =
      actDeriv (P.forwardPre act x l i) *
        ∑ r : Fin (dims (⟨l.val + 1, by omega⟩ : Fin (k + 1)).succ),
          P.weight ⟨l.val + 1, by omega⟩ r i *
            P.sampleDelta act actDeriv x P_star ⟨l.val + 1, by omega⟩ r := by
  simp only [sampleDelta_def]
  have hd : k - l.val = (k - (⟨l.val + 1, by omega⟩ : Fin (k + 1)).val) + 1 := by
    dsimp only
    omega
  rw [hd]
  dsimp only [sampleDeltaRev]
  rw [dite_eq_left (by omega : l.val + 1 < k + 1)]
  rfl

/-- Recursive step of backward recursion: for `l : Fin k`, `sampleDelta` at layer `l.castSucc`
equals `actDeriv (z^(l+1)_i) * ∑ r, W^(l+1)_{r, i} * sampleDelta ... l.succ r`. -/
theorem sampleDelta_succ {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin (dims 0) → ℝ) (P_star : Fin (dims (Fin.last (k + 1))) → ℝ)
    (l : Fin k) (i : Fin (dims l.castSucc.succ)) :
    P.sampleDelta act actDeriv x P_star l.castSucc i =
      actDeriv (P.forwardPre act x l.castSucc i) *
        ∑ r : Fin (dims l.succ.succ),
          P.weight l.succ r i * P.sampleDelta act actDeriv x P_star l.succ r :=
  sampleDelta_step P act actDeriv x P_star l.castSucc l.isLt i

/-- Batch-averaged sensitivity `(1 / M) * ∑ m, sampleDelta ... (x m) (P_star m)` at layer `l` for a
nonempty batch (`0 < M`). -/
noncomputable def batchDelta {L M : ℕ} {dims : Fin (L + 1) → ℕ} (hM : 0 < M)
    (P : LayerParams L dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last L)) → ℝ)
    (l : Fin L) (i : Fin (dims l.succ)) : ℝ :=
  if h : 0 < M then
    (1 / (M : ℝ)) * ∑ m : Fin M, P.sampleDelta act actDeriv (x m) (P_star m) l i
  else False.elim (h hM)

/-- Definitional unfolding lemma for `LayerParams.batchDelta`. -/
theorem batchDelta_def {L M : ℕ} {dims : Fin (L + 1) → ℕ} (hM : 0 < M)
    (P : LayerParams L dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last L)) → ℝ)
    (l : Fin L) (i : Fin (dims l.succ)) :
    P.batchDelta hM act actDeriv x P_star l i =
      (1 / (M : ℝ)) * ∑ m : Fin M, P.sampleDelta act actDeriv (x m) (P_star m) l i := by
  rw [batchDelta, dite_eq_left hM]

/-- Single-sample squared-error loss `∑ r, (forwardFinal P act x r - P_star r)^2`. -/
noncomputable def sampleLoss {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) (P_star : Fin (dims (Fin.last L)) → ℝ) : ℝ :=
  ∑ r : Fin (dims (Fin.last L)), (P.forwardFinal act x r - P_star r) ^ 2

/-- Definitional unfolding lemma for `LayerParams.sampleLoss`. -/
theorem sampleLoss_def {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) (P_star : Fin (dims (Fin.last L)) → ℝ) :
    P.sampleLoss act x P_star =
      ∑ r : Fin (dims (Fin.last L)), (P.forwardFinal act x r - P_star r) ^ 2 := rfl

/-- Batch mean-squared-error loss `(1 / M) * ∑ m, sampleLoss P act (x m) (P_star m)` for a
nonempty batch (`0 < M`). -/
noncomputable def batchMseLoss {L M : ℕ} {dims : Fin (L + 1) → ℕ} (hM : 0 < M)
    (P : LayerParams L dims) (act : ℝ → ℝ) (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last L)) → ℝ) : ℝ :=
  if h : 0 < M then
    (1 / (M : ℝ)) * ∑ m : Fin M, P.sampleLoss act (x m) (P_star m)
  else False.elim (h hM)

/-- Definitional unfolding lemma for `LayerParams.batchMseLoss`. -/
theorem batchMseLoss_def {L M : ℕ} {dims : Fin (L + 1) → ℕ} (hM : 0 < M)
    (P : LayerParams L dims) (act : ℝ → ℝ) (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last L)) → ℝ) :
    P.batchMseLoss hM act x P_star =
      (1 / (M : ℝ)) * ∑ m : Fin M, P.sampleLoss act (x m) (P_star m) := by
  rw [batchMseLoss, dite_eq_left hM]

/-- For a scalar-output network (`dims (Fin.last L) = 1`), `LayerParams.batchMseLoss` equals
`mseLoss` (and `Statistics.sampleMSE Finset.univ`) applied to the realized `P.toANN` outputs. -/
theorem batchMseLoss_eq_mseLoss {L M : ℕ} (hM : 0 < M) {dims : Fin (L + 1) → ℕ}
    (h1 : dims (Fin.last L) = 1) (P : LayerParams L dims) (act : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ) (P_star : Fin M → Fin (dims (Fin.last L)) → ℝ) :
    P.batchMseLoss hM act x P_star =
      mseLoss hM
        (fun m ↦ P.toANN.realize act (x m) (Fin.cast h1.symm 0))
        (fun m ↦ P_star m (Fin.cast h1.symm 0)) := by
  rw [batchMseLoss_def, mseLoss_def]
  have huniv : (Finset.univ : Finset (Fin (dims (Fin.last L)))) = {Fin.cast h1.symm 0} := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by omega)
  simp_rw [sampleLoss_def, huniv, Finset.sum_singleton, realize_toANN]
  simp only [div_eq_inv_mul, mul_one]
  rfl

/-- End-to-end bridge connecting `evalPowerANN` and `mseLoss` on `makeSectionVPowerANN` with
`LayerParams.batchMseLoss`: any `[8, 100, 100, 1]` `LayerParams` evaluated on `extractFeatures`
agrees identically in batch MSE with `evalPowerANN P.toANN`. -/
theorem batchMseLoss_eq_mseLoss_evalPowerANN {M : ℕ} (hM : 0 < M)
    (P : LayerParams 3 ![8, 100, 100, 1]) (params : Fin M → RobustCRParams)
    (P_star : Fin M → ℝ) :
    P.batchMseLoss hM NeuralNetwork.relu (fun m ↦ extractFeatures (params m))
        (fun m _ ↦ P_star m) =
      mseLoss hM
        (fun m ↦ evalPowerANN P.toANN (P.inDim_toANN) (P.outDim_toANN) (params m))
        P_star :=
  batchMseLoss_eq_mseLoss hM rfl P NeuralNetwork.relu
    (fun m ↦ extractFeatures (params m)) (fun m _ ↦ P_star m)

/-- Returns a copy of `P` with entry `(i₀, j₀)` of layer `l₀`'s weight matrix replaced by `w`. -/
def updateWeight {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (l₀ : Fin L) (i₀ : Fin (dims l₀.succ)) (j₀ : Fin (dims l₀.castSucc)) (w : ℝ) :
    LayerParams L dims where
  weight l := if h : l = l₀ then
    Matrix.of (fun i j ↦ if i = (h ▸ i₀) ∧ j = (h ▸ j₀) then w else P.weight l i j)
    else P.weight l
  bias := P.bias

/-- Definitional unfolding lemma for `LayerParams.updateWeight`. -/
theorem updateWeight_def {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (l₀ : Fin L) (i₀ : Fin (dims l₀.succ)) (j₀ : Fin (dims l₀.castSucc)) (w : ℝ) :
    P.updateWeight l₀ i₀ j₀ w =
      { weight := fun l ↦ if h : l = l₀ then
          Matrix.of (fun i j ↦ if i = (h ▸ i₀) ∧ j = (h ▸ j₀) then w else P.weight l i j)
          else P.weight l
        bias := P.bias } := rfl

/-- Returns a copy of `P` with entry `i₀` of layer `l₀`'s bias vector replaced by `β`. -/
def updateBias {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (l₀ : Fin L) (i₀ : Fin (dims l₀.succ)) (β : ℝ) :
    LayerParams L dims where
  weight := P.weight
  bias l := if h : l = l₀ then Function.update (P.bias l) (h ▸ i₀) β else P.bias l

/-- Definitional unfolding lemma for `LayerParams.updateBias`. -/
theorem updateBias_def {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (l₀ : Fin L) (i₀ : Fin (dims l₀.succ)) (β : ℝ) :
    P.updateBias l₀ i₀ β =
      { weight := P.weight
        bias := fun l ↦ if h : l = l₀ then Function.update (P.bias l) (h ▸ i₀) β else P.bias l } :=
  rfl

/-- Weight entry at the updated layer `l₀` after `updateWeight`. -/
@[simp, grind =]
theorem updateWeight_weight_same {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (l₀ : Fin L) (i₀ : Fin (dims l₀.succ)) (j₀ : Fin (dims l₀.castSucc)) (w : ℝ)
    (i : Fin (dims l₀.succ)) (j : Fin (dims l₀.castSucc)) :
    (P.updateWeight l₀ i₀ j₀ w).weight l₀ i j =
      if i = i₀ ∧ j = j₀ then w else P.weight l₀ i j := by
  simp [updateWeight_def]

/-- Weight matrix at any layer `l ≠ l₀` is unchanged by `updateWeight`. -/
theorem updateWeight_weight_ne {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (l₀ : Fin L) (i₀ : Fin (dims l₀.succ)) (j₀ : Fin (dims l₀.castSucc)) (w : ℝ)
    {l : Fin L} (hl : l ≠ l₀) :
    (P.updateWeight l₀ i₀ j₀ w).weight l = P.weight l := by
  simp [updateWeight_def, hl]

/-- Updating weight `(l₀, i₀, j₀)` to its existing value `P.weight l₀ i₀ j₀` leaves `P` unchanged.
-/
theorem updateWeight_self {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (l₀ : Fin L) (i₀ : Fin (dims l₀.succ)) (j₀ : Fin (dims l₀.castSucc)) :
    P.updateWeight l₀ i₀ j₀ (P.weight l₀ i₀ j₀) = P := by
  ext l i j
  · by_cases hl : l = l₀
    · subst hl
      simp only [updateWeight_weight_same]
      split_ifs with hij
      · rw [hij.1, hij.2]
      · rfl
    · rw [updateWeight_weight_ne P l₀ i₀ j₀ _ hl]
  · rw [updateWeight_def]

/-- Bias entry at the updated layer `l₀` after `updateBias`. -/
@[simp, grind =]
theorem updateBias_bias_same {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (l₀ : Fin L) (i₀ : Fin (dims l₀.succ)) (β : ℝ) (i : Fin (dims l₀.succ)) :
    (P.updateBias l₀ i₀ β).bias l₀ i = if i = i₀ then β else P.bias l₀ i := by
  simp [updateBias_def, Function.update]

/-- Bias vector at any layer `l ≠ l₀` is unchanged by `updateBias`. -/
theorem updateBias_bias_ne {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (l₀ : Fin L) (i₀ : Fin (dims l₀.succ)) (β : ℝ) {l : Fin L} (hl : l ≠ l₀) :
    (P.updateBias l₀ i₀ β).bias l = P.bias l := by
  simp [updateBias_def, hl]

/-- Updating bias `(l₀, i₀)` to its existing value `P.bias l₀ i₀` leaves `P` unchanged. -/
theorem updateBias_self {L : ℕ} {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (l₀ : Fin L) (i₀ : Fin (dims l₀.succ)) :
    P.updateBias l₀ i₀ (P.bias l₀ i₀) = P := by
  ext l i j
  · rw [updateBias_def]
  · by_cases hl : l = l₀
    · subst hl
      simp only [updateBias_bias_same]
      split_ifs with hi
      · rw [hi]
      · rfl
    · rw [updateBias_bias_ne P l₀ i₀ _ hl]

/-- Auxiliary suffix forward-evaluation helper indexed by remaining depth `d`. -/
def forwardFromPreAux {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act : ℝ → ℝ) :
    ℕ → (l : Fin (k + 1)) → (Fin (dims l.succ) → ℝ) → Fin (dims (Fin.last (k + 1))) → ℝ
  | 0, l, z, r =>
    if h : l = Fin.last k then
      z (r.cast (by rw [h]; rfl))
    else 0
  | d + 1, l, z, r =>
    if h : l.val + 1 < k + 1 then
      let l' : Fin (k + 1) := ⟨l.val + 1, h⟩
      have hcast : l.succ = l'.castSucc := Fin.ext rfl
      let zNext : Fin (dims l'.succ) → ℝ :=
        (P.weight l').mulVec
          (NeuralNetwork.multidimAct act (fun j ↦ z (j.cast (congrArg dims hcast.symm)))) +
          P.bias l'
      forwardFromPreAux P act d l' zNext r
    else 0

/-- Suffix forward evaluation mapping a pre-activation vector at layer `l` to the network output. -/
def forwardFromPre {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act : ℝ → ℝ) (l : Fin (k + 1))
    (z : Fin (dims l.succ) → ℝ) : Fin (dims (Fin.last (k + 1))) → ℝ :=
  forwardFromPreAux P act (k - l.val) l z

/-- Definitional unfolding lemma for `LayerParams.forwardFromPre`. -/
theorem forwardFromPre_def {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act : ℝ → ℝ) (l : Fin (k + 1))
    (z : Fin (dims l.succ) → ℝ) :
    P.forwardFromPre act l z = forwardFromPreAux P act (k - l.val) l z := rfl

/-- Evaluating `forwardFromPre` at the output layer `Fin.last k` returns `z`. -/
theorem forwardFromPre_last {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act : ℝ → ℝ)
    (z : Fin (dims (Fin.last (k + 1))) → ℝ) :
    P.forwardFromPre act (Fin.last k) z = z := by
  ext r
  simp only [forwardFromPre_def]
  rw [show k - (Fin.last k).val = 0 by simp]
  dsimp only [forwardFromPreAux]
  rw [dite_eq_left rfl]
  rfl

private lemma forwardFromPre_step {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act : ℝ → ℝ)
    (l : Fin (k + 1)) (hlt : l.val < k) (z : Fin (dims l.succ) → ℝ)
    (hl' : l.val + 1 < k + 1 := Nat.succ_lt_succ hlt) :
    P.forwardFromPre act l z =
      P.forwardFromPre act ⟨l.val + 1, hl'⟩
        ((P.weight ⟨l.val + 1, hl'⟩).mulVec (NeuralNetwork.multidimAct act z) +
          P.bias ⟨l.val + 1, hl'⟩) := by
  ext r
  simp only [forwardFromPre_def]
  have hd : k - l.val = (k - (⟨l.val + 1, hl'⟩ : Fin (k + 1)).val) + 1 := by
    dsimp only
    omega
  rw [hd]
  dsimp only [forwardFromPreAux]
  rw [dite_eq_left hl']
  rfl

/-- One-layer forward step for `forwardFromPre` from `l.castSucc` to `l.succ`. -/
theorem forwardFromPre_castSucc {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act : ℝ → ℝ) (l : Fin k)
    (z : Fin (dims l.castSucc.succ) → ℝ) :
    P.forwardFromPre act l.castSucc z =
      P.forwardFromPre act l.succ
        ((P.weight l.succ).mulVec (NeuralNetwork.multidimAct act z) + P.bias l.succ) :=
  forwardFromPre_step P act l.castSucc l.isLt z

private lemma forwardFromPre_forwardPreAux {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) :
    ∀ (d : ℕ) (l : Fin (k + 1)), l.val + d = k →
      P.forwardFromPre act l (P.forwardPre act x l) = P.forwardFinal act x
  | 0, l, h => by
    have hl : l = Fin.last k := Fin.ext (by simp [← h])
    subst hl
    rw [forwardFromPre_last, forwardFinal_def]
  | d + 1, l, h => by
    have hlt : l.val < k := by omega
    rw [forwardFromPre_step P act l hlt]
    let lNext : Fin (k + 1) := ⟨l.val + 1, by omega⟩
    have hpre : (P.weight lNext).mulVec (NeuralNetwork.multidimAct act
        (P.forwardPre act x l)) + P.bias lNext =
        P.forwardPre act x lNext := by
      rw [← forwardAct_succ, forwardPre_def (P := P) (act := act) (x := x) (l := lNext)]
      rfl
    rw [hpre]
    exact forwardFromPre_forwardPreAux P act x d lNext (by dsimp [lNext]; omega)

/-- Composing suffix forward evaluation `forwardFromPre` with `forwardPre` recovers `forwardFinal`.
-/
theorem forwardFromPre_forwardPre {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ) (l : Fin (k + 1)) :
    P.forwardFromPre act l (P.forwardPre act x l) = P.forwardFinal act x :=
  forwardFromPre_forwardPreAux P act x (k - l.val) l
    (Nat.add_sub_of_le (Nat.le_of_lt_succ l.isLt))

private lemma forwardAct_updateWeight_of_le {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (P : LayerParams L dims) (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ)
    (l₀ : Fin L) (i₀ : Fin (dims l₀.succ)) (j₀ : Fin (dims l₀.castSucc)) (w : ℝ) :
    ∀ (m : ℕ) (hm : m < L + 1), m ≤ l₀.val →
      (P.updateWeight l₀ i₀ j₀ w).forwardAct act x ⟨m, hm⟩ = P.forwardAct act x ⟨m, hm⟩
  | 0, hm, _ => by
    have h0 : (⟨0, hm⟩ : Fin (L + 1)) = 0 := Fin.ext rfl
    rw [h0, forwardAct_zero, forwardAct_zero]
  | m + 1, hm, hle => by
    have hmL : m < L := Nat.succ_lt_succ_iff.mp hm
    let l : Fin L := ⟨m, hmL⟩
    have hsucc : (⟨m + 1, hm⟩ : Fin (L + 1)) = l.succ := rfl
    rw [hsucc, forwardAct_succ, forwardAct_succ, forwardPre_def, forwardPre_def]
    have hl_ne : l ≠ l₀ := Fin.ne_of_val_ne (by simp [l]; omega)
    rw [updateWeight_weight_ne P l₀ i₀ j₀ w hl_ne]
    have hprev := forwardAct_updateWeight_of_le P act x l₀ i₀ j₀ w m
      (Nat.lt_succ_of_lt hmL) (by omega)
    have hcast : (⟨m, Nat.lt_succ_of_lt hmL⟩ : Fin (L + 1)) = l.castSucc := rfl
    rw [hcast] at hprev
    rw [hprev, updateWeight_def]

private lemma forwardAct_updateBias_of_le {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (P : LayerParams L dims) (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ)
    (l₀ : Fin L) (i₀ : Fin (dims l₀.succ)) (β : ℝ) :
    ∀ (m : ℕ) (hm : m < L + 1), m ≤ l₀.val →
      (P.updateBias l₀ i₀ β).forwardAct act x ⟨m, hm⟩ = P.forwardAct act x ⟨m, hm⟩
  | 0, hm, _ => by
    have h0 : (⟨0, hm⟩ : Fin (L + 1)) = 0 := Fin.ext rfl
    rw [h0, forwardAct_zero, forwardAct_zero]
  | m + 1, hm, hle => by
    have hmL : m < L := Nat.succ_lt_succ_iff.mp hm
    let l : Fin L := ⟨m, hmL⟩
    have hsucc : (⟨m + 1, hm⟩ : Fin (L + 1)) = l.succ := rfl
    rw [hsucc, forwardAct_succ, forwardAct_succ, forwardPre_def, forwardPre_def]
    have hl_ne : l ≠ l₀ := Fin.ne_of_val_ne (by simp [l]; omega)
    rw [updateBias_bias_ne P l₀ i₀ β hl_ne]
    have hprev := forwardAct_updateBias_of_le P act x l₀ i₀ β m
      (Nat.lt_succ_of_lt hmL) (by omega)
    have hcast : (⟨m, Nat.lt_succ_of_lt hmL⟩ : Fin (L + 1)) = l.castSucc := rfl
    rw [hcast] at hprev
    rw [hprev, updateBias_def]

private lemma forwardFromPre_updateWeight_of_le {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act : ℝ → ℝ)
    (l₀ : Fin (k + 1)) (i₀ : Fin (dims l₀.succ)) (j₀ : Fin (dims l₀.castSucc)) (w : ℝ) :
    ∀ (d : ℕ) (l : Fin (k + 1)), l.val + d = k → l₀.val ≤ l.val →
      ∀ (z : Fin (dims l.succ) → ℝ),
        (P.updateWeight l₀ i₀ j₀ w).forwardFromPre act l z = P.forwardFromPre act l z
  | 0, l, h, _, z => by
    have hl : l = Fin.last k := Fin.ext (by simp [← h])
    subst hl
    rw [forwardFromPre_last, forwardFromPre_last]
  | d + 1, l, h, hle, z => by
    have hlt : l.val < k := by omega
    rw [forwardFromPre_step _ act l hlt, forwardFromPre_step P act l hlt]
    let lNext : Fin (k + 1) := ⟨l.val + 1, by omega⟩
    have hlNext_ne : lNext ≠ l₀ := Fin.ne_of_val_ne (by dsimp [lNext]; omega)
    have hwt : (P.updateWeight l₀ i₀ j₀ w).weight lNext = P.weight lNext :=
      updateWeight_weight_ne P l₀ i₀ j₀ w hlNext_ne
    have hbias : (P.updateWeight l₀ i₀ j₀ w).bias lNext = P.bias lNext := by
      rw [updateWeight_def]
    change (P.updateWeight l₀ i₀ j₀ w).forwardFromPre act lNext _ =
      P.forwardFromPre act lNext _
    rw [hwt, hbias]
    exact forwardFromPre_updateWeight_of_le P act l₀ i₀ j₀ w d lNext
      (by dsimp [lNext]; omega) (by dsimp [lNext]; omega) _

private lemma forwardFromPre_updateBias_of_le {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act : ℝ → ℝ)
    (l₀ : Fin (k + 1)) (i₀ : Fin (dims l₀.succ)) (β : ℝ) :
    ∀ (d : ℕ) (l : Fin (k + 1)), l.val + d = k → l₀.val ≤ l.val →
      ∀ (z : Fin (dims l.succ) → ℝ),
        (P.updateBias l₀ i₀ β).forwardFromPre act l z = P.forwardFromPre act l z
  | 0, l, h, _, z => by
    have hl : l = Fin.last k := Fin.ext (by simp [← h])
    subst hl
    rw [forwardFromPre_last, forwardFromPre_last]
  | d + 1, l, h, hle, z => by
    have hlt : l.val < k := by omega
    rw [forwardFromPre_step _ act l hlt, forwardFromPre_step P act l hlt]
    let lNext : Fin (k + 1) := ⟨l.val + 1, by omega⟩
    have hlNext_ne : lNext ≠ l₀ := Fin.ne_of_val_ne (by dsimp [lNext]; omega)
    have hwt : (P.updateBias l₀ i₀ β).weight lNext = P.weight lNext := by
      rw [updateBias_def]
    have hbias : (P.updateBias l₀ i₀ β).bias lNext = P.bias lNext :=
      updateBias_bias_ne P l₀ i₀ β hlNext_ne
    change (P.updateBias l₀ i₀ β).forwardFromPre act lNext _ =
      P.forwardFromPre act lNext _
    rw [hwt, hbias]
    exact forwardFromPre_updateBias_of_le P act l₀ i₀ β d lNext
      (by dsimp [lNext]; omega) (by dsimp [lNext]; omega) _

private lemma forwardFinal_updateWeight {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ)
    (l₀ : Fin (k + 1)) (i₀ : Fin (dims l₀.succ)) (j₀ : Fin (dims l₀.castSucc)) (w : ℝ) :
    (P.updateWeight l₀ i₀ j₀ w).forwardFinal act x =
      P.forwardFromPre act l₀ ((P.updateWeight l₀ i₀ j₀ w).forwardPre act x l₀) := by
  rw [← (P.updateWeight l₀ i₀ j₀ w).forwardFromPre_forwardPre act x l₀]
  exact forwardFromPre_updateWeight_of_le P act l₀ i₀ j₀ w (k - l₀.val) l₀
    (Nat.add_sub_of_le (Nat.le_of_lt_succ l₀.isLt)) le_rfl _

private lemma forwardFinal_updateBias {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ)
    (l₀ : Fin (k + 1)) (i₀ : Fin (dims l₀.succ)) (β : ℝ) :
    (P.updateBias l₀ i₀ β).forwardFinal act x =
      P.forwardFromPre act l₀ ((P.updateBias l₀ i₀ β).forwardPre act x l₀) := by
  rw [← (P.updateBias l₀ i₀ β).forwardFromPre_forwardPre act x l₀]
  exact forwardFromPre_updateBias_of_le P act l₀ i₀ β (k - l₀.val) l₀
    (Nat.add_sub_of_le (Nat.le_of_lt_succ l₀.isLt)) le_rfl _

/-- Single-sample squared-error loss evaluated from a pre-activation vector `z` at layer `l`. -/
noncomputable def lossFromPre {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act : ℝ → ℝ)
    (P_star : Fin (dims (Fin.last (k + 1))) → ℝ) (l : Fin (k + 1))
    (z : Fin (dims l.succ) → ℝ) : ℝ :=
  ∑ r : Fin (dims (Fin.last (k + 1))), (P.forwardFromPre act l z r - P_star r) ^ 2

/-- Definitional unfolding lemma for `LayerParams.lossFromPre`. -/
theorem lossFromPre_def {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act : ℝ → ℝ)
    (P_star : Fin (dims (Fin.last (k + 1))) → ℝ) (l : Fin (k + 1))
    (z : Fin (dims l.succ) → ℝ) :
    P.lossFromPre act P_star l z =
      ∑ r : Fin (dims (Fin.last (k + 1))), (P.forwardFromPre act l z r - P_star r) ^ 2 := rfl

private lemma hasDerivAt_lossFromPre_comp {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin (dims 0) → ℝ) (P_star : Fin (dims (Fin.last (k + 1))) → ℝ) :
    ∀ (d : ℕ) (l : Fin (k + 1)), l.val + d = k →
      (∀ (l' : Fin k), l.val ≤ l'.val → ∀ i',
        HasDerivAt act (actDeriv (P.forwardPre act x l'.castSucc i'))
          (P.forwardPre act x l'.castSucc i')) →
      ∀ (γ : ℝ → Fin (dims l.succ) → ℝ) (γ' : Fin (dims l.succ) → ℝ) (t₀ : ℝ),
        γ t₀ = P.forwardPre act x l →
        (∀ i, HasDerivAt (fun t ↦ γ t i) (γ' i) t₀) →
        HasDerivAt (fun t ↦ P.lossFromPre act P_star l (γ t))
          (∑ i : Fin (dims l.succ), P.sampleDelta act actDeriv x P_star l i * γ' i) t₀
  | 0, l, h, _, γ, γ', t₀, hγ0, hγ' => by
    have hl : l = Fin.last k := Fin.ext (by simp [← h])
    subst hl
    simp only [lossFromPre_def, forwardFromPre_last]
    have hterm : ∀ r : Fin (dims (Fin.last (k + 1))),
        HasDerivAt (fun t ↦ (γ t r - P_star r) ^ 2)
          (P.sampleDelta act actDeriv x P_star (Fin.last k) r * γ' r) t₀ := by
      intro r
      have hsub : HasDerivAt (fun t ↦ γ t r - P_star r) (γ' r) t₀ :=
        (hγ' r).sub_const (P_star r)
      have hpow := hsub.pow 2
      rw [Nat.cast_ofNat, pow_one, hγ0, ← sampleDelta_last] at hpow
      convert hpow using 1
    exact HasDerivAt.fun_sum fun r _ ↦ hterm r
  | d + 1, l, h, hact, γ, γ', t₀, hγ0, hγ' => by
    have hlt : l.val < k := by omega
    let l' : Fin k := ⟨l.val, hlt⟩
    let lNext : Fin (k + 1) := ⟨l.val + 1, by omega⟩
    have hcastSucc : l.succ = lNext.castSucc := Fin.ext rfl
    simp only [lossFromPre_def, forwardFromPre_step P act l hlt]
    let γNext : ℝ → Fin (dims lNext.succ) → ℝ := fun t r ↦
      ((P.weight lNext).mulVec (NeuralNetwork.multidimAct act (γ t))) r + P.bias lNext r
    let γNext' : Fin (dims lNext.succ) → ℝ := fun r ↦
      ∑ j : Fin (dims l.succ),
        P.weight lNext r (j.cast (congrArg dims hcastSucc)) *
          (actDeriv (P.forwardPre act x l j) * γ' j)
    have hγNext0 : γNext t₀ = P.forwardPre act x lNext := by
      ext r
      simp only [γNext, hγ0]
      rw [← forwardAct_succ, forwardPre_def (P := P) (act := act) (x := x) (l := lNext)]
      rfl
    have hγNext' : ∀ r, HasDerivAt (fun t ↦ γNext t r) (γNext' r) t₀ := by
      intro r
      simp only [γNext, Matrix.mulVec, dotProduct, NeuralNetwork.multidimAct_apply]
      have hsum : HasDerivAt
          (fun t ↦ ∑ j : Fin (dims l.succ),
            P.weight lNext r (j.cast (congrArg dims hcastSucc)) * act (γ t j))
          (γNext' r) t₀ := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        have hj_act : HasDerivAt act (actDeriv (P.forwardPre act x l j)) (γ t₀ j) := by
          rw [hγ0]
          exact hact l' le_rfl j
        exact (hj_act.comp t₀ (hγ' j)).const_mul
          (P.weight lNext r (j.cast (congrArg dims hcastSucc)))
      convert hsum.add_const (P.bias lNext r)
      rfl
    have ih := hasDerivAt_lossFromPre_comp P act actDeriv x P_star d lNext
      (by dsimp [lNext]; omega) (fun m hm ↦ hact m (by dsimp [lNext] at hm; omega))
      γNext γNext' t₀ hγNext0 hγNext'
    have hEq : ∑ r : Fin (dims lNext.succ),
          P.sampleDelta act actDeriv x P_star lNext r * γNext' r =
        ∑ j : Fin (dims l.succ),
          P.sampleDelta act actDeriv x P_star l j * γ' j := by
      simp only [γNext', Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcast_j : j.cast (congrArg dims hcastSucc) = j := rfl
      rw [hcast_j]
      dsimp [lNext]
      rw [sampleDelta_step P act actDeriv x P_star l hlt j, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    simp_rw [lossFromPre_def] at ih
    rwa [hEq] at ih

/-- Pre-activation sensitivity theorem: the derivative of `lossFromPre` with respect to perturbing
pre-activation coordinate `i` at layer `l` equals `sampleDelta P act actDeriv x P_star l i`. -/
theorem hasDerivAt_sampleLoss_preAct {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin (dims 0) → ℝ) (P_star : Fin (dims (Fin.last (k + 1))) → ℝ)
    (l : Fin (k + 1)) (i : Fin (dims l.succ))
    (hact : ∀ (l' : Fin k), l.val ≤ l'.val → ∀ i',
      HasDerivAt act (actDeriv (P.forwardPre act x l'.castSucc i'))
        (P.forwardPre act x l'.castSucc i')) :
    HasDerivAt
      (fun t ↦ P.lossFromPre act P_star l (Function.update (P.forwardPre act x l) i t))
      (P.sampleDelta act actDeriv x P_star l i) (P.forwardPre act x l i) := by
  let z₀ := P.forwardPre act x l
  have hγ0 : Function.update z₀ i (z₀ i) = z₀ := Function.update_eq_self i z₀
  have hγ' : ∀ r,
      HasDerivAt (fun t ↦ Function.update z₀ i t r) (if r = i then 1 else 0) (z₀ i) := by
    intro r
    by_cases hr : r = i
    · subst hr
      simpa using hasDerivAt_id' (z₀ r)
    · simpa [hr] using hasDerivAt_const (z₀ i) (z₀ r)
  have h := hasDerivAt_lossFromPre_comp P act actDeriv x P_star (k - l.val) l
    (Nat.add_sub_of_le (Nat.le_of_lt_succ l.isLt)) hact
    (fun t ↦ Function.update z₀ i t) (fun r ↦ if r = i then 1 else 0) (z₀ i) hγ0 hγ'
  simpa [mul_ite, mul_one, mul_zero] using h

private lemma forwardPre_updateWeight_apply {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (P : LayerParams L dims) (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ)
    (l₀ : Fin L) (i₀ : Fin (dims l₀.succ)) (j₀ : Fin (dims l₀.castSucc)) (w : ℝ)
    (i : Fin (dims l₀.succ)) :
    (P.updateWeight l₀ i₀ j₀ w).forwardPre act x l₀ i =
      P.forwardPre act x l₀ i +
        if i = i₀ then (w - P.weight l₀ i₀ j₀) * P.forwardAct act x l₀.castSucc j₀ else 0 := by
  rw [forwardPre_def, forwardPre_def]
  have ha : (P.updateWeight l₀ i₀ j₀ w).forwardAct act x l₀.castSucc =
      P.forwardAct act x l₀.castSucc :=
    forwardAct_updateWeight_of_le P act x l₀ i₀ j₀ w l₀.val l₀.castSucc.isLt le_rfl
  rw [ha]
  have hbias : (P.updateWeight l₀ i₀ j₀ w).bias l₀ i = P.bias l₀ i := by
    rw [updateWeight_def]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, updateWeight_weight_same, hbias]
  by_cases hi : i = i₀
  · subst hi
    simp only [↓reduceIte, true_and]
    have hsplit : ∀ j : Fin (dims l₀.castSucc),
        (if j = j₀ then w else P.weight l₀ i j) * P.forwardAct act x l₀.castSucc j =
          P.weight l₀ i j * P.forwardAct act x l₀.castSucc j +
            if j = j₀ then (w - P.weight l₀ i j₀) * P.forwardAct act x l₀.castSucc j₀ else 0 := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simp; ring
      · simp [hj]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
    ring
  · simp [hi]

private lemma forwardPre_updateBias_apply {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (P : LayerParams L dims) (act : ℝ → ℝ) (x : Fin (dims 0) → ℝ)
    (l₀ : Fin L) (i₀ : Fin (dims l₀.succ)) (β : ℝ) (i : Fin (dims l₀.succ)) :
    (P.updateBias l₀ i₀ β).forwardPre act x l₀ i =
      P.forwardPre act x l₀ i + if i = i₀ then β - P.bias l₀ i₀ else 0 := by
  rw [forwardPre_def, forwardPre_def]
  have ha : (P.updateBias l₀ i₀ β).forwardAct act x l₀.castSucc =
      P.forwardAct act x l₀.castSucc :=
    forwardAct_updateBias_of_le P act x l₀ i₀ β l₀.val l₀.castSucc.isLt le_rfl
  rw [ha]
  have hwt : (P.updateBias l₀ i₀ β).weight l₀ = P.weight l₀ := by
    rw [updateBias_def]
  simp only [Pi.add_apply, updateBias_bias_same, hwt]
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [hi]

/-- Single-sample weight gradient theorem: differentiating `sampleLoss` with respect to
`P.weight l i j` yields `sampleDelta P act actDeriv x P_star l i * P.forwardAct act x l.castSucc j`.
-/
theorem hasDerivAt_sampleLoss_weight {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin (dims 0) → ℝ) (P_star : Fin (dims (Fin.last (k + 1))) → ℝ)
    (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc))
    (hact : ∀ (l' : Fin k), l.val ≤ l'.val → ∀ i',
      HasDerivAt act (actDeriv (P.forwardPre act x l'.castSucc i'))
        (P.forwardPre act x l'.castSucc i')) :
    HasDerivAt
      (fun w ↦ (P.updateWeight l i j w).sampleLoss act x P_star)
      (P.sampleDelta act actDeriv x P_star l i * P.forwardAct act x l.castSucc j)
      (P.weight l i j) := by
  have hloss : ∀ w, (P.updateWeight l i j w).sampleLoss act x P_star =
      P.lossFromPre act P_star l ((P.updateWeight l i j w).forwardPre act x l) := fun w ↦ by
    simp only [sampleLoss_def, lossFromPre_def, forwardFinal_updateWeight]
  simp_rw [hloss]
  let a := P.forwardAct act x l.castSucc j
  have hγ0 : (P.updateWeight l i j (P.weight l i j)).forwardPre act x l =
      P.forwardPre act x l := by
    rw [updateWeight_self]
  have hγ' : ∀ r, HasDerivAt
      (fun w ↦ (P.updateWeight l i j w).forwardPre act x l r)
      (if r = i then a else 0) (P.weight l i j) := by
    intro r
    simp_rw [forwardPre_updateWeight_apply]
    by_cases hr : r = i
    · subst hr
      simp only [↓reduceIte]
      have hd := (((hasDerivAt_id' (P.weight l r j)).sub_const (P.weight l r j)).mul_const
        a).const_add (P.forwardPre act x l r)
      convert hd using 1
      ring
    · simp [hr, hasDerivAt_const]
  have h := hasDerivAt_lossFromPre_comp P act actDeriv x P_star (k - l.val) l
    (Nat.add_sub_of_le (Nat.le_of_lt_succ l.isLt)) hact
    (fun w ↦ (P.updateWeight l i j w).forwardPre act x l)
    (fun r ↦ if r = i then a else 0) (P.weight l i j) hγ0 hγ'
  simpa [mul_ite, mul_zero, a] using h

/-- Single-sample bias gradient theorem: differentiating `sampleLoss` with respect to
`P.bias l i` yields `sampleDelta P act actDeriv x P_star l i`. -/
theorem hasDerivAt_sampleLoss_bias {k : ℕ} {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin (dims 0) → ℝ) (P_star : Fin (dims (Fin.last (k + 1))) → ℝ)
    (l : Fin (k + 1)) (i : Fin (dims l.succ))
    (hact : ∀ (l' : Fin k), l.val ≤ l'.val → ∀ i',
      HasDerivAt act (actDeriv (P.forwardPre act x l'.castSucc i'))
        (P.forwardPre act x l'.castSucc i')) :
    HasDerivAt
      (fun β ↦ (P.updateBias l i β).sampleLoss act x P_star)
      (P.sampleDelta act actDeriv x P_star l i) (P.bias l i) := by
  have hloss : ∀ β, (P.updateBias l i β).sampleLoss act x P_star =
      P.lossFromPre act P_star l ((P.updateBias l i β).forwardPre act x l) := fun β ↦ by
    simp only [sampleLoss_def, lossFromPre_def, forwardFinal_updateBias]
  simp_rw [hloss]
  have hγ0 : (P.updateBias l i (P.bias l i)).forwardPre act x l = P.forwardPre act x l := by
    rw [updateBias_self]
  have hγ' : ∀ r, HasDerivAt
      (fun β ↦ (P.updateBias l i β).forwardPre act x l r)
      (if r = i then 1 else 0) (P.bias l i) := by
    intro r
    simp_rw [forwardPre_updateBias_apply]
    by_cases hr : r = i
    · subst hr
      simp only [↓reduceIte]
      have hd := ((hasDerivAt_id' (P.bias l r)).sub_const (P.bias l r)).const_add
        (P.forwardPre act x l r)
      convert hd using 1
    · simp [hr, hasDerivAt_const]
  have h := hasDerivAt_lossFromPre_comp P act actDeriv x P_star (k - l.val) l
    (Nat.add_sub_of_le (Nat.le_of_lt_succ l.isLt)) hact
    (fun β ↦ (P.updateBias l i β).forwardPre act x l)
    (fun r ↦ if r = i then 1 else 0) (P.bias l i) hγ0 hγ'
  simpa [mul_ite, mul_one, mul_zero] using h

/-- Batch MSE weight gradient theorem for a nonempty batch (`0 < M`): differentiating
`batchMseLoss` with respect to `P.weight l i j` yields
`(1 / M) * ∑ m, sampleDelta ... (x m) (P_star m) l i * a_m^(l)_j`. -/
theorem hasDerivAt_batchMseLoss_weight {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc))
    (hact : ∀ m (l' : Fin k), l.val ≤ l'.val → ∀ i',
      HasDerivAt act (actDeriv (P.forwardPre act (x m) l'.castSucc i'))
        (P.forwardPre act (x m) l'.castSucc i')) :
    HasDerivAt
      (fun w ↦ (P.updateWeight l i j w).batchMseLoss hM act x P_star)
      ((1 / (M : ℝ)) * ∑ m : Fin M,
        P.sampleDelta act actDeriv (x m) (P_star m) l i * P.forwardAct act (x m) l.castSucc j)
      (P.weight l i j) := by
  simp only [batchMseLoss_def]
  have hsum : HasDerivAt
      (fun w ↦ ∑ m : Fin M, (P.updateWeight l i j w).sampleLoss act (x m) (P_star m))
      (∑ m : Fin M,
        P.sampleDelta act actDeriv (x m) (P_star m) l i * P.forwardAct act (x m) l.castSucc j)
      (P.weight l i j) :=
    HasDerivAt.fun_sum fun m _ ↦
      P.hasDerivAt_sampleLoss_weight act actDeriv (x m) (P_star m) l i j (hact m)
  exact hsum.const_mul (1 / (M : ℝ))

/-- Batch MSE bias gradient theorem for a nonempty batch (`0 < M`): differentiating
`batchMseLoss` with respect to `P.bias l i` yields `batchDelta P hM act actDeriv x P_star l i`.
-/
theorem hasDerivAt_batchMseLoss_bias {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (l : Fin (k + 1)) (i : Fin (dims l.succ))
    (hact : ∀ m (l' : Fin k), l.val ≤ l'.val → ∀ i',
      HasDerivAt act (actDeriv (P.forwardPre act (x m) l'.castSucc i'))
        (P.forwardPre act (x m) l'.castSucc i')) :
    HasDerivAt
      (fun β ↦ (P.updateBias l i β).batchMseLoss hM act x P_star)
      (P.batchDelta hM act actDeriv x P_star l i) (P.bias l i) := by
  simp only [batchMseLoss_def, batchDelta_def]
  have hsum : HasDerivAt
      (fun β ↦ ∑ m : Fin M, (P.updateBias l i β).sampleLoss act (x m) (P_star m))
      (∑ m : Fin M, P.sampleDelta act actDeriv (x m) (P_star m) l i) (P.bias l i) :=
    HasDerivAt.fun_sum fun m _ ↦
      P.hasDerivAt_sampleLoss_bias act actDeriv (x m) (P_star m) l i (hact m)
  exact hsum.const_mul (1 / (M : ℝ))

/-- ReLU specialization of the batch MSE weight gradient theorem for a nonempty batch (`0 < M`)
under nonzero hidden pre-activations. -/
theorem hasDerivAt_relu_batchMseLoss_weight {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc))
    (hne : ∀ m (l' : Fin k), l.val ≤ l'.val → ∀ i',
      P.forwardPre NeuralNetwork.relu (x m) l'.castSucc i' ≠ 0) :
    HasDerivAt
      (fun w ↦ (P.updateWeight l i j w).batchMseLoss hM NeuralNetwork.relu x P_star)
      ((1 / (M : ℝ)) * ∑ m : Fin M,
        P.sampleDelta NeuralNetwork.relu reluDeriv (x m) (P_star m) l i *
          P.forwardAct NeuralNetwork.relu (x m) l.castSucc j)
      (P.weight l i j) :=
  P.hasDerivAt_batchMseLoss_weight hM NeuralNetwork.relu reluDeriv x P_star l i j
    (fun m l' hl' i' ↦ hasDerivAt_relu_of_ne_zero (hne m l' hl' i'))

/-- ReLU specialization of the batch MSE bias gradient theorem for a nonempty batch (`0 < M`)
under nonzero hidden pre-activations. -/
theorem hasDerivAt_relu_batchMseLoss_bias {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (l : Fin (k + 1)) (i : Fin (dims l.succ))
    (hne : ∀ m (l' : Fin k), l.val ≤ l'.val → ∀ i',
      P.forwardPre NeuralNetwork.relu (x m) l'.castSucc i' ≠ 0) :
    HasDerivAt
      (fun β ↦ (P.updateBias l i β).batchMseLoss hM NeuralNetwork.relu x P_star)
      (P.batchDelta hM NeuralNetwork.relu reluDeriv x P_star l i) (P.bias l i) :=
  P.hasDerivAt_batchMseLoss_bias hM NeuralNetwork.relu reluDeriv x P_star l i
    (fun m l' hl' i' ↦ hasDerivAt_relu_of_ne_zero (hne m l' hl' i'))

/-- Counterexample showing that if `δ_m` denotes the batch-loss pre-activation derivative
`∂(batchMseLoss) / ∂(z_m)` (`= (1 / M) * sampleDelta_m`), then applying an extra `1 / M` factor
in `(1 / M) * ∑ m, δ_m * a_m` scales the true gradient by `1 / M` whenever `1 < M`: for `M = 2`,
`W = 1`, `x = 1`, `P_star = 0`, the true weight derivative is `2` while the double-averaged
expression evaluates to `1 ≠ 2`. -/
theorem prop3_double_avg_counterexample :
    ∃ (P : LayerParams 1 (fun _ ↦ 1)) (x P_star : Fin 2 → Fin 1 → ℝ) (grad : ℝ),
      let hM : 0 < (2 : ℕ) := by norm_num
      HasDerivAt (fun w ↦ (P.updateWeight 0 0 0 w).batchMseLoss hM NeuralNetwork.relu x P_star)
        grad (P.weight 0 0 0) ∧
      grad = 2 ∧
      ((1 / (2 : ℝ)) * ∑ m : Fin 2,
        ((1 / (2 : ℝ)) * P.sampleDelta NeuralNetwork.relu reluDeriv (x m) (P_star m) 0 0) *
          P.forwardAct NeuralNetwork.relu (x m) 0 0) = 1 ∧
      (2 : ℝ) ≠ 1 := by
  let P : LayerParams 1 (fun _ ↦ 1) :=
    ⟨fun _ ↦ Matrix.of (fun _ _ ↦ (1 : ℝ)), fun _ _ ↦ 0⟩
  let x : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let P_star : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
  have hM : 0 < (2 : ℕ) := by norm_num
  have hderiv := P.hasDerivAt_relu_batchMseLoss_weight hM x P_star 0 0 0
    (fun _ l' _ ↦ Fin.elim0 l')
  have hdelta : ∀ m : Fin 2,
      P.sampleDelta NeuralNetwork.relu reluDeriv (x m) (P_star m) 0 0 = 2 := fun m ↦ by
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, P.sampleDelta_last, P.forwardPre_def,
      show (Fin.last 0).castSucc = (0 : Fin 2) from rfl, P.forwardAct_zero]
    simp [P, x, P_star, Matrix.mulVec, dotProduct]
  have hgrad_eq : (1 / ((2 : ℕ) : ℝ)) * ∑ m : Fin 2,
      P.sampleDelta NeuralNetwork.relu reluDeriv (x m) (P_star m) 0 0 *
        P.forwardAct NeuralNetwork.relu (x m) (Fin.castSucc 0) 0 = 2 := by
    simp [hdelta, x]
  rw [hgrad_eq] at hderiv
  refine ⟨P, x, P_star, 2, hderiv, rfl, ?_, by norm_num⟩
  simp_rw [hdelta]
  simp [x]

end LayerParams

end Papers.arxiv_2101_01302
