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
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Feed-Forward Forward/Backward Propagation, Chain Rule, and Smoothness

Layerwise forward and backward propagation equations, chain-rule gradient identity, classical and
augmented back-propagation iterations, and joint `C^n` smoothness for feed-forward neural networks
in Section 2 of Hao Wu, *A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm*
(`main.tex`, `arXiv:2104.00539v1`), under standard Lean axioms.

## Main declarations

- **Layer weight indexing and forward recurrence**: `FeedForwardNetwork.weightIndex`,
  `FeedForwardNetwork.sum_weightCount`, `FeedForwardNetwork.layerAct`,
  `FeedForwardNetwork.layerValue_zero_apply`, `FeedForwardNetwork.layerValue_hidden_apply`,
  `FeedForwardNetwork.layerValue_castSucc_apply`.
- **Recursive backward propagation and chain rule**: `FeedForwardNetwork.backpropFromOutputGrad`,
  `FeedForwardNetwork.layerSensitivity`, `FeedForwardNetwork.backpropGrad`,
  `FeedForwardNetwork.layerSensitivity_succ_apply`,
  `FeedForwardNetwork.backpropGrad_weightIndex_apply`,
  `FeedForwardNetwork.hasGradientAt_eval_error`, `FeedForwardNetwork.gradient_eval_error`.
- **Iterations and smoothness**: `FeedForwardNetwork.classicalBackpropIter`,
  `FeedForwardNetwork.augBackpropIter`, `FeedForwardNetwork.classicalBackpropIter_eq_sgdIter`,
  `FeedForwardNetwork.augBackpropIter_eq_sgdIter`, `FeedForwardNetwork.contDiff_eval`.

## Source correspondence

- `` (`main.tex`, L312–317):
  `FeedForwardNetwork.layerValue_zero_apply`, `FeedForwardNetwork.layerValue_hidden_apply`,
  `FeedForwardNetwork.layerValue_castSucc_apply`.
- `` (`main.tex`, L336–341):
  `FeedForwardNetwork.layerSensitivity`, `FeedForwardNetwork.backpropGrad`,
  `FeedForwardNetwork.layerSensitivity_succ_apply`,
  `FeedForwardNetwork.backpropGrad_weightIndex_apply`,
  `FeedForwardNetwork.hasGradientAt_eval_error`, `FeedForwardNetwork.gradient_eval_error`.
- ``, ``, ``,
  `` (`main.tex`, L350–374, L522–530):
  `FeedForwardNetwork.classicalBackpropIter`, `FeedForwardNetwork.augBackpropIter`,
  `FeedForwardNetwork.classicalBackpropIter_eq_sgdIter`,
  `FeedForwardNetwork.augBackpropIter_eq_sgdIter`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Gradient

namespace Papers.arxiv_2104_00539
namespace FeedForwardNetwork

/-! ### Layer weight indexing and sum decomposition -/

/-- Flat index in `Fin (weightCount w)` of the edge weight connecting node `j` in upper layer
`i.succ` to node `j'` in lower layer `i.castSucc`. -/
def weightIndex : {l : ℕ} → (w : Fin (l + 2) → ℕ) → (i : Fin (l + 1)) →
    Fin (w i.succ) → Fin (w i.castSucc) → Fin (weightCount w)
  | 0, w, ⟨0, _⟩, j, j' => ⟨j.1 * w 0 + j'.1, layer_flat_lt j j'⟩
  | l + 1, w, i, j, j' =>
      Fin.lastCases
        (motive := fun k : Fin (l + 2) ↦ Fin (w k.succ) → Fin (w k.castSucc) → Fin (weightCount w))
        (fun jTop j'Top ↦ Fin.castAdd (weightCount fun m : Fin (l + 2) ↦ w m.castSucc)
          ⟨jTop.1 * w (Fin.last (l + 1)).castSucc + j'Top.1, layer_flat_lt jTop j'Top⟩)
        (fun k jSub j'Sub ↦ Fin.natAdd (w (Fin.last (l + 2)) * w (Fin.last (l + 1)).castSucc)
          (weightIndex (fun m : Fin (l + 2) ↦ w m.castSucc) k jSub j'Sub))
        i j j'

/-- Flat weight index formula when `l = 0`. -/
@[simp] theorem weightIndex_zero (w : Fin 2 → ℕ) (j : Fin (w 1)) (j' : Fin (w 0)) :
    weightIndex w 0 j j' = ⟨j.1 * w 0 + j'.1, layer_flat_lt j j'⟩ := by rfl

/-- Flat weight index at the top layer transition `Fin.last (l + 1)`. -/
@[simp] theorem weightIndex_succ_last {l : ℕ} (w : Fin (l + 3) → ℕ)
    (j : Fin (w (Fin.last (l + 2)))) (j' : Fin (w (Fin.last (l + 1)).castSucc)) :
    weightIndex w (Fin.last (l + 1)) j j' =
      Fin.castAdd (weightCount fun m : Fin (l + 2) ↦ w m.castSucc)
        ⟨j.1 * w (Fin.last (l + 1)).castSucc + j'.1, layer_flat_lt j j'⟩ := by
  unfold weightIndex; rw [Fin.lastCases_last]

/-- Flat weight index at a tail layer transition `k.castSucc`. -/
@[simp] theorem weightIndex_succ_castSucc {l : ℕ} (w : Fin (l + 3) → ℕ) (k : Fin (l + 1))
    (j : Fin (w k.succ.castSucc)) (j' : Fin (w k.castSucc.castSucc)) :
    weightIndex w k.castSucc j j' =
      Fin.natAdd (w (Fin.last (l + 2)) * w (Fin.last (l + 1)).castSucc)
        (weightIndex (fun m : Fin (l + 2) ↦ w m.castSucc) k j j') := by
  conv_lhs => unfold weightIndex; rw [Fin.lastCases_castSucc]

private lemma finProdFinEquiv_eq_flat {a b : ℕ} (j : Fin a) (j' : Fin b) :
    finProdFinEquiv (j, j') = ⟨j.1 * b + j'.1, layer_flat_lt j j'⟩ := by
  ext; change j'.1 + b * j.1 = j.1 * b + j'.1; ring

private lemma flat_divNat {a b : ℕ} (j : Fin a) (j' : Fin b) :
    (⟨j.1 * b + j'.1, layer_flat_lt j j'⟩ : Fin (a * b)).divNat = j := by
  have h := finProdFinEquiv.symm_apply_apply (j, j')
  rw [finProdFinEquiv_eq_flat] at h; exact congrArg Prod.fst h

private lemma flat_modNat {a b : ℕ} (j : Fin a) (j' : Fin b) :
    (⟨j.1 * b + j'.1, layer_flat_lt j j'⟩ : Fin (a * b)).modNat = j' := by
  have h := finProdFinEquiv.symm_apply_apply (j, j')
  rw [finProdFinEquiv_eq_flat] at h; exact congrArg Prod.snd h

private lemma sum_fin_mul {M : Type*} [AddCommMonoid M] {a b : ℕ} (f : Fin (a * b) → M) :
    ∑ k : Fin (a * b), f k =
      ∑ j : Fin a, ∑ j' : Fin b, f ⟨j.1 * b + j'.1, layer_flat_lt j j'⟩ := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by
    rw [finProdFinEquiv_eq_flat]

/-- Decomposition of a sum over all flat weight indices `Fin (weightCount w)` into the triple sum
over layer transitions `i : Fin (l + 1)` and adjacent-layer node pairs `(j, j')`. -/
theorem sum_weightCount {M : Type*} [AddCommMonoid M] {l : ℕ} (w : Fin (l + 2) → ℕ)
    (f : Fin (weightCount w) → M) :
    ∑ k : Fin (weightCount w), f k =
      ∑ i : Fin (l + 1), ∑ j : Fin (w i.succ), ∑ j' : Fin (w i.castSucc),
        f (weightIndex w i j j') := by
  induction l with
  | zero => rw [sum_fin_mul f, Fin.sum_univ_one]; rfl
  | succ l ih =>
    let w' : Fin (l + 2) → ℕ := fun m ↦ w m.castSucc
    change ∑ k : Fin (w (Fin.last (l + 2)) * w (Fin.last (l + 1)).castSucc + weightCount w'),
      f k = _
    rw [Fin.sum_univ_add, sum_fin_mul, ih w' (fun k ↦ f (Fin.natAdd _ k)), add_comm]
    symm; rw [Fin.sum_univ_castSucc]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun j' _ ↦ by rw [weightIndex_succ_castSucc]
    · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by
        rw [weightIndex_succ_last]

/-! ### Node activation convention and layerwise forward recurrence -/

/-- Node activation function at non-input layer `i.castSucc` (`i : Fin (l + 1)`), equal to the
identity at output layer `0` and `net.act i' j'` at hidden layer `i'.succ.castSucc`. -/
def layerAct {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
    (i : Fin (l + 1)) : Fin (w i.castSucc) → ℝ → ℝ :=
  Fin.cases (motive := fun k : Fin (l + 1) ↦ Fin (w k.castSucc) → ℝ → ℝ)
    (fun _ t ↦ t) (fun i' j' ↦ net.act i' j') i

/-- At the output layer `0`, `layerAct` is the identity map. -/
@[simp] theorem layerAct_zero {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
    (j' : Fin (w 0)) : net.layerAct 0 j' = id := by
  unfold layerAct; rw [Fin.cases_zero]; rfl

/-- At hidden layer `i.succ`, `layerAct` agrees with `net.act i`. -/
@[simp] theorem layerAct_succ {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
    (i : Fin l) (j' : Fin (w i.succ.castSucc)) : net.layerAct i.succ j' = net.act i j' := by
  unfold layerAct; rw [Fin.cases_succ]

/-- Compatibility of `layerAct` with `FeedForwardNetwork.tail`. -/
@[simp] theorem tail_layerAct {l : ℕ} {w : Fin (l + 3) → ℕ} (net : FeedForwardNetwork (l + 1) w)
    (k : Fin (l + 1)) (j' : Fin (w k.castSucc.castSucc)) :
    net.tail.layerAct k j' = net.layerAct k.castSucc j' := by
  revert j'; refine Fin.cases (fun _ ↦ rfl) (fun m j' ↦ ?_) k
  change net.tail.layerAct m.succ j' = net.layerAct m.castSucc.succ j'
  rw [layerAct_succ, layerAct_succ, tail_act]

/-- Coordinate evaluation of `layerValue` at the input layer `Fin.last (l + 1)`. -/
theorem layerValue_last_apply {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (j : Fin (w (Fin.last (l + 1)))) :
    net.layerValue x Λ (Fin.last (l + 1)) j = x j := by rw [layerValue_last]

private lemma top_weighted_sum_eq {l : ℕ} {w : Fin (l + 3) → ℕ} (net : FeedForwardNetwork (l + 1) w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 2)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (j' : Fin (w (Fin.last (l + 1)).castSucc)) :
    (∑ p : Fin (w (Fin.last (l + 2))),
        Λ (Fin.castAdd (weightCount fun m : Fin (l + 2) ↦ w m.castSucc)
          ⟨p.1 * w (Fin.last (l + 1)).castSucc + j'.1, layer_flat_lt p j'⟩) * x p) =
      ∑ p : Fin (w (Fin.last (l + 1)).succ),
        Λ (weightIndex w (Fin.last (l + 1)) p j') *
          net.layerValue x Λ (Fin.last (l + 1)).succ p :=
  Finset.sum_congr rfl fun p _ ↦ by
    have hv : net.layerValue x Λ (Fin.last (l + 1)).succ p = x p :=
      congrFun (congrArg WithLp.ofLp (net.layerValue_last x Λ)) p
    rw [weightIndex_succ_last w p j', hv]

private lemma tail_weighted_sum_eq {l : ℕ} {w : Fin (l + 3) → ℕ}
    (net : FeedForwardNetwork (l + 1) w) (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 2)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (k : Fin (l + 1))
    (j' : Fin (w k.castSucc.castSucc)) :
    (∑ p : Fin (w k.succ.castSucc),
        tailWeights w Λ (weightIndex (fun m : Fin (l + 2) ↦ w m.castSucc) k p j') *
          net.tail.layerValue (net.topHiddenStep x Λ) (tailWeights w Λ) k.succ p) =
      ∑ p : Fin (w k.castSucc.succ),
        Λ (weightIndex w k.castSucc p j') * net.layerValue x Λ k.castSucc.succ p :=
  Finset.sum_congr rfl fun p _ ↦ by
    have hv : net.layerValue x Λ k.castSucc.succ p =
        net.tail.layerValue (net.topHiddenStep x Λ) (tailWeights w Λ) k.succ p :=
      congrFun (congrArg WithLp.ofLp (net.layerValue_succ_castSucc x Λ k.succ)) p
    rw [weightIndex_succ_castSucc w k p j', tailWeights_apply, hv]

/-- Forward recurrence at the output layer `0`: each output coordinate is the weighted sum of
layer `1` values. -/
theorem layerValue_zero_apply {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (j' : Fin (w 0)) :
    net.layerValue x Λ 0 j' = ∑ j : Fin (w (0 : Fin (l + 1)).succ),
      Λ (weightIndex w 0 j j') * net.layerValue x Λ (0 : Fin (l + 1)).succ j := by
  induction l with
  | zero =>
    rw [layerValue_zero, eval_zero_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hv : net.layerValue x Λ (0 : Fin 1).succ j = x j :=
      congrFun (congrArg WithLp.ofLp (net.layerValue_last x Λ)) j
    rw [weightIndex_zero w j j', hv]
  | succ l ih =>
    rw [layerValue_zero, eval_succ_def]
    have h0 := ih net.tail (net.topHiddenStep x Λ) (tailWeights w Λ) j'
    rw [layerValue_zero] at h0
    exact h0.trans (tail_weighted_sum_eq net x Λ 0 j')

/-- Forward recurrence at hidden layer `i.succ.castSucc` (`i : Fin l`): each hidden node applies
`net.act i j'` to the weighted sum of incoming values from upper layer `i.succ.succ`. -/
theorem layerValue_hidden_apply {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (i : Fin l) (j' : Fin (w i.succ.castSucc)) :
    net.layerValue x Λ i.succ.castSucc j' = net.act i j'
      (∑ j : Fin (w i.succ.succ),
        Λ (weightIndex w i.succ j j') * net.layerValue x Λ i.succ.succ j) := by
  induction l with
  | zero => exact i.elim0
  | succ l ih =>
    revert j'; refine Fin.lastCases ?_ ?_ i
    · intro j'
      have hlhs : net.layerValue x Λ (Fin.last l).succ.castSucc j' = net.topHiddenStep x Λ j' :=
        congrFun (congrArg WithLp.ofLp
          ((net.layerValue_succ_castSucc x Λ (Fin.last (l + 1))).trans
            (net.tail.layerValue_last (net.topHiddenStep x Λ) (tailWeights w Λ)))) j'
      rw [hlhs, topHiddenStep_apply]; congr 1; exact top_weighted_sum_eq net x Λ j'
    · intro k j'
      have hlhs : net.layerValue x Λ k.castSucc.succ.castSucc j' =
          net.tail.layerValue (net.topHiddenStep x Λ) (tailWeights w Λ) k.succ.castSucc j' :=
        congrFun (congrArg WithLp.ofLp (net.layerValue_succ_castSucc x Λ k.succ.castSucc)) j'
      rw [hlhs, ih net.tail (net.topHiddenStep x Λ) (tailWeights w Λ) k j', tail_act]
      congr 1; exact tail_weighted_sum_eq net x Λ k.succ j'

/-- Unified forward-propagation recurrence across all non-input layers `i.castSucc`
(`i : Fin (l + 1)`). -/
theorem layerValue_castSucc_apply {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (i : Fin (l + 1)) (j' : Fin (w i.castSucc)) :
    net.layerValue x Λ i.castSucc j' = net.layerAct i j'
      (∑ j : Fin (w i.succ), Λ (weightIndex w i j j') * net.layerValue x Λ i.succ j) := by
  revert j'; refine Fin.cases ?_ ?_ i
  · intro j'
    let j₀ : Fin (w 0) := j'
    change net.layerValue x Λ 0 j₀ = net.layerAct 0 j₀ _
    rw [layerAct_zero, id_eq, net.layerValue_zero_apply x Λ j₀]
  · intro k j'; rw [layerAct_succ]; exact net.layerValue_hidden_apply x Λ k j'

/-! ### Recursive backward propagation -/

private def tailOutGrad {l : ℕ} {w : Fin (l + 3) → ℕ}
    (g₀ : EuclideanSpace ℝ (Fin (w 0))) : EuclideanSpace ℝ (Fin (w (0 : Fin (l + 2)).castSucc)) :=
  g₀

/-- Recursive backward-propagation operator taking input `x`, weights `Λ`, and output-layer
sensitivity `g₀ ∈ ℝ^{n_0}`, returning `(g_in, dΛ)` of input sensitivity and flat weight gradient. -/
noncomputable def backpropFromOutputGrad :
    {l : ℕ} → {w : Fin (l + 2) → ℕ} → FeedForwardNetwork l w →
    EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (weightCount w)) →
    EuclideanSpace ℝ (Fin (w 0)) →
    EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) × EuclideanSpace ℝ (Fin (weightCount w))
  | 0, w, _, x, Λ, g₀ =>
      (WithLp.toLp 2 fun j : Fin (w 1) ↦
          ∑ j' : Fin (w 0), g₀ j' * Λ ⟨j.1 * w 0 + j'.1, layer_flat_lt j j'⟩,
       WithLp.toLp 2 fun k : Fin (w 1 * w 0) ↦ g₀ k.modNat * x k.divNat)
  | l + 1, w, net, x, Λ, g₀ =>
      let nTail := weightCount (fun i : Fin (l + 2) ↦ w i.castSucc)
      let res := net.tail.backpropFromOutputGrad
        (net.topHiddenStep x Λ) (tailWeights w Λ) (tailOutGrad g₀)
      let δHid : Fin (w (Fin.last (l + 1)).castSucc) → ℝ := fun j' ↦
        res.1 j' * deriv (net.act (Fin.last l) j')
          (∑ p : Fin (w (Fin.last (l + 2))),
            Λ (Fin.castAdd nTail
              ⟨p.1 * w (Fin.last (l + 1)).castSucc + j'.1, layer_flat_lt p j'⟩) * x p)
      (WithLp.toLp 2 fun j : Fin (w (Fin.last (l + 2))) ↦
          ∑ j' : Fin (w (Fin.last (l + 1)).castSucc),
            δHid j' * Λ (Fin.castAdd nTail
              ⟨j.1 * w (Fin.last (l + 1)).castSucc + j'.1, layer_flat_lt j j'⟩),
       WithLp.toLp 2 (Fin.addCases
          (fun k : Fin (w (Fin.last (l + 2)) * w (Fin.last (l + 1)).castSucc) ↦
            δHid k.modNat * x k.divNat)
          (fun k : Fin nTail ↦ res.2 k)))

private noncomputable def sensAux :
    {l : ℕ} → {w : Fin (l + 2) → ℕ} → FeedForwardNetwork l w →
    EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (weightCount w)) →
    EuclideanSpace ℝ (Fin (w 0)) → (i : Fin (l + 2)) → EuclideanSpace ℝ (Fin (w i))
  | 0, _, net, x, Λ, g₀ => Fin.lastCases (net.backpropFromOutputGrad x Λ g₀).1
      (fun i₀ : Fin 1 ↦ Fin.cases g₀ (fun j : Fin 0 ↦ j.elim0) i₀)
  | _ + 1, w, net, x, Λ, g₀ => Fin.lastCases (net.backpropFromOutputGrad x Λ g₀).1
      (fun i' ↦ net.tail.sensAux (net.topHiddenStep x Λ) (tailWeights w Λ) (tailOutGrad g₀) i')

private lemma sensAux_last {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (g₀ : EuclideanSpace ℝ (Fin (w 0))) :
    net.sensAux x Λ g₀ (Fin.last (l + 1)) = (net.backpropFromOutputGrad x Λ g₀).1 := by
  cases l <;> { unfold sensAux; exact Fin.lastCases_last }

private lemma sensAux_succ_castSucc {l : ℕ} {w : Fin (l + 3) → ℕ}
    (net : FeedForwardNetwork (l + 1) w) (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 2)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w)))
    (g₀ : EuclideanSpace ℝ (Fin (w 0))) (i : Fin (l + 2)) :
    net.sensAux x Λ g₀ i.castSucc =
      net.tail.sensAux (net.topHiddenStep x Λ) (tailWeights w Λ) (tailOutGrad g₀) i := by
  conv_lhs => unfold sensAux
  exact Fin.lastCases_castSucc i

private lemma sensAux_zero {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
    (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (g₀ : EuclideanSpace ℝ (Fin (w 0))) :
    net.sensAux x Λ g₀ 0 = g₀ := by
  induction l with
  | zero =>
    change net.sensAux x Λ g₀ (0 : Fin 1).castSucc = g₀
    conv_lhs => unfold sensAux
    exact Fin.lastCases_castSucc (0 : Fin 1)
  | succ l ih =>
    change net.sensAux x Λ g₀ (0 : Fin (l + 2)).castSucc = g₀
    rw [sensAux_succ_castSucc]; exact ih net.tail (net.topHiddenStep x Λ) (tailWeights w Λ) _

private lemma sensAux_and_backprop_apply {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (g₀ : EuclideanSpace ℝ (Fin (w 0)))
    (i : Fin (l + 1)) (j : Fin (w i.succ)) :
    (net.sensAux x Λ g₀ i.succ j = ∑ j' : Fin (w i.castSucc),
        net.sensAux x Λ g₀ i.castSucc j' * deriv (net.layerAct i j')
          (∑ p : Fin (w i.succ), Λ (weightIndex w i p j') * net.layerValue x Λ i.succ p) *
          Λ (weightIndex w i j j')) ∧
    (∀ j' : Fin (w i.castSucc),
      (net.backpropFromOutputGrad x Λ g₀).2 (weightIndex w i j j') =
        net.sensAux x Λ g₀ i.castSucc j' * deriv (net.layerAct i j')
          (∑ p : Fin (w i.succ), Λ (weightIndex w i p j') * net.layerValue x Λ i.succ p) *
          net.layerValue x Λ i.succ j) := by
  induction l with
  | zero =>
    revert j; refine Fin.cases ?_ (fun k ↦ k.elim0) i; intro j
    have h1 : net.sensAux x Λ g₀ (0 : Fin 1).succ j = (net.backpropFromOutputGrad x Λ g₀).1 j :=
      congrFun (congrArg WithLp.ofLp (net.sensAux_last x Λ g₀)) j
    have hv : net.layerValue x Λ (0 : Fin 1).succ j = x j :=
      congrFun (congrArg WithLp.ofLp (net.layerValue_last x Λ)) j
    have h0 : ∀ j', net.sensAux x Λ g₀ (0 : Fin 1).castSucc j' = g₀ j' := fun j' ↦
      congrFun (congrArg WithLp.ofLp (net.sensAux_zero x Λ g₀)) j'
    refine ⟨?_, fun j' ↦ ?_⟩
    · rw [h1]; unfold backpropFromOutputGrad; dsimp only
      exact Finset.sum_congr rfl fun j' _ ↦ by rw [h0 j', layerAct_zero, deriv_id, mul_one]; rfl
    · rw [weightIndex_zero, h0 j', layerAct_zero, deriv_id, mul_one, hv]
      unfold backpropFromOutputGrad
      change g₀ (⟨j.1 * w 0 + j'.1, layer_flat_lt j j'⟩ : Fin (w 1 * w 0)).modNat *
        x (⟨j.1 * w 0 + j'.1, layer_flat_lt j j'⟩ : Fin (w 1 * w 0)).divNat = g₀ j' * x j
      rw [flat_modNat, flat_divNat]
  | succ l ih =>
    revert j; refine Fin.lastCases ?_ ?_ i
    · intro j
      have h1 : net.sensAux x Λ g₀ (Fin.last (l + 1)).succ j =
          (net.backpropFromOutputGrad x Λ g₀).1 j :=
        congrFun (congrArg WithLp.ofLp (net.sensAux_last x Λ g₀)) j
      have hv : net.layerValue x Λ (Fin.last (l + 1)).succ j = x j :=
        congrFun (congrArg WithLp.ofLp (net.layerValue_last x Λ)) j
      have h2 : ∀ j', net.sensAux x Λ g₀ (Fin.last (l + 1)).castSucc j' =
          (net.tail.backpropFromOutputGrad
            (net.topHiddenStep x Λ) (tailWeights w Λ) (tailOutGrad g₀)).1 j' :=
        fun j' ↦ congrFun (congrArg WithLp.ofLp
          ((net.sensAux_succ_castSucc x Λ g₀ (Fin.last (l + 1))).trans
            (net.tail.sensAux_last (net.topHiddenStep x Λ) (tailWeights w Λ) (tailOutGrad g₀)))) j'
      have hact : ∀ j', net.layerAct (Fin.last (l + 1)) j' = net.act (Fin.last l) j' :=
        net.layerAct_succ (Fin.last l)
      refine ⟨?_, fun j' ↦ ?_⟩
      · rw [h1]; conv_lhs => unfold backpropFromOutputGrad
        dsimp only; exact Finset.sum_congr rfl fun j' _ ↦ by
          rw [h2 j', hact j', weightIndex_succ_last w j j', top_weighted_sum_eq net x Λ j']
      · rw [weightIndex_succ_last w j j', h2 j', hact j', hv, ← top_weighted_sum_eq net x Λ j']
        conv_lhs => unfold backpropFromOutputGrad
        dsimp only; rw [Fin.addCases_left, flat_modNat, flat_divNat]
    · intro k j
      have h1 : net.sensAux x Λ g₀ k.castSucc.succ j =
          net.tail.sensAux (net.topHiddenStep x Λ) (tailWeights w Λ) (tailOutGrad g₀) k.succ j :=
        congrFun (congrArg WithLp.ofLp (net.sensAux_succ_castSucc x Λ g₀ k.succ)) j
      have hv : net.layerValue x Λ k.castSucc.succ j =
          net.tail.layerValue (net.topHiddenStep x Λ) (tailWeights w Λ) k.succ j :=
        congrFun (congrArg WithLp.ofLp (net.layerValue_succ_castSucc x Λ k.succ)) j
      have h2 : ∀ j', net.sensAux x Λ g₀ k.castSucc.castSucc j' =
          net.tail.sensAux (net.topHiddenStep x Λ) (tailWeights w Λ) (tailOutGrad g₀)
            k.castSucc j' := fun j' ↦
        congrFun (congrArg WithLp.ofLp (net.sensAux_succ_castSucc x Λ g₀ k.castSucc)) j'
      have ih_k := ih net.tail (net.topHiddenStep x Λ) (tailWeights w Λ) (tailOutGrad g₀) k j
      refine ⟨?_, fun j' ↦ ?_⟩
      · rw [h1, ih_k.1]; exact Finset.sum_congr rfl fun j' _ ↦ by
          rw [h2 j', tail_layerAct, weightIndex_succ_castSucc w k j j', tailWeights_apply,
            tail_weighted_sum_eq net x Λ k j']
      · rw [weightIndex_succ_castSucc w k j j', h2 j', ← tail_layerAct, hv,
          ← tail_weighted_sum_eq net x Λ k j']
        conv_lhs => unfold backpropFromOutputGrad
        dsimp only; rw [Fin.addCases_right]; exact ih_k.2 j'

section BackpropAPI

variable {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
  (E : EuclideanSpace ℝ (Fin (w 0)) → EuclideanSpace ℝ (Fin (w 0)) → ℝ)
  (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
  (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (y : EuclideanSpace ℝ (Fin (w 0)))

/-- Layerwise node sensitivity `∂E(F(x, Λ), y)/∂z^i ∈ ℝ^{n_i}` computed by backward propagation
from the output error gradient `∇_z E(F(x, Λ), y)`. -/
noncomputable def layerSensitivity : (i : Fin (l + 2)) → EuclideanSpace ℝ (Fin (w i)) :=
  net.sensAux x Λ (gradient (fun z ↦ E z y) (net.eval x Λ))

/-- At the output layer `0`, `layerSensitivity` equals `gradient (fun z ↦ E z y) (net.eval x Λ)`. -/
@[simp] theorem layerSensitivity_zero :
    net.layerSensitivity E x Λ y 0 = gradient (fun z ↦ E z y) (net.eval x Λ) :=
  net.sensAux_zero x Λ _

/-- At the input layer `Fin.last (l + 1)`, `layerSensitivity` equals the first component of
`backpropFromOutputGrad`. -/
@[simp] theorem layerSensitivity_last :
    net.layerSensitivity E x Λ y (Fin.last (l + 1)) =
      (net.backpropFromOutputGrad x Λ (gradient (fun z ↦ E z y) (net.eval x Λ))).1 :=
  net.sensAux_last x Λ _

/-- Flat weight gradient `∂E(F(x, Λ), y)/∂Λ ∈ ℝ^N` computed by recursive backward propagation. -/
noncomputable def backpropGrad : EuclideanSpace ℝ (Fin (weightCount w)) :=
  (net.backpropFromOutputGrad x Λ (gradient (fun z ↦ E z y) (net.eval x Λ))).2

/-- Definitional unfolding of `FeedForwardNetwork.backpropGrad`. -/
theorem backpropGrad_def :
    net.backpropGrad E x Λ y =
      (net.backpropFromOutputGrad x Λ (gradient (fun z ↦ E z y) (net.eval x Λ))).2 := by rfl

/-- Backward-propagation recurrence for node sensitivities `∂E/∂z^{i+1}_j` across all layer
transitions `i : Fin (l + 1)`. -/
theorem layerSensitivity_succ_apply (i : Fin (l + 1)) (j : Fin (w i.succ)) :
    net.layerSensitivity E x Λ y i.succ j = ∑ j' : Fin (w i.castSucc),
      net.layerSensitivity E x Λ y i.castSucc j' * deriv (net.layerAct i j')
        (∑ p : Fin (w i.succ), Λ (weightIndex w i p j') * net.layerValue x Λ i.succ p) *
        Λ (weightIndex w i j j') :=
  (net.sensAux_and_backprop_apply x Λ _ i j).1

/-- Backward-propagation coordinate formula for weight derivatives `∂E/∂λ^{i+1}_{j, j'}` across all
layer transitions `i : Fin (l + 1)`. -/
theorem backpropGrad_weightIndex_apply
    (i : Fin (l + 1)) (j : Fin (w i.succ)) (j' : Fin (w i.castSucc)) :
    net.backpropGrad E x Λ y (weightIndex w i j j') =
      net.layerSensitivity E x Λ y i.castSucc j' * deriv (net.layerAct i j')
        (∑ p : Fin (w i.succ), Λ (weightIndex w i p j') * net.layerValue x Λ i.succ p) *
        net.layerValue x Λ i.succ j :=
  (net.sensAux_and_backprop_apply x Λ _ i j).2 j'

end BackpropAPI

/-! ### Chain-rule correctness -/

private lemma hasFDerivAt_toLp_fin {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} {g : H → EuclideanSpace ℝ (Fin m)} {f' : Fin m → H →L[ℝ] ℝ} {p : H}
    (hf : ∀ i : Fin m, HasFDerivAt (fun q ↦ g q i) (f' i) p) :
    HasFDerivAt g
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi f')) p :=
  ((PiLp.hasFDerivAt_toLp 2 (fun i ↦ g p i)).comp p (hasFDerivAt_pi.mpr hf)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by ext i; rfl)

private lemma hasFDerivAt_weighted_sum {nIn nOut N : ℕ} (idx : Fin nIn → Fin nOut → Fin N)
    (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin N)) (j' : Fin nOut) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin N) ↦
        ∑ j : Fin nIn, q.2 (idx j j') * q.1 j)
      (∑ j : Fin nIn,
        (Λ (idx j j') • ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin nIn)) (EuclideanSpace ℝ (Fin N)))) +
         x j • ((EuclideanSpace.proj (𝕜 := ℝ) (idx j j')).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nIn)) (EuclideanSpace ℝ (Fin N))))))
      (x, Λ) :=
  HasFDerivAt.fun_sum fun j _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) (idx j j')).hasFDerivAt).comp (x, Λ)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nIn))
        (EuclideanSpace ℝ (Fin N))).hasFDerivAt).fun_mul
    (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp (x, Λ)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin nIn))
        (EuclideanSpace ℝ (Fin N))).hasFDerivAt)

private lemma hasFDerivAt_eval_joint {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) (hact : ∀ i j, Differentiable ℝ (net.act i j))
    {u : EuclideanSpace ℝ (Fin (w 0)) → ℝ}
    (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (hu : DifferentiableAt ℝ u (net.eval x Λ)) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) ×
          EuclideanSpace ℝ (Fin (weightCount w)) ↦ u (net.eval p.1 p.2))
      ((innerSL ℝ (net.backpropFromOutputGrad x Λ (gradient u (net.eval x Λ))).1).comp
          (ContinuousLinearMap.fst ℝ _ _) +
        (innerSL ℝ (net.backpropFromOutputGrad x Λ (gradient u (net.eval x Λ))).2).comp
          (ContinuousLinearMap.snd ℝ _ _))
      (x, Λ) := by
  induction l with
  | zero =>
    let idx : Fin (w 1) → Fin (w 0) → Fin (w 1 * w 0) :=
      fun j j' ↦ ⟨j.1 * w 0 + j'.1, layer_flat_lt j j'⟩
    have heval := hasFDerivAt_toLp_fin
      (g := fun p : EuclideanSpace ℝ (Fin (w 1)) × EuclideanSpace ℝ (Fin (w 1 * w 0)) ↦
        net.eval p.1 p.2) fun j' ↦ by
      simpa only [eval_zero_apply] using hasFDerivAt_weighted_sum idx x Λ j'
    refine (hu.hasGradientAt.hasFDerivAt.comp (x, Λ) heval).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨δx, δΛ⟩ ↦ ?_)
    conv_rhs => unfold backpropFromOutputGrad
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.pi_apply,
      sum_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
      EuclideanSpace.proj, PiLp.proj_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [sum_fin_mul]
    simp only [flat_modNat, flat_divNat, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by dsimp only [idx]; ring
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by
        dsimp only [idx]; ring
  | succ l ih =>
    let w' : Fin (l + 2) → ℕ := fun m ↦ w m.castSucc
    let nTail := weightCount w'
    let idx : Fin (w (Fin.last (l + 2))) → Fin (w (Fin.last (l + 1)).castSucc) →
        Fin (weightCount w) := fun p j' ↦ Fin.castAdd nTail
      ⟨p.1 * w (Fin.last (l + 1)).castSucc + j'.1, layer_flat_lt p j'⟩
    let u' : EuclideanSpace ℝ (Fin (w' 0)) → ℝ := u
    have hu_tail : DifferentiableAt ℝ u'
        (net.tail.eval (net.topHiddenStep x Λ) (tailWeights w Λ)) := by
      change DifferentiableAt ℝ u _; rwa [← eval_succ_def]
    have hact_tail : ∀ i j, Differentiable ℝ (net.tail.act i j) := fun i j ↦ by
      rw [tail_act]; exact hact i.castSucc j
    have ih_tail := ih net.tail (u := u') hact_tail
      (net.topHiddenStep x Λ) (tailWeights w Λ) hu_tail
    have htop := hasFDerivAt_toLp_fin
      (g := fun q : EuclideanSpace ℝ (Fin (w (Fin.last (l + 2)))) ×
        EuclideanSpace ℝ (Fin (weightCount w)) ↦ net.topHiddenStep q.1 q.2) fun j' ↦ by
      simpa only [topHiddenStep_apply, Function.comp_def] using
        (hact (Fin.last l) j' _).hasDerivAt.comp_hasFDerivAt (x, Λ)
          (hasFDerivAt_weighted_sum idx x Λ j')
    have htailW := hasFDerivAt_toLp_fin
      (g := fun q : EuclideanSpace ℝ (Fin (w (Fin.last (l + 2)))) ×
        EuclideanSpace ℝ (Fin (weightCount w)) ↦ tailWeights w q.2) fun k ↦
      (((EuclideanSpace.proj (𝕜 := ℝ)
        (Fin.natAdd (w (Fin.last (l + 2)) * w (Fin.last (l + 1)).castSucc) k)).hasFDerivAt).comp
        (x, Λ) (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (w (Fin.last (l + 2)))))
          (EuclideanSpace ℝ (Fin (weightCount w)))).hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ tailWeights_apply w q.2 k)
    have hcomp := HasFDerivAt.comp (x, Λ) ih_tail (htop.prodMk htailW)
    have hfun_eq : ((fun p' ↦ u' (net.tail.eval p'.1 p'.2)) ∘
        fun q : EuclideanSpace ℝ (Fin (w (Fin.last (l + 2)))) ×
            EuclideanSpace ℝ (Fin (weightCount w)) ↦
          (net.topHiddenStep q.1 q.2, tailWeights w q.2)) = fun q ↦ u (net.eval q.1 q.2) :=
      funext fun q ↦ congrArg u (net.eval_succ_def q.1 q.2).symm
    rw [hfun_eq] at hcomp
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun ⟨δx, δΛ⟩ ↦ ?_)
    have hgrad_eq : gradient u' (net.tail.eval (net.topHiddenStep x Λ) (tailWeights w Λ)) =
        tailOutGrad (gradient u (net.eval x Λ)) :=
      congrArg (gradient u) (net.eval_succ_def x Λ).symm
    rw [hgrad_eq]; conv_rhs => unfold backpropFromOutputGrad
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      sum_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
      EuclideanSpace.proj, PiLp.proj_apply, innerSL_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [sum_fin_mul]
    simp only [flat_modNat, flat_divNat]
    set res := net.tail.backpropFromOutputGrad (net.topHiddenStep x Λ) (tailWeights w Λ)
      (tailOutGrad (gradient u (net.eval x Λ)))
    let δHid : Fin (w (Fin.last (l + 1)).castSucc) → ℝ := fun j' ↦
      res.1 j' * deriv (net.act (Fin.last l) j')
        (∑ p : Fin (w (Fin.last (l + 2))), Λ (idx p j') * x p)
    have hstep : ∀ j' : Fin (w (Fin.last (l + 1)).castSucc),
        (deriv (net.act (Fin.last l) j') (∑ p, Λ (idx p j') * x p) *
          ∑ p, (Λ (idx p j') * δx p + x p * δΛ (idx p j'))) * res.1 j' =
        ∑ p, (δx p * (δHid j' * Λ (idx p j')) + δΛ (idx p j') * (δHid j' * x p)) := fun j' ↦ by
      dsimp only [δHid, idx]
      rw [mul_comm _ (res.1 j'), ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [add_assoc]; congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    · congr 1; rw [Finset.sum_comm]

/-- Chain-rule correctness of recursive backward propagation: the weight map
`Λ' ↦ E (net.eval x Λ') y` has gradient `net.backpropGrad E x Λ y` at `Λ` whenever all hidden
activations are differentiable and `z ↦ E z y` is differentiable at `net.eval x Λ`. -/
theorem hasGradientAt_eval_error {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) (hact : ∀ i j, Differentiable ℝ (net.act i j))
    {E : EuclideanSpace ℝ (Fin (w 0)) → EuclideanSpace ℝ (Fin (w 0)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1))))}
    {Λ : EuclideanSpace ℝ (Fin (weightCount w))} {y : EuclideanSpace ℝ (Fin (w 0))}
    (hE : DifferentiableAt ℝ (fun z ↦ E z y) (net.eval x Λ)) :
    HasGradientAt (fun Λ' ↦ E (net.eval x Λ') y) (net.backpropGrad E x Λ y) Λ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hinj : HasFDerivAt (fun Λ' : EuclideanSpace ℝ (Fin (weightCount w)) ↦ (x, Λ'))
      ((0 : EuclideanSpace ℝ (Fin (weightCount w)) →L[ℝ]
          EuclideanSpace ℝ (Fin (w (Fin.last (l + 1))))).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (weightCount w)))))
      Λ := (hasFDerivAt_const x Λ).prodMk (hasFDerivAt_id Λ)
  refine ((net.hasFDerivAt_eval_joint hact x Λ hE).comp Λ hinj).congr_fderiv ?_
  ext δΛ; simp [backpropGrad_def]

/-- Gradient identity `∇_Λ E(F(x, Λ), y) = net.backpropGrad E x Λ y` whenever all hidden
activations are differentiable and `z ↦ E z y` is differentiable at `net.eval x Λ`. -/
theorem gradient_eval_error {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) (hact : ∀ i j, Differentiable ℝ (net.act i j))
    {E : EuclideanSpace ℝ (Fin (w 0)) → EuclideanSpace ℝ (Fin (w 0)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1))))}
    {Λ : EuclideanSpace ℝ (Fin (weightCount w))} {y : EuclideanSpace ℝ (Fin (w 0))}
    (hE : DifferentiableAt ℝ (fun z ↦ E z y) (net.eval x Λ)) :
    gradient (fun Λ' ↦ E (net.eval x Λ') y) Λ = net.backpropGrad E x Λ y :=
  (net.hasGradientAt_eval_error hact hE).gradient

/-! ### Classical and augmented back-propagation algorithms -/

section IterationAPI

variable {l : ℕ} {w : Fin (l + 2) → ℕ} (net : FeedForwardNetwork l w)
  (E : EuclideanSpace ℝ (Fin (w 0)) → EuclideanSpace ℝ (Fin (w 0)) → ℝ)
  (g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0)))
  (α : EuclideanSpace ℝ (Fin (weightCount w)) → ℝ) (η : ℕ → ℝ) (φ : ℝ)
  (x : ℕ → EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
  (Λ₀ : EuclideanSpace ℝ (Fin (weightCount w)))

/-- Classical back-propagation weight iteration updating
`Λ(k + 1) = Λ(k) - η_k • net.backpropGrad E (x k) (Λ k) (g (x k))` from initial weights `Λ₀`. -/
noncomputable def classicalBackpropIter : ℕ → EuclideanSpace ℝ (Fin (weightCount w))
  | 0 => Λ₀
  | k + 1 =>
      let Λk := classicalBackpropIter k
      Λk - η k • net.backpropGrad E (x k) Λk (g (x k))

/-- Augmented back-propagation weight iteration updating
`Λ(k + 1) = Λ(k) - (η_k / φ) • (net.backpropGrad E (x k) (Λ k) (g (x k)) + gradient α (Λ k))`
from initial weights `Λ₀`. -/
noncomputable def augBackpropIter : ℕ → EuclideanSpace ℝ (Fin (weightCount w))
  | 0 => Λ₀
  | k + 1 =>
      let Λk := augBackpropIter k
      Λk - (η k / φ) • (net.backpropGrad E (x k) Λk (g (x k)) + gradient α Λk)

/-- Initial step of `FeedForwardNetwork.classicalBackpropIter`. -/
@[simp, grind =] theorem classicalBackpropIter_zero :
    net.classicalBackpropIter E g η x Λ₀ 0 = Λ₀ := by rfl

/-- Successor step of `FeedForwardNetwork.classicalBackpropIter`. -/
@[simp, grind =] theorem classicalBackpropIter_succ (k : ℕ) :
    net.classicalBackpropIter E g η x Λ₀ (k + 1) =
      net.classicalBackpropIter E g η x Λ₀ k -
        η k • net.backpropGrad E (x k) (net.classicalBackpropIter E g η x Λ₀ k) (g (x k)) := by
  rfl

/-- Initial step of `FeedForwardNetwork.augBackpropIter`. -/
@[simp, grind =] theorem augBackpropIter_zero :
    net.augBackpropIter E g α η φ x Λ₀ 0 = Λ₀ := by rfl

/-- Successor step of `FeedForwardNetwork.augBackpropIter`. -/
@[simp, grind =] theorem augBackpropIter_succ (k : ℕ) :
    net.augBackpropIter E g α η φ x Λ₀ (k + 1) =
      net.augBackpropIter E g α η φ x Λ₀ k -
        (η k / φ) •
          (net.backpropGrad E (x k) (net.augBackpropIter E g α η φ x Λ₀ k) (g (x k)) +
            gradient α (net.augBackpropIter E g α η φ x Λ₀ k)) := by rfl

end IterationAPI

/-- Agreement between the augmented back-propagation iteration `augBackpropIter` and the stochastic
gradient descent iteration `sgdIter` applied to the augmented sample loss
`(Λ', x') ↦ E (net.eval x' Λ') (g x') + α Λ'`. -/
theorem augBackpropIter_eq_sgdIter {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) (hact : ∀ i j, Differentiable ℝ (net.act i j))
    {E : EuclideanSpace ℝ (Fin (w 0)) → EuclideanSpace ℝ (Fin (w 0)) → ℝ}
    {g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0))}
    {α : EuclideanSpace ℝ (Fin (weightCount w)) → ℝ} (hα : Differentiable ℝ α)
    (η : ℕ → ℝ) (φ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
    (Λ₀ : EuclideanSpace ℝ (Fin (weightCount w)))
    (hE : ∀ j, DifferentiableAt ℝ (fun z ↦ E z (g (x j)))
      (net.eval (x j) (net.augBackpropIter E g α η φ x Λ₀ j))) (k : ℕ) :
    net.augBackpropIter E g α η φ x Λ₀ k =
      sgdIter (fun Λ' x' ↦ E (net.eval x' Λ') (g x') + α Λ') η φ x Λ₀ k := by
  induction k with
  | zero => rw [augBackpropIter_zero, sgdIter_zero]
  | succ j ih =>
    rw [augBackpropIter_succ, sgdIter_succ, ← ih]
    let Λj := net.augBackpropIter E g α η φ x Λ₀ j
    have hgE := net.hasGradientAt_eval_error hact (hE j)
    have hadd := TauCeti.gradient_add (f := fun Λ' ↦ E (net.eval (x j) Λ') (g (x j)))
      (g := α) (x := Λj) hgE.differentiableAt (hα Λj)
    change _ - _ • (net.backpropGrad E (x j) Λj (g (x j)) + gradient α Λj) =
      _ - _ • gradient ((fun Λ' ↦ E (net.eval (x j) Λ') (g (x j))) + α) Λj
    rw [hadd, hgE.gradient]

/-- Agreement between classical back-propagation `classicalBackpropIter` and `sgdIter` with unit
normalization `φ = 1`. -/
theorem classicalBackpropIter_eq_sgdIter {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) (hact : ∀ i j, Differentiable ℝ (net.act i j))
    {E : EuclideanSpace ℝ (Fin (w 0)) → EuclideanSpace ℝ (Fin (w 0)) → ℝ}
    {g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0))}
    (η : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
    (Λ₀ : EuclideanSpace ℝ (Fin (weightCount w)))
    (hE : ∀ j, DifferentiableAt ℝ (fun z ↦ E z (g (x j)))
      (net.eval (x j) (net.classicalBackpropIter E g η x Λ₀ j))) (k : ℕ) :
    net.classicalBackpropIter E g η x Λ₀ k =
      sgdIter (fun Λ' x' ↦ E (net.eval x' Λ') (g x')) η 1 x Λ₀ k := by
  induction k with
  | zero => rw [classicalBackpropIter_zero, sgdIter_zero]
  | succ j ih =>
    rw [classicalBackpropIter_succ, sgdIter_succ, ← ih, div_one,
      net.gradient_eval_error hact (hE j)]

/-! ### Joint `ContDiff` smoothness of forward evaluation -/

/-- Joint `C^n` smoothness of `(x, Λ) ↦ net.eval x Λ` on the product space whenever all hidden
activations are `C^n` smooth. -/
theorem contDiff_eval {l : ℕ} {w : Fin (l + 2) → ℕ} {n : WithTop ℕ∞}
    (net : FeedForwardNetwork l w) (hact : ∀ i j, ContDiff ℝ n (net.act i j)) :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) ×
        EuclideanSpace ℝ (Fin (weightCount w)) ↦ net.eval p.1 p.2) := by
  induction l with
  | zero =>
    refine contDiff_piLp' 2 fun j' ↦ ?_
    simp only [eval_zero_apply]
    exact ContDiff.sum fun j _ ↦
      ((contDiff_piLp_apply 2).comp contDiff_snd).mul ((contDiff_piLp_apply 2).comp contDiff_fst)
  | succ l ih =>
    have htop : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin (w (Fin.last (l + 2)))) ×
        EuclideanSpace ℝ (Fin (weightCount w)) ↦ net.topHiddenStep p.1 p.2) := by
      refine contDiff_piLp' 2 fun j' ↦ ?_
      simp only [topHiddenStep_apply]
      exact (hact (Fin.last l) j').comp (ContDiff.sum fun j _ ↦
        ((contDiff_piLp_apply 2).comp contDiff_snd).mul
          ((contDiff_piLp_apply 2).comp contDiff_fst))
    have htail : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin (w (Fin.last (l + 2)))) ×
        EuclideanSpace ℝ (Fin (weightCount w)) ↦ tailWeights w p.2) := by
      refine contDiff_piLp' 2 fun k ↦ ?_
      simp only [tailWeights_apply]; exact (contDiff_piLp_apply 2).comp contDiff_snd
    have hact_tail : ∀ i j, ContDiff ℝ n (net.tail.act i j) := fun i j ↦ by
      rw [tail_act]; exact hact i.castSucc j
    have hcomp := (ih net.tail hact_tail).comp (htop.prodMk htail)
    have hfun_eq : ((fun q ↦ net.tail.eval q.1 q.2) ∘
        fun p : EuclideanSpace ℝ (Fin (w (Fin.last (l + 2)))) ×
            EuclideanSpace ℝ (Fin (weightCount w)) ↦
          (net.topHiddenStep p.1 p.2, tailWeights w p.2)) = fun p ↦ net.eval p.1 p.2 :=
      funext fun p ↦ (net.eval_succ_def p.1 p.2).symm
    rwa [hfun_eq] at hcomp

end FeedForwardNetwork
end Papers.arxiv_2104_00539
