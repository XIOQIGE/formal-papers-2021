module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedi Xia, Vai Suliafu, Hangjie Ji, Tan M.
   Nguyen, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang, "Heavy Ball Neural Ordinary
   Differential Equations", arXiv:2110.04840 (v1), https://arxiv.org/abs/2110.04840. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Discrete Recurrent Neural Network Cell and Backpropagation-Through-Time Derivatives

This module formalizes the discrete Recurrent Neural Network (RNN) cell update, multi-step
rollout, exact Fréchet derivative backpropagation-through-time (BPTT) chain rule, and the
counterexample to the transposed weight factor and omitted bias from Appendix C of *Heavy Ball
Neural Ordinary Differential Equations* (`arXiv:2110.04840v1`). All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_04840.rnnPreActivation`, `Papers.arxiv_2110_04840.rnnCellStep`,
  `Papers.arxiv_2110_04840.rnnDiagActivationDeriv`, `Papers.arxiv_2110_04840.rnnRollout`,
  `Papers.arxiv_2110_04840.rnnStepJacobian`, `Papers.arxiv_2110_04840.rnnJacobianProduct`,
  and `Papers.arxiv_2110_04840.rnnTotalLoss`: discrete RNN cell dynamics, rollout, step
  Jacobian, descending-order BPTT Jacobian product, and total sequence loss.
* `Papers.arxiv_2110_04840.hasDerivAt_rnnCellStep_coord`,
  `Papers.arxiv_2110_04840.hasFDerivAt_rnnCellStep`,
  `Papers.arxiv_2110_04840.hasFDerivAt_rnnRollout`, and
  `Papers.arxiv_2110_04840.hasFDerivAt_rnnLoss_comp_rollout`: exact coordinate and Fréchet
  derivatives for backpropagation through time.
* `Papers.arxiv_2110_04840.rnn_bptt_transpose_and_bias_counterexample`: concrete counterexample
  to the transposed weight factor and omitted bias in Appendix C.

## Source correspondence

* Appendix C, Equations `\label{eq:RNN:Cell}`, and `\label{eq:whole:loss}`:
  `rnnPreActivation`, `rnnCellStep`, `rnnDiagActivationDeriv`, `hasDerivAt_rnnCellStep_coord`,
  `rnnRollout`, `rnnStepJacobian`, `rnnJacobianProduct`, `hasFDerivAt_rnnCellStep`,
  `hasFDerivAt_rnnRollout`, `hasFDerivAt_rnnLoss_comp_rollout`, `rnnTotalLoss`,
  `rnn_bptt_transpose_and_bias_counterexample`.

## Formalization Notes

* **Erratum 7** (Appendix C, Equation `\label{eq:gradient:rnn}`, `main.tex:2996, 2999`,
  `arXiv:2110.04840v1`): the displayed BPTT product uses $\bm{D}_k \bm{U}^\top$ with
  $\bm{D}_k = \mathrm{diag}(\sigma'(\bm{U}\bm{h}_k + \bm{W}\bm{x}_{k+1}))$, transposing $\bm{U}$
  and omitting the bias $\bm{b}$ from `\label{eq:RNN:Cell}`. Both discrepancies fail on concrete
  RNN cells (`rnn_bptt_transpose_and_bias_counterexample`); the exact step Jacobian is
  $\bm{D}_k \bm{U}$ including $\bm{b}$, with descending-order chain-rule product proved in
  `hasFDerivAt_rnnCellStep`, `hasFDerivAt_rnnRollout`, and `hasFDerivAt_rnnLoss_comp_rollout`.
-/

public section

namespace Papers.arxiv_2110_04840

open Matrix
open scoped BigOperators Matrix

/-- Pre-activation affine state $\bm{U}\bm{h}_{t-1} + \bm{W}\bm{x}_t + \bm{b}$ of a discrete
recurrent neural network cell. -/
def rnnPreActivation {n d : Type*} [Fintype n] [Fintype d]
    (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ) (hPrev : n → ℝ) (xCurr : d → ℝ) :
    n → ℝ :=
  U *ᵥ hPrev + W *ᵥ xCurr + b

@[simp, grind =]
theorem rnnPreActivation_apply {n d : Type*} [Fintype n] [Fintype d]
    (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ) (hPrev : n → ℝ) (xCurr : d → ℝ) (i : n) :
    rnnPreActivation U W b hPrev xCurr i = (U *ᵥ hPrev) i + (W *ᵥ xCurr) i + b i := by
  rfl

/-- Discrete recurrent neural network cell update
$\bm{h}_t = \sigma(\bm{U}\bm{h}_{t-1} + \bm{W}\bm{x}_t + \bm{b})$ applied coordinatewise. -/
def rnnCellStep {n d : Type*} [Fintype n] [Fintype d]
    (σ : ℝ → ℝ) (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (hPrev : n → ℝ) (xCurr : d → ℝ) : n → ℝ :=
  fun i ↦ σ (rnnPreActivation U W b hPrev xCurr i)

@[simp, grind =]
theorem rnnCellStep_apply {n d : Type*} [Fintype n] [Fintype d]
    (σ : ℝ → ℝ) (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (hPrev : n → ℝ) (xCurr : d → ℝ) (i : n) :
    rnnCellStep σ U W b hPrev xCurr i = σ (rnnPreActivation U W b hPrev xCurr i) := by
  rfl

/-- Diagonal activation-derivative matrix
$\bm{D}_k = \mathrm{diag}(\sigma'(\bm{U}\bm{h}_k + \bm{W}\bm{x}_{k+1} + \bm{b}))$ for an RNN
cell step. -/
def rnnDiagActivationDeriv {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n]
    (σ' : ℝ → ℝ) (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (hPrev : n → ℝ) (xCurr : d → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (fun i ↦ σ' (rnnPreActivation U W b hPrev xCurr i))

@[simp, grind =]
theorem rnnDiagActivationDeriv_def {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n]
    (σ' : ℝ → ℝ) (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (hPrev : n → ℝ) (xCurr : d → ℝ) :
    rnnDiagActivationDeriv σ' U W b hPrev xCurr =
      Matrix.diagonal (fun i ↦ σ' (rnnPreActivation U W b hPrev xCurr i)) := by
  rfl

/-- Entry $(i, j)$ of the single-step RNN cell Jacobian matrix $\bm{D}_k \bm{U}$ equals
$\sigma'((\bm{U}\bm{h}_{t-1} + \bm{W}\bm{x}_t + \bm{b})_i) U_{i j}$. -/
theorem rnnDiagActivationDeriv_mul_apply {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n]
    (σ' : ℝ → ℝ) (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (hPrev : n → ℝ) (xCurr : d → ℝ) (i j : n) :
    (rnnDiagActivationDeriv σ' U W b hPrev xCurr * U) i j =
      σ' (rnnPreActivation U W b hPrev xCurr i) * U i j := by
  rw [rnnDiagActivationDeriv_def, Matrix.diagonal_mul]

/-- Coordinate partial derivative of the $i$-th output of `rnnCellStep` with respect to the
$j$-th coordinate of `hPrev` along a perturbation `hPrev + τ e_j` equals the $(i, j)$ entry of
$\bm{D}_k \bm{U}$. -/
theorem hasDerivAt_rnnCellStep_coord {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n]
    {σ σ' : ℝ → ℝ} (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (hPrev : n → ℝ) (xCurr : d → ℝ) (i j : n) :
    HasDerivAt
      (fun τ : ℝ ↦ rnnCellStep σ U W b (Function.update hPrev j (hPrev j + τ)) xCurr i)
      ((rnnDiagActivationDeriv σ' U W b hPrev xCurr * U) i j) 0 := by
  rw [rnnDiagActivationDeriv_mul_apply]
  have hlin : ∀ τ : ℝ,
      rnnPreActivation U W b (Function.update hPrev j (hPrev j + τ)) xCurr i =
        rnnPreActivation U W b hPrev xCurr i + τ * U i j := by
    intro τ
    simp only [rnnPreActivation_apply, Matrix.mulVec, dotProduct]
    have hsum : (∑ k : n, U i k * Function.update hPrev j (hPrev j + τ) k) =
        (∑ k : n, U i k * hPrev k) + τ * U i j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hrest : ∑ k ∈ Finset.univ.erase j,
          U i k * Function.update hPrev j (hPrev j + τ) k =
          ∑ k ∈ Finset.univ.erase j, U i k * hPrev k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hrest, Function.update_self]
      ring
    rw [hsum]
    ring
  simp_rw [rnnCellStep_apply, hlin]
  have hinner : HasDerivAt (fun τ : ℝ ↦ rnnPreActivation U W b hPrev xCurr i + τ * U i j)
      (U i j) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (U i j) |>.const_add
      (rnnPreActivation U W b hPrev xCurr i)
  have houter : HasDerivAt σ (σ' (rnnPreActivation U W b hPrev xCurr i))
      (rnnPreActivation U W b hPrev xCurr i + 0 * U i j) := by
    simpa using hσ (rnnPreActivation U W b hPrev xCurr i)
  exact houter.comp 0 hinner

/-- Multi-step rollout of a discrete RNN cell iterating `rnnCellStep` for $k$ steps starting from
state $\bm{h}_0$ at timestamp $t$ with input sequence $\bm{x}_{t+1}, \dots, \bm{x}_{t+k}$. -/
def rnnRollout {n d : Type*} [Fintype n] [Fintype d]
    (σ : ℝ → ℝ) (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (xSeq : ℕ → d → ℝ) (t : ℕ) : ℕ → (n → ℝ) → (n → ℝ)
  | 0, h₀ => h₀
  | k + 1, h₀ => rnnCellStep σ U W b (rnnRollout σ U W b xSeq t k h₀) (xSeq (t + k + 1))

@[simp, grind =]
theorem rnnRollout_zero {n d : Type*} [Fintype n] [Fintype d]
    (σ : ℝ → ℝ) (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (xSeq : ℕ → d → ℝ) (t : ℕ) (h₀ : n → ℝ) :
    rnnRollout σ U W b xSeq t 0 h₀ = h₀ := by
  rfl

@[simp, grind =]
theorem rnnRollout_succ {n d : Type*} [Fintype n] [Fintype d]
    (σ : ℝ → ℝ) (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (xSeq : ℕ → d → ℝ) (t k : ℕ) (h₀ : n → ℝ) :
    rnnRollout σ U W b xSeq t (k + 1) h₀ =
      rnnCellStep σ U W b (rnnRollout σ U W b xSeq t k h₀) (xSeq (t + k + 1)) := by
  rfl

/-- Exact single-step Jacobian matrix $\bm{D}_k \bm{U}$ of an RNN cell with respect to the
previous hidden state, where $\bm{D}_k = \mathrm{diag}(\sigma'(\bm{U}\bm{h}_k + \bm{W}\bm{x}_{k+1}
+ \bm{b}))$. -/
def rnnStepJacobian {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n]
    (σ' : ℝ → ℝ) (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (hPrev : n → ℝ) (xCurr : d → ℝ) : Matrix n n ℝ :=
  rnnDiagActivationDeriv σ' U W b hPrev xCurr * U

@[simp, grind =]
theorem rnnStepJacobian_def {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n]
    (σ' : ℝ → ℝ) (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (hPrev : n → ℝ) (xCurr : d → ℝ) :
    rnnStepJacobian σ' U W b hPrev xCurr =
      rnnDiagActivationDeriv σ' U W b hPrev xCurr * U := by
  rfl

/-- Descending-order multi-step Jacobian product $\prod_{j=k-1}^{0} (\bm{D}_{t+j}\bm{U})$ along
`rnnRollout` matching the multivariate chain rule for the Fréchet derivative with respect to the
initial state $\bm{h}_0$. -/
def rnnJacobianProduct {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n]
    (σ σ' : ℝ → ℝ) (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (xSeq : ℕ → d → ℝ) (t : ℕ) : ℕ → (n → ℝ) → Matrix n n ℝ
  | 0, _ => 1
  | k + 1, h₀ =>
      rnnStepJacobian σ' U W b (rnnRollout σ U W b xSeq t k h₀) (xSeq (t + k + 1)) *
        rnnJacobianProduct σ σ' U W b xSeq t k h₀

@[simp, grind =]
theorem rnnJacobianProduct_zero {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n]
    (σ σ' : ℝ → ℝ) (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (xSeq : ℕ → d → ℝ) (t : ℕ) (h₀ : n → ℝ) :
    rnnJacobianProduct σ σ' U W b xSeq t 0 h₀ = 1 := by
  rfl

@[simp, grind =]
theorem rnnJacobianProduct_succ {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n]
    (σ σ' : ℝ → ℝ) (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (xSeq : ℕ → d → ℝ) (t k : ℕ) (h₀ : n → ℝ) :
    rnnJacobianProduct σ σ' U W b xSeq t (k + 1) h₀ =
      rnnStepJacobian σ' U W b (rnnRollout σ U W b xSeq t k h₀) (xSeq (t + k + 1)) *
        rnnJacobianProduct σ σ' U W b xSeq t k h₀ := by
  rfl

/-- Exact Fréchet derivative of a single RNN cell step with respect to the previous hidden state:
$D_{\bm{h}}(\mathrm{rnnCellStep})(\bm{h}_{\mathrm{prev}}) = \bm{D}_k \bm{U}$. -/
theorem hasFDerivAt_rnnCellStep {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n]
    {σ σ' : ℝ → ℝ} (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (hPrev : n → ℝ) (xCurr : d → ℝ) :
    HasFDerivAt (fun h ↦ rnnCellStep σ U W b h xCurr)
      (Matrix.toLin' (rnnStepJacobian σ' U W b hPrev xCurr)).toContinuousLinearMap hPrev := by
  rw [hasFDerivAt_pi']
  intro i
  let Li : (n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (Matrix.toLin' U).toContinuousLinearMap
  have hpre : HasFDerivAt (fun h ↦ rnnPreActivation U W b h xCurr i) Li hPrev := by
    have hfun : (fun h : n → ℝ ↦ rnnPreActivation U W b h xCurr i) =
        fun h ↦ Li h + ((W *ᵥ xCurr) i + b i) := by
      ext h
      simp [Li, rnnPreActivation_apply, add_assoc]
    rw [hfun]
    exact Li.hasFDerivAt.add_const ((W *ᵥ xCurr) i + b i)
  have hcomp := (hσ (rnnPreActivation U W b hPrev xCurr i)).comp_hasFDerivAt hPrev hpre
  have hlin :
      (ContinuousLinearMap.proj i).comp
        (Matrix.toLin' (rnnStepJacobian σ' U W b hPrev xCurr)).toContinuousLinearMap =
      σ' (rnnPreActivation U W b hPrev xCurr i) • Li := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Li, rnnStepJacobian_def, Matrix.mulVec, dotProduct,
      rnnDiagActivationDeriv_mul_apply, Finset.mul_sum, mul_assoc]
  rw [hlin]
  exact hcomp

/-- Exact Fréchet derivative of the $k$-step RNN rollout with respect to the initial hidden state
$\bm{h}_0$, given by the descending-order Jacobian product `rnnJacobianProduct`. -/
theorem hasFDerivAt_rnnRollout {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n]
    {σ σ' : ℝ → ℝ} (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (xSeq : ℕ → d → ℝ) (t k : ℕ) (h₀ : n → ℝ) :
    HasFDerivAt (rnnRollout σ U W b xSeq t k)
      (Matrix.toLin' (rnnJacobianProduct σ σ' U W b xSeq t k h₀)).toContinuousLinearMap h₀ := by
  induction k with
  | zero =>
    have hid : (Matrix.toLin' (rnnJacobianProduct σ σ' U W b xSeq t 0 h₀)).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (n → ℝ) := by
      ext v i
      simp
    rw [hid]
    exact hasFDerivAt_id h₀
  | succ k ih =>
    have hstep := hasFDerivAt_rnnCellStep hσ U W b
      (rnnRollout σ U W b xSeq t k h₀) (xSeq (t + k + 1))
    have hcomp := hstep.comp h₀ ih
    have hlin :
        (Matrix.toLin' (rnnJacobianProduct σ σ' U W b xSeq t (k + 1) h₀)).toContinuousLinearMap =
          (Matrix.toLin' (rnnStepJacobian σ' U W b (rnnRollout σ U W b xSeq t k h₀)
            (xSeq (t + k + 1)))).toContinuousLinearMap.comp
          (Matrix.toLin' (rnnJacobianProduct σ σ' U W b xSeq t k h₀)).toContinuousLinearMap := by
      ext v i
      simp [rnnJacobianProduct_succ, Matrix.mulVec_mulVec]
    rw [hlin]
    exact hcomp

/-- Backpropagation-through-time chain rule for a differentiable terminal loss $\mathcal{L}$
composed with the $k$-step RNN rollout. -/
theorem hasFDerivAt_rnnLoss_comp_rollout {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n]
    {σ σ' : ℝ → ℝ} (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (U : Matrix n n ℝ) (W : Matrix n d ℝ) (b : n → ℝ)
    (xSeq : ℕ → d → ℝ) (t k : ℕ) (h₀ : n → ℝ)
    {L : (n → ℝ) → ℝ} {dL : (n → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (rnnRollout σ U W b xSeq t k h₀)) :
    HasFDerivAt (fun h ↦ L (rnnRollout σ U W b xSeq t k h))
      (dL.comp (Matrix.toLin' (rnnJacobianProduct σ σ' U W b xSeq t k h₀)).toContinuousLinearMap)
      h₀ :=
  hL.comp h₀ (hasFDerivAt_rnnRollout hσ U W b xSeq t k h₀)

/-- Total sequence loss $\mathcal{L} = \sum_{t=1}^T \mathcal{L}_t$ across $T$ timestamps. -/
def rnnTotalLoss {T : ℕ} (L : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, L t

@[simp, grind =]
theorem rnnTotalLoss_def {T : ℕ} (L : Fin T → ℝ) :
    rnnTotalLoss L = ∑ t : Fin T, L t := by
  rfl

/-- Counterexamples establishing both discrepancies in the Appendix C RNN BPTT product:
(a) the exact step Jacobian $\bm{D}_k \bm{U}$ differs from $\bm{D}_k \bm{U}^\top$ for the
non-symmetric weight matrix $\bm{U} = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$;
(b) omitting the bias vector $\bm{b}$ changes the diagonal activation-derivative matrix
$\mathrm{diag}(\sigma'(\bm{U}\bm{h}_k + \bm{W}\bm{x}_{k+1} + \bm{b}))$ for $\sigma = \tanh$
and $\bm{b} = 1$. -/
theorem rnn_bptt_transpose_and_bias_counterexample :
    (let U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
     rnnStepJacobian (fun _ ↦ 1) U (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 0 ≠
       rnnDiagActivationDeriv (fun _ ↦ 1) U (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 0 * Uᵀ) ∧
    (let b : Fin 1 → ℝ := fun _ ↦ 1
     rnnDiagActivationDeriv (fun z ↦ 1 - (Real.tanh z) ^ 2)
       (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) b 0 0 ≠
     rnnDiagActivationDeriv (fun z ↦ 1 - (Real.tanh z) ^ 2)
       (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0) := by
  constructor
  · intro U h
    have h01 := congrFun (congrFun h 0) 1
    simp [U, rnnStepJacobian_def, rnnDiagActivationDeriv_def] at h01
  · intro b h
    have h00 := congrFun (congrFun h 0) 0
    simp only [b, rnnDiagActivationDeriv_def, Matrix.diagonal_apply_eq, rnnPreActivation_apply,
      Matrix.mulVec_zero, Pi.zero_apply, zero_add, add_zero, Real.tanh_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h00
    have htanh_sq : (Real.tanh 1) ^ 2 = 0 := by linarith
    have htanh : Real.tanh 1 = 0 := sq_eq_zero_iff.mp htanh_sq
    rw [Real.tanh_eq] at htanh
    have hpos : 0 < Real.exp 1 + Real.exp (-1) := add_pos (Real.exp_pos 1) (Real.exp_pos (-1))
    have hsub : Real.exp 1 - Real.exp (-1) = 0 := (div_eq_zero_iff.mp htanh).resolve_right hpos.ne'
    have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith

end Papers.arxiv_2110_04840
