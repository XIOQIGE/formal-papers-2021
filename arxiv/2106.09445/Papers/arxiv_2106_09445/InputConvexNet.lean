module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Tianbai Xiao, Martin
   Frank, Cory D. Hauck, "A structure-preserving surrogate model for the closure of the moment
   system of the Boltzmann equation using convex deep neural networks", arXiv:2106.09445 (v1),
   https://arxiv.org/abs/2106.09445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LegendreHessian
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Optimization.InputConvexNetwork.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2106_09445.FriedrichsHyperbolicity

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Neural Entropy Closure: Input Convex Networks, Softplus Calculus, and Hyperbolicity

Formalization under standard Lean axioms of the neural entropy closure design, input convex
neural network calculus, ICNN Friedrichs symmetrizability for moment hyperbolicity, and benchmark
convex-block network architectures of Schotthöfer, Xiao, Frank, and Hauck (`arXiv:2106.09445v1`),
building on `Papers.arxiv-2106.09445.FriedrichsHyperbolicity`.

## Main declarations

- **Dense neural networks and empirical loss**: `DenseMlp`, `DenseMlp.evalPrefix`,
  `DenseMlp.eval`, `DenseMlp.continuous_eval`, `DenseMlp.contDiff_eval`, `DenseMlp.ofMLPSpec`,
  `DenseMlp.ofMLPSpec_eval`, `ofFicnn`, `ofFicnn_eval`, `mseLoss`, `mseLoss_nonneg`,
  `mseLoss_eq_zero_iff`, `sobolevClosureLoss`, `sobolevClosureLoss_nonneg`,
  `sobolevClosureLoss_eq_zero_iff`.
- **Softplus higher-order calculus**: `contDiff_softplus`, `deriv_softplus_pos`,
  `hasDerivAt_deriv_softplus`, `deriv_deriv_softplus`, `deriv_deriv_softplus_pos`,
  `strictConvexOn_softplus`.
- **Convex and strictly convex composition**: `convexOn_sum_nonneg`, `strictConvexOn_sum_pos`,
  `convexOn_comp_coordwise_mono`, `strictConvexOn_comp_coordwise_strictMono`,
  `strictConvexOn_comp_affine_injective`.
- **Softplus ICNN calculus**: `icnnEval`, `convexOn_icnnEval`, `contDiff_evalHidden_softplus`,
  `contDiff_eval_softplus`, `contDiff_icnnEval`, `contDiff_gradient_icnnEval`,
  `outputSensitivity`, `IsStrictlyConvexIcnn`, `isSymm_hessianMatrix_icnnEval`,
  `posDef_hessianMatrix_icnnEval`, `strictConvexOn_icnnEval`, plus sharpness counterexamples
  `zeroIcnn_convex_not_strictConvex` and `negOutWeightIcnn_not_convex`.
- **ICNN Friedrichs symmetrizability and real eigenvalues**:
  `icnnHessian_friedrichs_diagonalizable`, `icnnHessian_im_eq_zero_of_eigenvector` (specializing
  `Papers.arxiv-2106.09445.FriedrichsHyperbolicity`).
- **Benchmark convex-block architectures**: `paperConvexBlockWidths`, `mkConvexBlockIcnn`,
  `isStrictlyConvexIcnn_mkConvexBlockIcnn`, `m1OneDimArch`, `m2OneDimArch`, `m1TwoDimArch`,
  and their full-moment counterparts with strict convexity, $C^\infty$, and positive-definite
  Hessian guarantees.

## Source correspondence

Anchored strictly to compiled text of `main.tex` (`v1`):

- `\label{sec_neuralEntropyClosure}` & `\label{eq_nnKons}`: `DenseMlp`, `DenseMlp.evalPrefix`,
  `DenseMlp.eval`, `ofFicnn`, `ofFicnn_eval`, `mseLoss`.
- `\label{eq_nwLoss}`: `sobolevClosureLoss`, `sobolevClosureLoss_nonneg`,
  `sobolevClosureLoss_eq_zero_iff`.
- `\label{eq_ICnnKons}`: `icnnEval`, `convexOn_icnnEval`, `contDiff_icnnEval`,
  `contDiff_softplus`, `strictConvexOn_softplus`, `IsStrictlyConvexIcnn`,
  `posDef_hessianMatrix_icnnEval`, `strictConvexOn_icnnEval`.
- `\label{sec_neuralEntropyClosure}` (hyperbolicity / symmetrizability):
  `icnnHessian_friedrichs_diagonalizable`, `icnnHessian_im_eq_zero_of_eigenvector`.
- `\label{tab_val_losses}`: `paperConvexBlockWidths`, `mkConvexBlockIcnn`,
  `m1OneDimArch`, `m2OneDimArch`, `m1TwoDimArch`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2106_09445

/-! ### 1. Standard Dense Neural Networks and Empirical Loss Functions -/

section DenseNetworkAndLoss

/-- An `M`-layer dense feedforward neural network with layer dimensions `dims : Fin (M + 1) → ℕ`,
weight matrices `weight`, bias vectors `bias`, and per-layer scalar activation functions `act`. -/
@[ext]
structure DenseMlp (M : ℕ) where
  /-- Layer widths from input (`0`) to output (`Fin.last M`). -/
  dims : Fin (M + 1) → ℕ
  /-- Layer weight matrices `W_k` mapping layer `k` to layer `k + 1`. -/
  weight : (k : Fin M) → Matrix (Fin (dims k.succ)) (Fin (dims k.castSucc)) ℝ
  /-- Layer bias vectors `b_k` at layer `k + 1`. -/
  bias : (k : Fin M) → Fin (dims k.succ) → ℝ
  /-- Per-layer scalar activation functions `f_k`. -/
  act : (k : Fin M) → ℝ → ℝ

namespace DenseMlp

/-- Forward prefix activations `z_0, ..., z_M` starting at `z_0 = x` via
`z_{k+1} = act k (W_k z_k + b_k)`. -/
def evalPrefix {M : ℕ} (net : DenseMlp M) (x : Fin (net.dims 0) → ℝ) :
    (k : Fin (M + 1)) → Fin (net.dims k) → ℝ :=
  Fin.induction x (fun k prev i ↦ net.act k ((net.weight k *ᵥ prev + net.bias k) i))

@[simp, grind =]
theorem evalPrefix_zero {M : ℕ} (net : DenseMlp M) (x : Fin (net.dims 0) → ℝ) :
    net.evalPrefix x 0 = x :=
  Fin.induction_zero ..

@[simp, grind =]
theorem evalPrefix_succ {M : ℕ} (net : DenseMlp M) (x : Fin (net.dims 0) → ℝ) (k : Fin M) :
    net.evalPrefix x k.succ =
      fun i ↦ net.act k ((net.weight k *ᵥ net.evalPrefix x k.castSucc + net.bias k) i) :=
  Fin.induction_succ ..

/-- Output evaluation `z_M` of an `M`-layer `DenseMlp`. -/
def eval {M : ℕ} (net : DenseMlp M) (x : Fin (net.dims 0) → ℝ) :
    Fin (net.dims (Fin.last M)) → ℝ :=
  net.evalPrefix x (Fin.last M)

theorem eval_def {M : ℕ} (net : DenseMlp M) (x : Fin (net.dims 0) → ℝ) :
    net.eval x = net.evalPrefix x (Fin.last M) := rfl

@[simp, grind =]
theorem eval_apply {M : ℕ} (net : DenseMlp M) (x : Fin (net.dims 0) → ℝ)
    (j : Fin (net.dims (Fin.last M))) :
    net.eval x j = net.evalPrefix x (Fin.last M) j := rfl

/-- Every prefix activation of a `DenseMlp` with `C^n` activations is `C^n`. -/
theorem contDiff_evalPrefix {M : ℕ} {n : WithTop ℕ∞} (net : DenseMlp M)
    (hact : ∀ k : Fin M, ContDiff ℝ n (net.act k)) (k : Fin (M + 1)) :
    ContDiff ℝ n (fun x ↦ net.evalPrefix x k) := by
  induction k using Fin.induction with
  | zero =>
    rw [show (fun x ↦ net.evalPrefix x 0) = id from funext fun x ↦ evalPrefix_zero net x]
    exact contDiff_id
  | succ k ih =>
    rw [show (fun x ↦ net.evalPrefix x k.succ) =
        fun x i ↦ net.act k ((net.weight k *ᵥ net.evalPrefix x k.castSucc + net.bias k) i) from
      funext fun x ↦ evalPrefix_succ net x k]
    refine contDiff_pi.mpr fun i ↦ (hact k).comp ?_
    change ContDiff ℝ n fun x ↦
      (∑ j : Fin (net.dims k.castSucc), net.weight k i j * net.evalPrefix x k.castSucc j) +
        net.bias k i
    exact (ContDiff.sum fun j _ ↦
      contDiff_const.mul ((ContinuousLinearMap.proj (R := ℝ) j).contDiff.comp ih)).add
      contDiff_const

/-- The output of a `DenseMlp` with `C^n` activations is `C^n`. -/
theorem contDiff_eval {M : ℕ} {n : WithTop ℕ∞} (net : DenseMlp M)
    (hact : ∀ k : Fin M, ContDiff ℝ n (net.act k)) : ContDiff ℝ n net.eval :=
  net.contDiff_evalPrefix hact (Fin.last M)

/-- Every prefix activation of a `DenseMlp` with continuous activations is continuous. -/
theorem continuous_evalPrefix {M : ℕ} (net : DenseMlp M)
    (hact : ∀ k : Fin M, Continuous (net.act k)) (k : Fin (M + 1)) :
    Continuous (fun x ↦ net.evalPrefix x k) :=
  contDiff_zero.mp (net.contDiff_evalPrefix (fun j ↦ contDiff_zero.mpr (hact j)) k)

/-- The output of a `DenseMlp` with continuous activations is continuous. -/
theorem continuous_eval {M : ℕ} (net : DenseMlp M)
    (hact : ∀ k : Fin M, Continuous (net.act k)) : Continuous net.eval :=
  net.continuous_evalPrefix hact (Fin.last M)

/-- Embed a canonical `TauCeti.Neuromanifold.MLPSpec ℝ L` with parameter tuple `θ` as an `L`-layer
`DenseMlp` whose per-layer activations agree with `A.layerActivation` (`id` on the final layer). -/
def ofMLPSpec {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters) : DenseMlp L where
  dims := A.width
  weight k := (θ k).1
  bias k := (θ k).2
  act := A.layerActivation

/-- Prefix evaluations of `DenseMlp.ofMLPSpec A θ` agree identically with `A.evalPrefix θ`. -/
@[simp]
theorem ofMLPSpec_evalPrefix {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (x : Fin (A.width 0) → ℝ) (k : Fin (L + 1)) :
    (ofMLPSpec A θ).evalPrefix x k = A.evalPrefix θ x k := by
  induction k using Fin.induction with
  | zero => exact (evalPrefix_zero (ofMLPSpec A θ) x).trans (A.evalPrefix_zero θ x).symm
  | succ k ih =>
    ext i
    exact (congr_fun (evalPrefix_succ (ofMLPSpec A θ) x k) i).trans
      ((ih ▸ rfl : _ = A.layerActivation k
          (((θ k).1 *ᵥ A.evalPrefix θ x k.castSucc) i + (θ k).2 i)).trans
        (congr_fun (A.evalPrefix_succ θ x k) i).symm)

/-- Output evaluation of `DenseMlp.ofMLPSpec A θ` agrees identically with `A.realize θ`. -/
@[simp]
theorem ofMLPSpec_eval {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (x : Fin (A.width 0) → ℝ) :
    (ofMLPSpec A θ).eval x = A.realize θ x :=
  (eval_def (ofMLPSpec A θ) x).trans
    ((ofMLPSpec_evalPrefix A θ x (Fin.last L)).trans (A.realize_def θ x).symm)

end DenseMlp

/-- Layer-dimension sequence `[nIn, width 0, ..., width (Fin.last k), nOut]` associated with a
`Ficnn` having `k + 1` hidden layers (total depth `k + 2`). -/
@[reducible]
def ficnnDims {k : ℕ} (nIn nOut : ℕ) (width : Fin (k + 1) → ℕ) : Fin (k + 3) → ℕ :=
  Fin.cons nIn (Fin.snoc width nOut)

@[simp, grind =]
theorem ficnnDims_zero {k : ℕ} (nIn nOut : ℕ) (width : Fin (k + 1) → ℕ) :
    ficnnDims nIn nOut width 0 = nIn := rfl

/-- Hidden layer dimensions of `ficnnDims nIn nOut width` agree with `width l`. -/
theorem ficnnDims_hidden {k : ℕ} (nIn nOut : ℕ) (width : Fin (k + 1) → ℕ) (l : Fin (k + 1)) :
    ficnnDims nIn nOut width l.succ.castSucc = width l := by
  dsimp only [ficnnDims]
  rw [show l.succ.castSucc = l.castSucc.succ from rfl, Fin.cons_succ, Fin.snoc_castSucc]

/-- The final layer dimension of `ficnnDims nIn nOut width` equals `nOut`. -/
theorem ficnnDims_last {k : ℕ} (nIn nOut : ℕ) (width : Fin (k + 1) → ℕ) :
    ficnnDims nIn nOut width (Fin.last (k + 2)) = nOut := by
  dsimp only [ficnnDims]
  rw [show (Fin.last (k + 2) : Fin (k + 3)) = (Fin.last (k + 1)).succ from rfl,
    Fin.cons_succ, Fin.snoc_last]

private lemma reindex_mulVec {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (v : Fin n₁ → ℝ) (i : Fin m₂) :
    (Matrix.reindex (finCongr hm) (finCongr hn) A *ᵥ (fun j ↦ v (j.cast hn.symm))) i =
      (A *ᵥ v) (i.cast hm.symm) := by
  subst hm; subst hn; rfl

/-- Embed a skip-free `Optimization.Ficnn` with hidden activation `σ` and linear output activation
`id` as a `(k + 2)`-layer `DenseMlp`. -/
def ofFicnn {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (σ : ℝ → ℝ) : DenseMlp (k + 2) where
  dims := ficnnDims nIn nOut width
  weight := Fin.cases
    (Matrix.reindex (finCongr (ficnnDims_hidden nIn nOut width 0).symm)
      (finCongr rfl) net.firstSkip)
    (Fin.lastCases
      (Matrix.reindex (finCongr (ficnnDims_last nIn nOut width).symm)
        (finCongr (ficnnDims_hidden nIn nOut width (Fin.last k)).symm) net.outWeight)
      (fun l ↦ Matrix.reindex (finCongr (ficnnDims_hidden nIn nOut width l.succ).symm)
        (finCongr (ficnnDims_hidden nIn nOut width l.castSucc).symm) (net.interWeight l)))
  bias := Fin.cases
    (fun i ↦ net.firstBias (i.cast (ficnnDims_hidden nIn nOut width 0)))
    (Fin.lastCases
      (fun j ↦ net.outBias (j.cast (ficnnDims_last nIn nOut width)))
      (fun l j ↦ net.interBias l (j.cast (ficnnDims_hidden nIn nOut width l.succ))))
  act := Fin.cases σ (Fin.lastCases id (fun _ ↦ σ))

private lemma evalPrefix_succ_apply_cast {M : ℕ} (net : DenseMlp M) (x : Fin (net.dims 0) → ℝ)
    (k₁ : Fin (M + 1)) (k₂ : Fin M) (hk : k₁ = k₂.succ)
    {m : ℕ} (hm₁ : m = net.dims k₁) (hm₂ : m = net.dims k₂.succ) (i : Fin m) :
    net.evalPrefix x k₁ (i.cast hm₁) =
      net.act k₂ ((net.weight k₂ *ᵥ net.evalPrefix x k₂.castSucc + net.bias k₂) (i.cast hm₂)) := by
  subst hk; rw [DenseMlp.evalPrefix_succ]

private lemma ofFicnn_evalPrefix_zero {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (σ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    (ofFicnn net σ).evalPrefix x (0 : Fin (k + 2)).castSucc = x :=
  DenseMlp.evalPrefix_zero (ofFicnn net σ) x

private lemma fin_cast_symm_self {a b : ℕ} (h : a = b) (i : Fin a) :
    (i.cast h).cast h.symm = i := by subst h; rfl

private lemma ofFicnn_act_zero {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (σ : ℝ → ℝ) : (ofFicnn net σ).act 0 = σ := rfl

private lemma ofFicnn_act_castSucc {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (σ : ℝ → ℝ) (l : Fin k) :
    (ofFicnn net σ).act l.castSucc.succ = σ := by
  dsimp only [ofFicnn]; rw [Fin.cases_succ, Fin.lastCases_castSucc]

private lemma ofFicnn_act_last {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (σ : ℝ → ℝ) :
    (ofFicnn net σ).act (Fin.last k).succ = id := by
  dsimp only [ofFicnn]; rw [Fin.cases_succ, Fin.lastCases_last]

private lemma ofFicnn_bias_zero {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (σ : ℝ → ℝ) (i : Fin (width 0)) :
    (ofFicnn net σ).bias 0 (i.cast (ficnnDims_hidden nIn nOut width 0).symm) =
      net.firstBias i := by
  dsimp only [ofFicnn]; erw [Fin.cases_zero]; rfl

private lemma ofFicnn_bias_castSucc {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (σ : ℝ → ℝ) (l : Fin k)
    (i : Fin (width l.succ)) :
    (ofFicnn net σ).bias l.castSucc.succ (i.cast (ficnnDims_hidden nIn nOut width l.succ).symm) =
      net.interBias l i := by
  dsimp only [ofFicnn]; erw [Fin.cases_succ, Fin.lastCases_castSucc]; rfl

private lemma ofFicnn_bias_last {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (σ : ℝ → ℝ) (j : Fin nOut) :
    (ofFicnn net σ).bias (Fin.last k).succ (j.cast (ficnnDims_last nIn nOut width).symm) =
      net.outBias j := by
  dsimp only [ofFicnn]; erw [Fin.cases_succ, Fin.lastCases_last]; rfl

private lemma ofFicnn_weight_zero_mulVec {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (σ : ℝ → ℝ) (v : Fin nIn → ℝ)
    (i : Fin (width 0)) :
    ((ofFicnn net σ).weight 0 *ᵥ v) (i.cast (ficnnDims_hidden nIn nOut width 0).symm) =
      (net.firstSkip *ᵥ v) i := by
  dsimp only [ofFicnn]; erw [Fin.cases_zero]
  exact reindex_mulVec (ficnnDims_hidden nIn nOut width 0).symm rfl net.firstSkip v
    (i.cast (ficnnDims_hidden nIn nOut width 0).symm)

private lemma ofFicnn_weight_castSucc_mulVec {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (σ : ℝ → ℝ) (l : Fin k)
    (v : Fin (width l.castSucc) → ℝ) (i : Fin (width l.succ)) :
    ((ofFicnn net σ).weight l.castSucc.succ *ᵥ
        fun j ↦ v (j.cast (ficnnDims_hidden nIn nOut width l.castSucc)))
        (i.cast (ficnnDims_hidden nIn nOut width l.succ).symm) =
      (net.interWeight l *ᵥ v) i := by
  dsimp only [ofFicnn]; erw [Fin.cases_succ, Fin.lastCases_castSucc]
  exact reindex_mulVec (ficnnDims_hidden nIn nOut width l.succ).symm
    (ficnnDims_hidden nIn nOut width l.castSucc).symm (net.interWeight l) v
    (i.cast (ficnnDims_hidden nIn nOut width l.succ).symm)

private lemma ofFicnn_weight_last_mulVec {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (σ : ℝ → ℝ)
    (v : Fin (width (Fin.last k)) → ℝ) (j : Fin nOut) :
    ((ofFicnn net σ).weight (Fin.last k).succ *ᵥ
        fun i ↦ v (i.cast (ficnnDims_hidden nIn nOut width (Fin.last k))))
        (j.cast (ficnnDims_last nIn nOut width).symm) =
      (net.outWeight *ᵥ v) j := by
  dsimp only [ofFicnn]; erw [Fin.cases_succ, Fin.lastCases_last]
  exact reindex_mulVec (ficnnDims_last nIn nOut width).symm
    (ficnnDims_hidden nIn nOut width (Fin.last k)).symm net.outWeight v
    (j.cast (ficnnDims_last nIn nOut width).symm)

/-- Exact layer-by-layer agreement between a skip-free `Optimization.Ficnn` hidden state and the
embedded `DenseMlp` prefix activations. -/
theorem ofFicnn_evalPrefix_hidden {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (hSF : net.IsSkipFree) (σ : ℝ → ℝ)
    (x : Fin nIn → ℝ) (l : Fin (k + 1)) (i : Fin (width l)) :
    (ofFicnn net σ).evalPrefix x l.succ.castSucc
        (i.cast (ficnnDims_hidden nIn nOut width l).symm) =
      net.evalHidden σ x l i := by
  induction l using Fin.induction with
  | zero =>
    rw [evalPrefix_succ_apply_cast (ofFicnn net σ) x (0 : Fin (k + 1)).succ.castSucc 0 rfl
        (ficnnDims_hidden nIn nOut width 0).symm (ficnnDims_hidden nIn nOut width 0).symm,
      ofFicnn_evalPrefix_zero, Optimization.Ficnn.evalHidden_zero, ofFicnn_act_zero]
    dsimp only [Pi.add_apply]
    rw [ofFicnn_weight_zero_mulVec, ofFicnn_bias_zero]
  | succ l ih =>
    rw [evalPrefix_succ_apply_cast (ofFicnn net σ) x l.succ.succ.castSucc l.castSucc.succ rfl
        (ficnnDims_hidden nIn nOut width l.succ).symm
        (ficnnDims_hidden nIn nOut width l.succ).symm,
      Optimization.Ficnn.evalHidden_succ, ofFicnn_act_castSucc]
    dsimp only [Pi.add_apply]
    have hprev : (ofFicnn net σ).evalPrefix x l.castSucc.succ.castSucc =
        fun j ↦ net.evalHidden σ x l.castSucc
          (j.cast (ficnnDims_hidden nIn nOut width l.castSucc)) := funext fun j ↦ by
      have h := ih (j.cast (ficnnDims_hidden nIn nOut width l.castSucc))
      exact (congrArg ((ofFicnn net σ).evalPrefix x l.castSucc.succ.castSucc)
        (fin_cast_symm_self (ficnnDims_hidden nIn nOut width l.castSucc) j)).symm.trans h
    rw [hprev, ofFicnn_weight_castSucc_mulVec, ofFicnn_bias_castSucc, hSF.1 l,
      Matrix.zero_mulVec, Pi.zero_apply, add_zero]

/-- Exact evaluation agreement between a skip-free `Optimization.Ficnn` and its `DenseMlp`
realization `ofFicnn net σ`. -/
theorem ofFicnn_eval {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (hSF : net.IsSkipFree) (σ : ℝ → ℝ)
    (x : Fin nIn → ℝ) (j : Fin nOut) :
    (ofFicnn net σ).eval x (j.cast (ficnnDims_last nIn nOut width).symm) =
      net.eval σ x j := by
  change (ofFicnn net σ).evalPrefix x (Fin.last (k + 2))
      (j.cast (ficnnDims_last nIn nOut width).symm) = net.eval σ x j
  rw [evalPrefix_succ_apply_cast (ofFicnn net σ) x (Fin.last (k + 2)) (Fin.last k).succ rfl
      (ficnnDims_last nIn nOut width).symm (ficnnDims_last nIn nOut width).symm,
    Optimization.Ficnn.eval_apply, ofFicnn_act_last, id_eq]
  dsimp only [Pi.add_apply]
  have hprev : (ofFicnn net σ).evalPrefix x (Fin.last k).succ.castSucc =
      fun i ↦ net.evalHidden σ x (Fin.last k)
        (i.cast (ficnnDims_hidden nIn nOut width (Fin.last k))) := funext fun i ↦ by
    have h := ofFicnn_evalPrefix_hidden net hSF σ x (Fin.last k)
      (i.cast (ficnnDims_hidden nIn nOut width (Fin.last k)))
    exact (congrArg ((ofFicnn net σ).evalPrefix x (Fin.last k).succ.castSucc)
      (fin_cast_symm_self (ficnnDims_hidden nIn nOut width (Fin.last k)) i)).symm.trans h
  rw [hprev, ofFicnn_weight_last_mulVec, ofFicnn_bias_last, hSF.2, Matrix.zero_mulVec,
    Pi.zero_apply, add_zero]

/-- Mean-squared error (MSE) loss over a finite sample set `samples`. -/
def mseLoss {J : Type*} {n m : ℕ} (samples : Finset J)
    (x : J → Fin n → ℝ) (y : J → EuclideanSpace ℝ (Fin m))
    (pred : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (samples.card : ℝ)⁻¹ * ∑ j ∈ samples, ‖y j - pred (x j)‖ ^ 2

theorem mseLoss_def {J : Type*} {n m : ℕ} (samples : Finset J)
    (x : J → Fin n → ℝ) (y : J → EuclideanSpace ℝ (Fin m))
    (pred : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)) :
    mseLoss samples x y pred = (samples.card : ℝ)⁻¹ * ∑ j ∈ samples, ‖y j - pred (x j)‖ ^ 2 := rfl

/-- Nonnegativity of `mseLoss`. -/
theorem mseLoss_nonneg {J : Type*} {n m : ℕ} (samples : Finset J)
    (x : J → Fin n → ℝ) (y : J → EuclideanSpace ℝ (Fin m))
    (pred : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)) : 0 ≤ mseLoss samples x y pred := by
  unfold mseLoss; positivity

/-- On nonempty `samples`, `mseLoss` vanishes iff predictions match all sample targets. -/
theorem mseLoss_eq_zero_iff {J : Type*} {n m : ℕ} {samples : Finset J}
    (hs : samples.Nonempty) (x : J → Fin n → ℝ) (y : J → EuclideanSpace ℝ (Fin m))
    (pred : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)) :
    mseLoss samples x y pred = 0 ↔ ∀ j ∈ samples, pred (x j) = y j := by
  have hcard : (samples.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hs.card_pos.ne')
  rw [mseLoss_def, mul_eq_zero, or_iff_right hcard,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact forall₂_congr fun j _ ↦ by rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- Combined Sobolev-type training loss penalizing scalar entropy prediction `hPred`,
Lagrange-multiplier gradient `αPred`, and reconstructed moment vector `uPred`. -/
def sobolevClosureLoss {J : Type*} {d : ℕ} (samples : Finset J)
    (u : J → EuclideanSpace ℝ (Fin d)) (hVal : J → ℝ) (αVal : J → EuclideanSpace ℝ (Fin d))
    (hPred : EuclideanSpace ℝ (Fin d) → ℝ)
    (αPred uPred : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (samples.card : ℝ)⁻¹ * ∑ j ∈ samples,
    (‖hVal j - hPred (u j)‖ ^ 2 + ‖αVal j - αPred (u j)‖ ^ 2 + ‖u j - uPred (u j)‖ ^ 2)

theorem sobolevClosureLoss_def {J : Type*} {d : ℕ} (samples : Finset J)
    (u : J → EuclideanSpace ℝ (Fin d)) (hVal : J → ℝ) (αVal : J → EuclideanSpace ℝ (Fin d))
    (hPred : EuclideanSpace ℝ (Fin d) → ℝ)
    (αPred uPred : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    sobolevClosureLoss samples u hVal αVal hPred αPred uPred =
      (samples.card : ℝ)⁻¹ * ∑ j ∈ samples,
        (‖hVal j - hPred (u j)‖ ^ 2 + ‖αVal j - αPred (u j)‖ ^ 2 +
          ‖u j - uPred (u j)‖ ^ 2) := rfl

/-- Nonnegativity of `sobolevClosureLoss`. -/
theorem sobolevClosureLoss_nonneg {J : Type*} {d : ℕ} (samples : Finset J)
    (u : J → EuclideanSpace ℝ (Fin d)) (hVal : J → ℝ) (αVal : J → EuclideanSpace ℝ (Fin d))
    (hPred : EuclideanSpace ℝ (Fin d) → ℝ)
    (αPred uPred : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ sobolevClosureLoss samples u hVal αVal hPred αPred uPred := by
  unfold sobolevClosureLoss; positivity

/-- On nonempty `samples`, `sobolevClosureLoss` vanishes iff `hPred`, `αPred`, and `uPred` match
every sample tuple `(hVal j, αVal j, u j)`. -/
theorem sobolevClosureLoss_eq_zero_iff {J : Type*} {d : ℕ} {samples : Finset J}
    (hs : samples.Nonempty) (u : J → EuclideanSpace ℝ (Fin d))
    (hVal : J → ℝ) (αVal : J → EuclideanSpace ℝ (Fin d))
    (hPred : EuclideanSpace ℝ (Fin d) → ℝ)
    (αPred uPred : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    sobolevClosureLoss samples u hVal αVal hPred αPred uPred = 0 ↔
      ∀ j ∈ samples, hPred (u j) = hVal j ∧ αPred (u j) = αVal j ∧ uPred (u j) = u j := by
  have hcard : (samples.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hs.card_pos.ne')
  rw [sobolevClosureLoss_def, mul_eq_zero, or_iff_right hcard,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)]
  refine forall₂_congr fun j _ ↦ ?_
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1.symm, h2.symm, h3.symm⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1.symm, h2.symm⟩, h3.symm⟩⟩

end DenseNetworkAndLoss

/-! ### 2. Higher-Order Smoothness and Strict Convexity of `Real.softplus` -/

section SoftplusCalculus

/-- `Real.softplus` is smooth of order `ω` (`ContDiff ℝ ⊤ : WithTop ℕ∞`). -/
theorem contDiff_softplus_omega : ContDiff ℝ (⊤ : WithTop ℕ∞) Real.softplus := by
  rw [show Real.softplus = fun x ↦ Real.log (1 + Real.exp x) from funext Real.softplus_def]
  exact (contDiff_const.add Real.contDiff_exp).log fun x ↦ by positivity

/-- `Real.softplus` is infinitely continuously differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_softplus : ContDiff ℝ (⊤ : ℕ∞) Real.softplus :=
  contDiff_softplus_omega.of_le le_top

/-- First derivative of `Real.softplus` is strictly positive everywhere. -/
theorem deriv_softplus_pos (x : ℝ) : 0 < deriv Real.softplus x := by
  rw [Real.deriv_softplus]; positivity

/-- Exact second derivative formula: `(deriv Real.softplus)'(x) = exp x / (1 + exp x)^2`. -/
theorem hasDerivAt_deriv_softplus (x : ℝ) :
    HasDerivAt (deriv Real.softplus) (Real.exp x / (1 + Real.exp x) ^ 2) x := by
  rw [show deriv Real.softplus = fun y ↦ Real.exp y / (1 + Real.exp y) from
    funext Real.deriv_softplus]
  refine ((Real.hasDerivAt_exp x).div ((Real.hasDerivAt_exp x).const_add 1)
    (by positivity)).congr_deriv ?_
  ring

/-- The derivative of `Real.softplus` is differentiable everywhere on `ℝ`. -/
theorem differentiable_deriv_softplus : Differentiable ℝ (deriv Real.softplus) :=
  fun x ↦ (hasDerivAt_deriv_softplus x).differentiableAt

/-- Exact second derivative of `Real.softplus` at `x`:
`(deriv Real.softplus)'(x) = exp x / (1 + exp x)^2`. -/
@[simp, grind =]
theorem deriv_deriv_softplus (x : ℝ) :
    deriv (deriv Real.softplus) x = Real.exp x / (1 + Real.exp x) ^ 2 :=
  (hasDerivAt_deriv_softplus x).deriv

/-- Second derivative of `Real.softplus` is strictly positive everywhere. -/
theorem deriv_deriv_softplus_pos (x : ℝ) : 0 < deriv (deriv Real.softplus) x := by
  rw [deriv_deriv_softplus]; positivity

/-- First derivative of `Real.softplus` is strictly increasing on `ℝ`. -/
theorem strictMono_deriv_softplus : StrictMono (deriv Real.softplus) :=
  strictMono_of_deriv_pos fun x ↦ deriv_deriv_softplus_pos x

/-- `Real.softplus` is globally strictly convex on `ℝ`. -/
theorem strictConvexOn_softplus : StrictConvexOn ℝ Set.univ Real.softplus :=
  strictConvexOn_univ_of_deriv2_pos Real.continuous_softplus fun x ↦ by
    simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using
      deriv_deriv_softplus_pos x

end SoftplusCalculus

/-! ### 3. Boyd–Vandenberghe Convex and Strictly Convex Composition Principles -/

section BoydVandenberghe

/-- A nonnegative linear combination of convex functions on a convex set `s` is convex on `s`. -/
theorem convexOn_sum_nonneg {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]
    {s : Set E} (hs : Convex ℝ s) (I : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    {f : ι → E → ℝ} (hf : ∀ i ∈ I, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ I, w i * f i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hfi := mul_le_mul_of_nonneg_left ((hf i hi).2 hx hy ha hb hab) (hw i hi)
  simp only [smul_eq_mul] at hfi; linarith

/-- A nonnegative linear combination of convex functions with at least one strictly convex
summand having strictly positive weight is strictly convex on `s`. -/
theorem strictConvexOn_sum_pos {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]
    {s : Set E} (hs : Convex ℝ s) (I : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    {f : ι → E → ℝ} (hf : ∀ i ∈ I, ConvexOn ℝ s (f i))
    (hstrict : ∃ i₀ ∈ I, 0 < w i₀ ∧ StrictConvexOn ℝ s (f i₀)) :
    StrictConvexOn ℝ s (fun x ↦ ∑ i ∈ I, w i * f i x) := by
  rcases hstrict with ⟨i₀, hi₀, hw₀, hf₀⟩
  refine ⟨hs, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
  · have hfi := mul_le_mul_of_nonneg_left ((hf i hi).2 hx hy ha.le hb.le hab) (hw i hi)
    simp only [smul_eq_mul] at hfi; linarith
  · have hf0 := mul_lt_mul_of_pos_left (hf₀.2 hx hy hne ha hb hab) hw₀
    simp only [smul_eq_mul] at hf0; linarith

/-- Boyd–Vandenberghe convex composition rule: if `h : (Fin k → ℝ) → ℝ` is convex and
coordinatewise nondecreasing on `t`, `g : E → Fin k → ℝ` maps `s` into `t`, and each coordinate
`g · i` is convex on `s`, then `x ↦ h (g x)` is convex on `s`. -/
theorem convexOn_comp_coordwise_mono {E : Type*} [AddCommMonoid E] [SMul ℝ E] {k : ℕ}
    {s : Set E} (hs : Convex ℝ s) {t : Set (Fin k → ℝ)} {h : (Fin k → ℝ) → ℝ}
    {g : E → Fin k → ℝ} (hh_conv : ConvexOn ℝ t h)
    (hh_mono : ∀ u ∈ t, ∀ v ∈ t, u ≤ v → h u ≤ h v)
    (hmap : Set.MapsTo g s t) (hg : ∀ i, ConvexOn ℝ s (fun x ↦ g x i)) :
    ConvexOn ℝ s (fun x ↦ h (g x)) :=
  ⟨hs, fun _ hx _ hy _ _ ha hb hab ↦
    (hh_mono _ (hmap (hs hx hy ha hb hab)) _ (hh_conv.1 (hmap hx) (hmap hy) ha hb hab)
      fun i ↦ (hg i).2 hx hy ha hb hab).trans (hh_conv.2 (hmap hx) (hmap hy) ha hb hab)⟩

/-- Strict Boyd–Vandenberghe composition rule: if `h` is convex, coordinatewise nondecreasing, and
strictly increasing whenever one coordinate strictly increases, while all coordinates of `g` are
convex and at least one coordinate is strictly convex, then `h ∘ g` is strictly convex. -/
theorem strictConvexOn_comp_coordwise_strictMono {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {k : ℕ} {s : Set E} (hs : Convex ℝ s) {t : Set (Fin k → ℝ)} {h : (Fin k → ℝ) → ℝ}
    {g : E → Fin k → ℝ} (hh_conv : ConvexOn ℝ t h)
    (hh_smono : ∀ u ∈ t, ∀ v ∈ t, u ≤ v → (∃ i₀, u i₀ < v i₀) → h u < h v)
    (hmap : Set.MapsTo g s t) (hg : ∀ i, ConvexOn ℝ s (fun x ↦ g x i))
    (hg_strict : ∃ i₀, StrictConvexOn ℝ s (fun x ↦ g x i₀)) :
    StrictConvexOn ℝ s (fun x ↦ h (g x)) := by
  rcases hg_strict with ⟨i₀, hi₀⟩
  exact ⟨hs, fun _ hx _ hy hne _ _ ha hb hab ↦
    (hh_smono _ (hmap (hs hx hy ha.le hb.le hab)) _
      (hh_conv.1 (hmap hx) (hmap hy) ha.le hb.le hab)
      (fun i ↦ (hg i).2 hx hy ha.le hb.le hab) ⟨i₀, hi₀.2 hx hy hne ha hb hab⟩).trans_le
      (hh_conv.2 (hmap hx) (hmap hy) ha.le hb.le hab)⟩

/-- Pre-composing a strictly convex function with an injective matrix-affine transformation
`x ↦ S *ᵥ x + b` preserves strict convexity. -/
theorem strictConvexOn_comp_affine_injective {m n : ℕ}
    {s : Set (Fin n → ℝ)} (hs : Convex ℝ s) {t : Set (Fin m → ℝ)}
    {S : Matrix (Fin m) (Fin n) ℝ} (hS : Function.Injective S.mulVec) (b : Fin m → ℝ)
    {h : (Fin m → ℝ) → ℝ} (hh : StrictConvexOn ℝ t h)
    (hmap : Set.MapsTo (fun x ↦ S *ᵥ x + b) s t) :
    StrictConvexOn ℝ s (fun x ↦ h (S *ᵥ x + b)) := by
  refine ⟨hs, fun x hx y hy hne a c ha hc hac ↦ ?_⟩
  have hne' : S *ᵥ x + b ≠ S *ᵥ y + b := fun heq ↦ hne (hS (add_right_cancel heq))
  have hcomb : S *ᵥ (a • x + c • y) + b = a • (S *ᵥ x + b) + c • (S *ᵥ y + b) := by
    ext i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb_eq : b i = a * b i + c * b i := by rw [← add_mul, hac, one_mul]
    linarith
  dsimp only
  rw [hcomb]
  exact hh.2 (hmap hx) (hmap hy) hne' ha hc hac

/-- Pre-composing a strictly convex function with an injective linear map preserves strict
convexity. -/
theorem strictConvexOn_comp_linearMap_injective {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {s : Set E} (hs : Convex ℝ s) {t : Set F} (L : E →ₗ[ℝ] F) (hL : Function.Injective L)
    {h : F → ℝ} (hh : StrictConvexOn ℝ t h) (hmap : Set.MapsTo L s t) :
    StrictConvexOn ℝ s (fun x ↦ h (L x)) := by
  refine ⟨hs, fun x hx y hy hne a c ha hc hac ↦ ?_⟩
  simpa only [map_add, map_smul] using
    hh.2 (hmap hx) (hmap hy) (fun heq ↦ hne (hL heq)) ha hc hac

end BoydVandenberghe

/-! ### 4. Softplus Input Convex Neural Networks on Euclidean Space -/

section SoftplusIcnn

/-- Euclidean-space scalar evaluation of an `Optimization.Ficnn nIn 1 width` with
`Real.softplus` hidden activations and linear output layer. -/
def icnnEval {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) (u : EuclideanSpace ℝ (Fin nIn)) : ℝ :=
  net.evalScalar Real.softplus u.ofLp

theorem icnnEval_def {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) (u : EuclideanSpace ℝ (Fin nIn)) :
    icnnEval net u = net.evalScalar Real.softplus u.ofLp := rfl

@[simp, grind =]
theorem icnnEval_apply {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) (u : EuclideanSpace ℝ (Fin nIn)) :
    icnnEval net u =
      (net.outWeight *ᵥ net.evalHidden Real.softplus u.ofLp (Fin.last k) +
        net.outSkip *ᵥ u.ofLp + net.outBias) 0 := rfl

/-- Unconditional global convexity of `icnnEval net` under nonnegative inter-layer and output
weights `net.IsNonnegWeights`. -/
theorem convexOn_icnnEval {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) (hW : net.IsNonnegWeights) :
    ConvexOn ℝ Set.univ (icnnEval net) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ _ _ ha hb hab
  exact (net.convexOn_evalScalar hW Real.convexOn_softplus
    Real.strictMono_softplus.monotone).2 (Set.mem_univ x.ofLp) (Set.mem_univ y.ofLp) ha hb hab

private lemma contDiff_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {k : WithTop ℕ∞} (i : Fin m) {f : E → Fin m → ℝ} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun x ↦ f x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).contDiff.comp hf

private lemma contDiff_mulVec_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {k : WithTop ℕ∞} (M : Matrix (Fin m) (Fin n) ℝ) {f : E → Fin n → ℝ}
    (hf : ContDiff ℝ k f) : ContDiff ℝ k (fun x ↦ M *ᵥ f x) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ k fun x ↦ ∑ j : Fin n, M i j * f x j
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_coord j hf)

/-- Every hidden layer of an arbitrary `Optimization.Ficnn` with `Real.softplus` hidden
activations is `C^∞` on `Fin nIn → ℝ`, regardless of weight signs. -/
theorem contDiff_evalHidden_softplus {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (l : Fin (k + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ net.evalHidden Real.softplus x l) := by
  induction l using Fin.induction with
  | zero =>
    rw [show (fun x ↦ net.evalHidden Real.softplus x 0) =
        fun x i ↦ Real.softplus ((net.firstSkip *ᵥ x + net.firstBias) i) from
      funext fun x ↦ net.evalHidden_zero Real.softplus x]
    exact contDiff_pi.mpr fun i ↦ contDiff_softplus.comp
      (contDiff_coord i ((contDiff_mulVec_comp net.firstSkip contDiff_id).add contDiff_const))
  | succ l ih =>
    rw [show (fun x ↦ net.evalHidden Real.softplus x l.succ) =
        fun x i ↦ Real.softplus ((net.interWeight l *ᵥ net.evalHidden Real.softplus x l.castSucc +
          net.interSkip l *ᵥ x + net.interBias l) i) from
      funext fun x ↦ net.evalHidden_succ Real.softplus x l]
    exact contDiff_pi.mpr fun i ↦ contDiff_softplus.comp (contDiff_coord i
      (((contDiff_mulVec_comp (net.interWeight l) ih).add
        (contDiff_mulVec_comp (net.interSkip l) contDiff_id)).add contDiff_const))

/-- The vector output of an arbitrary `Optimization.Ficnn` with `Real.softplus` hidden
activations is `C^∞` on `Fin nIn → ℝ`. -/
theorem contDiff_eval_softplus {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) :
    ContDiff ℝ (⊤ : ℕ∞) (net.eval Real.softplus) := by
  rw [show net.eval Real.softplus = fun x ↦
      net.outWeight *ᵥ net.evalHidden Real.softplus x (Fin.last k) +
        net.outSkip *ᵥ x + net.outBias from funext (net.eval_def Real.softplus)]
  exact ((contDiff_mulVec_comp net.outWeight (contDiff_evalHidden_softplus net (Fin.last k))).add
    (contDiff_mulVec_comp net.outSkip contDiff_id)).add contDiff_const

/-- The scalar output of an arbitrary `Optimization.Ficnn nIn 1 width` with `Real.softplus`
hidden activations is `C^∞` on `Fin nIn → ℝ`. -/
theorem contDiff_evalScalar_softplus {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) :
    ContDiff ℝ (⊤ : ℕ∞) (net.evalScalar Real.softplus) :=
  contDiff_coord 0 (contDiff_eval_softplus net)

/-- Every `icnnEval net` on `EuclideanSpace ℝ (Fin nIn)` is `C^∞`, regardless of weight signs. -/
theorem contDiff_icnnEval {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) : ContDiff ℝ (⊤ : ℕ∞) (icnnEval net) := by
  let toCoord : EuclideanSpace ℝ (Fin nIn) →L[ℝ] (Fin nIn → ℝ) :=
    ⟨⟨⟨WithLp.ofLp, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, PiLp.continuous_ofLp 2 _⟩
  exact (contDiff_evalScalar_softplus net).comp toCoord.contDiff

/-- Every `icnnEval net` is Fréchet differentiable everywhere on `EuclideanSpace ℝ (Fin nIn)`. -/
theorem differentiable_icnnEval {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) : Differentiable ℝ (icnnEval net) :=
  (contDiff_icnnEval net).differentiable (by simp)

/-- The gradient `∇ (icnnEval net)` is `C^∞` on `EuclideanSpace ℝ (Fin nIn)`. -/
theorem contDiff_gradient_icnnEval {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) :
    ContDiff ℝ (⊤ : ℕ∞) (gradient (icnnEval net)) :=
  (contDiff_icnnEval net).gradient_right (by simp)

/-- Backward neuron-to-output sensitivity weights of a single-output `Ficnn`. -/
def outputSensitivity {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) : (l : Fin (k + 1)) → Fin (width l) → ℝ :=
  Fin.reverseInduction (fun j ↦ net.outWeight 0 j)
    (fun l w j ↦ ∑ i : Fin (width l.succ), w i * net.interWeight l i j)

@[simp, grind =]
theorem outputSensitivity_last {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) (j : Fin (width (Fin.last k))) :
    outputSensitivity net (Fin.last k) j = net.outWeight 0 j := by
  rw [outputSensitivity, Fin.reverseInduction_last]

@[simp, grind =]
theorem outputSensitivity_castSucc {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) (l : Fin k) (j : Fin (width l.castSucc)) :
    outputSensitivity net l.castSucc j =
      ∑ i : Fin (width l.succ), outputSensitivity net l.succ i * net.interWeight l i j := by
  rw [outputSensitivity, Fin.reverseInduction_castSucc]; rfl

/-- Backward output sensitivities are nonnegative whenever the ICNN has nonnegative weights. -/
theorem outputSensitivity_nonneg {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    {net : Optimization.Ficnn nIn 1 width} (hW : net.IsNonnegWeights)
    (l : Fin (k + 1)) (j : Fin (width l)) : 0 ≤ outputSensitivity net l j := by
  induction l using Fin.reverseInduction with
  | last => rw [outputSensitivity_last]; exact hW.2 0 j
  | cast l ih =>
    rw [outputSensitivity_castSucc]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ih i) (hW.1 l i j)

/-- Concrete structural condition guaranteeing strict convexity and positive-definite Hessians
for a softplus ICNN: nonnegative inter-layer/output weights, injective `firstSkip.mulVec`,
and strictly positive output sensitivity from every first-layer neuron. -/
def IsStrictlyConvexIcnn {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) : Prop :=
  net.IsNonnegWeights ∧
    Function.Injective net.firstSkip.mulVec ∧
    ∀ j : Fin (width 0), 0 < outputSensitivity net 0 j

@[simp, grind =]
theorem isStrictlyConvexIcnn_iff {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) :
    IsStrictlyConvexIcnn net ↔
      net.IsNonnegWeights ∧ Function.Injective net.firstSkip.mulVec ∧
        ∀ j : Fin (width 0), 0 < outputSensitivity net 0 j := Iff.rfl

private lemma iteratedDeriv_two_comp_scalar {σ a : ℝ → ℝ} {t : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (a t)) (ha : ContDiffAt ℝ 2 a t) :
    iteratedDeriv 2 (σ ∘ a) t =
      deriv (deriv σ) (a t) * deriv a t ^ 2 + deriv σ (a t) * iteratedDeriv 2 a t := by
  have h := TauCeti.iteratedDeriv_two_comp hσ ha
  rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, fderiv_eq_smul_deriv, smul_eq_mul,
    smul_eq_mul, show iteratedDeriv 2 σ (a t) = deriv (deriv σ) (a t) from by
      simp [iteratedDeriv_succ, iteratedDeriv_zero]] at h
  rw [h]; ring

private lemma contDiff_evalHidden_line {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (x v : Fin nIn → ℝ) (l : Fin (k + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ net.evalHidden Real.softplus (x + t • v) l) :=
  (contDiff_evalHidden_softplus net l).comp (contDiff_const.add (contDiff_id.smul contDiff_const))

private lemma contDiff_preAct_line {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (x v : Fin nIn → ℝ) (l : Fin (k + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ net.preAct Real.softplus (x + t • v) l) := by
  cases l using Fin.cases with
  | zero =>
    rw [show (fun t : ℝ ↦ net.preAct Real.softplus (x + t • v) 0) =
        fun t ↦ net.firstSkip *ᵥ (x + t • v) + net.firstBias from
      funext fun t ↦ net.preAct_zero Real.softplus (x + t • v)]
    exact (contDiff_mulVec_comp net.firstSkip
      (contDiff_const.add (contDiff_id.smul contDiff_const))).add contDiff_const
  | succ l =>
    rw [show (fun t : ℝ ↦ net.preAct Real.softplus (x + t • v) l.succ) =
        fun t ↦ net.interWeight l *ᵥ net.evalHidden Real.softplus (x + t • v) l.castSucc +
          net.interSkip l *ᵥ (x + t • v) + net.interBias l from
      funext fun t ↦ net.preAct_succ Real.softplus (x + t • v) l]
    exact ((contDiff_mulVec_comp (net.interWeight l)
      (contDiff_evalHidden_line net x v l.castSucc)).add
      (contDiff_mulVec_comp (net.interSkip l)
        (contDiff_const.add (contDiff_id.smul contDiff_const)))).add contDiff_const

private lemma iteratedDeriv_two_evalHidden_zero {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (x v : Fin nIn → ℝ) (i : Fin (width 0)) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ net.evalHidden Real.softplus (x + s • v) 0 i) t =
      deriv (deriv Real.softplus) (net.preAct Real.softplus (x + t • v) 0 i) *
        ((net.firstSkip *ᵥ v) i) ^ 2 := by
  have ha_eq : (fun s : ℝ ↦ net.preAct Real.softplus (x + s • v) 0 i) =
      fun s : ℝ ↦ (net.firstSkip *ᵥ x + net.firstBias) i + s • (net.firstSkip *ᵥ v) i := by
    funext s; rw [net.preAct_zero, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hcomp : (fun s : ℝ ↦ net.evalHidden Real.softplus (x + s • v) 0 i) =
      Real.softplus ∘ (fun s : ℝ ↦ net.preAct Real.softplus (x + s • v) 0 i) :=
    funext fun s ↦ by rw [net.evalHidden_eq_comp_preAct]; rfl
  rw [hcomp, iteratedDeriv_two_comp_scalar (contDiff_softplus.contDiffAt.of_le (by simp))
    ((contDiff_coord i (contDiff_preAct_line net x v 0)).contDiffAt.of_le (by simp)),
    ha_eq, TauCeti.deriv_const_add_smul, TauCeti.iteratedDeriv_two_const_add_smul]
  simp

private lemma iteratedDeriv_two_evalHidden_succ_eq {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (x v : Fin nIn → ℝ) (l : Fin k)
    (i : Fin (width l.succ)) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ net.evalHidden Real.softplus (x + s • v) l.succ i) t =
      deriv (deriv Real.softplus) (net.preAct Real.softplus (x + t • v) l.succ i) *
          deriv (fun s : ℝ ↦ net.preAct Real.softplus (x + s • v) l.succ i) t ^ 2 +
        deriv Real.softplus (net.preAct Real.softplus (x + t • v) l.succ i) *
          ∑ j : Fin (width l.castSucc), net.interWeight l i j *
            iteratedDeriv 2
              (fun s : ℝ ↦ net.evalHidden Real.softplus (x + s • v) l.castSucc j) t := by
  have hcomp : (fun s : ℝ ↦ net.evalHidden Real.softplus (x + s • v) l.succ i) =
      Real.softplus ∘ (fun s : ℝ ↦ net.preAct Real.softplus (x + s • v) l.succ i) :=
    funext fun s ↦ by rw [net.evalHidden_eq_comp_preAct]; rfl
  rw [hcomp, iteratedDeriv_two_comp_scalar (contDiff_softplus.contDiffAt.of_le (by simp))
    ((contDiff_coord i (contDiff_preAct_line net x v l.succ)).contDiffAt.of_le (by simp))]
  congr 2
  set fsum : ℝ → ℝ := fun s ↦ ∑ j : Fin (width l.castSucc),
    net.interWeight l i j * net.evalHidden Real.softplus (x + s • v) l.castSucc j
  set faff : ℝ → ℝ := fun s ↦
    (net.interSkip l *ᵥ x + net.interBias l) i + s • (net.interSkip l *ᵥ v) i
  have ha_eq : (fun s : ℝ ↦ net.preAct Real.softplus (x + s • v) l.succ i) =
      fun s ↦ fsum s + faff s := funext fun s ↦ by
    rw [net.preAct_succ, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [fsum, faff, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
    ring
  have hfsum_cd : ContDiffAt ℝ 2 fsum t := ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul
    ((contDiff_coord j (contDiff_evalHidden_line net x v l.castSucc)).contDiffAt.of_le (by simp))
  have hfaff_cd : ContDiffAt ℝ 2 faff t :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  rw [ha_eq, iteratedDeriv_fun_add hfsum_cd hfaff_cd, TauCeti.iteratedDeriv_two_const_add_smul,
    Pi.zero_apply, add_zero, iteratedDeriv_fun_sum fun j _ ↦ contDiffAt_const.mul
      ((contDiff_coord j (contDiff_evalHidden_line net x v l.castSucc)).contDiffAt.of_le (by simp))]
  exact Finset.sum_congr rfl fun j _ ↦ iteratedDeriv_const_mul_field (net.interWeight l i j) _

private lemma iteratedDeriv_two_evalHidden_nonneg {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (hW : net.IsNonnegWeights)
    (x v : Fin nIn → ℝ) (l : Fin (k + 1)) (i : Fin (width l)) (t : ℝ) :
    0 ≤ iteratedDeriv 2 (fun s : ℝ ↦ net.evalHidden Real.softplus (x + s • v) l i) t := by
  induction l using Fin.induction with
  | zero =>
    rw [iteratedDeriv_two_evalHidden_zero]
    exact mul_nonneg (deriv_deriv_softplus_pos _).le (sq_nonneg _)
  | succ l ih =>
    rw [iteratedDeriv_two_evalHidden_succ_eq]
    exact add_nonneg (mul_nonneg (deriv_deriv_softplus_pos _).le (sq_nonneg _))
      (mul_nonneg (deriv_softplus_pos _).le
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW.1 l i j) (ih j)))

private lemma iteratedDeriv_two_evalHidden_pos_of_isStrictlyConvexIcnn
    {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    {net : Optimization.Ficnn nIn 1 width} (hnet : IsStrictlyConvexIcnn net)
    (x : Fin nIn → ℝ) {v : Fin nIn → ℝ} (hv : v ≠ 0) (t : ℝ) (l : Fin (k + 1)) :
    ∃ i : Fin (width l), 0 < outputSensitivity net l i ∧
      0 < iteratedDeriv 2 (fun s : ℝ ↦ net.evalHidden Real.softplus (x + s • v) l i) t := by
  induction l using Fin.induction with
  | zero =>
    have hSv : net.firstSkip *ᵥ v ≠ 0 := fun h0 ↦
      hv (hnet.2.1 (by simpa [Matrix.mulVec_zero] using h0))
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (width 0), (net.firstSkip *ᵥ v) j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hSv (funext h)
    refine ⟨j₀, hnet.2.2 j₀, ?_⟩
    rw [iteratedDeriv_two_evalHidden_zero]
    exact mul_pos (deriv_deriv_softplus_pos _) (sq_pos_of_ne_zero hj₀)
  | succ l ih =>
    rcases ih with ⟨j₀, hj₀_sens, hj₀_d2⟩
    rw [outputSensitivity_castSucc] at hj₀_sens
    obtain ⟨i₀, hi₀_pos⟩ : ∃ i₀ : Fin (width l.succ),
        0 < outputSensitivity net l.succ i₀ * net.interWeight l i₀ j₀ := by
      by_contra h; push Not at h
      linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ h i]
    have hi₀_sens : 0 < outputSensitivity net l.succ i₀ :=
      lt_of_le_of_ne (outputSensitivity_nonneg hnet.1 l.succ i₀)
        fun h0 ↦ by simp [← h0] at hi₀_pos
    have hi₀_W : 0 < net.interWeight l i₀ j₀ :=
      lt_of_le_of_ne (hnet.1.1 l i₀ j₀) fun h0 ↦ by simp [← h0] at hi₀_pos
    refine ⟨i₀, hi₀_sens, ?_⟩
    rw [iteratedDeriv_two_evalHidden_succ_eq]
    have hterm1 : 0 ≤ deriv (deriv Real.softplus)
        (net.preAct Real.softplus (x + t • v) l.succ i₀) *
        deriv (fun s : ℝ ↦ net.preAct Real.softplus (x + s • v) l.succ i₀) t ^ 2 :=
      mul_nonneg (deriv_deriv_softplus_pos _).le (sq_nonneg _)
    have hterm2 : 0 < deriv Real.softplus (net.preAct Real.softplus (x + t • v) l.succ i₀) *
        ∑ j : Fin (width l.castSucc), net.interWeight l i₀ j *
          iteratedDeriv 2 (fun s : ℝ ↦ net.evalHidden Real.softplus (x + s • v) l.castSucc j) t :=
      mul_pos (deriv_softplus_pos _) <| lt_of_lt_of_le (mul_pos hi₀_W hj₀_d2)
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hnet.1.1 l i₀ j)
          (iteratedDeriv_two_evalHidden_nonneg net hnet.1 x v l.castSucc j t))
          (Finset.mem_univ j₀))
    linarith

private lemma iteratedDeriv_two_icnnEval_line_eq {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) (u v : EuclideanSpace ℝ (Fin nIn)) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ icnnEval net (u + s • v)) t =
      ∑ i : Fin (width (Fin.last k)), net.outWeight 0 i *
        iteratedDeriv 2
          (fun s : ℝ ↦ net.evalHidden Real.softplus (u.ofLp + s • v.ofLp) (Fin.last k) i) t := by
  set fsum : ℝ → ℝ := fun s ↦ ∑ i : Fin (width (Fin.last k)),
    net.outWeight 0 i * net.evalHidden Real.softplus (u.ofLp + s • v.ofLp) (Fin.last k) i
  set faff : ℝ → ℝ := fun s ↦
    (net.outSkip *ᵥ u.ofLp + net.outBias) 0 + s • (net.outSkip *ᵥ v.ofLp) 0
  have heq : (fun s : ℝ ↦ icnnEval net (u + s • v)) = fun s ↦ fsum s + faff s :=
    funext fun s ↦ by
      simp only [icnnEval_apply, fsum, faff, WithLp.ofLp_add, WithLp.ofLp_smul]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul]; ring
  have hsum_cd : ContDiffAt ℝ 2 fsum t := ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul
    ((contDiff_coord i (contDiff_evalHidden_line net u.ofLp v.ofLp (Fin.last k))).contDiffAt.of_le
      (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
  have haff_cd : ContDiffAt ℝ 2 faff t := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  rw [heq, iteratedDeriv_fun_add hsum_cd haff_cd, TauCeti.iteratedDeriv_two_const_add_smul,
    Pi.zero_apply, add_zero, iteratedDeriv_fun_sum fun i _ ↦ contDiffAt_const.mul
      ((contDiff_coord i
        (contDiff_evalHidden_line net u.ofLp v.ofLp (Fin.last k))).contDiffAt.of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))]
  exact Finset.sum_congr rfl fun i _ ↦ iteratedDeriv_const_mul_field (net.outWeight 0 i) _

private lemma fderiv_fderiv_icnnEval_line {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) (u v : EuclideanSpace ℝ (Fin nIn)) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ icnnEval net (u + s • v)) t =
      fderiv ℝ (fderiv ℝ (icnnEval net)) (u + t • v) v v := by
  have hcomp := TauCeti.iteratedDeriv_two_comp (f := icnnEval net)
    (γ := fun s : ℝ ↦ u + s • v) (t := t)
    ((contDiff_icnnEval net).contDiffAt.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  rwa [TauCeti.deriv_const_add_smul, TauCeti.iteratedDeriv_two_const_add_smul,
    Pi.zero_apply, map_zero, add_zero] at hcomp

/-- Under `IsStrictlyConvexIcnn net`, the second directional derivative of `icnnEval net` is
strictly positive along every nonzero direction `v` at every point `u`. -/
theorem fderiv_fderiv_icnnEval_pos {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    {net : Optimization.Ficnn nIn 1 width} (hnet : IsStrictlyConvexIcnn net)
    (u : EuclideanSpace ℝ (Fin nIn)) {v : EuclideanSpace ℝ (Fin nIn)} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (icnnEval net)) u v v := by
  have hv' : v.ofLp ≠ 0 := fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
  obtain ⟨i₀, hi₀_sens, hi₀_d2⟩ :=
    iteratedDeriv_two_evalHidden_pos_of_isStrictlyConvexIcnn hnet u.ofLp hv' 0 (Fin.last k)
  rw [outputSensitivity_last] at hi₀_sens
  have hline_pos : 0 < iteratedDeriv 2 (fun s : ℝ ↦ icnnEval net (u + s • v)) 0 := by
    rw [iteratedDeriv_two_icnnEval_line_eq]
    exact lt_of_lt_of_le (mul_pos hi₀_sens hi₀_d2) (Finset.single_le_sum (fun i _ ↦
      mul_nonneg (hnet.1.2 0 i)
        (iteratedDeriv_two_evalHidden_nonneg net hnet.1 u.ofLp v.ofLp (Fin.last k) i 0))
      (Finset.mem_univ i₀))
  have hline := fderiv_fderiv_icnnEval_line net u v 0
  simp only [zero_smul, add_zero] at hline
  rwa [← hline]

/-- The Hessian matrix of `icnnEval net` in the standard orthonormal basis is symmetric
everywhere for every `net : Optimization.Ficnn nIn 1 width`. -/
theorem isSymm_hessianMatrix_icnnEval {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn 1 width) (u : EuclideanSpace ℝ (Fin nIn)) :
    (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin nIn) ℝ) (icnnEval net) u).IsSymm :=
  TauCeti.hessianMatrix_transpose (EuclideanSpace.basisFun (Fin nIn) ℝ)
    ((contDiff_icnnEval net).contDiffAt.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))

/-- Under `IsStrictlyConvexIcnn net`, the Hessian matrix of `icnnEval net` in the standard
orthonormal basis is symmetric positive definite at every point `u`. -/
theorem posDef_hessianMatrix_icnnEval {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    {net : Optimization.Ficnn nIn 1 width} (hnet : IsStrictlyConvexIcnn net)
    (u : EuclideanSpace ℝ (Fin nIn)) :
    (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin nIn) ℝ) (icnnEval net) u).PosDef := by
  let b := EuclideanSpace.basisFun (Fin nIn) ℝ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_hessianMatrix_icnnEval net u)) fun x hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin nIn) := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  have hv_sum : ∑ i : Fin nIn, x i • b i = v := by
    ext j; simp [b, v, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hsum : star x ⬝ᵥ (TauCeti.hessianMatrix b (icnnEval net) u *ᵥ x) =
      ∑ i : Fin nIn, x i * ∑ j : Fin nIn,
        x j * fderiv ℝ (fderiv ℝ (icnnEval net)) u (b j) (b i) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, TauCeti.hessianMatrix_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hv_eq : fderiv ℝ (fderiv ℝ (icnnEval net)) u (∑ j, x j • b j) (∑ i, x i • b i) =
      ∑ i, x i * ∑ j, x j * fderiv ℝ (fderiv ℝ (icnnEval net)) u (b j) (b i) := by
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  rw [hsum, ← hv_eq, hv_sum]
  exact fderiv_fderiv_icnnEval_pos hnet u hv_ne

/-- Under `IsStrictlyConvexIcnn net`, `icnnEval net` is globally strictly convex on
`EuclideanSpace ℝ (Fin nIn)`. -/
theorem strictConvexOn_icnnEval {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    {net : Optimization.Ficnn nIn 1 width} (hnet : IsStrictlyConvexIcnn net) :
    StrictConvexOn ℝ Set.univ (icnnEval net) := by
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ icnnEval net (x + t • (y - x))
  have hφ_cont : Continuous φ := (contDiff_icnnEval net).continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hφ_d2 : ∀ t : ℝ, 0 < deriv^[2] φ t := fun t ↦ by
    rw [← iteratedDeriv_eq_iterate, fderiv_fderiv_icnnEval_line]
    exact fderiv_fderiv_icnnEval_pos hnet (x + t • (y - x)) (sub_ne_zero.mpr hne.symm)
  have hineq := (strictConvexOn_univ_of_deriv2_pos hφ_cont hφ_d2).2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  have hvec : x + (a • (0 : ℝ) + b • (1 : ℝ)) • (y - x) = a • x + b • y := by
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
    rw [eq_sub_of_add_eq hab, sub_smul, one_smul, smul_sub]; abel
  have h0 : φ 0 = icnnEval net x := by simp [φ]
  have h1 : φ 1 = icnnEval net y := by simp [φ]
  have hm : φ (a • (0 : ℝ) + b • (1 : ℝ)) = icnnEval net (a • x + b • y) := by simp only [φ, hvec]
  rw [h0, h1, hm] at hineq
  simpa [smul_eq_mul] using hineq

/-- Sharpness counterexample: the zero-weight ICNN satisfies `IsNonnegWeights` and global
convexity, yet fails both `IsStrictlyConvexIcnn` and `StrictConvexOn`. -/
theorem zeroIcnn_convex_not_strictConvex :
    ∃ net : Optimization.Ficnn (k := 0) 2 1 (fun _ ↦ 2),
      net.IsNonnegWeights ∧ ConvexOn ℝ Set.univ (icnnEval net) ∧
      ¬ IsStrictlyConvexIcnn net ∧ ¬ StrictConvexOn ℝ Set.univ (icnnEval net) := by
  let net : Optimization.Ficnn (k := 0) 2 1 (fun _ ↦ 2) :=
    { firstSkip := 0, firstBias := 0, interWeight := fun l ↦ l.elim0
      interSkip := fun l ↦ l.elim0, interBias := fun l ↦ l.elim0
      outWeight := 0, outSkip := 0, outBias := 0 }
  have hW : net.IsNonnegWeights := ⟨fun l ↦ l.elim0, fun _ _ ↦ le_rfl⟩
  refine ⟨net, hW, convexOn_icnnEval net hW, ?_, ?_⟩
  · intro hsc
    have h0 := hsc.2.2 0
    rw [show (0 : Fin (0 + 1)) = Fin.last 0 from rfl, outputSensitivity_last] at h0
    simp [net] at h0
  · intro hsc
    have hev : ∀ u : EuclideanSpace ℝ (Fin 2), icnnEval net u = 0 := fun u ↦ by
      simp [icnnEval_apply, net]
    have hlt := hsc.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
      (Set.mem_univ (EuclideanSpace.single 0 (1 : ℝ)))
      (by intro h; have := congrFun (congrArg WithLp.ofLp h) 0; simp at this)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [hev, smul_eq_mul, mul_zero, add_zero, lt_self_iff_false] at hlt

/-- Sharpness counterexample: a negative output weight `outWeight 0 0 = -1` breaks global
convexity of `icnnEval net`. -/
theorem negOutWeightIcnn_not_convex :
    ∃ net : Optimization.Ficnn (k := 0) 2 1 (fun _ ↦ 2),
      ¬ net.IsNonnegWeights ∧ ¬ ConvexOn ℝ Set.univ (icnnEval net) := by
  let net : Optimization.Ficnn (k := 0) 2 1 (fun _ ↦ 2) :=
    { firstSkip := 1, firstBias := 0, interWeight := fun l ↦ l.elim0
      interSkip := fun l ↦ l.elim0, interBias := fun l ↦ l.elim0
      outWeight := Matrix.of fun _ j ↦ if j = 0 then -1 else 0, outSkip := 0, outBias := 0 }
  have hev : ∀ u : EuclideanSpace ℝ (Fin 2), icnnEval net u = -Real.softplus (u 0) := fun u ↦ by
    simp [icnnEval_apply, net, Matrix.mulVec, dotProduct, Optimization.Ficnn.evalHidden_zero]
  refine ⟨net, ?_, ?_⟩
  · intro hW
    have h0 : (0 : ℝ) ≤ net.outWeight 0 0 := hW.2 0 0
    simp only [net, Matrix.of_apply, ↓reduceIte] at h0; norm_num at h0
  · intro hconv
    let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 2 else 0)
    have hineq := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2))) (Set.mem_univ u₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hm : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • u₂ =
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0) := by
      ext i; fin_cases i <;> simp [u₂]
    rw [hm, hev, hev, hev] at hineq
    have hu0 : (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) :
        EuclideanSpace ℝ (Fin 2)) 0 = 1 := rfl
    have hu2 : u₂ 0 = 2 := rfl
    have huz : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    rw [hu0, hu2, huz] at hineq
    have hs := strictConvexOn_softplus.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
      (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num] at hs
    simp only [smul_eq_mul, Real.softplus_zero] at hineq hs
    linarith

end SoftplusIcnn

/-! ### 5. ICNN Friedrichs Hyperbolicity Specializations -/

section FriedrichsSymmetrizability

/-- Hyperbolicity of a strictly convex softplus ICNN closure: for any symmetric flux Jacobian `J`
and any input `u`, pairing `J` with the ICNN Hessian `H(u)` produces real-diagonalizable systems
`J * H(u)` and `H(u)⁻¹ * J`. -/
theorem icnnHessian_friedrichs_diagonalizable {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    {net : Optimization.Ficnn nIn 1 width} (hnet : IsStrictlyConvexIcnn net)
    {J : Matrix (Fin nIn) (Fin nIn) ℝ} (hJ : J.IsSymm) (u : EuclideanSpace ℝ (Fin nIn)) :
    let H := TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin nIn) ℝ) (icnnEval net) u
    (∃ (P : (Matrix (Fin nIn) (Fin nIn) ℝ)ˣ) (eig : Fin nIn → ℝ),
      (P : Matrix (Fin nIn) (Fin nIn) ℝ)⁻¹ * (J * H) * P = Matrix.diagonal eig) ∧
    (∃ (P : (Matrix (Fin nIn) (Fin nIn) ℝ)ˣ) (eig : Fin nIn → ℝ),
      (P : Matrix (Fin nIn) (Fin nIn) ℝ)⁻¹ * (H⁻¹ * J) * P = Matrix.diagonal eig) :=
  ⟨exists_real_diagonalization_mul hJ (posDef_hessianMatrix_icnnEval hnet u),
    exists_real_diagonalization_inv_mul hJ (posDef_hessianMatrix_icnnEval hnet u)⟩

/-- Every complex eigenvalue of `(J * H(u)).map (algebraMap ℝ ℂ)` for a strictly convex softplus
ICNN closure has imaginary part `0`. -/
theorem icnnHessian_im_eq_zero_of_eigenvector {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    {net : Optimization.Ficnn nIn 1 width} (hnet : IsStrictlyConvexIcnn net)
    {J : Matrix (Fin nIn) (Fin nIn) ℝ} (hJ : J.IsSymm) (u : EuclideanSpace ℝ (Fin nIn))
    {μ : ℂ} {v : Fin nIn → ℂ} (hv : v ≠ 0)
    (heig : ((J * TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin nIn) ℝ)
      (icnnEval net) u).map (algebraMap ℝ ℂ)) *ᵥ v = μ • v) : μ.im = 0 :=
  im_eq_zero_of_eigenvector_complex_mul hJ (posDef_hessianMatrix_icnnEval hnet u) hv heig

end FriedrichsSymmetrizability

/-! ### 6. Benchmark Convex-Block ICNN Architectures -/

section BenchmarkArchitectures

/-- Hidden-layer width profile with `depth` layers of width `blockWidth` followed by a final
hidden layer of width `blockWidth / 2`. -/
def paperConvexBlockWidths (blockWidth depth : ℕ) : Fin (depth + 1) → ℕ :=
  Fin.lastCases (blockWidth / 2) (fun _ ↦ blockWidth)

@[simp, grind =]
theorem paperConvexBlockWidths_last (blockWidth depth : ℕ) :
    paperConvexBlockWidths blockWidth depth (Fin.last depth) = blockWidth / 2 :=
  Fin.lastCases_last ..

@[simp, grind =]
theorem paperConvexBlockWidths_castSucc (blockWidth depth : ℕ) (l : Fin depth) :
    paperConvexBlockWidths blockWidth depth l.castSucc = blockWidth :=
  Fin.lastCases_castSucc ..

/-- Width of layer `0` in `paperConvexBlockWidths blockWidth depth` equals `blockWidth` when
`1 ≤ depth`. -/
theorem paperConvexBlockWidths_zero (blockWidth depth : ℕ) (hd : 1 ≤ depth) :
    paperConvexBlockWidths blockWidth depth 0 = blockWidth := by
  have h0 : (0 : Fin (depth + 1)) = (⟨0, hd⟩ : Fin depth).castSucc := rfl
  rw [h0, paperConvexBlockWidths_castSucc]

/-- Every hidden layer in `paperConvexBlockWidths blockWidth depth` has positive width when
`1 ≤ blockWidth / 2`. -/
theorem paperConvexBlockWidths_pos (blockWidth depth : ℕ) (hw : 1 ≤ blockWidth / 2)
    (l : Fin (depth + 1)) : 0 < paperConvexBlockWidths blockWidth depth l := by
  induction l using Fin.lastCases with
  | last => rw [paperConvexBlockWidths_last]; exact hw
  | cast l => rw [paperConvexBlockWidths_castSucc]; omega

/-- Explicit non-degenerate convex-block `Optimization.Ficnn` constructor for any input dimension
`nIn ≤ blockWidth` and depth `1 ≤ depth`. -/
def mkConvexBlockIcnn (nIn blockWidth depth : ℕ) :
    Optimization.Ficnn nIn 1 (paperConvexBlockWidths blockWidth depth) where
  firstSkip := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  firstBias := 0
  interWeight := fun l ↦ Matrix.of fun i j ↦
    if i.1 = j.1 % paperConvexBlockWidths blockWidth depth l.succ then 1 else 0
  interSkip := fun _ ↦ 0
  interBias := fun _ ↦ 0
  outWeight := Matrix.of fun _ _ ↦ 1
  outSkip := 0
  outBias := 0

/-- Every `mkConvexBlockIcnn` with `nIn ≤ blockWidth`, `1 ≤ depth`, and `1 ≤ blockWidth / 2`
satisfies `IsStrictlyConvexIcnn`. -/
theorem isStrictlyConvexIcnn_mkConvexBlockIcnn (nIn blockWidth depth : ℕ)
    (hn : nIn ≤ blockWidth) (hd : 1 ≤ depth) (hw : 1 ≤ blockWidth / 2) :
    IsStrictlyConvexIcnn (mkConvexBlockIcnn nIn blockWidth depth) := by
  have hW : (mkConvexBlockIcnn nIn blockWidth depth).IsNonnegWeights := by
    refine ⟨fun l i j ↦ ?_, fun _ _ ↦ by simp [mkConvexBlockIcnn]⟩
    simp only [mkConvexBlockIcnn, Matrix.of_apply]; split_ifs <;> norm_num
  refine ⟨hW, ?_, ?_⟩
  · intro v₁ v₂ hv
    ext j
    let j' : Fin (paperConvexBlockWidths blockWidth depth 0) :=
      ⟨j.1, by rw [paperConvexBlockWidths_zero blockWidth depth hd]; exact lt_of_lt_of_le j.2 hn⟩
    have hcon := congrFun hv j'
    have heval (v : Fin nIn → ℝ) :
        ((mkConvexBlockIcnn nIn blockWidth depth).firstSkip *ᵥ v) j' = v j := by
      simp only [mkConvexBlockIcnn, Matrix.mulVec, dotProduct, Matrix.of_apply, j']
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr
        have hr' : j.1 ≠ r.1 := fun heq ↦ hr (Fin.ext heq.symm)
        simp [hr']
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    rw [heval v₁, heval v₂] at hcon; exact hcon
  · have hpos : ∀ (l : Fin (depth + 1)) (j : Fin (paperConvexBlockWidths blockWidth depth l)),
        0 < outputSensitivity (mkConvexBlockIcnn nIn blockWidth depth) l j := by
      intro l
      induction l using Fin.reverseInduction with
      | last => intro j; rw [outputSensitivity_last]; simp [mkConvexBlockIcnn]
      | cast l ih =>
        intro j; rw [outputSensitivity_castSucc]
        have hw_pos := paperConvexBlockWidths_pos blockWidth depth hw l.succ
        let i₀ : Fin (paperConvexBlockWidths blockWidth depth l.succ) :=
          ⟨j.1 % paperConvexBlockWidths blockWidth depth l.succ, Nat.mod_lt _ hw_pos⟩
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ ↦
          mul_nonneg (outputSensitivity_nonneg hW l.succ i) (hW.1 l i j)) (Finset.mem_univ i₀))
        have hi₀ : (mkConvexBlockIcnn nIn blockWidth depth).interWeight l i₀ j = 1 := by
          simp [mkConvexBlockIcnn, i₀]
        rw [hi₀, mul_one]; exact ih i₀
    exact hpos 0

/-- Benchmark `10 × 7` convex-block ICNN for the 1D $M_1$ reduced moment closure (`nIn = 1`). -/
def m1OneDimArch : Optimization.Ficnn 1 1 (paperConvexBlockWidths 10 7) := mkConvexBlockIcnn 1 10 7
/-- Benchmark `10 × 7` convex-block ICNN for the 1D $M_1$ full-moment closure (`nIn = 2`). -/
def m1OneDimFullArch : Optimization.Ficnn 2 1 (paperConvexBlockWidths 10 7) :=
  mkConvexBlockIcnn 2 10 7
/-- Benchmark `15 × 7` convex-block ICNN for the 1D $M_2$ reduced moment closure (`nIn = 2`). -/
def m2OneDimArch : Optimization.Ficnn 2 1 (paperConvexBlockWidths 15 7) := mkConvexBlockIcnn 2 15 7
/-- Benchmark `15 × 7` convex-block ICNN for the 1D $M_2$ full-moment closure (`nIn = 3`). -/
def m2OneDimFullArch : Optimization.Ficnn 3 1 (paperConvexBlockWidths 15 7) :=
  mkConvexBlockIcnn 3 15 7
/-- Benchmark `18 × 8` convex-block ICNN for the 2D $M_1$ reduced moment closure (`nIn = 2`). -/
def m1TwoDimArch : Optimization.Ficnn 2 1 (paperConvexBlockWidths 18 8) := mkConvexBlockIcnn 2 18 8
/-- Benchmark `18 × 8` convex-block ICNN for the 2D $M_1$ full-moment closure (`nIn = 3`). -/
def m1TwoDimFullArch : Optimization.Ficnn 3 1 (paperConvexBlockWidths 18 8) :=
  mkConvexBlockIcnn 3 18 8

/-- `m1OneDimArch` satisfies `IsStrictlyConvexIcnn`. -/
theorem m1OneDimArch_isStrictlyConvex : IsStrictlyConvexIcnn m1OneDimArch :=
  isStrictlyConvexIcnn_mkConvexBlockIcnn 1 10 7 (by norm_num) (by norm_num) (by norm_num)
/-- `m1OneDimFullArch` satisfies `IsStrictlyConvexIcnn`. -/
theorem m1OneDimFullArch_isStrictlyConvex : IsStrictlyConvexIcnn m1OneDimFullArch :=
  isStrictlyConvexIcnn_mkConvexBlockIcnn 2 10 7 (by norm_num) (by norm_num) (by norm_num)
/-- `m2OneDimArch` satisfies `IsStrictlyConvexIcnn`. -/
theorem m2OneDimArch_isStrictlyConvex : IsStrictlyConvexIcnn m2OneDimArch :=
  isStrictlyConvexIcnn_mkConvexBlockIcnn 2 15 7 (by norm_num) (by norm_num) (by norm_num)
/-- `m2OneDimFullArch` satisfies `IsStrictlyConvexIcnn`. -/
theorem m2OneDimFullArch_isStrictlyConvex : IsStrictlyConvexIcnn m2OneDimFullArch :=
  isStrictlyConvexIcnn_mkConvexBlockIcnn 3 15 7 (by norm_num) (by norm_num) (by norm_num)
/-- `m1TwoDimArch` satisfies `IsStrictlyConvexIcnn`. -/
theorem m1TwoDimArch_isStrictlyConvex : IsStrictlyConvexIcnn m1TwoDimArch :=
  isStrictlyConvexIcnn_mkConvexBlockIcnn 2 18 8 (by norm_num) (by norm_num) (by norm_num)
/-- `m1TwoDimFullArch` satisfies `IsStrictlyConvexIcnn`. -/
theorem m1TwoDimFullArch_isStrictlyConvex : IsStrictlyConvexIcnn m1TwoDimFullArch :=
  isStrictlyConvexIcnn_mkConvexBlockIcnn 3 18 8 (by norm_num) (by norm_num) (by norm_num)

/-- Global strict convexity, `C^∞` smoothness, and positive-definite Hessians for the
$M_1$ 1D (`10 × 7`), $M_2$ 1D (`15 × 7`), and $M_1$ 2D (`18 × 8`) reduced-moment benchmark
architectures. -/
theorem benchmark_architectures_strictConvex_smooth_posDef :
    (StrictConvexOn ℝ Set.univ (icnnEval m1OneDimArch) ∧
      ContDiff ℝ (⊤ : ℕ∞) (icnnEval m1OneDimArch) ∧
      ∀ u, (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 1) ℝ)
        (icnnEval m1OneDimArch) u).PosDef) ∧
    (StrictConvexOn ℝ Set.univ (icnnEval m2OneDimArch) ∧
      ContDiff ℝ (⊤ : ℕ∞) (icnnEval m2OneDimArch) ∧
      ∀ u, (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 2) ℝ)
        (icnnEval m2OneDimArch) u).PosDef) ∧
    (StrictConvexOn ℝ Set.univ (icnnEval m1TwoDimArch) ∧
      ContDiff ℝ (⊤ : ℕ∞) (icnnEval m1TwoDimArch) ∧
      ∀ u, (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 2) ℝ)
        (icnnEval m1TwoDimArch) u).PosDef) :=
  ⟨⟨strictConvexOn_icnnEval m1OneDimArch_isStrictlyConvex, contDiff_icnnEval m1OneDimArch,
      posDef_hessianMatrix_icnnEval m1OneDimArch_isStrictlyConvex⟩,
   ⟨strictConvexOn_icnnEval m2OneDimArch_isStrictlyConvex, contDiff_icnnEval m2OneDimArch,
      posDef_hessianMatrix_icnnEval m2OneDimArch_isStrictlyConvex⟩,
   ⟨strictConvexOn_icnnEval m1TwoDimArch_isStrictlyConvex, contDiff_icnnEval m1TwoDimArch,
      posDef_hessianMatrix_icnnEval m1TwoDimArch_isStrictlyConvex⟩⟩

/-- Global strict convexity, `C^∞` smoothness, and positive-definite Hessians for the full-moment
($n_{\mathrm{in}} = 2, 3, 3$) variants of the benchmark convex-block architectures. -/
theorem benchmark_full_architectures_strictConvex_smooth_posDef :
    (StrictConvexOn ℝ Set.univ (icnnEval m1OneDimFullArch) ∧
      ContDiff ℝ (⊤ : ℕ∞) (icnnEval m1OneDimFullArch) ∧
      ∀ u, (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 2) ℝ)
        (icnnEval m1OneDimFullArch) u).PosDef) ∧
    (StrictConvexOn ℝ Set.univ (icnnEval m2OneDimFullArch) ∧
      ContDiff ℝ (⊤ : ℕ∞) (icnnEval m2OneDimFullArch) ∧
      ∀ u, (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 3) ℝ)
        (icnnEval m2OneDimFullArch) u).PosDef) ∧
    (StrictConvexOn ℝ Set.univ (icnnEval m1TwoDimFullArch) ∧
      ContDiff ℝ (⊤ : ℕ∞) (icnnEval m1TwoDimFullArch) ∧
      ∀ u, (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 3) ℝ)
        (icnnEval m1TwoDimFullArch) u).PosDef) :=
  ⟨⟨strictConvexOn_icnnEval m1OneDimFullArch_isStrictlyConvex, contDiff_icnnEval m1OneDimFullArch,
      posDef_hessianMatrix_icnnEval m1OneDimFullArch_isStrictlyConvex⟩,
   ⟨strictConvexOn_icnnEval m2OneDimFullArch_isStrictlyConvex, contDiff_icnnEval m2OneDimFullArch,
      posDef_hessianMatrix_icnnEval m2OneDimFullArch_isStrictlyConvex⟩,
   ⟨strictConvexOn_icnnEval m1TwoDimFullArch_isStrictlyConvex, contDiff_icnnEval m1TwoDimFullArch,
      posDef_hessianMatrix_icnnEval m1TwoDimFullArch_isStrictlyConvex⟩⟩

end BenchmarkArchitectures
end Papers.arxiv_2106_09445
end
end
