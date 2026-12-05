module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyao Sun, Wei Xu, Le Liang, Ning Wang,
   Geoffery Ye Li, Xiaohu You, "A Lightweight Deep Network for Efficient CSI Feedback in Massive
   MIMO Systems", arXiv:2105.10283 (v1), https://arxiv.org/abs/2105.10283. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2105_10283.SystemModel
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# ENet Autoencoder Architecture, Parameter Reduction, and Loss Objectives

This module formalizes the ENet encoder-decoder architecture (`Fig. 2`, `Section III.B`) using
concrete 2D convolutional, batch-normalization, Leaky ReLU (`Eq. (7)`), reshape, fully-connected
(`NeuralNetwork.AffineLayer`), 2D transposed-convolutional, and logistic sigmoid (`Real.sigmoid`)
layers, together with dual-part complex deployment (`Eqs. (3)–(4)`), parameter-count reductions
(`Section III.B`, `Table I`), the empirical MSE training loss (`Eq. (8)`), and the normalized MSE
evaluation metric (`Eq. (9)`) using the canonical Frobenius norm (`Matrix.Norms.Frobenius`).

## Main declarations

- `Papers.arxiv_2105_10283.leakyRelu`: piecewise linear Leaky ReLU activation (`Eq. (7)`),
  with continuity (`leakyRelu_continuous`) and strict monotonicity (`leakyRelu_strictMono`).
- `Papers.arxiv_2105_10283.Conv2dLayer`, `Deconv2dLayer`, `BatchNorm2d`: concrete 2D CNN
  building blocks with exact parameter counts and continuity of forward evaluation.
- `Papers.arxiv_2105_10283.ENetNetwork`: full ENet autoencoder (`Fig. 2`), single-part-trained
  encoder/decoder (`encode`, `decode`), dual-part deployment (`encodeParts`, `decodeParts`,
  `complexEncode`, `complexDecode`), `[0, 1]` sigmoid range (`decode_entry_mem_Icc`), and
  continuity (`continuous_encode`, `continuous_decode`).
- `Papers.arxiv_2105_10283.stackedFcParams`, `singlePartFcParams`, `enetEncoderFcParams`,
  `ENetNetwork.coreParamCount`, `ENetNetwork.totalParamCount`: exact layer parameter counts
  (`Section III.B`, `Table I`) and parameter-reduction bounds.
- `Papers.arxiv_2105_10283.empiricalMseLoss`, `nmse`: MSE training loss (`Eq. (8)`) and
  normalized MSE evaluation metric (`Eq. (9)`).

## Source correspondence

- `ENet_2021.05.21.tex` (`arXiv:2105.10283v1`), Section II
  (`Eqs. (3)–(4)`), Section III.B (`Eqs. (7)–(8)`, `Fig. 2`), and Section IV (`Eq. (9)`,
  `Table I`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10283

open scoped BigOperators Matrix.Norms.Frobenius

/-- Leaky Rectified Linear Unit activation function (`Eq. (7)`): `x` for `x ≥ 0` and `0.3 x` for
`x < 0`. -/
noncomputable def leakyRelu (x : ℝ) : ℝ :=
  if 0 ≤ x then x else (3 / 10 : ℝ) * x

/-- Definitional formula for `leakyRelu`. -/
lemma leakyRelu_def (x : ℝ) :
    leakyRelu x = if 0 ≤ x then x else (3 / 10 : ℝ) * x := by
  unfold leakyRelu
  rfl

/-- Evaluation of `leakyRelu` on nonnegative inputs. -/
@[simp]
lemma leakyRelu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : leakyRelu x = x := by
  rw [leakyRelu_def, ite_eq_left_iff]
  intro h
  exact False.elim (h hx)

/-- Evaluation of `leakyRelu` on negative inputs. -/
@[simp]
lemma leakyRelu_of_neg {x : ℝ} (hx : x < 0) : leakyRelu x = (3 / 10 : ℝ) * x := by
  rw [leakyRelu_def, ite_eq_right_iff]
  intro h
  exact False.elim ((not_le.mpr hx) h)

/-- `leakyRelu 0 = 0`. -/
lemma leakyRelu_zero : leakyRelu 0 = 0 :=
  leakyRelu_of_nonneg le_rfl

/-- `leakyRelu` is continuous on `ℝ`. -/
theorem leakyRelu_continuous : Continuous leakyRelu := by
  have h_eq : leakyRelu = fun x : ℝ => max x ((3 / 10 : ℝ) * x) := by
    ext x
    by_cases hx : 0 ≤ x
    · rw [leakyRelu_of_nonneg hx, max_eq_left (by linarith)]
    · rw [leakyRelu_of_neg (not_le.mp hx), max_eq_right (by linarith)]
  rw [h_eq]
  exact continuous_id.max (continuous_const.mul continuous_id)

/-- `leakyRelu` is strictly increasing on `ℝ`. -/
theorem leakyRelu_strictMono : StrictMono leakyRelu := by
  intro x y hxy
  by_cases hx : 0 ≤ x
  · rw [leakyRelu_of_nonneg hx, leakyRelu_of_nonneg (le_trans hx hxy.le)]
    exact hxy
  · push Not at hx
    rw [leakyRelu_of_neg hx]
    by_cases hy : 0 ≤ y
    · rw [leakyRelu_of_nonneg hy]
      linarith
    · push Not at hy
      rw [leakyRelu_of_neg hy]
      linarith

/-- Logistic sigmoid range `[0, 1]` via Mathlib's `Real.sigmoid` (`Section III.B`). -/
theorem sigmoid_mem_Icc (x : ℝ) : Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩

/-- Strict interior range `(0, 1)` of `Real.sigmoid`. -/
theorem sigmoid_mem_Ioo (x : ℝ) : Real.sigmoid x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩

/-- Apply a scalar activation entrywise to a 3D feature map `Fin c → Fin h → Fin w → ℝ`. -/
def applyTensorAct {c h w : ℕ} (a : ℝ → ℝ) (x : Fin c → Fin h → Fin w → ℝ) :
    Fin c → Fin h → Fin w → ℝ :=
  fun ch r col => a (x ch r col)

/-- Continuity of entrywise tensor activation for continuous `a`. -/
theorem continuous_applyTensorAct {c h w : ℕ} {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (applyTensorAct (c := c) (h := h) (w := w) a) := by
  refine continuous_pi fun ch => continuous_pi fun r => continuous_pi fun col => ?_
  exact ha.comp (((continuous_apply col).comp ((continuous_apply r).comp (continuous_apply ch))))

/-- 2D convolutional layer with `c_out` output channels, `c_in` input channels, and kernel size
`k_h × k_w` (`Section III.B`, `Fig. 2`). -/
@[ext]
structure Conv2dLayer (c_out c_in k_h k_w : ℕ) where
  /-- Convolution kernel weights indexed by `(c_out, c_in, k_h, k_w)`. -/
  kernel : Fin c_out → Fin c_in → Fin k_h → Fin k_w → ℝ
  /-- Output channel bias vector. -/
  bias : Fin c_out → ℝ

/-- Parameter count `c_out * c_in * k_h * k_w + c_out` of a `Conv2dLayer` (`Section IV`). -/
def Conv2dLayer.paramCount {c_out c_in k_h k_w : ℕ} (_L : Conv2dLayer c_out c_in k_h k_w) : ℕ :=
  c_out * c_in * k_h * k_w + c_out

/-- Definitional formula for `Conv2dLayer.paramCount`. -/
lemma Conv2dLayer.paramCount_def {c_out c_in k_h k_w : ℕ} (L : Conv2dLayer c_out c_in k_h k_w) :
    L.paramCount = c_out * c_in * k_h * k_w + c_out := by
  unfold Conv2dLayer.paramCount
  rfl

/-- Zero-padded 2D convolution evaluation with stride `(stride_h, stride_w)` and padding
`(pad_h, pad_w)`. -/
def Conv2dLayer.eval {c_out c_in k_h k_w : ℕ} (L : Conv2dLayer c_out c_in k_h k_w)
    (stride_h stride_w pad_h pad_w : ℕ) {h_in w_in h_out w_out : ℕ}
    (x : Fin c_in → Fin h_in → Fin w_in → ℝ) : Fin c_out → Fin h_out → Fin w_out → ℝ :=
  fun co r col =>
    L.bias co +
      ∑ ci : Fin c_in, ∑ kr : Fin k_h, ∑ kc : Fin k_w,
        let ir : ℤ := ((r.val * stride_h + kr.val : ℕ) : ℤ) - (pad_h : ℤ)
        let ic : ℤ := ((col.val * stride_w + kc.val : ℕ) : ℤ) - (pad_w : ℤ)
        if h_idx : 0 ≤ ir ∧ ir < h_in ∧ 0 ≤ ic ∧ ic < w_in then
          L.kernel co ci kr kc * x ci ⟨ir.toNat, by omega⟩ ⟨ic.toNat, by omega⟩
        else 0

private lemma continuous_finset_sum {α ι M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) (f : ι → α → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using continuous_const
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `Conv2dLayer.eval` with respect to the input feature tensor. -/
theorem Conv2dLayer.continuous_eval {c_out c_in k_h k_w : ℕ} (L : Conv2dLayer c_out c_in k_h k_w)
    (stride_h stride_w pad_h pad_w h_in w_in h_out w_out : ℕ) :
    Continuous
      (L.eval stride_h stride_w pad_h pad_w (h_in := h_in) (w_in := w_in)
        (h_out := h_out) (w_out := w_out)) := by
  refine continuous_pi fun co => continuous_pi fun r => continuous_pi fun col => ?_
  refine continuous_const.add (continuous_finset_sum _ _ fun ci _ =>
    continuous_finset_sum _ _ fun kr _ => continuous_finset_sum _ _ fun kc _ => ?_)
  dsimp only
  split_ifs with h_idx
  · have h1 : Continuous fun x : Fin c_in → Fin h_in → Fin w_in → ℝ => x ci :=
      continuous_apply ci
    have h2 : Continuous fun x : Fin c_in → Fin h_in → Fin w_in → ℝ =>
        x ci ⟨(((r.val * stride_h + kr.val : ℕ) : ℤ) - (pad_h : ℤ)).toNat, by omega⟩ :=
      (continuous_apply _).comp h1
    have h3 : Continuous fun x : Fin c_in → Fin h_in → Fin w_in → ℝ =>
        x ci ⟨(((r.val * stride_h + kr.val : ℕ) : ℤ) - (pad_h : ℤ)).toNat, by omega⟩
          ⟨(((col.val * stride_w + kc.val : ℕ) : ℤ) - (pad_w : ℤ)).toNat, by omega⟩ :=
      (continuous_apply _).comp h2
    exact continuous_const.mul h3
  · exact continuous_const

/-- 2D transposed convolutional (deconvolutional) layer with `c_out` output channels, `c_in`
input channels, and kernel size `k_h × k_w` (`Section III.B`, `Fig. 2`). -/
@[ext]
structure Deconv2dLayer (c_out c_in k_h k_w : ℕ) where
  /-- Deconvolution kernel weights indexed by `(c_out, c_in, k_h, k_w)`. -/
  kernel : Fin c_out → Fin c_in → Fin k_h → Fin k_w → ℝ
  /-- Output channel bias vector. -/
  bias : Fin c_out → ℝ

/-- Parameter count `c_out * c_in * k_h * k_w + c_out` of a `Deconv2dLayer` (`Section IV`). -/
def Deconv2dLayer.paramCount {c_out c_in k_h k_w : ℕ}
    (_L : Deconv2dLayer c_out c_in k_h k_w) : ℕ :=
  c_out * c_in * k_h * k_w + c_out

/-- Definitional formula for `Deconv2dLayer.paramCount`. -/
lemma Deconv2dLayer.paramCount_def {c_out c_in k_h k_w : ℕ}
    (L : Deconv2dLayer c_out c_in k_h k_w) :
    L.paramCount = c_out * c_in * k_h * k_w + c_out := by
  unfold Deconv2dLayer.paramCount
  rfl

/-- 2D transposed convolution evaluation with stride `(stride_h, stride_w)` and padding
`(pad_h, pad_w)`. -/
def Deconv2dLayer.eval {c_out c_in k_h k_w : ℕ} (L : Deconv2dLayer c_out c_in k_h k_w)
    (stride_h stride_w pad_h pad_w : ℕ) {h_in w_in h_out w_out : ℕ}
    (x : Fin c_in → Fin h_in → Fin w_in → ℝ) : Fin c_out → Fin h_out → Fin w_out → ℝ :=
  fun co r col =>
    L.bias co +
      ∑ ci : Fin c_in, ∑ ir : Fin h_in, ∑ ic : Fin w_in, ∑ kr : Fin k_h, ∑ kc : Fin k_w,
        if ((ir.val * stride_h + kr.val : ℕ) : ℤ) - (pad_h : ℤ) = (r.val : ℤ) ∧
            ((ic.val * stride_w + kc.val : ℕ) : ℤ) - (pad_w : ℤ) = (col.val : ℤ) then
          L.kernel co ci kr kc * x ci ir ic
        else 0

/-- Continuity of `Deconv2dLayer.eval` with respect to the input feature tensor. -/
theorem Deconv2dLayer.continuous_eval {c_out c_in k_h k_w : ℕ}
    (L : Deconv2dLayer c_out c_in k_h k_w)
    (stride_h stride_w pad_h pad_w h_in w_in h_out w_out : ℕ) :
    Continuous
      (L.eval stride_h stride_w pad_h pad_w (h_in := h_in) (w_in := w_in)
        (h_out := h_out) (w_out := w_out)) := by
  refine continuous_pi fun co => continuous_pi fun r => continuous_pi fun col => ?_
  refine continuous_const.add (continuous_finset_sum _ _ fun ci _ =>
    continuous_finset_sum _ _ fun ir _ => continuous_finset_sum _ _ fun ic _ =>
    continuous_finset_sum _ _ fun kr _ => continuous_finset_sum _ _ fun kc _ => ?_)
  split_ifs
  · have h1 : Continuous fun x : Fin c_in → Fin h_in → Fin w_in → ℝ => x ci :=
      continuous_apply ci
    have h2 : Continuous fun x : Fin c_in → Fin h_in → Fin w_in → ℝ => x ci ir :=
      (continuous_apply ir).comp h1
    have h3 : Continuous fun x : Fin c_in → Fin h_in → Fin w_in → ℝ => x ci ir ic :=
      (continuous_apply ic).comp h2
    exact continuous_const.mul h3
  · exact continuous_const

/-- Channel-wise 2D batch normalization layer (`Section III.B`, `Fig. 2`) with positive variance
stabilizer `eps > 0` guarding the denominator `√(var c + eps)`. -/
@[ext]
structure BatchNorm2d (c : ℕ) where
  /-- Channel-wise scale parameters `γ`. -/
  gamma : Fin c → ℝ
  /-- Channel-wise shift parameters `β`. -/
  beta : Fin c → ℝ
  /-- Running channel means `μ`. -/
  mean : Fin c → ℝ
  /-- Nonnegative running channel variances `σ²`. -/
  var : Fin c → ℝ
  /-- Variance floor `ε > 0`. -/
  eps : ℝ
  /-- Proof that `0 < eps`, ensuring nonzero standard deviation denominator. -/
  eps_pos : 0 < eps
  /-- Proof that `0 ≤ var ch` for every channel. -/
  nonneg_var : ∀ ch : Fin c, 0 ≤ var ch

/-- Total number of stored batch-normalization parameters (`4 * c`: scale, shift, running mean,
and running variance). -/
def BatchNorm2d.totalParamCount {c : ℕ} (_bn : BatchNorm2d c) : ℕ :=
  4 * c

/-- Channel-wise inference evaluation of `BatchNorm2d`. -/
noncomputable def BatchNorm2d.eval {c h w : ℕ} (bn : BatchNorm2d c)
    (x : Fin c → Fin h → Fin w → ℝ) : Fin c → Fin h → Fin w → ℝ :=
  fun ch r col =>
    bn.gamma ch * ((x ch r col - bn.mean ch) / Real.sqrt (bn.var ch + bn.eps)) + bn.beta ch

/-- Continuity of `BatchNorm2d.eval` with respect to the input feature tensor. -/
theorem BatchNorm2d.continuous_eval {c h w : ℕ} (bn : BatchNorm2d c) :
    Continuous (bn.eval (h := h) (w := w)) := by
  refine continuous_pi fun ch => continuous_pi fun r => continuous_pi fun col => ?_
  unfold BatchNorm2d.eval
  have h1 : Continuous fun x : Fin c → Fin h → Fin w → ℝ => x ch := continuous_apply ch
  have h2 : Continuous fun x : Fin c → Fin h → Fin w → ℝ => x ch r :=
    (continuous_apply r).comp h1
  have h_entry : Continuous fun x : Fin c → Fin h → Fin w → ℝ => x ch r col :=
    (continuous_apply col).comp h2
  exact (continuous_const.mul ((h_entry.sub continuous_const).div_const _)).add continuous_const

/-- Reshape a single-channel `1 × h × w` feature map into a vector of length `h * w` (`Fig. 2`). -/
def flattenChannelOne {h w : ℕ} (x : Fin 1 → Fin h → Fin w → ℝ) : Fin (h * w) → ℝ :=
  fun k => let p := finProdFinEquiv.symm k; x 0 p.1 p.2

/-- Reshape a vector of length `h * w` into a single-channel `1 × h × w` feature map (`Fig. 2`). -/
def unflattenChannelOne {h w : ℕ} (v : Fin (h * w) → ℝ) : Fin 1 → Fin h → Fin w → ℝ :=
  fun _ r col => v (finProdFinEquiv (r, col))

/-- Continuity of `flattenChannelOne`. -/
theorem continuous_flattenChannelOne {h w : ℕ} :
    Continuous (flattenChannelOne (h := h) (w := w)) := by
  refine continuous_pi fun k => ?_
  exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_apply 0))

/-- Continuity of `unflattenChannelOne`. -/
theorem continuous_unflattenChannelOne {h w : ℕ} :
    Continuous (unflattenChannelOne (h := h) (w := w)) := by
  refine continuous_pi fun _ => continuous_pi fun r => continuous_pi fun col => ?_
  exact continuous_apply (finProdFinEquiv (r, col))

/-- Embed an `N_cc × N_t` real CSI matrix as a `1 × N_cc × N_t` input tensor. -/
def matrixToTensor {N_cc N_t : ℕ} (H : Matrix (Fin N_cc) (Fin N_t) ℝ) :
    Fin 1 → Fin N_cc → Fin N_t → ℝ :=
  fun _ r col => H r col

/-- Extract an `N_cc × N_t` real matrix from a `1 × N_cc × N_t` output tensor. -/
def tensorToMatrix {N_cc N_t : ℕ} (x : Fin 1 → Fin N_cc → Fin N_t → ℝ) :
    Matrix (Fin N_cc) (Fin N_t) ℝ :=
  Matrix.of fun r col => x 0 r col

/-- Continuity of `matrixToTensor`. -/
theorem continuous_matrixToTensor {N_cc N_t : ℕ} :
    Continuous (matrixToTensor (N_cc := N_cc) (N_t := N_t)) := by
  refine continuous_pi fun _ => continuous_pi fun r => continuous_pi fun col => ?_
  exact (continuous_apply col).comp (continuous_apply r)

/-- Continuity of `tensorToMatrix`. -/
theorem continuous_tensorToMatrix {N_cc N_t : ℕ} :
    Continuous (tensorToMatrix (N_cc := N_cc) (N_t := N_t)) := by
  refine continuous_pi fun r => continuous_pi fun col => ?_
  exact (continuous_apply col).comp ((continuous_apply r).comp (continuous_apply 0))

/-- Complete concrete ENet autoencoder architecture (`Fig. 2`, `Section III.B`) with kernel count
`f`, codeword dimension `M`, delay window `N_cc`, and angular dimension `N_t = 2 * N_t_half`,
reusing `NeuralNetwork.AffineLayer` for the encoder and decoder fully-connected layers. -/
structure ENetNetwork (N_cc N_t_half f M : ℕ) where
  /-- Encoder Layer 1: `Conv f × 1 × 3 × 5`, stride `(1, 2)`. -/
  encConv1 : Conv2dLayer f 1 3 5
  /-- Encoder Layer 1 batch normalization. -/
  encBn1 : BatchNorm2d f
  /-- Encoder Layer 2: `Conv f × f × 3 × 3`, stride `(1, 1)`. -/
  encConv2 : Conv2dLayer f f 3 3
  /-- Encoder Layer 2 batch normalization. -/
  encBn2 : BatchNorm2d f
  /-- Encoder Layer 3: `Conv f × f × 3 × 3`, stride `(1, 1)`. -/
  encConv3 : Conv2dLayer f f 3 3
  /-- Encoder Layer 3 batch normalization. -/
  encBn3 : BatchNorm2d f
  /-- Encoder Layer 4: `Conv 1 × f × 3 × 3`, stride `(1, 1)`. -/
  encConv4 : Conv2dLayer 1 f 3 3
  /-- Encoder Layer 4 batch normalization. -/
  encBn4 : BatchNorm2d 1
  /-- Encoder fully-connected bottleneck layer `ℝ^{N_cc * N_t_half} → ℝ^M`. -/
  encFc : NeuralNetwork.AffineLayer (N_cc * N_t_half) M
  /-- Decoder fully-connected expansion layer `ℝ^M → ℝ^{N_cc * N_t_half}`. -/
  decFc : NeuralNetwork.AffineLayer M (N_cc * N_t_half)
  /-- Decoder Layer 1: `Decon f × 1 × 3 × 3`, stride `(1, 1)`. -/
  decDeconv1 : Deconv2dLayer f 1 3 3
  /-- Decoder Layer 1 batch normalization. -/
  decBn1 : BatchNorm2d f
  /-- Decoder Layer 2: `Decon f × f × 3 × 3`, stride `(1, 1)`. -/
  decDeconv2 : Deconv2dLayer f f 3 3
  /-- Decoder Layer 2 batch normalization. -/
  decBn2 : BatchNorm2d f
  /-- Decoder Layer 3: `Decon f × f × 3 × 3`, stride `(1, 1)`. -/
  decDeconv3 : Deconv2dLayer f f 3 3
  /-- Decoder Layer 3 batch normalization. -/
  decBn3 : BatchNorm2d f
  /-- Decoder Layer 4: `Decon 1 × f × 3 × 5`, stride `(1, 2)` followed by `Real.sigmoid`. -/
  decDeconv4 : Deconv2dLayer 1 f 3 5

/-- Encoder forward pass `f_EN : ℝ^{N_cc × (2 * N_t_half)} → ℝ^M` (`Fig. 2`, `Eq. (3)`), using
standard symmetric same-shape zero padding `(1, 2)` on the initial `3 × 5` stride-`(1, 2)`
convolution and `(1, 1)` on the subsequent `3 × 3` stride-`(1, 1)` convolutions. -/
noncomputable def ENetNetwork.encode {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M)
    (H : Matrix (Fin N_cc) (Fin (2 * N_t_half)) ℝ) : Fin M → ℝ :=
  let x0 : Fin 1 → Fin N_cc → Fin (2 * N_t_half) → ℝ := matrixToTensor H
  let x1 : Fin f → Fin N_cc → Fin N_t_half → ℝ :=
    applyTensorAct leakyRelu (net.encBn1.eval (net.encConv1.eval 1 2 1 2 x0))
  let x2 : Fin f → Fin N_cc → Fin N_t_half → ℝ :=
    applyTensorAct leakyRelu (net.encBn2.eval (net.encConv2.eval 1 1 1 1 x1))
  let x3 : Fin f → Fin N_cc → Fin N_t_half → ℝ :=
    applyTensorAct leakyRelu (net.encBn3.eval (net.encConv3.eval 1 1 1 1 x2))
  let x4 : Fin 1 → Fin N_cc → Fin N_t_half → ℝ :=
    applyTensorAct leakyRelu (net.encBn4.eval (net.encConv4.eval 1 1 1 1 x3))
  net.encFc.eval (flattenChannelOne x4)

/-- Pre-sigmoid decoder forward pass `ℝ^M → ℝ^{N_cc × (2 * N_t_half)}`. -/
noncomputable def ENetNetwork.preSigmoidDecode {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M) (s : Fin M → ℝ) :
    Matrix (Fin N_cc) (Fin (2 * N_t_half)) ℝ :=
  let z0 : Fin 1 → Fin N_cc → Fin N_t_half → ℝ :=
    unflattenChannelOne (h := N_cc) (w := N_t_half) (net.decFc.eval s)
  let z1 : Fin f → Fin N_cc → Fin N_t_half → ℝ :=
    applyTensorAct leakyRelu (net.decBn1.eval (net.decDeconv1.eval 1 1 1 1 z0))
  let z2 : Fin f → Fin N_cc → Fin N_t_half → ℝ :=
    applyTensorAct leakyRelu (net.decBn2.eval (net.decDeconv2.eval 1 1 1 1 z1))
  let z3 : Fin f → Fin N_cc → Fin N_t_half → ℝ :=
    applyTensorAct leakyRelu (net.decBn3.eval (net.decDeconv3.eval 1 1 1 1 z2))
  tensorToMatrix (net.decDeconv4.eval 1 2 1 2 z3)

/-- Decoder forward pass `f_DE : ℝ^M → ℝ^{N_cc × (2 * N_t_half)}` applying `Real.sigmoid`
entrywise to the final deconvolutional layer (`Fig. 2`, `Eq. (4)`, `Section III.B`). -/
noncomputable def ENetNetwork.decode {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M) (s : Fin M → ℝ) :
    Matrix (Fin N_cc) (Fin (2 * N_t_half)) ℝ :=
  Matrix.of fun i j => Real.sigmoid (net.preSigmoidDecode s i j)

/-- Pointwise evaluation of `ENetNetwork.decode`. -/
@[simp]
lemma ENetNetwork.decode_apply {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M) (s : Fin M → ℝ)
    (i : Fin N_cc) (j : Fin (2 * N_t_half)) :
    net.decode s i j = Real.sigmoid (net.preSigmoidDecode s i j) := by
  unfold ENetNetwork.decode
  rfl

/-- Every reconstructed entry produced by `ENetNetwork.decode` lies strictly inside `(0, 1)`. -/
theorem ENetNetwork.decode_entry_mem_Ioo {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M) (s : Fin M → ℝ)
    (i : Fin N_cc) (j : Fin (2 * N_t_half)) :
    net.decode s i j ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [net.decode_apply]
  exact sigmoid_mem_Ioo _

/-- Every reconstructed entry produced by `ENetNetwork.decode` lies in `[0, 1]`
(`Section III.B`). -/
theorem ENetNetwork.decode_entry_mem_Icc {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M) (s : Fin M → ℝ)
    (i : Fin N_cc) (j : Fin (2 * N_t_half)) :
    net.decode s i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [net.decode_apply]
  exact sigmoid_mem_Icc _

/-- Continuity of the full ENet encoder `ENetNetwork.encode`. -/
theorem ENetNetwork.continuous_encode {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M) : Continuous net.encode := by
  unfold ENetNetwork.encode
  refine net.encFc.continuous_eval.comp (continuous_flattenChannelOne.comp ?_)
  refine (continuous_applyTensorAct leakyRelu_continuous).comp
    (net.encBn4.continuous_eval.comp
      ((net.encConv4.continuous_eval 1 1 1 1 N_cc N_t_half N_cc N_t_half).comp ?_))
  refine (continuous_applyTensorAct leakyRelu_continuous).comp
    (net.encBn3.continuous_eval.comp
      ((net.encConv3.continuous_eval 1 1 1 1 N_cc N_t_half N_cc N_t_half).comp ?_))
  refine (continuous_applyTensorAct leakyRelu_continuous).comp
    (net.encBn2.continuous_eval.comp
      ((net.encConv2.continuous_eval 1 1 1 1 N_cc N_t_half N_cc N_t_half).comp ?_))
  exact (continuous_applyTensorAct leakyRelu_continuous).comp
    (net.encBn1.continuous_eval.comp
      ((net.encConv1.continuous_eval 1 2 1 2 N_cc (2 * N_t_half) N_cc N_t_half).comp
        continuous_matrixToTensor))

/-- Continuity of the pre-sigmoid ENet decoder `ENetNetwork.preSigmoidDecode`. -/
theorem ENetNetwork.continuous_preSigmoidDecode {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M) : Continuous net.preSigmoidDecode := by
  unfold ENetNetwork.preSigmoidDecode
  refine continuous_tensorToMatrix.comp
    ((net.decDeconv4.continuous_eval 1 2 1 2 N_cc N_t_half N_cc (2 * N_t_half)).comp ?_)
  refine (continuous_applyTensorAct leakyRelu_continuous).comp
    (net.decBn3.continuous_eval.comp
      ((net.decDeconv3.continuous_eval 1 1 1 1 N_cc N_t_half N_cc N_t_half).comp ?_))
  refine (continuous_applyTensorAct leakyRelu_continuous).comp
    (net.decBn2.continuous_eval.comp
      ((net.decDeconv2.continuous_eval 1 1 1 1 N_cc N_t_half N_cc N_t_half).comp ?_))
  refine (continuous_applyTensorAct leakyRelu_continuous).comp
    (net.decBn1.continuous_eval.comp
      ((net.decDeconv1.continuous_eval 1 1 1 1 N_cc N_t_half N_cc N_t_half).comp ?_))
  exact continuous_unflattenChannelOne.comp net.decFc.continuous_eval

/-- Continuity of the full ENet decoder `ENetNetwork.decode`. -/
theorem ENetNetwork.continuous_decode {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M) : Continuous net.decode := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [ENetNetwork.decode_apply]
  have h_entry :
      Continuous fun A : Matrix (Fin N_cc) (Fin (2 * N_t_half)) ℝ => A i j :=
    (continuous_apply j).comp (continuous_apply i)
  exact continuous_sigmoid.comp (h_entry.comp net.continuous_preSigmoidDecode)

/-- Dual-part encoder deployment `(s_R, s_I) = (f_EN(H_R), f_EN(H_I))` (`Eq. (3)`). -/
noncomputable def ENetNetwork.encodeParts {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M)
    (H_R H_I : Matrix (Fin N_cc) (Fin (2 * N_t_half)) ℝ) : (Fin M → ℝ) × (Fin M → ℝ) :=
  (net.encode H_R, net.encode H_I)

/-- Dual-part decoder deployment `(\hat{H}_R, \hat{H}_I) = (f_DE(s_R), f_DE(s_I))` (`Eq. (4)`). -/
noncomputable def ENetNetwork.decodeParts {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M)
    (s_R s_I : Fin M → ℝ) :
    Matrix (Fin N_cc) (Fin (2 * N_t_half)) ℝ × Matrix (Fin N_cc) (Fin (2 * N_t_half)) ℝ :=
  (net.decode s_R, net.decode s_I)

/-- Online complex-CSI encoding `(f_EN(H_R), f_EN(H_I))` (`Fig. 2`, top). -/
noncomputable def ENetNetwork.complexEncode {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M)
    (H_s : Matrix (Fin N_cc) (Fin (2 * N_t_half)) ℂ) : (Fin M → ℝ) × (Fin M → ℝ) :=
  net.encodeParts (csiRealPart H_s) (csiImagPart H_s)

/-- Online complex-CSI decoding reassembling `\hat{H}_s = \hat{H}_R + i \hat{H}_I`
(`Fig. 2`, top). -/
noncomputable def ENetNetwork.complexDecode {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M) (s_R s_I : Fin M → ℝ) :
    Matrix (Fin N_cc) (Fin (2 * N_t_half)) ℂ :=
  let p := net.decodeParts s_R s_I
  Matrix.of fun i j => (p.1 i j : ℂ) + (p.2 i j : ℂ) * Complex.I

/-- Symmetry of one-part training and two-part deployment: swapping `H_R` and `H_I` swaps the
encoded codewords `(s_R, s_I)` and the reconstructed matrices `(\hat{H}_R, \hat{H}_I)`. -/
theorem ENetNetwork.swap_parts_equivariance {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M)
    (H_R H_I : Matrix (Fin N_cc) (Fin (2 * N_t_half)) ℝ) :
    let code := net.encodeParts H_I H_R
    net.decodeParts code.1 code.2 =
      ((net.decodeParts (net.encodeParts H_R H_I).1 (net.encodeParts H_R H_I).2).2,
       (net.decodeParts (net.encodeParts H_R H_I).1 (net.encodeParts H_R H_I).2).1) := by
  unfold ENetNetwork.encodeParts ENetNetwork.decodeParts
  rfl

/-- Total parameters across the convolutional, deconvolutional, and fully-connected layers of an
`ENetNetwork` (`Section IV`, `Table I`). -/
def ENetNetwork.coreParamCount {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M) : ℕ :=
  net.encConv1.paramCount + net.encConv2.paramCount + net.encConv3.paramCount +
    net.encConv4.paramCount + net.encFc.paramCount + net.decFc.paramCount +
    net.decDeconv1.paramCount + net.decDeconv2.paramCount + net.decDeconv3.paramCount +
    net.decDeconv4.paramCount

/-- Total parameters of an `ENetNetwork` including all 7 `BatchNorm2d` layers. -/
def ENetNetwork.totalParamCount {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M) : ℕ :=
  net.coreParamCount +
    net.encBn1.totalParamCount + net.encBn2.totalParamCount + net.encBn3.totalParamCount +
    net.encBn4.totalParamCount + net.decBn1.totalParamCount + net.decBn2.totalParamCount +
    net.decBn3.totalParamCount

/-- Exact polynomial parameter count of any `ENetNetwork N_cc N_t_half f M`. -/
theorem ENetNetwork.coreParamCount_eq {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M) :
    net.coreParamCount =
      36 * f ^ 2 + 54 * f + 2 * (N_cc * N_t_half) * M + N_cc * N_t_half + M + 2 := by
  unfold ENetNetwork.coreParamCount Conv2dLayer.paramCount Deconv2dLayer.paramCount
  rw [NeuralNetwork.AffineLayer.paramCount_eq, NeuralNetwork.AffineLayer.paramCount_eq]
  ring

/-- Exact polynomial parameter count including batch-normalization parameters. -/
theorem ENetNetwork.totalParamCount_eq {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M) :
    net.totalParamCount =
      36 * f ^ 2 + 78 * f + 2 * (N_cc * N_t_half) * M + N_cc * N_t_half + M + 6 := by
  unfold ENetNetwork.totalParamCount BatchNorm2d.totalParamCount
  rw [net.coreParamCount_eq]
  ring

/-- Closed-form core parameter count `36 f^2 + 54 f + 514 + 1025 M` for the paper's benchmark
dimensions `N_cc = 32`, `N_t = 32` (`N_t_half = 16`, `N = 1024`). -/
theorem ENetNetwork.coreParamCount_benchmark_eq {f M : ℕ}
    (net : ENetNetwork 32 16 f M) :
    net.coreParamCount = 36 * f ^ 2 + 54 * f + 514 + 1025 * M := by
  rw [net.coreParamCount_eq]
  ring

/-- Closed-form total parameter count (including batch normalization)
`36 f^2 + 78 f + 518 + 1025 M` for the paper's benchmark dimensions `N_cc = 32`, `N_t = 32`
(`N_t_half = 16`, `N = 1024`). -/
theorem ENetNetwork.totalParamCount_benchmark_eq {f M : ℕ}
    (net : ENetNetwork 32 16 f M) :
    net.totalParamCount = 36 * f ^ 2 + 78 * f + 518 + 1025 * M := by
  rw [net.totalParamCount_eq]
  ring

private noncomputable def unitBatchNorm (c : ℕ) : BatchNorm2d c where
  gamma := fun _ => 1
  beta := fun _ => 0
  mean := fun _ => 0
  var := fun _ => 1
  eps := 1 / 100000
  eps_pos := by norm_num
  nonneg_var := fun _ => by norm_num

/-- Concrete non-degenerate `ENetNetwork` instance witnessing inhabitation at arbitrary
dimensions `(N_cc, N_t_half, f, M)`. -/
noncomputable def sampleEnetNetwork (N_cc N_t_half f M : ℕ) : ENetNetwork N_cc N_t_half f M where
  encConv1 := { kernel := fun _ _ _ _ => 1, bias := fun _ => 0 }
  encBn1 := unitBatchNorm f
  encConv2 := { kernel := fun _ _ _ _ => 1, bias := fun _ => 0 }
  encBn2 := unitBatchNorm f
  encConv3 := { kernel := fun _ _ _ _ => 1, bias := fun _ => 0 }
  encBn3 := unitBatchNorm f
  encConv4 := { kernel := fun _ _ _ _ => 1, bias := fun _ => 0 }
  encBn4 := unitBatchNorm 1
  encFc := { weight := Matrix.of fun _ _ => 1, bias := fun _ => 0 }
  decFc := { weight := Matrix.of fun _ _ => 1, bias := fun _ => 0 }
  decDeconv1 := { kernel := fun _ _ _ _ => 1, bias := fun _ => 0 }
  decBn1 := unitBatchNorm f
  decDeconv2 := { kernel := fun _ _ _ _ => 1, bias := fun _ => 0 }
  decBn2 := unitBatchNorm f
  decDeconv3 := { kernel := fun _ _ _ _ => 1, bias := fun _ => 0 }
  decBn3 := unitBatchNorm f
  decDeconv4 := { kernel := fun _ _ _ _ => 1, bias := fun _ => 0 }

/-- Exact core (conv + deconv + FC) parameter counts for the eight `(f, M)` configurations
reported in `Table I` (`N_cc = 32`, `N_t = 32`, `N = 1024`, `γ ∈ {1/4, 1/16, 1/32, 1/64}`). -/
theorem enetCoreParams_table1 :
    (sampleEnetNetwork 32 16 16 256).coreParamCount = 272994 ∧
    (sampleEnetNetwork 32 16 16 64).coreParamCount = 76194 ∧
    (sampleEnetNetwork 32 16 16 32).coreParamCount = 43394 ∧
    (sampleEnetNetwork 32 16 16 16).coreParamCount = 26994 ∧
    (sampleEnetNetwork 32 16 32 256).coreParamCount = 301506 ∧
    (sampleEnetNetwork 32 16 32 64).coreParamCount = 104706 ∧
    (sampleEnetNetwork 32 16 32 32).coreParamCount = 71906 ∧
    (sampleEnetNetwork 32 16 32 16).coreParamCount = 55506 := by
  simp only [ENetNetwork.coreParamCount_benchmark_eq]
  norm_num

/-- Exact total parameter counts (including batch normalization) for all eight `(f, M)`
configurations in `Table I`, matching every rounded `0.01M` entry in `Table I`
(`0.27M, 0.08M, 0.04M, 0.03M` for `f = 16` and `0.30M, 0.11M, 0.07M, 0.06M` for `f = 32`). -/
theorem enetTotalParams_table1 :
    (sampleEnetNetwork 32 16 16 256).totalParamCount = 273382 ∧
    (sampleEnetNetwork 32 16 16 64).totalParamCount = 76582 ∧
    (sampleEnetNetwork 32 16 16 32).totalParamCount = 43782 ∧
    (sampleEnetNetwork 32 16 16 16).totalParamCount = 27382 ∧
    (sampleEnetNetwork 32 16 32 256).totalParamCount = 302278 ∧
    (sampleEnetNetwork 32 16 32 64).totalParamCount = 105478 ∧
    (sampleEnetNetwork 32 16 32 32).totalParamCount = 72678 ∧
    (sampleEnetNetwork 32 16 32 16).totalParamCount = 56278 := by
  simp only [ENetNetwork.totalParamCount_benchmark_eq]
  norm_num

/-- All eight `totalParamCount` values round to `Table I`'s reported two-decimal-place `× 10^6`
entries within `0.005M` (`5000` parameters). -/
theorem enetTotalParams_table1_rounded :
    |(sampleEnetNetwork 32 16 16 256).totalParamCount / (10 ^ 6 : ℝ) - 0.27| ≤ 0.005 ∧
    |(sampleEnetNetwork 32 16 16 64).totalParamCount / (10 ^ 6 : ℝ) - 0.08| ≤ 0.005 ∧
    |(sampleEnetNetwork 32 16 16 32).totalParamCount / (10 ^ 6 : ℝ) - 0.04| ≤ 0.005 ∧
    |(sampleEnetNetwork 32 16 16 16).totalParamCount / (10 ^ 6 : ℝ) - 0.03| ≤ 0.005 ∧
    |(sampleEnetNetwork 32 16 32 256).totalParamCount / (10 ^ 6 : ℝ) - 0.30| ≤ 0.005 ∧
    |(sampleEnetNetwork 32 16 32 64).totalParamCount / (10 ^ 6 : ℝ) - 0.11| ≤ 0.005 ∧
    |(sampleEnetNetwork 32 16 32 32).totalParamCount / (10 ^ 6 : ℝ) - 0.07| ≤ 0.005 ∧
    |(sampleEnetNetwork 32 16 32 16).totalParamCount / (10 ^ 6 : ℝ) - 0.06| ≤ 0.005 := by
  rcases enetTotalParams_table1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  norm_num

/-- Fully-connected layer parameter count `f_in * f_out + f_out` (`Section III.B`). -/
def fcLayerParams (f_in f_out : ℕ) : ℕ :=
  f_in * f_out + f_out

/-- Fully-connected layer parameter count `(2N) * (2M) + 2M` for stacked real+imaginary CSI
(`Section III.B`, where `M = γ N`). -/
def stackedFcParams (N M : ℕ) : ℕ :=
  fcLayerParams (2 * N) (2 * M)

/-- Fully-connected layer parameter count `N * M + M` for single-part CSI without angular-domain
stride-2 compression (`Section III.B`). -/
def singlePartFcParams (N M : ℕ) : ℕ :=
  fcLayerParams N M

/-- Encoder fully-connected layer parameter count `(N / 2) * M + M` in ENet after stride-2
angular compression (`Section III.B`), matching `(net : ENetNetwork N_cc N_t_half f M).encFc`. -/
def enetEncoderFcParams (N M : ℕ) : ℕ :=
  fcLayerParams (N / 2) M

/-- When `N = 2 * (N_cc * N_t_half)`, `net.encFc.paramCount` equals `enetEncoderFcParams N M`. -/
theorem ENetNetwork.encFc_paramCount_eq {N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M) :
    net.encFc.paramCount = enetEncoderFcParams (2 * (N_cc * N_t_half)) M := by
  rw [NeuralNetwork.AffineLayer.paramCount_eq]
  unfold enetEncoderFcParams fcLayerParams
  simp only [Nat.mul_div_right _ (by norm_num : 0 < 2)]
  ring

/-- Single-part training saves at least half of the stacked fully-connected layer parameters:
`2 * singlePartFcParams N M ≤ stackedFcParams N M`. -/
theorem two_mul_singlePartFcParams_le_stacked (N M : ℕ) :
    2 * singlePartFcParams N M ≤ stackedFcParams N M := by
  dsimp [singlePartFcParams, stackedFcParams, fcLayerParams]
  nlinarith

/-- Stride-2 angular compression reduces the encoder fully-connected layer parameters from
`N * M + M` to `(N / 2) * M + M`. -/
theorem enetEncoderFcParams_le_singlePart (N M : ℕ) :
    enetEncoderFcParams N M ≤ singlePartFcParams N M := by
  dsimp [enetEncoderFcParams, singlePartFcParams, fcLayerParams]
  have hhalf : N / 2 ≤ N := Nat.div_le_self N 2
  nlinarith

/-- Combined parameter reduction of ENet's encoder fully-connected layer compared to stacked
real+imaginary feedback (`Section III.B`): `4 * enetEncoderFcParams N M ≤ stackedFcParams N M`
whenever `1 ≤ N`. -/
theorem four_mul_enetEncoderFcParams_le_stacked {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    4 * enetEncoderFcParams N M ≤ stackedFcParams N M := by
  dsimp [enetEncoderFcParams, stackedFcParams, fcLayerParams]
  have h2 : 4 * (N / 2) ≤ 2 * N := by omega
  nlinarith

/-- Real Frobenius norm squared expressed as entrywise sum of squares. -/
theorem frobenius_norm_sq_real {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma frobenius_norm_sq_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = 0 ↔ A = 0 := by
  simp

/-- Empirical mean-squared error (MSE) training loss `L` over `T` real-part CSI samples
(`Eq. (8)`), expressed using the canonical Frobenius norm `Matrix.Norms.Frobenius`. -/
noncomputable def empiricalMseLoss {T N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M)
    (samples : Fin T → Matrix (Fin N_cc) (Fin (2 * N_t_half)) ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ i : Fin T, ‖net.decode (net.encode (samples i)) - samples i‖ ^ 2

/-- Nonnegativity `0 ≤ L` of the empirical MSE training loss. -/
theorem empiricalMseLoss_nonneg {T N_cc N_t_half f M : ℕ}
    (net : ENetNetwork N_cc N_t_half f M)
    (samples : Fin T → Matrix (Fin N_cc) (Fin (2 * N_t_half)) ℝ) :
    0 ≤ empiricalMseLoss net samples := by
  unfold empiricalMseLoss
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- For a nonempty training set (`0 < T`), `L = 0` if and only if every training sample is
reconstructed identically. -/
theorem empiricalMseLoss_eq_zero_iff {T N_cc N_t_half f M : ℕ} (hT : 0 < T)
    (net : ENetNetwork N_cc N_t_half f M)
    (samples : Fin T → Matrix (Fin N_cc) (Fin (2 * N_t_half)) ℝ) :
    empiricalMseLoss net samples = 0 ↔
      ∀ i : Fin T, net.decode (net.encode (samples i)) = samples i := by
  unfold empiricalMseLoss
  have hT_pos : (0 : ℝ) < 1 / (T : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hT)
  rw [mul_eq_zero, or_iff_right hT_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp_rw [frobenius_norm_sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩

/-- Normalized mean-squared error `NMSE = 𝔼[ ‖\hat{H} - H‖_2^2 / ‖H‖_2^2 ]` (`Eq. (9)`),
expressed using the canonical Frobenius norm `Matrix.Norms.Frobenius`. -/
noncomputable def nmse {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {N_cc N_t : ℕ} (H H_hat : Ω → Matrix (Fin N_cc) (Fin N_t) ℝ) : ℝ :=
  ∫ ω, ‖H_hat ω - H ω‖ ^ 2 / ‖H ω‖ ^ 2 ∂μ

/-- Nonnegativity `0 ≤ NMSE` of the normalized mean-squared error. -/
theorem nmse_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {N_cc N_t : ℕ} (H H_hat : Ω → Matrix (Fin N_cc) (Fin N_t) ℝ) :
    0 ≤ nmse μ H H_hat := by
  unfold nmse
  exact MeasureTheory.integral_nonneg fun ω => div_nonneg (sq_nonneg _) (sq_nonneg _)

end Papers.arxiv_2105_10283
