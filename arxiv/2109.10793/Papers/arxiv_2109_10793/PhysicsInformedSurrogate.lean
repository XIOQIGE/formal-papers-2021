module

/- Source paper attribution (adapted work):
   Adapted from: Jonas Nicodemus, Jonas Kneifl, Jörg Fehr, and Benjamin Unger,
   "Physics-informed Neural Networks-based Model Predictive Control for Multi-link
   Manipulators", arXiv:2109.10793 (v1), https://arxiv.org/abs/2109.10793.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.Optimization.Control.StateRollout
public import Papers.arxiv_2109_10793.ManipulatorDynamics
public import Papers.arxiv_2109_10793.SamplingAndEuler

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.ODE.Gronwall

/-!
# Physics-Informed Neural Network Surrogate Flow, Training Losses, and Self-Loop Prediction

This module formalizes the physics-informed neural network (PINN) surrogate flow parameterization,
automatic-differentiation time derivative and DAE residual, combined training loss, Grönwall flow
approximation bounds, open-loop self-loop rollout error accumulation, and joint-angle tracking MAE
from Sections 3.2–3.3 and 4.1–4.3 of Jonas Nicodemus, Jonas Kneifl, Jörg Fehr, and Benjamin Unger,
*Physics-informed Neural Networks-based Model Predictive Control for Multi-link Manipulators*
(`arXiv:2109.10793v1`).

## Main declarations

- **Euclidean weight parameterization & smooth `Real.tanh` PINN surrogate flow**:
  `Papers.arxiv_2109_10793.affineLayerOfWeights`,
  `Papers.arxiv_2109_10793.affineLayerOfWeights_surjective`,
  `Papers.arxiv_2109_10793.affineLayerOfWeights_zero`,
  `Papers.arxiv_2109_10793.contDiff_eval_affineLayerOfWeights`,
  `Papers.arxiv_2109_10793.chainOfWeights`, `Papers.arxiv_2109_10793.dims_chainOfWeights`,
  `Papers.arxiv_2109_10793.length_chainOfWeights`,
  `Papers.arxiv_2109_10793.paramCount_chainOfWeights`,
  `Papers.arxiv_2109_10793.chainOfWeights_surjective`,
  `Papers.arxiv_2109_10793.realize_chainOfWeights_zero`,
  `Papers.arxiv_2109_10793.contDiff_realize_chainOfWeights_tanh`,
  `Papers.arxiv_2109_10793.packPinnInput`, `Papers.arxiv_2109_10793.tanhPinnFlow`,
  `Papers.arxiv_2109_10793.tanhPinnFlow_zero_weights`,
  `Papers.arxiv_2109_10793.contDiff_tanhPinnFlow`, `Papers.arxiv_2109_10793.mlpChainTemplate`,
  `Papers.arxiv_2109_10793.section4PinnTemplate`,
  `Papers.arxiv_2109_10793.length_section4PinnTemplate`,
  `Papers.arxiv_2109_10793.dims_section4PinnTemplate`,
  `Papers.arxiv_2109_10793.hasPosDims_section4PinnTemplate`,
  `Papers.arxiv_2109_10793.paramCount_section4PinnTemplate`.
- **PINN time derivative, physics residual, losses, and Grönwall flow bound**:
  `Papers.arxiv_2109_10793.surrogateTimeDeriv`,
  `Papers.arxiv_2109_10793.hasDerivAt_of_differentiableAt_surrogate`,
  `Papers.arxiv_2109_10793.hasDerivAt_tanhPinnFlow`,
  `Papers.arxiv_2109_10793.contDiff_surrogateTimeDeriv_tanhPinnFlow`,
  `Papers.arxiv_2109_10793.pinnResidual`, `Papers.arxiv_2109_10793.pinnResidual_eq_zero_iff`,
  `Papers.arxiv_2109_10793.pinnDataLossVal`, `Papers.arxiv_2109_10793.pinnPhysLossVal`,
  `Papers.arxiv_2109_10793.pinnCombinedLoss`, `Papers.arxiv_2109_10793.pinnDataLossVal_eq_sum`,
  `Papers.arxiv_2109_10793.pinnPhysLossVal_eq_physicsLoss`,
  `Papers.arxiv_2109_10793.pinnCombinedLoss_eq_zero_iff`,
  `Papers.arxiv_2109_10793.isMinOn_pinnCombinedLoss_of_eq_zero`,
  `Papers.arxiv_2109_10793.sum_sq_norm_sqrt_smul_pinnResidual_div_eq`,
  `Papers.arxiv_2109_10793.elapsedFlow_dataTarget_of_time_zero`,
  `Papers.arxiv_2109_10793.pinnDataLossVal_elapsedFlow_of_time_zero`,
  `Papers.arxiv_2109_10793.contDiff_pinnCombinedLoss_tanhPinnFlow`,
  `Papers.arxiv_2109_10793.contDiff_pinnCombinedLoss_powerCubeManipulator`,
  `Papers.arxiv_2109_10793.norm_surrogate_sub_flowOfLipschitz_le`,
  `Papers.arxiv_2109_10793.norm_tanhPinnFlow_sub_flowOfLipschitz_le`,
  `Papers.arxiv_2109_10793.eq_elapsedFlow_of_zero_pinnResidual`,
  `Papers.arxiv_2109_10793.eq_elapsedFlow_of_zero_pinnResidual_of_locallyLipschitz`,
  `Papers.arxiv_2109_10793.tanhPinnFlow_section4_zero_eq_elapsedFlow_powerCubeManipulator`.
- **Self-loop prediction, error accumulation, and joint-angle MAE**:
  `Papers.arxiv_2109_10793.selfLoopRollout`, `Papers.arxiv_2109_10793.selfLoopRollout_zero`,
  `Papers.arxiv_2109_10793.selfLoopRollout_succ`,
  `Papers.arxiv_2109_10793.norm_selfLoopRollout_sub_le`,
  `Papers.arxiv_2109_10793.norm_selfLoopRollout_sub_le_of_one`,
  `Papers.arxiv_2109_10793.norm_selfLoopRollout_sub_le_of_ne_one`,
  `Papers.arxiv_2109_10793.exists_selfLoop_error_accumulation_sharp`,
  `Papers.arxiv_2109_10793.jointAngleMAE`, `Papers.arxiv_2109_10793.jointAngleMAE_nonneg`,
  `Papers.arxiv_2109_10793.jointAngleMAE_eq_zero_iff`.

## Source correspondence

Corresponds to `NicKFU21.tex` (`arXiv:2109.10793v1`):

- Section 3.2 (*Physics-Informed Neural Networks*, lines 308–346): flat Euclidean weight vector
  $\boldsymbol{\omega} \in \mathbb{R}^p$ (`affineLayerOfWeights`, `chainOfWeights`,
  `packPinnInput`, `tanhPinnFlow`), time partial derivative (`surrogateTimeDeriv`), DAE residual
  $\widehat{\boldsymbol{F}}$ (`pinnResidual`), mean-squared data, physics, and combined losses
  (`pinnDataLossVal`, `pinnPhysLossVal`, `pinnCombinedLoss`), implicit residual scaling
  (`sum_sq_norm_sqrt_smul_pinnResidual_div_eq`), and Grönwall flow approximation bound
  (`norm_surrogate_sub_flowOfLipschitz_le`, `eq_elapsedFlow_of_zero_pinnResidual`).
- Section 3.3 (*PINN-based MPC*, line 370) and Section 4.2
  (*PINN in self-loop prediction*, lines 400–418): iterative self-loop rollout
  (`selfLoopRollout`), discrete Grönwall error accumulation (`norm_selfLoopRollout_sub_le`,
  `norm_selfLoopRollout_sub_le_of_one`, `norm_selfLoopRollout_sub_le_of_ne_one`), and 20-step
  sharpness witness (`exists_selfLoop_error_accumulation_sharp`).
- Section 4.1 (*Network topology and training*, lines 382–394): 4-layer
  width-64 $\tanh$ MLP topology (`mlpChainTemplate`, `section4PinnTemplate`,
  `paramCount_section4PinnTemplate`), ODE-free $t = 0$ initial-value data targets
  (`elapsedFlow_dataTarget_of_time_zero`), and $C^\infty$ smoothness of the combined loss in the
  weights (`contDiff_pinnCombinedLoss_tanhPinnFlow`).
- Section 4.3 (*PINN in closed-loop*, line 466): joint-angle mean absolute
  error (`jointAngleMAE`).

## Formalization Notes

None.
-/

public section

open Filter Function Set PaperLib
open scoped NNReal Topology

namespace Papers.arxiv_2109_10793

/-! ### Section 1: Euclidean Weight Parameterization and Smooth `Real.tanh` Surrogate Flow -/

section WeightParameterization

/-- Constructs a `NeuralNetwork.AffineLayer m n` from a flat parameter vector
`θ : Fin (n * (m + 1)) → ℝ`, indexing weights at `(i, j.castSucc)` and biases at
`(i, Fin.last m)` via `finProdFinEquiv`. -/
@[expose] def affineLayerOfWeights {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ) :
    NeuralNetwork.AffineLayer m n where
  weight := Matrix.of fun i j ↦ θ (finProdFinEquiv (i, j.castSucc))
  bias i := θ (finProdFinEquiv (i, Fin.last m))

/-- Definitional unfolding of `affineLayerOfWeights`. -/
theorem affineLayerOfWeights_def {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ) :
    affineLayerOfWeights θ =
      ⟨Matrix.of fun i j ↦ θ (finProdFinEquiv (i, j.castSucc)),
        fun i ↦ θ (finProdFinEquiv (i, Fin.last m))⟩ := rfl

@[simp, grind =]
theorem weight_affineLayerOfWeights {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ)
    (i : Fin n) (j : Fin m) :
    (affineLayerOfWeights θ).weight i j = θ (finProdFinEquiv (i, j.castSucc)) := rfl

@[simp, grind =]
theorem bias_affineLayerOfWeights {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ) (i : Fin n) :
    (affineLayerOfWeights θ).bias i = θ (finProdFinEquiv (i, Fin.last m)) := rfl

/-- Every `NeuralNetwork.AffineLayer m n` arises from a flat Euclidean weight vector
`θ : Fin (n * (m + 1)) → ℝ`. -/
theorem affineLayerOfWeights_surjective {m n : ℕ} :
    Function.Surjective (affineLayerOfWeights (m := m) (n := n)) := by
  intro L
  refine ⟨fun k ↦ let p := finProdFinEquiv.symm k; Fin.lastCases (L.bias p.1) (L.weight p.1) p.2,
    ?_⟩
  ext i j
  · rw [weight_affineLayerOfWeights]; dsimp only
    rw [Equiv.symm_apply_apply, Fin.lastCases_castSucc]
  · rw [bias_affineLayerOfWeights]; dsimp only
    rw [Equiv.symm_apply_apply, Fin.lastCases_last]

/-- Evaluating the zero-weight affine layer yields `0` on every input vector. -/
@[simp, grind =]
theorem affineLayerOfWeights_zero {m n : ℕ} (x : Fin m → ℝ) :
    (affineLayerOfWeights (m := m) (n := n) 0).eval x = 0 := by
  ext i; simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]

/-- Joint `C^∞` smoothness of `(θ, x) ↦ (affineLayerOfWeights θ).eval x` in both layer parameters
and inputs. -/
theorem contDiff_eval_affineLayerOfWeights {m n : ℕ} :
    ContDiff ℝ ⊤
      (fun p : (Fin (n * (m + 1)) → ℝ) × (Fin m → ℝ) ↦ (affineLayerOfWeights p.1).eval p.2) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hcoord :
      (fun p : (Fin (n * (m + 1)) → ℝ) × (Fin m → ℝ) ↦ (affineLayerOfWeights p.1).eval p.2 i) =
      fun p ↦ (∑ j : Fin m, p.1 (finProdFinEquiv (i, j.castSucc)) * p.2 j) +
        p.1 (finProdFinEquiv (i, Fin.last m)) := by
    funext p; simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  rw [hcoord]
  refine (ContDiff.sum fun j _ ↦ ?_).add ?_
  · exact ((contDiff_apply ℝ (fun _ : Fin (n * (m + 1)) ↦ ℝ)
      (finProdFinEquiv (i, j.castSucc))).comp contDiff_fst).mul
      ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j).comp contDiff_snd)
  · exact (contDiff_apply ℝ (fun _ : Fin (n * (m + 1)) ↦ ℝ)
      (finProdFinEquiv (i, Fin.last m))).comp contDiff_fst

/-- Parameterizes all networks sharing the layer architecture `c₀ : NeuralNetwork.ANNChain m n`
by a flat Euclidean weight vector `ω ∈ EuclideanSpace ℝ (Fin c₀.paramCount)`. -/
@[expose] def chainOfWeights :
    {m n : ℕ} → (c₀ : NeuralNetwork.ANNChain m n) →
      EuclideanSpace ℝ (Fin c₀.paramCount) → NeuralNetwork.ANNChain m n
  | _, _, .single _, ω => .single (affineLayerOfWeights ω.ofLp)
  | _, _, .cons (k := k) _ tail, ω =>
      let θ : Fin (k * (_ + 1)) → ℝ := fun i ↦ ω.ofLp (finSumFinEquiv (Sum.inl i))
      let ωTail : EuclideanSpace ℝ (Fin tail.paramCount) :=
        WithLp.toLp 2 (fun j ↦ ω.ofLp (finSumFinEquiv (Sum.inr j)))
      .cons (affineLayerOfWeights θ) (chainOfWeights tail ωTail)

/-- Evaluation of `chainOfWeights` on a single-layer template. -/
theorem chainOfWeights_single {m n : ℕ} (L₀ : NeuralNetwork.AffineLayer m n)
    (ω : EuclideanSpace ℝ (Fin (NeuralNetwork.ANNChain.single L₀).paramCount)) :
    chainOfWeights (.single L₀) ω = .single (affineLayerOfWeights ω.ofLp) := rfl

/-- Evaluation of `chainOfWeights` on a `cons` chain template. -/
theorem chainOfWeights_cons {m k n : ℕ} (head₀ : NeuralNetwork.AffineLayer m k)
    (tail₀ : NeuralNetwork.ANNChain k n)
    (ω : EuclideanSpace ℝ (Fin (NeuralNetwork.ANNChain.cons head₀ tail₀).paramCount)) :
    chainOfWeights (.cons head₀ tail₀) ω =
      .cons (affineLayerOfWeights (fun i ↦ ω.ofLp (finSumFinEquiv (Sum.inl i))))
        (chainOfWeights tail₀
          (WithLp.toLp 2 (fun j ↦ ω.ofLp (finSumFinEquiv (Sum.inr j))))) := rfl

/-- `chainOfWeights c₀ ω` preserves the layer dimension list `c₀.dims`. -/
@[simp, grind =]
theorem dims_chainOfWeights :
    {m n : ℕ} → (c₀ : NeuralNetwork.ANNChain m n) →
      (ω : EuclideanSpace ℝ (Fin c₀.paramCount)) → (chainOfWeights c₀ ω).dims = c₀.dims
  | _, _, .single L₀, ω => by
      rw [chainOfWeights_single, NeuralNetwork.ANNChain.dims_single,
        NeuralNetwork.ANNChain.dims_single]
  | _, _, .cons head₀ tail₀, ω => by
      rw [chainOfWeights_cons, NeuralNetwork.ANNChain.dims_cons,
        NeuralNetwork.ANNChain.dims_cons, dims_chainOfWeights tail₀]

/-- `chainOfWeights c₀ ω` preserves the layer count `c₀.length`. -/
@[simp, grind =]
theorem length_chainOfWeights :
    {m n : ℕ} → (c₀ : NeuralNetwork.ANNChain m n) →
      (ω : EuclideanSpace ℝ (Fin c₀.paramCount)) → (chainOfWeights c₀ ω).length = c₀.length
  | _, _, .single L₀, ω => by
      rw [chainOfWeights_single, NeuralNetwork.ANNChain.length_single,
        NeuralNetwork.ANNChain.length_single]
  | _, _, .cons head₀ tail₀, ω => by
      rw [chainOfWeights_cons, NeuralNetwork.ANNChain.length_cons,
        NeuralNetwork.ANNChain.length_cons, length_chainOfWeights tail₀]

/-- `chainOfWeights c₀ ω` preserves the scalar parameter count `c₀.paramCount`. -/
@[simp, grind =]
theorem paramCount_chainOfWeights :
    {m n : ℕ} → (c₀ : NeuralNetwork.ANNChain m n) →
      (ω : EuclideanSpace ℝ (Fin c₀.paramCount)) →
        (chainOfWeights c₀ ω).paramCount = c₀.paramCount
  | _, _, .single L₀, ω => by
      rw [chainOfWeights_single, NeuralNetwork.ANNChain.paramCount_single,
        NeuralNetwork.ANNChain.paramCount_single]
  | _, _, .cons head₀ tail₀, ω => by
      rw [chainOfWeights_cons, NeuralNetwork.ANNChain.paramCount_cons]
      rw [paramCount_chainOfWeights tail₀]; rfl

/-- `chainOfWeights c₀ ω` preserves strict positivity of layer dimensions `HasPosDims`. -/
@[simp, grind =]
theorem hasPosDims_chainOfWeights :
    {m n : ℕ} → (c₀ : NeuralNetwork.ANNChain m n) →
      (ω : EuclideanSpace ℝ (Fin c₀.paramCount)) →
        (chainOfWeights c₀ ω).HasPosDims ↔ c₀.HasPosDims
  | _, _, .single L₀, ω => by
      rw [chainOfWeights_single, NeuralNetwork.ANNChain.hasPosDims_single,
        NeuralNetwork.ANNChain.hasPosDims_single]
  | _, _, .cons head₀ tail₀, ω => by
      rw [chainOfWeights_cons, NeuralNetwork.ANNChain.hasPosDims_cons,
        NeuralNetwork.ANNChain.hasPosDims_cons, hasPosDims_chainOfWeights tail₀]

/-- Every `NeuralNetwork.ANNChain m n` with the same layer dimensions `c.dims = c₀.dims` is
realized by `chainOfWeights c₀ ω` for some Euclidean weight vector `ω`. -/
theorem chainOfWeights_surjective :
    {m n : ℕ} → (c₀ c : NeuralNetwork.ANNChain m n) → c.dims = c₀.dims →
      ∃ ω : EuclideanSpace ℝ (Fin c₀.paramCount), chainOfWeights c₀ ω = c
  | m, n, .single L₀, .single L, _ => by
      obtain ⟨θ, rfl⟩ := affineLayerOfWeights_surjective L
      exact ⟨WithLp.toLp 2 θ, by rw [chainOfWeights_single]⟩
  | m, n, .single L₀, .cons head tail, hdims => by
      exfalso
      have hlen := congrArg List.length hdims
      rw [NeuralNetwork.ANNChain.dims_single, NeuralNetwork.ANNChain.dims_cons,
        List.length_cons, tail.length_dims] at hlen
      simp only [List.length_cons, List.length_nil] at hlen
      have hpos := tail.one_le_length; omega
  | m, n, .cons head₀ tail₀, .single L, hdims => by
      exfalso
      have hlen := congrArg List.length hdims
      simp only [NeuralNetwork.ANNChain.dims_single, NeuralNetwork.ANNChain.dims_cons,
        List.length_cons, List.length_nil] at hlen
      rw [tail₀.length_dims] at hlen
      have hpos := tail₀.one_le_length; omega
  | m, n, .cons (k := k₀) head₀ tail₀, .cons (k := k) head tail, hdims => by
      rw [NeuralNetwork.ANNChain.dims_cons, NeuralNetwork.ANNChain.dims_cons] at hdims
      have htail_dims : tail.dims = tail₀.dims := (List.cons.inj hdims).2
      have hk : k = k₀ := by
        have h1 : tail.dims.head tail.dims_ne_nil = k := tail.head_dims
        have h2 : tail₀.dims.head tail₀.dims_ne_nil = k₀ := tail₀.head_dims
        exact (by simpa [htail_dims, h2] using h1 : k₀ = k).symm
      subst hk
      obtain ⟨θ, hθ⟩ := affineLayerOfWeights_surjective head
      obtain ⟨ωTail, hωTail⟩ := chainOfWeights_surjective tail₀ tail htail_dims
      let ω : EuclideanSpace ℝ (Fin (NeuralNetwork.ANNChain.cons head₀ tail₀).paramCount) :=
        WithLp.toLp 2 ((Sum.elim θ ωTail.ofLp) ∘ finSumFinEquiv.symm)
      refine ⟨ω, ?_⟩
      rw [chainOfWeights_cons]
      have hhead_eq :
          affineLayerOfWeights (fun i ↦ ω.ofLp (finSumFinEquiv (Sum.inl i))) = head := by
        convert hθ using 2; ext i
        change ((Sum.elim θ ωTail.ofLp) ∘ finSumFinEquiv.symm)
          (finSumFinEquiv (Sum.inl i)) = θ i
        rw [Function.comp_apply, finSumFinEquiv.symm_apply_apply, Sum.elim_inl]
      have htail_eq :
          (WithLp.toLp 2 (fun j ↦ ω.ofLp (finSumFinEquiv (Sum.inr j))) :
            EuclideanSpace ℝ (Fin tail₀.paramCount)) = ωTail := by
        ext j
        change ((Sum.elim θ ωTail.ofLp) ∘ finSumFinEquiv.symm)
          (finSumFinEquiv (Sum.inr j)) = ωTail.ofLp j
        rw [Function.comp_apply, finSumFinEquiv.symm_apply_apply, Sum.elim_inr]
      rw [hhead_eq, htail_eq, hωTail]

/-- Setting all weights `ω = 0` in `chainOfWeights c₀ 0` produces the identically zero realization
for any scalar activation `a : ℝ → ℝ`. -/
@[simp, grind =]
theorem realize_chainOfWeights_zero :
    {m n : ℕ} → (c₀ : NeuralNetwork.ANNChain m n) → (a : ℝ → ℝ) → (z : Fin m → ℝ) →
      (chainOfWeights c₀ 0).realize a z = 0
  | _, _, .single L₀, a, z => by
      rw [chainOfWeights_single, NeuralNetwork.ANNChain.realize_single]
      exact affineLayerOfWeights_zero z
  | _, _, .cons head₀ tail₀, a, z => by
      rw [chainOfWeights_cons, NeuralNetwork.ANNChain.realize_cons]
      exact realize_chainOfWeights_zero tail₀ a _

private lemma contDiff_euclid_coord {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : H → EuclideanSpace ℝ (Fin d)} (hg : ContDiff ℝ ⊤ g) (i : Fin d) :
    ContDiff ℝ ⊤ (fun x ↦ (g x).ofLp i) :=
  (contDiff_piLp_apply (p := 2) (i := i)).comp hg

/-- Joint `C^∞` smoothness of `(ω, z) ↦ (chainOfWeights c₀ ω).realize a z` for any `C^∞` scalar
activation `a : ℝ → ℝ`. -/
theorem contDiff_realize_chainOfWeights :
    {m n : ℕ} → (c₀ : NeuralNetwork.ANNChain m n) → {a : ℝ → ℝ} → ContDiff ℝ ⊤ a →
      ContDiff ℝ ⊤
        (fun p : EuclideanSpace ℝ (Fin c₀.paramCount) × (Fin m → ℝ) ↦
          (chainOfWeights c₀ p.1).realize a p.2)
  | m, n, .single L₀, a, _ => by
      have hfun :
          (fun p : EuclideanSpace ℝ (Fin (NeuralNetwork.ANNChain.single L₀).paramCount) ×
              (Fin m → ℝ) ↦ (chainOfWeights (.single L₀) p.1).realize a p.2) =
          fun p ↦ (affineLayerOfWeights p.1.ofLp).eval p.2 := by
        funext p; rw [chainOfWeights_single, NeuralNetwork.ANNChain.realize_single]
      rw [hfun]
      exact contDiff_eval_affineLayerOfWeights.comp
        (((PiLp.contDiff_ofLp (p := 2)).comp contDiff_fst).prodMk contDiff_snd)
  | m, n, .cons (k := k) head₀ tail₀, a, ha => by
      have hfun :
          (fun p : EuclideanSpace ℝ (Fin (NeuralNetwork.ANNChain.cons head₀ tail₀).paramCount) ×
              (Fin m → ℝ) ↦ (chainOfWeights (.cons head₀ tail₀) p.1).realize a p.2) =
          fun p ↦
            (chainOfWeights tail₀
              (WithLp.toLp 2 (fun j : Fin tail₀.paramCount ↦
                p.1.ofLp (finSumFinEquiv (Sum.inr j))))).realize a
              (NeuralNetwork.multidimAct a
                ((affineLayerOfWeights
                  (fun i : Fin (k * (m + 1)) ↦
                    p.1.ofLp (finSumFinEquiv (Sum.inl i)))).eval p.2)) := by
        funext p; rw [chainOfWeights_cons, NeuralNetwork.ANNChain.realize_cons]
      rw [hfun]
      have hTail :
          ContDiff ℝ ⊤
            (fun p : EuclideanSpace ℝ (Fin (NeuralNetwork.ANNChain.cons head₀ tail₀).paramCount) ×
                (Fin m → ℝ) ↦
              (WithLp.toLp 2 (fun j : Fin tail₀.paramCount ↦
                p.1.ofLp (finSumFinEquiv (Sum.inr j))) :
                EuclideanSpace ℝ (Fin tail₀.paramCount))) :=
        contDiff_piLp' 2 fun j ↦ contDiff_euclid_coord contDiff_fst (finSumFinEquiv (Sum.inr j))
      have hHead :
          ContDiff ℝ ⊤
            (fun p : EuclideanSpace ℝ (Fin (NeuralNetwork.ANNChain.cons head₀ tail₀).paramCount) ×
                (Fin m → ℝ) ↦
              (affineLayerOfWeights (fun i : Fin (k * (m + 1)) ↦
                p.1.ofLp (finSumFinEquiv (Sum.inl i)))).eval p.2) :=
        contDiff_eval_affineLayerOfWeights.comp ((contDiff_pi.mpr fun i ↦
          contDiff_euclid_coord contDiff_fst (finSumFinEquiv (Sum.inl i))).prodMk contDiff_snd)
      exact (contDiff_realize_chainOfWeights tail₀ ha).comp
        (hTail.prodMk ((NeuralNetwork.contDiff_multidimAct ha).comp hHead))

/-- Joint `C^∞` smoothness of `(ω, z) ↦ (chainOfWeights c₀ ω).realize Real.tanh z` with
hyperbolic tangent activation. -/
theorem contDiff_realize_chainOfWeights_tanh {m n : ℕ} (c₀ : NeuralNetwork.ANNChain m n) :
    ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin c₀.paramCount) × (Fin m → ℝ) ↦
        (chainOfWeights c₀ p.1).realize Real.tanh p.2) :=
  contDiff_realize_chainOfWeights c₀ NeuralNetwork.contDiff_tanh

/-- Packs time `t ∈ ℝ`, initial state `x₀ ∈ ℝ^n`, and zero-hold control `u ∈ ℝ^m` into a flat
input vector in `Fin (1 + n + m) → ℝ`. -/
@[expose] def packPinnInput {n m : ℕ} (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : Fin (1 + n + m) → ℝ :=
  Fin.append (Fin.append (fun _ : Fin 1 ↦ t) x₀.ofLp) u.ofLp

/-- Definitional expansion of `packPinnInput`. -/
theorem packPinnInput_def {n m : ℕ} (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    packPinnInput t x₀ u = Fin.append (Fin.append (fun _ : Fin 1 ↦ t) x₀.ofLp) u.ofLp := rfl

@[simp, grind =]
theorem packPinnInput_time {n m : ℕ} (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    packPinnInput t x₀ u (Fin.castAdd m (Fin.castAdd n 0)) = t := by
  rw [packPinnInput_def, Fin.append_left, Fin.append_left]

@[simp, grind =]
theorem packPinnInput_state {n m : ℕ} (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    packPinnInput t x₀ u (Fin.castAdd m (Fin.natAdd 1 j)) = x₀.ofLp j := by
  rw [packPinnInput_def, Fin.append_left, Fin.append_right]

@[simp, grind =]
theorem packPinnInput_control {n m : ℕ} (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    packPinnInput t x₀ u (Fin.natAdd (1 + n) k) = u.ofLp k := by
  rw [packPinnInput_def, Fin.append_right]

/-- Joint `C^∞` smoothness of `(t, x₀, u) ↦ packPinnInput t x₀ u`. -/
theorem contDiff_packPinnInput {n m : ℕ} :
    ContDiff ℝ ⊤
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        packPinnInput p.1 p.2.1 p.2.2) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  by_cases hi1 : i.1 < 1 + n
  · have hi_eq : i = Fin.castAdd m ⟨i.1, hi1⟩ := Fin.ext rfl
    by_cases hi0 : i.1 < 1
    · have hj_eq : (⟨i.1, hi1⟩ : Fin (1 + n)) = Fin.castAdd n ⟨i.1, hi0⟩ := Fin.ext rfl
      have hcoord :
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
            packPinnInput p.1 p.2.1 p.2.2 i) = fun p ↦ p.1 := by
        funext p; rw [packPinnInput_def, hi_eq, Fin.append_left, hj_eq, Fin.append_left]
      rw [hcoord]; exact contDiff_fst
    · have hj_eq : (⟨i.1, hi1⟩ : Fin (1 + n)) = Fin.natAdd 1 ⟨i.1 - 1, by omega⟩ :=
        Fin.ext (by dsimp [Fin.natAdd]; omega)
      have hcoord :
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
            packPinnInput p.1 p.2.1 p.2.2 i) = fun p ↦ p.2.1.ofLp ⟨i.1 - 1, by omega⟩ := by
        funext p
        conv_lhs => rw [packPinnInput_def, hi_eq, Fin.append_left, hj_eq, Fin.append_right]
      rw [hcoord]; exact contDiff_euclid_coord (contDiff_fst.comp contDiff_snd) _
  · have hi_eq : i = Fin.natAdd (1 + n) ⟨i.1 - (1 + n), by omega⟩ :=
      Fin.ext (by dsimp [Fin.natAdd]; omega)
    have hcoord :
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          packPinnInput p.1 p.2.1 p.2.2 i) = fun p ↦ p.2.2.ofLp ⟨i.1 - (1 + n), by omega⟩ := by
      funext p; conv_lhs => rw [packPinnInput_def, hi_eq, Fin.append_right]
    rw [hcoord]; exact contDiff_euclid_coord (contDiff_snd.comp contDiff_snd) _

/-- Concrete `Real.tanh`-activated PINN surrogate flow
`\widehat{φ}(t, x₀, u, ω) : ℝ^n` parameterized by `c₀ : NeuralNetwork.ANNChain (1 + n + m) n`
and flat weight vector `ω ∈ EuclideanSpace ℝ (Fin c₀.paramCount)`. -/
@[expose] noncomputable def tanhPinnFlow {n m : ℕ} (c₀ : NeuralNetwork.ANNChain (1 + n + m) n)
    (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ω : EuclideanSpace ℝ (Fin c₀.paramCount)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((chainOfWeights c₀ ω).realize Real.tanh (packPinnInput t x₀ u))

/-- Definitional expansion of `tanhPinnFlow`. -/
theorem tanhPinnFlow_def {n m : ℕ} (c₀ : NeuralNetwork.ANNChain (1 + n + m) n)
    (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ω : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    tanhPinnFlow c₀ t x₀ u ω =
      WithLp.toLp 2 ((chainOfWeights c₀ ω).realize Real.tanh (packPinnInput t x₀ u)) := rfl

/-- At zero weights `ω = 0`, `tanhPinnFlow` evaluates identically to `0`. -/
@[simp, grind =]
theorem tanhPinnFlow_zero_weights {n m : ℕ} (c₀ : NeuralNetwork.ANNChain (1 + n + m) n)
    (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    tanhPinnFlow c₀ t x₀ u 0 = 0 := by
  rw [tanhPinnFlow_def, realize_chainOfWeights_zero]; rfl

/-- Joint `C^∞` smoothness of `tanhPinnFlow c₀` in all four arguments `(t, x₀, u, ω)`. -/
theorem contDiff_tanhPinnFlow {n m : ℕ} (c₀ : NeuralNetwork.ANNChain (1 + n + m) n) :
    ContDiff ℝ ⊤
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
          EuclideanSpace ℝ (Fin c₀.paramCount) ↦
        tanhPinnFlow c₀ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hω :
      ContDiff ℝ ⊤
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
            EuclideanSpace ℝ (Fin c₀.paramCount) ↦ p.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hIn :
      ContDiff ℝ ⊤
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
            EuclideanSpace ℝ (Fin c₀.paramCount) ↦ packPinnInput p.1 p.2.1 p.2.2.1) :=
    contDiff_packPinnInput.comp
      (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))
  exact (PiLp.contDiff_toLp (p := 2)).comp
    ((contDiff_realize_chainOfWeights_tanh c₀).comp (hω.prodMk hIn))

/-! #### Concrete Section 4.1 4-Layer Width-64 MLP Template -/

/-- Uniform-width multilayer perceptron chain template with input dimension `dIn`, `k` hidden
layers of width `width`, and output dimension `dOut` (initialized at zero weights). -/
@[expose] def mlpChainTemplate (dIn width : ℕ) : ℕ → (dOut : ℕ) → NeuralNetwork.ANNChain dIn dOut
  | 0, _ => .single ⟨0, 0⟩
  | k + 1, dOut => .cons (k := width) ⟨0, 0⟩ (mlpChainTemplate width width k dOut)

@[simp, grind =]
theorem length_mlpChainTemplate (dIn width k dOut : ℕ) :
    (mlpChainTemplate dIn width k dOut).length = k + 1 := by
  induction k generalizing dIn with
  | zero => rw [mlpChainTemplate, NeuralNetwork.ANNChain.length_single]
  | succ k ih => rw [mlpChainTemplate, NeuralNetwork.ANNChain.length_cons, ih]

@[simp, grind =]
theorem dims_mlpChainTemplate_zero (dIn width dOut : ℕ) :
    (mlpChainTemplate dIn width 0 dOut).dims = [dIn, dOut] := by
  rw [mlpChainTemplate, NeuralNetwork.ANNChain.dims_single]

@[simp, grind =]
theorem dims_mlpChainTemplate_succ (dIn width k dOut : ℕ) :
    (mlpChainTemplate dIn width (k + 1) dOut).dims =
      dIn :: (mlpChainTemplate width width k dOut).dims := by
  rw [mlpChainTemplate, NeuralNetwork.ANNChain.dims_cons]

/-- Every `mlpChainTemplate dIn width k dOut` has strictly positive layer dimensions whenever `dIn`,
`dOut`, and (if `0 < k`) `width` are positive. -/
theorem hasPosDims_mlpChainTemplate {dIn width k dOut : ℕ}
    (hin : 0 < dIn) (hout : 0 < dOut) (hw : k = 0 ∨ 0 < width) :
    (mlpChainTemplate dIn width k dOut).HasPosDims := by
  induction k generalizing dIn with
  | zero => rw [mlpChainTemplate, NeuralNetwork.ANNChain.hasPosDims_single]; exact ⟨hin, hout⟩
  | succ k ih =>
    have hwpos : 0 < width := hw.resolve_left (Nat.succ_ne_zero k)
    rw [mlpChainTemplate, NeuralNetwork.ANNChain.hasPosDims_cons]
    exact ⟨hin, ih hwpos (Or.inr hwpos)⟩

/-- Concrete 4-layer (`3` hidden layers of `64` neurons each, `7` inputs, `4` outputs) MLP
topology from Section 4.1 of `arXiv:2109.10793v1`. -/
@[expose] def section4PinnTemplate : NeuralNetwork.ANNChain 7 4 :=
  mlpChainTemplate 7 section4HiddenWidth 3 4

/-- Definitional unfolding of `section4PinnTemplate`. -/
theorem section4PinnTemplate_def :
    section4PinnTemplate = mlpChainTemplate 7 section4HiddenWidth 3 4 := rfl

private lemma section4HiddenWidth_eq_64 : section4HiddenWidth = 64 := rfl

/-- `section4PinnTemplate` has `4` affine layers. -/
theorem length_section4PinnTemplate : section4PinnTemplate.length = 4 := rfl

/-- `section4PinnTemplate` has layer dimension list `[7, 64, 64, 64, 4]`. -/
theorem dims_section4PinnTemplate : section4PinnTemplate.dims = [7, 64, 64, 64, 4] := rfl

/-- Every layer dimension of `section4PinnTemplate` is strictly positive. -/
theorem hasPosDims_section4PinnTemplate : section4PinnTemplate.HasPosDims := by
  rw [section4PinnTemplate_def, section4HiddenWidth_eq_64]
  exact hasPosDims_mlpChainTemplate (by norm_num) (by norm_num) (Or.inr (by norm_num))

/-- `section4PinnTemplate` has `9092` scalar trainable parameters:
`64 * (7 + 1) + 64 * (64 + 1) + 64 * (64 + 1) + 4 * (64 + 1) = 512 + 4160 + 4160 + 260 = 9092`. -/
theorem paramCount_section4PinnTemplate : section4PinnTemplate.paramCount = 9092 := rfl

end WeightParameterization

/-! ### Section 2: Time Derivative, Physics Residual, Training Losses, and Grönwall Bound -/

section ResidualsAndLosses

variable {n m : ℕ} {W : Type*}

/-- Partial derivative with respect to time `t` of a surrogate flow `φHat` at `(t, x₀, u, ω)`. -/
@[expose] noncomputable def surrogateTimeDeriv
    (φHat : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → W →
      EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (ω : W) :
    EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun s ↦ φHat s x₀ u ω) t 1

/-- Definitional expansion of `surrogateTimeDeriv`. -/
theorem surrogateTimeDeriv_def
    (φHat : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → W →
      EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (ω : W) :
    surrogateTimeDeriv φHat t x₀ u ω = fderiv ℝ (fun s ↦ φHat s x₀ u ω) t 1 := rfl

/-- When `s ↦ φHat s x₀ u ω` is differentiable at `t`, its derivative at `t` equals
`surrogateTimeDeriv φHat t x₀ u ω`. -/
theorem hasDerivAt_of_differentiableAt_surrogate
    {φHat : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → W →
      EuclideanSpace ℝ (Fin n)}
    {t : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} {ω : W}
    (h : DifferentiableAt ℝ (fun s ↦ φHat s x₀ u ω) t) :
    HasDerivAt (fun s ↦ φHat s x₀ u ω) (surrogateTimeDeriv φHat t x₀ u ω) t :=
  h.hasFDerivAt.hasDerivAt

/-- `s ↦ tanhPinnFlow c₀ s x₀ u ω` has derivative `surrogateTimeDeriv (tanhPinnFlow c₀) t x₀ u ω`
at every `t : ℝ`. -/
theorem hasDerivAt_tanhPinnFlow (c₀ : NeuralNetwork.ANNChain (1 + n + m) n)
    (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ω : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    HasDerivAt (fun s ↦ tanhPinnFlow c₀ s x₀ u ω)
      (surrogateTimeDeriv (tanhPinnFlow c₀) t x₀ u ω) t := by
  refine hasDerivAt_of_differentiableAt_surrogate ?_
  have hC : ContDiff ℝ ⊤ (fun s : ℝ ↦ tanhPinnFlow c₀ s x₀ u ω) :=
    (contDiff_tanhPinnFlow c₀).comp
      (contDiff_id.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const)))
  exact (hC.differentiable (by simp)) t

/-- Joint `C^∞` smoothness of `surrogateTimeDeriv (tanhPinnFlow c₀)` in `(t, x₀, u, ω)`. -/
theorem contDiff_surrogateTimeDeriv_tanhPinnFlow (c₀ : NeuralNetwork.ANNChain (1 + n + m) n) :
    ContDiff ℝ ⊤
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
          EuclideanSpace ℝ (Fin c₀.paramCount) ↦
        surrogateTimeDeriv (tanhPinnFlow c₀) p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let G : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin c₀.paramCount)) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p s ↦ tanhPinnFlow c₀ s p.2.1 p.2.2.1 p.2.2.2
  have hG : ContDiff ℝ ⊤ (uncurry G) :=
    (contDiff_tanhPinnFlow c₀).comp
      (contDiff_snd.prodMk
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
          ((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).prodMk
            (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))))
  have hk : ContDiff ℝ ⊤
      (fun _ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
          EuclideanSpace ℝ (Fin c₀.paramCount) ↦ (1 : ℝ)) := contDiff_const
  simpa [surrogateTimeDeriv_def, G] using hG.fderiv_apply contDiff_fst hk (m := ⊤) (n := ⊤) le_top

section PinnResidual

variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (φHat : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → W → EuclideanSpace ℝ (Fin n))
  (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (ω : W)

/-- Physics-informed DAE residual
`\widehat{F}(t, x₀, u, ω) = F(\widehat{φ}(t, x₀, u, ω), ∂ₜ \widehat{φ}(t, x₀, u, ω), u)`
obtained by substituting the surrogate flow and its time derivative into `daeResidual f`. -/
@[expose] noncomputable def pinnResidual : EuclideanSpace ℝ (Fin n) :=
  daeResidual f (φHat t x₀ u ω) (surrogateTimeDeriv φHat t x₀ u ω) u

/-- Definitional expansion of `pinnResidual`. -/
theorem pinnResidual_def :
    pinnResidual f φHat t x₀ u ω =
      daeResidual f (φHat t x₀ u ω) (surrogateTimeDeriv φHat t x₀ u ω) u := rfl

/-- Explicit difference form `∂ₜ \widehat{φ}(t, x₀, u, ω) - f(\widehat{φ}(t, x₀, u, ω), u)`. -/
theorem pinnResidual_eq_sub :
    pinnResidual f φHat t x₀ u ω =
      surrogateTimeDeriv φHat t x₀ u ω - f (φHat t x₀ u ω) u := by
  rw [pinnResidual_def, daeResidual_def]

/-- Vanishing of `pinnResidual` is equivalent to `∂ₜ \widehat{φ} = f(\widehat{φ}, u)`. -/
theorem pinnResidual_eq_zero_iff :
    pinnResidual f φHat t x₀ u ω = 0 ↔
      surrogateTimeDeriv φHat t x₀ u ω = f (φHat t x₀ u ω) u := by
  rw [pinnResidual_def, daeResidual_eq_zero_iff]

end PinnResidual

/-- Joint `C^∞` smoothness of `pinnResidual f (tanhPinnFlow c₀)` in `(t, x₀, u, ω)` whenever `f` is
jointly `C^∞`. -/
theorem contDiff_pinnResidual_tanhPinnFlow
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ ⊤ (uncurry f)) (c₀ : NeuralNetwork.ANNChain (1 + n + m) n) :
    ContDiff ℝ ⊤
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
          EuclideanSpace ℝ (Fin c₀.paramCount) ↦
        pinnResidual f (tanhPinnFlow c₀) p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hfun :
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
          EuclideanSpace ℝ (Fin c₀.paramCount) ↦
        pinnResidual f (tanhPinnFlow c₀) p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p ↦ surrogateTimeDeriv (tanhPinnFlow c₀) p.1 p.2.1 p.2.2.1 p.2.2.2 -
        uncurry f (tanhPinnFlow c₀ p.1 p.2.1 p.2.2.1 p.2.2.2, p.2.2.1) := by
    funext p; rw [pinnResidual_eq_sub, uncurry_apply_pair]
  rw [hfun]
  have hu :
      ContDiff ℝ ⊤
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
            EuclideanSpace ℝ (Fin c₀.paramCount) ↦ p.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  exact (contDiff_surrogateTimeDeriv_tanhPinnFlow c₀).sub
    (hf.comp ((contDiff_tanhPinnFlow c₀).prodMk hu))

section Losses

section DataLoss

variable {ι_d : Type*} [Fintype ι_d]
  (φHat : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → W → EuclideanSpace ℝ (Fin n))
  (pts_d : ι_d → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
  (targets : ι_d → EuclideanSpace ℝ (Fin n)) (ω : W)

/-- Mean-squared supervised data loss `L_data(ω)` over a finite data set `(pts_d, targets)`,
defined as `NeuralNetwork.dataLoss` evaluated on the surrogate flow at weights `ω`. On an empty
index set `IsEmpty ι_d`, real division totalizes this loss to `0`. -/
@[expose] noncomputable def pinnDataLossVal : ℝ :=
  NeuralNetwork.dataLoss pts_d targets (fun p ↦ φHat p.1 p.2.1 p.2.2 ω)

/-- Definitional expansion of `pinnDataLossVal`. -/
theorem pinnDataLossVal_def :
    pinnDataLossVal φHat pts_d targets ω =
      NeuralNetwork.dataLoss pts_d targets (fun p ↦ φHat p.1 p.2.1 p.2.2 ω) := rfl

/-- Explicit finite-sum expansion of `pinnDataLossVal`. -/
theorem pinnDataLossVal_eq_sum :
    pinnDataLossVal φHat pts_d targets ω =
      (∑ i : ι_d, ‖φHat (pts_d i).1 (pts_d i).2.1 (pts_d i).2.2 ω - targets i‖ ^ 2) /
        (Fintype.card ι_d : ℝ) := by
  rw [pinnDataLossVal_def, NeuralNetwork.dataLoss_def]

/-- `pinnDataLossVal` is always nonnegative. -/
theorem pinnDataLossVal_nonneg : 0 ≤ pinnDataLossVal φHat pts_d targets ω :=
  NeuralNetwork.dataLoss_nonneg pts_d targets _

/-- On a nonempty data grid, `pinnDataLossVal` vanishes iff every data target is matched. -/
theorem pinnDataLossVal_eq_zero_iff [Nonempty ι_d] :
    pinnDataLossVal φHat pts_d targets ω = 0 ↔
      ∀ i, φHat (pts_d i).1 (pts_d i).2.1 (pts_d i).2.2 ω = targets i := by
  rw [pinnDataLossVal_def, NeuralNetwork.dataLoss_eq_zero_iff]

end DataLoss

section PhysLoss

variable {ι_p : Type*} [Fintype ι_p]
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (φHat : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → W → EuclideanSpace ℝ (Fin n))
  (pts_p : ι_p → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (ω : W)

/-- Mean-squared physics collocation loss `L_phys(ω)` of `pinnResidual` over a finite set of
collocation points `pts_p`. On an empty index set `IsEmpty ι_p`, real division totalizes this loss
to `0`. -/
@[expose] noncomputable def pinnPhysLossVal : ℝ :=
  (∑ i : ι_p, ‖pinnResidual f φHat (pts_p i).1 (pts_p i).2.1 (pts_p i).2.2 ω‖ ^ 2) /
    (Fintype.card ι_p : ℝ)

/-- Definitional expansion of `pinnPhysLossVal`. -/
theorem pinnPhysLossVal_def :
    pinnPhysLossVal f φHat pts_p ω =
      (∑ i : ι_p, ‖pinnResidual f φHat (pts_p i).1 (pts_p i).2.1 (pts_p i).2.2 ω‖ ^ 2) /
        (Fintype.card ι_p : ℝ) := rfl

/-- Bridge expressing `pinnPhysLossVal` directly as `NeuralNetwork.physicsLoss` for the
spatio-temporal DAE differential operator. -/
theorem pinnPhysLossVal_eq_physicsLoss :
    pinnPhysLossVal f φHat pts_p ω =
      NeuralNetwork.physicsLoss
        (fun v p ↦ daeResidual f (v p) (fderiv ℝ (fun s ↦ v (s, p.2.1, p.2.2)) p.1 1) p.2.2)
        0 pts_p (fun p ↦ φHat p.1 p.2.1 p.2.2 ω) := by
  rw [pinnPhysLossVal_def, NeuralNetwork.physicsLoss_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NeuralNetwork.physicsResidual_apply, Pi.zero_apply, sub_zero, pinnResidual_def,
    surrogateTimeDeriv_def]

/-- `pinnPhysLossVal` is always nonnegative. -/
theorem pinnPhysLossVal_nonneg : 0 ≤ pinnPhysLossVal f φHat pts_p ω := by
  rw [pinnPhysLossVal_eq_physicsLoss]; exact NeuralNetwork.physicsLoss_nonneg _ _ _ _

/-- On a nonempty collocation grid, `pinnPhysLossVal` vanishes iff `pinnResidual` vanishes at
every collocation point. -/
theorem pinnPhysLossVal_eq_zero_iff [Nonempty ι_p] :
    pinnPhysLossVal f φHat pts_p ω = 0 ↔
      ∀ j, pinnResidual f φHat (pts_p j).1 (pts_p j).2.1 (pts_p j).2.2 ω = 0 := by
  rw [pinnPhysLossVal_eq_physicsLoss, NeuralNetwork.physicsLoss_eq_zero_iff]
  refine forall_congr' fun j ↦ ?_
  rw [pinnResidual_def, surrogateTimeDeriv_def]; rfl

/-- Implicit residual-weighting identity: scaling `pinnResidual` by `√w` (for `0 ≤ w`) scales
`pinnPhysLossVal` by `w`. -/
theorem sum_sq_norm_sqrt_smul_pinnResidual_div_eq {w : ℝ} (hw : 0 ≤ w) :
    (∑ i : ι_p,
        ‖Real.sqrt w • pinnResidual f φHat (pts_p i).1 (pts_p i).2.1 (pts_p i).2.2 ω‖ ^ 2) /
      (Fintype.card ι_p : ℝ) = w * pinnPhysLossVal f φHat pts_p ω := by
  rw [pinnPhysLossVal_def, mul_div_assoc', Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg w), mul_pow, Real.sq_sqrt hw]

end PhysLoss

section CombinedLoss

variable {ι_d ι_p : Type*} [Fintype ι_d] [Fintype ι_p]
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (φHat : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → W → EuclideanSpace ℝ (Fin n))
  (pts_d : ι_d → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
  (targets : ι_d → EuclideanSpace ℝ (Fin n))
  (pts_p : ι_p → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))

/-- Combined PINN training loss `L(ω) = L_data(ω) + L_phys(ω)`. -/
@[expose] noncomputable def pinnCombinedLoss (ω : W) : ℝ :=
  pinnDataLossVal φHat pts_d targets ω + pinnPhysLossVal f φHat pts_p ω

/-- Definitional expansion of `pinnCombinedLoss`. -/
theorem pinnCombinedLoss_def (ω : W) :
    pinnCombinedLoss f φHat pts_d targets pts_p ω =
      pinnDataLossVal φHat pts_d targets ω + pinnPhysLossVal f φHat pts_p ω := rfl

/-- `pinnCombinedLoss` is always nonnegative. -/
theorem pinnCombinedLoss_nonneg (ω : W) :
    0 ≤ pinnCombinedLoss f φHat pts_d targets pts_p ω :=
  add_nonneg (pinnDataLossVal_nonneg φHat pts_d targets ω) (pinnPhysLossVal_nonneg f φHat pts_p ω)

/-- On nonempty data and physics collocation grids, `pinnCombinedLoss` vanishes iff all data
targets are matched and all physics residuals vanish. -/
theorem pinnCombinedLoss_eq_zero_iff [Nonempty ι_d] [Nonempty ι_p] (ω : W) :
    pinnCombinedLoss f φHat pts_d targets pts_p ω = 0 ↔
      (∀ i, φHat (pts_d i).1 (pts_d i).2.1 (pts_d i).2.2 ω = targets i) ∧
      (∀ j, pinnResidual f φHat (pts_p j).1 (pts_p j).2.1 (pts_p j).2.2 ω = 0) := by
  rw [pinnCombinedLoss_def,
    add_eq_zero_iff_of_nonneg (pinnDataLossVal_nonneg φHat pts_d targets ω)
      (pinnPhysLossVal_nonneg f φHat pts_p ω),
    pinnDataLossVal_eq_zero_iff, pinnPhysLossVal_eq_zero_iff]

/-- Any parameter vector `ω` achieving `pinnCombinedLoss ... ω = 0` is a global minimizer over
`Set.univ`. -/
theorem isMinOn_pinnCombinedLoss_of_eq_zero {ω : W}
    (hω : pinnCombinedLoss f φHat pts_d targets pts_p ω = 0) :
    IsMinOn (pinnCombinedLoss f φHat pts_d targets pts_p) Set.univ ω := by
  intro ω' _; rw [hω]; exact pinnCombinedLoss_nonneg f φHat pts_d targets pts_p ω'

end CombinedLoss

private lemma contDiff_norm_sq_euclid {d : ℕ} :
    ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) := by
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) =
      fun v ↦ ∑ i : Fin d, (v.ofLp i) ^ 2 := by
    funext v; rw [EuclideanSpace.real_norm_sq_eq]
  rw [hfun]; exact ContDiff.sum fun i _ ↦ (contDiff_euclid_coord contDiff_id i).pow 2

section SmoothLosses

variable {ι_d ι_p : Type*} [Fintype ι_d] [Fintype ι_p]

/-- `ContDiff ℝ ⊤` smoothness of `pinnDataLossVal (tanhPinnFlow c₀)` with respect to `ω`. -/
theorem contDiff_pinnDataLossVal_tanhPinnFlow
    (c₀ : NeuralNetwork.ANNChain (1 + n + m) n)
    (pts_d : ι_d → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (targets : ι_d → EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ⊤ (pinnDataLossVal (tanhPinnFlow c₀) pts_d targets) := by
  have hfun :
      pinnDataLossVal (tanhPinnFlow c₀) pts_d targets =
      fun ω ↦ (∑ i : ι_d,
        ‖tanhPinnFlow c₀ (pts_d i).1 (pts_d i).2.1 (pts_d i).2.2 ω - targets i‖ ^ 2) /
        (Fintype.card ι_d : ℝ) := by
    funext ω; exact pinnDataLossVal_eq_sum _ _ _ _
  rw [hfun]; refine (ContDiff.sum fun i _ ↦ ?_).div_const _
  exact contDiff_norm_sq_euclid.comp
    (((contDiff_tanhPinnFlow c₀).comp
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))).sub
      contDiff_const)

/-- `ContDiff ℝ ⊤` smoothness of `pinnPhysLossVal f (tanhPinnFlow c₀)` with respect to `ω`
whenever `uncurry f` is `C^∞`. -/
theorem contDiff_pinnPhysLossVal_tanhPinnFlow
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ ⊤ (uncurry f)) (c₀ : NeuralNetwork.ANNChain (1 + n + m) n)
    (pts_p : ι_p → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ ⊤ (pinnPhysLossVal f (tanhPinnFlow c₀) pts_p) := by
  have hfun :
      pinnPhysLossVal f (tanhPinnFlow c₀) pts_p =
      fun ω ↦ (∑ i : ι_p,
        ‖pinnResidual f (tanhPinnFlow c₀) (pts_p i).1 (pts_p i).2.1 (pts_p i).2.2 ω‖ ^ 2) /
        (Fintype.card ι_p : ℝ) := by
    funext ω; exact pinnPhysLossVal_def _ _ _ _
  rw [hfun]; refine (ContDiff.sum fun i _ ↦ ?_).div_const _
  exact contDiff_norm_sq_euclid.comp
    ((contDiff_pinnResidual_tanhPinnFlow hf c₀).comp
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))))

/-- `ContDiff ℝ ⊤` smoothness of `pinnCombinedLoss f (tanhPinnFlow c₀)` with respect to `ω`
whenever `uncurry f` is `C^∞`. -/
theorem contDiff_pinnCombinedLoss_tanhPinnFlow
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ ⊤ (uncurry f)) (c₀ : NeuralNetwork.ANNChain (1 + n + m) n)
    (pts_d : ι_d → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (targets : ι_d → EuclideanSpace ℝ (Fin n))
    (pts_p : ι_p → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ ⊤ (pinnCombinedLoss f (tanhPinnFlow c₀) pts_d targets pts_p) := by
  have hfun :
      pinnCombinedLoss f (tanhPinnFlow c₀) pts_d targets pts_p =
      fun ω ↦ pinnDataLossVal (tanhPinnFlow c₀) pts_d targets ω +
        pinnPhysLossVal f (tanhPinnFlow c₀) pts_p ω := by
    funext ω; exact pinnCombinedLoss_def _ _ _ _ _ _
  rw [hfun]
  exact (contDiff_pinnDataLossVal_tanhPinnFlow c₀ pts_d targets).add
    (contDiff_pinnPhysLossVal_tanhPinnFlow hf c₀ pts_p)

/-- Concrete Section 4.1 smoothness witness: `pinnCombinedLoss` for `powerCubeManipulator` and
`section4PinnTemplate` is `C^∞` with respect to the `9092`-dimensional weight vector. -/
theorem contDiff_pinnCombinedLoss_powerCubeManipulator
    (pts_d : ι_d → ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2))
    (targets : ι_d → EuclideanSpace ℝ (Fin 4))
    (pts_p : ι_p → ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ⊤
      (pinnCombinedLoss powerCubeManipulator.vectorField
        (tanhPinnFlow (n := 4) (m := 2) section4PinnTemplate) pts_d targets pts_p) :=
  contDiff_pinnCombinedLoss_tanhPinnFlow contDiff_powerCubeManipulator_vectorField
    section4PinnTemplate pts_d targets pts_p

end SmoothLosses

end Losses

/-- **ODE-free initial-value training targets**: whenever all data points have time coordinate
`(pts_d i).1 = 0`, the exact flow `elapsedFlow f (pts_d i).1 (fun _ ↦ (pts_d i).2.2) (pts_d i).2.1`
equals `(pts_d i).2.1`, requiring zero numerical ODE solves. -/
theorem elapsedFlow_dataTarget_of_time_zero {ι_d : Type*}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (pts_d : ι_d → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (h0 : ∀ i, (pts_d i).1 = 0) (i : ι_d) :
    elapsedFlow f (pts_d i).1 (fun _ ↦ (pts_d i).2.2) (pts_d i).2.1 = (pts_d i).2.1 := by
  rw [h0 i, elapsedFlow_zero]

/-- Data-loss form of `elapsedFlow_dataTarget_of_time_zero`: when `(pts_d i).1 = 0`, replacing
exact flow targets by the initial states `(pts_d i).2.1` leaves `pinnDataLossVal` unchanged. -/
theorem pinnDataLossVal_elapsedFlow_of_time_zero {ι_d : Type*} [Fintype ι_d]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φHat : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → W →
      EuclideanSpace ℝ (Fin n))
    (pts_d : ι_d → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (h0 : ∀ i, (pts_d i).1 = 0) (ω : W) :
    pinnDataLossVal φHat pts_d
        (fun i ↦ elapsedFlow f (pts_d i).1 (fun _ ↦ (pts_d i).2.2) (pts_d i).2.1) ω =
      pinnDataLossVal φHat pts_d (fun i ↦ (pts_d i).2.1) ω := by
  have htar : (fun i ↦ elapsedFlow f (pts_d i).1 (fun _ ↦ (pts_d i).2.2) (pts_d i).2.1) =
      fun i ↦ (pts_d i).2.1 := funext fun i ↦ elapsedFlow_dataTarget_of_time_zero f pts_d h0 i
  rw [htar]

/-! #### Grönwall Flow-Approximation Bound from Initial and Physics Residuals -/

private lemma gronwallBound_eq_exp_add_mul_gronwallEnvelope (δ₀ K ε t : ℝ) :
    gronwallBound δ₀ K ε t = δ₀ * Real.exp (K * t) + ε * gronwallEnvelope K t := by
  by_cases hK : K = 0
  · subst hK; rw [gronwallBound_K0, gronwallEnvelope_zero_left]; simp
  · rw [gronwallBound_of_K_ne_0 hK, gronwallEnvelope_of_ne_zero hK]; ring

/-- **Grönwall flow-approximation bound**: if `f (·, u)` is `K`-Lipschitz, `φHat (·, x₀, u, ω)` is
differentiable on `[0, τ]`, its initial mismatch is at most `δ₀`, and its physics residual satisfies
`‖pinnResidual f φHat s x₀ u ω‖ ≤ ε_phys` on `[0, τ]`, then for all `t ∈ [0, τ]` the error against
`TauCeti.flowOfLipschitz (fun x ↦ f x u) hf t x₀` is bounded by
`δ₀ * Real.exp ((K : ℝ) * t) + ε_phys * gronwallEnvelope (K : ℝ) t`. -/
theorem norm_surrogate_sub_flowOfLipschitz_le
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φHat : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → W →
      EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} {ω : W}
    {K : ℝ≥0} {τ δ₀ ε_phys : ℝ}
    (hf : LipschitzWith K (fun x ↦ f x u))
    (hdiff : ∀ s ∈ Set.Icc 0 τ, DifferentiableAt ℝ (fun r ↦ φHat r x₀ u ω) s)
    (hinit : ‖φHat 0 x₀ u ω - x₀‖ ≤ δ₀)
    (hres : ∀ s ∈ Set.Icc 0 τ, ‖pinnResidual f φHat s x₀ u ω‖ ≤ ε_phys) :
    ∀ t ∈ Set.Icc 0 τ,
      ‖φHat t x₀ u ω - TauCeti.flowOfLipschitz (fun x ↦ f x u) hf t x₀‖ ≤
        δ₀ * Real.exp ((K : ℝ) * t) + ε_phys * gronwallEnvelope (K : ℝ) t := by
  let xHat : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ φHat r x₀ u ω
  let xTrue : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun r ↦ TauCeti.flowOfLipschitz (fun x ↦ f x u) hf r x₀
  have hdist := dist_le_of_approx_trajectories_ODE
    (v := fun _ x ↦ f x u) (K := K) (a := 0) (b := τ)
    (f := xHat) (f' := fun s ↦ surrogateTimeDeriv φHat s x₀ u ω)
    (g := xTrue) (g' := fun s ↦ f (xTrue s) u) (εf := ε_phys) (εg := 0) (δ := δ₀)
    (fun _ ↦ hf)
    (fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_of_differentiableAt_surrogate
      (hdiff s (Set.Ico_subset_Icc_self hs))).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [dist_eq_norm, ← pinnResidual_eq_sub]; exact hres s (Set.Ico_subset_Icc_self hs))
    ((TauCeti.flowOfLipschitz (fun x ↦ f x u) hf).continuous continuous_id
      continuous_const).continuousOn
    (fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hf x₀ s).hasDerivWithinAt)
    (fun _ _ ↦ by simp)
    (by simpa [xHat, xTrue, dist_eq_norm, Flow.map_zero_apply] using hinit)
  intro t ht
  have ht_bound := hdist t ht
  rw [dist_eq_norm, add_zero, sub_zero, gronwallBound_eq_exp_add_mul_gronwallEnvelope] at ht_bound
  exact ht_bound

/-- Specialization of `norm_surrogate_sub_flowOfLipschitz_le` to `tanhPinnFlow c₀`, where
time-differentiability holds automatically. -/
theorem norm_tanhPinnFlow_sub_flowOfLipschitz_le
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (c₀ : NeuralNetwork.ANNChain (1 + n + m) n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    {ω : EuclideanSpace ℝ (Fin c₀.paramCount)}
    {K : ℝ≥0} {τ δ₀ ε_phys : ℝ}
    (hf : LipschitzWith K (fun x ↦ f x u))
    (hinit : ‖tanhPinnFlow c₀ 0 x₀ u ω - x₀‖ ≤ δ₀)
    (hres : ∀ s ∈ Set.Icc 0 τ, ‖pinnResidual f (tanhPinnFlow c₀) s x₀ u ω‖ ≤ ε_phys) :
    ∀ t ∈ Set.Icc 0 τ,
      ‖tanhPinnFlow c₀ t x₀ u ω - TauCeti.flowOfLipschitz (fun x ↦ f x u) hf t x₀‖ ≤
        δ₀ * Real.exp ((K : ℝ) * t) + ε_phys * gronwallEnvelope (K : ℝ) t :=
  norm_surrogate_sub_flowOfLipschitz_le hf
    (fun s _ ↦ (hasDerivAt_tanhPinnFlow c₀ s x₀ u ω).differentiableAt) hinit hres

/-- **Zero-residual exact flow recovery**: under initial agreement `φHat 0 x₀ u ω = x₀`,
zero physics residual on `[0, τ]`, global Lipschitz continuity of `f (·, u)`, and local state
Lipschitz continuity of `f`, `φHat` coincides with `elapsedFlow f t (fun _ ↦ u) x₀` on
`[0, τ]`. -/
theorem eq_elapsedFlow_of_zero_pinnResidual
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φHat : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → W →
      EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} {ω : W}
    {K : ℝ≥0} {τ : ℝ}
    (hLip : ∀ R ≥ 0, ∃ L : ℝ≥0, ∀ v ∈ Metric.closedBall 0 R,
      LipschitzOnWith L (fun x ↦ f x v) (Metric.closedBall 0 R))
    (hf : LipschitzWith K (fun x ↦ f x u))
    (hdiff : ∀ s ∈ Set.Icc 0 τ, DifferentiableAt ℝ (fun r ↦ φHat r x₀ u ω) s)
    (hinit : φHat 0 x₀ u ω = x₀)
    (hres : ∀ s ∈ Set.Icc 0 τ, pinnResidual f φHat s x₀ u ω = 0) :
    ∀ t ∈ Set.Icc 0 τ, φHat t x₀ u ω = elapsedFlow f t (fun _ ↦ u) x₀ := by
  intro t ht
  have hbound := norm_surrogate_sub_flowOfLipschitz_le (δ₀ := 0) (ε_phys := 0) hf hdiff
    (by simp [hinit]) (fun s hs ↦ by simp [hres s hs]) t ht
  simp only [zero_mul, add_zero, norm_le_zero_iff, sub_eq_zero] at hbound
  rw [hbound, elapsedFlow_const_eq_flowOfLipschitz ht.1 hLip hf x₀]

/-- **Locally Lipschitz zero-residual exact flow recovery**: even without a global Lipschitz bound
on `f (·, u)`, if `f` is locally Lipschitz in state, `f (·, u)` is continuous, `φHat 0 x₀ u ω = x₀`,
and `pinnResidual f φHat s x₀ u ω = 0` on `[0, τ]`, then `φHat t x₀ u ω` equals
`elapsedFlow f t (fun _ ↦ u) x₀` for all `t ∈ [0, τ]`. -/
theorem eq_elapsedFlow_of_zero_pinnResidual_of_locallyLipschitz
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φHat : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → W →
      EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} {ω : W} {τ : ℝ}
    (hLip : ∀ R ≥ 0, ∃ L : ℝ≥0, ∀ v ∈ Metric.closedBall 0 R,
      LipschitzOnWith L (fun x ↦ f x v) (Metric.closedBall 0 R))
    (hf_cont : Continuous (fun x ↦ f x u))
    (hdiff : ∀ s ∈ Set.Icc 0 τ, DifferentiableAt ℝ (fun r ↦ φHat r x₀ u ω) s)
    (hinit : φHat 0 x₀ u ω = x₀)
    (hres : ∀ s ∈ Set.Icc 0 τ, pinnResidual f φHat s x₀ u ω = 0) :
    ∀ t ∈ Set.Icc 0 τ, φHat t x₀ u ω = elapsedFlow f t (fun _ ↦ u) x₀ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ φHat s x₀ u ω
  have hcont : ContinuousOn γ (Set.Icc 0 τ) :=
    fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Set.Icc 0 τ, HasDerivWithinAt γ (f (γ s) u) (Set.Icc 0 τ) s := by
    intro s hs
    have hd := hasDerivAt_of_differentiableAt_surrogate (hdiff s hs)
    have heq : surrogateTimeDeriv φHat s x₀ u ω = f (γ s) u :=
      (pinnResidual_eq_zero_iff f φHat s x₀ u ω).mp (hres s hs)
    rw [heq] at hd; exact hd.hasDerivWithinAt
  have hcar : IsCaratheodorySolutionOn f (fun _ ↦ u) 0 τ x₀ γ :=
    isCaratheodorySolutionOn_of_hasDerivWithinAt hcont hderiv
      ((hf_cont.comp_continuousOn hcont).integrableOn_Icc) hinit
  intro t ht; rw [elapsedFlow_def]
  exact (controlFlow_eq_of_isCaratheodorySolutionOn ht (MeasureTheory.memLp_top_const u) hLip
    hcar).symm

/-- Intended-domain sanity check on `powerCubeManipulator.vectorField`: at the upright
equilibrium `x₀ = 0, u = 0`, the zero-weight `section4PinnTemplate` flow satisfies zero physics
residual and recovers `elapsedFlow powerCubeManipulator.vectorField t (fun _ ↦ 0) 0 = 0`. -/
theorem tanhPinnFlow_section4_zero_eq_elapsedFlow_powerCubeManipulator (τ : ℝ) :
    ∀ t ∈ Set.Icc 0 τ,
      tanhPinnFlow (n := 4) (m := 2) section4PinnTemplate t 0 0 0 =
        elapsedFlow powerCubeManipulator.vectorField t (fun _ ↦ 0) 0 := by
  refine eq_elapsedFlow_of_zero_pinnResidual_of_locallyLipschitz
    (locallyLipschitz_of_contDiff (contDiff_powerCubeManipulator_vectorField.of_le le_top))
    ((contDiff_powerCubeManipulator_vectorField (k := 0)).continuous.comp
      (continuous_id.prodMk continuous_const))
    (fun s _ ↦ (hasDerivAt_tanhPinnFlow (n := 4) (m := 2)
      section4PinnTemplate s 0 0 0).differentiableAt)
    (tanhPinnFlow_zero_weights (n := 4) (m := 2) section4PinnTemplate 0 0 0) fun s _ ↦ ?_
  rw [pinnResidual_eq_sub, tanhPinnFlow_zero_weights, powerCubeManipulator_vectorField_zero,
    sub_zero]
  have hderiv0 :
      HasDerivAt (fun r : ℝ ↦ tanhPinnFlow (n := 4) (m := 2) section4PinnTemplate r 0 0 0) 0 s := by
    have hconst :
        (fun r : ℝ ↦ tanhPinnFlow (n := 4) (m := 2) section4PinnTemplate r 0 0 0) = fun _ ↦ 0 := by
      funext r; exact tanhPinnFlow_zero_weights (n := 4) (m := 2) section4PinnTemplate r 0 0
    rw [hconst]; exact hasDerivAt_const s 0
  exact (hasDerivAt_tanhPinnFlow (n := 4) (m := 2) section4PinnTemplate s 0 0 0).unique hderiv0

end ResidualsAndLosses

/-! ### Section 3: Self-Loop Prediction, Error Accumulation, and Joint-Angle MAE -/

section SelfLoopPrediction

variable {n m : ℕ} {W : Type*}

section RolloutDef

variable
  (φHat : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → W → EuclideanSpace ℝ (Fin n))
  (τ : ℝ) (ω : W) (x₀ : EuclideanSpace ℝ (Fin n)) (uSeq : ℕ → EuclideanSpace ℝ (Fin m))

/-- Iterative open-loop self-loop rollout `k ↦ \widehat{x}_k` feeding each PINN prediction
`\widehat{φ}(τ, \widehat{x}_k, u_k, ω)` back as initial condition for the next sampling interval.
-/
@[expose] def selfLoopRollout : ℕ → EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout (fun _ x u ↦ φHat τ x u ω) x₀ uSeq

/-- Definitional expansion of `selfLoopRollout`. -/
theorem selfLoopRollout_def :
    selfLoopRollout φHat τ ω x₀ uSeq =
      Dynamics.stateRollout (fun _ x u ↦ φHat τ x u ω) x₀ uSeq := rfl

@[simp, grind =]
theorem selfLoopRollout_zero : selfLoopRollout φHat τ ω x₀ uSeq 0 = x₀ := rfl

@[simp, grind =]
theorem selfLoopRollout_succ (k : ℕ) :
    selfLoopRollout φHat τ ω x₀ uSeq (k + 1) =
      φHat τ (selfLoopRollout φHat τ ω x₀ uSeq k) (uSeq k) ω := rfl

end RolloutDef

section RolloutBounds

variable
  {φHat : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → W → EuclideanSpace ℝ (Fin n)}
  {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  {τ : ℝ} {ω : W} {x₀ : EuclideanSpace ℝ (Fin n)} {uSeq : ℕ → EuclideanSpace ℝ (Fin m)}

/-- **Discrete Grönwall self-loop error accumulation**: if the true one-step propagator
`Φ (·, uSeq j)` is `L`-Lipschitz in state for `j < k` and the one-step surrogate error along the
predicted trajectory is at most `ε`, then the `k`-step self-loop rollout error is bounded by
`ε * ∑ j ∈ Finset.range k, (L : ℝ) ^ j`. -/
theorem norm_selfLoopRollout_sub_le {L : NNReal} {ε : ℝ} {k : ℕ}
    (hLip : ∀ j < k, LipschitzWith L (fun x ↦ Φ x (uSeq j)))
    (herr : ∀ j < k,
      ‖φHat τ (selfLoopRollout φHat τ ω x₀ uSeq j) (uSeq j) ω -
        Φ (selfLoopRollout φHat τ ω x₀ uSeq j) (uSeq j)‖ ≤ ε) :
    ‖selfLoopRollout φHat τ ω x₀ uSeq k - Dynamics.stateRollout (fun _ ↦ Φ) x₀ uSeq k‖ ≤
      ε * ∑ j ∈ Finset.range k, (L : ℝ) ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun j hj ↦ hLip j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ herr j (Nat.lt_succ_of_lt hj))
    rw [selfLoopRollout_succ, Dynamics.stateRollout_succ]
    set xHat := selfLoopRollout φHat τ ω x₀ uSeq k
    set xTrue := Dynamics.stateRollout (fun _ ↦ Φ) x₀ uSeq k
    have hstep : ‖φHat τ xHat (uSeq k) ω - Φ xHat (uSeq k)‖ ≤ ε := herr k (Nat.lt_succ_self k)
    have hprop : ‖Φ xHat (uSeq k) - Φ xTrue (uSeq k)‖ ≤ (L : ℝ) * ‖xHat - xTrue‖ := by
      simpa [dist_eq_norm] using (hLip k (Nat.lt_succ_self k)).dist_le_mul xHat xTrue
    have htri :
        ‖φHat τ xHat (uSeq k) ω - Φ xTrue (uSeq k)‖ ≤
          ‖φHat τ xHat (uSeq k) ω - Φ xHat (uSeq k)‖ + ‖Φ xHat (uSeq k) - Φ xTrue (uSeq k)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hmul : (L : ℝ) * ‖xHat - xTrue‖ ≤ (L : ℝ) * (ε * ∑ j ∈ Finset.range k, (L : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_left ih' L.coe_nonneg
    have hsum :
        ε + (L : ℝ) * (ε * ∑ j ∈ Finset.range k, (L : ℝ) ^ j) =
          ε * ∑ j ∈ Finset.range (k + 1), (L : ℝ) ^ j := by
      rw [Finset.sum_range_succ', pow_zero]
      simp_rw [pow_succ']
      rw [← Finset.mul_sum]; ring
    linarith

/-- Non-expansive (`L = 1`) linear error growth `‖xHat k - xTrue k‖ ≤ k * ε` under self-loop
prediction. -/
theorem norm_selfLoopRollout_sub_le_of_one {ε : ℝ} {k : ℕ}
    (hLip : ∀ j < k, LipschitzWith 1 (fun x ↦ Φ x (uSeq j)))
    (herr : ∀ j < k,
      ‖φHat τ (selfLoopRollout φHat τ ω x₀ uSeq j) (uSeq j) ω -
        Φ (selfLoopRollout φHat τ ω x₀ uSeq j) (uSeq j)‖ ≤ ε) :
    ‖selfLoopRollout φHat τ ω x₀ uSeq k - Dynamics.stateRollout (fun _ ↦ Φ) x₀ uSeq k‖ ≤
      (k : ℝ) * ε := by
  refine (norm_selfLoopRollout_sub_le hLip herr).trans_eq ?_; simp [mul_comm]

/-- Geometric error accumulation `‖xHat k - xTrue k‖ ≤ ε * (L ^ k - 1) / (L - 1)` when `L ≠ 1`.
-/
theorem norm_selfLoopRollout_sub_le_of_ne_one {L : NNReal} (hL : L ≠ 1) {ε : ℝ} {k : ℕ}
    (hLip : ∀ j < k, LipschitzWith L (fun x ↦ Φ x (uSeq j)))
    (herr : ∀ j < k,
      ‖φHat τ (selfLoopRollout φHat τ ω x₀ uSeq j) (uSeq j) ω -
        Φ (selfLoopRollout φHat τ ω x₀ uSeq j) (uSeq j)‖ ≤ ε) :
    ‖selfLoopRollout φHat τ ω x₀ uSeq k - Dynamics.stateRollout (fun _ ↦ Φ) x₀ uSeq k‖ ≤
      ε * ((L : ℝ) ^ k - 1) / ((L : ℝ) - 1) := by
  refine (norm_selfLoopRollout_sub_le hLip herr).trans_eq ?_
  rw [geom_sum_eq (NNReal.coe_ne_one.mpr hL), mul_div_assoc]

end RolloutBounds

private lemma section4OpenLoopSteps_eq_20 : section4OpenLoopSteps = 20 := rfl

/-- **Sharpness witness at the 20-step Section 4.2 open-loop horizon**: for any `ε ≥ 0`, there
exist a `1`-Lipschitz propagator `Φ` and surrogate `φHat` with constant one-step residual norm `ε`
whose accumulated error after `section4OpenLoopSteps = 20` self-loop iterations attains equality
`(section4OpenLoopSteps : ℝ) * ε = 20 * ε`. -/
theorem exists_selfLoop_error_accumulation_sharp {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (φHat : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) → ℝ →
        EuclideanSpace ℝ (Fin 4))
      (Φ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4))
      (ω : ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)) (uSeq : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ u, LipschitzWith 1 (fun x ↦ Φ x u)) ∧
      (∀ j < section4OpenLoopSteps,
        ‖φHat mpcSamplingPeriod (selfLoopRollout φHat mpcSamplingPeriod ω x₀ uSeq j)
            (uSeq j) ω -
          Φ (selfLoopRollout φHat mpcSamplingPeriod ω x₀ uSeq j) (uSeq j)‖ = ε) ∧
      ‖selfLoopRollout φHat mpcSamplingPeriod ω x₀ uSeq section4OpenLoopSteps -
        Dynamics.stateRollout (fun _ ↦ Φ) x₀ uSeq section4OpenLoopSteps‖ =
        (section4OpenLoopSteps : ℝ) * ε ∧
      (section4OpenLoopSteps : ℝ) * ε = 20 * ε := by
  let e₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; norm_num [e₀]
    nlinarith [norm_nonneg e₀]
  let φHat : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) → ℝ →
      EuclideanSpace ℝ (Fin 4) := fun _ x _ w ↦ x + w • e₀
  let Φ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
    fun x _ ↦ x
  refine ⟨φHat, Φ, ε, 0, fun _ ↦ 0, fun _ ↦ LipschitzWith.id, fun j _ ↦ ?_, ?_, ?_⟩
  · simp [φHat, Φ, norm_smul, he₀, abs_of_nonneg hε]
  · have hhat : ∀ k : ℕ,
        selfLoopRollout φHat mpcSamplingPeriod ε 0 (fun _ ↦ 0) k = (k : ℝ) • (ε • e₀) := by
      intro k; induction k with
      | zero => simp [selfLoopRollout_zero]
      | succ k ih =>
        rw [selfLoopRollout_succ, ih]; dsimp [φHat]
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    have htrue : ∀ k : ℕ, Dynamics.stateRollout (fun _ ↦ Φ) 0 (fun _ ↦ 0) k = 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Dynamics.stateRollout_succ, ih]
    rw [hhat, htrue, sub_zero, norm_smul, norm_smul, he₀, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg hε, mul_one]
  · rw [section4OpenLoopSteps_eq_20]; norm_num

end SelfLoopPrediction

/-! ### Joint-Angle Mean Absolute Error (Section 4.3) -/

section JointAngleMAE

variable {ι : Type*} [Fintype ι] (coord : Fin 2)

/-- Joint-angle Mean Absolute Error (MAE) of coordinate `coord : Fin 2` (`0 ↦ α`, `1 ↦ β`)
between reference states `xTrue` and predicted/MPC states `xPred` in `EuclideanSpace ℝ (Fin 4)`,
defined via `NeuralNetwork.meanAbsError`. On an empty index set `IsEmpty ι`, real division
totalizes this metric to `0`. -/
@[expose] noncomputable def jointAngleMAE (xTrue xPred : ι → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  NeuralNetwork.meanAbsError
    (fun i ↦ (xTrue i).ofLp (Fin.castAdd 2 coord))
    (fun i ↦ (xPred i).ofLp (Fin.castAdd 2 coord))

/-- Definitional expansion of `jointAngleMAE`. -/
theorem jointAngleMAE_def (xTrue xPred : ι → EuclideanSpace ℝ (Fin 4)) :
    jointAngleMAE coord xTrue xPred =
      NeuralNetwork.meanAbsError
        (fun i ↦ (xTrue i).ofLp (Fin.castAdd 2 coord))
        (fun i ↦ (xPred i).ofLp (Fin.castAdd 2 coord)) := rfl

/-- Explicit finite-sum expansion of `jointAngleMAE`. -/
theorem jointAngleMAE_eq_sum (xTrue xPred : ι → EuclideanSpace ℝ (Fin 4)) :
    jointAngleMAE coord xTrue xPred =
      (∑ i : ι, |(xTrue i).ofLp (Fin.castAdd 2 coord) -
          (xPred i).ofLp (Fin.castAdd 2 coord)|) / (Fintype.card ι : ℝ) := by
  rw [jointAngleMAE_def, NeuralNetwork.meanAbsError_def]

/-- Bridge relating `jointAngleMAE` to `manipPos` from `ControlSystem`. -/
theorem jointAngleMAE_eq_meanAbsError_manipPos (xTrue xPred : ι → EuclideanSpace ℝ (Fin 4)) :
    jointAngleMAE coord xTrue xPred =
      NeuralNetwork.meanAbsError
        (fun i ↦ (manipPos (xTrue i)).ofLp coord)
        (fun i ↦ (manipPos (xPred i)).ofLp coord) := by
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 4),
      (manipPos x).ofLp coord = x.ofLp (Fin.castAdd 2 coord) := fun x ↦ by
    fin_cases coord <;> rfl
  simp_rw [jointAngleMAE_def, hcoord]

/-- `jointAngleMAE` is always nonnegative. -/
theorem jointAngleMAE_nonneg (xTrue xPred : ι → EuclideanSpace ℝ (Fin 4)) :
    0 ≤ jointAngleMAE coord xTrue xPred :=
  NeuralNetwork.meanAbsError_nonneg _ _

/-- Reflexivity of `jointAngleMAE`. -/
@[simp, grind =]
theorem jointAngleMAE_self (xTrue : ι → EuclideanSpace ℝ (Fin 4)) :
    jointAngleMAE coord xTrue xTrue = 0 :=
  NeuralNetwork.meanAbsError_self _

/-- Symmetry of `jointAngleMAE`. -/
theorem jointAngleMAE_comm (xTrue xPred : ι → EuclideanSpace ℝ (Fin 4)) :
    jointAngleMAE coord xTrue xPred = jointAngleMAE coord xPred xTrue :=
  NeuralNetwork.meanAbsError_comm _ _

/-- Triangle inequality for `jointAngleMAE`. -/
theorem jointAngleMAE_triangle (xTrue xMid xPred : ι → EuclideanSpace ℝ (Fin 4)) :
    jointAngleMAE coord xTrue xPred ≤
      jointAngleMAE coord xTrue xMid + jointAngleMAE coord xMid xPred :=
  NeuralNetwork.meanAbsError_triangle _ _ _

/-- `jointAngleMAE coord xTrue xPred` vanishes iff the `coord` joint angle matches at every grid
point. -/
theorem jointAngleMAE_eq_zero_iff (xTrue xPred : ι → EuclideanSpace ℝ (Fin 4)) :
    jointAngleMAE coord xTrue xPred = 0 ↔
      ∀ i, (xTrue i).ofLp (Fin.castAdd 2 coord) = (xPred i).ofLp (Fin.castAdd 2 coord) := by
  rw [jointAngleMAE_def, NeuralNetwork.meanAbsError_eq_zero_iff, funext_iff]

end JointAngleMAE

end Papers.arxiv_2109_10793
