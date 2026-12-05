module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wing Tat Leung, Guang Lin, Zecheng Zhang,
   "NH-PINN: Neural homogenization based physics-informed neural network for multiscale
   problems", arXiv:2108.12942, https://arxiv.org/abs/2108.12942. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wing Tat Leung, Guang Lin, and Zecheng Zhang,
"NH-PINN: Neural homogenization based physics-informed neural network for multiscale problems"
("Neural homogenization and the physics-informed neural network for the multiscale problems"),
arXiv:2108.12942 (v1), https://arxiv.org/abs/2108.12942.
Original paper copyright (c) 2021 Wing Tat Leung, Guang Lin, and Zecheng Zhang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
formulations, derivations, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Physics-Informed Neural Networks and Periodic Oversampling for Multiscale Cell Problems

This module formalizes under standard Lean axioms the physics-informed neural network (PINN)
architectures, space-time initial-boundary collocation losses, and periodic oversampling theory of
Sections 2, 4, 4.1, and 5.2–5.4 of Wing Tat Leung, Guang Lin, and Zecheng Zhang, *NH-PINN: Neural
homogenization based physics-informed neural network for multiscale problems*
(`arXiv:2108.12942v1`):

1. **Four-layer `Real.tanh` architectures and scalar smoothness**: 1D realization
   `realizeScalar`, `C^k`/`C^∞` smoothness, and `[1, 64, 64, 64, 1]` (`8513` parameters) and
   `[2, 64, 64, 64, 1]` (`8577` parameters) architectures with inhabited witnesses.
2. **Space-time initial-boundary PINN loss**: `pinnInitialLoss`, nonnegativity, exact-zero iff,
   global `IsMinOn` optimality, and `(1/7) + (5/7) + (1/7) = 1`.
3. **Endpoint-only periodic PINN loss and derivative mismatch**: `periodicEndpointLoss`,
   `periodicPINNLoss`, and `exists_zero_periodicPINNLoss_deriv_ne` constructing
   `u(x) = (x - x₀)(x_t - x)` with `-u'' = 2` and zero `periodicPINNLoss` yet `u'(x₀) ≠ u'(x_t)`.
4. **Uniform mesh, periodic oversampling collars, step repair, derivative consistency, and 2D
   oversampling**: `uniformMeshStep`, `uniformMeshNode`, `oversampleLeftNode`,
   `oversampleRightNode`, `oversampleLeftInterior`, `oversampleRightInterior`, interior mesh
   wrap-around, unscaled-step counterexample on `[-π, π]`, centered-difference slope matching and
   `O(Δx)` endpoint-derivative bounds when `oversampledCollarLoss = 0`, and 2D tensor-grid
   oversampling `oversampledCollar2DLoss` on `[0, 1]^2`.

## Main declarations

- `realizeScalar`, `contDiff_realizeScalar`, `contDiff_realizeScalar_tanh`,
  `IsNHPINN1DArchitecture`, `IsNHPINN1DArchitecture.depth_eq`, `IsNHPINN1DArchitecture.inDim_eq`,
  `IsNHPINN1DArchitecture.outDim_eq`, `IsNHPINN1DArchitecture.hasPosDims`,
  `IsNHPINN1DArchitecture.paramCount_eq`, `nhpinn1DZeroNet`,
  `isNHPINN1DArchitecture_nhpinn1DZeroNet`, `IsNHPINN2DArchitecture`,
  `IsNHPINN2DArchitecture.depth_eq`, `IsNHPINN2DArchitecture.inDim_eq`,
  `IsNHPINN2DArchitecture.outDim_eq`, `IsNHPINN2DArchitecture.hasPosDims`,
  `IsNHPINN2DArchitecture.paramCount_eq`, `nhpinn2DZeroNet`,
  `isNHPINN2DArchitecture_nhpinn2DZeroNet`.
- `pinnInitialLoss`, `pinnInitialLoss_zero_initWeight`, `pinnInitialLoss_nonneg`,
  `pinnInitialLoss_eq_zero_iff`, `isMinOn_pinnInitialLoss_of_exact`,
  `reactionDiffusion_weights_sum_eq_one`.
- `periodicEndpointLoss`, `periodicEndpointLoss_eq_sq`, `periodicEndpointLoss_nonneg`,
  `periodicEndpointLoss_eq_zero_iff`, `periodicPINNLoss`, `periodicPINNLoss_nonneg`,
  `periodicPINNLoss_eq_zero_iff`, `isMinOn_periodicPINNLoss_of_exact`,
  `exists_zero_periodicPINNLoss_deriv_ne`.
- `uniformMeshStep`, `uniformMeshNode`, `oversampleLeftNode`, `oversampleRightNode`,
  `oversampleLeftInterior`, `oversampleRightInterior`, `oversampleLeftInterior_eq_uniformMeshNode`,
  `oversampleLeftInterior_mem_range`, `oversampleRightInterior_eq_uniformMeshNode`,
  `oversampleRightInterior_mem_range`, `unscaledMeshStep`, `unscaledRightWrappedZero`,
  `unscaledRightWrappedZero_eq_node_one_iff`, `sec41_line410_unscaled_step_notMem_mesh`,
  `oversampledCollarLoss`, `oversampledPeriodicPINNLoss`, `oversampledCollarLoss_nonneg`,
  `oversampledCollarLoss_eq_zero_of_periodic`, `oversampledCollarLoss_eq_zero_iff`,
  `oversampledPeriodicPINNLoss_eq_zero_iff`,
  `isMinOn_oversampledPeriodicPINNLoss_of_periodic_exact`,
  `centralDiff_endpoint_eq_of_oversampledCollarLoss_eq_zero`,
  `abs_deriv_endpoint_sub_le_of_oversampledCollarLoss_eq_zero`, `euclidPt2D`,
  `oversampledCollar2DLoss`, `oversampledCollar2DLoss_nonneg`,
  `oversampledCollar2DLoss_eq_zero_of_periodic`, `oversampledCollar2DLoss_eq_zero_iff`.

## Source correspondence

From `arXiv:2108.12942v1` (`main9.tex`):

- `\label{pinn_sec}`, `\label{pinn_pinn}` (Section 2, lines 171–183) and Section 5.4 (lines 750,
  822): `realizeScalar`, `contDiff_realizeScalar`, `contDiff_realizeScalar_tanh`,
  `pinnInitialLoss`, `pinnInitialLoss_nonneg`, `pinnInitialLoss_eq_zero_iff`,
  `isMinOn_pinnInitialLoss_of_exact`, `reactionDiffusion_weights_sum_eq_one`.
- `\label{pp_sec}` (Section 4, line 386) and Sections 5.2–5.4 (lines 521, 655, 754, 765):
  `IsNHPINN1DArchitecture`, `nhpinn1DZeroNet`, `isNHPINN1DArchitecture_nhpinn1DZeroNet`,
  `IsNHPINN2DArchitecture`, `nhpinn2DZeroNet`, `isNHPINN2DArchitecture_nhpinn2DZeroNet`.
- `\label{numerical_oversampling}`, `\label{numerical_pinn}` (Section 4.1, lines 401–427) and
  Section 5.2 (line 521): `periodicEndpointLoss`, `periodicPINNLoss`,
  `exists_zero_periodicPINNLoss_deriv_ne`, `uniformMeshStep`, `uniformMeshNode`,
  `oversampleLeftNode`, `oversampleRightNode`, `oversampleLeftInterior`,
  `oversampleRightInterior`, `oversampleLeftInterior_mem_range`,
  `oversampleRightInterior_mem_range`, `oversampledCollarLoss`, `oversampledPeriodicPINNLoss`,
  `centralDiff_endpoint_eq_of_oversampledCollarLoss_eq_zero`,
  `abs_deriv_endpoint_sub_le_of_oversampledCollarLoss_eq_zero`, `oversampledCollar2DLoss`.

## Formalization Notes

- **Section 4.1 (`\label{numerical_oversampling}`, line 410 of `arXiv:2108.12942v1`)**: For a
  general periodic interval `\Omega = [x_0, x_t]`, line 410 writes `\Delta x = 1 / (N_f - 1)`
  (unit-interval normalization) while stating on line 419 that `q_i^{left} + x_t - x_0` and
  `q_i^{right} - x_t + x_0` lie in the uniform mesh `\{p_j\}` on `[x_0, x_t]`. By
  `unscaledRightWrappedZero_eq_node_one_iff`, `x_0 + 1 / (N_f - 1)` equals node `p_1` if and only
  if `x_t - x_0 = 1`; on Section 5.4's periodic cell `[-\pi, \pi]` with `N_f = 101` (line 755),
  `sec41_line410_unscaled_step_notMem_mesh` proves `-\pi + 1 / 100 ∉ \{p_j\}`. Scaling by domain
  length via `uniformMeshStep x₀ x_t N_f = (x_t - x₀) / (N_f - 1)` restores exact interior mesh
  membership (`oversampleLeftInterior_mem_range`, `oversampleRightInterior_mem_range`).
-/

@[expose] public section

namespace Papers.arxiv_2108_12942

open NeuralNetwork

/-! ### 1. Paper Four-Layer `Real.tanh` Feedforward Architectures and Scalar Smoothness -/

section Architectures

/-- One-dimensional scalar realization `ℝ → ℝ` of an `ANN` with `Φ.inDim = 1` and `Φ.outDim = 1`. -/
def realizeScalar (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
    (x : ℝ) : ℝ :=
  Φ.realizeAt a hin hout (fun _ ↦ x) 0
lemma realizeScalar_def (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
    (x : ℝ) : realizeScalar Φ a hin hout x = Φ.realizeAt a hin hout (fun _ ↦ x) 0 := rfl
@[simp, grind =] lemma realizeScalar_apply (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 1)
    (hout : Φ.outDim = 1) (x : ℝ) :
    realizeScalar Φ a hin hout x = Φ.realizeAt a hin hout (fun _ ↦ x) 0 := rfl

/-- For every `C^k` activation `a : ℝ → ℝ`, `realizeScalar Φ a hin hout` is `ContDiff ℝ k`. -/
theorem contDiff_realizeScalar (Φ : ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    ContDiff ℝ k (realizeScalar Φ a hin hout) :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    ((Φ.contDiff_realizeAt ha hin hout).comp (contDiff_pi.mpr fun _ ↦ contDiff_id))

/-- Every `Real.tanh`-activated 1D scalar realization `realizeScalar Φ Real.tanh hin hout` is
smooth (`ContDiff ℝ k` for every `k : WithTop ℕ∞`). -/
theorem contDiff_realizeScalar_tanh (Φ : ANN) {k : WithTop ℕ∞}
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    ContDiff ℝ k (realizeScalar Φ Real.tanh hin hout) :=
  contDiff_realizeScalar Φ contDiff_tanh hin hout

/-- Four-layer `1 × 64 → 64 × 64 → 64 × 64 → 64 × 1` architecture (`[1, 64, 64, 64, 1]`). -/
def IsNHPINN1DArchitecture (Φ : ANN) : Prop := Φ.dims = [1, 64, 64, 64, 1]
lemma isNHPINN1DArchitecture_def (Φ : ANN) :
    IsNHPINN1DArchitecture Φ ↔ Φ.dims = [1, 64, 64, 64, 1] := Iff.rfl
@[simp, grind =] lemma isNHPINN1DArchitecture_iff (Φ : ANN) :
    IsNHPINN1DArchitecture Φ ↔ Φ.dims = [1, 64, 64, 64, 1] := Iff.rfl

/-- Explicit zero-parameterized 4-layer network with dimension tuple `[1, 64, 64, 64, 1]`. -/
def nhpinn1DZeroNet : ANN :=
  ⟨1, 1, ANNChain.cons (⟨0, 0⟩ : AffineLayer 1 64)
    (ANNChain.cons (⟨0, 0⟩ : AffineLayer 64 64)
      (ANNChain.cons (⟨0, 0⟩ : AffineLayer 64 64)
        (ANNChain.single (⟨0, 0⟩ : AffineLayer 64 1))))⟩

/-- `nhpinn1DZeroNet` inhabits `IsNHPINN1DArchitecture`. -/
theorem isNHPINN1DArchitecture_nhpinn1DZeroNet : IsNHPINN1DArchitecture nhpinn1DZeroNet := by
  rw [isNHPINN1DArchitecture_def]
  simp only [nhpinn1DZeroNet, ANN.dims_mk, ANNChain.dims_cons, ANNChain.dims_single]

namespace IsNHPINN1DArchitecture

/-- Every network satisfying `IsNHPINN1DArchitecture` has depth (`length`) equal to `4`. -/
theorem depth_eq {Φ : ANN} (h : IsNHPINN1DArchitecture Φ) : Φ.length = 4 := by
  rw [ANN.length_eq_of_dims_eq (h.trans isNHPINN1DArchitecture_nhpinn1DZeroNet.symm)]
  simp only [nhpinn1DZeroNet, ANN.length_mk, ANNChain.length_cons, ANNChain.length_single]

/-- Every network satisfying `IsNHPINN1DArchitecture` has input dimension `1`. -/
theorem inDim_eq {Φ : ANN} (h : IsNHPINN1DArchitecture Φ) : Φ.inDim = 1 :=
  ANN.inDim_eq_of_dims_eq (h.trans isNHPINN1DArchitecture_nhpinn1DZeroNet.symm)

/-- Every network satisfying `IsNHPINN1DArchitecture` has output dimension `1`. -/
theorem outDim_eq {Φ : ANN} (h : IsNHPINN1DArchitecture Φ) : Φ.outDim = 1 :=
  ANN.outDim_eq_of_dims_eq (h.trans isNHPINN1DArchitecture_nhpinn1DZeroNet.symm)

/-- Every network satisfying `IsNHPINN1DArchitecture` has strictly positive layer widths. -/
theorem hasPosDims {Φ : ANN} (h : IsNHPINN1DArchitecture Φ) : Φ.HasPosDims := by
  rw [ANN.hasPosDims_def, h]; simp

/-- Every network satisfying `IsNHPINN1DArchitecture` has `8513` trainable scalar parameters. -/
theorem paramCount_eq {Φ : ANN} (h : IsNHPINN1DArchitecture Φ) : Φ.paramCount = 8513 := by
  rw [ANN.paramCount_eq_of_dims_eq (h.trans isNHPINN1DArchitecture_nhpinn1DZeroNet.symm)]
  simp only [nhpinn1DZeroNet, ANN.paramCount_mk, ANNChain.paramCount_cons,
    ANNChain.paramCount_single]

end IsNHPINN1DArchitecture

/-- Four-layer `2 × 64 → 64 × 64 → 64 × 64 → 64 × 1` architecture (`[2, 64, 64, 64, 1]`). -/
def IsNHPINN2DArchitecture (Φ : ANN) : Prop := Φ.dims = [2, 64, 64, 64, 1]
lemma isNHPINN2DArchitecture_def (Φ : ANN) :
    IsNHPINN2DArchitecture Φ ↔ Φ.dims = [2, 64, 64, 64, 1] := Iff.rfl
@[simp, grind =] lemma isNHPINN2DArchitecture_iff (Φ : ANN) :
    IsNHPINN2DArchitecture Φ ↔ Φ.dims = [2, 64, 64, 64, 1] := Iff.rfl

/-- Explicit zero-parameterized 4-layer network with dimension tuple `[2, 64, 64, 64, 1]`. -/
def nhpinn2DZeroNet : ANN :=
  ⟨2, 1, ANNChain.cons (⟨0, 0⟩ : AffineLayer 2 64)
    (ANNChain.cons (⟨0, 0⟩ : AffineLayer 64 64)
      (ANNChain.cons (⟨0, 0⟩ : AffineLayer 64 64)
        (ANNChain.single (⟨0, 0⟩ : AffineLayer 64 1))))⟩

/-- `nhpinn2DZeroNet` inhabits `IsNHPINN2DArchitecture`. -/
theorem isNHPINN2DArchitecture_nhpinn2DZeroNet : IsNHPINN2DArchitecture nhpinn2DZeroNet := by
  rw [isNHPINN2DArchitecture_def]
  simp only [nhpinn2DZeroNet, ANN.dims_mk, ANNChain.dims_cons, ANNChain.dims_single]

namespace IsNHPINN2DArchitecture

/-- Every network satisfying `IsNHPINN2DArchitecture` has depth (`length`) equal to `4`. -/
theorem depth_eq {Φ : ANN} (h : IsNHPINN2DArchitecture Φ) : Φ.length = 4 := by
  rw [ANN.length_eq_of_dims_eq (h.trans isNHPINN2DArchitecture_nhpinn2DZeroNet.symm)]
  simp only [nhpinn2DZeroNet, ANN.length_mk, ANNChain.length_cons, ANNChain.length_single]

/-- Every network satisfying `IsNHPINN2DArchitecture` has input dimension `2`. -/
theorem inDim_eq {Φ : ANN} (h : IsNHPINN2DArchitecture Φ) : Φ.inDim = 2 :=
  ANN.inDim_eq_of_dims_eq (h.trans isNHPINN2DArchitecture_nhpinn2DZeroNet.symm)

/-- Every network satisfying `IsNHPINN2DArchitecture` has output dimension `1`. -/
theorem outDim_eq {Φ : ANN} (h : IsNHPINN2DArchitecture Φ) : Φ.outDim = 1 :=
  ANN.outDim_eq_of_dims_eq (h.trans isNHPINN2DArchitecture_nhpinn2DZeroNet.symm)

/-- Every network satisfying `IsNHPINN2DArchitecture` has strictly positive layer widths. -/
theorem hasPosDims {Φ : ANN} (h : IsNHPINN2DArchitecture Φ) : Φ.HasPosDims := by
  rw [ANN.hasPosDims_def, h]; simp

/-- Every network satisfying `IsNHPINN2DArchitecture` has `8577` trainable scalar parameters. -/
theorem paramCount_eq {Φ : ANN} (h : IsNHPINN2DArchitecture Φ) : Φ.paramCount = 8577 := by
  rw [ANN.paramCount_eq_of_dims_eq (h.trans isNHPINN2DArchitecture_nhpinn2DZeroNet.symm)]
  simp only [nhpinn2DZeroNet, ANN.paramCount_mk, ANNChain.paramCount_cons,
    ANNChain.paramCount_single]

end IsNHPINN2DArchitecture

end Architectures

/-! ### 2. Space-Time Initial-Boundary PINN Loss -/

section InitialBoundarySeminormed

variable {X Y W B I : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup B]
  [SeminormedAddCommGroup I] {ι_p ι_b ι_i : Type*} [Fintype ι_p] [Fintype ι_b] [Fintype ι_i]

/-- Weighted space-time PINN collocation loss combining `pinnLoss` with an initial-condition trace
penalty `w_i * boundaryLoss I_op I_init pts_i u`. On an empty initial grid (`IsEmpty ι_i`), real
division totalizes the initial term to `0`. -/
noncomputable def pinnInitialLoss (w_p w_b w_i : ℝ) (D : (X → Y) → X → W) (f : X → W)
    (B_op : (X → Y) → X → B) (b : X → B) (I_op : (X → Y) → X → I) (I_init : X → I)
    (pts_p : ι_p → X) (pts_b : ι_b → X) (pts_i : ι_i → X) (u : X → Y) : ℝ :=
  pinnLoss w_p w_b D f B_op b pts_p pts_b u + w_i * boundaryLoss I_op I_init pts_i u
lemma pinnInitialLoss_def (w_p w_b w_i : ℝ) (D : (X → Y) → X → W) (f : X → W)
    (B_op : (X → Y) → X → B) (b : X → B) (I_op : (X → Y) → X → I) (I_init : X → I)
    (pts_p : ι_p → X) (pts_b : ι_b → X) (pts_i : ι_i → X) (u : X → Y) :
    pinnInitialLoss w_p w_b w_i D f B_op b I_op I_init pts_p pts_b pts_i u =
      pinnLoss w_p w_b D f B_op b pts_p pts_b u + w_i * boundaryLoss I_op I_init pts_i u := rfl

/-- When `w_i = 0`, `pinnInitialLoss` reduces to `pinnLoss`. -/
@[simp, grind =]
theorem pinnInitialLoss_zero_initWeight (w_p w_b : ℝ) (D : (X → Y) → X → W) (f : X → W)
    (B_op : (X → Y) → X → B) (b : X → B) (I_op : (X → Y) → X → I) (I_init : X → I)
    (pts_p : ι_p → X) (pts_b : ι_b → X) (pts_i : ι_i → X) (u : X → Y) :
    pinnInitialLoss w_p w_b 0 D f B_op b I_op I_init pts_p pts_b pts_i u =
      pinnLoss w_p w_b D f B_op b pts_p pts_b u := by simp [pinnInitialLoss_def]

/-- `pinnInitialLoss` is nonnegative whenever `0 ≤ w_p`, `0 ≤ w_b`, and `0 ≤ w_i`. -/
theorem pinnInitialLoss_nonneg {w_p w_b w_i : ℝ} (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwi : 0 ≤ w_i)
    (D : (X → Y) → X → W) (f : X → W) (B_op : (X → Y) → X → B) (b : X → B)
    (I_op : (X → Y) → X → I) (I_init : X → I)
    (pts_p : ι_p → X) (pts_b : ι_b → X) (pts_i : ι_i → X) (u : X → Y) :
    0 ≤ pinnInitialLoss w_p w_b w_i D f B_op b I_op I_init pts_p pts_b pts_i u :=
  add_nonneg (pinnLoss_nonneg hwp hwb D f B_op b pts_p pts_b u)
    (mul_nonneg hwi (boundaryLoss_nonneg I_op I_init pts_i u))

/-- Global optimality of exact solutions for `pinnInitialLoss` over `Set.univ`. -/
theorem isMinOn_pinnInitialLoss_of_exact {w_p w_b w_i : ℝ}
    (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwi : 0 ≤ w_i) (D : (X → Y) → X → W) (f : X → W)
    (B_op : (X → Y) → X → B) (b : X → B) (I_op : (X → Y) → X → I) (I_init : X → I)
    (pts_p : ι_p → X) (pts_b : ι_b → X) (pts_i : ι_i → X) {u : X → Y}
    (hp : ∀ i, D u (pts_p i) = f (pts_p i)) (hb : ∀ j, B_op u (pts_b j) = b (pts_b j))
    (hi : ∀ k, I_op u (pts_i k) = I_init (pts_i k)) :
    IsMinOn (pinnInitialLoss w_p w_b w_i D f B_op b I_op I_init pts_p pts_b pts_i) Set.univ u := by
  intro v _
  have hu : pinnInitialLoss w_p w_b w_i D f B_op b I_op I_init pts_p pts_b pts_i u = 0 := by
    rw [pinnInitialLoss_def, pinnLoss_def, physicsLoss_eq_zero_of_exact D f pts_p hp,
      boundaryLoss_eq_zero_of_exact B_op b pts_b hb,
      boundaryLoss_eq_zero_of_exact I_op I_init pts_i hi]; ring
  rw [hu]; exact pinnInitialLoss_nonneg hwp hwb hwi D f B_op b I_op I_init pts_p pts_b pts_i v

end InitialBoundarySeminormed

section InitialBoundaryNormed

variable {X Y W B I : Type*} [NormedAddCommGroup W] [NormedAddCommGroup B] [NormedAddCommGroup I]
  {ι_p ι_b ι_i : Type*} [Fintype ι_p] [Fintype ι_b] [Fintype ι_i]
  [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_i]

/-- With `w_p, w_b, w_i > 0` on nonempty grids in normed spaces, `pinnInitialLoss` vanishes if and
only if the PDE, boundary condition, and initial condition hold at all sampled points. -/
theorem pinnInitialLoss_eq_zero_iff {w_p w_b w_i : ℝ}
    (hwp : 0 < w_p) (hwb : 0 < w_b) (hwi : 0 < w_i) (D : (X → Y) → X → W) (f : X → W)
    (B_op : (X → Y) → X → B) (b : X → B) (I_op : (X → Y) → X → I) (I_init : X → I)
    (pts_p : ι_p → X) (pts_b : ι_b → X) (pts_i : ι_i → X) (u : X → Y) :
    pinnInitialLoss w_p w_b w_i D f B_op b I_op I_init pts_p pts_b pts_i u = 0 ↔
      (∀ i, D u (pts_p i) = f (pts_p i)) ∧ (∀ j, B_op u (pts_b j) = b (pts_b j)) ∧
      (∀ k, I_op u (pts_i k) = I_init (pts_i k)) := by
  rw [pinnInitialLoss_def,
    add_eq_zero_iff_of_nonneg (pinnLoss_nonneg hwp.le hwb.le D f B_op b pts_p pts_b u)
      (mul_nonneg hwi.le (boundaryLoss_nonneg I_op I_init pts_i u)),
    mul_eq_zero, or_iff_right hwi.ne', pinnLoss_eq_zero_iff hwp hwb, boundaryLoss_eq_zero_iff,
    and_assoc]

end InitialBoundaryNormed

/-- The reaction-diffusion loss weights `(1/7, 5/7, 1/7)` are strictly positive and sum to `1`. -/
theorem reactionDiffusion_weights_sum_eq_one :
    (0 : ℝ) < 1 / 7 ∧ (0 : ℝ) < 5 / 7 ∧ (1 / 7 : ℝ) + 5 / 7 + 1 / 7 = 1 := by norm_num

/-! ### 3. Endpoint-Only Periodic PINN Loss and Non-Periodicity Derivative Mismatch -/

section EndpointPeriodicPINN

/-- Two-endpoint periodic boundary loss `((u x₀ - u x_t)^2 + (u x₀ - u x_t)^2) / 2` matching
`(1 / 2) ∑_{i=1}^2 |u(q_1) - u(q_2)|^2` on `[x₀, x_t]` with `q_1 = x₀` and `q_2 = x_t`. -/
noncomputable def periodicEndpointLoss (x₀ x_t : ℝ) (u : ℝ → ℝ) : ℝ :=
  ((u x₀ - u x_t) ^ 2 + (u x₀ - u x_t) ^ 2) / 2
lemma periodicEndpointLoss_def (x₀ x_t : ℝ) (u : ℝ → ℝ) :
    periodicEndpointLoss x₀ x_t u = ((u x₀ - u x_t) ^ 2 + (u x₀ - u x_t) ^ 2) / 2 := rfl

/-- Simplification of `periodicEndpointLoss x₀ x_t u` to `(u x₀ - u x_t)^2`. -/
@[simp, grind =]
theorem periodicEndpointLoss_eq_sq (x₀ x_t : ℝ) (u : ℝ → ℝ) :
    periodicEndpointLoss x₀ x_t u = (u x₀ - u x_t) ^ 2 := by rw [periodicEndpointLoss_def]; ring

/-- `periodicEndpointLoss` is always nonnegative. -/
theorem periodicEndpointLoss_nonneg (x₀ x_t : ℝ) (u : ℝ → ℝ) :
    0 ≤ periodicEndpointLoss x₀ x_t u := by rw [periodicEndpointLoss_eq_sq]; exact sq_nonneg _

/-- `periodicEndpointLoss x₀ x_t u` vanishes if and only if `u x₀ = u x_t`. -/
theorem periodicEndpointLoss_eq_zero_iff (x₀ x_t : ℝ) (u : ℝ → ℝ) :
    periodicEndpointLoss x₀ x_t u = 0 ↔ u x₀ = u x_t := by
  rw [periodicEndpointLoss_eq_sq, sq_eq_zero_iff, sub_eq_zero]

/-- Any `(x_t - x₀)`-periodic function has zero `periodicEndpointLoss` on `[x₀, x_t]`. -/
theorem periodicEndpointLoss_eq_zero_of_periodic {x₀ x_t : ℝ} {u : ℝ → ℝ}
    (hper : Function.Periodic u (x_t - x₀)) : periodicEndpointLoss x₀ x_t u = 0 := by
  rw [periodicEndpointLoss_eq_zero_iff]
  have h := hper x₀; rw [add_sub_cancel] at h; exact h.symm

section PeriodicSeminormed

variable {W : Type*} [SeminormedAddCommGroup W] {ι_p : Type*} [Fintype ι_p]

/-- Standard 1D periodic PINN objective `w₁ * physicsLoss + w₂ * periodicEndpointLoss`. -/
noncomputable def periodicPINNLoss (w₁ w₂ : ℝ)
    (D : (ℝ → ℝ) → ℝ → W) (f : ℝ → W) (pts_p : ι_p → ℝ) (x₀ x_t : ℝ) (u : ℝ → ℝ) : ℝ :=
  w₁ * physicsLoss D f pts_p u + w₂ * periodicEndpointLoss x₀ x_t u
lemma periodicPINNLoss_def (w₁ w₂ : ℝ)
    (D : (ℝ → ℝ) → ℝ → W) (f : ℝ → W) (pts_p : ι_p → ℝ) (x₀ x_t : ℝ) (u : ℝ → ℝ) :
    periodicPINNLoss w₁ w₂ D f pts_p x₀ x_t u =
      w₁ * physicsLoss D f pts_p u + w₂ * periodicEndpointLoss x₀ x_t u := rfl

/-- `periodicPINNLoss` is nonnegative whenever `0 ≤ w₁` and `0 ≤ w₂`. -/
theorem periodicPINNLoss_nonneg {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (D : (ℝ → ℝ) → ℝ → W) (f : ℝ → W) (pts_p : ι_p → ℝ) (x₀ x_t : ℝ) (u : ℝ → ℝ) :
    0 ≤ periodicPINNLoss w₁ w₂ D f pts_p x₀ x_t u :=
  add_nonneg (mul_nonneg hw₁ (physicsLoss_nonneg D f pts_p u))
    (mul_nonneg hw₂ (periodicEndpointLoss_nonneg x₀ x_t u))

/-- Global optimality of solutions matching `D u = f` on `pts_p` and `u x₀ = u x_t`. -/
theorem isMinOn_periodicPINNLoss_of_exact {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (D : (ℝ → ℝ) → ℝ → W) (f : ℝ → W) (pts_p : ι_p → ℝ) (x₀ x_t : ℝ) {u : ℝ → ℝ}
    (hp : ∀ i, D u (pts_p i) = f (pts_p i)) (hb : u x₀ = u x_t) :
    IsMinOn (periodicPINNLoss w₁ w₂ D f pts_p x₀ x_t) Set.univ u := by
  intro v _
  have hu : periodicPINNLoss w₁ w₂ D f pts_p x₀ x_t u = 0 := by
    rw [periodicPINNLoss_def, physicsLoss_eq_zero_of_exact D f pts_p hp,
      (periodicEndpointLoss_eq_zero_iff x₀ x_t u).mpr hb, mul_zero, mul_zero, add_zero]
  rw [hu]; exact periodicPINNLoss_nonneg hw₁ hw₂ D f pts_p x₀ x_t v

end PeriodicSeminormed

section PeriodicNormed

variable {W : Type*} [NormedAddCommGroup W] {ι_p : Type*} [Fintype ι_p] [Nonempty ι_p]

/-- On a nonempty collocation grid with `0 < w₁` and `0 < w₂`, `periodicPINNLoss` vanishes if and
only if the PDE residual vanishes on `pts_p` and `u x₀ = u x_t`. -/
theorem periodicPINNLoss_eq_zero_iff {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (D : (ℝ → ℝ) → ℝ → W) (f : ℝ → W) (pts_p : ι_p → ℝ) (x₀ x_t : ℝ) (u : ℝ → ℝ) :
    periodicPINNLoss w₁ w₂ D f pts_p x₀ x_t u = 0 ↔
      (∀ i, D u (pts_p i) = f (pts_p i)) ∧ u x₀ = u x_t := by
  rw [periodicPINNLoss_def,
    add_eq_zero_iff_of_nonneg (mul_nonneg hw₁.le (physicsLoss_nonneg D f pts_p u))
      (mul_nonneg hw₂.le (periodicEndpointLoss_nonneg x₀ x_t u)),
    mul_eq_zero, mul_eq_zero, or_iff_right hw₁.ne', or_iff_right hw₂.ne',
    physicsLoss_eq_zero_iff, periodicEndpointLoss_eq_zero_iff]

end PeriodicNormed

/-- Insufficiency of endpoint-only value matching for `C^1`-periodicity: for any `x₀ < x_t`,
weights `w₁, w₂`, and finite collocation grid `pts_p`, `u(x) = (x - x₀)(x_t - x)` is smooth,
solves `-u'' = 2` everywhere, and achieves zero `periodicPINNLoss`, yet `u'(x₀) ≠ u'(x_t)`. -/
theorem exists_zero_periodicPINNLoss_deriv_ne {ι_p : Type*} [Fintype ι_p]
    {x₀ x_t : ℝ} (hx : x₀ < x_t) (w₁ w₂ : ℝ) (pts_p : ι_p → ℝ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ⊤ u ∧ (∀ x, -deriv (deriv u) x = 2) ∧ u x₀ = u x_t ∧
      periodicPINNLoss w₁ w₂ (fun v x ↦ -deriv (deriv v) x) (fun _ ↦ (2 : ℝ)) pts_p x₀ x_t u = 0 ∧
      deriv u x₀ ≠ deriv u x_t := by
  let u : ℝ → ℝ := fun x ↦ (x - x₀) * (x_t - x)
  have hderiv1 : ∀ x : ℝ, HasDerivAt u (x₀ + x_t - 2 * x) x := fun x ↦
    (((hasDerivAt_id' x).sub_const x₀).mul
      ((hasDerivAt_const x x_t).sub (hasDerivAt_id' x))).congr_deriv (by dsimp; ring)
  have hdu : deriv u = fun x ↦ x₀ + x_t - 2 * x := funext fun x ↦ (hderiv1 x).deriv
  have hderiv2 : ∀ x : ℝ, deriv (deriv u) x = -2 := fun x ↦ by
    rw [hdu]
    exact (((hasDerivAt_const x (x₀ + x_t)).sub
      ((hasDerivAt_id' x).const_mul (2 : ℝ))).congr_deriv (by ring)).deriv
  have hpde : ∀ x : ℝ, -deriv (deriv u) x = 2 := fun x ↦ by rw [hderiv2 x]; norm_num
  have hend : u x₀ = u x_t := by dsimp [u]; ring
  refine ⟨u, (contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id),
    hpde, hend, ?_, by rw [hdu]; dsimp only; linarith⟩
  rw [periodicPINNLoss_def,
    physicsLoss_eq_zero_of_exact (fun v x ↦ -deriv (deriv v) x) (fun _ ↦ (2 : ℝ)) pts_p
      (fun i ↦ hpde (pts_p i)),
    (periodicEndpointLoss_eq_zero_iff x₀ x_t u).mpr hend, mul_zero, mul_zero, add_zero]

end EndpointPeriodicPINN

/-! ### 4. Uniform Mesh, Periodic Oversampling Stencil, Step Repair, and Derivative Consistency -/

section Oversampling1D

/-- Domain-scaled uniform mesh spacing `(x_t - x₀) / (N_f - 1)` on `[x₀, x_t]`. For `N_f ≤ 1`,
real division by `0` totalizes this step to `0`; nondegenerate meshes require `2 ≤ N_f`. -/
noncomputable def uniformMeshStep (x₀ x_t : ℝ) (N_f : ℕ) : ℝ := (x_t - x₀) / ((N_f - 1 : ℕ) : ℝ)
lemma uniformMeshStep_def (x₀ x_t : ℝ) (N_f : ℕ) :
    uniformMeshStep x₀ x_t N_f = (x_t - x₀) / ((N_f - 1 : ℕ) : ℝ) := rfl

/-- For `x₀ < x_t` and `2 ≤ N_f`, `uniformMeshStep x₀ x_t N_f` is strictly positive. -/
theorem uniformMeshStep_pos {x₀ x_t : ℝ} {N_f : ℕ} (hx : x₀ < x_t) (hNf : 2 ≤ N_f) :
    0 < uniformMeshStep x₀ x_t N_f :=
  div_pos (sub_pos.mpr hx) (by exact_mod_cast (show 0 < N_f - 1 by omega))

theorem uniformMeshStep_nonneg {x₀ x_t : ℝ} (hx : x₀ ≤ x_t) (N_f : ℕ) :
    0 ≤ uniformMeshStep x₀ x_t N_f :=
  div_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg _)

/-- The `j`-th node `x₀ + j * Δx` (`j : Fin N_f`) of the uniform collocation mesh on `[x₀, x_t]`. -/
noncomputable def uniformMeshNode (x₀ x_t : ℝ) (N_f : ℕ) (j : Fin N_f) : ℝ :=
  x₀ + (j.val : ℝ) * uniformMeshStep x₀ x_t N_f
lemma uniformMeshNode_def (x₀ x_t : ℝ) (N_f : ℕ) (j : Fin N_f) :
    uniformMeshNode x₀ x_t N_f j = x₀ + (j.val : ℝ) * uniformMeshStep x₀ x_t N_f := rfl

/-- The initial uniform mesh node `j = 0` equals `x₀`. -/
@[simp, grind =]
theorem uniformMeshNode_zero (x₀ x_t : ℝ) {N_f : ℕ} (hNf : 0 < N_f) :
    uniformMeshNode x₀ x_t N_f ⟨0, hNf⟩ = x₀ := by simp [uniformMeshNode_def]

/-- For `2 ≤ N_f`, the final uniform mesh node `j = N_f - 1` equals `x_t`. -/
theorem uniformMeshNode_last (x₀ x_t : ℝ) {N_f : ℕ} (hNf : 2 ≤ N_f) :
    uniformMeshNode x₀ x_t N_f ⟨N_f - 1, by omega⟩ = x_t := by
  rw [uniformMeshNode_def, uniformMeshStep_def]
  have hne : ((N_f - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N_f - 1 ≠ 0 by omega)
  dsimp only; rw [mul_div_cancel₀ _ hne]; ring

/-- Consecutive uniform mesh nodes are separated by `uniformMeshStep x₀ x_t N_f`. -/
theorem uniformMeshNode_succ_sub (x₀ x_t : ℝ) {N_f : ℕ} (j : ℕ) (hj : j + 1 < N_f) :
    uniformMeshNode x₀ x_t N_f ⟨j + 1, hj⟩ - uniformMeshNode x₀ x_t N_f ⟨j, by omega⟩ =
      uniformMeshStep x₀ x_t N_f := by
  rw [uniformMeshNode_def, uniformMeshNode_def]; dsimp only; push_cast; ring

/-- For `x₀ < x_t` and `2 ≤ N_f`, `uniformMeshNode x₀ x_t N_f` is strictly increasing. -/
theorem uniformMeshNode_strictMono {x₀ x_t : ℝ} {N_f : ℕ} (hx : x₀ < x_t) (hNf : 2 ≤ N_f) :
    StrictMono (uniformMeshNode x₀ x_t N_f) := fun i j hij ↦ by
  rw [uniformMeshNode_def, uniformMeshNode_def]
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij : (i.val : ℝ) < (j.val : ℝ))
    (uniformMeshStep_pos hx hNf)]

/-- Every uniform mesh node for `2 ≤ N_f` and `x₀ ≤ x_t` belongs to `Set.Icc x₀ x_t`. -/
theorem uniformMeshNode_mem_Icc {x₀ x_t : ℝ} {N_f : ℕ} (hx : x₀ ≤ x_t) (hNf : 2 ≤ N_f)
    (j : Fin N_f) : uniformMeshNode x₀ x_t N_f j ∈ Set.Icc x₀ x_t := by
  have hstep : 0 ≤ uniformMeshStep x₀ x_t N_f := uniformMeshStep_nonneg hx N_f
  refine ⟨by rw [uniformMeshNode_def]; linarith [mul_nonneg (Nat.cast_nonneg j.val) hstep], ?_⟩
  have hlast := uniformMeshNode_last x₀ x_t hNf
  rw [uniformMeshNode_def] at hlast ⊢; dsimp only at hlast
  have hj : (j.val : ℝ) ≤ ((N_f - 1 : ℕ) : ℝ) := by exact_mod_cast (show j.val ≤ N_f - 1 by omega)
  linarith [mul_le_mul_of_nonneg_right hj hstep]

/-- Left exterior oversampling node `q_i^{left} = x₀ - (N_o - i) * Δx` (`i : Fin N_o`). -/
noncomputable def oversampleLeftNode (x₀ x_t : ℝ) (N_f N_o : ℕ) (i : Fin N_o) : ℝ :=
  x₀ - ((N_o - i.val : ℕ) : ℝ) * uniformMeshStep x₀ x_t N_f
lemma oversampleLeftNode_def (x₀ x_t : ℝ) (N_f N_o : ℕ) (i : Fin N_o) :
    oversampleLeftNode x₀ x_t N_f N_o i =
      x₀ - ((N_o - i.val : ℕ) : ℝ) * uniformMeshStep x₀ x_t N_f := rfl

/-- Right exterior oversampling node `q_i^{right} = x_t + (i + 1) * Δx` (`i : Fin N_o`). -/
noncomputable def oversampleRightNode (x₀ x_t : ℝ) (N_f : ℕ) {N_o : ℕ} (i : Fin N_o) : ℝ :=
  x_t + ((i.val + 1 : ℕ) : ℝ) * uniformMeshStep x₀ x_t N_f
lemma oversampleRightNode_def (x₀ x_t : ℝ) (N_f : ℕ) {N_o : ℕ} (i : Fin N_o) :
    oversampleRightNode x₀ x_t N_f i =
      x_t + ((i.val + 1 : ℕ) : ℝ) * uniformMeshStep x₀ x_t N_f := rfl

/-- Period-shifted interior partner `p_i^{left} = q_i^{left} + (x_t - x₀)`. -/
noncomputable def oversampleLeftInterior (x₀ x_t : ℝ) (N_f N_o : ℕ) (i : Fin N_o) : ℝ :=
  oversampleLeftNode x₀ x_t N_f N_o i + (x_t - x₀)
lemma oversampleLeftInterior_def (x₀ x_t : ℝ) (N_f N_o : ℕ) (i : Fin N_o) :
    oversampleLeftInterior x₀ x_t N_f N_o i =
      oversampleLeftNode x₀ x_t N_f N_o i + (x_t - x₀) := rfl

/-- Period-shifted interior partner `p_i^{right} = q_i^{right} - (x_t - x₀)`. -/
noncomputable def oversampleRightInterior (x₀ x_t : ℝ) (N_f : ℕ) {N_o : ℕ} (i : Fin N_o) : ℝ :=
  oversampleRightNode x₀ x_t N_f i - (x_t - x₀)
lemma oversampleRightInterior_def (x₀ x_t : ℝ) (N_f : ℕ) {N_o : ℕ} (i : Fin N_o) :
    oversampleRightInterior x₀ x_t N_f i =
      oversampleRightNode x₀ x_t N_f i - (x_t - x₀) := rfl

/-- Uniform spacing `q_{i+1}^{left} - q_i^{left} = Δx` of the left oversampling layer. -/
theorem oversampleLeftNode_succ_sub (x₀ x_t : ℝ) (N_f N_o : ℕ) (i : ℕ) (hi : i + 1 < N_o) :
    oversampleLeftNode x₀ x_t N_f N_o ⟨i + 1, hi⟩ -
        oversampleLeftNode x₀ x_t N_f N_o ⟨i, by omega⟩ = uniformMeshStep x₀ x_t N_f := by
  rw [oversampleLeftNode_def, oversampleLeftNode_def]
  have hsub : (N_o - i : ℕ) = (N_o - (i + 1)) + 1 := by omega
  dsimp only; rw [hsub]; push_cast; ring

/-- Uniform spacing `q_{i+1}^{right} - q_i^{right} = Δx` of the right oversampling layer. -/
theorem oversampleRightNode_succ_sub (x₀ x_t : ℝ) (N_f : ℕ) {N_o : ℕ} (i : ℕ) (hi : i + 1 < N_o) :
    oversampleRightNode x₀ x_t N_f ⟨i + 1, hi⟩ -
        oversampleRightNode x₀ x_t N_f (⟨i, by omega⟩ : Fin N_o) = uniformMeshStep x₀ x_t N_f := by
  rw [oversampleRightNode_def, oversampleRightNode_def]; dsimp only; push_cast; ring

/-- Left oversampling anchor identity `q_{N_o - 1}^{left} + x_t - x₀ = x_t - Δx` for `1 ≤ N_o`. -/
theorem oversampleLeftNode_last_add (x₀ x_t : ℝ) (N_f : ℕ) {N_o : ℕ} (hNo : 1 ≤ N_o) :
    oversampleLeftNode x₀ x_t N_f N_o ⟨N_o - 1, by omega⟩ + x_t - x₀ =
      x_t - uniformMeshStep x₀ x_t N_f := by
  rw [oversampleLeftNode_def]
  have h1 : (N_o - (N_o - 1) : ℕ) = 1 := by omega
  dsimp only; rw [h1]; push_cast; ring

/-- Right oversampling anchor identity `q_0^{right} - (x_t - x₀) = x₀ + Δx` for `1 ≤ N_o`. -/
theorem oversampleRightNode_zero_sub (x₀ x_t : ℝ) (N_f : ℕ) {N_o : ℕ} (hNo : 1 ≤ N_o) :
    oversampleRightNode x₀ x_t N_f (⟨0, by omega⟩ : Fin N_o) - (x_t - x₀) =
      x₀ + uniformMeshStep x₀ x_t N_f := by
  rw [oversampleRightNode_def]; dsimp only; push_cast; ring

/-- Every left oversampling node lies strictly left of `x₀` when `x₀ < x_t` and `2 ≤ N_f`. -/
theorem oversampleLeftNode_lt {x₀ x_t : ℝ} {N_f N_o : ℕ} (hx : x₀ < x_t) (hNf : 2 ≤ N_f)
    (i : Fin N_o) : oversampleLeftNode x₀ x_t N_f N_o i < x₀ := by
  rw [oversampleLeftNode_def]
  linarith [mul_pos (by exact_mod_cast (show 0 < N_o - i.val by omega) :
    (0 : ℝ) < ((N_o - i.val : ℕ) : ℝ)) (uniformMeshStep_pos hx hNf)]

/-- Every right oversampling node lies strictly right of `x_t` when `x₀ < x_t` and `2 ≤ N_f`. -/
theorem lt_oversampleRightNode {x₀ x_t : ℝ} {N_f N_o : ℕ} (hx : x₀ < x_t) (hNf : 2 ≤ N_f)
    (i : Fin N_o) : x_t < oversampleRightNode x₀ x_t N_f i := by
  rw [oversampleRightNode_def]
  linarith [mul_pos (by exact_mod_cast Nat.succ_pos i.val : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ))
    (uniformMeshStep_pos hx hNf)]

/-- Exact interior wrap-around formula for the left oversampling collar (`N_o + 2 < N_f`). -/
theorem oversampleLeftInterior_eq_uniformMeshNode (x₀ x_t : ℝ) {N_f N_o : ℕ}
    (hNoNf : N_o + 2 < N_f) (i : Fin N_o) : oversampleLeftInterior x₀ x_t N_f N_o i =
      uniformMeshNode x₀ x_t N_f ⟨N_f - 1 - N_o + i.val, by omega⟩ := by
  rw [oversampleLeftInterior_def, oversampleLeftNode_def, uniformMeshNode_def]; dsimp only
  have hne : ((N_f - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N_f - 1 ≠ 0 by omega)
  have hspan : x_t - x₀ = ((N_f - 1 : ℕ) : ℝ) * uniformMeshStep x₀ x_t N_f := by
    rw [uniformMeshStep_def, mul_div_cancel₀ _ hne]
  have hidx : ((N_f - 1 - N_o + i.val : ℕ) : ℝ) + ((N_o - i.val : ℕ) : ℝ) = ((N_f - 1 : ℕ) : ℝ) :=
    by exact_mod_cast (show (N_f - 1 - N_o + i.val) + (N_o - i.val) = N_f - 1 by omega)
  rw [hspan, ← hidx]; ring

/-- Every shifted left oversampling point `p_i^{left}` belongs to the uniform mesh. -/
theorem oversampleLeftInterior_mem_range (x₀ x_t : ℝ) {N_f N_o : ℕ}
    (hNoNf : N_o + 2 < N_f) (i : Fin N_o) :
    oversampleLeftInterior x₀ x_t N_f N_o i ∈ Set.range (uniformMeshNode x₀ x_t N_f) :=
  ⟨⟨N_f - 1 - N_o + i.val, by omega⟩,
    (oversampleLeftInterior_eq_uniformMeshNode x₀ x_t hNoNf i).symm⟩

/-- Exact interior wrap-around formula for the right oversampling collar (`N_o + 2 < N_f`). -/
theorem oversampleRightInterior_eq_uniformMeshNode (x₀ x_t : ℝ) {N_f N_o : ℕ}
    (hNoNf : N_o + 2 < N_f) (i : Fin N_o) : oversampleRightInterior x₀ x_t N_f i =
      uniformMeshNode x₀ x_t N_f ⟨i.val + 1, by omega⟩ := by
  rw [oversampleRightInterior_def, oversampleRightNode_def, uniformMeshNode_def]; dsimp only; ring

/-- Every shifted right oversampling point `p_i^{right}` belongs to the uniform mesh. -/
theorem oversampleRightInterior_mem_range (x₀ x_t : ℝ) {N_f N_o : ℕ}
    (hNoNf : N_o + 2 < N_f) (i : Fin N_o) :
    oversampleRightInterior x₀ x_t N_f i ∈ Set.range (uniformMeshNode x₀ x_t N_f) :=
  ⟨⟨i.val + 1, by omega⟩, (oversampleRightInterior_eq_uniformMeshNode x₀ x_t hNoNf i).symm⟩

/-! #### Unscaled Unit-Step Discrepancy on Non-Unit Periodic Domains -/

/-- Unscaled unit-domain step `1 / (N_f - 1)`. -/
noncomputable def unscaledMeshStep (N_f : ℕ) : ℝ := 1 / ((N_f - 1 : ℕ) : ℝ)
lemma unscaledMeshStep_def (N_f : ℕ) : unscaledMeshStep N_f = 1 / ((N_f - 1 : ℕ) : ℝ) := rfl

/-- First wrapped right oversampling location `x₀ + 1 / (N_f - 1)` under `unscaledMeshStep`. -/
noncomputable def unscaledRightWrappedZero (x₀ : ℝ) (N_f : ℕ) : ℝ := x₀ + unscaledMeshStep N_f
lemma unscaledRightWrappedZero_def (x₀ : ℝ) (N_f : ℕ) :
    unscaledRightWrappedZero x₀ N_f = x₀ + unscaledMeshStep N_f := rfl

/-- For `3 ≤ N_f`, `unscaledRightWrappedZero x₀ N_f` equals mesh node `1` on `[x₀, x_t]` if and
only if `x_t - x₀ = 1`. -/
theorem unscaledRightWrappedZero_eq_node_one_iff (x₀ x_t : ℝ) {N_f : ℕ} (hNf : 3 ≤ N_f) :
    unscaledRightWrappedZero x₀ N_f = uniformMeshNode x₀ x_t N_f ⟨1, by omega⟩ ↔ x_t - x₀ = 1 := by
  rw [unscaledRightWrappedZero_def, unscaledMeshStep_def, uniformMeshNode_def, uniformMeshStep_def]
  dsimp only
  have hne : ((N_f - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N_f - 1 ≠ 0 by omega)
  refine ⟨fun h ↦ ((div_left_inj₀ hne).mp (by linarith)).symm, fun hlen ↦ by rw [hlen]; ring⟩

/-- Concrete counterexample on `[-π, π]` with `N_f = 101`: `-π + 1 / 100` does not belong to
`Set.range (uniformMeshNode (-π) π 101)`. -/
theorem sec41_line410_unscaled_step_notMem_mesh :
    unscaledRightWrappedZero (-Real.pi) 101 ∉
      Set.range (uniformMeshNode (-Real.pi) Real.pi 101) := by
  rintro ⟨j, hj⟩
  rw [uniformMeshNode_def, uniformMeshStep_def, unscaledRightWrappedZero_def,
    unscaledMeshStep_def] at hj
  norm_num at hj
  have hmul : (j.val : ℝ) * (2 * Real.pi) = 1 := by linarith
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · rw [hj0] at hmul; norm_num at hmul
  · nlinarith [Real.pi_gt_three, (by exact_mod_cast hjpos : (1 : ℝ) ≤ (j.val : ℝ))]

/-! #### Oversampled Periodic PINN Objective and Centered-Difference Derivative Consistency -/

/-- Mean-squared oversampling collar loss across `N_o` left and right exterior layers. When
`N_o = 0`, real division by `0` totalizes this penalty to `0`. -/
noncomputable def oversampledCollarLoss (x₀ x_t : ℝ) (N_f N_o : ℕ) (u : ℝ → ℝ) : ℝ :=
  (∑ i : Fin N_o,
    ((u (oversampleLeftNode x₀ x_t N_f N_o i) - u (oversampleLeftInterior x₀ x_t N_f N_o i)) ^ 2 +
      (u (oversampleRightNode x₀ x_t N_f i) -
        u (oversampleRightInterior x₀ x_t N_f i)) ^ 2)) / (N_o : ℝ)
lemma oversampledCollarLoss_def (x₀ x_t : ℝ) (N_f N_o : ℕ) (u : ℝ → ℝ) :
    oversampledCollarLoss x₀ x_t N_f N_o u =
      (∑ i : Fin N_o, ((u (oversampleLeftNode x₀ x_t N_f N_o i) -
          u (oversampleLeftInterior x₀ x_t N_f N_o i)) ^ 2 +
        (u (oversampleRightNode x₀ x_t N_f i) -
          u (oversampleRightInterior x₀ x_t N_f i)) ^ 2)) / (N_o : ℝ) := rfl

/-- `oversampledCollarLoss` is always nonnegative. -/
theorem oversampledCollarLoss_nonneg (x₀ x_t : ℝ) (N_f N_o : ℕ) (u : ℝ → ℝ) :
    0 ≤ oversampledCollarLoss x₀ x_t N_f N_o u :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Nat.cast_nonneg _)

/-- Every `(x_t - x₀)`-periodic function has identically zero `oversampledCollarLoss`. -/
theorem oversampledCollarLoss_eq_zero_of_periodic {x₀ x_t : ℝ} (N_f N_o : ℕ) {u : ℝ → ℝ}
    (hper : Function.Periodic u (x_t - x₀)) : oversampledCollarLoss x₀ x_t N_f N_o u = 0 := by
  rw [oversampledCollarLoss_def]
  have hterm : ∀ i : Fin N_o,
      (u (oversampleLeftNode x₀ x_t N_f N_o i) - u (oversampleLeftInterior x₀ x_t N_f N_o i)) ^ 2 +
        (u (oversampleRightNode x₀ x_t N_f i) -
          u (oversampleRightInterior x₀ x_t N_f i)) ^ 2 = 0 := fun i ↦ by
    have hl := hper (oversampleLeftNode x₀ x_t N_f N_o i)
    have hr := hper (oversampleRightInterior x₀ x_t N_f i)
    rw [← oversampleLeftInterior_def] at hl
    rw [oversampleRightInterior_def, sub_add_cancel, ← oversampleRightInterior_def] at hr
    rw [hl, hr]; ring
  simp [hterm]

/-- For `1 ≤ N_o`, `oversampledCollarLoss` vanishes if and only if `u` matches its period-shifted
interior partner at every left and right oversampling node. -/
theorem oversampledCollarLoss_eq_zero_iff (x₀ x_t : ℝ) (N_f : ℕ) {N_o : ℕ} (hNo : 1 ≤ N_o)
    (u : ℝ → ℝ) : oversampledCollarLoss x₀ x_t N_f N_o u = 0 ↔
      ∀ i : Fin N_o,
        u (oversampleLeftNode x₀ x_t N_f N_o i) = u (oversampleLeftInterior x₀ x_t N_f N_o i) ∧
        u (oversampleRightNode x₀ x_t N_f i) = u (oversampleRightInterior x₀ x_t N_f i) := by
  have hNne : (N_o : ℝ) ≠ 0 := by exact_mod_cast (show N_o ≠ 0 by omega)
  rw [oversampledCollarLoss_def, div_eq_zero_iff, or_iff_left hNne,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by rw [(h i).1, (h i).2]; ring⟩
  have hi := h i (Finset.mem_univ i)
  rwa [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    sub_eq_zero, sub_eq_zero] at hi

section OversampledPeriodicSeminormed

variable {W : Type*} [SeminormedAddCommGroup W] {ι_p : Type*} [Fintype ι_p]

/-- Total oversampled periodic PINN loss `periodicPINNLoss + w₃ * oversampledCollarLoss`. -/
noncomputable def oversampledPeriodicPINNLoss (w₁ w₂ w₃ : ℝ) (D : (ℝ → ℝ) → ℝ → W) (f : ℝ → W)
    (pts_p : ι_p → ℝ) (x₀ x_t : ℝ) (N_f N_o : ℕ) (u : ℝ → ℝ) : ℝ :=
  periodicPINNLoss w₁ w₂ D f pts_p x₀ x_t u + w₃ * oversampledCollarLoss x₀ x_t N_f N_o u
lemma oversampledPeriodicPINNLoss_def (w₁ w₂ w₃ : ℝ) (D : (ℝ → ℝ) → ℝ → W) (f : ℝ → W)
    (pts_p : ι_p → ℝ) (x₀ x_t : ℝ) (N_f N_o : ℕ) (u : ℝ → ℝ) :
    oversampledPeriodicPINNLoss w₁ w₂ w₃ D f pts_p x₀ x_t N_f N_o u =
      periodicPINNLoss w₁ w₂ D f pts_p x₀ x_t u + w₃ * oversampledCollarLoss x₀ x_t N_f N_o u := rfl

@[simp, grind =] theorem oversampledPeriodicPINNLoss_zero_collarWeight (w₁ w₂ : ℝ)
    (D : (ℝ → ℝ) → ℝ → W) (f : ℝ → W) (pts_p : ι_p → ℝ) (x₀ x_t : ℝ) (N_f N_o : ℕ) (u : ℝ → ℝ) :
    oversampledPeriodicPINNLoss w₁ w₂ 0 D f pts_p x₀ x_t N_f N_o u =
      periodicPINNLoss w₁ w₂ D f pts_p x₀ x_t u := by simp [oversampledPeriodicPINNLoss_def]

/-- `oversampledPeriodicPINNLoss` is nonnegative whenever `0 ≤ w₁`, `0 ≤ w₂`, and `0 ≤ w₃`. -/
theorem oversampledPeriodicPINNLoss_nonneg {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (D : (ℝ → ℝ) → ℝ → W) (f : ℝ → W)
    (pts_p : ι_p → ℝ) (x₀ x_t : ℝ) (N_f N_o : ℕ) (u : ℝ → ℝ) :
    0 ≤ oversampledPeriodicPINNLoss w₁ w₂ w₃ D f pts_p x₀ x_t N_f N_o u :=
  add_nonneg (periodicPINNLoss_nonneg hw₁ hw₂ D f pts_p x₀ x_t u)
    (mul_nonneg hw₃ (oversampledCollarLoss_nonneg x₀ x_t N_f N_o u))

/-- Any `(x_t - x₀)`-periodic solution of `D u = f` on `pts_p` is a global minimizer over
`Set.univ` of `oversampledPeriodicPINNLoss` whenever `0 ≤ w₁`, `0 ≤ w₂`, and `0 ≤ w₃`. -/
theorem isMinOn_oversampledPeriodicPINNLoss_of_periodic_exact {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (D : (ℝ → ℝ) → ℝ → W) (f : ℝ → W)
    (pts_p : ι_p → ℝ) (x₀ x_t : ℝ) (N_f N_o : ℕ) {u : ℝ → ℝ}
    (hp : ∀ j, D u (pts_p j) = f (pts_p j)) (hper : Function.Periodic u (x_t - x₀)) :
    IsMinOn (oversampledPeriodicPINNLoss w₁ w₂ w₃ D f pts_p x₀ x_t N_f N_o) Set.univ u := by
  intro v _
  have hu : oversampledPeriodicPINNLoss w₁ w₂ w₃ D f pts_p x₀ x_t N_f N_o u = 0 := by
    rw [oversampledPeriodicPINNLoss_def, periodicPINNLoss_def,
      physicsLoss_eq_zero_of_exact D f pts_p hp, periodicEndpointLoss_eq_zero_of_periodic hper,
      oversampledCollarLoss_eq_zero_of_periodic N_f N_o hper]; ring
  rw [hu]; exact oversampledPeriodicPINNLoss_nonneg hw₁ hw₂ hw₃ D f pts_p x₀ x_t N_f N_o v

end OversampledPeriodicSeminormed

section OversampledPeriodicNormed

variable {W : Type*} [NormedAddCommGroup W] {ι_p : Type*} [Fintype ι_p] [Nonempty ι_p]

/-- With `w₁, w₂, w₃ > 0`, nonempty `ι_p`, and `1 ≤ N_o`, `oversampledPeriodicPINNLoss` vanishes if
and only if the PDE residual vanishes on `pts_p`, `u x₀ = u x_t`, and all collar pairs match. -/
theorem oversampledPeriodicPINNLoss_eq_zero_iff {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (D : (ℝ → ℝ) → ℝ → W) (f : ℝ → W)
    (pts_p : ι_p → ℝ) (x₀ x_t : ℝ) (N_f : ℕ) {N_o : ℕ} (hNo : 1 ≤ N_o) (u : ℝ → ℝ) :
    oversampledPeriodicPINNLoss w₁ w₂ w₃ D f pts_p x₀ x_t N_f N_o u = 0 ↔
      (∀ j, D u (pts_p j) = f (pts_p j)) ∧ u x₀ = u x_t ∧
      ∀ i : Fin N_o,
        u (oversampleLeftNode x₀ x_t N_f N_o i) = u (oversampleLeftInterior x₀ x_t N_f N_o i) ∧
        u (oversampleRightNode x₀ x_t N_f i) = u (oversampleRightInterior x₀ x_t N_f i) := by
  rw [oversampledPeriodicPINNLoss_def,
    add_eq_zero_iff_of_nonneg (periodicPINNLoss_nonneg hw₁.le hw₂.le D f pts_p x₀ x_t u)
      (mul_nonneg hw₃.le (oversampledCollarLoss_nonneg x₀ x_t N_f N_o u)),
    mul_eq_zero, or_iff_right hw₃.ne', periodicPINNLoss_eq_zero_iff hw₁ hw₂,
    oversampledCollarLoss_eq_zero_iff x₀ x_t N_f hNo, and_assoc]

end OversampledPeriodicNormed

/-- Centered-difference slope-matching theorem: when `1 ≤ N_o` and
`oversampledCollarLoss x₀ x_t N_f N_o u = 0`, the nearest oversampling anchors enforce
`u (x₀ - h) = u (x_t - h)` and `u (x_t + h) = u (x₀ + h)` for `h = uniformMeshStep x₀ x_t N_f`,
so the centered difference quotients of `u` at `x₀` and `x_t` are identical. -/
theorem centralDiff_endpoint_eq_of_oversampledCollarLoss_eq_zero
    {x₀ x_t : ℝ} {N_f N_o : ℕ} (hNo : 1 ≤ N_o) {u : ℝ → ℝ}
    (hcollar : oversampledCollarLoss x₀ x_t N_f N_o u = 0) :
    let h := uniformMeshStep x₀ x_t N_f
    u (x₀ - h) = u (x_t - h) ∧ u (x_t + h) = u (x₀ + h) ∧
      (u (x₀ + h) - u (x₀ - h)) / (2 * h) = (u (x_t + h) - u (x_t - h)) / (2 * h) := by
  intro h
  have hall := (oversampledCollarLoss_eq_zero_iff x₀ x_t N_f hNo u).mp hcollar
  have hL := (hall ⟨N_o - 1, by omega⟩).1
  have hR := (hall ⟨0, by omega⟩).2
  have hLn : oversampleLeftNode x₀ x_t N_f N_o ⟨N_o - 1, by omega⟩ = x₀ - h := by
    rw [oversampleLeftNode_def]
    have h1 : (N_o - (N_o - 1) : ℕ) = 1 := by omega
    dsimp only [h]; rw [h1]; push_cast; ring
  have hLi : oversampleLeftInterior x₀ x_t N_f N_o ⟨N_o - 1, by omega⟩ = x_t - h := by
    have hlast := oversampleLeftNode_last_add x₀ x_t N_f hNo
    rw [oversampleLeftInterior_def]; dsimp only [h]; linarith
  have hRn : oversampleRightNode x₀ x_t N_f (⟨0, by omega⟩ : Fin N_o) = x_t + h := by
    rw [oversampleRightNode_def]; dsimp only [h]; push_cast; ring
  have hRi : oversampleRightInterior x₀ x_t N_f (⟨0, by omega⟩ : Fin N_o) = x₀ + h := by
    rw [oversampleRightInterior_def]; exact oversampleRightNode_zero_sub x₀ x_t N_f hNo
  rw [hLn, hLi] at hL; rw [hRn, hRi] at hR
  exact ⟨hL, hR, by rw [hL, hR]⟩

private lemma abs_centralDiff_sub_deriv_le {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    {a h M : ℝ} (hh : 0 < h)
    (hM : ∀ ξ ∈ Set.Icc (a - h) (a + h), |deriv (deriv u) ξ| ≤ M) :
    |(u (a + h) - u (a - h)) / (2 * h) - deriv u a| ≤ M * h / 2 := by
  have hu' := hu
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hu'
  have hu1 : Differentiable ℝ u := hu'.1
  have hu2 : Differentiable ℝ (deriv u) := (contDiff_one_iff_deriv.mp hu'.2.2).1
  let φ : ℝ → ℝ := fun t ↦ u (a + t) - u (a - t) - 2 * t * deriv u a
  let φ' : ℝ → ℝ := fun t ↦ deriv u (a + t) + deriv u (a - t) - 2 * deriv u a
  let φ'' : ℝ → ℝ := fun t ↦ deriv (deriv u) (a + t) - deriv (deriv u) (a - t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ u (a + s)) (deriv u (a + t) * (0 + 1)) t :=
      (hu1 (a + t)).hasDerivAt.comp t ((hasDerivAt_const t a).add (hasDerivAt_id' t))
    have h2 : HasDerivAt (fun s ↦ u (a - s)) (deriv u (a - t) * (0 - 1)) t :=
      (hu1 (a - t)).hasDerivAt.comp t ((hasDerivAt_const t a).sub (hasDerivAt_id' t))
    have h3 : HasDerivAt (fun s ↦ 2 * s * deriv u a) (2 * 1 * deriv u a) t :=
      ((hasDerivAt_id' t).const_mul (2 : ℝ)).mul_const (deriv u a)
    exact ((h1.sub h2).sub h3).congr_deriv (by dsimp [φ']; ring)
  have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ deriv u (a + s)) (deriv (deriv u) (a + t) * (0 + 1)) t :=
      (hu2 (a + t)).hasDerivAt.comp t ((hasDerivAt_const t a).add (hasDerivAt_id' t))
    have h2 : HasDerivAt (fun s ↦ deriv u (a - s)) (deriv (deriv u) (a - t) * (0 - 1)) t :=
      (hu2 (a - t)).hasDerivAt.comp t ((hasDerivAt_const t a).sub (hasDerivAt_id' t))
    have h3 : HasDerivAt (fun _ : ℝ ↦ 2 * deriv u a) 0 t := hasDerivAt_const t (2 * deriv u a)
    exact ((h1.add h2).sub h3).congr_deriv (by dsimp [φ'']; ring)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 h) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt).continuousOn
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' hh hφ_cont
    (fun t _ ↦ hφ_deriv t) (fun t ↦ t * t) (fun t ↦ 2 * t)
    (continuous_id.mul continuous_id).continuousOn
    (fun t _ ↦ (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).congr_deriv (by ring) :
      HasDerivAt (fun s ↦ s * s) (2 * t) t))
  have hφ'_cont : ContinuousOn φ' (Set.Icc 0 c) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hφ'_deriv t).continuousAt).continuousOn
  obtain ⟨d, hd_mem, hd_eq⟩ :=
    exists_hasDerivAt_eq_slope φ' φ'' hc_mem.1 hφ'_cont (fun t _ ↦ hφ'_deriv t)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ'0 : φ' 0 = 0 := by simp [φ']; ring
  rw [hφ'0, sub_zero, sub_zero, eq_div_iff hc_mem.1.ne'] at hd_eq
  rw [hφ0, sub_zero] at hc_eq
  have h2φ : 2 * φ h = h ^ 2 * φ'' d := by
    refine mul_left_cancel₀ hc_mem.1.ne' ?_
    calc c * (2 * φ h) = φ h * (2 * c) := by ring
      _ = (h * h - 0 * 0) * φ' c := hc_eq.symm
      _ = c * (h ^ 2 * φ'' d) := by rw [← hd_eq]; ring
  have hd_pos : 0 < d := hd_mem.1
  have hd_lt : d < h := hd_mem.2.trans hc_mem.2
  have hφ''_bound : |φ'' d| ≤ 2 * M := by
    have hp : |deriv (deriv u) (a + d)| ≤ M := hM (a + d) ⟨by linarith, by linarith⟩
    have hm : |deriv (deriv u) (a - d)| ≤ M := hM (a - d) ⟨by linarith, by linarith⟩
    linarith [abs_sub (deriv (deriv u) (a + d)) (deriv (deriv u) (a - d))]
  have habs : 2 * |φ h| = h ^ 2 * |φ'' d| := by
    calc 2 * |φ h| = |2 * φ h| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = h ^ 2 * |φ'' d| := by rw [h2φ, abs_mul, abs_of_pos (sq_pos_of_pos hh)]
  have hquot : (u (a + h) - u (a - h)) / (2 * h) - deriv u a = φ h / (2 * h) := by
    dsimp [φ]; field_simp [hh.ne']
  rw [hquot, abs_div, abs_of_pos (by linarith : 0 < 2 * h), div_le_iff₀ (by linarith : 0 < 2 * h)]
  nlinarith [sq_pos_of_pos hh]

/-- Derivative-periodicity consistency of oversampling: for `1 ≤ N_o`, `N_o + 2 < N_f`, and
`x₀ < x_t`, if a `C^2` surrogate `u : ℝ → ℝ` has zero `oversampledCollarLoss` and satisfies
`|u''(ξ)| ≤ M` on `[x₀ - Δx, x_t + Δx]`, then `|u'(x₀) - u'(x_t)| ≤ M * Δx`. -/
theorem abs_deriv_endpoint_sub_le_of_oversampledCollarLoss_eq_zero
    {x₀ x_t M : ℝ} {N_f N_o : ℕ} (hx : x₀ < x_t) (hNo : 1 ≤ N_o) (hNoNf : N_o + 2 < N_f)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hcollar : oversampledCollarLoss x₀ x_t N_f N_o u = 0)
    (hM : ∀ ξ ∈ Set.Icc (x₀ - uniformMeshStep x₀ x_t N_f) (x_t + uniformMeshStep x₀ x_t N_f),
      |deriv (deriv u) ξ| ≤ M) :
    |deriv u x₀ - deriv u x_t| ≤ M * uniformMeshStep x₀ x_t N_f := by
  set h := uniformMeshStep x₀ x_t N_f
  have hh : 0 < h := uniformMeshStep_pos hx (by omega)
  have hcd : (u (x₀ + h) - u (x₀ - h)) / (2 * h) = (u (x_t + h) - u (x_t - h)) / (2 * h) :=
    (centralDiff_endpoint_eq_of_oversampledCollarLoss_eq_zero hNo hcollar).2.2
  have hb₀ : |(u (x₀ + h) - u (x₀ - h)) / (2 * h) - deriv u x₀| ≤ M * h / 2 :=
    abs_centralDiff_sub_deriv_le hu hh fun ξ hξ ↦ hM ξ ⟨hξ.1, by linarith [hξ.2]⟩
  have hbt : |(u (x_t + h) - u (x_t - h)) / (2 * h) - deriv u x_t| ≤ M * h / 2 :=
    abs_centralDiff_sub_deriv_le hu hh fun ξ hξ ↦ hM ξ ⟨by linarith [hξ.1], hξ.2⟩
  have hsub : deriv u x₀ - deriv u x_t =
      ((u (x_t + h) - u (x_t - h)) / (2 * h) - deriv u x_t) -
        ((u (x₀ + h) - u (x₀ - h)) / (2 * h) - deriv u x₀) := by rw [hcd]; ring
  calc |deriv u x₀ - deriv u x_t|
      = |((u (x_t + h) - u (x_t - h)) / (2 * h) - deriv u x_t) -
          ((u (x₀ + h) - u (x₀ - h)) / (2 * h) - deriv u x₀)| := congrArg abs hsub
    _ ≤ |(u (x_t + h) - u (x_t - h)) / (2 * h) - deriv u x_t| +
          |(u (x₀ + h) - u (x₀ - h)) / (2 * h) - deriv u x₀| := abs_sub _ _
    _ ≤ M * h := by linarith

end Oversampling1D

/-! ### 5. Two-Dimensional Tensor-Grid Periodic Oversampling Loss on `[0, 1]^2` -/

section Oversampling2D

/-- Point `(x₁, x₂)` in the two-dimensional Euclidean cell domain `EuclideanSpace ℝ (Fin 2)`. -/
def euclidPt2D (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then x₁ else x₂)
lemma euclidPt2D_def (x₁ x₂ : ℝ) :
    euclidPt2D x₁ x₂ = WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then x₁ else x₂) := rfl
@[simp, grind =] lemma euclidPt2D_zero (x₁ x₂ : ℝ) : euclidPt2D x₁ x₂ 0 = x₁ := rfl
@[simp, grind =] lemma euclidPt2D_one (x₁ x₂ : ℝ) : euclidPt2D x₁ x₂ 1 = x₂ := rfl

lemma euclidPt2D_add (x₁ x₂ y₁ y₂ : ℝ) :
    euclidPt2D (x₁ + y₁) (x₂ + y₂) = euclidPt2D x₁ x₂ + euclidPt2D y₁ y₂ := by
  ext k; fin_cases k <;> rfl

/-- Two-dimensional periodic oversampling collar loss on `[0, 1]^2`, averaging the 1D
`oversampledCollarLoss` across all `N_f` horizontal mesh lines (`N_o × N_f` left/right strips) and
all `N_f` vertical mesh lines (`N_f × N_o` bottom/top strips). When `N_f = 0` or `N_o = 0`, real
division by `0` totalizes this quantity to `0`. -/
noncomputable def oversampledCollar2DLoss (N_f N_o : ℕ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ((∑ j : Fin N_f, oversampledCollarLoss 0 1 N_f N_o
      (fun x₁ ↦ u (euclidPt2D x₁ (uniformMeshNode 0 1 N_f j)))) +
    (∑ j : Fin N_f, oversampledCollarLoss 0 1 N_f N_o
      (fun x₂ ↦ u (euclidPt2D (uniformMeshNode 0 1 N_f j) x₂)))) / (N_f : ℝ)
lemma oversampledCollar2DLoss_def (N_f N_o : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    oversampledCollar2DLoss N_f N_o u =
      ((∑ j : Fin N_f, oversampledCollarLoss 0 1 N_f N_o
          (fun x₁ ↦ u (euclidPt2D x₁ (uniformMeshNode 0 1 N_f j)))) +
        (∑ j : Fin N_f, oversampledCollarLoss 0 1 N_f N_o
          (fun x₂ ↦ u (euclidPt2D (uniformMeshNode 0 1 N_f j) x₂)))) / (N_f : ℝ) := rfl

/-- `oversampledCollar2DLoss` is always nonnegative. -/
theorem oversampledCollar2DLoss_nonneg (N_f N_o : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ oversampledCollar2DLoss N_f N_o u := by
  rw [oversampledCollar2DLoss_def]
  exact div_nonneg
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ oversampledCollarLoss_nonneg _ _ _ _ _)
      (Finset.sum_nonneg fun _ _ ↦ oversampledCollarLoss_nonneg _ _ _ _ _))
    (Nat.cast_nonneg _)

/-- Every `(1, 0)`- and `(0, 1)`-periodic function on `EuclideanSpace ℝ (Fin 2)` has identically
zero `oversampledCollar2DLoss`. -/
theorem oversampledCollar2DLoss_eq_zero_of_periodic (N_f N_o : ℕ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hper₁ : Function.Periodic u (euclidPt2D 1 0))
    (hper₂ : Function.Periodic u (euclidPt2D 0 1)) :
    oversampledCollar2DLoss N_f N_o u = 0 := by
  rw [oversampledCollar2DLoss_def]
  have hx₁ : ∀ y : ℝ, Function.Periodic (fun x₁ ↦ u (euclidPt2D x₁ y)) (1 - 0) := fun y x₁ ↦ by
    dsimp only; rw [show euclidPt2D (x₁ + (1 - 0)) y = euclidPt2D x₁ y + euclidPt2D 1 0 by
      rw [← euclidPt2D_add, sub_zero, add_zero]]
    exact hper₁ (euclidPt2D x₁ y)
  have hx₂ : ∀ x : ℝ, Function.Periodic (fun x₂ ↦ u (euclidPt2D x x₂)) (1 - 0) := fun x x₂ ↦ by
    dsimp only; rw [show euclidPt2D x (x₂ + (1 - 0)) = euclidPt2D x x₂ + euclidPt2D 0 1 by
      rw [← euclidPt2D_add, sub_zero, add_zero]]
    exact hper₂ (euclidPt2D x x₂)
  simp [fun j : Fin N_f ↦ oversampledCollarLoss_eq_zero_of_periodic N_f N_o (hx₁ _),
    fun j : Fin N_f ↦ oversampledCollarLoss_eq_zero_of_periodic N_f N_o (hx₂ _)]

/-- For `1 ≤ N_f` and `1 ≤ N_o`, `oversampledCollar2DLoss N_f N_o u` vanishes if and only if `u`
matches its unit-shifted interior partners across all nodes of the left/right `N_o × N_f` strips
and bottom/top `N_f × N_o` strips. -/
theorem oversampledCollar2DLoss_eq_zero_iff {N_f N_o : ℕ} (hNf : 1 ≤ N_f) (hNo : 1 ≤ N_o)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    oversampledCollar2DLoss N_f N_o u = 0 ↔
      (∀ (j : Fin N_f) (i : Fin N_o),
        u (euclidPt2D (oversampleLeftNode 0 1 N_f N_o i) (uniformMeshNode 0 1 N_f j)) =
          u (euclidPt2D (oversampleLeftInterior 0 1 N_f N_o i) (uniformMeshNode 0 1 N_f j)) ∧
        u (euclidPt2D (oversampleRightNode 0 1 N_f i) (uniformMeshNode 0 1 N_f j)) =
          u (euclidPt2D (oversampleRightInterior 0 1 N_f i) (uniformMeshNode 0 1 N_f j))) ∧
      (∀ (j : Fin N_f) (i : Fin N_o),
        u (euclidPt2D (uniformMeshNode 0 1 N_f j) (oversampleLeftNode 0 1 N_f N_o i)) =
          u (euclidPt2D (uniformMeshNode 0 1 N_f j) (oversampleLeftInterior 0 1 N_f N_o i)) ∧
        u (euclidPt2D (uniformMeshNode 0 1 N_f j) (oversampleRightNode 0 1 N_f i)) =
          u (euclidPt2D (uniformMeshNode 0 1 N_f j) (oversampleRightInterior 0 1 N_f i))) := by
  have hNf_ne : (N_f : ℝ) ≠ 0 := by exact_mod_cast (show N_f ≠ 0 by omega)
  rw [oversampledCollar2DLoss_def, div_eq_zero_iff, or_iff_left hNf_ne,
    add_eq_zero_iff_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ oversampledCollarLoss_nonneg _ _ _ _ _)
      (Finset.sum_nonneg fun _ _ ↦ oversampledCollarLoss_nonneg _ _ _ _ _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ oversampledCollarLoss_nonneg _ _ _ _ _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ oversampledCollarLoss_nonneg _ _ _ _ _)]
  simp only [Finset.mem_univ, forall_const, oversampledCollarLoss_eq_zero_iff 0 1 N_f hNo]

end Oversampling2D

end Papers.arxiv_2108_12942
