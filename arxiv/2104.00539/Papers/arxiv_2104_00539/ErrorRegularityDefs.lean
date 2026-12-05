module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2104_00539.NetworkDefs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Error Functions, Hessian Matrix Bounds, and Regularity Predicates

Canonical definitions of the error functions (`squaredError`, `innerError`), Frobenius-to-operator
norm bound for the canonical Euclidean Hessian matrix `Optimization.hessianMatrix`, activation and
error regularity predicates, and adequate augmentations (``,
``) for Sections 2 and 3 of Hao Wu, *A Stochastic Gradient Descent Theorem and
the Back-Propagation Algorithm* (`main.tex`, `arXiv:2104.00539v1`).

## Main declarations

- `Papers.arxiv_2104_00539.squaredError`, `Papers.arxiv_2104_00539.innerError`: squared
  Euclidean error `‖z - y‖^2` and inner-product error `⟪z, y⟫_ℝ`.
- `Papers.arxiv_2104_00539.trace_transpose_mul_self`,
  `Papers.arxiv_2104_00539.trace_transpose_mul_hessianMatrix_nonneg`,
  `Papers.arxiv_2104_00539.opNorm_fderiv_gradient_le_sqrt_trace`: Frobenius trace identity and
  operator-norm bound `‖fderiv ℝ (gradient u) z‖ ≤ √(Tr(H_z^T H_z))` on
  `Optimization.hessianMatrix`.
- `IsOneSidedC1Bounded`, `IsTwoSidedC1Bounded`, `IsTwoSidedC2Bounded`
  (and `FeedForwardNetwork.*` / `AcyclicNetwork.*` counterparts).
- `IsLocallyBounded`, `IsGloballyBounded`, `IsErrorC2BoundedOn`,
  `differentiable_uncurry_squaredError`, `differentiable_uncurry_innerError`,
  `squaredError_isErrorC2BoundedOn`, `innerError_isErrorC2BoundedOn`.
- `IsAdequateAugmentation` (``, ``),
  `IsAdequateAugmentation.contDiff_one`, `IsAdequateAugmentationOn`,
  `IsAdequateAugmentation.isAdequateAugmentationOn`, `IsAdequateAugmentationOn.congr_ball`,
  `IsUniformGradLipschitzOn`.

## Source correspondence

- `` (L384–391) & `` (L657–664):
  `IsAdequateAugmentation`.
- ``, `` (L503–512), & `` (L740–749):
  `IsAdequateAugmentationOn` (restricting radial coercivity to `Metric.ball 0 ρ`).
- `` (L395–402) & `` (L668–675):
  `squaredError`, `IsOneSidedC1Bounded`, `IsTwoSidedC1Bounded`, `IsLocallyBounded`.
- `` (L498–537) & `` (L735–774):
  `Optimization.hessianMatrix`, `IsErrorC2BoundedOn`, `IsTwoSidedC2Bounded`.

## Formalization notes

See `Papers/arxiv_2104_00539/README.md` (`## Formalization Notes`) for one-sided vs two-sided
activation bounds (`IsOneSidedC1Bounded` vs `IsTwoSidedC1Bounded`).
-/

public section

open scoped InnerProductSpace Gradient Topology Matrix
open Metric Set Optimization

namespace Papers.arxiv_2104_00539

/-! ### Error functions -/

/-- Squared Euclidean error `E(z, y) = ‖z - y‖ ^ 2` (``). -/
noncomputable def squaredError {n : ℕ} (z y : EuclideanSpace ℝ (Fin n)) : ℝ := ‖z - y‖ ^ 2

/-- Definitional unfolding of `squaredError`. -/
theorem squaredError_def {n : ℕ} (z y : EuclideanSpace ℝ (Fin n)) :
    squaredError z y = ‖z - y‖ ^ 2 := by rfl

/-- Evaluation of `squaredError` in dimension `1`. -/
@[simp]
theorem squaredError_fin_one (z y : EuclideanSpace ℝ (Fin 1)) :
    squaredError z y = (z 0 - y 0) ^ 2 := by
  rw [squaredError_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  rfl

/-- Gradient of `z ↦ squaredError z y` equals `(2 : ℝ) • (z - y)`. -/
theorem hasGradientAt_squaredError {n : ℕ} (z y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun w ↦ squaredError w y) ((2 : ℝ) • (z - y)) z :=
  TauCeti.hasGradientAt_norm_sq_sub y z

/-- Explicit gradient formula for `z ↦ squaredError z y`. -/
@[simp]
theorem gradient_squaredError {n : ℕ} (z y : EuclideanSpace ℝ (Fin n)) :
    gradient (fun w ↦ squaredError w y) z = (2 : ℝ) • (z - y) :=
  (hasGradientAt_squaredError z y).gradient

/-- Joint continuity of `squaredError` on the product space. -/
theorem continuous_uncurry_squaredError {n : ℕ} :
    Continuous (Function.uncurry (squaredError (n := n))) := by
  have h : Function.uncurry (squaredError (n := n)) =
      fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖p.1 - p.2‖ ^ 2 := rfl
  rw [h]
  fun_prop

/-- Joint differentiability of `squaredError` on the product space. -/
theorem differentiable_uncurry_squaredError {n : ℕ} :
    Differentiable ℝ (Function.uncurry (squaredError (n := n))) := by
  have h : Function.uncurry (squaredError (n := n)) =
      fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖p.1 - p.2‖ ^ 2 := rfl
  rw [h]
  exact ((contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_snd)).differentiable one_ne_zero

/-- Inner-product error `E(z, y) = ⟪z, y⟫_ℝ`. -/
noncomputable def innerError {n : ℕ} (z y : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪z, y⟫_ℝ

/-- Definitional unfolding of `innerError`. -/
theorem innerError_def {n : ℕ} (z y : EuclideanSpace ℝ (Fin n)) :
    innerError z y = ⟪z, y⟫_ℝ := by rfl

/-- Evaluation of `innerError` in dimension `1`. -/
@[simp]
theorem innerError_fin_one (z y : EuclideanSpace ℝ (Fin 1)) :
    innerError z y = z 0 * y 0 := by
  rw [innerError_def, PiLp.inner_apply, Fin.sum_univ_one]
  simp [mul_comm]

/-- Gradient of `z ↦ innerError z y` equals `y`. -/
theorem hasGradientAt_innerError {n : ℕ} (z y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun w ↦ innerError w y) y z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hclm : (fun w : EuclideanSpace ℝ (Fin n) ↦ innerError w y) = innerSL ℝ y := by
    ext w
    rw [innerError_def, innerSL_apply_apply, real_inner_comm]
  rw [hclm]
  convert (innerSL ℝ y).hasFDerivAt (x := z) using 1
  ext v
  rfl

/-- Explicit gradient formula for `z ↦ innerError z y`. -/
@[simp]
theorem gradient_innerError {n : ℕ} (z y : EuclideanSpace ℝ (Fin n)) :
    gradient (fun w ↦ innerError w y) z = y :=
  (hasGradientAt_innerError z y).gradient

/-- Joint differentiability of `innerError` on the product space. -/
theorem differentiable_uncurry_innerError {n : ℕ} :
    Differentiable ℝ (Function.uncurry (innerError (n := n))) := by
  have h : Function.uncurry (innerError (n := n)) =
      fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ⟪p.1, p.2⟫_ℝ := rfl
  rw [h]
  exact differentiable_fst.inner ℝ differentiable_snd

/-! ### Euclidean Hessian Frobenius norm bound -/

/-- For any real square matrix `H`, `Tr(H^T H) = ∑ i, ∑ j, (H i j)^2`. -/
theorem trace_transpose_mul_self {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    (Hᵀ * H).trace = ∑ i : Fin m, ∑ j : Fin m, (H i j) ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- Trace `Tr((H_z u)^T (H_z u))` of `Optimization.hessianMatrix u z` is always nonnegative. -/
theorem trace_transpose_mul_hessianMatrix_nonneg {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    0 ≤ ((hessianMatrix u z)ᵀ * hessianMatrix u z).trace := by
  rw [trace_transpose_mul_self]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Operator-norm bound `‖fderiv ℝ (gradient u) z‖ ≤ √(Tr((H_z u)^T (H_z u)))` for
`Optimization.hessianMatrix u z` whenever `u` is `C^2`. -/
theorem opNorm_fderiv_gradient_le_sqrt_trace {m : ℕ} {u : EuclideanSpace ℝ (Fin m) → ℝ}
    {z : EuclideanSpace ℝ (Fin m)} (hu : ContDiff ℝ 2 u) :
    ‖fderiv ℝ (gradient u) z‖ ≤
      Real.sqrt (((hessianMatrix u z)ᵀ * hessianMatrix u z).trace) := by
  let L := fderiv ℝ (gradient u) z
  let H := hessianMatrix u z
  have hsymm : H.IsSymm := Optimization.hessianMatrix_isSymm hu.contDiffAt
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (contDiff_succ_iff_fderiv.mp hu).2.2.differentiable one_ne_zero z
  refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) fun v ↦ ?_
  have hentry : ∀ i j : Fin m, H i j = L (EuclideanSpace.single j (1 : ℝ)) i := fun i j ↦ by
    have hsym : H i j = H j i := (hsymm.apply i j).symm
    rw [hsym]
    exact Optimization.hessianMatrix_eq_fderiv_gradient hdf j i
  have hLv : ∀ i : Fin m, L v i = ∑ j : Fin m, H i j * v j := fun i ↦ by
    have hv_eq : v = ∑ j : Fin m, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp
    conv_lhs => rw [hv_eq]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    change v j * (L (EuclideanSpace.single j (1 : ℝ))) i = H i j * v j
    rw [← hentry i j, mul_comm]
  have hsq : ‖L v‖ ^ 2 ≤ ((Hᵀ * H).trace) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, trace_transpose_mul_self,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hLv i]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ H i j) (fun j ↦ v j)
  have htr_nn : 0 ≤ (Hᵀ * H).trace := trace_transpose_mul_hessianMatrix_nonneg u z
  have hrhs_eq : (Real.sqrt (Hᵀ * H).trace * ‖v‖) ^ 2 = (Hᵀ * H).trace * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt htr_nn]
  exact (abs_le_of_sq_le_sq' (hsq.trans_eq hrhs_eq.symm)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).2

/-! ### Activation, target, error, and augmentation regularity predicates -/

/-- One-sided uniform `C^1`-boundedness of a scalar function `σ : ℝ → ℝ` as stated in
`lemma-error-bound` (L398) and `lemma-error-bound-G` (L671), missing absolute values. -/
def IsOneSidedC1Bounded (σ : ℝ → ℝ) : Prop :=
  Differentiable ℝ σ ∧ ∃ M > 0, ∀ t : ℝ, σ t ≤ M ∧ deriv σ t ≤ M

/-- Unfolding equivalence for `IsOneSidedC1Bounded`. -/
theorem isOneSidedC1Bounded_iff (σ : ℝ → ℝ) :
    IsOneSidedC1Bounded σ ↔
      Differentiable ℝ σ ∧ ∃ M > 0, ∀ t : ℝ, σ t ≤ M ∧ deriv σ t ≤ M :=
  Iff.rfl

/-- One-sided uniform `C^1`-boundedness of all hidden activations of a feed-forward network. -/
def FeedForwardNetwork.IsOneSidedC1Bounded {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) : Prop :=
  (∀ i j, Differentiable ℝ (net.act i j)) ∧
    ∃ M > 0, ∀ i j t, net.act i j t ≤ M ∧ deriv (net.act i j) t ≤ M

/-- Unfolding equivalence for `FeedForwardNetwork.IsOneSidedC1Bounded`. -/
theorem FeedForwardNetwork.isOneSidedC1Bounded_iff {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) :
    net.IsOneSidedC1Bounded ↔
      (∀ i j, Differentiable ℝ (net.act i j)) ∧
        ∃ M > 0, ∀ i j t, net.act i j t ≤ M ∧ deriv (net.act i j) t ≤ M :=
  Iff.rfl

/-- One-sided uniform `C^1`-boundedness of all hidden-vertex activations of an acyclic network. -/
def AcyclicNetwork.IsOneSidedC1Bounded {V : Type*} [Fintype V] [DecidableEq V]
    {nIn nOut edgeCount : ℕ} (net : AcyclicNetwork V nIn nOut edgeCount) : Prop :=
  (∀ v ∈ net.hiddenVertices, Differentiable ℝ (net.act v)) ∧
    ∃ M > 0, ∀ v ∈ net.hiddenVertices, ∀ t : ℝ, net.act v t ≤ M ∧ deriv (net.act v) t ≤ M

/-- Unfolding equivalence for `AcyclicNetwork.IsOneSidedC1Bounded`. -/
theorem AcyclicNetwork.isOneSidedC1Bounded_iff {V : Type*} [Fintype V] [DecidableEq V]
    {nIn nOut edgeCount : ℕ} (net : AcyclicNetwork V nIn nOut edgeCount) :
    net.IsOneSidedC1Bounded ↔
      (∀ v ∈ net.hiddenVertices, Differentiable ℝ (net.act v)) ∧
        ∃ M > 0, ∀ v ∈ net.hiddenVertices, ∀ t : ℝ, net.act v t ≤ M ∧ deriv (net.act v) t ≤ M :=
  Iff.rfl

/-- Two-sided uniform `C^1`-boundedness of a scalar activation `σ : ℝ → ℝ`. -/
def IsTwoSidedC1Bounded (σ : ℝ → ℝ) : Prop :=
  Differentiable ℝ σ ∧ ∃ M > 0, ∀ t : ℝ, |σ t| ≤ M ∧ |deriv σ t| ≤ M

/-- Unfolding equivalence for `IsTwoSidedC1Bounded`. -/
theorem isTwoSidedC1Bounded_iff (σ : ℝ → ℝ) :
    IsTwoSidedC1Bounded σ ↔
      Differentiable ℝ σ ∧ ∃ M > 0, ∀ t : ℝ, |σ t| ≤ M ∧ |deriv σ t| ≤ M :=
  Iff.rfl

/-- Two-sided uniform `C^1`-boundedness of all hidden activations of a feed-forward network. -/
def FeedForwardNetwork.IsTwoSidedC1Bounded {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) : Prop :=
  (∀ i j, Differentiable ℝ (net.act i j)) ∧
    ∃ M > 0, ∀ i j t, |net.act i j t| ≤ M ∧ |deriv (net.act i j) t| ≤ M

/-- Unfolding equivalence for `FeedForwardNetwork.IsTwoSidedC1Bounded`. -/
theorem FeedForwardNetwork.isTwoSidedC1Bounded_iff {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) :
    net.IsTwoSidedC1Bounded ↔
      (∀ i j, Differentiable ℝ (net.act i j)) ∧
        ∃ M > 0, ∀ i j t, |net.act i j t| ≤ M ∧ |deriv (net.act i j) t| ≤ M :=
  Iff.rfl

/-- Two-sided uniform `C^1`-boundedness of all hidden-vertex activations of an acyclic network. -/
def AcyclicNetwork.IsTwoSidedC1Bounded {V : Type*} [Fintype V] [DecidableEq V]
    {nIn nOut edgeCount : ℕ} (net : AcyclicNetwork V nIn nOut edgeCount) : Prop :=
  (∀ v ∈ net.hiddenVertices, Differentiable ℝ (net.act v)) ∧
    ∃ M > 0, ∀ v ∈ net.hiddenVertices, ∀ t : ℝ, |net.act v t| ≤ M ∧ |deriv (net.act v) t| ≤ M

/-- Unfolding equivalence for `AcyclicNetwork.IsTwoSidedC1Bounded`. -/
theorem AcyclicNetwork.isTwoSidedC1Bounded_iff {V : Type*} [Fintype V] [DecidableEq V]
    {nIn nOut edgeCount : ℕ} (net : AcyclicNetwork V nIn nOut edgeCount) :
    net.IsTwoSidedC1Bounded ↔
      (∀ v ∈ net.hiddenVertices, Differentiable ℝ (net.act v)) ∧
        ∃ M > 0, ∀ v ∈ net.hiddenVertices, ∀ t : ℝ,
          |net.act v t| ≤ M ∧ |deriv (net.act v) t| ≤ M :=
  Iff.rfl

/-- Two-sided uniform `C^2`-boundedness of a scalar activation `σ : ℝ → ℝ`. -/
def IsTwoSidedC2Bounded (σ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 σ ∧
    ∃ M > 0, ∀ t : ℝ, |σ t| ≤ M ∧ |deriv σ t| ≤ M ∧ |iteratedDeriv 2 σ t| ≤ M

/-- Unfolding equivalence for `IsTwoSidedC2Bounded`. -/
theorem isTwoSidedC2Bounded_iff (σ : ℝ → ℝ) :
    IsTwoSidedC2Bounded σ ↔
      ContDiff ℝ 2 σ ∧
        ∃ M > 0, ∀ t : ℝ, |σ t| ≤ M ∧ |deriv σ t| ≤ M ∧ |iteratedDeriv 2 σ t| ≤ M :=
  Iff.rfl

/-- Two-sided uniform `C^2`-boundedness of all hidden activations of a feed-forward network. -/
def FeedForwardNetwork.IsTwoSidedC2Bounded {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) : Prop :=
  (∀ i j, ContDiff ℝ 2 (net.act i j)) ∧
    ∃ M > 0, ∀ i j t,
      |net.act i j t| ≤ M ∧ |deriv (net.act i j) t| ≤ M ∧ |iteratedDeriv 2 (net.act i j) t| ≤ M

/-- Unfolding equivalence for `FeedForwardNetwork.IsTwoSidedC2Bounded`. -/
theorem FeedForwardNetwork.isTwoSidedC2Bounded_iff {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) :
    net.IsTwoSidedC2Bounded ↔
      (∀ i j, ContDiff ℝ 2 (net.act i j)) ∧
        ∃ M > 0, ∀ i j t,
          |net.act i j t| ≤ M ∧ |deriv (net.act i j) t| ≤ M ∧
            |iteratedDeriv 2 (net.act i j) t| ≤ M :=
  Iff.rfl

/-- Two-sided `C^2`-boundedness implies `IsTwoSidedC1Bounded` on a feed-forward network. -/
theorem FeedForwardNetwork.IsTwoSidedC2Bounded.isTwoSidedC1Bounded {l : ℕ} {w : Fin (l + 2) → ℕ}
    {net : FeedForwardNetwork l w} (h : net.IsTwoSidedC2Bounded) :
    net.IsTwoSidedC1Bounded := by
  obtain ⟨hcd, M, hM, hb⟩ := h
  exact ⟨fun i j ↦ (hcd i j).differentiable (by decide), M, hM, fun i j t ↦ ⟨(hb i j t).1,
    (hb i j t).2.1⟩⟩

/-- Two-sided uniform `C^2`-boundedness of all hidden-vertex activations of an acyclic network. -/
def AcyclicNetwork.IsTwoSidedC2Bounded {V : Type*} [Fintype V] [DecidableEq V]
    {nIn nOut edgeCount : ℕ} (net : AcyclicNetwork V nIn nOut edgeCount) : Prop :=
  (∀ v ∈ net.hiddenVertices, ContDiff ℝ 2 (net.act v)) ∧
    ∃ M > 0, ∀ v ∈ net.hiddenVertices, ∀ t : ℝ,
      |net.act v t| ≤ M ∧ |deriv (net.act v) t| ≤ M ∧ |iteratedDeriv 2 (net.act v) t| ≤ M

/-- Unfolding equivalence for `AcyclicNetwork.IsTwoSidedC2Bounded`. -/
theorem AcyclicNetwork.isTwoSidedC2Bounded_iff {V : Type*} [Fintype V] [DecidableEq V]
    {nIn nOut edgeCount : ℕ} (net : AcyclicNetwork V nIn nOut edgeCount) :
    net.IsTwoSidedC2Bounded ↔
      (∀ v ∈ net.hiddenVertices, ContDiff ℝ 2 (net.act v)) ∧
        ∃ M > 0, ∀ v ∈ net.hiddenVertices, ∀ t : ℝ,
          |net.act v t| ≤ M ∧ |deriv (net.act v) t| ≤ M ∧ |iteratedDeriv 2 (net.act v) t| ≤ M :=
  Iff.rfl

/-- Two-sided `C^2`-boundedness implies `IsTwoSidedC1Bounded` on an acyclic network. -/
theorem AcyclicNetwork.IsTwoSidedC2Bounded.isTwoSidedC1Bounded {V : Type*} [Fintype V]
    [DecidableEq V] {nIn nOut edgeCount : ℕ} {net : AcyclicNetwork V nIn nOut edgeCount}
    (h : net.IsTwoSidedC2Bounded) :
    net.IsTwoSidedC1Bounded := by
  obtain ⟨hcd, M, hM, hb⟩ := h
  exact ⟨fun v hv ↦ (hcd v hv).differentiable (by decide), M, hM, fun v hv t ↦
    ⟨(hb v hv t).1, (hb v hv t).2.1⟩⟩

/-- Local boundedness of `g : ℝ^n → ℝ^m` (`lemma-error-bound`, L399). -/
def IsLocallyBounded {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ ρ > 0, ∃ Ω > 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ ρ → ‖g x‖ ≤ Ω

/-- Unfolding equivalence for `IsLocallyBounded`. -/
theorem isLocallyBounded_iff {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsLocallyBounded g ↔
      ∀ ρ > 0, ∃ Ω > 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ ρ → ‖g x‖ ≤ Ω :=
  Iff.rfl

/-- Global boundedness of `g : ℝ^n → ℝ^m` (`prop-AA-BP` at `ρ = ∞`, L503). -/
def IsGloballyBounded {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ G > 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖g x‖ ≤ G

/-- Unfolding equivalence for `IsGloballyBounded`. -/
theorem isGloballyBounded_iff {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsGloballyBounded g ↔ ∃ G > 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖g x‖ ≤ G :=
  Iff.rfl

/-- `C^2`-boundedness of an error function `E : ℝ^m × ℝ^m → ℝ` with respect to its first variable
on `B_r(0) × B_G(0)` (`prop-AA-BP`, L504–507, open ball `ball 0 G` in `y`). -/
def IsErrorC2BoundedOn {m : ℕ}
    (E : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) (G : ℝ) : Prop :=
  (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) G, ContDiff ℝ 2 (fun z ↦ E z y)) ∧
    ∀ r > 0, ∃ Γ > 0, ∀ z y : EuclideanSpace ℝ (Fin m),
      z ∈ ball 0 r → y ∈ ball 0 G →
        |E z y| + ‖gradient (fun w ↦ E w y) z‖ +
          Real.sqrt (((hessianMatrix (fun w ↦ E w y) z)ᵀ *
            hessianMatrix (fun w ↦ E w y) z).trace) ≤ Γ

/-- Unfolding equivalence for `IsErrorC2BoundedOn`. -/
theorem isErrorC2BoundedOn_iff {m : ℕ}
    (E : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) (G : ℝ) :
    IsErrorC2BoundedOn E G ↔
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) G, ContDiff ℝ 2 (fun z ↦ E z y)) ∧
        ∀ r > 0, ∃ Γ > 0, ∀ z y : EuclideanSpace ℝ (Fin m),
          z ∈ ball 0 r → y ∈ ball 0 G →
            |E z y| + ‖gradient (fun w ↦ E w y) z‖ +
              Real.sqrt (((hessianMatrix (fun w ↦ E w y) z)ᵀ *
                hessianMatrix (fun w ↦ E w y) z).trace) ≤ Γ :=
  Iff.rfl

/-- `innerError` satisfies `IsErrorC2BoundedOn` for every `G > 0`. -/
theorem innerError_isErrorC2BoundedOn {m : ℕ} {G : ℝ} (hG : 0 < G) :
    IsErrorC2BoundedOn (innerError (n := m)) G := by
  refine ⟨fun y _ ↦ ?_, fun r hr ↦ ?_⟩
  · have hclm : (fun z : EuclideanSpace ℝ (Fin m) ↦ innerError z y) = innerSL ℝ y := by
      ext z; rw [innerError_def, innerSL_apply_apply, real_inner_comm]
    rw [hclm]
    exact (innerSL ℝ y).contDiff
  · refine ⟨r * G + G + 1, by positivity, fun z y hz hy ↦ ?_⟩
    rw [mem_ball_zero_iff] at hz hy
    have hhess : hessianMatrix (fun w ↦ innerError w y) z = 0 := by
      have hf1 : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin m) ↦ innerError w y) =
          fun _ ↦ innerSL ℝ y := by
        ext w v
        have hc : (fun w' : EuclideanSpace ℝ (Fin m) ↦ innerError w' y) = innerSL ℝ y := by
          ext w'; rw [innerError_def, innerSL_apply_apply, real_inner_comm]
        rw [hc, (innerSL ℝ y).fderiv]
      ext i j
      simp [hessianMatrix_apply, hf1]
    rw [hhess, Matrix.transpose_zero, zero_mul, Matrix.trace_zero, Real.sqrt_zero, add_zero,
      gradient_innerError]
    have h1 : |innerError z y| ≤ ‖z‖ * ‖y‖ := abs_real_inner_le_norm z y
    have h2 : ‖z‖ * ‖y‖ ≤ r * G := mul_le_mul hz.le hy.le (norm_nonneg y) hr.le
    linarith

/-- `squaredError` satisfies `IsErrorC2BoundedOn` on every target ball `G ≥ 0`. -/
theorem squaredError_isErrorC2BoundedOn {m : ℕ} {G : ℝ} (hG : 0 ≤ G) :
    IsErrorC2BoundedOn (squaredError (n := m)) G := by
  have hc2 : ∀ y : EuclideanSpace ℝ (Fin m), ContDiff ℝ 2 (fun z ↦ squaredError z y) := fun y ↦ by
    have h : (fun z : EuclideanSpace ℝ (Fin m) ↦ squaredError z y) =
        (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 2) ∘ fun z ↦ z - y := rfl
    rw [h]
    exact (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  refine ⟨fun y _ ↦ hc2 y, fun r hr ↦ ?_⟩
  refine ⟨(r + G) ^ 2 + 2 * (r + G) + 2 * (m : ℝ) + 1, by positivity, fun z y hz hy ↦ ?_⟩
  rw [mem_ball_zero_iff] at hz hy
  have hzy : ‖z - y‖ ≤ r + G := (norm_sub_le z y).trans (add_le_add hz.le hy.le)
  have hval : |squaredError z y| ≤ (r + G) ^ 2 := by
    rw [squaredError_def, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hzy 2
  have hgrad_norm : ‖gradient (fun w ↦ squaredError w y) z‖ ≤ 2 * (r + G) := by
    rw [gradient_squaredError, norm_smul, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left hzy zero_le_two
  have hhess_entry : ∀ i j : Fin m,
      hessianMatrix (fun w ↦ squaredError w y) z i j = if i = j then 2 else 0 := fun i j ↦ by
    have hdf : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ squaredError w y)) z :=
      (contDiff_succ_iff_fderiv.mp (hc2 y)).2.2.differentiable one_ne_zero z
    rw [Optimization.hessianMatrix_eq_fderiv_gradient hdf i j]
    have hgrad_eq : gradient (fun u ↦ squaredError u y) = fun w ↦ (2 : ℝ) • (w - y) :=
      funext fun w ↦ gradient_squaredError w y
    rw [hgrad_eq]
    have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ (2 : ℝ) • (w - y))
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) z :=
      ((hasFDerivAt_id z).sub_const y).const_smul (2 : ℝ)
    rw [hfd.fderiv]
    change ((2 : ℝ) • EuclideanSpace.single i (1 : ℝ)).ofLp j = if i = j then 2 else 0
    simp [eq_comm]
  have htr : ((hessianMatrix (fun w ↦ squaredError w y) z)ᵀ *
      hessianMatrix (fun w ↦ squaredError w y) z).trace ≤ (2 * (m : ℝ)) ^ 2 := by
    rw [trace_transpose_mul_self]
    have hsum_eq : (∑ i : Fin m, ∑ j : Fin m,
        (hessianMatrix (fun w ↦ squaredError w y) z i j) ^ 2) = 4 * (m : ℝ) := by
      simp_rw [hhess_entry]
      simp
      ring
    rw [hsum_eq]
    have hm1 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
        nlinarith
    nlinarith
  have hsqrt : Real.sqrt (((hessianMatrix (fun w ↦ squaredError w y) z)ᵀ *
      hessianMatrix (fun w ↦ squaredError w y) z).trace) ≤ 2 * (m : ℝ) := by
    calc Real.sqrt (((hessianMatrix (fun w ↦ squaredError w y) z)ᵀ *
          hessianMatrix (fun w ↦ squaredError w y) z).trace)
        ≤ Real.sqrt ((2 * (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt htr
      _ = 2 * (m : ℝ) := Real.sqrt_sq (by positivity)
  linarith

/-- Adequacy of an augmentation `α : ℝ^N → ℝ` with respect to `E`, `F`, `g` (``,
L384–391 and ``, L657–664). -/
def IsAdequateAugmentation {nIn nOut N : ℕ}
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut))
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut))
    (α : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  Differentiable ℝ α ∧
    (∀ r > 0, ∃ c > 0, ∀ Λ Λ' : EuclideanSpace ℝ (Fin N),
      ‖Λ‖ ≤ r → ‖Λ'‖ ≤ r → ‖gradient α Λ - gradient α Λ'‖ ≤ c * ‖Λ - Λ'‖) ∧
    (∀ ρ > 0, ∃ R > 0, ∀ (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin N)),
      ‖x‖ ≤ ρ → R ≤ ‖Λ‖ →
        0 ≤ ⟪Λ, gradient (fun Λ' ↦ E (F x Λ') (g x) + α Λ') Λ⟫_ℝ)

/-- Unfolding equivalence for `IsAdequateAugmentation`. -/
theorem isAdequateAugmentation_iff {nIn nOut N : ℕ}
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut))
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut))
    (α : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsAdequateAugmentation E F g α ↔
      Differentiable ℝ α ∧
        (∀ r > 0, ∃ c > 0, ∀ Λ Λ' : EuclideanSpace ℝ (Fin N),
          ‖Λ‖ ≤ r → ‖Λ'‖ ≤ r → ‖gradient α Λ - gradient α Λ'‖ ≤ c * ‖Λ - Λ'‖) ∧
        (∀ ρ > 0, ∃ R > 0, ∀ (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin N)),
          ‖x‖ ≤ ρ → R ≤ ‖Λ‖ →
            0 ≤ ⟪Λ, gradient (fun Λ' ↦ E (F x Λ') (g x) + α Λ') Λ⟫_ℝ) :=
  Iff.rfl

/-- Every adequate augmentation has locally Lipschitz gradient and is therefore `C^1`
(`ContDiff ℝ 1 α`). -/
theorem IsAdequateAugmentation.contDiff_one {nIn nOut N : ℕ}
    {E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ}
    {F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut)}
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    {α : EuclideanSpace ℝ (Fin N) → ℝ}
    (hα : IsAdequateAugmentation E F g α) : ContDiff ℝ 1 α := by
  obtain ⟨hdiff, hlip, _⟩ := hα
  rw [contDiff_one_iff_fderiv]
  refine ⟨hdiff, ?_⟩
  have hgrad_cont : Continuous (gradient α) := by
    rw [continuous_iff_continuousAt]
    intro Λ₀
    let r : ℝ := ‖Λ₀‖ + 1
    have hr : 0 < r := by positivity
    obtain ⟨c, hc, hcr⟩ := hlip r hr
    have hlipOn : LipschitzOnWith ⟨c, hc.le⟩ (gradient α) (closedBall 0 r) :=
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
        rw [mem_closedBall_zero_iff] at hu hv
        rw [dist_eq_norm, dist_eq_norm]
        exact hcr u v hu hv
    have hnhds : closedBall (0 : EuclideanSpace ℝ (Fin N)) r ∈ 𝓝 Λ₀ :=
      closedBall_mem_nhds_of_mem (by rw [mem_ball_zero_iff]; linarith)
    exact hlipOn.continuousOn.continuousAt hnhds
  have hfderiv_eq : fderiv ℝ α = fun Λ ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (gradient α Λ) := by
    ext Λ v
    exact (hdiff Λ).hasGradientAt.hasFDerivAt.fderiv ▸ rfl
  rw [hfderiv_eq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).continuous.comp hgrad_cont

/-- Ball-restricted adequacy of an augmentation `α : ℝ^N → ℝ` with respect to `E`, `F`, `g` on
`Metric.ball 0 ρ` (``, ``, ``),
restricting radial coercivity to `0 < ρ' ≤ ρ` and `x ∈ Metric.ball 0 ρ'` so totalized values of
`g` outside `Metric.ball 0 ρ` are unconstrained. -/
def IsAdequateAugmentationOn {nIn nOut N : ℕ}
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut))
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut))
    (α : EuclideanSpace ℝ (Fin N) → ℝ) (ρ : ℝ) : Prop :=
  Differentiable ℝ α ∧
    (∀ r > 0, ∃ c > 0, ∀ Λ Λ' : EuclideanSpace ℝ (Fin N),
      ‖Λ‖ ≤ r → ‖Λ'‖ ≤ r → ‖gradient α Λ - gradient α Λ'‖ ≤ c * ‖Λ - Λ'‖) ∧
    (∀ ρ' > 0, ρ' ≤ ρ →
      ∃ R > 0, ∀ (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin N)),
        x ∈ ball 0 ρ' → R ≤ ‖Λ‖ →
          0 ≤ ⟪Λ, gradient (fun Λ' ↦ E (F x Λ') (g x) + α Λ') Λ⟫_ℝ)

/-- Unfolding equivalence for `IsAdequateAugmentationOn`. -/
theorem isAdequateAugmentationOn_iff {nIn nOut N : ℕ}
    (E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut))
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut))
    (α : EuclideanSpace ℝ (Fin N) → ℝ) (ρ : ℝ) :
    IsAdequateAugmentationOn E F g α ρ ↔
      Differentiable ℝ α ∧
        (∀ r > 0, ∃ c > 0, ∀ Λ Λ' : EuclideanSpace ℝ (Fin N),
          ‖Λ‖ ≤ r → ‖Λ'‖ ≤ r → ‖gradient α Λ - gradient α Λ'‖ ≤ c * ‖Λ - Λ'‖) ∧
        (∀ ρ' > 0, ρ' ≤ ρ →
          ∃ R > 0, ∀ (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin N)),
            x ∈ ball 0 ρ' → R ≤ ‖Λ‖ →
              0 ≤ ⟪Λ, gradient (fun Λ' ↦ E (F x Λ') (g x) + α Λ') Λ⟫_ℝ) :=
  Iff.rfl

/-- Global adequacy `IsAdequateAugmentation` implies `IsAdequateAugmentationOn` for any
radius `ρ : ℝ`. -/
theorem IsAdequateAugmentation.isAdequateAugmentationOn {nIn nOut N : ℕ}
    {E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ}
    {F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut)}
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    {α : EuclideanSpace ℝ (Fin N) → ℝ}
    (hα : IsAdequateAugmentation E F g α) (ρ : ℝ) :
    IsAdequateAugmentationOn E F g α ρ := by
  obtain ⟨hdiff, hlip, hcoer⟩ := hα
  refine ⟨hdiff, hlip, fun ρ' hρ' _ ↦ ?_⟩
  obtain ⟨R, hR, h⟩ := hcoer ρ' hρ'
  exact ⟨R, hR, fun x Λ hx hΛ ↦ h x Λ (mem_ball_zero_iff.mp hx).le hΛ⟩

/-- Domain invariance of `IsAdequateAugmentationOn`: if `g₁` and `g₂` agree on
`Metric.ball 0 ρ`, then `IsAdequateAugmentationOn E F g₁ α ρ` is equivalent to
`IsAdequateAugmentationOn E F g₂ α ρ`. -/
theorem IsAdequateAugmentationOn.congr_ball {nIn nOut N : ℕ}
    {E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ}
    {F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut)}
    {g₁ g₂ : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    {α : EuclideanSpace ℝ (Fin N) → ℝ} {ρ : ℝ}
    (hg : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin nIn)) ρ, g₁ x = g₂ x) :
    IsAdequateAugmentationOn E F g₁ α ρ ↔ IsAdequateAugmentationOn E F g₂ α ρ := by
  have imp : ∀ {h₁ h₂ : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)},
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin nIn)) ρ, h₁ x = h₂ x) →
      IsAdequateAugmentationOn E F h₁ α ρ → IsAdequateAugmentationOn E F h₂ α ρ := by
    intro h₁ h₂ hh ⟨hdiff, hlip, hcoer⟩
    refine ⟨hdiff, hlip, fun ρ' hρ' hρ'ρ ↦ ?_⟩
    obtain ⟨R, hR, h⟩ := hcoer ρ' hρ' hρ'ρ
    refine ⟨R, hR, fun x Λ hx hΛ ↦ ?_⟩
    have hxeq : h₁ x = h₂ x := hh x (ball_subset_ball hρ'ρ hx)
    have hfn : (fun Λ' ↦ E (F x Λ') (h₁ x) + α Λ') =
        (fun Λ' ↦ E (F x Λ') (h₂ x) + α Λ') := by
      rw [hxeq]
    rw [← hfn]
    exact h x Λ hx hΛ
  exact ⟨imp hg, imp fun x hx ↦ (hg x hx).symm⟩

/-- Antitonicity of `IsAdequateAugmentationOn` in the ball radius `ρ`. -/
theorem IsAdequateAugmentationOn.mono {nIn nOut N : ℕ}
    {E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ}
    {F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut)}
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    {α : EuclideanSpace ℝ (Fin N) → ℝ} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (hα : IsAdequateAugmentationOn E F g α ρ₂) :
    IsAdequateAugmentationOn E F g α ρ₁ := by
  obtain ⟨hdiff, hlip, hcoer⟩ := hα
  exact ⟨hdiff, hlip, fun ρ' hρ' hρ'₁ ↦ hcoer ρ' hρ' (hρ'₁.trans hρ)⟩

/-- Every ball-adequate augmentation has locally Lipschitz gradient and is therefore `C^1`
(`ContDiff ℝ 1 α`). -/
theorem IsAdequateAugmentationOn.contDiff_one {nIn nOut N : ℕ}
    {E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ}
    {F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut)}
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    {α : EuclideanSpace ℝ (Fin N) → ℝ} {ρ : ℝ}
    (hα : IsAdequateAugmentationOn E F g α ρ) : ContDiff ℝ 1 α := by
  obtain ⟨hdiff, hlip, _⟩ := hα
  rw [contDiff_one_iff_fderiv]
  refine ⟨hdiff, ?_⟩
  have hgrad_cont : Continuous (gradient α) := by
    rw [continuous_iff_continuousAt]
    intro Λ₀
    let r : ℝ := ‖Λ₀‖ + 1
    have hr : 0 < r := by positivity
    obtain ⟨c, hc, hcr⟩ := hlip r hr
    have hlipOn : LipschitzOnWith ⟨c, hc.le⟩ (gradient α) (closedBall 0 r) :=
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
        rw [mem_closedBall_zero_iff] at hu hv
        rw [dist_eq_norm, dist_eq_norm]
        exact hcr u v hu hv
    have hnhds : closedBall (0 : EuclideanSpace ℝ (Fin N)) r ∈ 𝓝 Λ₀ :=
      closedBall_mem_nhds_of_mem (by rw [mem_ball_zero_iff]; linarith)
    exact hlipOn.continuousOn.continuousAt hnhds
  have hfderiv_eq : fderiv ℝ α = fun Λ ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (gradient α Λ) := by
    ext Λ v
    exact (hdiff Λ).hasGradientAt.hasFDerivAt.fderiv ▸ rfl
  rw [hfderiv_eq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).continuous.comp hgrad_cont

/-- Extraction of a uniform coercivity threshold `R > 0` on `Metric.ball 0 ρ` from
`IsAdequateAugmentationOn E F g α ρ`. -/
theorem IsAdequateAugmentationOn.exists_radius_ball {nIn nOut N : ℕ}
    {E : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut) → ℝ}
    {F : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nOut)}
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    {α : EuclideanSpace ℝ (Fin N) → ℝ} {ρ : ℝ}
    (hα : IsAdequateAugmentationOn E F g α ρ) :
    ∃ R > 0, ∀ (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin N)),
      x ∈ ball 0 ρ → R ≤ ‖Λ‖ →
        0 ≤ ⟪Λ, gradient (fun Λ' ↦ E (F x Λ') (g x) + α Λ') Λ⟫_ℝ := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · exact ⟨1, zero_lt_one, fun x _ hx ↦ False.elim (by
      rw [Metric.ball_eq_empty.mpr hρ] at hx
      exact hx)⟩
  · obtain ⟨_, _, hcoer⟩ := hα
    exact hcoer ρ hρ le_rfl

/-- Non-vacuity witness for `IsAdequateAugmentationOn`: the quadratic augmentation `Λ ↦ ‖Λ‖ ^ 2`
satisfies `IsAdequateAugmentationOn` for `squaredError` and any target map `g` on any ball
`Metric.ball 0 ρ`. -/
theorem isAdequateAugmentationOn_norm_sq_constZero {nIn nOut N : ℕ}
    (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)) (ρ : ℝ) :
    IsAdequateAugmentationOn (squaredError (n := nOut))
      (fun (_ : EuclideanSpace ℝ (Fin nIn)) (_ : EuclideanSpace ℝ (Fin N)) ↦
        (0 : EuclideanSpace ℝ (Fin nOut)))
      g (fun Λ : EuclideanSpace ℝ (Fin N) ↦ ‖Λ‖ ^ 2) ρ := by
  have hgrad : ∀ Λ : EuclideanSpace ℝ (Fin N),
      HasGradientAt (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w‖ ^ 2) ((2 : ℝ) • Λ) Λ := by
    intro Λ
    have h0 := TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin N)) Λ
    have hfun : (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - 0‖ ^ 2) = fun w ↦ ‖w‖ ^ 2 := by
      ext w
      simp
    have hvec : (2 : ℝ) • (Λ - 0) = (2 : ℝ) • Λ := by simp
    rwa [hfun, hvec] at h0
  refine ⟨fun Λ ↦ (hgrad Λ).differentiableAt, fun r _ ↦ ⟨2, zero_lt_two, fun Λ Λ' _ _ ↦ ?_⟩,
    fun ρ' _ _ ↦ ⟨1, zero_lt_one, fun x Λ _ _ ↦ ?_⟩⟩
  · rw [(hgrad Λ).gradient, (hgrad Λ').gradient, ← smul_sub, norm_smul,
      Real.norm_of_nonneg zero_le_two]
  · have hsum : HasGradientAt
        (fun w : EuclideanSpace ℝ (Fin N) ↦
          squaredError (0 : EuclideanSpace ℝ (Fin nOut)) (g x) + ‖w‖ ^ 2)
        ((2 : ℝ) • Λ) Λ :=
      (hgrad Λ).const_add _
    rw [hsum.gradient, inner_smul_right, real_inner_self_eq_norm_sq]
    positivity

/-- Uniform Lipschitzness of `∇_Λ f(·, x)` on `B_r(0) × s` (`` Condition (2c), L113).
-/
def IsUniformGradLipschitzOn {N nIn : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nIn) → ℝ)
    (r : ℝ) (s : Set (EuclideanSpace ℝ (Fin nIn))) : Prop :=
  ∃ M > 0, ∀ Λ Λ' : EuclideanSpace ℝ (Fin N), ∀ x ∈ s,
    Λ ∈ ball 0 r → Λ' ∈ ball 0 r →
      ‖gradient (fun w ↦ f w x) Λ - gradient (fun w ↦ f w x) Λ'‖ ≤ M * ‖Λ - Λ'‖

/-- Unfolding equivalence for `IsUniformGradLipschitzOn`. -/
theorem isUniformGradLipschitzOn_iff {N nIn : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin nIn) → ℝ)
    (r : ℝ) (s : Set (EuclideanSpace ℝ (Fin nIn))) :
    IsUniformGradLipschitzOn f r s ↔
      ∃ M > 0, ∀ Λ Λ' : EuclideanSpace ℝ (Fin N), ∀ x ∈ s,
        Λ ∈ ball 0 r → Λ' ∈ ball 0 r →
          ‖gradient (fun w ↦ f w x) Λ - gradient (fun w ↦ f w x) Λ'‖ ≤ M * ‖Λ - Λ'‖ :=
  Iff.rfl

end Papers.arxiv_2104_00539
