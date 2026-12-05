module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolga Ergen, Arda Sahiner, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Demystifying Batch Normalization in ReLU
   Networks: Equivalent Convex Optimization Models and Implicit Regularization",
   arXiv:2103.01499 (v3, ICLR 2022), https://arxiv.org/abs/2103.01499. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2103_01499.WhitenedEquivalence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Implicit Regularization of Gradient Descent for Batch Normalization

Gradient descent singular-value scaling between standard two-layer vector BN training and the
whitened weight-normalized formulation via genuine Fréchet gradients on Euclidean space
(Theorem 5.1, covering both unregularized-hidden-weight updates and the hidden-layer weight-decay
shift with counterexample), together with explicit ordered singular-value truncation (Section 5.2)
and equivalence to canonical `Matrix.truncatedSVD`, proved under standard Lean axioms.

## Main declarations

- **Loss, pre-activations, and GD steps**: `bnSquaredLoss`, `whitenedSquaredLoss`, `bnPreAct`,
  `whitenedPreAct`, `activeDiag`, `updateHiddenCol`, `updateWhitenedCol`, `gdStep`,
  `IsMatchedWhitenedIterate`.
- **Gradient & GD-step equivalences**: `hasGradientAt_whitened_non_hidden`,
  `thm_implicit_reg_non_hidden_grads`, `thm_implicit_reg_non_hidden_gdStep`,
  `hasGradientAt_whitenedSquaredLoss_q`, `hasGradientAt_bnSquaredLoss_w`, `thm_implicit_reg`,
  `thm_implicit_reg_reg_grad`, `implicit_reg_weight_decay_counterexample`.
- **Explicit singular-value truncation**: `singularCutoff`, `svdTruncate`,
  `svdTruncate_eq_full_of_le`, `svdTruncate_omits_cols`, `svdTruncate_rank_le`,
  `svdTruncate_error_sq`, `isPosCompactSVD_singularValues_eq`,
  `svdTruncate_error_sq_eq_truncatedSVD`, `svdTruncate_isLeast_frobenius_error`,
  `exists_orderedPosCompactSVD_truncatedSVD_eq`, `svdTruncate_isOrderedThinSVD_error_sq`,
  `literalCutoff`, `literalOneBasedCutoff`, `svdTruncate_literal_typo_counterexample`.

## Source correspondence

Corresponds to `iclr2022_conference.tex` (`arXiv:2103.01499v3`, ICLR 2022):
Theorem 5.1 (`679-684, 1552-1590`, Appendix E.2) and Section 5.2
(`704-710`, Eq. (20)). See `README.md#formalization-notes` for the `+ β • q_j`
hidden weight-decay term in Eq. (9) vs Lemma 5.1 and
for the `1{i ≥ k}` index-direction typo at `iclr2022_conference.tex:709`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_01499

open Matrix NeuralNetwork
open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {n d r m₁ C : ℕ}

private lemma toEuclideanLin_mul_apply {m p q : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin q)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_right {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin p)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  have h1 : ∀ k, (A.toEuclideanLin y).ofLp k = (A *ᵥ y.ofLp) k := fun _ ↦ rfl
  have h2 : ∀ k, (Aᵀ.toEuclideanLin x).ofLp k = (Aᵀ *ᵥ x.ofLp) k := fun _ ↦ rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, h1, h2, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma frobenius_norm_sq_eq_sum_sq {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin p, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp only [sq]

private lemma frobenius_norm_sq_eq_sum_colVec_sq {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    ‖A‖ ^ 2 = ∑ j : Fin p, ‖colVec A j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; simp

/-! ### 1. Loss Functions, Pre-Activations, and Coordinate Updates -/

/-- Squared Frobenius training loss `(1/2) ‖f_{v2}(X) - Y‖_F²` of a two-layer vector BN network. -/
def bnSquaredLoss (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ)
    (θ : TwoLayerVectorParams d m₁ C) : ℝ :=
  (1 / 2 : ℝ) * ‖θ.forward X - Y‖ ^ 2

lemma bnSquaredLoss_def (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ)
    (θ : TwoLayerVectorParams d m₁ C) :
    bnSquaredLoss X Y θ = (1 / 2 : ℝ) * ‖θ.forward X - Y‖ ^ 2 := by rfl

/-- Squared Frobenius training loss `(1/2) ‖f_{v2b}(U) - Y‖_F²` of the whitened network. -/
def whitenedSquaredLoss (U : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ)
    (θb : WhitenedVectorParams r m₁ C) : ℝ :=
  (1 / 2 : ℝ) * ‖θb.forward U - Y‖ ^ 2

lemma whitenedSquaredLoss_def (U : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ)
    (θb : WhitenedVectorParams r m₁ C) :
    whitenedSquaredLoss U Y θb = (1 / 2 : ℝ) * ‖θb.forward U - Y‖ ^ 2 := by rfl

/-- Pre-activation vector `BN_{γ_j,α_j}(X w_j^{(1)}) ∈ ℝⁿ` of neuron `j` in the BN model. -/
def bnPreAct (X : Matrix (Fin n) (Fin d) ℝ) (θ : TwoLayerVectorParams d m₁ C) (j : Fin m₁) :
    EuclideanSpace ℝ (Fin n) :=
  batchNormVec (X.toEuclideanLin (colVec θ.lastHidden.W j)) (θ.lastHidden.γ j) (θ.lastHidden.α j)

lemma bnPreAct_def (X : Matrix (Fin n) (Fin d) ℝ) (θ : TwoLayerVectorParams d m₁ C) (j : Fin m₁) :
    bnPreAct X θ j = batchNormVec (X.toEuclideanLin (colVec θ.lastHidden.W j))
      (θ.lastHidden.γ j) (θ.lastHidden.α j) := by rfl

/-- Pre-activation vector `(γ_j / ‖q_j‖₂) U q_j + (α_j / √n) 𝟏 ∈ ℝⁿ` in the whitened model. -/
def whitenedPreAct (U : Matrix (Fin n) (Fin r) ℝ) (θb : WhitenedVectorParams r m₁ C)
    (j : Fin m₁) : EuclideanSpace ℝ (Fin n) :=
  (θb.γ j / ‖θb.q j‖) • U.toEuclideanLin (θb.q j) + θb.α j • unitOnesVec n

lemma whitenedPreAct_def (U : Matrix (Fin n) (Fin r) ℝ) (θb : WhitenedVectorParams r m₁ C)
    (j : Fin m₁) :
    whitenedPreAct U θb j =
      (θb.γ j / ‖θb.q j‖) • U.toEuclideanLin (θb.q j) + θb.α j • unitOnesVec n := by rfl

/-- Diagonal ReLU active-set indicator matrix `D_j = diag(1[z_i ≥ 0]) ∈ ℝ^{n×n}`. -/
def activeDiag (z : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ if 0 ≤ z.ofLp i then (1 : ℝ) else 0

lemma activeDiag_def (z : EuclideanSpace ℝ (Fin n)) :
    activeDiag z = Matrix.diagonal fun i ↦ if 0 ≤ z.ofLp i then (1 : ℝ) else 0 := by rfl

@[simp]
lemma activeDiag_transpose (z : EuclideanSpace ℝ (Fin n)) : (activeDiag z)ᵀ = activeDiag z := by
  simp [activeDiag]

/-- Replace hidden weight column `j` of `θ` by `w ∈ ℝ^d`. -/
def updateHiddenCol (θ : TwoLayerVectorParams d m₁ C) (j : Fin m₁)
    (w : EuclideanSpace ℝ (Fin d)) : TwoLayerVectorParams d m₁ C :=
  ⟨θ.prefixLayers, ⟨matOfCols (Function.update (colVec θ.lastHidden.W) j w),
    θ.lastHidden.γ, θ.lastHidden.α⟩, θ.wOut⟩

lemma updateHiddenCol_def (θ : TwoLayerVectorParams d m₁ C) (j : Fin m₁)
    (w : EuclideanSpace ℝ (Fin d)) :
    updateHiddenCol θ j w = ⟨θ.prefixLayers,
      ⟨matOfCols (Function.update (colVec θ.lastHidden.W) j w),
        θ.lastHidden.γ, θ.lastHidden.α⟩, θ.wOut⟩ := by rfl

@[simp]
lemma updateHiddenCol_self (θ : TwoLayerVectorParams d m₁ C) (j : Fin m₁) :
    updateHiddenCol θ j (colVec θ.lastHidden.W j) = θ := by
  simp [updateHiddenCol]

/-- Replace whitened weight vector `j` of `θb` by `q ∈ ℝ^r`. -/
def updateWhitenedCol (θb : WhitenedVectorParams r m₁ C) (j : Fin m₁)
    (q : EuclideanSpace ℝ (Fin r)) : WhitenedVectorParams r m₁ C :=
  { θb with q := Function.update θb.q j q }

lemma updateWhitenedCol_def (θb : WhitenedVectorParams r m₁ C) (j : Fin m₁)
    (q : EuclideanSpace ℝ (Fin r)) :
    updateWhitenedCol θb j q = { θb with q := Function.update θb.q j q } := by rfl

@[simp]
lemma updateWhitenedCol_self (θb : WhitenedVectorParams r m₁ C) (j : Fin m₁) :
    updateWhitenedCol θb j (θb.q j) = θb := by
  simp [updateWhitenedCol]

/-- One gradient descent step `x ↦ x - η • ∇ f(x)` with step size `η` on a Hilbert space. -/
def gdStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (η : ℝ) (f : E → ℝ) (x : E) : E :=
  x - η • gradient f x

lemma gdStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (η : ℝ) (f : E → ℝ) (x : E) : gdStep η f x = x - η • gradient f x := by rfl

/-- Matching hypothesis at GD step `k`: identical `(γ, α, wOut)` and `q_j = Σ Vᵀ w_j^{(1)}`
for every neuron `j`. -/
def IsMatchedWhitenedIterate (D : Matrix.CompactSVD n d r) (θ : TwoLayerVectorParams d m₁ C)
    (θb : WhitenedVectorParams r m₁ C) : Prop :=
  θb.γ = θ.lastHidden.γ ∧ θb.α = θ.lastHidden.α ∧ θb.wOut = θ.wOut ∧
    ∀ j : Fin m₁, θb.q j = (Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin (colVec θ.lastHidden.W j)

lemma isMatchedWhitenedIterate_def (D : Matrix.CompactSVD n d r)
    (θ : TwoLayerVectorParams d m₁ C) (θb : WhitenedVectorParams r m₁ C) :
    IsMatchedWhitenedIterate D θ θb ↔ θb.γ = θ.lastHidden.γ ∧ θb.α = θ.lastHidden.α ∧
      θb.wOut = θ.wOut ∧ ∀ j : Fin m₁,
        θb.q j = (Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin (colVec θ.lastHidden.W j) := by rfl

lemma IsMatchedWhitenedIterate.eq_toWhitened {D : Matrix.CompactSVD n d r}
    {θ : TwoLayerVectorParams d m₁ C} {θb : WhitenedVectorParams r m₁ C}
    (h : IsMatchedWhitenedIterate D θ θb) : θb = toWhitenedVectorParams D θ := by
  rcases h with ⟨hγ, hα, hw, hq⟩
  refine WhitenedVectorParams.ext (funext fun j ↦ ?_)
    (hγ.trans (toWhitenedVectorParams_γ D θ).symm)
    (hα.trans (toWhitenedVectorParams_α D θ).symm)
    (hw.trans (toWhitenedVectorParams_wOut D θ).symm)
  rw [toWhitenedVectorParams_q, hq j]

private lemma toWhitenedVectorParams_update_γ (D : Matrix.CompactSVD n d r)
    (θ : TwoLayerVectorParams d m₁ C) (j : Fin m₁) (g : ℝ) :
    toWhitenedVectorParams D { θ with lastHidden.γ := Function.update θ.lastHidden.γ j g } =
      ⟨(toWhitenedVectorParams D θ).q, Function.update θ.lastHidden.γ j g,
        θ.lastHidden.α, θ.wOut⟩ := by
  refine WhitenedVectorParams.ext (funext fun x ↦ ?_) ?_ ?_ ?_
  · rw [toWhitenedVectorParams_q, toWhitenedVectorParams_q]
  · rw [toWhitenedVectorParams_γ]
  · rw [toWhitenedVectorParams_α]
  · rw [toWhitenedVectorParams_wOut]

private lemma toWhitenedVectorParams_update_α (D : Matrix.CompactSVD n d r)
    (θ : TwoLayerVectorParams d m₁ C) (j : Fin m₁) (a : ℝ) :
    toWhitenedVectorParams D { θ with lastHidden.α := Function.update θ.lastHidden.α j a } =
      ⟨(toWhitenedVectorParams D θ).q, θ.lastHidden.γ,
        Function.update θ.lastHidden.α j a, θ.wOut⟩ := by
  refine WhitenedVectorParams.ext (funext fun x ↦ ?_) ?_ ?_ ?_
  · rw [toWhitenedVectorParams_q, toWhitenedVectorParams_q]
  · rw [toWhitenedVectorParams_γ]
  · rw [toWhitenedVectorParams_α]
  · rw [toWhitenedVectorParams_wOut]

private lemma toWhitenedVectorParams_update_wOut (D : Matrix.CompactSVD n d r)
    (θ : TwoLayerVectorParams d m₁ C) (j : Fin m₁) (w : EuclideanSpace ℝ (Fin C)) :
    toWhitenedVectorParams D { θ with wOut := Function.update θ.wOut j w } =
      ⟨(toWhitenedVectorParams D θ).q, θ.lastHidden.γ,
        θ.lastHidden.α, Function.update θ.wOut j w⟩ := by
  refine WhitenedVectorParams.ext (funext fun x ↦ ?_) ?_ ?_ ?_
  · rw [toWhitenedVectorParams_q, toWhitenedVectorParams_q]
  · rw [toWhitenedVectorParams_γ]
  · rw [toWhitenedVectorParams_α]
  · rw [toWhitenedVectorParams_wOut]

private lemma toWhitenedVectorParams_updateHiddenCol (D : Matrix.CompactSVD n d r)
    (θ : TwoLayerVectorParams d m₁ C) (j : Fin m₁) (w : EuclideanSpace ℝ (Fin d)) :
    toWhitenedVectorParams D (updateHiddenCol θ j w) =
      updateWhitenedCol (toWhitenedVectorParams D θ) j
        ((Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin w) := by
  refine WhitenedVectorParams.ext (funext fun x ↦ ?_) ?_ ?_ ?_
  · rw [toWhitenedVectorParams_q, updateWhitenedCol_def]
    dsimp only
    rw [updateHiddenCol_def, colVec_matOfCols]
    rcases eq_or_ne x j with rfl | hne
    · simp
    · simp [hne]
  · rw [toWhitenedVectorParams_γ, updateWhitenedCol_def, updateHiddenCol_def,
      toWhitenedVectorParams_γ]
  · rw [toWhitenedVectorParams_α, updateWhitenedCol_def, updateHiddenCol_def,
      toWhitenedVectorParams_α]
  · rw [toWhitenedVectorParams_wOut, updateWhitenedCol_def, updateHiddenCol_def,
      toWhitenedVectorParams_wOut]

private lemma whitenedPreAct_toWhitened {X : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (θ : TwoLayerVectorParams d m₁ C) (j : Fin m₁) :
    whitenedPreAct D.U (toWhitenedVectorParams D θ) j = bnPreAct X θ j := by
  have hU := hD.1
  have hvec := whitenedDir_map_eq_centerVec hD (colVec θ.lastHidden.W j)
  have hnorm : ‖(toWhitenedVectorParams D θ).q j‖ =
      ‖centerVec (X.toEuclideanLin (colVec θ.lastHidden.W j))‖ := by
    rw [← norm_whitened_map_eq hU, toWhitenedVectorParams_q, hvec]
  rw [whitenedPreAct_def, bnPreAct_def, batchNormVec_def, toWhitenedVectorParams_γ,
    toWhitenedVectorParams_α, hnorm, toWhitenedVectorParams_q, hvec]

/-! ### 2. Outer-Product and Smooth ReLU Calculus Helpers -/

private def outerMat (u : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin C)) :
    Matrix (Fin n) (Fin C) ℝ :=
  Matrix.vecMulVec (fun i ↦ u.ofLp i) (fun c ↦ w.ofLp c)

private lemma hasGradientAt_outerMat_left (M₀ : Matrix (Fin n) (Fin C) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) (w₀ : EuclideanSpace ℝ (Fin C)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖M₀ + outerMat u w₀‖ ^ 2)
      ((M₀ + outerMat u₀ w₀).toEuclideanLin w₀) u₀ := by
  set R := M₀ + outerMat u₀ w₀
  rw [hasGradientAt_iff_isLittleO]
  have heq : (fun u ↦ (1 / 2 : ℝ) * ‖M₀ + outerMat u w₀‖ ^ 2 - (1 / 2 : ℝ) * ‖R‖ ^ 2 -
      ⟪R.toEuclideanLin w₀, u - u₀⟫_ℝ) =
      fun u ↦ ((1 / 2 : ℝ) * ‖w₀‖ ^ 2) * ‖u - u₀‖ ^ 2 := by
    ext u; set δ := u - u₀
    have hlin : M₀ + outerMat u w₀ = R + outerMat δ w₀ := by
      ext i c; simp [R, δ, outerMat, Matrix.vecMulVec_apply, sub_mul]
    have hin : ⟪R, outerMat δ w₀⟫_ℝ = ⟪R.toEuclideanLin w₀, δ⟫_ℝ := by
      have h1 : ∀ i, (R.toEuclideanLin w₀).ofLp i = (R *ᵥ w₀.ofLp) i := fun _ ↦ rfl
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, outerMat, Matrix.vecMulVec_apply, h1, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hns : ‖outerMat δ w₀‖ ^ 2 = ‖δ‖ ^ 2 * ‖w₀‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, EuclideanSpace.norm_eq δ, EuclideanSpace.norm_eq w₀,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by
        simp only [outerMat, Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs]; ring
    rw [hlin, norm_add_sq_real, hin, hns]; ring
  rw [heq]
  have ho := hasGradientAt_iff_isLittleO.mp (TauCeti.hasGradientAt_norm_sq_sub u₀ u₀)
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, smul_zero, inner_zero_left] at ho
  exact ho.const_mul_left _

private lemma hasGradientAt_outerMat_right (M₀ : Matrix (Fin n) (Fin C) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) (w₀ : EuclideanSpace ℝ (Fin C)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin C) ↦ (1 / 2 : ℝ) * ‖M₀ + outerMat u₀ w‖ ^ 2)
      ((M₀ + outerMat u₀ w₀)ᵀ.toEuclideanLin u₀) w₀ := by
  have htr : ∀ w, ‖M₀ + outerMat u₀ w‖ ^ 2 = ‖M₀ᵀ + outerMat w u₀‖ ^ 2 := fun w ↦ by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [outerMat, Matrix.vecMulVec_apply, mul_comm]
  have hmat : (M₀ + outerMat u₀ w₀)ᵀ = M₀ᵀ + outerMat w₀ u₀ := by
    ext c i; simp [outerMat, Matrix.vecMulVec_apply, mul_comm]
  simp_rw [htr, hmat]; exact hasGradientAt_outerMat_left M₀ᵀ w₀ u₀

private lemma activeDiag_apply_ofLp (z u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((activeDiag z).toEuclideanLin u).ofLp i = (if 0 ≤ z.ofLp i then 1 else 0) * u.ofLp i := by
  change ((activeDiag z) *ᵥ u.ofLp) i = _; simp [activeDiag, Matrix.mulVec_diagonal]

private lemma activeDiag_toEuclideanLin_self (z : EuclideanSpace ℝ (Fin n)) :
    (activeDiag z).toEuclideanLin z = reluVec z := by
  ext i; rw [activeDiag_apply_ofLp, reluVec_ofLp_apply]
  split_ifs with h
  · simp [relu_eq_self_of_nonneg h]
  · simp [relu_eq_zero_of_nonpos (le_of_not_ge h)]

private lemma hasFDerivAt_reluVec {z : EuclideanSpace ℝ (Fin n)} (hz : ∀ i : Fin n, z.ofLp i ≠ 0) :
    HasFDerivAt reluVec (activeDiag z).toEuclideanLin.toContinuousLinearMap z := by
  have hall : ∀ᶠ u : EuclideanSpace ℝ (Fin n) in nhds z, ∀ i : Fin n,
      (reluVec u).ofLp i = ((activeDiag z).toEuclideanLin u).ofLp i := by
    rw [Filter.eventually_all]; intro i
    have hcont := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).continuousAt (x := z)
    rcases lt_or_gt_of_ne (hz i) with hlt | hgt
    · filter_upwards [hcont.eventually (Iio_mem_nhds hlt)] with u hu
      rw [reluVec_ofLp_apply, activeDiag_apply_ofLp, relu_eq_zero_of_nonpos hu.le]
      simp [not_le.mpr hlt]
    · filter_upwards [hcont.eventually (Ioi_mem_nhds hgt)] with u hu
      rw [reluVec_ofLp_apply, activeDiag_apply_ofLp, relu_eq_self_of_nonneg hu.le]; simp [hgt.le]
  refine (activeDiag z).toEuclideanLin.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [hall] with u hu; ext i; exact hu i

section HilbertCalc
variable {E E₁ E₂ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

private lemma hasGradientAt_comp_fderiv {f : E₂ → ℝ} {grad : E₂} {h : E₁ → E₂} {L : E₁ →L[ℝ] E₂}
    {x : E₁} (hf : HasGradientAt f grad (h x)) (hh : HasFDerivAt h L x) :
    HasGradientAt (fun y ↦ f (h y)) (L.adjoint grad) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  have heq : (InnerProductSpace.toDual ℝ E₂ grad).comp L =
      InnerProductSpace.toDual ℝ E₁ (L.adjoint grad) := by
    ext v; simp [ContinuousLinearMap.adjoint_inner_left]
  exact heq ▸ hf.comp x hh

private lemma hasGradientAt_add_fn {f g : E → ℝ} {f' g' x : E} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).add (hasGradientAt_iff_hasFDerivAt.mp hg)

private lemma gradient_add_const_eq (f : E → ℝ) (c : ℝ) (x : E) :
    gradient (fun y ↦ f y + c) x = gradient f x :=
  (InnerProductSpace.toDual ℝ E).injective (by simp [toDual_gradient])

private lemma hasGradientAt_add_const {f : E → ℝ} {grad x : E} (c : ℝ)
    (hf : HasGradientAt f grad x) : HasGradientAt (fun y ↦ f y + c) grad x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  exact hf.add_const c

private lemma hasGradientAt_comp_deriv {f : E → ℝ} {grad : E} {c : ℝ → E} {c' : E} {t : ℝ}
    (hf : HasGradientAt f grad (c t)) (hc : HasDerivAt c c' t) :
    HasGradientAt (fun s ↦ f (c s)) ⟪grad, c'⟫_ℝ t :=
  ((hasGradientAt_iff_hasFDerivAt.mp hf).comp_hasDerivAt t hc).hasGradientAt'

private lemma hasGradientAt_sum_norm_sq_update (β c : ℝ) (f : Fin m₁ → E) (j : Fin m₁) :
    HasGradientAt (fun v : E ↦ (β / 2) * (∑ x : Fin m₁, ‖Function.update f j v x‖ ^ 2) + c)
      (β • f j) (f j) := by
  let c' := (β / 2) * (∑ x ∈ Finset.univ.erase j, ‖f x‖ ^ 2) + c
  have heq : (fun v : E ↦ (β / 2) * (∑ x : Fin m₁, ‖Function.update f j v x‖ ^ 2) + c) =
      fun v : E ↦ β / 2 * ‖v‖ ^ 2 + c' := by
    ext v; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    have her : (∑ x ∈ Finset.univ.erase j, ‖Function.update f j v x‖ ^ 2) =
        ∑ x ∈ Finset.univ.erase j, ‖f x‖ ^ 2 :=
      Finset.sum_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [her]; dsimp only [c']; ring
  rw [heq]; exact TauCeti.hasGradientAt_mul_norm_sq_add β c' (f j)

private lemma gdStep_loss_add_reg {L R R₂ : E → ℝ} {gL : E} (η β c₁ c₂ : ℝ) (f : Fin m₁ → E)
    (j : Fin m₁) (hL : HasGradientAt L gL (f j))
    (h1 : R = fun v ↦ L v + ((β / 2) * (∑ x, ‖Function.update f j v x‖ ^ 2) + c₁))
    (h2 : R = fun v ↦ R₂ v + c₂) :
    let step := f j - η • (gradient L (f j) + β • f j)
    gdStep η R (f j) = step ∧ gdStep η R₂ (f j) = step := by
  intro step
  have hR : gdStep η R (f j) = step := by
    rw [gdStep_def, h1, (hasGradientAt_add_fn hL.differentiableAt.hasGradientAt
      (hasGradientAt_sum_norm_sq_update β c₁ f j)).gradient]
  exact ⟨hR, by rw [← hR, gdStep_def, gdStep_def, h2, gradient_add_const_eq]⟩
end HilbertCalc

private lemma adjoint_toEuclideanLin_clm {m p : ℕ} (M : Matrix (Fin p) (Fin m) ℝ) :
    M.toEuclideanLin.toContinuousLinearMap.adjoint = Mᵀ.toEuclideanLin.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]; exact inner_toEuclideanLin_right M v u

private lemma hasFDerivAt_unitNormalize {q₀ : EuclideanSpace ℝ (Fin r)} (hq : q₀ ≠ 0) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin r) ↦ ‖q‖⁻¹ • q)
      (‖q₀‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r)) -
        ((‖q₀‖ ^ 3)⁻¹ • innerSL ℝ q₀).smulRight q₀) q₀ := by
  have hprod := (HasDerivAt.comp_hasFDerivAt q₀ (hasDerivAt_inv (norm_ne_zero_iff.mpr hq))
    (TauCeti.hasFDerivAt_norm_of_ne hq)).smul (hasFDerivAt_id q₀)
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, Function.comp_apply, id_eq]
  rw [← smul_assoc, smul_eq_mul, smul_eq_mul, sub_eq_add_neg, ← neg_smul]
  congr 1
  have hp : (‖q₀‖ ^ 2)⁻¹ * ‖q₀‖⁻¹ = (‖q₀‖ ^ 3)⁻¹ := by rw [← mul_inv, ← pow_succ]
  rw [← hp]; ring

private def whitenedRest (U : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ)
    (θb : WhitenedVectorParams r m₁ C) (j : Fin m₁) : Matrix (Fin n) (Fin C) ℝ :=
  (∑ j' ∈ Finset.univ.erase j, outerMat (reluVec (whitenedPreAct U θb j')) (θb.wOut j')) - Y

private lemma whitenedRest_add_outerMat (U : Matrix (Fin n) (Fin r) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (θb : WhitenedVectorParams r m₁ C) (j : Fin m₁) :
    whitenedRest U Y θb j + outerMat (reluVec (whitenedPreAct U θb j)) (θb.wOut j) =
      θb.forward U - Y := by
  rw [WhitenedVectorParams.forward_def, whitenedRest, sub_add_eq_add_sub,
    add_comm _ (outerMat _ _), Finset.add_sum_erase Finset.univ
      (fun j' ↦ outerMat (reluVec (whitenedPreAct U θb j')) (θb.wOut j')) (Finset.mem_univ j)]
  rfl

private lemma whitenedSquaredLoss_eq_single (U : Matrix (Fin n) (Fin r) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (θb θb' : WhitenedVectorParams r m₁ C) (j : Fin m₁)
    (hother : ∀ x ≠ j, θb'.q x = θb.q x ∧ θb'.γ x = θb.γ x ∧ θb'.α x = θb.α x ∧
      θb'.wOut x = θb.wOut x) :
    whitenedSquaredLoss U Y θb' = (1 / 2 : ℝ) *
      ‖whitenedRest U Y θb j + outerMat (reluVec (whitenedPreAct U θb' j)) (θb'.wOut j)‖ ^ 2 := by
  rw [whitenedSquaredLoss_def, WhitenedVectorParams.forward_def]
  change (1 / 2 : ℝ) *
    ‖(∑ x : Fin m₁, outerMat (reluVec (whitenedPreAct U θb' x)) (θb'.wOut x)) - Y‖ ^ 2 = _
  rw [← Finset.add_sum_erase Finset.univ
    (fun x ↦ outerMat (reluVec (whitenedPreAct U θb' x)) (θb'.wOut x)) (Finset.mem_univ j)]
  have her : (∑ x ∈ Finset.univ.erase j, outerMat (reluVec (whitenedPreAct U θb' x)) (θb'.wOut x)) =
      ∑ x ∈ Finset.univ.erase j, outerMat (reluVec (whitenedPreAct U θb x)) (θb.wOut x) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rcases hother x (Finset.ne_of_mem_erase hx) with ⟨hq, hγ, hα, hw⟩
      simp [whitenedPreAct, hq, hγ, hα, hw]
  rw [her, whitenedRest, add_comm, sub_add_eq_add_sub]

private lemma hasGradientAt_whitened_preAct_loss (U : Matrix (Fin n) (Fin r) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (θb : WhitenedVectorParams r m₁ C) (j : Fin m₁)
    (hz : ∀ i : Fin n, (whitenedPreAct U θb j).ofLp i ≠ 0) :
    HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * ‖whitenedRest U Y θb j + outerMat (reluVec z) (θb.wOut j)‖ ^ 2)
      ((activeDiag (whitenedPreAct U θb j) * (θb.forward U - Y)).toEuclideanLin (θb.wOut j))
      (whitenedPreAct U θb j) := by
  have hg := hasGradientAt_outerMat_left (whitenedRest U Y θb j)
    (reluVec (whitenedPreAct U θb j)) (θb.wOut j)
  rw [whitenedRest_add_outerMat] at hg
  have hcomp := hasGradientAt_comp_fderiv hg (hasFDerivAt_reluVec hz)
  rw [adjoint_toEuclideanLin_clm, activeDiag_transpose] at hcomp
  convert hcomp using 1; rw [toEuclideanLin_mul_apply]; rfl

/-! ### 3. Implicit Regularization of Gradient Descent (`thm:implicit_reg`) -/

/-- Explicit Fréchet gradients of `whitenedSquaredLoss` in `γ_j`, `α_j`, and `wOut_j` on the
smooth pre-activation locus. -/
theorem hasGradientAt_whitened_non_hidden (U : Matrix (Fin n) (Fin r) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (θb : WhitenedVectorParams r m₁ C) (j : Fin m₁)
    (hz : ∀ i : Fin n, (whitenedPreAct U θb j).ofLp i ≠ 0) :
    let z := whitenedPreAct U θb j
    let R := θb.forward U - Y
    let p := (activeDiag z * R).toEuclideanLin (θb.wOut j)
    HasGradientAt (fun g ↦ whitenedSquaredLoss U Y { θb with γ := Function.update θb.γ j g })
        (‖θb.q j‖⁻¹ * ⟪p, U.toEuclideanLin (θb.q j)⟫_ℝ) (θb.γ j) ∧
      HasGradientAt (fun a ↦ whitenedSquaredLoss U Y { θb with α := Function.update θb.α j a })
        ⟪p, unitOnesVec n⟫_ℝ (θb.α j) ∧
      HasGradientAt
          (fun w ↦ whitenedSquaredLoss U Y { θb with wOut := Function.update θb.wOut j w })
          ((Rᵀ * activeDiag z).toEuclideanLin z) (θb.wOut j) := by
  intro z R p
  have hloss : HasGradientAt
      (fun u ↦ (1 / 2 : ℝ) * ‖whitenedRest U Y θb j + outerMat (reluVec u) (θb.wOut j)‖ ^ 2)
      p z := hasGradientAt_whitened_preAct_loss U Y θb j hz
  refine ⟨?_, ?_, ?_⟩
  · have hfun : (fun g ↦ whitenedSquaredLoss U Y { θb with γ := Function.update θb.γ j g }) =
        fun g ↦ (1 / 2 : ℝ) * ‖whitenedRest U Y θb j + outerMat (reluVec
          ((g / ‖θb.q j‖) • U.toEuclideanLin (θb.q j) + θb.α j • unitOnesVec n))
            (θb.wOut j)‖ ^ 2 := by
      ext g; rw [whitenedSquaredLoss_eq_single U Y θb _ j]
      · simp [whitenedPreAct]
      · intro x hx; simp [hx]
    have hc : HasDerivAt (fun g : ℝ ↦ (g / ‖θb.q j‖) • U.toEuclideanLin (θb.q j) +
        θb.α j • unitOnesVec n) (‖θb.q j‖⁻¹ • U.toEuclideanLin (θb.q j)) (θb.γ j) := by
      simpa [div_eq_mul_inv, one_mul] using
        (((hasDerivAt_id (θb.γ j)).mul_const ‖θb.q j‖⁻¹).smul_const
          (U.toEuclideanLin (θb.q j))).add_const (θb.α j • unitOnesVec n)
    rw [hfun, ← inner_smul_right]; exact hasGradientAt_comp_deriv hloss hc
  · have hfun : (fun a ↦ whitenedSquaredLoss U Y { θb with α := Function.update θb.α j a }) =
        fun a ↦ (1 / 2 : ℝ) * ‖whitenedRest U Y θb j + outerMat (reluVec
          ((θb.γ j / ‖θb.q j‖) • U.toEuclideanLin (θb.q j) + a • unitOnesVec n))
            (θb.wOut j)‖ ^ 2 := by
      ext a; rw [whitenedSquaredLoss_eq_single U Y θb _ j]
      · simp [whitenedPreAct]
      · intro x hx; simp [hx]
    have hc : HasDerivAt (fun a : ℝ ↦ (θb.γ j / ‖θb.q j‖) • U.toEuclideanLin (θb.q j) +
        a • unitOnesVec n) (unitOnesVec n) (θb.α j) := by
      simpa using ((hasDerivAt_id (θb.α j)).smul_const (unitOnesVec n)).const_add
        ((θb.γ j / ‖θb.q j‖) • U.toEuclideanLin (θb.q j))
    rw [hfun]; exact hasGradientAt_comp_deriv hloss hc
  · have hfun : (fun w ↦ whitenedSquaredLoss U Y { θb with wOut := Function.update θb.wOut j w }) =
        fun w ↦ (1 / 2 : ℝ) * ‖whitenedRest U Y θb j + outerMat (reluVec z) w‖ ^ 2 := by
      ext w; rw [whitenedSquaredLoss_eq_single U Y θb _ j]
      · simp [z, whitenedPreAct]
      · intro x hx; simp [hx]
    have hw := hasGradientAt_outerMat_right (whitenedRest U Y θb j) (reluVec z) (θb.wOut j)
    rw [whitenedRest_add_outerMat] at hw
    rw [hfun, toEuclideanLin_mul_apply, activeDiag_toEuclideanLin_self]; exact hw

/-- Equal Fréchet gradients and explicit formulas in `γ_j`, `α_j`, and `wOut_j` for the BN
and whitened squared training losses under `IsMatchedWhitenedIterate` on the smooth locus. -/
theorem thm_implicit_reg_non_hidden_grads {X : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (Y : Matrix (Fin n) (Fin C) ℝ) {θ : TwoLayerVectorParams d m₁ C}
    {θb : WhitenedVectorParams r m₁ C} (hmatch : IsMatchedWhitenedIterate D θ θb)
    (j : Fin m₁) (hz : ∀ i : Fin n, (bnPreAct X θ j).ofLp i ≠ 0) :
    let z := bnPreAct X θ j
    let R := θ.forward X - Y
    let p := (activeDiag z * R).toEuclideanLin (θ.wOut j)
    let x₀ := centerVec (X.toEuclideanLin (colVec θ.lastHidden.W j))
    let Lγ := fun g ↦
      bnSquaredLoss X Y { θ with lastHidden.γ := Function.update θ.lastHidden.γ j g }
    let Lα := fun a ↦
      bnSquaredLoss X Y { θ with lastHidden.α := Function.update θ.lastHidden.α j a }
    let LW := fun w ↦ bnSquaredLoss X Y { θ with wOut := Function.update θ.wOut j w }
    (HasGradientAt Lγ (‖x₀‖⁻¹ * ⟪p, x₀⟫_ℝ) (θ.lastHidden.γ j) ∧ gradient Lγ (θ.lastHidden.γ j) =
      gradient (fun g ↦ whitenedSquaredLoss D.U Y { θb with γ := Function.update θb.γ j g })
        (θb.γ j)) ∧
    (HasGradientAt Lα ⟪p, unitOnesVec n⟫_ℝ (θ.lastHidden.α j) ∧ gradient Lα (θ.lastHidden.α j) =
      gradient (fun a ↦ whitenedSquaredLoss D.U Y { θb with α := Function.update θb.α j a })
        (θb.α j)) ∧
    (HasGradientAt LW ((Rᵀ * activeDiag z).toEuclideanLin z) (θ.wOut j) ∧
      gradient LW (θ.wOut j) = gradient
        (fun w ↦ whitenedSquaredLoss D.U Y { θb with wOut := Function.update θb.wOut j w })
        (θb.wOut j)) := by
  intro z R p x₀ Lγ Lα LW
  have hθb := hmatch.eq_toWhitened; subst hθb
  have hU := hD.1
  have hvec := whitenedDir_map_eq_centerVec hD (colVec θ.lastHidden.W j)
  have hnorm : ‖(toWhitenedVectorParams D θ).q j‖ = ‖x₀‖ := by
    rw [← norm_whitened_map_eq hU, toWhitenedVectorParams_q, hvec]
  have hpre := whitenedPreAct_toWhitened hD θ j
  rcases hasGradientAt_whitened_non_hidden D.U Y (toWhitenedVectorParams D θ) j (hpre.symm ▸ hz)
    with ⟨hγ, hα, hw⟩
  have hEqG : Lγ = fun g ↦ whitenedSquaredLoss D.U Y
      ⟨(toWhitenedVectorParams D θ).q, Function.update θ.lastHidden.γ j g,
        θ.lastHidden.α, θ.wOut⟩ := by
    ext g; dsimp only [Lγ]
    rw [bnSquaredLoss_def, ← toWhitenedVectorParams_forward hD, ← whitenedSquaredLoss_def,
      toWhitenedVectorParams_update_γ]
  have hEqA : Lα = fun a ↦ whitenedSquaredLoss D.U Y
      ⟨(toWhitenedVectorParams D θ).q, θ.lastHidden.γ,
        Function.update θ.lastHidden.α j a, θ.wOut⟩ := by
    ext a; dsimp only [Lα]
    rw [bnSquaredLoss_def, ← toWhitenedVectorParams_forward hD, ← whitenedSquaredLoss_def,
      toWhitenedVectorParams_update_α]
  have hEqW : LW = fun w ↦ whitenedSquaredLoss D.U Y
      ⟨(toWhitenedVectorParams D θ).q, θ.lastHidden.γ,
        θ.lastHidden.α, Function.update θ.wOut j w⟩ := by
    ext w; dsimp only [LW]
    rw [bnSquaredLoss_def, ← toWhitenedVectorParams_forward hD, ← whitenedSquaredLoss_def,
      toWhitenedVectorParams_update_wOut]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hEqG]
    simp_rw [toWhitenedVectorParams_γ, toWhitenedVectorParams_α, toWhitenedVectorParams_wOut,
      toWhitenedVectorParams_forward hD, hpre, hnorm, toWhitenedVectorParams_q, hvec] at hγ
    exact hγ
  · rw [hEqG]; simp_rw [toWhitenedVectorParams_γ, toWhitenedVectorParams_α,
      toWhitenedVectorParams_wOut]
  · rw [hEqA]
    simp_rw [toWhitenedVectorParams_γ, toWhitenedVectorParams_α, toWhitenedVectorParams_wOut,
      toWhitenedVectorParams_forward hD, hpre] at hα
    exact hα
  · rw [hEqA]; simp_rw [toWhitenedVectorParams_γ, toWhitenedVectorParams_α,
      toWhitenedVectorParams_wOut]
  · rw [hEqW]
    simp_rw [toWhitenedVectorParams_γ, toWhitenedVectorParams_α, toWhitenedVectorParams_wOut,
      toWhitenedVectorParams_forward hD, hpre] at hw
    exact hw
  · rw [hEqW]; simp_rw [toWhitenedVectorParams_γ, toWhitenedVectorParams_α,
      toWhitenedVectorParams_wOut]

/-- Identical weight-decay GD updates `x - η • (∇ L + β • x)` for `γ_j`, `α_j`, and `wOut_j` on
`deepVectorPrimalObj` and `whitenedVectorObj` (and on `twoLayerVectorNoHiddenRegObj`). -/
theorem thm_implicit_reg_non_hidden_gdStep {X : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (Y : Matrix (Fin n) (Fin C) ℝ) (β η : ℝ) {θ : TwoLayerVectorParams d m₁ C}
    {θb : WhitenedVectorParams r m₁ C} (hmatch : IsMatchedWhitenedIterate D θ θb)
    (j : Fin m₁) (hz : ∀ i : Fin n, (bnPreAct X θ j).ofLp i ≠ 0) :
    let Lγ := fun g ↦
      bnSquaredLoss X Y { θ with lastHidden.γ := Function.update θ.lastHidden.γ j g }
    let Lα := fun a ↦
      bnSquaredLoss X Y { θ with lastHidden.α := Function.update θ.lastHidden.α j a }
    let LW := fun w ↦ bnSquaredLoss X Y { θ with wOut := Function.update θ.wOut j w }
    let sγ := θ.lastHidden.γ j - η * (gradient Lγ (θ.lastHidden.γ j) + β * θ.lastHidden.γ j)
    let sα := θ.lastHidden.α j - η * (gradient Lα (θ.lastHidden.α j) + β * θ.lastHidden.α j)
    let sW := θ.wOut j - η • (gradient LW (θ.wOut j) + β • θ.wOut j)
    (gdStep η (fun g ↦ deepVectorPrimalObj X Y β
          { θ with lastHidden.γ := Function.update θ.lastHidden.γ j g }) (θ.lastHidden.γ j) = sγ ∧
      gdStep η (fun g ↦ whitenedVectorObj D.U Y β { θb with γ := Function.update θb.γ j g })
        (θb.γ j) = sγ) ∧
    (gdStep η (fun a ↦ deepVectorPrimalObj X Y β
          { θ with lastHidden.α := Function.update θ.lastHidden.α j a }) (θ.lastHidden.α j) = sα ∧
      gdStep η (fun a ↦ whitenedVectorObj D.U Y β { θb with α := Function.update θb.α j a })
        (θb.α j) = sα) ∧
    (gdStep η (fun w ↦ deepVectorPrimalObj X Y β { θ with wOut := Function.update θ.wOut j w })
          (θ.wOut j) = sW ∧
      gdStep η (fun w ↦ whitenedVectorObj D.U Y β { θb with wOut := Function.update θb.wOut j w })
        (θb.wOut j) = sW) := by
  intro Lγ Lα LW sγ sα sW
  rcases thm_implicit_reg_non_hidden_grads hD Y hmatch j hz with ⟨⟨hγ, _⟩, ⟨hα, _⟩, ⟨hw, _⟩⟩
  have hθb := hmatch.eq_toWhitened; subst hθb
  simp_rw [toWhitenedVectorParams_γ, toWhitenedVectorParams_α, toWhitenedVectorParams_wOut]
  let cW := (β / 2) * ‖θ.lastHidden.W‖ ^ 2
  refine ⟨gdStep_loss_add_reg η β ((β / 2) * (∑ x, (θ.lastHidden.α x ^ 2 + ‖θ.wOut x‖ ^ 2)) + cW)
      cW θ.lastHidden.γ j hγ ?_ ?_,
    gdStep_loss_add_reg η β ((β / 2) * (∑ x, (θ.lastHidden.γ x ^ 2 + ‖θ.wOut x‖ ^ 2)) + cW)
      cW θ.lastHidden.α j hα ?_ ?_,
    gdStep_loss_add_reg η β ((β / 2) * (∑ x, (θ.lastHidden.γ x ^ 2 + θ.lastHidden.α x ^ 2)) + cW)
      cW θ.wOut j hw ?_ ?_⟩
  · ext g; rw [deepVectorPrimalObj_twoLayer_eq, twoLayerVectorNoHiddenRegObj_def]
    dsimp only [Lγ]; rw [bnSquaredLoss_def]
    simp only [cW, Real.norm_eq_abs, sq_abs, add_assoc, Finset.sum_add_distrib]; ring
  · ext g; rw [deepVectorPrimalObj_twoLayer_eq, ← toWhitenedVectorParams_obj hD,
      toWhitenedVectorParams_update_γ]
  · ext a; rw [deepVectorPrimalObj_twoLayer_eq, twoLayerVectorNoHiddenRegObj_def]
    dsimp only [Lα]; rw [bnSquaredLoss_def]
    simp only [cW, Real.norm_eq_abs, sq_abs, add_assoc, Finset.sum_add_distrib]; ring
  · ext a; rw [deepVectorPrimalObj_twoLayer_eq, ← toWhitenedVectorParams_obj hD,
      toWhitenedVectorParams_update_α]
  · ext w; rw [deepVectorPrimalObj_twoLayer_eq, twoLayerVectorNoHiddenRegObj_def]
    dsimp only [LW]; rw [bnSquaredLoss_def, Finset.sum_add_distrib]; dsimp only [cW]; ring
  · ext w; rw [deepVectorPrimalObj_twoLayer_eq, ← toWhitenedVectorParams_obj hD,
      toWhitenedVectorParams_update_wOut]

private lemma whitened_q_grad_adjoint (U : Matrix (Fin n) (Fin r) ℝ) (γ : ℝ)
    (q₀ gU : EuclideanSpace ℝ (Fin r)) (p : EuclideanSpace ℝ (Fin n))
    (hgU : Uᵀ.toEuclideanLin p = gU) :
    ((γ • U.toEuclideanLin.toContinuousLinearMap).comp
      (‖q₀‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r)) -
        ((‖q₀‖ ^ 3)⁻¹ • innerSL ℝ q₀).smulRight q₀)).adjoint p =
      (γ / ‖q₀‖) • gU - ((γ / ‖q₀‖ ^ 3) * ⟪q₀, gU⟫_ℝ) • q₀ := by
  refine ext_inner_right ℝ fun dq ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, coe_innerSL_apply]
  rw [inner_smul_right, inner_toEuclideanLin_right, hgU, inner_sub_right, inner_sub_left,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, real_inner_comm gU q₀,
    conj_trivial, conj_trivial]
  ring

/-- Explicit Fréchet gradient of `whitenedSquaredLoss` with respect to `q_j` on the smooth locus
`q_j ≠ 0` and nonzero pre-activations. -/
theorem hasGradientAt_whitenedSquaredLoss_q (U : Matrix (Fin n) (Fin r) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (θb : WhitenedVectorParams r m₁ C) (j : Fin m₁)
    (hq : θb.q j ≠ 0) (hz : ∀ i : Fin n, (whitenedPreAct U θb j).ofLp i ≠ 0) :
    let gU := ((activeDiag (whitenedPreAct U θb j) * U)ᵀ * (θb.forward U - Y)).toEuclideanLin
      (θb.wOut j)
    HasGradientAt (fun q ↦ whitenedSquaredLoss U Y (updateWhitenedCol θb j q))
      ((θb.γ j / ‖θb.q j‖) • gU - ((θb.γ j / ‖θb.q j‖ ^ 3) * ⟪θb.q j, gU⟫_ℝ) • θb.q j)
      (θb.q j) := by
  intro gU
  let L_U := θb.γ j • U.toEuclideanLin.toContinuousLinearMap
  let h_q : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ (θb.γ j / ‖q‖) • U.toEuclideanLin q + θb.α j • unitOnesVec n
  have hfun : (fun q ↦ whitenedSquaredLoss U Y (updateWhitenedCol θb j q)) =
      fun q ↦ (1 / 2 : ℝ) *
        ‖whitenedRest U Y θb j + outerMat (reluVec (h_q q)) (θb.wOut j)‖ ^ 2 := by
    ext q; rw [whitenedSquaredLoss_eq_single U Y θb (updateWhitenedCol θb j q) j]
    · simp [h_q, updateWhitenedCol, whitenedPreAct]
    · intro x hx; simp [updateWhitenedCol, hx]
  have hq_eq : h_q = fun q ↦ L_U (‖q‖⁻¹ • q) + θb.α j • unitOnesVec n := by
    ext q i; simp [h_q, L_U, div_eq_mul_inv]; ring
  have hpre_fderiv := hq_eq ▸ ((L_U.hasFDerivAt.comp (θb.q j)
    (hasFDerivAt_unitNormalize hq)).add_const (θb.α j • unitOnesVec n))
  rw [hfun]
  have hcomp := hasGradientAt_comp_fderiv (h := h_q)
    (hasGradientAt_whitened_preAct_loss U Y θb j hz) hpre_fderiv
  set p := (activeDiag (whitenedPreAct U θb j) * (θb.forward U - Y)).toEuclideanLin (θb.wOut j)
  have hgU : Uᵀ.toEuclideanLin p = gU := by
    dsimp only [gU, p]
    rw [Matrix.transpose_mul, activeDiag_transpose, Matrix.mul_assoc, ← toEuclideanLin_mul_apply]
  have heq : (L_U.comp (‖θb.q j‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r)) -
      ((‖θb.q j‖ ^ 3)⁻¹ • innerSL ℝ (θb.q j)).smulRight (θb.q j))).adjoint p =
      (θb.γ j / ‖θb.q j‖) • gU - ((θb.γ j / ‖θb.q j‖ ^ 3) * ⟪θb.q j, gU⟫_ℝ) • θb.q j :=
    whitened_q_grad_adjoint U (θb.γ j) (θb.q j) gU p hgU
  rw [heq] at hcomp
  exact hcomp

private lemma bn_gradW_eq_transpose_whitened_gradq {X : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (Y : Matrix (Fin n) (Fin C) ℝ) (θ : TwoLayerVectorParams d m₁ C) (j : Fin m₁) :
    let θb := toWhitenedVectorParams D θ
    let z := bnPreAct X θ j
    let R := θ.forward X - Y
    let x₀ := centerVec (X.toEuclideanLin (colVec θ.lastHidden.W j))
    let gX0 := ((activeDiag z * centerMat X)ᵀ * R).toEuclideanLin (θ.wOut j)
    let gU := ((activeDiag (whitenedPreAct D.U θb j) * D.U)ᵀ *
      (θb.forward D.U - Y)).toEuclideanLin (θb.wOut j)
    (Matrix.diagonal D.s * D.Vᵀ)ᵀ.toEuclideanLin
        ((θb.γ j / ‖θb.q j‖) • gU - ((θb.γ j / ‖θb.q j‖ ^ 3) * ⟪θb.q j, gU⟫_ℝ) • θb.q j) =
      (θ.lastHidden.γ j / ‖x₀‖) • gX0 -
        ((θ.lastHidden.γ j / ‖x₀‖ ^ 3) * ⟪colVec θ.lastHidden.W j, gX0⟫_ℝ) •
          ((centerMat X)ᵀ * centerMat X).toEuclideanLin (colVec θ.lastHidden.W j) := by
  intro θb z R x₀ gX0 gU
  have hU := hD.1; have hSVD := hD.2.2.2
  have hvec : D.U.toEuclideanLin (θb.q j) = x₀ := by
    dsimp only [θb, x₀]; rw [toWhitenedVectorParams_q]; exact whitenedDir_map_eq_centerVec hD _
  have hnorm : ‖θb.q j‖ = ‖x₀‖ := by rw [← norm_whitened_map_eq hU, hvec]
  have hpre : whitenedPreAct D.U θb j = z := whitenedPreAct_toWhitened hD θ j
  have hTT_X0 : (Matrix.diagonal D.s * D.Vᵀ)ᵀ * D.Uᵀ = (centerMat X)ᵀ := by
    calc (Matrix.diagonal D.s * D.Vᵀ)ᵀ * D.Uᵀ = (D.V * Matrix.diagonal D.s) * D.Uᵀ := by
          simp [Matrix.transpose_mul]
      _ = (D.U * Matrix.diagonal D.s * D.Vᵀ)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (centerMat X)ᵀ := by rw [← hSVD]
  let p := (activeDiag z * R).toEuclideanLin (θ.wOut j)
  have hp_eq : (activeDiag (whitenedPreAct D.U θb j) * (θb.forward D.U - Y)).toEuclideanLin
      (θb.wOut j) = p := by
    simp only [p, z, R, hpre, θb, toWhitenedVectorParams_forward hD, toWhitenedVectorParams_wOut]
  have hgU_p : gU = D.Uᵀ.toEuclideanLin p := by
    dsimp only [gU]
    rw [Matrix.transpose_mul, activeDiag_transpose, Matrix.mul_assoc, toEuclideanLin_mul_apply,
      hp_eq]
  have hTgU : (Matrix.diagonal D.s * D.Vᵀ)ᵀ.toEuclideanLin gU = gX0 := by
    rw [hgU_p, ← toEuclideanLin_mul_apply, hTT_X0]
    dsimp only [gX0]
    rw [Matrix.transpose_mul, activeDiag_transpose, Matrix.mul_assoc, toEuclideanLin_mul_apply]
  have hgX0_p : gX0 = (centerMat X)ᵀ.toEuclideanLin p := by
    dsimp only [gX0]
    rw [Matrix.transpose_mul, activeDiag_transpose, Matrix.mul_assoc, toEuclideanLin_mul_apply]
  have hinner_eq : ⟪θb.q j, gU⟫_ℝ = ⟪colVec θ.lastHidden.W j, gX0⟫_ℝ := by
    rw [hgU_p, inner_toEuclideanLin_right, Matrix.transpose_transpose, hvec, hgX0_p,
      inner_toEuclideanLin_right (A := (centerMat X)ᵀ), Matrix.transpose_transpose,
      toEuclideanLin_centerMat]
  have hTq : (Matrix.diagonal D.s * D.Vᵀ)ᵀ.toEuclideanLin (θb.q j) =
      ((centerMat X)ᵀ * centerMat X).toEuclideanLin (colVec θ.lastHidden.W j) := by
    have hU_mul : D.Uᵀ.toEuclideanLin (D.U.toEuclideanLin (θb.q j)) = θb.q j := by
      rw [← toEuclideanLin_mul_apply, hU]; ext i; simp [Matrix.toEuclideanLin]
    calc (Matrix.diagonal D.s * D.Vᵀ)ᵀ.toEuclideanLin (θb.q j)
        = ((Matrix.diagonal D.s * D.Vᵀ)ᵀ * D.Uᵀ).toEuclideanLin x₀ := by
            rw [toEuclideanLin_mul_apply, ← hvec, hU_mul]
      _ = (centerMat X)ᵀ.toEuclideanLin ((centerMat X).toEuclideanLin (colVec θ.lastHidden.W j)) :=
        by rw [hTT_X0, toEuclideanLin_centerMat]
      _ = ((centerMat X)ᵀ * centerMat X).toEuclideanLin (colVec θ.lastHidden.W j) := by
        rw [← toEuclideanLin_mul_apply]
  rw [map_sub, map_smul, map_smul, hTgU, hTq, hinner_eq, hnorm]
  simp only [θb, toWhitenedVectorParams_γ]

/-- Explicit Fréchet gradient of `bnSquaredLoss` with respect to `w_j^{(1)}` on the smooth locus
`centerVec (X w_j^{(1)}) ≠ 0` and nonzero BN pre-activations. -/
theorem hasGradientAt_bnSquaredLoss_w {X : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (Y : Matrix (Fin n) (Fin C) ℝ) (θ : TwoLayerVectorParams d m₁ C) (j : Fin m₁)
    (hx0 : centerVec (X.toEuclideanLin (colVec θ.lastHidden.W j)) ≠ 0)
    (hz : ∀ i : Fin n, (bnPreAct X θ j).ofLp i ≠ 0) :
    let z := bnPreAct X θ j
    let R := θ.forward X - Y
    let x₀ := centerVec (X.toEuclideanLin (colVec θ.lastHidden.W j))
    let gX0 := ((activeDiag z * centerMat X)ᵀ * R).toEuclideanLin (θ.wOut j)
    let gradW := (θ.lastHidden.γ j / ‖x₀‖) • gX0 -
      ((θ.lastHidden.γ j / ‖x₀‖ ^ 3) * ⟪colVec θ.lastHidden.W j, gX0⟫_ℝ) •
        ((centerMat X)ᵀ * centerMat X).toEuclideanLin (colVec θ.lastHidden.W j)
    HasGradientAt (fun w ↦ bnSquaredLoss X Y (updateHiddenCol θ j w)) gradW
      (colVec θ.lastHidden.W j) := by
  intro z R x₀ gX0 gradW
  set θb := toWhitenedVectorParams D θ
  let T : Matrix (Fin r) (Fin d) ℝ := Matrix.diagonal D.s * D.Vᵀ
  have hvec : D.U.toEuclideanLin (θb.q j) = x₀ := by
    dsimp only [θb, x₀]; rw [toWhitenedVectorParams_q]; exact whitenedDir_map_eq_centerVec hD _
  have hq : θb.q j ≠ 0 := by
    dsimp only [x₀] at hvec; intro h0; apply hx0; rw [← hvec, h0, map_zero]
  have hpre : whitenedPreAct D.U θb j = z := whitenedPreAct_toWhitened hD θ j
  have hloss_eq : (fun w ↦ bnSquaredLoss X Y (updateHiddenCol θ j w)) =
      fun w ↦ whitenedSquaredLoss D.U Y (updateWhitenedCol θb j (T.toEuclideanLin w)) := by
    ext w
    rw [bnSquaredLoss_def, ← toWhitenedVectorParams_forward hD, ← whitenedSquaredLoss_def,
      toWhitenedVectorParams_updateHiddenCol]
  have hq_pt : T.toEuclideanLin (colVec θ.lastHidden.W j) = θb.q j :=
    (toWhitenedVectorParams_q D θ j).symm
  have hgq0 : HasGradientAt (fun q ↦ whitenedSquaredLoss D.U Y (updateWhitenedCol θb j q))
      ((θb.γ j / ‖θb.q j‖) • ((activeDiag (whitenedPreAct D.U θb j) * D.U)ᵀ *
          (θb.forward D.U - Y)).toEuclideanLin (θb.wOut j) -
        ((θb.γ j / ‖θb.q j‖ ^ 3) * ⟪θb.q j, ((activeDiag (whitenedPreAct D.U θb j) * D.U)ᵀ *
          (θb.forward D.U - Y)).toEuclideanLin (θb.wOut j)⟫_ℝ) • θb.q j)
      (T.toEuclideanLin (colVec θ.lastHidden.W j)) := by
    rw [hq_pt]
    exact hasGradientAt_whitenedSquaredLoss_q D.U Y θb j hq (hpre.symm ▸ hz)
  have hcomp := hasGradientAt_comp_fderiv
    (f := fun q ↦ whitenedSquaredLoss D.U Y (updateWhitenedCol θb j q))
    (h := fun w ↦ T.toEuclideanLin w) (x := colVec θ.lastHidden.W j)
    hgq0 T.toEuclideanLin.toContinuousLinearMap.hasFDerivAt
  rw [← hloss_eq, adjoint_toEuclideanLin_clm] at hcomp
  dsimp only [θb, T] at hcomp
  rw [LinearMap.coe_toContinuousLinearMap', bn_gradW_eq_transpose_whitened_gradq hD Y θ j] at hcomp
  exact hcomp

/-- Implicit regularization theorem: with unregularized hidden layer `W^{(1)}` (as in
`twoLayerVectorNoHiddenRegObj`), matched iterates on the smooth locus satisfy
`Δ_{v2,j} = Σ² Δ_{v2b,j}` in `q_j`-space, and the mapped GD step matches
`q_j - η • Σ² Δ_{v2b,j}`. -/
theorem thm_implicit_reg {X : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (Y : Matrix (Fin n) (Fin C) ℝ) (β η : ℝ) {θ : TwoLayerVectorParams d m₁ C}
    {θb : WhitenedVectorParams r m₁ C} (hmatch : IsMatchedWhitenedIterate D θ θb)
    (j : Fin m₁) (hx0 : centerVec (X.toEuclideanLin (colVec θ.lastHidden.W j)) ≠ 0)
    (hz : ∀ i : Fin n, (bnPreAct X θ j).ofLp i ≠ 0) :
    let Δv2 := (Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin
      (gradient (fun w ↦ twoLayerVectorNoHiddenRegObj X Y β (updateHiddenCol θ j w))
        (colVec θ.lastHidden.W j))
    let Δv2b := gradient (fun q ↦ whitenedVectorObj D.U Y β (updateWhitenedCol θb j q)) (θb.q j)
    Δv2 = (Matrix.diagonal (fun k ↦ D.s k ^ 2)).toEuclideanLin Δv2b ∧
      (Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin
        (gdStep η (fun w ↦ twoLayerVectorNoHiddenRegObj X Y β (updateHiddenCol θ j w))
          (colVec θ.lastHidden.W j)) =
        θb.q j - η • (Matrix.diagonal (fun k ↦ D.s k ^ 2)).toEuclideanLin Δv2b := by
  intro Δv2 Δv2b
  have hθb := hmatch.eq_toWhitened; subst hθb
  have hV := hD.2.1
  set T : Matrix (Fin r) (Fin d) ℝ := Matrix.diagonal D.s * D.Vᵀ
  have hvec : D.U.toEuclideanLin ((toWhitenedVectorParams D θ).q j) =
      centerVec (X.toEuclideanLin (colVec θ.lastHidden.W j)) := by
    rw [toWhitenedVectorParams_q]; exact whitenedDir_map_eq_centerVec hD _
  have hq : (toWhitenedVectorParams D θ).q j ≠ 0 := by
    intro h0; apply hx0; rw [← hvec, h0, map_zero]
  have hpre := whitenedPreAct_toWhitened hD θ j
  have hgW := hasGradientAt_bnSquaredLoss_w hD Y θ j hx0 hz
  have hgq := hasGradientAt_whitenedSquaredLoss_q D.U Y (toWhitenedVectorParams D θ) j hq
    (hpre.symm ▸ hz)
  have hno_eq : (fun w ↦ twoLayerVectorNoHiddenRegObj X Y β (updateHiddenCol θ j w)) =
      fun w ↦ bnSquaredLoss X Y (updateHiddenCol θ j w) +
        (β / 2) * ∑ x : Fin m₁, (θ.lastHidden.γ x ^ 2 + θ.lastHidden.α x ^ 2 + ‖θ.wOut x‖ ^ 2) := by
    ext w; rw [twoLayerVectorNoHiddenRegObj_def, bnSquaredLoss_def]; rfl
  have hwh_eq : (fun q ↦ whitenedVectorObj D.U Y β
        (updateWhitenedCol (toWhitenedVectorParams D θ) j q)) =
      fun q ↦ whitenedSquaredLoss D.U Y (updateWhitenedCol (toWhitenedVectorParams D θ) j q) +
        (β / 2) * ∑ x : Fin m₁, (θ.lastHidden.γ x ^ 2 + θ.lastHidden.α x ^ 2 + ‖θ.wOut x‖ ^ 2) := by
    ext q; simp [whitenedVectorObj_def, whitenedSquaredLoss_def, updateWhitenedCol_def,
      toWhitenedVectorParams_γ, toWhitenedVectorParams_α, toWhitenedVectorParams_wOut]
  have hgrad_W : gradient (fun w ↦ twoLayerVectorNoHiddenRegObj X Y β (updateHiddenCol θ j w))
      (colVec θ.lastHidden.W j) =
      gradient (fun w ↦ bnSquaredLoss X Y (updateHiddenCol θ j w)) (colVec θ.lastHidden.W j) := by
    rw [hno_eq, gradient_add_const_eq]
  have hgrad_q : Δv2b = gradient (fun q ↦ whitenedSquaredLoss D.U Y
      (updateWhitenedCol (toWhitenedVectorParams D θ) j q))
      ((toWhitenedVectorParams D θ).q j) := by
    dsimp only [Δv2b]; rw [hwh_eq, gradient_add_const_eq]
  have hTT_diag : T * Tᵀ = Matrix.diagonal (fun k ↦ D.s k ^ 2) := by
    calc T * Tᵀ = Matrix.diagonal D.s * (D.Vᵀ * D.V) * Matrix.diagonal D.s := by
          simp [T, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal D.s * Matrix.diagonal D.s := by rw [hV, Matrix.mul_one]
      _ = Matrix.diagonal (fun k ↦ D.s k ^ 2) := by
          ext i k; by_cases hik : i = k <;> simp [hik, sq]
  have hgradW_eq : gradient (fun w ↦ bnSquaredLoss X Y (updateHiddenCol θ j w))
      (colVec θ.lastHidden.W j) = Tᵀ.toEuclideanLin Δv2b := by
    rw [hgW.gradient, hgrad_q, hgq.gradient]
    exact (bn_gradW_eq_transpose_whitened_gradq hD Y θ j).symm
  have hΔ : Δv2 = (Matrix.diagonal (fun k ↦ D.s k ^ 2)).toEuclideanLin Δv2b := by
    dsimp only [Δv2]; rw [hgrad_W, hgradW_eq, ← toEuclideanLin_mul_apply, hTT_diag]
  refine ⟨hΔ, ?_⟩
  rw [gdStep_def, map_sub, map_smul, ← toWhitenedVectorParams_q D θ j]
  exact congrArg ((toWhitenedVectorParams D θ).q j - η • ·) hΔ

/-- Weight-decay hidden-layer gradient in `q_j`-space: optimizing the full weight-decay objective
`deepVectorPrimalObj` adds the drift term `+ β • q_j` to `Σ² Δ_{v2b,j}`. -/
theorem thm_implicit_reg_reg_grad {X : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) {θ : TwoLayerVectorParams d m₁ C}
    {θb : WhitenedVectorParams r m₁ C} (hmatch : IsMatchedWhitenedIterate D θ θb)
    (j : Fin m₁) (hx0 : centerVec (X.toEuclideanLin (colVec θ.lastHidden.W j)) ≠ 0)
    (hz : ∀ i : Fin n, (bnPreAct X θ j).ofLp i ≠ 0) :
    let Δv2Reg := (Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin
      (gradient (fun w ↦ deepVectorPrimalObj X Y β (updateHiddenCol θ j w))
        (colVec θ.lastHidden.W j))
    let Δv2b := gradient (fun q ↦ whitenedVectorObj D.U Y β (updateWhitenedCol θb j q)) (θb.q j)
    Δv2Reg = (Matrix.diagonal (fun k ↦ D.s k ^ 2)).toEuclideanLin Δv2b + β • θb.q j := by
  intro Δv2Reg Δv2b
  have hθb := hmatch.eq_toWhitened; subst hθb
  have hgW := hasGradientAt_bnSquaredLoss_w hD Y θ j hx0 hz
  have hno_eq : (fun w ↦ twoLayerVectorNoHiddenRegObj X Y β (updateHiddenCol θ j w)) =
      fun w ↦ bnSquaredLoss X Y (updateHiddenCol θ j w) +
        (β / 2) * ∑ x : Fin m₁, (θ.lastHidden.γ x ^ 2 + θ.lastHidden.α x ^ 2 + ‖θ.wOut x‖ ^ 2) := by
    ext w; rw [twoLayerVectorNoHiddenRegObj_def, bnSquaredLoss_def]; rfl
  have hreg_eq : (fun w ↦ deepVectorPrimalObj X Y β (updateHiddenCol θ j w)) =
      fun w ↦ bnSquaredLoss X Y (updateHiddenCol θ j w) +
        ((β / 2) * ∑ x : Fin m₁, ‖Function.update (colVec θ.lastHidden.W) j w x‖ ^ 2 +
          (β / 2) * ∑ x : Fin m₁,
            (θ.lastHidden.γ x ^ 2 + θ.lastHidden.α x ^ 2 + ‖θ.wOut x‖ ^ 2)) := by
    ext w
    have hno_at := congrFun hno_eq w
    rw [deepVectorPrimalObj_twoLayer_eq, hno_at, updateHiddenCol_def]
    dsimp only
    rw [frobenius_norm_sq_eq_sum_colVec_sq]
    simp only [colVec_matOfCols]; ring
  have hgrad_sum : HasGradientAt (fun w ↦ deepVectorPrimalObj X Y β (updateHiddenCol θ j w))
      (gradient (fun w ↦ bnSquaredLoss X Y (updateHiddenCol θ j w)) (colVec θ.lastHidden.W j) +
        β • colVec θ.lastHidden.W j) (colVec θ.lastHidden.W j) := by
    rw [hreg_eq, hgW.gradient]
    exact hasGradientAt_add_fn hgW
      (hasGradientAt_sum_norm_sq_update β
        ((β / 2) * ∑ x : Fin m₁, (θ.lastHidden.γ x ^ 2 + θ.lastHidden.α x ^ 2 + ‖θ.wOut x‖ ^ 2))
        (colVec θ.lastHidden.W) j)
  have hΔ_no := (thm_implicit_reg hD Y β 1 hmatch j hx0 hz).1
  dsimp only [Δv2Reg]
  rw [hgrad_sum.gradient, map_add, map_smul, ← toWhitenedVectorParams_q (D := D) (θ := θ) j]
  have hΔ_no' : (Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin
      (gradient (fun w ↦ bnSquaredLoss X Y (updateHiddenCol θ j w)) (colVec θ.lastHidden.W j)) =
      (Matrix.diagonal (fun k ↦ D.s k ^ 2)).toEuclideanLin Δv2b := by
    rwa [hno_eq, gradient_add_const_eq] at hΔ_no
  rw [hΔ_no']

/-- Concrete counterexample showing that under weight decay `β = 1` in `deepVectorPrimalObj`, the
`q`-space gradient `Δ_{v2,reg}` differs from `Σ² Δ_{v2b}` by the nonzero drift `+ β • q₀`. -/
theorem implicit_reg_weight_decay_counterexample :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
    let Y : Matrix (Fin 2) (Fin 1) ℝ := 0
    let D : Matrix.CompactSVD 2 1 1 :=
      ⟨Matrix.of ![![(Real.sqrt 2)⁻¹], ![-(Real.sqrt 2)⁻¹]], fun _ ↦ Real.sqrt 2, Matrix.of ![![1]]⟩
    let θ : TwoLayerVectorParams 1 1 1 :=
      mkTwoLayerVector (Matrix.of ![![1]]) (fun _ ↦ 1) (fun _ ↦ 0)
        (fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ))
    let θb := toWhitenedVectorParams D θ
    Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X) ∧
      IsMatchedWhitenedIterate D θ θb ∧
      centerVec (X.toEuclideanLin (colVec θ.lastHidden.W 0)) ≠ 0 ∧
      (∀ i : Fin 2, (bnPreAct X θ 0).ofLp i ≠ 0) ∧
      (Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin
        (gradient (fun w ↦ deepVectorPrimalObj X Y 1 (updateHiddenCol θ 0 w))
          (colVec θ.lastHidden.W 0)) ≠
        (Matrix.diagonal (fun k ↦ D.s k ^ 2)).toEuclideanLin
          (gradient (fun q ↦ whitenedVectorObj D.U Y 1 (updateWhitenedCol θb 0 q)) (θb.q 0)) := by
  intro X Y D θ θb
  have h2ne : (Real.sqrt 2) ≠ 0 := by positivity
  have h2sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X) := by
    refine ⟨?_, ?_, fun _ ↦ by positivity, ?_⟩
    · ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [D, Matrix.mul_apply, Fin.sum_univ_two, h2sq]; ring
    · ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [D, Matrix.mul_apply]
    · ext i j; rw [Fin.eq_zero j]
      fin_cases i <;>
        simp [X, D, centerMat_def, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, add_assoc]
  have hmatch : IsMatchedWhitenedIterate D θ θb := by
    rw [isMatchedWhitenedIterate_def]
    refine ⟨toWhitenedVectorParams_γ D θ, toWhitenedVectorParams_α D θ,
      toWhitenedVectorParams_wOut D θ, fun j ↦ ?_⟩
    rw [Fin.eq_zero j, toWhitenedVectorParams_q]
  have hX0 : X.toEuclideanLin (colVec θ.lastHidden.W 0) = WithLp.toLp 2 ![1, -1] := by
    ext i; fin_cases i <;> simp [X, θ, mkTwoLayerVector_lastHidden, Matrix.toEuclideanLin,
      Matrix.mulVec, dotProduct]
  have hc : centerVec (WithLp.toLp 2 ![(1 : ℝ), -1]) = WithLp.toLp 2 ![1, -1] := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_two]
  have hx0 : centerVec (X.toEuclideanLin (colVec θ.lastHidden.W 0)) ≠ 0 := by
    rw [hX0, hc]
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    norm_num at h0'
  have hz : ∀ i : Fin 2, (bnPreAct X θ 0).ofLp i ≠ 0 := by
    have hnorm : ‖WithLp.toLp 2 ![(1 : ℝ), -1]‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]; norm_num
    intro i; fin_cases i <;>
    · rw [bnPreAct_def, hX0, batchNormVec_def, mkTwoLayerVector_lastHidden]
      dsimp only; rw [hc, hnorm]
      simp [h2ne]
  have hreg := thm_implicit_reg_reg_grad hD Y 1 hmatch 0 hx0 hz
  have hq0 : θb.q 0 ≠ 0 := by
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    simp [θb, toWhitenedVectorParams_q, D, θ, mkTwoLayerVector_lastHidden,
      Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, h2ne] at h0'
  refine ⟨hD, hmatch, hx0, hz, ?_⟩
  intro heq
  apply hq0
  have hzero : (1 : ℝ) • θb.q 0 = 0 := add_eq_left.mp (hreg.symm.trans heq)
  simpa using hzero

/-! ### 4. Explicit Singular-Value Truncation (`eq:window_fn`) -/

/-- Index cutoff retaining entries with index `i.val < k` and zeroing entries with `k ≤ i.val`.
When singular values are ordered descending (`Antitone s`), this retains the top `k` singular
values. -/
def singularCutoff {r : ℕ} (s : Fin r → ℝ) (k : ℕ) : Fin r → ℝ :=
  fun i ↦ if i.val < k then s i else 0

lemma singularCutoff_def {r : ℕ} (s : Fin r → ℝ) (k : ℕ) :
    singularCutoff s k = fun i ↦ if i.val < k then s i else 0 := by rfl

@[simp]
lemma singularCutoff_apply {r : ℕ} (s : Fin r → ℝ) (k : ℕ) (i : Fin r) :
    singularCutoff s k i = if i.val < k then s i else 0 := by rfl

/-- Rank-`≤ k` SVD truncation `g_k(A) = U T_k(Σ) Vᵀ` (`eq:window_fn`), retaining the first `k`
singular components (the top `k` singular values when `Antitone D.s`). -/
def svdTruncate (D : Matrix.CompactSVD n d r) (k : ℕ) : Matrix (Fin n) (Fin d) ℝ :=
  D.U * Matrix.diagonal (singularCutoff D.s k) * D.Vᵀ

lemma svdTruncate_def (D : Matrix.CompactSVD n d r) (k : ℕ) :
    svdTruncate D k = D.U * Matrix.diagonal (singularCutoff D.s k) * D.Vᵀ := by rfl

/-- When `r ≤ k`, `svdTruncate D k` recovers the full matrix `A`. -/
theorem svdTruncate_eq_full_of_le {A : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V A) {k : ℕ} (hk : r ≤ k) : svdTruncate D k = A := by
  have hcut : singularCutoff D.s k = D.s := by
    funext i; simp [Nat.lt_of_lt_of_le i.isLt hk]
  rw [svdTruncate_def, hcut, ← hD.2.2.2]

/-- Retaining the first `k` indices `i < k` is identical to omitting trailing columns `k ≤ i` of
`D.U`, `D.s`, and `D.V`. -/
theorem svdTruncate_omits_cols (D : Matrix.CompactSVD n d r) (k : ℕ) :
    let m := min k r
    let idx : Fin m → Fin r := Fin.castLE (Nat.min_le_right k r)
    svdTruncate D k = (D.U.submatrix id idx) * Matrix.diagonal (fun i ↦ D.s (idx i)) *
      (D.V.submatrix id idx)ᵀ := by
  intro m idx
  ext a b
  simp only [svdTruncate_def, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, singularCutoff_apply]
  trans ∑ i : Fin r, if i.val < k then D.U a i * D.s i * D.V b i else 0
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  · rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ ↦ idx j) (fun j _ ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
      (fun i hi ↦ ?_) (fun j _ ↦ by ring)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx, Fin.val_castLE]
      exact lt_of_lt_of_le j.isLt (Nat.min_le_left k r)
    · exact Fin.ext (Fin.val_castLE (Nat.min_le_right k r) j₁ ▸
        Fin.val_castLE (Nat.min_le_right k r) j₂ ▸ congrArg Fin.val h)
    · have hik : i.val < min k r := lt_min (Finset.mem_filter.mp hi).2 i.isLt
      exact ⟨⟨i.val, hik⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- The rank of `svdTruncate D k` is at most `min k r` (and hence at most `k`). -/
theorem svdTruncate_rank_le (D : Matrix.CompactSVD n d r) (k : ℕ) :
    (svdTruncate D k).rank ≤ min k r ∧ (svdTruncate D k).rank ≤ k := by
  have h1 : ((D.U.submatrix id (Fin.castLE (Nat.min_le_right k r))) *
      (Matrix.diagonal (fun i ↦ D.s (Fin.castLE (Nat.min_le_right k r) i)) *
        (D.V.submatrix id (Fin.castLE (Nat.min_le_right k r)))ᵀ)).rank ≤
      (D.U.submatrix id (Fin.castLE (Nat.min_le_right k r))).rank :=
    Matrix.rank_mul_le_left _ _
  have h2 : (D.U.submatrix id (Fin.castLE (Nat.min_le_right k r))).rank ≤ min k r := by
    simpa using Matrix.rank_le_card_width (D.U.submatrix id (Fin.castLE (Nat.min_le_right k r)))
  have hm : (svdTruncate D k).rank ≤ min k r := by
    rw [svdTruncate_omits_cols D k, Matrix.mul_assoc]; exact h1.trans h2
  exact ⟨hm, hm.trans (Nat.min_le_left k r)⟩

private lemma frobenius_norm_sq_svd_diag (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin d) (Fin r) ℝ) (t : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ‖U * Matrix.diagonal t * Vᵀ‖ ^ 2 = ∑ i : Fin r, t i ^ 2 := by
  have htr : ∀ A : Matrix (Fin n) (Fin d) ℝ, Aᴴ = Aᵀ := fun A ↦ by ext i j; simp
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, htr,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]
  have hmul : V * (Matrix.diagonal t * Uᵀ) * (U * Matrix.diagonal t * Vᵀ) =
      V * (Matrix.diagonal (fun i ↦ t i ^ 2) * Vᵀ) := by
    calc V * (Matrix.diagonal t * Uᵀ) * (U * Matrix.diagonal t * Vᵀ)
        = V * (Matrix.diagonal t * ((Uᵀ * U) * (Matrix.diagonal t * Vᵀ))) := by
            simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal t * (Matrix.diagonal t * Vᵀ)) := by
            rw [hU, Matrix.one_mul]
      _ = V * (Matrix.diagonal (fun i ↦ t i ^ 2) * Vᵀ) := by
            rw [← Matrix.mul_assoc (Matrix.diagonal t)]
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij, sq]
  rw [hmul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- Exact Frobenius approximation error `‖A - svdTruncate D k‖_F²` equals the sum of squared
discarded components `∑_{i ≥ k} D.s i ^ 2`. -/
theorem svdTruncate_error_sq {A : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V A) (k : ℕ) :
    ‖A - svdTruncate D k‖ ^ 2 = ∑ i : Fin r, if k ≤ i.val then D.s i ^ 2 else 0 := by
  rcases hD with ⟨hU, hV, _, hSVD⟩
  have hdiff : A - svdTruncate D k =
      D.U * Matrix.diagonal (fun i ↦ if k ≤ i.val then D.s i else 0) * D.Vᵀ := by
    rw [svdTruncate_def, hSVD]
    have hd : Matrix.diagonal D.s - Matrix.diagonal (singularCutoff D.s k) =
        Matrix.diagonal (fun i ↦ if k ≤ i.val then D.s i else 0) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, singularCutoff_apply]
        by_cases hlt : i.val < k
        · simp [hlt, not_le.mpr hlt]
        · simp [hlt, not_lt.mp hlt]
      · simp [hij]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hd]
  rw [hdiff, frobenius_norm_sq_svd_diag D.U D.V _ hU hV]
  refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

private lemma linearMap_adjoint_toEuclideanLin {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
  refine LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [LinearMap.adjoint_inner_left, inner_toEuclideanLin_right]

/-- For any descending (`Antitone D.s`) positive compact SVD of `A`, `D.s i` equals the `i`-th
ordered operator singular value `A.toEuclideanLin.singularValues i`. -/
theorem isPosCompactSVD_singularValues_eq {A : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V A)
    (hAnti : Antitone D.s) (i : Fin r) :
    D.s i = A.toEuclideanLin.singularValues i := by
  have hSVD : D.IsCompactSVD A :=
    ⟨Matrix.isOrthonormalCols_iff.mpr hD.1, Matrix.isOrthonormalCols_iff.mpr hD.2.1,
      fun l ↦ (hD.2.2.1 l).le, hD.2.2.2⟩
  have hrd : r ≤ d := by
    have h1 : (1 : Matrix (Fin r) (Fin r) ℝ).rank = r := by
      rw [Matrix.rank, Matrix.mulVecLin_one, LinearMap.range_id, finrank_top,
        Module.finrank_fin_fun]
    have hle := hD.2.1 ▸ Matrix.rank_mul_le_right D.Vᵀ D.V
    exact h1 ▸ hle.trans (by simpa using D.V.rank_le_card_height)
  let s : Set (Fin d) := {k : Fin d | k.1 < r}
  let v : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ if hk : k.1 < r then WithLp.toLp 2 (fun j ↦ D.V j ⟨k.1, hk⟩) else 0
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    have h₁ : k₁.1 < r := hk₁
    have h₂ : k₂.1 < r := hk₂
    change ⟪v k₁, v k₂⟫_ℝ = _
    dsimp only [v]
    rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₂)]
    have hin : ⟪WithLp.toLp 2 (fun j ↦ D.V j ⟨k₁.1, h₁⟩),
        WithLp.toLp 2 (fun j ↦ D.V j ⟨k₂.1, h₂⟩)⟫_ℝ =
        (D.Vᵀ * D.V) ⟨k₁.1, h₁⟩ ⟨k₂.1, h₂⟩ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
        Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have heq : (⟨k₁.1, h₁⟩ : Fin r) = ⟨k₂.1, h₂⟩ ↔ (⟨k₁, hk₁⟩ : s) = ⟨k₂, hk₂⟩ := by
      simp [Fin.ext_iff]
    rw [hin, hD.2.1, Matrix.one_apply]; simp only [heq]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
    simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  let μ : Fin d → ℝ := fun k ↦ if hk : k.1 < r then D.s ⟨k.1, hk⟩ ^ 2 else 0
  have hμ_anti : Antitone μ := fun a b' hab ↦ by
    dsimp only [μ]
    split_ifs with hb' ha
    · exact pow_le_pow_left₀ (hD.2.2.1 _).le
        (hAnti (show (⟨a.1, ha⟩ : Fin r) ≤ ⟨b'.1, hb'⟩ from hab)) 2
    · exact absurd (Nat.lt_of_le_of_lt hab hb') ha
    · exact sq_nonneg _
    · exact le_rfl
  have heig : ∀ k : Fin d,
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (b k) = (μ k : ℝ) • b k := by
    intro k
    rw [LinearMap.comp_apply, linearMap_adjoint_toEuclideanLin]
    dsimp only [μ]
    split_ifs with hk
    · have hbk : b k = WithLp.toLp 2 (fun j ↦ D.V j ⟨k.1, hk⟩) := by
        rw [hb k hk]; dsimp only [v]; split_ifs; rfl
      have hgram := hSVD.transpose_mul_self_mulVec_col_V ⟨k.1, hk⟩
      rw [← toEuclideanLin_mul_apply, hbk]
      ext j
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul, WithLp.ofLp_toLp] using congrFun hgram j
    · rw [zero_smul]
      have hVT : D.Vᵀ.toEuclideanLin (b k) = 0 := by
        ext l
        have hl_lt : l.1 < d := l.isLt.trans_le hrd
        have hbl : b ⟨l.1, hl_lt⟩ = WithLp.toLp 2 (fun j ↦ D.V j l) := by
          rw [hb ⟨l.1, hl_lt⟩ l.isLt]; dsimp only [v]; split_ifs <;> [rfl; exact absurd l.isLt ‹_›]
        have hne : (⟨l.1, hl_lt⟩ : Fin d) ≠ k := fun heq ↦ hk (heq ▸ l.isLt)
        have hzero := b.orthonormal.inner_eq_zero hne
        rw [hbl] at hzero
        change (D.Vᵀ *ᵥ (b k).ofLp) l = 0
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hzero
        rw [← hzero]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hAb : A.toEuclideanLin (b k) = 0 := by
        rw [hD.2.2.2, toEuclideanLin_mul_apply, hVT, map_zero]
      rw [hAb, map_zero]
  have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hμ_anti heig
    ⟨i.1, i.isLt.trans_le hrd⟩
  dsimp only [μ] at hsq
  split_ifs at hsq with h
  · exact (sq_eq_sq₀ (hD.2.2.1 i).le (A.toEuclideanLin.singularValues_nonneg i.1)).mp hsq.symm
  · exact absurd i.isLt h

/-- For every ordered (`Antitone D.s`) positive compact SVD of `A`, `svdTruncate D k` achieves the
exact same squared Frobenius approximation error as canonical `A.truncatedSVD k`. -/
theorem svdTruncate_error_sq_eq_truncatedSVD {A : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V A)
    (hAnti : Antitone D.s) (k : ℕ) :
    ‖A - svdTruncate D k‖ ^ 2 = ‖A - A.truncatedSVD k‖ ^ 2 ∧
      ‖A - svdTruncate D k‖ ^ 2 =
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin (min (Fintype.card (Fin d)) (Fintype.card (Fin n))) ↦ k ≤ (j : ℕ)),
          (A.toEuclideanLin.singularValues j) ^ 2 := by
  have hr_rank : A.rank = r := Matrix.IsPosCompactSVD.rank_eq hD
  have hr_le : r ≤ min (Fintype.card (Fin d)) (Fintype.card (Fin n)) := by
    rw [← hr_rank]; exact le_min A.rank_le_card_width A.rank_le_card_height
  have herr := svdTruncate_error_sq hD k
  have hsum : (∑ i : Fin r, if k ≤ i.val then D.s i ^ 2 else 0) =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card (Fin d)) (Fintype.card (Fin n))) ↦ k ≤ (j : ℕ)),
        (A.toEuclideanLin.singularValues j) ^ 2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij_ne_zero (fun i _ _ ↦ Fin.castLE hr_le i) ?_ ?_ ?_ ?_
    · intro i hi _; simpa using Finset.mem_filter.mp hi
    · intro i₁ _ _ i₂ _ _ h; exact Fin.castLE_injective hr_le h
    · intro j hj hne
      have hkj : k ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
      have hjr : (j : ℕ) < r := by
        by_contra! hge
        have hfr : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) ≤ j := by
          rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hr_rank]; exact hge
        rw [← LinearMap.singularValues_eq_zero_iff_le_finrank_range] at hfr
        exact hne (by simp [hfr])
      exact ⟨⟨j.1, hjr⟩, by simp [hkj], fun h0 ↦ hne (by
        rw [← isPosCompactSVD_singularValues_eq hD hAnti ⟨j.1, hjr⟩]; exact h0), Fin.ext rfl⟩
    · intro i _ _
      rw [isPosCompactSVD_singularValues_eq hD hAnti i]; rfl
  have htrunc := A.frobenius_norm_sub_truncatedSVD_sq k
  exact ⟨by rw [herr, hsum, ← htrunc], by rw [herr, hsum]⟩

/-- Mirsky–Eckart–Young optimality for `svdTruncate D k`: for any ordered (`Antitone D.s`)
positive compact SVD of `A`, `svdTruncate D k` has rank `≤ k` and attains the minimum Frobenius
approximation error among all matrices of rank `≤ k`. -/
theorem svdTruncate_isLeast_frobenius_error {A : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V A)
    (hAnti : Antitone D.s) (k : ℕ) :
    (svdTruncate D k).rank ≤ k ∧
      ∀ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k → ‖A - svdTruncate D k‖ ^ 2 ≤ ‖A - B‖ ^ 2 := by
  refine ⟨(svdTruncate_rank_le D k).2, fun B hB ↦ ?_⟩
  rw [(svdTruncate_error_sq_eq_truncatedSVD hD hAnti k).2]
  exact A.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hB

/-- Every matrix `A` admits an ordered positive compact SVD `D` of inner dimension `A.rank` whose
truncations `svdTruncate D k` equal canonical `A.truncatedSVD k` for every `k : ℕ`. -/
theorem exists_orderedPosCompactSVD_truncatedSVD_eq (A : Matrix (Fin n) (Fin d) ℝ) :
    ∃ D : Matrix.CompactSVD n d A.rank,
      Matrix.IsPosCompactSVD D.U D.s D.V A ∧ Antitone D.s ∧
        ∀ k : ℕ, svdTruncate D k = A.truncatedSVD k := by
  let v := A.toEuclideanLin.rightSingularBasis
  have hrd : A.rank ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace]; exact A.rank_le_card_width
  let idx : Fin A.rank → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) := Fin.castLE hrd
  let U : Matrix (Fin n) (Fin A.rank) ℝ :=
    Matrix.of fun i l ↦ (A.toEuclideanLin.leftSingularVector (idx l)).ofLp i
  let s : Fin A.rank → ℝ := fun l ↦ A.toEuclideanLin.singularValues (idx l)
  let V : Matrix (Fin d) (Fin A.rank) ℝ := Matrix.of fun j l ↦ (v (idx l)).ofLp j
  let D : Matrix.CompactSVD n d A.rank := ⟨U, s, V⟩
  have hs_pos : ∀ l : Fin A.rank, 0 < D.s l := fun l ↦ by
    dsimp only [D, s]
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact l.isLt
  have hU_orth : D.Uᵀ * D.U = 1 := by
    ext l₁ l₂
    have hin : (D.Uᵀ * D.U) l₁ l₂ =
        ⟪A.toEuclideanLin.leftSingularVector (idx l₁),
          A.toEuclideanLin.leftSingularVector (idx l₂)⟫_ℝ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, D, U, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hin, LinearMap.inner_leftSingularVector]
    have hs1 : A.toEuclideanLin.singularValues (idx l₁) ≠ 0 := (hs_pos l₁).ne'
    have hinj : (idx l₁ = idx l₂) ↔ (l₁ = l₂) := (Fin.castLE_injective hrd).eq_iff
    simp [hs1, hinj, Matrix.one_apply]
  have hV_orth : D.Vᵀ * D.V = 1 := by
    ext l₁ l₂
    have hin : (D.Vᵀ * D.V) l₁ l₂ = ⟪v (idx l₁), v (idx l₂)⟫_ℝ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, D, V, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hin]
    by_cases heq : l₁ = l₂
    · subst heq; rw [real_inner_self_eq_norm_sq, v.orthonormal.norm_eq_one]; simp
    · have hne : idx l₁ ≠ idx l₂ := fun h ↦ heq (Fin.castLE_injective hrd h)
      simp [v.orthonormal.inner_eq_zero hne, heq]
  have hanti : Antitone D.s := fun l₁ l₂ hl ↦
    A.toEuclideanLin.singularValues_antitone (show (idx l₁ : ℕ) ≤ idx l₂ from hl)
  have hdiag_mul : ∀ (t : Fin A.rank → ℝ)
      (m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))),
      (D.U * Matrix.diagonal t * D.Vᵀ).toEuclideanLin (v m) =
        if hm : m.1 < A.rank then
          t ⟨m.1, hm⟩ • A.toEuclideanLin.leftSingularVector m
        else 0 := fun t m ↦ by
    have hVT : D.Vᵀ.toEuclideanLin (v m) =
        WithLp.toLp 2 fun l : Fin A.rank ↦ if idx l = m then (1 : ℝ) else 0 := by
      ext l
      have hin : (D.Vᵀ.toEuclideanLin (v m)).ofLp l = ⟪v (idx l), v m⟫_ℝ := by
        change (D.Vᵀ *ᵥ (v m).ofLp) l = _
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, D, V, Matrix.of_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hin, WithLp.ofLp_toLp]
      split_ifs with heq
      · subst heq; rw [real_inner_self_eq_norm_sq, v.orthonormal.norm_eq_one, one_pow]
      · exact v.orthonormal.inner_eq_zero heq
    rw [toEuclideanLin_mul_apply, hVT]
    split_ifs with hm
    · have hidx_eq : idx ⟨m.1, hm⟩ = m := Fin.ext rfl
      ext i
      change ((D.U * Matrix.diagonal t) *ᵥ fun l : Fin A.rank ↦
          if idx l = m then (1 : ℝ) else 0) i = _
      rw [← Matrix.mulVec_mulVec]
      have hd : Matrix.diagonal t *ᵥ (fun l : Fin A.rank ↦ if idx l = m then (1 : ℝ) else 0) =
          fun l : Fin A.rank ↦ if l = ⟨m.1, hm⟩ then t ⟨m.1, hm⟩ else 0 := by
        ext l
        rw [Matrix.mulVec_diagonal]
        by_cases hl : l = ⟨m.1, hm⟩
        · subst hl
          rw [ite_eq_left hidx_eq, mul_one,
            ite_eq_left (rfl : (⟨m.1, hm⟩ : Fin A.rank) = ⟨m.1, hm⟩)]
        · have hne : idx l ≠ m := fun heq ↦ hl (Fin.castLE_injective hrd (heq.trans hidx_eq.symm))
          rw [ite_eq_right hne, mul_zero, ite_eq_right hl]
      rw [hd, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single_of_mem ⟨m.1, hm⟩ (Finset.mem_univ _) fun l _ hl ↦ by
          rw [ite_eq_right hl, mul_zero],
        ite_eq_left (rfl : (⟨m.1, hm⟩ : Fin A.rank) = ⟨m.1, hm⟩),
        PiLp.smul_apply, smul_eq_mul, mul_comm (D.U i ⟨m.1, hm⟩) (t ⟨m.1, hm⟩)]
      exact congrArg
        (fun k ↦ t ⟨m.1, hm⟩ * (A.toEuclideanLin.leftSingularVector k).ofLp i) hidx_eq
    · have h0 : (WithLp.toLp 2 fun l : Fin A.rank ↦ if idx l = m then (1 : ℝ) else 0) = 0 := by
        ext l
        have hne : idx l ≠ m := fun heq ↦ hm (heq ▸ l.isLt)
        simp [hne]
      rw [h0, map_zero]
  have hA_eq : A = D.U * Matrix.diagonal D.s * D.Vᵀ := by
    refine Matrix.toEuclideanLin.injective (v.toBasis.ext fun m ↦ ?_)
    change A.toEuclideanLin (v m) = (D.U * Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin (v m)
    rw [hdiag_mul D.s m]
    split_ifs with hm
    · rw [A.toEuclideanLin.apply_rightSingularBasis m]; rfl
    · have h0 : A.toEuclideanLin.singularValues m = 0 := by
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
          ← Matrix.rank_eq_finrank_range_toEuclideanLin]
        exact not_lt.mp hm
      exact A.toEuclideanLin.apply_rightSingularBasis_eq_zero_iff.mpr h0
  refine ⟨D, ⟨hU_orth, hV_orth, hs_pos, hA_eq⟩, hanti, fun k ↦ ?_⟩
  refine Matrix.toEuclideanLin.injective (v.toBasis.ext fun m ↦ ?_)
  change (svdTruncate D k).toEuclideanLin (v m) = (A.truncatedSVD k).toEuclideanLin (v m)
  let Vsub := v.spanIndices {i | (i : ℕ) < k}
  have htr : (A.truncatedSVD k).toEuclideanLin (v m) =
      A.toEuclideanLin (Vsub.starProjection (v m)) := by
    rw [Matrix.truncatedSVD_def]; simp [Vsub, v]
  rw [svdTruncate_def, hdiag_mul (singularCutoff D.s k) m, htr]
  by_cases hmk : m.1 < k
  · rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hmk)]
    split_ifs with hmr
    · simp only [singularCutoff_apply, hmk, ↓reduceIte]
      rw [A.toEuclideanLin.apply_rightSingularBasis m]; rfl
    · have h0 : A.toEuclideanLin.singularValues m = 0 := by
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
          ← Matrix.rank_eq_finrank_range_toEuclideanLin]
        exact not_lt.mp hmr
      exact (A.toEuclideanLin.apply_rightSingularBasis_eq_zero_iff.mpr h0).symm
  · have horth : v m ∈ Vsubᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hmk
    rw [(Submodule.starProjection_apply_eq_zero_iff Vsub).mpr horth, map_zero]
    split_ifs with hmr
    · simp [singularCutoff_apply, hmk]
    · rfl

/-- Every ordered thin SVD `D` (`D.IsOrderedThinSVD A`, e.g. `Matrix.canonicalThinSVD A`)
satisfies `‖A - svdTruncate D k‖_F² = ‖A - A.truncatedSVD k‖_F²`. -/
theorem svdTruncate_isOrderedThinSVD_error_sq {A : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d (min n d)} (hD : D.IsOrderedThinSVD A) (k : ℕ) :
    ‖A - svdTruncate D k‖ ^ 2 = ‖A - A.truncatedSVD k‖ ^ 2 := by
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.1
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.2.1
  have hdiff : A - svdTruncate D k =
      D.U * Matrix.diagonal (fun i ↦ if k ≤ i.val then D.s i else 0) * D.Vᵀ := by
    rw [svdTruncate_def, hD.1.2.2.2, Matrix.CompactSVD.eval_def]
    have hd : Matrix.diagonal D.s - Matrix.diagonal (singularCutoff D.s k) =
        Matrix.diagonal (fun i ↦ if k ≤ i.val then D.s i else 0) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, singularCutoff_apply]
        by_cases hlt : i.val < k <;> simp [hlt, not_le]
      · simp [hij]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hd]
  rw [hdiff, frobenius_norm_sq_svd_diag D.U D.V _ hU hV, A.frobenius_norm_sub_truncatedSVD_sq k]
  have hcard : min (Fintype.card (Fin d)) (Fintype.card (Fin n)) = min n d := by
    rw [Fintype.card_fin, Fintype.card_fin, min_comm]
  have hsq : ∀ i : Fin (min n d),
      (if k ≤ i.val then D.s i else 0) ^ 2 = if k ≤ i.val then D.s i ^ 2 else 0 := fun i ↦ by
    split_ifs <;> simp
  simp_rw [hsq, ← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ Fin.cast hcard.symm i) ?_ ?_ ?_ ?_
  · intro i hi; simp [Finset.mem_filter.mp hi]
  · intro i₁ _ i₂ _ h; exact Fin.cast_injective hcard.symm h
  · intro j hj
    refine ⟨Fin.cast hcard j, by simp [(Finset.mem_filter.mp hj).2], by ext; rfl⟩
  · intro i hi
    simp [hD.singularValues_eq i]

/-- Literal `0`-based reading of `1{i ≥ k}` from `eq:window_fn` (`k ≤ i.val`). -/
def literalCutoff {r : ℕ} (s : Fin r → ℝ) (k : ℕ) : Fin r → ℝ :=
  fun i ↦ if k ≤ i.val then s i else 0

lemma literalCutoff_def {r : ℕ} (s : Fin r → ℝ) (k : ℕ) :
    literalCutoff s k = fun i ↦ if k ≤ i.val then s i else 0 := by rfl

/-- Literal `1`-based reading of `1{i ≥ k}` from `eq:window_fn` (`k ≤ i.val + 1`). -/
def literalOneBasedCutoff {r : ℕ} (s : Fin r → ℝ) (k : ℕ) : Fin r → ℝ :=
  fun i ↦ if k ≤ i.val + 1 then s i else 0

lemma literalOneBasedCutoff_def {r : ℕ} (s : Fin r → ℝ) (k : ℕ) :
    literalOneBasedCutoff s k = fun i ↦ if k ≤ i.val + 1 then s i else 0 := by rfl

/-- Counterexample for `1{i ≥ k}` at `iclr2022_conference.tex:709`: on descending singular values
`s = ![2, 1]` and `k = 1`, `0`-based `k ≤ i.val` keeps the smallest singular value (error `4 > 1`),
and `1`-based `k ≤ i.val + 1` keeps both singular values (rank `2 > 1`). -/
theorem svdTruncate_literal_typo_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let D : Matrix.CompactSVD 2 2 2 := ⟨1, ![2, 1], 1⟩
    Matrix.IsPosCompactSVD D.U D.s D.V A ∧ Antitone D.s ∧
      ‖A - D.U * Matrix.diagonal (literalCutoff D.s 1) * D.Vᵀ‖ ^ 2 = 4 ∧
      ‖A - svdTruncate D 1‖ ^ 2 = 1 ∧
      ‖A - svdTruncate D 1‖ ^ 2 <
        ‖A - D.U * Matrix.diagonal (literalCutoff D.s 1) * D.Vᵀ‖ ^ 2 ∧
      (D.U * Matrix.diagonal (literalOneBasedCutoff D.s 1) * D.Vᵀ).rank = 2 := by
  intro A D
  have hD : Matrix.IsPosCompactSVD D.U D.s D.V A := by
    refine ⟨by simp [D], by simp [D], fun i ↦ ?_, by simp [A, D]⟩
    fin_cases i <;> norm_num [D]
  have hanti : Antitone D.s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [D]
  have herr_top : ‖A - svdTruncate D 1‖ ^ 2 = 1 := by
    rw [svdTruncate_error_sq hD 1, Fin.sum_univ_two]
    norm_num [D]
  have herr_lit : ‖A - D.U * Matrix.diagonal (literalCutoff D.s 1) * D.Vᵀ‖ ^ 2 = 4 := by
    have hdiff : A - D.U * Matrix.diagonal (literalCutoff D.s 1) * D.Vᵀ =
        D.U * Matrix.diagonal ![2, 0] * D.Vᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, D, literalCutoff]
    rw [hdiff, frobenius_norm_sq_svd_diag D.U D.V ![2, 0] (by simp [D]) (by simp [D]),
      Fin.sum_univ_two]
    norm_num
  have hrank_one : (D.U * Matrix.diagonal (literalOneBasedCutoff D.s 1) * D.Vᵀ).rank = 2 := by
    have hmat : D.U * Matrix.diagonal (literalOneBasedCutoff D.s 1) * D.Vᵀ = A := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, D, literalOneBasedCutoff]
    have hinv : A * Matrix.diagonal ![(2 : ℝ)⁻¹, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
      rw [Matrix.rank, Matrix.mulVecLin_one, LinearMap.range_id, finrank_top,
        Module.finrank_fin_fun]
    have hle : 2 ≤ A.rank := by
      simpa [h1, hinv] using Matrix.rank_mul_le_left A (Matrix.diagonal ![(2 : ℝ)⁻¹, 1])
    have hge : A.rank ≤ 2 := by simpa using Matrix.rank_le_card_width A
    rw [hmat]; omega
  refine ⟨hD, hanti, herr_lit, herr_top, by linarith, hrank_one⟩

end Papers.arxiv_2103_01499
