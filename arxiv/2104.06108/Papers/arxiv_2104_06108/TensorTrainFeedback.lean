module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06108.FeedbackPolicyIteration
public import Papers.arxiv_2104_06108.TensorTrainALS
public import Papers.arxiv_2104_06108.TensorTrainAnsatz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Mixed-Sobolev Feedback Error Bounds and Fast Tensor-Train Feedback Evaluation

Formalizes Section 6, Section 6.1, and Appendix B of Oster,
Sallandt, and Schneider (`arXiv:2104.06108`) under standard Lean axioms, publicly re-exporting
`TensorTrainAnsatz` and `TensorTrainALS`:
* Uniform $W^{1,\infty}([a, b]^d)$ value, Euclidean gradient, and optimal feedback
  control error bounds via the Sickel–Ullrich mixed-$H^2$ Sobolev embedding (`main.tex:867`).
* Fast bidirectional-sweep feedback evaluation `fttFastOptimalFeedback`, exact equivalence
  `fttFastOptimalFeedback_eq_optimalFeedbackLaw`, complexity dominance
  `(3 * d - 2) * m * r ^ 2 < d ^ 2 * m * r ^ 2`, and a joint `EuclideanSpace ℝ (Fin 2)` witness
  on `[0, 1]^2`.

## Source correspondence (`main.tex`)

* Section 6 mixed-$H^2$ $W^{1,\infty}$ control error bounds (line 867):
  `norm_sub_fttEval_le_of_mixedH2NormSq`, `norm_gradient_fttValueAnsatz_sub_le_of_mixedH2NormSq`,
  `norm_optimalSpatialFeedback_ftt_sub_le_mixedH2`, `norm_optimalFeedbackLaw_ftt_sub_le_mixedH2`.
* Section 6.1 and Appendix B (`\label{TT:algo:gradient}`,
  lines 871–897, 1286–1324): `fttFastOptimalFeedback`,
  `fttFastOptimalFeedback_eq_optimalFeedbackLaw`, `ftt_gradient_complexity_improvement`,
  `exists_fttFastFeedback_parseval_als_witness_fin_two`.
-/

public section

namespace Papers.arxiv_2104_06108

open InnerProductSpace

/-! ### 1. Mixed-Sobolev $W^{1,\infty}$ Value, Gradient, and Feedback Error Bounds -/

section MixedSobolevFeedbackBounds

/-- Uniform $L^\infty([a, b]^d)$ value difference bound for FTT functions via mixed-$H^2$ Sobolev
norm (`Sickel–Ullrich` embedding, `main.tex:867`). -/
theorem norm_sub_fttEval_le_of_mixedH2NormSq {d m₁ m₂ : ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))] [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    {a b : ℝ} (hab : a < b) {Φ₁ : Fin m₁ → ℝ → ℝ} {Φ₂ : Fin m₂ → ℝ → ℝ}
    (hΦ₁ : ∀ s, ContDiff ℝ 2 (Φ₁ s)) (hΦ₂ : ∀ s, ContDiff ℝ 2 (Φ₂ s))
    (H₁ : TensorTrain.TTDecomposition d (fun _ ↦ m₁) r₁ ℝ)
    (H₂ : TensorTrain.TTDecomposition d (fun _ ↦ m₂) r₂ ℝ)
    {x : Fin d → ℝ} (hx : x ∈ MixedBox.closedBox d a b) :
    |TensorTrain.fttEval (fun _ ↦ Φ₁) H₁ x - TensorTrain.fttEval (fun _ ↦ Φ₂) H₂ x| ≤
      Real.sqrt (MixedBox.sobolev1DConst a b ^ d) *
        Real.sqrt (MixedBox.mixedH2NormSq a b
          (TensorTrain.fttEval (fun _ ↦ Φ₁) H₁ - TensorTrain.fttEval (fun _ ↦ Φ₂) H₂)) := by
  have hsq := TensorTrain.sq_fttEval_sub_le_mixedH2NormSq hab
    (fun _ s ↦ hΦ₁ s) (fun _ s ↦ hΦ₂ s) H₁ H₂ hx
  rw [← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (pow_nonneg (MixedBox.sobolev1DConst_pos hab).le d)]
  exact Real.sqrt_le_sqrt hsq

/-- Uniform $L^\infty([a, b]^d)$ Euclidean gradient difference bound for `fttValueAnsatz` via
mixed-$H^2$ Sobolev norm (`Sickel–Ullrich` embedding, `main.tex:867`). -/
theorem norm_gradient_fttValueAnsatz_sub_le_of_mixedH2NormSq {d m₁ m₂ : ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))] [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    {a b : ℝ} (hab : a < b) {Φ₁ : Fin m₁ → ℝ → ℝ} {Φ₂ : Fin m₂ → ℝ → ℝ}
    (hΦ₁ : ∀ s, ContDiff ℝ 2 (Φ₁ s)) (hΦ₂ : ∀ s, ContDiff ℝ 2 (Φ₂ s))
    (H₁ : TensorTrain.TTDecomposition d (fun _ ↦ m₁) r₁ ℝ)
    (H₂ : TensorTrain.TTDecomposition d (fun _ ↦ m₂) r₂ ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x.ofLp ∈ MixedBox.closedBox d a b) :
    ‖gradient (fttValueAnsatz Φ₁ H₁) x - gradient (fttValueAnsatz Φ₂ H₂) x‖ ≤
      Real.sqrt (d * MixedBox.sobolev1DConst a b ^ d) *
        Real.sqrt (MixedBox.mixedH2NormSq a b
          (TensorTrain.fttEval (fun _ ↦ Φ₁) H₁ - TensorTrain.fttEval (fun _ ↦ Φ₂) H₂)) := by
  have hΦ₁_c1 : ∀ (_ : Fin d) (s : Fin m₁), ContDiff ℝ 1 (Φ₁ s) :=
    fun _ s ↦ (hΦ₁ s).of_le (by decide)
  have hΦ₂_c1 : ∀ (_ : Fin d) (s : Fin m₂), ContDiff ℝ 1 (Φ₂ s) :=
    fun _ s ↦ (hΦ₂ s).of_le (by decide)
  have hcoord : ∀ k : Fin d,
      (gradient (fttValueAnsatz Φ₁ H₁) x - gradient (fttValueAnsatz Φ₂ H₂) x).ofLp k =
        deriv (fun t ↦ (TensorTrain.fttEval (fun _ ↦ Φ₁) H₁ -
          TensorTrain.fttEval (fun _ ↦ Φ₂) H₂) (Function.update x.ofLp k t)) (x.ofLp k) := by
    intro k
    rw [PiLp.sub_apply, fttValueAnsatz_def, fttValueAnsatz_def,
      TensorTrain.gradient_fttEval_euclidean _ H₁ x hΦ₁_c1,
      TensorTrain.gradient_fttEval_euclidean _ H₂ x hΦ₂_c1,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    have hd1 := TensorTrain.hasDerivAt_fttEval_update_fttFastGrad (fun _ ↦ Φ₁)
      (fun _ s ↦ deriv (Φ₁ s)) H₁ x.ofLp k fun s ↦
      ((hΦ₁_c1 k s).differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hd2 := TensorTrain.hasDerivAt_fttEval_update_fttFastGrad (fun _ ↦ Φ₂)
      (fun _ s ↦ deriv (Φ₂ s)) H₂ x.ofLp k fun s ↦
      ((hΦ₂_c1 k s).differentiable one_ne_zero).differentiableAt.hasDerivAt
    dsimp only; rw [← (hd1.sub hd2).deriv]; rfl
  have hsq : ‖gradient (fttValueAnsatz Φ₁ H₁) x - gradient (fttValueAnsatz Φ₂ H₂) x‖ ^ 2 ≤
      (d : ℝ) * MixedBox.sobolev1DConst a b ^ d *
        MixedBox.mixedH2NormSq a b
          (TensorTrain.fttEval (fun _ ↦ Φ₁) H₁ - TensorTrain.fttEval (fun _ ↦ Φ₂) H₂) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, hcoord]
    exact TensorTrain.sum_sq_deriv_fttEval_sub_le_mixedH2NormSq hab
      (fun _ s ↦ hΦ₁ s) (fun _ s ↦ hΦ₂ s) H₁ H₂ hx
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (by
    exact mul_nonneg (Nat.cast_nonneg d) (pow_nonneg (MixedBox.sobolev1DConst_pos hab).le d))]
  exact Real.sqrt_le_sqrt hsq

/-- Uniform spatial feedback control difference bound via mixed-$H^2$ Sobolev norm on
`[a, b]^d`. -/
theorem norm_optimalSpatialFeedback_ftt_sub_le_mixedH2 {d m₁ m₂ : ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))] [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (g_t : EuclideanSpace ℝ (Fin d) → (U →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (R_t : U →L[ℝ] U) {ℓ₀ a b : ℝ} (hab : a < b)
    (hsym : ∀ u w : U, ⟪R_t u, w⟫_ℝ = ⟪u, R_t w⟫_ℝ) (hℓ₀ : 0 < ℓ₀)
    (hcoerc : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R_t u⟫_ℝ)
    {Φ₁ : Fin m₁ → ℝ → ℝ} {Φ₂ : Fin m₂ → ℝ → ℝ}
    (hΦ₁ : ∀ s, ContDiff ℝ 2 (Φ₁ s)) (hΦ₂ : ∀ s, ContDiff ℝ 2 (Φ₂ s))
    (H₁ : TensorTrain.TTDecomposition d (fun _ ↦ m₁) r₁ ℝ)
    (H₂ : TensorTrain.TTDecomposition d (fun _ ↦ m₂) r₂ ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x.ofLp ∈ MixedBox.closedBox d a b) :
    ‖optimalSpatialFeedback g_t R_t (fttValueAnsatz Φ₁ H₁) x -
        optimalSpatialFeedback g_t R_t (fttValueAnsatz Φ₂ H₂) x‖ ≤
      (1 / 2 : ℝ) * ℓ₀⁻¹ * ‖g_t x‖ * Real.sqrt (d * MixedBox.sobolev1DConst a b ^ d) *
        Real.sqrt (MixedBox.mixedH2NormSq a b
          (TensorTrain.fttEval (fun _ ↦ Φ₁) H₁ - TensorTrain.fttEval (fun _ ↦ Φ₂) H₂)) := by
  have hlin : optimalSpatialFeedback g_t R_t (fttValueAnsatz Φ₁ H₁) x -
      optimalSpatialFeedback g_t R_t (fttValueAnsatz Φ₂ H₂) x =
      -(1 / 2 : ℝ) • clmInv R_t
        ((g_t x).adjoint (gradient (fttValueAnsatz Φ₁ H₁) x -
          gradient (fttValueAnsatz Φ₂ H₂) x)) := by
    simp only [optimalSpatialFeedback_apply, map_sub, smul_sub]
  have hinv := (exists_clmInv_of_symm_coercive hsym hℓ₀ hcoerc).2.2.2
  have hadj : ‖(g_t x).adjoint‖ = ‖g_t x‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (g_t x)
  have hgrad := norm_gradient_fttValueAnsatz_sub_le_of_mixedH2NormSq hab hΦ₁ hΦ₂ H₁ H₂ hx
  rw [hlin, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * ‖clmInv R_t ((g_t x).adjoint
          (gradient (fttValueAnsatz Φ₁ H₁) x - gradient (fttValueAnsatz Φ₂ H₂) x))‖
      ≤ (1 / 2 : ℝ) * (‖clmInv R_t‖ * ‖(g_t x).adjoint
          (gradient (fttValueAnsatz Φ₁ H₁) x - gradient (fttValueAnsatz Φ₂ H₂) x)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (‖clmInv R_t‖ * (‖(g_t x).adjoint‖ *
          ‖gradient (fttValueAnsatz Φ₁ H₁) x - gradient (fttValueAnsatz Φ₂ H₂) x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (ℓ₀⁻¹ * (‖g_t x‖ *
          (Real.sqrt (d * MixedBox.sobolev1DConst a b ^ d) *
            Real.sqrt (MixedBox.mixedH2NormSq a b
              (TensorTrain.fttEval (fun _ ↦ Φ₁) H₁ - TensorTrain.fttEval (fun _ ↦ Φ₂) H₂))))) := by
        rw [hadj]
        refine mul_le_mul_of_nonneg_left (mul_le_mul hinv
          (mul_le_mul_of_nonneg_left hgrad (norm_nonneg _)) (mul_nonneg (norm_nonneg _)
            (norm_nonneg _)) (inv_nonneg.mpr hℓ₀.le)) (by norm_num)
    _ = _ := by ring

/-- Uniform feedback control error bound via mixed-$H^2$ Sobolev norm (`main.tex:867`) for
time-indexed FTT value approximations `v_i t = fttValueAnsatz (Φ_i t) (H_i t)`. -/
theorem norm_optimalFeedbackLaw_ftt_sub_le_mixedH2 {d m₁ m₂ : ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))] [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (g : ℝ → EuclideanSpace ℝ (Fin d) → (U →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (R : ℝ → (U →L[ℝ] U)) {t ℓ₀ a b : ℝ} (hab : a < b)
    (hsym : ∀ u w : U, ⟪R t u, w⟫_ℝ = ⟪u, R t w⟫_ℝ) (hℓ₀ : 0 < ℓ₀)
    (hcoerc : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t u⟫_ℝ)
    {Φ₁ : ℝ → Fin m₁ → ℝ → ℝ} {Φ₂ : ℝ → Fin m₂ → ℝ → ℝ}
    (hΦ₁ : ∀ s, ContDiff ℝ 2 (Φ₁ t s)) (hΦ₂ : ∀ s, ContDiff ℝ 2 (Φ₂ t s))
    (H₁ : ℝ → TensorTrain.TTDecomposition d (fun _ ↦ m₁) r₁ ℝ)
    (H₂ : ℝ → TensorTrain.TTDecomposition d (fun _ ↦ m₂) r₂ ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x.ofLp ∈ MixedBox.closedBox d a b) :
    ‖optimalFeedbackLaw g R (fun s ↦ fttValueAnsatz (Φ₁ s) (H₁ s)) t x -
        optimalFeedbackLaw g R (fun s ↦ fttValueAnsatz (Φ₂ s) (H₂ s)) t x‖ ≤
      (1 / 2 : ℝ) * ℓ₀⁻¹ * ‖g t x‖ * Real.sqrt (d * MixedBox.sobolev1DConst a b ^ d) *
        Real.sqrt (MixedBox.mixedH2NormSq a b
          (TensorTrain.fttEval (fun _ ↦ Φ₁ t) (H₁ t) -
            TensorTrain.fttEval (fun _ ↦ Φ₂ t) (H₂ t))) := by
  simpa only [optimalFeedbackLaw_apply, optimalSpatialFeedback_apply] using
    norm_optimalSpatialFeedback_ftt_sub_le_mixedH2 (g t) (R t) hab hsym hℓ₀ hcoerc hΦ₁ hΦ₂
      (H₁ t) (H₂ t) hx

end MixedSobolevFeedbackBounds

/-! ### 2. Appendix B Fast Gradient Optimal Feedback Synthesis and Joint Witness -/

section FastGradientOptimalFeedback

/-- Fast optimal feedback control law evaluated via bidirectional-sweep gradient contraction
(`TensorTrain.fttFastGrad`, Algorithm `\label{TT:algo:gradient}`). -/
noncomputable def fttFastOptimalFeedback {d m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (g : ℝ → EuclideanSpace ℝ (Fin d) → (U →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (R : ℝ → (U →L[ℝ] U)) (Φ Φ' : Fin m → ℝ → ℝ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : U :=
  -(1 / 2 : ℝ) • clmInv (R t)
    ((g t x).adjoint
      (WithLp.toLp 2 (TensorTrain.fttFastGrad (fun _ ↦ Φ) (fun _ ↦ Φ') H x.ofLp)))

/-- Function-level unfolding of `fttFastOptimalFeedback`. -/
theorem fttFastOptimalFeedback_def {d m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (g : ℝ → EuclideanSpace ℝ (Fin d) → (U →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (R : ℝ → (U →L[ℝ] U)) (Φ Φ' : Fin m → ℝ → ℝ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    fttFastOptimalFeedback g R Φ Φ' H = fun t x ↦ -(1 / 2 : ℝ) • clmInv (R t)
      ((g t x).adjoint
        (WithLp.toLp 2 (TensorTrain.fttFastGrad (fun _ ↦ Φ) (fun _ ↦ Φ') H x.ofLp))) := by rfl

@[simp, grind =]
theorem fttFastOptimalFeedback_apply {d m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (g : ℝ → EuclideanSpace ℝ (Fin d) → (U →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (R : ℝ → (U →L[ℝ] U)) (Φ Φ' : Fin m → ℝ → ℝ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fttFastOptimalFeedback g R Φ Φ' H t x = -(1 / 2 : ℝ) • clmInv (R t)
      ((g t x).adjoint
        (WithLp.toLp 2 (TensorTrain.fttFastGrad (fun _ ↦ Φ) (fun _ ↦ Φ') H x.ofLp))) := by rfl

/-- Exact equality between the fast bidirectional-sweep feedback law `fttFastOptimalFeedback` and
the classical HJB feedback law `optimalFeedbackLaw` for `C^1` univariate bases `Φ` with exact
derivatives `Φ'`. -/
theorem fttFastOptimalFeedback_eq_optimalFeedbackLaw {d m : ℕ} {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (g : ℝ → EuclideanSpace ℝ (Fin d) → (U →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (R : ℝ → (U →L[ℝ] U)) {Φ Φ' : Fin m → ℝ → ℝ}
    (hΦ : ∀ s : Fin m, ContDiff ℝ 1 (Φ s))
    (hΦ' : ∀ (s : Fin m) (z : ℝ), HasDerivAt (Φ s) (Φ' s z) z)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fttFastOptimalFeedback g R Φ Φ' H t x =
      optimalFeedbackLaw g R (fun _ ↦ fttValueAnsatz Φ H) t x := by
  have hderiv : (fun (_ : Fin d) s ↦ deriv (Φ s)) = fun _ ↦ Φ' := by
    funext _ s z; exact (hΦ' s z).deriv
  rw [fttFastOptimalFeedback_apply, optimalFeedbackLaw_apply, fttValueAnsatz_def,
    TensorTrain.gradient_fttEval_euclidean (fun _ ↦ Φ) H x fun _ ↦ hΦ, hderiv]

/-- Complexity reduction of bidirectional-sweep gradient contraction (`(3 * d - 2) * m * r ^ 2`)
versus naive coordinate-by-coordinate evaluation (`d ^ 2 * m * r ^ 2`) for `3 ≤ d`, `1 ≤ m`,
`1 ≤ r`. -/
theorem ftt_gradient_complexity_improvement {d m r : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    TensorTrain.fttSweepCoreContractions d m r < TensorTrain.fttNaiveCoreContractions d m r :=
  TensorTrain.fttSweepCoreContractions_lt_fttNaiveCoreContractions_of_three_le hd hm hr

private lemma ttEval_eq_of_ranks_eq {d : ℕ} {n : Fin d → ℕ} {r r' : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    [NeZero (r' 0)] [NeZero (r' (Fin.last d))]
    (h : r = r') (T : TensorTrain.TTDecomposition d n r ℝ)
    (T' : TensorTrain.TTDecomposition d n r' ℝ)
    (hcores : ∀ q α s β α' β', α.1 = α'.1 → β.1 = β'.1 → T.cores q α s β = T'.cores q α' s β')
    (i : (q : Fin d) → Fin (n q)) :
    T.eval i = T'.eval i := by
  subst h
  have hTT : T = T' := by
    cases T; cases T'; congr 1
    funext q α s β
    exact hcores q α s β α β rfl rfl
  subst hTT
  congr 1

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` over `[0, 1]^2`: exhibits an
`H^2([0, 1])`-orthonormal basis `Φ`, a site-`0` mixed-canonical rank-`2` tensor train `H`
(`IsMixedCanonicalAt H 0`), `fttFastOptimalFeedback_eq_optimalFeedbackLaw` with nonzero feedback
control, exact Parseval identity (`MixedBox.mixedH2NormSq 0 1 (fttEval (fun _ ↦ Φ) H) =
∑ i, (H.eval i)^2`), single-core Parseval equivalence to `alsUnsquaredCoreObjective`, and strict
canonical forward ALS sweep descent of `mixedH2RegularizedLoss`. -/
theorem exists_fttFastFeedback_parseval_als_witness_fin_two :
    ∃ (Φ Φ' : Fin 2 → ℝ → ℝ)
      (H : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) (internalRankToTTRank 2 (fun _ ↦ 2)) ℝ)
      (g : ℝ → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (R : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (samples : Fin 1 → Fin 2 → ℝ) (targets : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      MixedBox.IsH2OrthonormalOn 0 1 Φ ∧
      x.ofLp ∈ MixedBox.closedBox 2 0 1 ∧
      IsMixedCanonicalAt H 0 ∧
      fttFastOptimalFeedback g R Φ Φ' H 0 x =
        optimalFeedbackLaw g R (fun _ ↦ fttValueAnsatz Φ H) 0 x ∧
      fttFastOptimalFeedback g R Φ Φ' H 0 x ≠ 0 ∧
      MixedBox.mixedH2NormSq 0 1 (TensorTrain.fttEval (fun _ ↦ Φ) H) =
        ∑ i : Fin 2 → Fin 2, (H.eval i) ^ 2 ∧
      mixedH2RegularizedLoss 0 1 Φ samples targets 1 H =
        alsUnsquaredCoreObjective Φ samples targets 1 H 0 (H.cores 0) ∧
      ∃ (hrR : ∀ q : Fin 2, q.1 + 1 < 2 → internalRankToTTRank 2 (fun _ ↦ 2) q.succ ≤
            internalRankToTTRank 2 (fun _ ↦ 2) q.castSucc * 2)
        (hrL : ∀ q : Fin 2, 0 < q.1 → internalRankToTTRank 2 (fun _ ↦ 2) q.castSucc ≤
            2 * internalRankToTTRank 2 (fun _ ↦ 2) q.succ),
        mixedH2RegularizedLoss 0 1 Φ samples targets 1
            (alsCanonicalForwardSweep hrR hrL Φ samples targets zero_lt_one H) <
          mixedH2RegularizedLoss 0 1 Φ samples targets 1 H := by
  let Φ : Fin 2 → ℝ → ℝ := fun s ↦
    if s = 0 then fun _ ↦ 1 else fun t ↦ Real.sqrt (12 / 13) * (t - 1 / 2)
  let Φ' : Fin 2 → ℝ → ℝ := fun s _ ↦ if s = 0 then 0 else Real.sqrt (12 / 13)
  have hΦ : MixedBox.IsH2OrthonormalOn 0 1 Φ := MixedBox.isH2OrthonormalOn_unitAffinePair
  have hΦ_c1 : ∀ s : Fin 2, ContDiff ℝ 1 (Φ s) := fun s ↦ (hΦ.contDiff s).of_le (by decide)
  have hΦ' : ∀ (s : Fin 2) (z : ℝ), HasDerivAt (Φ s) (Φ' s z) z := fun s z ↦ by
    fin_cases s
    · simpa [Φ, Φ'] using hasDerivAt_const z (1 : ℝ)
    · simpa [Φ, Φ'] using ((hasDerivAt_id z).sub_const (1 / 2 : ℝ)).const_mul (Real.sqrt (12 / 13))
  let r2 : Fin 3 → ℕ := internalRankToTTRank 2 (fun _ ↦ 2)
  let H : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) r2 ℝ :=
    ⟨fun q α s β ↦ if q = 0 then (if s.1 = β.1 then 1 else 0) else (if α.1 = s.1 then 1 else 0)⟩
  have hr2_0 : r2 0 = 1 := internalRankToTTRank_zero 2 (fun _ ↦ 2)
  have hr2_1 : r2 1 = 2 := by simp [r2]
  have hr2_2 : r2 (Fin.last 2) = 1 := internalRankToTTRank_last 2 (fun _ ↦ 2)
  have hcanon : IsMixedCanonicalAt H 0 := by
    rw [isMixedCanonicalAt_iff]
    refine ⟨hr2_0, hr2_2, fun q hq ↦ absurd hq (Nat.not_lt_zero _), fun q hq ↦ ?_⟩
    have hq1 : q = 1 := Fin.ext (by have := q.2; omega)
    subst hq1
    rw [TensorTrain.TTDecomposition.isRightCanonicalAt_iff]
    ext α₁ α₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      TensorTrain.TTDecomposition.slice_apply, Matrix.one_apply, Fin.sum_univ_two]
    have hr2_s1 : r2 ⟨(1 : Fin 2).1 + 1, Nat.succ_lt_succ (1 : Fin 2).2⟩ = 1 := hr2_2
    simp_rw [← (finCongr hr2_s1.symm).sum_comp, Fin.sum_univ_one]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hα₁_lt : α₁.1 < 2 := lt_of_lt_of_eq α₁.2 hr2_1
    have hα₂_lt : α₂.1 < 2 := lt_of_lt_of_eq α₂.2 hr2_1
    rcases (by omega : α₁.1 = 0 ∨ α₁.1 = 1) with hα₁ | hα₁ <;>
      rcases (by omega : α₂.1 = 0 ∨ α₂.1 = 1) with hα₂ | hα₂ <;>
      simp [H, h10, hα₁, hα₂, Fin.ext_iff]
  let g : ℝ → EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let R : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let samples : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 0]
  let targets : Fin 1 → ℝ := fun _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
  have hx : x.ofLp ∈ MixedBox.closedBox 2 0 1 := by
    rw [MixedBox.mem_closedBox_iff]
    intro p; fin_cases p <;> norm_num [x]
  have hfb := fttFastOptimalFeedback_eq_optimalFeedbackLaw g R hΦ_c1 hΦ' H 0 x
  have heval_pt : ∀ z : Fin 2 → ℝ, TensorTrain.fttEval (fun _ ↦ Φ) H z =
      1 + (12 / 13 : ℝ) * (z 0 - 1 / 2) * (z 1 - 1 / 2) := fun z ↦ by
    rw [TensorTrain.fttEval_eq_sum_eval_mul_prod]
    have hHeval : ∀ i : Fin 2 → Fin 2, H.eval i = if i 0 = i 1 then 1 else 0 := fun i ↦ by
      let r2' : Fin 3 → ℕ := ![1, 2, 1]
      have : NeZero (r2' 0) := ⟨by decide⟩
      have : NeZero (r2' (Fin.last 2)) := ⟨by decide⟩
      have hr2_eq : r2 = r2' := by
        ext k; fin_cases k
        · exact hr2_0
        · exact hr2_1
        · exact hr2_2
      let H' : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) r2' ℝ :=
        ⟨fun q α s β ↦ if q = 0 then (if s.1 = β.1 then 1 else 0) else (if α.1 = s.1 then 1 else 0)⟩
      have hH_eval : H.eval i = H'.eval i :=
        ttEval_eq_of_ranks_eq hr2_eq H H' (fun q α s β α' β' hα hβ ↦ by
          simp only [H, H', hα, hβ]) i
      rw [hH_eval, TensorTrain.TTDecomposition.eval_def,
        TensorTrain.TTDecomposition.prefixMat_succ _ 1 (by decide),
        TensorTrain.TTDecomposition.prefixMat_succ _ 0 (by decide),
        TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply]
      simp only [TensorTrain.TTDecomposition.slice_apply, H']
      have hr2'_mid : 2 = r2' ⟨1, by decide⟩ := by decide
      rw [← (finCongr hr2'_mid).sum_comp, Fin.sum_univ_two]
      rcases (by omega : (i 0).1 = 0 ∨ (i 0).1 = 1) with h0 | h0 <;>
        rcases (by omega : (i 1).1 = 0 ∨ (i 1).1 = 1) with h1 | h1 <;>
        simp [h0, h1, Fin.ext_iff]
    let ePair : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun ab p ↦ if p = 0 then ab.1 else ab.2
        invFun := fun i ↦ (i 0, i 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun i ↦ funext fun p ↦ by fin_cases p <;> rfl }
    rw [← ePair.sum_comp, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, ePair, Equiv.coe_fn_mk, hHeval, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, one_mul, zero_mul, add_zero, zero_add, Φ]
    rw [show Real.sqrt (12 / 13) * (z 0 - 1 / 2) * (Real.sqrt (12 / 13) * (z 1 - 1 / 2)) =
      (Real.sqrt (12 / 13)) ^ 2 * (z 0 - 1 / 2) * (z 1 - 1 / 2) by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12 / 13)]
  have hfb_ne : fttFastOptimalFeedback g R Φ Φ' H 0 x ≠ 0 := by
    intro h0
    have hcoord := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) h0
    have hgrad1 : TensorTrain.fttFastGrad (fun _ ↦ Φ) (fun _ ↦ Φ') H x.ofLp 1 = 6 / 13 := by
      rw [TensorTrain.fttFastGrad_eq_deriv_update (fun _ ↦ Φ) (fun _ ↦ Φ') H x.ofLp 1
        fun s ↦ hΦ' s (x.ofLp 1)]
      have hupd : (fun t ↦ TensorTrain.fttEval (fun _ ↦ Φ) H (Function.update x.ofLp 1 t)) =
          fun t ↦ 1 + (12 / 13 : ℝ) * (1 - 1 / 2) * (t - 1 / 2) := by
        ext t; rw [heval_pt]; simp [x]
      rw [hupd, ((((hasDerivAt_id' (x.ofLp 1)).sub_const (1 / 2 : ℝ)).const_mul
        ((12 / 13 : ℝ) * (1 - 1 / 2))).const_add (1 : ℝ)).deriv]
      norm_num
    simp only [fttFastOptimalFeedback_apply, g, R, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, clmInv_id, PiLp.smul_apply, smul_eq_mul] at hcoord
    rw [hgrad1] at hcoord; norm_num at hcoord
  have hparseval := TensorTrain.mixedH2NormSq_fttEval_eq_sum_eval_sq (fun _ : Fin 2 ↦ hΦ) H
  have hloss := mixedH2RegularizedLoss_updateCore_eq_alsUnsquaredCoreObjective hΦ samples targets
    1 H 0 hcanon (H.cores 0)
  rw [TensorTrain.updateCore_self] at hloss
  have hrR : ∀ q : Fin 2, q.1 + 1 < 2 → r2 q.succ ≤ r2 q.castSucc * 2 := by
    intro q hq; fin_cases q
    · change r2 1 ≤ r2 0 * 2; rw [hr2_0, hr2_1]
    · exfalso; dsimp at hq; omega
  have hrL : ∀ q : Fin 2, 0 < q.1 → r2 q.castSucc ≤ 2 * r2 q.succ := by
    intro q hq; fin_cases q
    · exfalso; dsimp at hq; omega
    · change r2 1 ≤ 2 * r2 (Fin.last 2); rw [hr2_1, hr2_2]
  have hals_strict : mixedH2RegularizedLoss 0 1 Φ samples targets 1
      (alsCanonicalForwardSweep hrR hrL Φ samples targets zero_lt_one H) <
      mixedH2RegularizedLoss 0 1 Φ samples targets 1 H := by
    refine mixedH2RegularizedLoss_alsCanonicalForwardSweep_lt_of_step0_lt hrR hrL hΦ samples
      targets zero_lt_one zero_lt_two H hcanon ?_
    let C0 : Fin (r2 (0 : Fin 2).castSucc) → Fin 2 → Fin (r2 (0 : Fin 2).succ) → ℝ :=
      fun _ _ _ ↦ 0
    refine mixedH2RegularizedLoss_alsUnsquaredStep_lt_of_lt hΦ samples targets zero_lt_one H 0
      hcanon (C := C0) ?_
    have hC0_zero : ∀ j : Fin 1, TensorTrain.fttEval (fun _ ↦ Φ)
        (TensorTrain.updateCore H 0 C0) (samples j) = 0 := fun j ↦ by
      rw [TensorTrain.fttEval_updateCore]; simp [C0]
    have hm0 : MixedBox.mixedH2NormSq 0 1
        (TensorTrain.fttEval (fun _ ↦ Φ) (TensorTrain.updateCore H 0 C0)) = 0 := by
      rw [TensorTrain.mixedH2NormSq_fttEval_eq_sum_eval_sq (fun _ ↦ hΦ),
        sum_eval_sq_updateCore_of_isMixedCanonicalAt H 0 hcanon C0]
      simp [C0]
    have hmH : 0 < MixedBox.mixedH2NormSq 0 1 (TensorTrain.fttEval (fun _ ↦ Φ) H) := by
      rw [hparseval]
      conv_rhs => rw [← TensorTrain.updateCore_self H 0]
      rw [sum_eval_sq_updateCore_of_isMixedCanonicalAt H 0 hcanon (H.cores 0)]
      let i00 : Fin (r2 (0 : Fin 2).castSucc) := ⟨0, by change 0 < r2 0; rw [hr2_0]; decide⟩
      let j00 : Fin (r2 (0 : Fin 2).succ) := ⟨0, by change 0 < r2 1; rw [hr2_1]; decide⟩
      have h00_le : (H.cores 0 i00 0 j00) ^ 2 ≤ ∑ α : Fin (r2 (0 : Fin 2).castSucc),
          ∑ s : Fin 2, ∑ β : Fin (r2 (0 : Fin 2).succ), (H.cores 0 α s β) ^ 2 :=
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)).trans
          ((Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ _)).trans (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg
              fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)))
      have h00 : (H.cores 0 i00 0 j00) ^ 2 = 1 := by simp [H, j00]
      rw [h00] at h00_le
      linarith
    have hloss_C0 : mixedH2RegularizedLoss 0 1 Φ samples targets 1
        (TensorTrain.updateCore H 0 C0) = 0 := by
      rw [mixedH2RegularizedLoss_apply, hm0]
      simp [hC0_zero, targets]
    have hloss_H_pos : 0 < mixedH2RegularizedLoss 0 1 Φ samples targets 1 H := by
      rw [mixedH2RegularizedLoss_apply]
      have hdata_nn : 0 ≤ (1 / (1 : ℝ)) * ∑ j : Fin 1,
          (TensorTrain.fttEval (fun _ ↦ Φ) H (samples j) - targets j) ^ 2 :=
        mul_nonneg (one_div_nonneg.mpr zero_le_one) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsqrt_pos : 0 < 1 * Real.sqrt
          (MixedBox.mixedH2NormSq 0 1 (TensorTrain.fttEval (fun _ ↦ Φ) H)) :=
        mul_pos zero_lt_one (Real.sqrt_pos.mpr hmH)
      linarith
    rw [hloss_C0]
    exact hloss_H_pos
  exact ⟨Φ, Φ', H, g, R, samples, targets, x, hΦ, hx, hcanon, hfb, hfb_ne, hparseval, hloss,
    hrR, hrL, hals_strict⟩

end FastGradientOptimalFeedback

end Papers.arxiv_2104_06108
