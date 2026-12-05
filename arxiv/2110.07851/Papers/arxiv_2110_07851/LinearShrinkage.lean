module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew David Pearce, Armin Hatefi,
   "Multiple Observers Ranked Set Samples for Shrinkage Estimators", arXiv:2110.07851 (v1),
   https://arxiv.org/abs/2110.07851. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07851.CovarianceMoments
public import Papers.arxiv_2110_07851.MultiObserverRSS
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Algebra.Order.Star.Real

/-!
# Linear Regression Shrinkage Estimators, Canonical Form, and RSS Moments

Formalizes LS, ridge, Liu-type, and one-parameter Liu regression estimators, shrinkage matrices,
canonical orthogonal diagonalization, finite-sample moment laws, MRS/MMR concomitant
specializations, collinear predictor generation, empirical performance metrics, Section 5 tuning
parameter selectors, and a finite non-vacuity witness from Pearce and Hatefi (*Multiple Observers
Ranked Set Samples for Shrinkage Estimators*, `arXiv:2110.07851v1`), under standard Lean axioms.

## Main declarations

* `lsEstimate`, `ridgeEstimate`, `ridgeShrinkageMatrix`, `liuTypeEstimate`,
  `liuTypeShrinkageMatrix`, `liuOneMatrix`, `liuOneEstimate`, `ridgeObjective`,
  `isMinOn_ridgeObjective_iff`.
* `canonicalUnitary`, `canonicalDesign`, `canonicalParam`, `canonicalDesign_mulVec_canonicalParam`,
  `gramMatrix_canonicalDesign`.
* `moments_ls_rss`, `moments_ridge_rss`, `moments_liu_rss`, `moments_ls_mrs`, `moments_ridge_mrs`,
  `moments_liu_mrs`, `moments_ls_mrsConcomitant`, `moments_ridge_mrsConcomitant`,
  `moments_liu_mrsConcomitant`, `moments_ls_mmrConcomitant`, `moments_ridge_mmrConcomitant`,
  `moments_liu_mmrConcomitant`.
* `collinearPredictor`, `pearsonCorr_collinearPredictor_eq_sq`,
  `pearsonCorr_collinearPredictor_twoParam`, `sseMeasure`, `empiricalMSE`, `relativeEfficiency`,
  `exists_linearShrinkage_nonvacuity_witness`.
* `hkbRidgeParam`, `canonicalRidgeEstimate`,
  `canonicalRidgeEstimate_eq_transpose_mulVec_ridgeEstimate`, `liuOptimalK`, `liuOptimalD`,
  `liuOptimalD_denom_pos`.

## Source correspondence

* `arXiv:2110.07851v1` (`shrinkage_oct5.tex`, ``, ``,
  ``): linear model `\eqref{reg}`, canonical diagonalization, `\eqref{ls}` /
  `\eqref{ls_rss}`, `\eqref{ridge}` / `\eqref{ridge_rss}`, `\eqref{liu}` / `\eqref{liu_rss}`,
  `\eqref{liu_one}`, `\eqref{le1_2}`, Lemma 1 (``), Lemma 2
  (``), Lemma 3 (``), `\eqref{gen:predictor}`,
  Section 5 tuning selectors (`shrinkage_oct5.tex:771--779`), Study 3 two-parameter collinear
  predictors (`shrinkage_oct5.tex:963--965`), and MSE/RE simulation metrics.

## Formalization notes

* `shrinkage_oct5.tex:260` writes `Z = Xᵀ U` instead of `Z = X U`; refuted by
  `errata_canonical_design_transpose_false` in `Errata.lean` and repaired by `canonicalDesign`.
  See `Papers/arxiv_2110_07851/README.md` (`## Formalization Notes`) for source modeling notes.
-/

public section

namespace Papers.arxiv_2110_07851

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### 1. Estimators, Shrinkage Matrices, and Ridge Objective -/

section Estimators

variable {ι κ : Type*}

section MatrixEstimators

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Ordinary least-squares estimator `(Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)` for linear regression. -/
noncomputable def lsEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) : κ → ℝ := multipleOlsEstimate X y

theorem lsEstimate_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    lsEstimate X y = multipleOlsEstimate X y := by rfl
@[simp] theorem lsEstimate_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) :
    lsEstimate X y j = ((gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) j := by rfl

/-- Ridge regression estimator `(Xᵀ * X + k • 1)⁻¹ *ᵥ (Xᵀ *ᵥ y)` with tuning parameter `k`. -/
noncomputable def ridgeEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℝ) : κ → ℝ :=
  (gramMatrix X + k • 1)⁻¹ *ᵥ (Xᵀ *ᵥ y)

theorem ridgeEstimate_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℝ) :
    ridgeEstimate X y k = (gramMatrix X + k • 1)⁻¹ *ᵥ (Xᵀ *ᵥ y) := by rfl
@[simp] theorem ridgeEstimate_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℝ) (j : κ) :
    ridgeEstimate X y k j = ((gramMatrix X + k • 1)⁻¹ *ᵥ (Xᵀ *ᵥ y)) j := by rfl

/-- Ridge shrinkage matrix `W = (1 + k • (Xᵀ * X)⁻¹)⁻¹`. -/
noncomputable def ridgeShrinkageMatrix (X : Matrix ι κ ℝ) (k : ℝ) : Matrix κ κ ℝ :=
  (1 + k • (gramMatrix X)⁻¹)⁻¹

theorem ridgeShrinkageMatrix_def (X : Matrix ι κ ℝ) (k : ℝ) :
    ridgeShrinkageMatrix X k = (1 + k • (gramMatrix X)⁻¹)⁻¹ := by rfl

/-- Two-parameter Liu-type estimator `(S + k • 1)⁻¹ *ᵥ (Xᵀ *ᵥ y + d • ridgeEstimate X y k)`. -/
noncomputable def liuTypeEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) (k d : ℝ) : κ → ℝ :=
  (gramMatrix X + k • 1)⁻¹ *ᵥ (Xᵀ *ᵥ y + d • ridgeEstimate X y k)

theorem liuTypeEstimate_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (k d : ℝ) : liuTypeEstimate X y k d =
    (gramMatrix X + k • 1)⁻¹ *ᵥ (Xᵀ *ᵥ y + d • ridgeEstimate X y k) := by rfl
@[simp] theorem liuTypeEstimate_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (k d : ℝ) (j : κ) :
    liuTypeEstimate X y k d j =
      ((gramMatrix X + k • 1)⁻¹ *ᵥ (Xᵀ *ᵥ y + d • ridgeEstimate X y k)) j := by rfl

/-- Liu-type shrinkage matrix `(S + k • 1)⁻¹ * (1 + d • (S + k • 1)⁻¹) * S`. -/
noncomputable def liuTypeShrinkageMatrix (X : Matrix ι κ ℝ) (k d : ℝ) : Matrix κ κ ℝ :=
  (gramMatrix X + k • 1)⁻¹ * (1 + d • (gramMatrix X + k • 1)⁻¹) * gramMatrix X

theorem liuTypeShrinkageMatrix_def (X : Matrix ι κ ℝ) (k d : ℝ) : liuTypeShrinkageMatrix X k d =
    (gramMatrix X + k • 1)⁻¹ * (1 + d • (gramMatrix X + k • 1)⁻¹) * gramMatrix X := by rfl

/-- One-parameter Liu shrinkage matrix `F_d = (S + 1)⁻¹ * (S + d • 1)`. -/
noncomputable def liuOneMatrix (X : Matrix ι κ ℝ) (d : ℝ) : Matrix κ κ ℝ :=
  (gramMatrix X + 1)⁻¹ * (gramMatrix X + d • 1)

theorem liuOneMatrix_def (X : Matrix ι κ ℝ) (d : ℝ) :
    liuOneMatrix X d = (gramMatrix X + 1)⁻¹ * (gramMatrix X + d • 1) := by rfl

/-- One-parameter Liu estimator `F_d *ᵥ lsEstimate X y`. -/
noncomputable def liuOneEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) (d : ℝ) : κ → ℝ :=
  liuOneMatrix X d *ᵥ lsEstimate X y

theorem liuOneEstimate_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (d : ℝ) :
    liuOneEstimate X y d = liuOneMatrix X d *ᵥ lsEstimate X y := by rfl
@[simp] theorem liuOneEstimate_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (d : ℝ) (j : κ) :
    liuOneEstimate X y d j = (liuOneMatrix X d *ᵥ lsEstimate X y) j := by rfl

end MatrixEstimators

/-- Penalized L² ridge objective `olsObjective X y β + k * (β ⬝ᵥ β)`. -/
def ridgeObjective [Fintype ι] [Fintype κ] (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℝ) (β : κ → ℝ) :
    ℝ := olsObjective X y β + k * (β ⬝ᵥ β)

theorem ridgeObjective_def [Fintype ι] [Fintype κ] (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℝ)
    (β : κ → ℝ) : ridgeObjective X y k β = olsObjective X y β + k * (β ⬝ᵥ β) := by rfl
@[simp] theorem ridgeObjective_apply [Fintype ι] [Fintype κ] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (k : ℝ) (β : κ → ℝ) :
    ridgeObjective X y k β = (∑ i : ι, (y i - (X *ᵥ β) i) ^ 2) + k * (β ⬝ᵥ β) := by rfl

end Estimators

/-! ### 2. Positive Definiteness, Invertibility, Factorizations, and Optimality -/

section AlgebraAndOptimality

variable {ι κ : Type*}

/-- Adding `k • 1` (`0 ≤ k`) to a positive-definite Gram matrix preserves positive definiteness. -/
theorem gramMatrix_add_smul_posDef [Fintype ι] [DecidableEq κ] {X : Matrix ι κ ℝ}
    (hX : (gramMatrix X).PosDef) {k : ℝ} (hk : 0 ≤ k) :
    (gramMatrix X + k • (1 : Matrix κ κ ℝ)).PosDef :=
  hX.add_posSemidef (Matrix.PosSemidef.one.smul hk)

/-- Adding `k • 1` (`0 < k`) to any Gram matrix yields a positive-definite matrix. -/
theorem gramMatrix_add_smul_posDef_of_pos [Fintype ι] [Finite κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) {k : ℝ} (hk : 0 < k) :
    (gramMatrix X + k • (1 : Matrix κ κ ℝ)).PosDef := by
  rw [add_comm]; exact (Matrix.PosDef.one.smul hk).add_posSemidef (gramMatrix_posSemidef X)

private lemma commute_inv_left [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ ℝ} (hA : IsUnit A)
    (hAB : Commute A B) : Commute A⁻¹ B := by
  have hd := (Matrix.isUnit_iff_isUnit_det A).mp hA
  calc A⁻¹ * B = A⁻¹ * (B * (A * A⁻¹)) := by rw [Matrix.mul_nonsing_inv A hd, Matrix.mul_one]
    _ = B * A⁻¹ := by rw [← Matrix.mul_assoc B A, ← hAB.eq, Matrix.mul_assoc A B A⁻¹,
        ← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul A hd, Matrix.one_mul]

section RankOptimality

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Under `0 ≤ k` and `(Function.Injective X.mulVec ∨ 0 < k)`, `gramMatrix X + k • 1` is positive
definite. -/
theorem gramMatrix_add_smul_posDef_of_or {X : Matrix ι κ ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hXk : Function.Injective X.mulVec ∨ 0 < k) :
    (gramMatrix X + k • (1 : Matrix κ κ ℝ)).PosDef := by
  rcases hXk with hX | hkpos
  · exact gramMatrix_add_smul_posDef ((posDef_gramMatrix_iff_injective X).mpr hX) hk
  · exact gramMatrix_add_smul_posDef_of_pos X hkpos

/-- Under full column rank and `0 ≤ k`, `gramMatrix X + k • 1` is invertible. -/
theorem gramMatrix_add_smul_isUnit {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {k : ℝ} (hk : 0 ≤ k) : IsUnit (gramMatrix X + k • (1 : Matrix κ κ ℝ)) :=
  (gramMatrix_add_smul_posDef ((posDef_gramMatrix_iff_injective X).mpr hX) hk).isUnit

/-- For `0 < k`, `gramMatrix X + k • 1` is invertible for every design matrix `X`. -/
theorem gramMatrix_add_smul_isUnit_of_pos (X : Matrix ι κ ℝ) {k : ℝ} (hk : 0 < k) :
    IsUnit (gramMatrix X + k • (1 : Matrix κ κ ℝ)) :=
  (gramMatrix_add_smul_posDef_of_pos X hk).isUnit

/-- Under full column rank and `0 ≤ k`, `1 + k • (gramMatrix X)⁻¹` is positive definite. -/
theorem ridge_factor_posDef {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {k : ℝ}
    (hk : 0 ≤ k) : ((1 : Matrix κ κ ℝ) + k • (gramMatrix X)⁻¹).PosDef :=
  Matrix.PosDef.one.add_posSemidef (((posDef_gramMatrix_iff_injective X).mpr hX).inv.posSemidef.smul
    hk)

/-- Under full column rank and `0 ≤ k`, `1 + k • (gramMatrix X)⁻¹` is invertible. -/
theorem ridge_factor_isUnit {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {k : ℝ}
    (hk : 0 ≤ k) : IsUnit ((1 : Matrix κ κ ℝ) + k • (gramMatrix X)⁻¹) :=
  (ridge_factor_posDef hX hk).isUnit

/-- Right identity `ridgeShrinkageMatrix X k * (gramMatrix X)⁻¹ = (gramMatrix X + k • 1)⁻¹`. -/
theorem ridgeShrinkageMatrix_mul_gram_inv {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {k : ℝ} (hk : 0 ≤ k) :
    ridgeShrinkageMatrix X k * (gramMatrix X)⁻¹ = (gramMatrix X + k • (1 : Matrix κ κ ℝ))⁻¹ := by
  have hS := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hW := (Matrix.isUnit_iff_isUnit_det _).mp (ridge_factor_isUnit hX hk)
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [show gramMatrix X + k • (1 : Matrix κ κ ℝ) = gramMatrix X * (1 + k • (gramMatrix X)⁻¹) by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hS],
    ridgeShrinkageMatrix_def, ← Matrix.mul_assoc, Matrix.mul_assoc (gramMatrix X),
    Matrix.mul_nonsing_inv _ hW, Matrix.mul_one, Matrix.mul_nonsing_inv _ hS]

/-- Left identity `(gramMatrix X)⁻¹ * ridgeShrinkageMatrix X k = (gramMatrix X + k • 1)⁻¹`. -/
theorem gram_inv_mul_ridgeShrinkageMatrix {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {k : ℝ} (hk : 0 ≤ k) :
    (gramMatrix X)⁻¹ * ridgeShrinkageMatrix X k = (gramMatrix X + k • (1 : Matrix κ κ ℝ))⁻¹ := by
  have hS := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hW := (Matrix.isUnit_iff_isUnit_det _).mp (ridge_factor_isUnit hX hk)
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [show gramMatrix X + k • (1 : Matrix κ κ ℝ) = (1 + k • (gramMatrix X)⁻¹) * gramMatrix X by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hS],
    ridgeShrinkageMatrix_def, Matrix.mul_assoc, ← Matrix.mul_assoc _ (1 + k • (gramMatrix X)⁻¹),
    Matrix.nonsing_inv_mul _ hW, Matrix.one_mul, Matrix.nonsing_inv_mul _ hS]

/-- Ridge shrinkage matrix commutes with `(gramMatrix X)⁻¹`. -/
theorem commute_ridgeShrinkageMatrix_gram_inv {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {k : ℝ} (hk : 0 ≤ k) : Commute (ridgeShrinkageMatrix X k) (gramMatrix X)⁻¹ :=
  (ridgeShrinkageMatrix_mul_gram_inv hX hk).trans (gram_inv_mul_ridgeShrinkageMatrix hX hk).symm

/-- Factorization of the ridge estimator via `ridgeShrinkageMatrix` and `lsEstimate`. -/
theorem ridgeEstimate_eq_shrinkage_mulVec {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (y : ι → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ridgeEstimate X y k = ridgeShrinkageMatrix X k *ᵥ lsEstimate X y := by
  rw [ridgeEstimate_def, lsEstimate_def, multipleOlsEstimate_def,
    ← ridgeShrinkageMatrix_mul_gram_inv hX hk]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma ridgeObjective_add_perturbation (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℝ)
    (β₀ δ : κ → ℝ) : ridgeObjective X y k (β₀ + δ) = ridgeObjective X y k β₀ +
      δ ⬝ᵥ ((gramMatrix X + k • (1 : Matrix κ κ ℝ)) *ᵥ δ) +
      2 * (δ ⬝ᵥ ((gramMatrix X + k • (1 : Matrix κ κ ℝ)) *ᵥ β₀ - Xᵀ *ᵥ y)) := by
  have hols : olsObjective X y (β₀ + δ) = olsObjective X y β₀ + (∑ i : ι, (X *ᵥ δ) i ^ 2) +
      2 * (δ ⬝ᵥ (gramMatrix X *ᵥ β₀ - Xᵀ *ᵥ y)) := by
    have ht (i : ι) : (y i - (X *ᵥ (β₀ + δ)) i) ^ 2 = (y i - (X *ᵥ β₀) i) ^ 2 +
        (X *ᵥ δ) i ^ 2 + 2 * ((X *ᵥ δ) i * ((X *ᵥ β₀) i - y i)) := by
      rw [Matrix.mulVec_add, Pi.add_apply]; ring
    simp_rw [olsObjective_def, ht, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 2
    rw [show (∑ i : ι, (X *ᵥ δ) i * ((X *ᵥ β₀) i - y i)) = (X *ᵥ δ) ⬝ᵥ (X *ᵥ β₀ - y) from rfl,
      ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, ← gramMatrix_def]
  have hpen : k * ((β₀ + δ) ⬝ᵥ (β₀ + δ)) = k * (β₀ ⬝ᵥ β₀) + k * (δ ⬝ᵥ δ) +
      2 * (δ ⬝ᵥ (k • β₀)) := by
    simp [dotProduct_add, add_dotProduct, dotProduct_comm β₀ δ, dotProduct_smul]; ring
  have hq : (∑ i : ι, (X *ᵥ δ) i ^ 2) + k * (δ ⬝ᵥ δ) =
      δ ⬝ᵥ ((gramMatrix X + k • (1 : Matrix κ κ ℝ)) *ᵥ δ) := by
    rw [← dotProduct_gramMatrix_mulVec, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hl : (gramMatrix X *ᵥ β₀ - Xᵀ *ᵥ y) + k • β₀ =
      (gramMatrix X + k • (1 : Matrix κ κ ℝ)) *ᵥ β₀ - Xᵀ *ᵥ y := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; abel
  rw [ridgeObjective_def, hols, hpen, ridgeObjective_def, ← hl, dotProduct_add]
  linear_combination hq

/-- Unique variational characterization of `ridgeEstimate X y k`. -/
theorem isMinOn_ridgeObjective_iff {X : Matrix ι κ ℝ} (y : ι → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (hXk : Function.Injective X.mulVec ∨ 0 < k) (β : κ → ℝ) :
    IsMinOn (ridgeObjective X y k) Set.univ β ↔ β = ridgeEstimate X y k := by
  have hpd := gramMatrix_add_smul_posDef_of_or hk hXk
  have hnorm : (gramMatrix X + k • (1 : Matrix κ κ ℝ)) *ᵥ ridgeEstimate X y k = Xᵀ *ᵥ y := by
    rw [ridgeEstimate_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit), Matrix.one_mulVec]
  have hexcess (β' : κ → ℝ) : ridgeObjective X y k β' =
      ridgeObjective X y k (ridgeEstimate X y k) + (β' - ridgeEstimate X y k) ⬝ᵥ
        ((gramMatrix X + k • (1 : Matrix κ κ ℝ)) *ᵥ (β' - ridgeEstimate X y k)) := by
    conv_lhs => rw [show β' = ridgeEstimate X y k + (β' - ridgeEstimate X y k) from
      (add_sub_cancel _ _).symm]
    rw [ridgeObjective_add_perturbation, hnorm, sub_self, dotProduct_zero, mul_zero, add_zero]
  refine ⟨fun hmin ↦ by_contra fun hne ↦ ?_, fun hβ β' _ ↦ ?_⟩
  · have hpos : 0 < (β - ridgeEstimate X y k) ⬝ᵥ ((gramMatrix X + k • (1 : Matrix κ κ ℝ)) *ᵥ
        (β - ridgeEstimate X y k)) := by simpa using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith [hexcess β, show ridgeObjective X y k β ≤ ridgeObjective X y k (ridgeEstimate X y k)
      from hmin (Set.mem_univ _)]
  · change ridgeObjective X y k β ≤ ridgeObjective X y k β'; rw [hβ, hexcess β']
    exact le_add_of_nonneg_right (by simpa [star_trivial] using
      hpd.posSemidef.dotProduct_mulVec_nonneg (β' - ridgeEstimate X y k))

/-- Factorization of `liuTypeEstimate` via `liuTypeShrinkageMatrix` and `lsEstimate`. -/
theorem liuTypeEstimate_eq_shrinkage_mulVec {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (y : ι → ℝ) (k d : ℝ) :
    liuTypeEstimate X y k d = liuTypeShrinkageMatrix X k d *ᵥ lsEstimate X y := by
  have hXy : Xᵀ *ᵥ y = gramMatrix X *ᵥ lsEstimate X y := by
    rw [lsEstimate_def, gramMatrix_mulVec_multipleOlsEstimate
      ((isUnit_det_gramMatrix_iff_injective X).mpr hX) y]
  rw [liuTypeEstimate_def, ridgeEstimate_def, liuTypeShrinkageMatrix_def, hXy,
    ← Matrix.mulVec_mulVec (lsEstimate X y), ← Matrix.mulVec_mulVec (gramMatrix X *ᵥ
      lsEstimate X y), Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- Alternative matrix-factorization form of `liuOneEstimate` in terms of `lsEstimate`. -/
theorem liuOneEstimate_eq_alt {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (y : ι → ℝ)
    (d : ℝ) : (gramMatrix X + 1)⁻¹ *ᵥ (Xᵀ *ᵥ y + d • lsEstimate X y) =
      liuOneMatrix X d *ᵥ lsEstimate X y := by
  have hXy : Xᵀ *ᵥ y = gramMatrix X *ᵥ lsEstimate X y := by
    rw [lsEstimate_def, gramMatrix_mulVec_multipleOlsEstimate
      ((isUnit_det_gramMatrix_iff_injective X).mpr hX) y]
  rw [hXy, liuOneMatrix_def, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Expanded Gram-inverse form of `liuOneEstimate_eq_alt`. -/
theorem liuOneEstimate_eq_alt_gram_inv {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (y : ι → ℝ) (d : ℝ) : (gramMatrix X + 1)⁻¹ *ᵥ (Xᵀ *ᵥ y + d • lsEstimate X y) =
      liuOneMatrix X d *ᵥ ((gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) := liuOneEstimate_eq_alt hX y d

private lemma commute_gram_add_smul_inv_gram (X : Matrix ι κ ℝ) {k : ℝ}
    (hM : IsUnit (gramMatrix X + k • (1 : Matrix κ κ ℝ))) :
    Commute (gramMatrix X + k • (1 : Matrix κ κ ℝ))⁻¹ (gramMatrix X) := by
  refine commute_inv_left hM ?_
  change (gramMatrix X + k • 1) * gramMatrix X = gramMatrix X * (gramMatrix X + k • 1)
  simp [Matrix.add_mul, Matrix.mul_add]

/-- `liuOneMatrix X d` commutes with `(gramMatrix X)⁻¹` under full column rank. -/
theorem commute_liuOneMatrix_gram_inv {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (d : ℝ) : Commute (liuOneMatrix X d) (gramMatrix X)⁻¹ := by
  have hS : IsUnit (gramMatrix X) := ((posDef_gramMatrix_iff_injective X).mpr hX).isUnit
  have hc1 : Commute (gramMatrix X + (1 : Matrix κ κ ℝ))⁻¹ (gramMatrix X)⁻¹ := by
    refine (commute_inv_left hS ?_).symm
    have h := (commute_gram_add_smul_inv_gram X (gramMatrix_add_smul_isUnit_of_pos X
      zero_lt_one)).symm; rwa [one_smul] at h
  have hcS : Commute (gramMatrix X) (gramMatrix X)⁻¹ :=
    (commute_inv_left hS rfl).symm
  rw [liuOneMatrix_def]; exact hc1.mul_left (hcS.add_left ((Commute.one_left _).smul_left d))

/-- `ridgeShrinkageMatrix X k` is symmetric under full column rank and `0 ≤ k`. -/
theorem ridgeShrinkageMatrix_isSymm {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {k : ℝ} (hk : 0 ≤ k) : (ridgeShrinkageMatrix X k).IsSymm :=
  (ridge_factor_posDef hX hk).inv.isHermitian

/-- `liuOneMatrix X d` is symmetric for every design matrix `X` and parameter `d`. -/
theorem liuOneMatrix_isSymm (X : Matrix ι κ ℝ) (d : ℝ) : (liuOneMatrix X d).IsSymm := by
  have hS1_pd := gramMatrix_add_smul_posDef_of_pos X zero_lt_one
  have hc : Commute (gramMatrix X + (1 : Matrix κ κ ℝ))⁻¹ (gramMatrix X + d • 1) := by
    have h := commute_gram_add_smul_inv_gram X hS1_pd.isUnit; rw [one_smul] at h
    exact h.add_right ((Commute.one_right _).smul_right d)
  rw [one_smul] at hS1_pd
  rw [Matrix.IsSymm, liuOneMatrix_def, Matrix.transpose_mul, hS1_pd.inv.isHermitian.isSymm,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, gramMatrix_transpose]
  exact hc.eq.symm

/-- `liuTypeShrinkageMatrix X k d` is symmetric under full column rank and `0 ≤ k`. -/
theorem liuTypeShrinkageMatrix_isSymm {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {k : ℝ} (hk : 0 ≤ k) (d : ℝ) : (liuTypeShrinkageMatrix X k d).IsSymm := by
  have hM_pd := gramMatrix_add_smul_posDef ((posDef_gramMatrix_iff_injective X).mpr hX) hk
  set M := gramMatrix X + k • (1 : Matrix κ κ ℝ)
  have hMinv : (M⁻¹)ᵀ = M⁻¹ := hM_pd.inv.isHermitian
  have hcMS := commute_gram_add_smul_inv_gram X hM_pd.isUnit
  have hcBS : Commute (1 + d • M⁻¹) (gramMatrix X) :=
    (Commute.one_left _).add_left (hcMS.smul_left d)
  have hcMB : Commute M⁻¹ (1 + d • M⁻¹) :=
    (Commute.one_right _).add_right ((Commute.refl M⁻¹).smul_right d)
  rw [Matrix.IsSymm, liuTypeShrinkageMatrix_def]
  change (M⁻¹ * (1 + d • M⁻¹) * gramMatrix X)ᵀ = M⁻¹ * (1 + d • M⁻¹) * gramMatrix X
  rw [Matrix.transpose_mul, Matrix.transpose_mul, gramMatrix_transpose, Matrix.transpose_add,
    Matrix.transpose_one, Matrix.transpose_smul, hMinv, Matrix.mul_assoc, ← hcMB.eq,
    ← Matrix.mul_assoc, ← hcMS.eq, Matrix.mul_assoc, hcBS.eq]

/-- At `k = 0`, `ridgeEstimate` reduces to `lsEstimate`. -/
theorem ridgeEstimate_zero (X : Matrix ι κ ℝ) (y : ι → ℝ) : ridgeEstimate X y 0 = lsEstimate X y :=
  by rw [ridgeEstimate_def, lsEstimate_def, multipleOlsEstimate_def, zero_smul, add_zero]

/-- At `d = 0`, `liuTypeEstimate` reduces to `ridgeEstimate`. -/
theorem liuTypeEstimate_zero (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℝ) :
    liuTypeEstimate X y k 0 = ridgeEstimate X y k := by
  rw [liuTypeEstimate_def, ridgeEstimate_def, zero_smul, add_zero]

/-- At `d = 1`, `liuOneMatrix` equals the identity matrix. -/
theorem liuOneMatrix_one (X : Matrix ι κ ℝ) : liuOneMatrix X 1 = 1 := by
  have hpd := gramMatrix_add_smul_posDef_of_pos X zero_lt_one; rw [one_smul] at hpd
  rw [liuOneMatrix_def, one_smul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit)]

/-- At `d = 1`, `liuOneEstimate` reduces to `lsEstimate`. -/
theorem liuOneEstimate_one (X : Matrix ι κ ℝ) (y : ι → ℝ) : liuOneEstimate X y 1 = lsEstimate X y :=
  by rw [liuOneEstimate_def, liuOneMatrix_one, Matrix.one_mulVec]

end RankOptimality

end AlgebraAndOptimality

/-! ### 3. Canonical Form of Linear Regression -/

section CanonicalForm

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Orthogonal eigenvector matrix `U` diagonalizing `gramMatrix X`. -/
noncomputable def canonicalUnitary (X : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  (ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvectorUnitary

theorem canonicalUnitary_def (X : Matrix ι κ ℝ) : canonicalUnitary X =
    ((ProbabilityTheory.gramMatrix_posSemidef X).isHermitian.eigenvectorUnitary :
      Matrix κ κ ℝ) := by rfl

/-- Canonical design matrix `Z = X * U` formed from `X` and `canonicalUnitary X`. -/
noncomputable def canonicalDesign (X : Matrix ι κ ℝ) : Matrix ι κ ℝ := X * canonicalUnitary X

theorem canonicalDesign_def (X : Matrix ι κ ℝ) :
    canonicalDesign X = X * canonicalUnitary X := by rfl

/-- Canonical parameter vector `γ = Uᵀ *ᵥ β`. -/
noncomputable def canonicalParam (X : Matrix ι κ ℝ) (β : κ → ℝ) : κ → ℝ :=
  (canonicalUnitary X)ᵀ *ᵥ β

theorem canonicalParam_def (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    canonicalParam X β = (canonicalUnitary X)ᵀ *ᵥ β := by rfl

/-- Orthogonality identity `U * Uᵀ = 1` for `canonicalUnitary X`. -/
theorem canonicalUnitary_mul_transpose_self (X : Matrix ι κ ℝ) :
    canonicalUnitary X * (canonicalUnitary X)ᵀ = 1 := by
  simpa [canonicalUnitary_def, Matrix.star_eq_conjTranspose] using
    Unitary.coe_mul_star_self (gramMatrix_posSemidef X).isHermitian.eigenvectorUnitary

/-- Orthogonality identity `Uᵀ * U = 1` for `canonicalUnitary X`. -/
theorem canonicalUnitary_transpose_mul_self (X : Matrix ι κ ℝ) :
    (canonicalUnitary X)ᵀ * canonicalUnitary X = 1 := by
  simpa [canonicalUnitary_def, Matrix.star_eq_conjTranspose] using
    Unitary.coe_star_mul_self (gramMatrix_posSemidef X).isHermitian.eigenvectorUnitary

/-- Canonical predictor identity `Z *ᵥ γ = X *ᵥ β`. -/
theorem canonicalDesign_mulVec_canonicalParam (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    canonicalDesign X *ᵥ canonicalParam X β = X *ᵥ β := by
  rw [canonicalDesign_def, canonicalParam_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    canonicalUnitary_mul_transpose_self, Matrix.mul_one]

/-- Diagonalization of the canonical Gram matrix `Zᵀ * Z = Λ`. -/
theorem gramMatrix_canonicalDesign (X : Matrix ι κ ℝ) : gramMatrix (canonicalDesign X) =
    Matrix.diagonal (gramMatrix_posSemidef X).isHermitian.eigenvalues := by
  have hdiag := (gramMatrix_posSemidef X).isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] at hdiag
  rw [gramMatrix_def, canonicalDesign_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᵀ X, ← gramMatrix_def, ← Matrix.mul_assoc]; exact hdiag

/-- Under full column rank, every canonical eigenvalue is strictly positive. -/
theorem canonicalEigenvalues_pos {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (j : κ) :
    0 < (gramMatrix_posSemidef X).isHermitian.eigenvalues j :=
  ((posDef_gramMatrix_iff_injective X).mpr hX).eigenvalues_pos j

end CanonicalForm

/-! ### 4. Moments of LS, Ridge, and Liu-Type Estimators -/

section MomentsTheorems

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

section RSSMoments

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Coordinatewise `L²(P)` membership of `lsEstimate X (y ·)`. -/
theorem memLp_lsEstimate {P : Measure Ω} (X : Matrix ι κ ℝ) {y : Ω → ι → ℝ}
    (h_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) (j : κ) :
    MemLp (fun ω ↦ lsEstimate X (y ω) j) 2 P := by
  simpa only [lsEstimate_apply, Matrix.mulVec_mulVec] using
    memLp_mulVec_coord ((gramMatrix X)⁻¹ * Xᵀ) h_mem j

/-- Mean vector of `lsEstimate` under full column rank:
`meanVec P (fun ω ↦ lsEstimate X (y ω)) = β`. -/
theorem meanVec_lsEstimate {P : Measure Ω} [IsProbabilityMeasure P] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {y : Ω → ι → ℝ} (h_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P)
    {β : κ → ℝ} (h_mean : meanVec P y = X *ᵥ β) :
    meanVec P (fun ω ↦ lsEstimate X (y ω)) = β := by
  have hS := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  rw [show (fun ω ↦ lsEstimate X (y ω)) = fun ω ↦ ((gramMatrix X)⁻¹ * Xᵀ) *ᵥ y ω from
    funext fun ω ↦ funext fun j ↦ by rw [lsEstimate_apply, Matrix.mulVec_mulVec],
    meanVec_mulVec _ (fun i ↦ (h_mem i).integrable one_le_two), h_mean, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, ← gramMatrix_def, Matrix.nonsing_inv_mul _ hS, Matrix.one_mulVec]

/-- Covariance matrix of `lsEstimate` under full column rank and spherical errors:
`covMatrixVec P (fun ω ↦ lsEstimate X (y ω)) = (σ ^ 2) • (gramMatrix X)⁻¹`. -/
theorem covMatrixVec_lsEstimate [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {y : Ω → ι → ℝ}
    (h_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {σ : ℝ}
    (h_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) :
    covMatrixVec P (fun ω ↦ lsEstimate X (y ω)) = (σ ^ 2) • (gramMatrix X)⁻¹ := by
  have hS := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  rw [show (fun ω ↦ lsEstimate X (y ω)) = fun ω ↦ ((gramMatrix X)⁻¹ * Xᵀ) *ᵥ y ω from
    funext fun ω ↦ funext fun j ↦ by rw [lsEstimate_apply, Matrix.mulVec_mulVec],
    covMatrixVec_mulVec _ h_mem, h_cov, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    gramMatrix_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X, ← gramMatrix_def,
    Matrix.mul_nonsing_inv _ hS, Matrix.mul_one]

/-- Mean vector and covariance matrix of `lsEstimate` under full column rank and spherical
errors. -/
theorem moments_ls_rss [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {y : Ω → ι → ℝ}
    (h_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {β : κ → ℝ} (h_mean : meanVec P y = X *ᵥ β)
    {σ : ℝ} (h_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) :
    meanVec P (fun ω ↦ lsEstimate X (y ω)) = β ∧
      covMatrixVec P (fun ω ↦ lsEstimate X (y ω)) = (σ ^ 2) • (gramMatrix X)⁻¹ :=
  ⟨meanVec_lsEstimate hX h_mem h_mean, covMatrixVec_lsEstimate hX h_mem h_cov⟩

/-- Coordinatewise `L²(P)` membership of `ridgeEstimate X (y ·) k`. -/
theorem memLp_ridgeEstimate {P : Measure Ω} (X : Matrix ι κ ℝ) {y : Ω → ι → ℝ}
    (h_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) (k : ℝ) (j : κ) :
    MemLp (fun ω ↦ ridgeEstimate X (y ω) k j) 2 P := by
  simpa only [ridgeEstimate_apply, Matrix.mulVec_mulVec] using
    memLp_mulVec_coord ((gramMatrix X + k • 1)⁻¹ * Xᵀ) h_mem j

/-- Mean vector of `ridgeEstimate` under full column rank and nonnegative `k`. -/
theorem meanVec_ridgeEstimate {P : Measure Ω} [IsProbabilityMeasure P] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {y : Ω → ι → ℝ} (h_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P)
    {β : κ → ℝ} (h_mean : meanVec P y = X *ᵥ β) {k : ℝ} (hk : 0 ≤ k) :
    meanVec P (fun ω ↦ ridgeEstimate X (y ω) k) = ridgeShrinkageMatrix X k *ᵥ β := by
  rw [show (fun ω ↦ ridgeEstimate X (y ω) k) = fun ω ↦ ridgeShrinkageMatrix X k *ᵥ
      lsEstimate X (y ω) from funext fun ω ↦ ridgeEstimate_eq_shrinkage_mulVec hX (y ω) hk,
    meanVec_mulVec _ (fun j ↦ (memLp_lsEstimate X h_mem j).integrable one_le_two),
    meanVec_lsEstimate hX h_mem h_mean]

/-- Covariance matrix of `ridgeEstimate` under full column rank, spherical errors, and
nonnegative `k`. -/
theorem covMatrixVec_ridgeEstimate [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {y : Ω → ι → ℝ}
    (h_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {σ : ℝ}
    (h_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) {k : ℝ} (hk : 0 ≤ k) :
    covMatrixVec P (fun ω ↦ ridgeEstimate X (y ω) k) =
      (σ ^ 2) • (ridgeShrinkageMatrix X k * (gramMatrix X)⁻¹ * (ridgeShrinkageMatrix X k)ᵀ) := by
  rw [show (fun ω ↦ ridgeEstimate X (y ω) k) = fun ω ↦ ridgeShrinkageMatrix X k *ᵥ
      lsEstimate X (y ω) from funext fun ω ↦ ridgeEstimate_eq_shrinkage_mulVec hX (y ω) hk,
    covMatrixVec_mulVec _ (memLp_lsEstimate X h_mem), covMatrixVec_lsEstimate hX h_mem h_cov,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Mean vector and covariance matrix of `ridgeEstimate` under full column rank, spherical errors,
and nonnegative `k`. -/
theorem moments_ridge_rss [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {y : Ω → ι → ℝ}
    (h_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {β : κ → ℝ} (h_mean : meanVec P y = X *ᵥ β)
    {σ : ℝ} (h_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) {k : ℝ} (hk : 0 ≤ k) :
    meanVec P (fun ω ↦ ridgeEstimate X (y ω) k) = ridgeShrinkageMatrix X k *ᵥ β ∧
      covMatrixVec P (fun ω ↦ ridgeEstimate X (y ω) k) = (σ ^ 2) •
        (ridgeShrinkageMatrix X k * (gramMatrix X)⁻¹ * (ridgeShrinkageMatrix X k)ᵀ) :=
  ⟨meanVec_ridgeEstimate hX h_mem h_mean hk, covMatrixVec_ridgeEstimate hX h_mem h_cov hk⟩

/-- Coordinatewise `L²(P)` membership of `liuTypeEstimate X (y ·) k d`. -/
theorem memLp_liuTypeEstimate {P : Measure Ω} (X : Matrix ι κ ℝ) {y : Ω → ι → ℝ}
    (h_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) (k d : ℝ) (j : κ) :
    MemLp (fun ω ↦ liuTypeEstimate X (y ω) k d j) 2 P := by
  set M := (gramMatrix X + k • (1 : Matrix κ κ ℝ))⁻¹
  have heq : (fun ω ↦ liuTypeEstimate X (y ω) k d j) =
      fun ω ↦ ((M * (1 + d • M) * Xᵀ) *ᵥ y ω) j := by
    ext ω; rw [liuTypeEstimate_apply, ridgeEstimate_def]; refine congrFun ?_ j
    rw [← Matrix.mulVec_mulVec (y ω), ← Matrix.mulVec_mulVec (Xᵀ *ᵥ y ω),
      Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rw [heq]; exact memLp_mulVec_coord (M * (1 + d • M) * Xᵀ) h_mem j

/-- Mean vector of `liuTypeEstimate` under full column rank. -/
theorem meanVec_liuTypeEstimate {P : Measure Ω} [IsProbabilityMeasure P] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {y : Ω → ι → ℝ} (h_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P)
    {β : κ → ℝ} (h_mean : meanVec P y = X *ᵥ β) (k d : ℝ) :
    meanVec P (fun ω ↦ liuTypeEstimate X (y ω) k d) = liuTypeShrinkageMatrix X k d *ᵥ β := by
  rw [show (fun ω ↦ liuTypeEstimate X (y ω) k d) = fun ω ↦ liuTypeShrinkageMatrix X k d *ᵥ
      lsEstimate X (y ω) from funext fun ω ↦ liuTypeEstimate_eq_shrinkage_mulVec hX (y ω) k d,
    meanVec_mulVec _ (fun j ↦ (memLp_lsEstimate X h_mem j).integrable one_le_two),
    meanVec_lsEstimate hX h_mem h_mean]

/-- Covariance matrix of `liuTypeEstimate` under full column rank and spherical errors. -/
theorem covMatrixVec_liuTypeEstimate [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {y : Ω → ι → ℝ}
    (h_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {σ : ℝ}
    (h_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) (k d : ℝ) :
    covMatrixVec P (fun ω ↦ liuTypeEstimate X (y ω) k d) = (σ ^ 2) •
      (liuTypeShrinkageMatrix X k d * (gramMatrix X)⁻¹ * (liuTypeShrinkageMatrix X k d)ᵀ) := by
  rw [show (fun ω ↦ liuTypeEstimate X (y ω) k d) = fun ω ↦ liuTypeShrinkageMatrix X k d *ᵥ
      lsEstimate X (y ω) from funext fun ω ↦ liuTypeEstimate_eq_shrinkage_mulVec hX (y ω) k d,
    covMatrixVec_mulVec _ (memLp_lsEstimate X h_mem), covMatrixVec_lsEstimate hX h_mem h_cov,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Mean vector and covariance matrix of `liuTypeEstimate` under full column rank and spherical
errors. -/
theorem moments_liu_rss [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {y : Ω → ι → ℝ}
    (h_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {β : κ → ℝ} (h_mean : meanVec P y = X *ᵥ β)
    {σ : ℝ} (h_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) (k d : ℝ) :
    meanVec P (fun ω ↦ liuTypeEstimate X (y ω) k d) = liuTypeShrinkageMatrix X k d *ᵥ β ∧
      covMatrixVec P (fun ω ↦ liuTypeEstimate X (y ω) k d) = (σ ^ 2) •
        (liuTypeShrinkageMatrix X k d * (gramMatrix X)⁻¹ * (liuTypeShrinkageMatrix X k d)ᵀ) :=
  ⟨meanVec_liuTypeEstimate hX h_mem h_mean k d, covMatrixVec_liuTypeEstimate hX h_mem h_cov k d⟩

end RSSMoments

private lemma memLp_rssResponse [Fintype κ] {n H : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    {sel : (Fin n × Fin H) → Ω → Fin H} {ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ}
    {X_mrs : Matrix (Fin n × Fin H) κ ℝ} {β : κ → ℝ} {y_mrs : Ω → (Fin n × Fin H) → ℝ}
    (h_model : ∀ ω s, y_mrs ω s = (X_mrs *ᵥ β) s + selectedError sel ε_pool ω s)
    (h_sel_meas : ∀ s, Measurable (sel s)) (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P)
    (s : Fin n × Fin H) : MemLp (fun ω ↦ y_mrs ω s) 2 P := by
  rw [show (fun ω ↦ y_mrs ω s) = (fun _ ↦ (X_mrs *ᵥ β) s) + fun ω ↦
      selectedError sel ε_pool ω s from funext fun ω ↦ h_model ω s]
  exact (memLp_const _).add (memLp_selectedError h_sel_meas h_memLp s)

section MRSMoments

section

variable [Fintype κ] [DecidableEq κ] {n H : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {sel : (Fin n × Fin H) → Ω → Fin H} {ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ} {σ : ℝ}
  {X_mrs : Matrix (Fin n × Fin H) κ ℝ} {β : κ → ℝ} {y_mrs : Ω → (Fin n × Fin H) → ℝ}
  (h_model : ∀ ω s, y_mrs ω s = (X_mrs *ᵥ β) s + selectedError sel ε_pool ω s)
  (h_sel_meas : ∀ s, Measurable (sel s))
  (h_indep_sel : (fun ω s ↦ sel s ω) ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
  (h_indep_eps : iIndepFun (fun p : (Fin n × Fin H) × Fin H ↦ ε_pool p.1 p.2) P)
  (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P) (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0)
  (h_var : ∀ s l, Var[ε_pool s l; P] = σ ^ 2)

include h_model h_sel_meas h_indep_sel h_indep_eps h_memLp h_mean h_var

/-- Mean vector and covariance matrix of `lsEstimate` under the MRS/MMR concomitant error model. -/
theorem moments_ls_mrs (hX : Function.Injective X_mrs.mulVec) :
    meanVec P (fun ω ↦ lsEstimate X_mrs (y_mrs ω)) = β ∧
      covMatrixVec P (fun ω ↦ lsEstimate X_mrs (y_mrs ω)) = (σ ^ 2) • (gramMatrix X_mrs)⁻¹ :=
  moments_ls_rss hX (memLp_rssResponse h_model h_sel_meas h_memLp)
    (meanVec_rssResponse_of_selectedError h_model h_sel_meas h_indep_sel h_memLp h_mean)
    (covMatrixVec_rssResponse_of_selectedError h_model h_sel_meas h_indep_sel h_indep_eps
      h_memLp h_mean h_var)

/-- Mean vector and covariance matrix of `ridgeEstimate` under the MRS/MMR concomitant error
model. -/
theorem moments_ridge_mrs (hX : Function.Injective X_mrs.mulVec) {k : ℝ} (hk : 0 ≤ k) :
    meanVec P (fun ω ↦ ridgeEstimate X_mrs (y_mrs ω) k) = ridgeShrinkageMatrix X_mrs k *ᵥ β ∧
      covMatrixVec P (fun ω ↦ ridgeEstimate X_mrs (y_mrs ω) k) = (σ ^ 2) •
        (ridgeShrinkageMatrix X_mrs k * (gramMatrix X_mrs)⁻¹ * (ridgeShrinkageMatrix X_mrs k)ᵀ) :=
  moments_ridge_rss hX (memLp_rssResponse h_model h_sel_meas h_memLp)
    (meanVec_rssResponse_of_selectedError h_model h_sel_meas h_indep_sel h_memLp h_mean)
    (covMatrixVec_rssResponse_of_selectedError h_model h_sel_meas h_indep_sel h_indep_eps
      h_memLp h_mean h_var) hk

/-- Mean vector and covariance matrix of `liuTypeEstimate` under the MRS/MMR concomitant error
model. -/
theorem moments_liu_mrs (hX : Function.Injective X_mrs.mulVec) (k d : ℝ) :
    meanVec P (fun ω ↦ liuTypeEstimate X_mrs (y_mrs ω) k d) =
        liuTypeShrinkageMatrix X_mrs k d *ᵥ β ∧
      covMatrixVec P (fun ω ↦ liuTypeEstimate X_mrs (y_mrs ω) k d) = (σ ^ 2) •
        (liuTypeShrinkageMatrix X_mrs k d * (gramMatrix X_mrs)⁻¹ *
          (liuTypeShrinkageMatrix X_mrs k d)ᵀ) :=
  moments_liu_rss hX (memLp_rssResponse h_model h_sel_meas h_memLp)
    (meanVec_rssResponse_of_selectedError h_model h_sel_meas h_indep_sel h_memLp h_mean)
    (covMatrixVec_rssResponse_of_selectedError h_model h_sel_meas h_indep_sel h_indep_eps
      h_memLp h_mean h_var) k d

end

section

variable [Fintype κ] [DecidableEq κ] {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
  {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → Fin n → Fin H → Fin K → Fin H → ℝ}
  {ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ} {σ : ℝ} {X_mrs : Matrix (Fin n × Fin H) κ ℝ}
  {β : κ → ℝ} {y_mrs : Ω → (Fin n × Fin H) → ℝ}
  (h_model : ∀ ω s, y_mrs ω s = (X_mrs *ᵥ β) s +
    selectedError (fun s ω ↦ mrsConcomitantSelection c η (R ω) s.1 s.2) ε_pool ω s)
  (hR : ∀ j r k l, Measurable (fun ω ↦ R ω j r k l))
  (h_indep_R : R ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
  (h_indep_eps : iIndepFun (fun p : (Fin n × Fin H) × Fin H ↦ ε_pool p.1 p.2) P)
  (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P) (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0)
  (h_var : ∀ s l, Var[ε_pool s l; P] = σ ^ 2)

include h_model hR h_indep_R h_indep_eps h_memLp h_mean h_var

/-- End-to-end mean vector and covariance matrix of `lsEstimate` under concrete DPS MRS
concomitant selection. -/
theorem moments_ls_mrsConcomitant (hX : Function.Injective X_mrs.mulVec) :
    meanVec P (fun ω ↦ lsEstimate X_mrs (y_mrs ω)) = β ∧
      covMatrixVec P (fun ω ↦ lsEstimate X_mrs (y_mrs ω)) = (σ ^ 2) • (gramMatrix X_mrs)⁻¹ :=
  moments_ls_mrs h_model (measurable_mrsConcomitantSelection c η hR)
    (indepFun_mrsConcomitantSelection c η h_indep_R) h_indep_eps h_memLp h_mean h_var hX

/-- End-to-end mean vector and covariance matrix of `ridgeEstimate` under concrete DPS MRS
concomitant selection. -/
theorem moments_ridge_mrsConcomitant (hX : Function.Injective X_mrs.mulVec) {k : ℝ}
    (hk : 0 ≤ k) :
    meanVec P (fun ω ↦ ridgeEstimate X_mrs (y_mrs ω) k) = ridgeShrinkageMatrix X_mrs k *ᵥ β ∧
      covMatrixVec P (fun ω ↦ ridgeEstimate X_mrs (y_mrs ω) k) = (σ ^ 2) •
        (ridgeShrinkageMatrix X_mrs k * (gramMatrix X_mrs)⁻¹ * (ridgeShrinkageMatrix X_mrs k)ᵀ) :=
  moments_ridge_mrs h_model (measurable_mrsConcomitantSelection c η hR)
    (indepFun_mrsConcomitantSelection c η h_indep_R) h_indep_eps h_memLp h_mean h_var hX hk

/-- End-to-end mean vector and covariance matrix of `liuTypeEstimate` under concrete DPS MRS
concomitant selection. -/
theorem moments_liu_mrsConcomitant (hX : Function.Injective X_mrs.mulVec) (k d : ℝ) :
    meanVec P (fun ω ↦ liuTypeEstimate X_mrs (y_mrs ω) k d) =
        liuTypeShrinkageMatrix X_mrs k d *ᵥ β ∧
      covMatrixVec P (fun ω ↦ liuTypeEstimate X_mrs (y_mrs ω) k d) = (σ ^ 2) •
        (liuTypeShrinkageMatrix X_mrs k d * (gramMatrix X_mrs)⁻¹ *
          (liuTypeShrinkageMatrix X_mrs k d)ᵀ) :=
  moments_liu_mrs h_model (measurable_mrsConcomitantSelection c η hR)
    (indepFun_mrsConcomitantSelection c η h_indep_R) h_indep_eps h_memLp h_mean h_var hX k d

end

section

variable [Fintype κ] [DecidableEq κ] {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
  {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → Fin n → Fin H → Fin K → Fin H → ℝ}
  {ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ} {σ : ℝ} {X_mrs : Matrix (Fin n × Fin H) κ ℝ}
  {β : κ → ℝ} {y_mrs : Ω → (Fin n × Fin H) → ℝ}
  (h_model : ∀ ω s, y_mrs ω s = (X_mrs *ᵥ β) s +
    selectedError (fun s ω ↦ mmrConcomitantSelection c η (R ω) s.1 s.2) ε_pool ω s)
  (hR : ∀ j r k l, Measurable (fun ω ↦ R ω j r k l))
  (h_indep_R : R ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
  (h_indep_eps : iIndepFun (fun p : (Fin n × Fin H) × Fin H ↦ ε_pool p.1 p.2) P)
  (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P) (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0)
  (h_var : ∀ s l, Var[ε_pool s l; P] = σ ^ 2)

include h_model hR h_indep_R h_indep_eps h_memLp h_mean h_var

/-- End-to-end mean vector and covariance matrix of `lsEstimate` under concrete DPS MMR
concomitant selection. -/
theorem moments_ls_mmrConcomitant (hX : Function.Injective X_mrs.mulVec) :
    meanVec P (fun ω ↦ lsEstimate X_mrs (y_mrs ω)) = β ∧
      covMatrixVec P (fun ω ↦ lsEstimate X_mrs (y_mrs ω)) = (σ ^ 2) • (gramMatrix X_mrs)⁻¹ :=
  moments_ls_mrs h_model (measurable_mmrConcomitantSelection c η hR)
    (indepFun_mmrConcomitantSelection c η h_indep_R) h_indep_eps h_memLp h_mean h_var hX

/-- End-to-end mean vector and covariance matrix of `ridgeEstimate` under concrete DPS MMR
concomitant selection. -/
theorem moments_ridge_mmrConcomitant (hX : Function.Injective X_mrs.mulVec) {k : ℝ}
    (hk : 0 ≤ k) :
    meanVec P (fun ω ↦ ridgeEstimate X_mrs (y_mrs ω) k) = ridgeShrinkageMatrix X_mrs k *ᵥ β ∧
      covMatrixVec P (fun ω ↦ ridgeEstimate X_mrs (y_mrs ω) k) = (σ ^ 2) •
        (ridgeShrinkageMatrix X_mrs k * (gramMatrix X_mrs)⁻¹ * (ridgeShrinkageMatrix X_mrs k)ᵀ) :=
  moments_ridge_mrs h_model (measurable_mmrConcomitantSelection c η hR)
    (indepFun_mmrConcomitantSelection c η h_indep_R) h_indep_eps h_memLp h_mean h_var hX hk

/-- End-to-end mean vector and covariance matrix of `liuTypeEstimate` under concrete DPS MMR
concomitant selection. -/
theorem moments_liu_mmrConcomitant (hX : Function.Injective X_mrs.mulVec) (k d : ℝ) :
    meanVec P (fun ω ↦ liuTypeEstimate X_mrs (y_mrs ω) k d) =
        liuTypeShrinkageMatrix X_mrs k d *ᵥ β ∧
      covMatrixVec P (fun ω ↦ liuTypeEstimate X_mrs (y_mrs ω) k d) = (σ ^ 2) •
        (liuTypeShrinkageMatrix X_mrs k d * (gramMatrix X_mrs)⁻¹ *
          (liuTypeShrinkageMatrix X_mrs k d)ᵀ) :=
  moments_liu_mrs h_model (measurable_mmrConcomitantSelection c η hR)
    (indepFun_mmrConcomitantSelection c η h_indep_R) h_indep_eps h_memLp h_mean h_var hX k d

end

end MRSMoments

end MomentsTheorems

/-! ### 5. Simulation Collinearity Generator, Metrics, and Joint Non-Vacuity Witness -/

section SimulationAndMetrics

/-- Collinear predictor generator `(1 - κc ^ 2) ^ (1 / 2) * u_ind + κc * u_common`. -/
noncomputable def collinearPredictor {Ω : Type*} (u_ind u_common : Ω → ℝ) (κc : ℝ) (ω : Ω) :
    ℝ := Real.sqrt (1 - κc ^ 2) * u_ind ω + κc * u_common ω

theorem collinearPredictor_def {Ω : Type*} (u_ind u_common : Ω → ℝ) (κc : ℝ) :
    collinearPredictor u_ind u_common κc =
      fun ω ↦ Real.sqrt (1 - κc ^ 2) * u_ind ω + κc * u_common ω := by rfl
@[simp] theorem collinearPredictor_apply {Ω : Type*} (u_ind u_common : Ω → ℝ) (κc : ℝ) (ω : Ω) :
    collinearPredictor u_ind u_common κc ω =
      Real.sqrt (1 - κc ^ 2) * u_ind ω + κc * u_common ω := by rfl

/-- Unit variance of `collinearPredictor` for independent standardized inputs when `|κc| ≤ 1`. -/
theorem variance_collinearPredictor_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {u_ind u_common : Ω → ℝ} (hu : MemLp u_ind 2 P)
    (huc : MemLp u_common 2 P) (hind : u_ind ⟂ᵢ[P] u_common) (hvu : Var[u_ind; P] = 1)
    (hvuc : Var[u_common; P] = 1) {κc : ℝ} (hκ : |κc| ≤ 1) :
    Var[collinearPredictor u_ind u_common κc; P] = 1 := by
  have hnonneg : 0 ≤ 1 - κc ^ 2 := by nlinarith [sq_abs κc, abs_nonneg κc]
  rw [show collinearPredictor u_ind u_common κc = Real.sqrt (1 - κc ^ 2) • u_ind + κc • u_common
      from by ext ω; simp, variance_add (hu.const_smul _) (huc.const_smul _), variance_smul,
    variance_smul, covariance_smul_left, covariance_smul_right, hind.covariance_eq_zero hu huc,
    Real.sq_sqrt hnonneg, hvu, hvuc]; ring

/-- Covariance of two generated collinear predictors equals `κc ^ 2`. -/
theorem cov_collinearPredictor_eq_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {u₁ u₂ u_common : Ω → ℝ} (hu₁ : MemLp u₁ 2 P) (hu₂ : MemLp u₂ 2 P)
    (huc : MemLp u_common 2 P) (h12 : u₁ ⟂ᵢ[P] u₂) (h1c : u₁ ⟂ᵢ[P] u_common)
    (h2c : u₂ ⟂ᵢ[P] u_common) (hvuc : Var[u_common; P] = 1) (κc : ℝ) :
    cov[collinearPredictor u₁ u_common κc, collinearPredictor u₂ u_common κc; P] = κc ^ 2 := by
  set a := Real.sqrt (1 - κc ^ 2)
  have h1 : collinearPredictor u₁ u_common κc = a • u₁ + κc • u_common := by ext ω; simp [a]
  have h2 : collinearPredictor u₂ u_common κc = a • u₂ + κc • u_common := by ext ω; simp [a]
  rw [h1, h2, covariance_add_left (hu₁.const_smul a) (huc.const_smul κc)
      ((hu₂.const_smul a).add (huc.const_smul κc)),
    covariance_add_right (hu₁.const_smul a) (hu₂.const_smul a) (huc.const_smul κc),
    covariance_add_right (huc.const_smul κc) (hu₂.const_smul a) (huc.const_smul κc)]
  simp only [covariance_smul_left, covariance_smul_right]
  rw [h12.covariance_eq_zero hu₁ hu₂, h1c.covariance_eq_zero hu₁ huc,
    h2c.symm.covariance_eq_zero huc hu₂, covariance_self huc.aemeasurable, hvuc]; ring

/-- Pearson correlation of two generated collinear predictors equals `κc ^ 2` when `|κc| ≤ 1`. -/
theorem pearsonCorr_collinearPredictor_eq_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {u₁ u₂ u_common : Ω → ℝ} (hu₁ : MemLp u₁ 2 P) (hu₂ : MemLp u₂ 2 P)
    (huc : MemLp u_common 2 P) (h12 : u₁ ⟂ᵢ[P] u₂) (h1c : u₁ ⟂ᵢ[P] u_common)
    (h2c : u₂ ⟂ᵢ[P] u_common) (hv₁ : Var[u₁; P] = 1) (hv₂ : Var[u₂; P] = 1)
    (hvuc : Var[u_common; P] = 1) {κc : ℝ} (hκ : |κc| ≤ 1) :
    pearsonCorr (collinearPredictor u₁ u_common κc) (collinearPredictor u₂ u_common κc) P =
      κc ^ 2 := by
  rw [pearsonCorr_def, cov_collinearPredictor_eq_sq hu₁ hu₂ huc h12 h1c h2c hvuc κc,
    variance_collinearPredictor_eq_one hu₁ huc h1c hv₁ hvuc hκ,
    variance_collinearPredictor_eq_one hu₂ huc h2c hv₂ hvuc hκ]; norm_num

/-- Covariance of two generated collinear predictors with parameters `φ` and `η` equals
`φ * η`. -/
theorem cov_collinearPredictor_twoParam {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {u₁ u₂ u_common : Ω → ℝ} (hu₁ : MemLp u₁ 2 P) (hu₂ : MemLp u₂ 2 P)
    (huc : MemLp u_common 2 P) (h12 : u₁ ⟂ᵢ[P] u₂) (h1c : u₁ ⟂ᵢ[P] u_common)
    (h2c : u₂ ⟂ᵢ[P] u_common) (hvuc : Var[u_common; P] = 1) (φ η : ℝ) :
    cov[collinearPredictor u₁ u_common φ, collinearPredictor u₂ u_common η; P] = φ * η := by
  set a := Real.sqrt (1 - φ ^ 2)
  set b := Real.sqrt (1 - η ^ 2)
  have h1 : collinearPredictor u₁ u_common φ = a • u₁ + φ • u_common := by ext ω; simp [a]
  have h2 : collinearPredictor u₂ u_common η = b • u₂ + η • u_common := by ext ω; simp [b]
  rw [h1, h2, covariance_add_left (hu₁.const_smul a) (huc.const_smul φ)
      ((hu₂.const_smul b).add (huc.const_smul η)),
    covariance_add_right (hu₁.const_smul a) (hu₂.const_smul b) (huc.const_smul η),
    covariance_add_right (huc.const_smul φ) (hu₂.const_smul b) (huc.const_smul η)]
  simp only [covariance_smul_left, covariance_smul_right]
  rw [h12.covariance_eq_zero hu₁ hu₂, h1c.covariance_eq_zero hu₁ huc,
    h2c.symm.covariance_eq_zero huc hu₂, covariance_self huc.aemeasurable, hvuc]; ring

/-- Pearson correlation of two generated collinear predictors with parameters `φ` and `η` equals
`φ * η` when `|φ| ≤ 1` and `|η| ≤ 1`. -/
theorem pearsonCorr_collinearPredictor_twoParam {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {u₁ u₂ u_common : Ω → ℝ} (hu₁ : MemLp u₁ 2 P) (hu₂ : MemLp u₂ 2 P)
    (huc : MemLp u_common 2 P) (h12 : u₁ ⟂ᵢ[P] u₂) (h1c : u₁ ⟂ᵢ[P] u_common)
    (h2c : u₂ ⟂ᵢ[P] u_common) (hv₁ : Var[u₁; P] = 1) (hv₂ : Var[u₂; P] = 1)
    (hvuc : Var[u_common; P] = 1) {φ η : ℝ} (hφ : |φ| ≤ 1) (hη : |η| ≤ 1) :
    pearsonCorr (collinearPredictor u₁ u_common φ) (collinearPredictor u₂ u_common η) P =
      φ * η := by
  rw [pearsonCorr_def, cov_collinearPredictor_twoParam hu₁ hu₂ huc h12 h1c h2c hvuc φ η,
    variance_collinearPredictor_eq_one hu₁ huc h1c hv₁ hvuc hφ,
    variance_collinearPredictor_eq_one hu₂ huc h2c hv₂ hvuc hη]; norm_num

/-- Sum of squared estimation errors `(βhat - β₀) ⬝ᵥ (βhat - β₀)`. -/
def sseMeasure {κ : Type*} [Fintype κ] (βhat β₀ : κ → ℝ) : ℝ := (βhat - β₀) ⬝ᵥ (βhat - β₀)

theorem sseMeasure_def {κ : Type*} [Fintype κ] (βhat β₀ : κ → ℝ) :
    sseMeasure βhat β₀ = (βhat - β₀) ⬝ᵥ (βhat - β₀) := by rfl

/-- Nonnegativity of `sseMeasure`. -/
theorem sseMeasure_nonneg {κ : Type*} [Fintype κ] (βhat β₀ : κ → ℝ) : 0 ≤ sseMeasure βhat β₀ :=
  by rw [sseMeasure_def, dotProduct]; exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

/-- Empirical Monte Carlo MSE averaged across `ι` replications. -/
noncomputable def empiricalMSE {ι κ : Type*} [Fintype ι] [Fintype κ] (estimates : ι → κ → ℝ)
    (β₀ : κ → ℝ) : ℝ := (∑ l : ι, sseMeasure (estimates l) β₀) / (Fintype.card ι : ℝ)

theorem empiricalMSE_def {ι κ : Type*} [Fintype ι] [Fintype κ] (estimates : ι → κ → ℝ)
    (β₀ : κ → ℝ) : empiricalMSE estimates β₀ =
      (∑ l : ι, (estimates l - β₀) ⬝ᵥ (estimates l - β₀)) / (Fintype.card ι : ℝ) := by rfl

/-- Nonnegativity of `empiricalMSE`. -/
theorem empiricalMSE_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (estimates : ι → κ → ℝ)
    (β₀ : κ → ℝ) : 0 ≤ empiricalMSE estimates β₀ :=
  div_nonneg (Finset.sum_nonneg fun l _ ↦ sseMeasure_nonneg (estimates l) β₀) (Nat.cast_nonneg _)

/-- Relative efficiency `MSE(estimates) / MSE(refEstimates)`. -/
noncomputable def relativeEfficiency {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (estimates : ι₁ → κ → ℝ) (refEstimates : ι₂ → κ → ℝ) (β₀ : κ → ℝ) : ℝ :=
  empiricalMSE estimates β₀ / empiricalMSE refEstimates β₀

theorem relativeEfficiency_def {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (estimates : ι₁ → κ → ℝ) (refEstimates : ι₂ → κ → ℝ) (β₀ : κ → ℝ) :
    relativeEfficiency estimates refEstimates β₀ =
      empiricalMSE estimates β₀ / empiricalMSE refEstimates β₀ := by rfl

/-- Nonnegativity of `relativeEfficiency`. -/
theorem relativeEfficiency_nonneg {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (estimates : ι₁ → κ → ℝ) (refEstimates : ι₂ → κ → ℝ) (β₀ : κ → ℝ) :
    0 ≤ relativeEfficiency estimates refEstimates β₀ :=
  div_nonneg (empiricalMSE_nonneg estimates β₀) (empiricalMSE_nonneg refEstimates β₀)

/-- Criterion `RE < 1 ↔ MSE(estimates) < MSE(refEstimates)` when reference MSE is positive. -/
theorem relativeEfficiency_lt_one_iff {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    {estimates : ι₁ → κ → ℝ} {refEstimates : ι₂ → κ → ℝ} {β₀ : κ → ℝ}
    (href : 0 < empiricalMSE refEstimates β₀) : relativeEfficiency estimates refEstimates β₀ < 1 ↔
      empiricalMSE estimates β₀ < empiricalMSE refEstimates β₀ := by
  rw [relativeEfficiency_def, div_lt_one href]

end SimulationAndMetrics

section NonVacuityWitness

/-- Joint non-vacuity witness on `Fin 3 × Fin 2` and `(Fin 3 → Bool)` under the product
Rademacher probability measure, witnessing full column rank, LS/ridge/Liu moments, and
`pearsonCorr`. -/
theorem exists_linearShrinkage_nonvacuity_witness :
    let P : Measure (Fin 3 → Bool) := Measure.pi fun _ ↦ fairBoolMeasure
    let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1], ![1, 2]]
    let β : Fin 2 → ℝ := ![2, -3]
    let y : (Fin 3 → Bool) → (Fin 3 → ℝ) := fun ω i ↦ (X *ᵥ β) i + rademacherBool (ω i)
    let k : ℝ := 1
    let d : ℝ := 2
    let u : Fin 3 → (Fin 3 → Bool) → ℝ := fun i ω ↦ rademacherBool (ω i)
    let κc : ℝ := 1 / 2
    Function.Injective X.mulVec ∧ 0 < k ∧ meanVec P y = X *ᵥ β ∧
      covMatrixVec P y = ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      meanVec P (fun ω ↦ lsEstimate X (y ω)) = β ∧
      covMatrixVec P (fun ω ↦ lsEstimate X (y ω)) = ((1 : ℝ) ^ 2) • (gramMatrix X)⁻¹ ∧
      meanVec P (fun ω ↦ ridgeEstimate X (y ω) k) = ridgeShrinkageMatrix X k *ᵥ β ∧
      covMatrixVec P (fun ω ↦ ridgeEstimate X (y ω) k) = ((1 : ℝ) ^ 2) •
        (ridgeShrinkageMatrix X k * (gramMatrix X)⁻¹ * (ridgeShrinkageMatrix X k)ᵀ) ∧
      meanVec P (fun ω ↦ liuTypeEstimate X (y ω) k d) = liuTypeShrinkageMatrix X k d *ᵥ β ∧
      covMatrixVec P (fun ω ↦ liuTypeEstimate X (y ω) k d) = ((1 : ℝ) ^ 2) •
        (liuTypeShrinkageMatrix X k d * (gramMatrix X)⁻¹ * (liuTypeShrinkageMatrix X k d)ᵀ) ∧
      ProbabilityTheory.pearsonCorr (collinearPredictor (u 0) (u 2) κc)
        (collinearPredictor (u 1) (u 2) κc) P = κc ^ 2 := by
  intro P X β y k d u κc
  have hX : Function.Injective X.mulVec := by
    intro v w hvw; have h0 := congrFun hvw 0; have h1 := congrFun hvw 1
    simp only [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext j; fin_cases j <;> (dsimp; linarith)
  have hk_pos : (0 : ℝ) < k := by norm_num [k]
  have hmp (i : Fin 3) : MeasurePreserving (fun ω : Fin 3 → Bool ↦ ω i) P fairBoolMeasure :=
    measurePreserving_eval (fun _ ↦ fairBoolMeasure) i
  have hu_mem (i : Fin 3) : MemLp (u i) 2 P :=
    memLp_rademacherBool.comp_measurePreserving (hmp i)
  have hu_mean (i : Fin 3) : ∫ ω, u i ω ∂P = 0 := by
    have h := integral_rademacherBool
    rwa [← (hmp i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable] at h
  have hu_var (i : Fin 3) : Var[u i; P] = 1 := by
    change Var[fun ω ↦ rademacherBool (ω i); P] = 1
    rw [(hmp i).variance_fun_comp Measurable.of_discrete.aemeasurable, variance_rademacherBool]
  have hu_ind : iIndepFun u P :=
    iIndepFun_pi (μ := fun _ : Fin 3 ↦ fairBoolMeasure) fun _ ↦
      Measurable.of_discrete.aemeasurable
  have hy_mem (i : Fin 3) : MemLp (fun ω ↦ y ω i) 2 P := (memLp_const _).add (hu_mem i)
  have hy_mean : meanVec P y = X *ᵥ β := by
    rw [show y = fun ω ↦ X *ᵥ β + fun i ↦ u i ω from rfl,
      meanVec_const_add (fun i ↦ (hu_mem i).integrable one_le_two),
      show meanVec P (fun ω i ↦ u i ω) = 0 from by ext i; simp [hu_mean], add_zero]
  have hy_cov : covMatrixVec P y = ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [show y = fun ω ↦ X *ᵥ β + fun i ↦ u i ω from rfl, covMatrixVec_const_add hu_mem]
    ext i j; rw [covMatrixVec_apply hu_mem i j, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, one_pow, mul_one,
        covariance_self (hu_mem i).aemeasurable, hu_var i]
    · rw [Matrix.one_apply_ne hij, mul_zero]
      exact (hu_ind.indepFun hij).covariance_eq_zero (hu_mem i) (hu_mem j)
  have h1 := moments_ls_rss hX hy_mem hy_mean hy_cov
  have h2 := moments_ridge_rss hX hy_mem hy_mean hy_cov hk_pos.le
  have h3 := moments_liu_rss hX hy_mem hy_mean hy_cov k d
  refine ⟨hX, hk_pos, hy_mean, hy_cov, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, ?_⟩
  exact pearsonCorr_collinearPredictor_eq_sq (hu_mem 0) (hu_mem 1) (hu_mem 2)
    (hu_ind.indepFun (by decide)) (hu_ind.indepFun (by decide)) (hu_ind.indepFun (by decide))
    (hu_var 0) (hu_var 1) (hu_var 2) (by norm_num [κc])

end NonVacuityWitness

/-! ### 6. Section 5.1 Ridge and Liu-Type Tuning Parameter Selectors -/

section TuningParameters

/-- Hoerl–Kennard–Baldwin ridge tuning parameter `k_HKB = p * σ̂² / (β̂_LS ⬝ᵥ β̂_LS)`. -/
noncomputable def hkbRidgeParam {κ : Type*} [Fintype κ] (p : ℕ) (sigmaSq : ℝ) (βLS : κ → ℝ) : ℝ :=
  (p : ℝ) * sigmaSq / (βLS ⬝ᵥ βLS)

theorem hkbRidgeParam_def {κ : Type*} [Fintype κ] (p : ℕ) (sigmaSq : ℝ) (βLS : κ → ℝ) :
    hkbRidgeParam p sigmaSq βLS = (p : ℝ) * sigmaSq / (βLS ⬝ᵥ βLS) := by rfl

/-- Positivity of `hkbRidgeParam` for positive predictor count, positive error variance estimate,
and nonzero least-squares coefficient vector. -/
theorem hkbRidgeParam_pos {κ : Type*} [Fintype κ] {p : ℕ} (hp : 0 < p) {sigmaSq : ℝ}
    (hσ : 0 < sigmaSq) {βLS : κ → ℝ} (hβ : βLS ≠ 0) :
    0 < hkbRidgeParam p sigmaSq βLS := by
  rw [hkbRidgeParam_def]
  refine div_pos (mul_pos (Nat.cast_pos.mpr hp) hσ) ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hβ
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (βLS i))
    ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩

private lemma inv_conj_orthogonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U A : Matrix κ κ ℝ} (hUU : U * Uᵀ = 1) (hUU' : Uᵀ * U = 1) :
    (Uᵀ * A * U)⁻¹ = Uᵀ * A⁻¹ * U := by
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    calc (Uᵀ * A * U) * (Uᵀ * A⁻¹ * U)
        = Uᵀ * (A * (U * Uᵀ)) * A⁻¹ * U := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * ((A * A⁻¹) * U) := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
      _ = 1 := hUU'
  · have hdet : (Uᵀ * A * U).det = 0 := by
      rw [Matrix.det_mul, Matrix.det_mul, isUnit_iff_ne_zero.not_left.mp hA, mul_zero, zero_mul]
    have hnot : ¬ IsUnit (Uᵀ * A * U).det := by rw [hdet]; exact not_isUnit_zero
    rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_non_unit _ hnot, Ring.inverse_non_unit _ hA,
      zero_smul, zero_smul, Matrix.mul_zero, Matrix.zero_mul]

/-- Canonical ridge regression estimator `α̂_R = (Λ + k • 1)⁻¹ *ᵥ (Zᵀ *ᵥ y)`. -/
noncomputable def canonicalRidgeEstimate {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℝ) : κ → ℝ :=
  (Matrix.diagonal (gramMatrix_posSemidef X).isHermitian.eigenvalues + k • 1)⁻¹ *ᵥ
    ((canonicalDesign X)ᵀ *ᵥ y)

theorem canonicalRidgeEstimate_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℝ) : canonicalRidgeEstimate X y k =
      (Matrix.diagonal (gramMatrix_posSemidef X).isHermitian.eigenvalues + k • 1)⁻¹ *ᵥ
        ((canonicalDesign X)ᵀ *ᵥ y) := by rfl

@[simp] theorem canonicalRidgeEstimate_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℝ) (j : κ) :
    canonicalRidgeEstimate X y k j =
      ((Matrix.diagonal (gramMatrix_posSemidef X).isHermitian.eigenvalues + k • 1)⁻¹ *ᵥ
        ((canonicalDesign X)ᵀ *ᵥ y)) j := by rfl

/-- Orthogonal transformation identity `α̂_R = Uᵀ *ᵥ β̂_R` relating the canonical and original ridge
estimators. -/
theorem canonicalRidgeEstimate_eq_transpose_mulVec_ridgeEstimate {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℝ) :
    canonicalRidgeEstimate X y k = (canonicalUnitary X)ᵀ *ᵥ ridgeEstimate X y k := by
  have hΛ : Matrix.diagonal (gramMatrix_posSemidef X).isHermitian.eigenvalues =
      (canonicalUnitary X)ᵀ * gramMatrix X * canonicalUnitary X := by
    rw [← gramMatrix_canonicalDesign X, gramMatrix_def, canonicalDesign_def,
      Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X, ← gramMatrix_def,
      ← Matrix.mul_assoc]
  have hconj : Matrix.diagonal (gramMatrix_posSemidef X).isHermitian.eigenvalues + k • 1 =
      (canonicalUnitary X)ᵀ * (gramMatrix X + k • 1) * canonicalUnitary X := by
    rw [hΛ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      canonicalUnitary_transpose_mul_self X]
  have hZ : (canonicalDesign X)ᵀ *ᵥ y = (canonicalUnitary X)ᵀ *ᵥ (Xᵀ *ᵥ y) := by
    rw [canonicalDesign_def, Matrix.transpose_mul, Matrix.mulVec_mulVec]
  rw [canonicalRidgeEstimate_def, ridgeEstimate_def, hconj,
    inv_conj_orthogonal (canonicalUnitary_mul_transpose_self X)
      (canonicalUnitary_transpose_mul_self X),
    hZ, Matrix.mulVec_mulVec, Matrix.mul_assoc _ (canonicalUnitary X),
    canonicalUnitary_mul_transpose_self, Matrix.mul_one, ← Matrix.mulVec_mulVec]

/-- Liu-type ridge parameter selector `k̂_LT = (λ₁ - 100 λ_p) / 99` (`shrinkage_oct5.tex:774`). -/
noncomputable def liuOptimalK (lam1 lamp : ℝ) : ℝ := (lam1 - 100 * lamp) / 99

theorem liuOptimalK_def (lam1 lamp : ℝ) : liuOptimalK lam1 lamp = (lam1 - 100 * lamp) / 99 := by rfl

/-- Positivity of `liuOptimalK` when `100 * lamp < lam1`. -/
theorem liuOptimalK_pos {lam1 lamp : ℝ} (h : 100 * lamp < lam1) : 0 < liuOptimalK lam1 lamp := by
  rw [liuOptimalK_def]; linarith

/-- Liu-type second tuning parameter selector `d̂_LT` (`shrinkage_oct5.tex:775–777`). -/
noncomputable def liuOptimalD {κ : Type*} [Fintype κ] (eig : κ → ℝ) (k sigmaSqR : ℝ)
    (αR : κ → ℝ) : ℝ :=
  -((∑ j : κ, eig j * (sigmaSqR - k * αR j ^ 2) / (eig j + k) ^ 3) /
    (∑ j : κ, eig j * (eig j * αR j ^ 2 + sigmaSqR) / (eig j + k) ^ 4))

theorem liuOptimalD_def {κ : Type*} [Fintype κ] (eig : κ → ℝ) (k sigmaSqR : ℝ) (αR : κ → ℝ) :
    liuOptimalD eig k sigmaSqR αR =
      -((∑ j : κ, eig j * (sigmaSqR - k * αR j ^ 2) / (eig j + k) ^ 3) /
        (∑ j : κ, eig j * (eig j * αR j ^ 2 + sigmaSqR) / (eig j + k) ^ 4)) := by rfl

/-- Strict positivity of the denominator in `liuOptimalD` when `[Nonempty κ]`, all eigenvalues
`eig j` are positive, `0 < k`, and `0 < sigmaSqR`. -/
theorem liuOptimalD_denom_pos {κ : Type*} [Fintype κ] [Nonempty κ] {eig : κ → ℝ}
    (heig : ∀ j, 0 < eig j) {k : ℝ} (hk : 0 < k) {sigmaSqR : ℝ} (hσ : 0 < sigmaSqR)
    (αR : κ → ℝ) :
    0 < ∑ j : κ, eig j * (eig j * αR j ^ 2 + sigmaSqR) / (eig j + k) ^ 4 := by
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  exact div_pos
    (mul_pos (heig j)
      (add_pos_of_nonneg_of_pos (mul_nonneg (heig j).le (sq_nonneg (αR j))) hσ))
    (pow_pos (add_pos (heig j) hk) 4)

end TuningParameters

end Papers.arxiv_2110_07851

end

