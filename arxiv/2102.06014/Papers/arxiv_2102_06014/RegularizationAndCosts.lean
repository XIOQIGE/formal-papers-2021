module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagi Buchatsky and Eran Treister, "Full
   waveform inversion using extended and simultaneous sources", arXiv:2102.06014 (v2),
   https://arxiv.org/abs/2102.06014. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Regularization Functionals, Adaptive Penalty Updates, and Cost Models for FWI

Formalizes the quadratic smoothing regularizers, adaptive penalty schedule, frequency continuation
window, computational/memory complexity models, and benchmark forward-solve invariants from
Sagi Buchatsky and Eran Treister, *Full waveform inversion using extended and simultaneous sources*
(`arXiv:2102.06014v2`):

1. **Quadratic smoothing regularizers (`eq:highOrderReg`, `eq:standardReg`)**: `quadSmoothReg`,
   `splineReg` (`Δ_h`), `diffusionReg` (`∇_h`), dynamic-anchor vanishing, `ConvexOn` and injective
   `StrictConvexOn`, Fréchet derivative, Euclidean `HasGradientAt`, symmetric positive
   (semi)definite Hessian `2 • (Opᵀ * Op)`, and 1D instantiations (`dirichletLaplacian1D`,
   `(diffBidiagMatrix n)ᵀ`).
2. **Adaptive `β` update rule (`sec:updateBeta`)**: `betaUpdate` preserving positivity and
   `β₂ = 100 * β₁`, plus the default regimes on `(0.3, 0.5, 1.5)`.
3. **Cost and memory models (`eq:costGN`–`eq:memGNES`)**: `costGN`, `memGN`, `costZ1ES`, `memZ1ES`,
   `costGNSS`, `memGNSS` with exact decompositions and ordering comparisons.
4. **Frequency continuation (``) and numerical tables**: `freqWindow`,
   cardinality `min i (ws + 1)`, Marmousi (``) and SEG/EAGE salt
   (``) orderings, and `Fin 2` positive-definite vs. degenerate witnesses.

## Main declarations

- Regularization: `Papers.arxiv_2102_06014.quadSmoothReg`, `Papers.arxiv_2102_06014.splineReg`,
  `Papers.arxiv_2102_06014.diffusionReg`, `Papers.arxiv_2102_06014.quadSmoothRegGrad`,
  `Papers.arxiv_2102_06014.quadSmoothRegHessian`,
  `Papers.arxiv_2102_06014.convexOn_quadSmoothReg`,
  `Papers.arxiv_2102_06014.strictConvexOn_quadSmoothReg`,
  `Papers.arxiv_2102_06014.hasFDerivAt_quadSmoothReg`,
  `Papers.arxiv_2102_06014.hasGradientAt_quadSmoothReg`,
  `Papers.arxiv_2102_06014.posDef_quadSmoothRegHessian`,
  `Papers.arxiv_2102_06014.posDef_splineRegHessian_dirichletLaplacian1D`,
  `Papers.arxiv_2102_06014.diffusionRegHessian_diffBidiag_eq`,
  `Papers.arxiv_2102_06014.posDef_diffusionRegHessian_diffBidiag`.
- Penalty & costs: `Papers.arxiv_2102_06014.betaUpdate`,
  `Papers.arxiv_2102_06014.betaUpdate_ratio_invariant`,
  `Papers.arxiv_2102_06014.betaUpdate_pos`,
  `Papers.arxiv_2102_06014.costGN`, `Papers.arxiv_2102_06014.memGN`,
  `Papers.arxiv_2102_06014.costZ1ES`, `Papers.arxiv_2102_06014.memZ1ES`,
  `Papers.arxiv_2102_06014.costGNSS`, `Papers.arxiv_2102_06014.memGNSS`,
  `Papers.arxiv_2102_06014.costGNSS_le_costGN`,
  `Papers.arxiv_2102_06014.costGNSS_lt_costGN`, `Papers.arxiv_2102_06014.memGNSS_le_memGN`,
  `Papers.arxiv_2102_06014.costZ1ES_le_costGN`,
  `Papers.arxiv_2102_06014.costZ1ES_add_costGNSS_eq`.
- Frequency window & tables: `Papers.arxiv_2102_06014.freqWindow`,
  `Papers.arxiv_2102_06014.card_freqWindow_eq`, `Papers.arxiv_2102_06014.marmousiCost_order`,
  `Papers.arxiv_2102_06014.segSaltCost_order`.

## Source correspondence (`main.tex`)

- `` (194–203): `freqWindow`, `card_freqWindow_eq`, `card_freqWindow_le`.
- `` (372–378): `betaUpdate`, `betaUpdate_ratio_invariant`, `betaUpdate_pos`,
  `betaUpdate_default_lt`, `betaUpdate_default_mem_Icc`, `betaUpdate_default_gt`.
- ``–`` (384–443): `costGN`, `memGN`, `costZ1ES`, `memZ1ES`,
  `costGNSS`, `memGNSS`, `costGNSS_le_costGN`, `memGNSS_le_memGN`, `costZ1ES_le_costGN`.
- ``, `` (456–470): `quadSmoothReg`, `splineReg`,
  `diffusionReg`, `quadSmoothRegGrad`, `quadSmoothRegHessian`,
  `posDef_splineRegHessian_dirichletLaplacian1D`, `diffusionRegHessian_diffBidiag_eq`.
- ``, `` (546–639):
  `marmousiCost_order`, `segSaltCost_order`.

## Formalization notes

- Line 378 prints `$r_1=0.3$, $r_1=0.5$, and $\gamma=1.5$`, duplicating `$r_1$` for `$r_2=0.5$`.
- Equations ``, ``, ``, ``,
  `` omit outer parentheses around the summand after `\sum_{frequencies}`
  even though linear solves and wavefields scale across active frequencies (cf.
  ``, ``, and ``).
- Line 524 writes "more than half" for `1,961` vs. `6,957` (less than half); line 331 omits
  subscript `j` on `\omega`; line 243 drops exponent `2` on `\|A x_i\|_2` in the Frobenius sum.
-/

public section
noncomputable section
namespace Papers.arxiv_2102_06014
open scoped Matrix

/-! ### 1. Quadratic Smoothing Regularizers, Gradients, and Hessians -/

section Regularization
variable {M N : Type*}

/-- General quadratic operator regularizer `‖Op (m - mRef)‖₂²`. -/
def quadSmoothReg [Fintype M] [Fintype N] (Op : Matrix M N ℝ) (m mRef : N → ℝ) : ℝ :=
  ∑ i : M, ((Op *ᵥ (m - mRef)) i) ^ 2
theorem quadSmoothReg_def [Fintype M] [Fintype N] (Op : Matrix M N ℝ) (m mRef : N → ℝ) :
    quadSmoothReg Op m mRef = ∑ i : M, ((Op *ᵥ (m - mRef)) i) ^ 2 := by rfl

/-- Bilinear form `quadSmoothReg Op m mRef = (m - mRef) ⬝ᵥ ((Opᵀ * Op) *ᵥ (m - mRef))`. -/
theorem quadSmoothReg_eq_dotProduct [Fintype M] [Fintype N] (Op : Matrix M N ℝ) (m mRef : N → ℝ) :
    quadSmoothReg Op m mRef = (m - mRef) ⬝ᵥ ((Opᵀ * Op) *ᵥ (m - mRef)) := by
  rw [quadSmoothReg_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, sq]

/-- Dynamic reference anchor property: `quadSmoothReg Op m m = 0`. -/
@[simp, grind =] theorem quadSmoothReg_self [Fintype M] [Fintype N]
    (Op : Matrix M N ℝ) (m : N → ℝ) : quadSmoothReg Op m m = 0 := by simp [quadSmoothReg_def]

/-- `quadSmoothReg` is always nonnegative. -/
theorem quadSmoothReg_nonneg [Fintype M] [Fintype N] (Op : Matrix M N ℝ) (m mRef : N → ℝ) :
    0 ≤ quadSmoothReg Op m mRef := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Strict positivity for `m ≠ mRef` when `Op.mulVec` is injective. -/
theorem quadSmoothReg_pos_of_injective [Fintype M] [Fintype N] {Op : Matrix M N ℝ}
    (hOp : Function.Injective Op.mulVec) {m mRef : N → ℝ} (hm : m ≠ mRef) :
    0 < quadSmoothReg Op m mRef := by
  have hmul : Op *ᵥ (m - mRef) ≠ 0 := fun h ↦
    (sub_ne_zero.mpr hm) (hOp (h.trans (Matrix.mulVec_zero Op).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hmul
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- Characterization `quadSmoothReg Op m mRef = 0 ↔ m = mRef` when `Op.mulVec` is injective. -/
theorem quadSmoothReg_eq_zero_iff_of_injective [Fintype M] [Fintype N] {Op : Matrix M N ℝ}
    (hOp : Function.Injective Op.mulVec) (m mRef : N → ℝ) :
    quadSmoothReg Op m mRef = 0 ↔ m = mRef :=
  ⟨fun h0 ↦ by_contra fun hm ↦ (quadSmoothReg_pos_of_injective hOp hm).ne' h0,
    fun h ↦ by subst h; simp⟩

/-- Exact affine-combination remainder identity whenever `a + b = 1`. -/
theorem quadSmoothReg_convexCombo_eq [Fintype M] [Fintype N]
    (Op : Matrix M N ℝ) (m₁ m₂ mRef : N → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * quadSmoothReg Op m₁ mRef + b * quadSmoothReg Op m₂ mRef -
        quadSmoothReg Op (a • m₁ + b • m₂) mRef = a * b * quadSmoothReg Op m₁ m₂ := by
  have hsub : a • m₁ + b • m₂ - mRef = a • (m₁ - mRef) + b • (m₂ - mRef) := by
    ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination mRef j * hab
  have hmul : Op *ᵥ (a • m₁ + b • m₂ - mRef) =
      a • (Op *ᵥ (m₁ - mRef)) + b • (Op *ᵥ (m₂ - mRef)) := by
    rw [hsub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hdiff : Op *ᵥ (m₁ - m₂) = Op *ᵥ (m₁ - mRef) - Op *ᵥ (m₂ - mRef) := by
    rw [← Matrix.mulVec_sub]; congr 1; ext j; simp only [Pi.sub_apply]; ring
  rw [quadSmoothReg_def, quadSmoothReg_def, quadSmoothReg_def, quadSmoothReg_def, hmul, hdiff]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set u := (Op *ᵥ (m₁ - mRef)) i; set v := (Op *ᵥ (m₂ - mRef)) i
  linear_combination -(a * u ^ 2 + b * v ^ 2) * hab

/-- `quadSmoothReg` is convex on `Set.univ`. -/
theorem convexOn_quadSmoothReg [Fintype M] [Fintype N] (Op : Matrix M N ℝ) (mRef : N → ℝ) :
    ConvexOn ℝ Set.univ (fun m ↦ quadSmoothReg Op m mRef) :=
  ⟨convex_univ, fun m₁ _ m₂ _ a b ha hb hab ↦ by
    have := quadSmoothReg_convexCombo_eq Op m₁ m₂ mRef hab
    have : 0 ≤ a * b * quadSmoothReg Op m₁ m₂ :=
      mul_nonneg (mul_nonneg ha hb) (quadSmoothReg_nonneg Op m₁ m₂)
    simp only [smul_eq_mul]; linarith⟩

/-- When `Op.mulVec` is injective, `quadSmoothReg` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_quadSmoothReg [Fintype M] [Fintype N] {Op : Matrix M N ℝ}
    (hOp : Function.Injective Op.mulVec) (mRef : N → ℝ) :
    StrictConvexOn ℝ Set.univ (fun m ↦ quadSmoothReg Op m mRef) :=
  ⟨convex_univ, fun m₁ _ m₂ _ hm a b ha hb hab ↦ by
    have := quadSmoothReg_convexCombo_eq Op m₁ m₂ mRef hab
    have : 0 < a * b * quadSmoothReg Op m₁ m₂ :=
      mul_pos (mul_pos ha hb) (quadSmoothReg_pos_of_injective hOp hm)
    simp only [smul_eq_mul]; linarith⟩

/-- High-order spline smoothing regularizer `R₁(m) = ‖Δ_h (m - mRef)‖₂²`. -/
def splineReg [Fintype N] (laplacian : Matrix N N ℝ) (m mRef : N → ℝ) : ℝ :=
  quadSmoothReg laplacian m mRef
theorem splineReg_def [Fintype N] (laplacian : Matrix N N ℝ) (m mRef : N → ℝ) :
    splineReg laplacian m mRef = quadSmoothReg laplacian m mRef := by rfl
@[simp, grind =] theorem splineReg_self [Fintype N] (laplacian : Matrix N N ℝ) (m : N → ℝ) :
    splineReg laplacian m m = 0 := quadSmoothReg_self laplacian m
theorem splineReg_nonneg [Fintype N] (laplacian : Matrix N N ℝ) (m mRef : N → ℝ) :
    0 ≤ splineReg laplacian m mRef := quadSmoothReg_nonneg laplacian m mRef
theorem convexOn_splineReg [Fintype N] (laplacian : Matrix N N ℝ) (mRef : N → ℝ) :
    ConvexOn ℝ Set.univ (fun m ↦ splineReg laplacian m mRef) := convexOn_quadSmoothReg _ mRef
theorem strictConvexOn_splineReg [Fintype N] {laplacian : Matrix N N ℝ}
    (hL : Function.Injective laplacian.mulVec) (mRef : N → ℝ) :
    StrictConvexOn ℝ Set.univ (fun m ↦ splineReg laplacian m mRef) :=
  strictConvexOn_quadSmoothReg hL mRef

/-- Standard diffusion regularizer `R₂(m) = ‖∇_h (m - mRef)‖₂²`. -/
def diffusionReg [Fintype M] [Fintype N] (gradOp : Matrix M N ℝ) (m mRef : N → ℝ) : ℝ :=
  quadSmoothReg gradOp m mRef
theorem diffusionReg_def [Fintype M] [Fintype N] (gradOp : Matrix M N ℝ) (m mRef : N → ℝ) :
    diffusionReg gradOp m mRef = quadSmoothReg gradOp m mRef := by rfl
@[simp, grind =] theorem diffusionReg_self [Fintype M] [Fintype N] (gradOp : Matrix M N ℝ)
    (m : N → ℝ) : diffusionReg gradOp m m = 0 := quadSmoothReg_self gradOp m
theorem diffusionReg_nonneg [Fintype M] [Fintype N] (gradOp : Matrix M N ℝ) (m mRef : N → ℝ) :
    0 ≤ diffusionReg gradOp m mRef := quadSmoothReg_nonneg gradOp m mRef
theorem convexOn_diffusionReg [Fintype M] [Fintype N] (gradOp : Matrix M N ℝ) (mRef : N → ℝ) :
    ConvexOn ℝ Set.univ (fun m ↦ diffusionReg gradOp m mRef) := convexOn_quadSmoothReg _ mRef
theorem strictConvexOn_diffusionReg [Fintype M] [Fintype N] {gradOp : Matrix M N ℝ}
    (hG : Function.Injective gradOp.mulVec) (mRef : N → ℝ) :
    StrictConvexOn ℝ Set.univ (fun m ↦ diffusionReg gradOp m mRef) :=
  strictConvexOn_quadSmoothReg hG mRef

/-- Gradient vector `2 • Opᵀ *ᵥ (Op *ᵥ (m - mRef))` of `quadSmoothReg Op · mRef`. -/
def quadSmoothRegGrad [Fintype M] [Fintype N] (Op : Matrix M N ℝ) (m mRef : N → ℝ) : N → ℝ :=
  (2 : ℝ) • (Opᵀ *ᵥ (Op *ᵥ (m - mRef)))
theorem quadSmoothRegGrad_def [Fintype M] [Fintype N] (Op : Matrix M N ℝ) (m mRef : N → ℝ) :
    quadSmoothRegGrad Op m mRef = (2 : ℝ) • (Opᵀ *ᵥ (Op *ᵥ (m - mRef))) := by rfl
@[grind =] theorem quadSmoothRegGrad_apply [Fintype M] [Fintype N] (Op : Matrix M N ℝ)
    (m mRef : N → ℝ) (j : N) :
    quadSmoothRegGrad Op m mRef j = 2 * (Opᵀ *ᵥ (Op *ᵥ (m - mRef))) j := by rfl
@[simp, grind =] theorem quadSmoothRegGrad_self [Fintype M] [Fintype N] (Op : Matrix M N ℝ)
    (m : N → ℝ) : quadSmoothRegGrad Op m m = 0 := by simp [quadSmoothRegGrad_def]

/-- Hessian matrix `2 • (Opᵀ * Op)` of `quadSmoothReg Op · mRef`. -/
def quadSmoothRegHessian [Fintype M] (Op : Matrix M N ℝ) : Matrix N N ℝ := (2 : ℝ) • (Opᵀ * Op)
theorem quadSmoothRegHessian_def [Fintype M] (Op : Matrix M N ℝ) :
    quadSmoothRegHessian Op = (2 : ℝ) • (Opᵀ * Op) := by rfl
@[grind =] theorem quadSmoothRegHessian_apply [Fintype M] (Op : Matrix M N ℝ) (i j : N) :
    quadSmoothRegHessian Op i j = 2 * (Opᵀ * Op) i j := by rfl

/-- The Hessian action on `m - mRef` equals `quadSmoothRegGrad Op m mRef`. -/
theorem quadSmoothRegHessian_mulVec_eq [Fintype M] [Fintype N] (Op : Matrix M N ℝ)
    (m mRef : N → ℝ) : quadSmoothRegHessian Op *ᵥ (m - mRef) = quadSmoothRegGrad Op m mRef := by
  rw [quadSmoothRegHessian_def, quadSmoothRegGrad_def, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- Twice the regularizer equals `(m - mRef) ⬝ᵥ (quadSmoothRegHessian Op *ᵥ (m - mRef))`. -/
theorem two_mul_quadSmoothReg_eq_hessian [Fintype M] [Fintype N] (Op : Matrix M N ℝ)
    (m mRef : N → ℝ) :
    2 * quadSmoothReg Op m mRef = (m - mRef) ⬝ᵥ (quadSmoothRegHessian Op *ᵥ (m - mRef)) := by
  rw [quadSmoothReg_eq_dotProduct, quadSmoothRegHessian_def, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- Exact Fréchet derivative of `m ↦ quadSmoothReg Op m mRef` on `N → ℝ`. -/
theorem hasFDerivAt_quadSmoothReg [Fintype M] [Fintype N] (Op : Matrix M N ℝ) (m mRef : N → ℝ) :
    HasFDerivAt (fun x : N → ℝ ↦ quadSmoothReg Op x mRef)
      ((dotProductBilin ℝ ℝ (quadSmoothRegGrad Op m mRef)).toContinuousLinearMap) m := by
  let rowCLM : M → (N → ℝ) →L[ℝ] ℝ := fun i ↦ (dotProductBilin ℝ ℝ (Op i)).toContinuousLinearMap
  have hterm : ∀ i ∈ (Finset.univ : Finset M),
      HasFDerivAt (fun x : N → ℝ ↦ ((Op *ᵥ (x - mRef)) i) ^ 2)
        (((2 : ℕ) • (rowCLM i m - (Op *ᵥ mRef) i) ^ (2 - 1)) • rowCLM i) m := fun i _ ↦ by
    have haff : (fun x : N → ℝ ↦ ((Op *ᵥ (x - mRef)) i) ^ 2) =
        fun x ↦ (rowCLM i x - (Op *ᵥ mRef) i) ^ 2 := by
      ext x; simp only [Matrix.mulVec_sub, Pi.sub_apply, rowCLM,
        LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply]; rfl
    rw [haff]; exact ((rowCLM i).hasFDerivAt.sub_const ((Op *ᵥ mRef) i)).pow 2
  have hsum := HasFDerivAt.fun_sum hterm
  change HasFDerivAt (fun x ↦ quadSmoothReg Op x mRef) _ m at hsum
  refine hsum.congr_fderiv ?_; ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, (by norm_num : (2 : ℕ) - 1 = 1), pow_one,
    LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply, rowCLM]
  have hsub : ∀ i, Op i ⬝ᵥ m - (Op *ᵥ mRef) i = (Op *ᵥ (m - mRef)) i := fun i ↦ by
    rw [Matrix.mulVec_sub, Pi.sub_apply]; rfl
  simp_rw [hsub]
  rw [quadSmoothRegGrad_def, smul_dotProduct, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, smul_eq_mul]
  change (∑ i : M, 2 * (Op *ᵥ (m - mRef)) i * (Op *ᵥ v) i) = 2 * ((Op *ᵥ (m - mRef)) ⬝ᵥ (Op *ᵥ v))
  simp only [dotProduct, Finset.mul_sum, mul_assoc]

/-- Exact Fréchet derivative of `m ↦ splineReg laplacian m mRef` on `N → ℝ`. -/
theorem hasFDerivAt_splineReg [Fintype N] (laplacian : Matrix N N ℝ) (m mRef : N → ℝ) :
    HasFDerivAt (fun x : N → ℝ ↦ splineReg laplacian x mRef)
      ((dotProductBilin ℝ ℝ (quadSmoothRegGrad laplacian m mRef)).toContinuousLinearMap) m :=
  hasFDerivAt_quadSmoothReg laplacian m mRef

/-- Exact Fréchet derivative of `m ↦ diffusionReg gradOp m mRef` on `N → ℝ`. -/
theorem hasFDerivAt_diffusionReg [Fintype M] [Fintype N] (gradOp : Matrix M N ℝ) (m mRef : N → ℝ) :
    HasFDerivAt (fun x : N → ℝ ↦ diffusionReg gradOp x mRef)
      ((dotProductBilin ℝ ℝ (quadSmoothRegGrad gradOp m mRef)).toContinuousLinearMap) m :=
  hasFDerivAt_quadSmoothReg gradOp m mRef

/-- Exact Euclidean gradient of `x ↦ quadSmoothReg Op x.ofLp mRef` on `EuclideanSpace ℝ N`. -/
theorem hasGradientAt_quadSmoothReg [Fintype M] [Fintype N] (Op : Matrix M N ℝ)
    (m : EuclideanSpace ℝ N) (mRef : N → ℝ) :
    HasGradientAt (fun x : EuclideanSpace ℝ N ↦ quadSmoothReg Op x.ofLp mRef)
      (WithLp.toLp 2 (quadSmoothRegGrad Op m.ofLp mRef)) m := by
  let ofLpCLM : EuclideanSpace ℝ N →L[ℝ] (N → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (N → ℝ)).toLinearMap.toContinuousLinearMap
  have hcomp := (hasFDerivAt_quadSmoothReg Op m.ofLp mRef).comp m ofLpCLM.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]; refine hcomp.congr_fderiv ?_; ext v
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    dotProductBilin_apply_apply, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm]; rfl

/-- Exact `gradient` formula for `x ↦ quadSmoothReg Op x.ofLp mRef` on `EuclideanSpace ℝ N`. -/
theorem gradient_quadSmoothReg [Fintype M] [Fintype N] (Op : Matrix M N ℝ)
    (m : EuclideanSpace ℝ N) (mRef : N → ℝ) :
    gradient (fun x : EuclideanSpace ℝ N ↦ quadSmoothReg Op x.ofLp mRef) m =
      WithLp.toLp 2 (quadSmoothRegGrad Op m.ofLp mRef) :=
  (hasGradientAt_quadSmoothReg Op m mRef).gradient

/-- The Hessian `quadSmoothRegHessian Op` is symmetric for any matrix `Op`. -/
theorem isSymm_quadSmoothRegHessian [Fintype M] (Op : Matrix M N ℝ) :
    (quadSmoothRegHessian Op).IsSymm := by
  rw [quadSmoothRegHessian_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- The Hessian `quadSmoothRegHessian Op` is positive semidefinite for any matrix `Op`. -/
theorem posSemidef_quadSmoothRegHessian [Fintype M] (Op : Matrix M N ℝ) :
    (quadSmoothRegHessian Op).PosSemidef := by
  rw [quadSmoothRegHessian_def]
  have hgram : (Opᵀ * Op).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Op
  exact hgram.smul (by norm_num : (0 : ℝ) ≤ 2)

/-- When `Op.mulVec` is injective, `quadSmoothRegHessian Op` is symmetric positive definite. -/
theorem posDef_quadSmoothRegHessian [Fintype M] [Fintype N] {Op : Matrix M N ℝ}
    (hOp : Function.Injective Op.mulVec) : (quadSmoothRegHessian Op).PosDef := by
  rw [quadSmoothRegHessian_def]
  have hgram : (Opᵀ * Op).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self Op hOp
  exact hgram.smul (by norm_num : (0 : ℝ) < 2)

/-- For `h ≠ 0`, `quadSmoothRegHessian (dirichletLaplacian1D n h)` is symmetric `PosDef`. -/
theorem posDef_splineRegHessian_dirichletLaplacian1D (n : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (quadSmoothRegHessian (Matrix.dirichletLaplacian1D n h)).PosDef :=
  posDef_quadSmoothRegHessian (Matrix.posDef_dirichletLaplacian1D n hh).mulVec_injective

/-- For `h ≠ 0`, `splineReg (dirichletLaplacian1D n h)` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_splineReg_dirichletLaplacian1D (n : ℕ) {h : ℝ} (hh : h ≠ 0)
    (mRef : Fin n → ℝ) :
    StrictConvexOn ℝ Set.univ (fun m ↦ splineReg (Matrix.dirichletLaplacian1D n h) m mRef) :=
  strictConvexOn_splineReg (Matrix.posDef_dirichletLaplacian1D n hh).mulVec_injective mRef

private theorem diffBidiag_transpose_mul_self (n : ℕ) :
    ((Matrix.diffBidiagMatrix n)ᵀ)ᵀ * (Matrix.diffBidiagMatrix n)ᵀ = Matrix.poissonTridiag n := by
  rw [Matrix.transpose_transpose, Matrix.diffBidiagMatrix_mul_transpose]

/-- The diffusion Hessian for `(Matrix.diffBidiagMatrix n)ᵀ` equals `2 • Matrix.poissonTridiag n`.
-/
theorem diffusionRegHessian_diffBidiag_eq (n : ℕ) :
    quadSmoothRegHessian (Matrix.diffBidiagMatrix n)ᵀ = (2 : ℝ) • Matrix.poissonTridiag n := by
  rw [quadSmoothRegHessian_def, diffBidiag_transpose_mul_self]

/-- The diffusion regularization Hessian for `(Matrix.diffBidiagMatrix n)ᵀ` is `PosDef`. -/
theorem posDef_diffusionRegHessian_diffBidiag (n : ℕ) :
    (quadSmoothRegHessian (Matrix.diffBidiagMatrix n)ᵀ).PosDef := by
  rw [diffusionRegHessian_diffBidiag_eq]
  exact (Matrix.posDef_poissonTridiag n).smul (by norm_num : (0 : ℝ) < 2)

/-- The 1D bidiagonal diffusion regularizer equals the discrete Dirichlet energy quadratic form. -/
theorem diffusionReg_diffBidiag_eq (n : ℕ) (m mRef : Fin n → ℝ) :
    diffusionReg (Matrix.diffBidiagMatrix n)ᵀ m mRef =
      (m - mRef) ⬝ᵥ (Matrix.poissonTridiag n *ᵥ (m - mRef)) := by
  rw [diffusionReg_def, quadSmoothReg_eq_dotProduct, diffBidiag_transpose_mul_self]

end Regularization

/-! ### 2. Adaptive Penalty Update Rule (``) -/

section BetaUpdate

/-- Adaptive penalty update rule for `(β₁, β₂)` driven by `ratio = misfit(Z₁ Z₂) / misfit(0)`. -/
def betaUpdate (ratio r₁ r₂ γ β₁ β₂ : ℝ) : ℝ × ℝ :=
  if r₂ < ratio then (β₁ / γ, β₂ / γ) else if ratio < r₁ then (β₁ * γ, β₂ * γ) else (β₁, β₂)
theorem betaUpdate_def (ratio r₁ r₂ γ β₁ β₂ : ℝ) :
    betaUpdate ratio r₁ r₂ γ β₁ β₂ = if r₂ < ratio then (β₁ / γ, β₂ / γ)
      else if ratio < r₁ then (β₁ * γ, β₂ * γ) else (β₁, β₂) := by rfl
theorem betaUpdate_of_gt {ratio r₁ r₂ : ℝ} (hr : r₂ < ratio) (γ β₁ β₂ : ℝ) :
    betaUpdate ratio r₁ r₂ γ β₁ β₂ = (β₁ / γ, β₂ / γ) := by simp [betaUpdate_def, hr]
theorem betaUpdate_of_lt {ratio r₁ r₂ : ℝ} (h₂ : ratio ≤ r₂) (h₁ : ratio < r₁) (γ β₁ β₂ : ℝ) :
    betaUpdate ratio r₁ r₂ γ β₁ β₂ = (β₁ * γ, β₂ * γ) := by
  simp [betaUpdate_def, not_lt.mpr h₂, h₁]
@[simp, grind =] theorem betaUpdate_of_mem_Icc {ratio r₁ r₂ : ℝ} (hr : ratio ∈ Set.Icc r₁ r₂)
    (γ β₁ β₂ : ℝ) : betaUpdate ratio r₁ r₂ γ β₁ β₂ = (β₁, β₂) := by
  simp [betaUpdate_def, not_lt.mpr hr.2, not_lt.mpr hr.1]

/-- `betaUpdate` preserves any linear coupling `β₂ = c * β₁` across all three branches. -/
theorem betaUpdate_scale_invariant (ratio r₁ r₂ γ c β₁ β₂ : ℝ) (hβ : β₂ = c * β₁) :
    (betaUpdate ratio r₁ r₂ γ β₁ β₂).2 = c * (betaUpdate ratio r₁ r₂ γ β₁ β₂).1 := by
  rw [betaUpdate_def]; split_ifs
  · rw [hβ, mul_div_assoc']
  · rw [hβ]; ring
  · exact hβ

/-- `betaUpdate` preserves the fixed paper ratio `β₂ = 100 * β₁` unconditionally for all `γ : ℝ`.
-/
theorem betaUpdate_ratio_invariant (ratio r₁ r₂ γ β₁ β₂ : ℝ) (hβ : β₂ = 100 * β₁) :
    (betaUpdate ratio r₁ r₂ γ β₁ β₂).2 = 100 * (betaUpdate ratio r₁ r₂ γ β₁ β₂).1 :=
  betaUpdate_scale_invariant ratio r₁ r₂ γ 100 β₁ β₂ hβ

/-- `betaUpdate` preserves strict positivity whenever `0 < γ`, `0 < β₁`, and `0 < β₂`. -/
theorem betaUpdate_pos (ratio r₁ r₂ : ℝ) {γ β₁ β₂ : ℝ}
    (hγ : 0 < γ) (h₁ : 0 < β₁) (h₂ : 0 < β₂) :
    0 < (betaUpdate ratio r₁ r₂ γ β₁ β₂).1 ∧ 0 < (betaUpdate ratio r₁ r₂ γ β₁ β₂).2 := by
  rw [betaUpdate_def]; split_ifs
  · exact ⟨div_pos h₁ hγ, div_pos h₂ hγ⟩
  · exact ⟨mul_pos h₁ hγ, mul_pos h₂ hγ⟩
  · exact ⟨h₁, h₂⟩

/-- Paper default lower regime `(r₁, r₂, γ) = (0.3, 0.5, 1.5)` for `ratio < 0.3`. -/
theorem betaUpdate_default_lt {ratio : ℝ} (hr : ratio < (0.3 : ℝ)) (β₁ β₂ : ℝ) :
    betaUpdate ratio 0.3 0.5 1.5 β₁ β₂ = (β₁ * 1.5, β₂ * 1.5) :=
  betaUpdate_of_lt (by linarith) hr 1.5 β₁ β₂
/-- Paper default deadzone regime `(r₁, r₂, γ) = (0.3, 0.5, 1.5)` for `ratio ∈ [0.3, 0.5]`. -/
theorem betaUpdate_default_mem_Icc {ratio : ℝ} (hr : ratio ∈ Set.Icc (0.3 : ℝ) 0.5) (β₁ β₂ : ℝ) :
    betaUpdate ratio 0.3 0.5 1.5 β₁ β₂ = (β₁, β₂) := betaUpdate_of_mem_Icc hr 1.5 β₁ β₂
/-- Paper default upper regime `(r₁, r₂, γ) = (0.3, 0.5, 1.5)` for `0.5 < ratio`. -/
theorem betaUpdate_default_gt {ratio : ℝ} (hr : (0.5 : ℝ) < ratio) (β₁ β₂ : ℝ) :
    betaUpdate ratio 0.3 0.5 1.5 β₁ β₂ = (β₁ / 1.5, β₂ / 1.5) := betaUpdate_of_gt hr 1.5 β₁ β₂

end BetaUpdate

/-! ### 3. Computational Cost and Memory Models (``–``) -/

section CostModels

/-- Computational cost of one Gauss–Newton step across `nf` frequencies and `nS` sources. -/
def costGN (nf cgIter nS : ℕ) (linSetup linSolve : ℝ) : ℝ :=
  (nf : ℝ) * (linSetup + (cgIter : ℝ) * 2 * (nS : ℝ) * linSolve)
theorem costGN_def (nf cgIter nS : ℕ) (linSetup linSolve : ℝ) : costGN nf cgIter nS linSetup
    linSolve = (nf : ℝ) * (linSetup + (cgIter : ℝ) * 2 * (nS : ℝ) * linSolve) := by rfl
@[simp, grind =] theorem costGN_zero_nf (cgIter nS : ℕ) (linSetup linSolve : ℝ) :
    costGN 0 cgIter nS linSetup linSolve = 0 := by simp [costGN_def]

/-- Memory footprint of Gauss–Newton across `nf` frequencies, `nS` sources, and mesh size `meshN`.
-/
def memGN (nf nS meshN : ℕ) (memSetup : ℝ) : ℝ := (nf : ℝ) * (memSetup + (nS : ℝ) * (meshN : ℝ))
theorem memGN_def (nf nS meshN : ℕ) (memSetup : ℝ) :
    memGN nf nS meshN memSetup = (nf : ℝ) * (memSetup + (nS : ℝ) * (meshN : ℝ)) := by rfl
@[simp, grind =] theorem memGN_zero_nf (nS meshN : ℕ) (memSetup : ℝ) :
    memGN 0 nS meshN memSetup = 0 := by simp [memGN_def]

/-- Cost of the `Z₁` IRLS–CG subproblem across `nf` frequencies and rank `nEs` (reusing GN setup).
-/
def costZ1ES (nf irlsIter nEs : ℕ) (linSolve : ℝ) : ℝ :=
  (nf : ℝ) * ((irlsIter : ℝ) * 2 * (nEs : ℝ) * linSolve)
theorem costZ1ES_def (nf irlsIter nEs : ℕ) (linSolve : ℝ) : costZ1ES nf irlsIter nEs linSolve =
    (nf : ℝ) * ((irlsIter : ℝ) * 2 * (nEs : ℝ) * linSolve) := by rfl
@[simp, grind =] theorem costZ1ES_zero_nf (irlsIter nEs : ℕ) (linSolve : ℝ) :
    costZ1ES 0 irlsIter nEs linSolve = 0 := by simp [costZ1ES_def]

/-- Memory footprint of the `Z₁` minimization across `nf` frequencies and rank `nEs`. -/
def memZ1ES (nf nEs meshN : ℕ) (memSetup : ℝ) : ℝ :=
  (nf : ℝ) * (memSetup + (nEs : ℝ) * (meshN : ℝ))
theorem memZ1ES_def (nf nEs meshN : ℕ) (memSetup : ℝ) :
    memZ1ES nf nEs meshN memSetup = (nf : ℝ) * (memSetup + (nEs : ℝ) * (meshN : ℝ)) := by rfl
@[simp, grind =] theorem memZ1ES_zero_nf (nEs meshN : ℕ) (memSetup : ℝ) :
    memZ1ES 0 nEs meshN memSetup = 0 := by simp [memZ1ES_def]

/-- Computational cost of one Gauss–Newton step with `p` simultaneous sources (`GN-SS`). -/
def costGNSS (nf cgIter p : ℕ) (linSetup linSolve : ℝ) : ℝ :=
  (nf : ℝ) * (linSetup + (cgIter : ℝ) * 2 * (p : ℝ) * linSolve)
theorem costGNSS_def (nf cgIter p : ℕ) (linSetup linSolve : ℝ) : costGNSS nf cgIter p linSetup
    linSolve = (nf : ℝ) * (linSetup + (cgIter : ℝ) * 2 * (p : ℝ) * linSolve) := by rfl
@[simp, grind =] theorem costGNSS_zero_nf (cgIter p : ℕ) (linSetup linSolve : ℝ) :
    costGNSS 0 cgIter p linSetup linSolve = 0 := by simp [costGNSS_def]

/-- Memory footprint of Gauss–Newton with `p` simultaneous sources (`GN-SS`). -/
def memGNSS (nf p meshN : ℕ) (memSetup : ℝ) : ℝ := (nf : ℝ) * (memSetup + (p : ℝ) * (meshN : ℝ))
theorem memGNSS_def (nf p meshN : ℕ) (memSetup : ℝ) :
    memGNSS nf p meshN memSetup = (nf : ℝ) * (memSetup + (p : ℝ) * (meshN : ℝ)) := by rfl
@[simp, grind =] theorem memGNSS_zero_nf (p meshN : ℕ) (memSetup : ℝ) :
    memGNSS 0 p meshN memSetup = 0 := by simp [memGNSS_def]

/-- Additive decomposition of `costGN` into setup and solve totals. -/
theorem costGN_eq_add (nf cgIter nS : ℕ) (linSetup linSolve : ℝ) : costGN nf cgIter nS linSetup
    linSolve = (nf : ℝ) * linSetup + (nf : ℝ) * ((cgIter : ℝ) * 2 * (nS : ℝ) * linSolve) := by
  rw [costGN_def, mul_add]

/-- Exact savings difference between standard GN and GN-SS. -/
theorem costGN_sub_costGNSS (nf cgIter nS p : ℕ) (linSetup linSolve : ℝ) :
    costGN nf cgIter nS linSetup linSolve - costGNSS nf cgIter p linSetup linSolve =
      (nf : ℝ) * ((cgIter : ℝ) * 2 * ((nS : ℝ) - (p : ℝ)) * linSolve) := by
  rw [costGN_def, costGNSS_def]; ring

/-- `costGNSS ≤ costGN` whenever `p ≤ nS` and `0 ≤ linSolve`. -/
theorem costGNSS_le_costGN (nf cgIter : ℕ) {nS p : ℕ} (hp : p ≤ nS) (linSetup : ℝ)
    {linSolve : ℝ} (hSolve : 0 ≤ linSolve) :
    costGNSS nf cgIter p linSetup linSolve ≤ costGN nf cgIter nS linSetup linSolve := by
  rw [costGNSS_def, costGN_def]; have : (p : ℝ) ≤ nS := by exact_mod_cast hp
  gcongr

/-- Strict cost reduction `costGNSS < costGN` when `0 < nf`, `p < nS`, `0 < cgIter`, `0 < linSolve`.
-/
theorem costGNSS_lt_costGN {nf cgIter nS p : ℕ} (hnf : 0 < nf) (hp : p < nS) (hcg : 0 < cgIter)
    (linSetup : ℝ) {linSolve : ℝ} (hSolve : 0 < linSolve) :
    costGNSS nf cgIter p linSetup linSolve < costGN nf cgIter nS linSetup linSolve := by
  rw [costGNSS_def, costGN_def]
  have h1 : ((cgIter : ℝ) * 2 * p * linSolve) = cgIter * 2 * linSolve * p := by ring
  have h2 : ((cgIter : ℝ) * 2 * nS * linSolve) = cgIter * 2 * linSolve * nS := by ring
  have : (0 : ℝ) < nf := by exact_mod_cast hnf
  have : (0 : ℝ) < cgIter := by exact_mod_cast hcg
  have : (p : ℝ) < nS := by exact_mod_cast hp
  rw [h1, h2]; gcongr

/-- `memGNSS ≤ memGN` whenever `p ≤ nS`. -/
theorem memGNSS_le_memGN (nf meshN : ℕ) {nS p : ℕ} (hp : p ≤ nS) (memSetup : ℝ) :
    memGNSS nf p meshN memSetup ≤ memGN nf nS meshN memSetup := by
  rw [memGNSS_def, memGN_def]; have : (p : ℝ) ≤ nS := by exact_mod_cast hp
  gcongr

/-- Strict memory reduction `memGNSS < memGN` when `0 < nf`, `p < nS`, and `0 < meshN`. -/
theorem memGNSS_lt_memGN {nf nS p meshN : ℕ} (hnf : 0 < nf) (hp : p < nS) (hN : 0 < meshN)
    (memSetup : ℝ) : memGNSS nf p meshN memSetup < memGN nf nS meshN memSetup := by
  rw [memGNSS_def, memGN_def]
  have : (0 : ℝ) < nf := by exact_mod_cast hnf
  have : (0 : ℝ) < meshN := by exact_mod_cast hN
  have : (p : ℝ) < nS := by exact_mod_cast hp
  gcongr

/-- `costZ1ES ≤ costGN` when `irlsIter = cgIter`, `nEs ≤ nS`, `0 ≤ linSetup`, and `0 ≤ linSolve`.
-/
theorem costZ1ES_le_costGN (nf : ℕ) {irlsIter cgIter nS nEs : ℕ} (hIter : irlsIter = cgIter)
    (hEs : nEs ≤ nS) {linSetup linSolve : ℝ} (hSetup : 0 ≤ linSetup) (hSolve : 0 ≤ linSolve) :
    costZ1ES nf irlsIter nEs linSolve ≤ costGN nf cgIter nS linSetup linSolve := by
  subst hIter; rw [costZ1ES_def, costGN_def]
  have hEsR : (nEs : ℝ) ≤ nS := by exact_mod_cast hEs
  have hmul : (irlsIter : ℝ) * 2 * nEs * linSolve ≤ irlsIter * 2 * nS * linSolve := by gcongr
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg nf)

/-- `memZ1ES ≤ memGN` whenever `nEs ≤ nS`. -/
theorem memZ1ES_le_memGN (nf meshN : ℕ) {nS nEs : ℕ} (hEs : nEs ≤ nS) (memSetup : ℝ) :
    memZ1ES nf nEs meshN memSetup ≤ memGN nf nS meshN memSetup := by
  rw [memZ1ES_def, memGN_def]; have : (nEs : ℝ) ≤ nS := by exact_mod_cast hEs
  gcongr

/-- Combined cost of `Z₁` and `GN-SS` when `p = nEs` (reusing the single linear setup `linSetup`).
-/
theorem costZ1ES_add_costGNSS_eq (nf irlsIter cgIter nEs : ℕ) (linSetup linSolve : ℝ) :
    costZ1ES nf irlsIter nEs linSolve + costGNSS nf cgIter nEs linSetup linSolve =
      (nf : ℝ) * (linSetup + ((irlsIter : ℝ) + cgIter) * 2 * nEs * linSolve) := by
  rw [costZ1ES_def, costGNSS_def]; ring

/-- When `p = nEs` and `irlsIter = cgIter`, `costZ1ES + costGNSS = costGN` for `2 * nEs` sources.
-/
theorem costZ1ES_add_costGNSS_eq_costGN (nf cgIter nEs : ℕ) (linSetup linSolve : ℝ) :
    costZ1ES nf cgIter nEs linSolve + costGNSS nf cgIter nEs linSetup linSolve =
      costGN nf cgIter (2 * nEs) linSetup linSolve := by
  rw [costZ1ES_add_costGNSS_eq, costGN_def, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- When `(irlsIter + cgIter) * nEs ≤ cgIter * nS` and `0 ≤ linSolve`, `costZ1ES + costGNSS`
is bounded above by `costGN`. -/
theorem costZ1ES_add_costGNSS_le_costGN (nf : ℕ) {irlsIter cgIter nS nEs : ℕ}
    (hBound : (irlsIter + cgIter) * nEs ≤ cgIter * nS) (linSetup : ℝ)
    {linSolve : ℝ} (hSolve : 0 ≤ linSolve) :
    costZ1ES nf irlsIter nEs linSolve + costGNSS nf cgIter nEs linSetup linSolve ≤
      costGN nf cgIter nS linSetup linSolve := by
  rw [costZ1ES_add_costGNSS_eq, costGN_def]
  have h1 : (((irlsIter : ℝ) + cgIter) * 2 * nEs * linSolve) =
      2 * linSolve * (((irlsIter : ℝ) + cgIter) * nEs) := by ring
  have h2 : ((cgIter : ℝ) * 2 * nS * linSolve) = 2 * linSolve * ((cgIter : ℝ) * nS) := by ring
  have : ((irlsIter : ℝ) + cgIter) * nEs ≤ cgIter * nS := by exact_mod_cast hBound
  rw [h1, h2]; gcongr

/-- Strict combined cost inequality when `0 < nf`, `0 < linSolve`, and
`(irlsIter + cgIter) * nEs < cgIter * nS`. -/
theorem costZ1ES_add_costGNSS_lt_costGN {nf irlsIter cgIter nS nEs : ℕ} (hnf : 0 < nf)
    (hBound : (irlsIter + cgIter) * nEs < cgIter * nS) (linSetup : ℝ)
    {linSolve : ℝ} (hSolve : 0 < linSolve) :
    costZ1ES nf irlsIter nEs linSolve + costGNSS nf cgIter nEs linSetup linSolve <
      costGN nf cgIter nS linSetup linSolve := by
  rw [costZ1ES_add_costGNSS_eq, costGN_def]
  have h1 : (((irlsIter : ℝ) + cgIter) * 2 * nEs * linSolve) =
      2 * linSolve * (((irlsIter : ℝ) + cgIter) * nEs) := by ring
  have h2 : ((cgIter : ℝ) * 2 * nS * linSolve) = 2 * linSolve * ((cgIter : ℝ) * nS) := by ring
  have : (0 : ℝ) < nf := by exact_mod_cast hnf
  have : ((irlsIter : ℝ) + cgIter) * nEs < cgIter * nS := by exact_mod_cast hBound
  rw [h1, h2]; gcongr

end CostModels

/-! ### 4. Frequency Continuation Window, Benchmark Tables, and `Fin 2` Witnesses -/

section FreqWindow

/-- Active 1-based frequency index window `{max (i - ws) 1, ..., i}` (``). -/
def freqWindow (ws i : ℕ) : Finset ℕ := Finset.Icc (max (i - ws) 1) i
theorem freqWindow_def (ws i : ℕ) : freqWindow ws i = Finset.Icc (max (i - ws) 1) i := by rfl
@[grind =] theorem mem_freqWindow_iff (ws i k : ℕ) :
    k ∈ freqWindow ws i ↔ max (i - ws) 1 ≤ k ∧ k ≤ i := Finset.mem_Icc
@[simp, grind =] theorem freqWindow_zero (ws : ℕ) : freqWindow ws 0 = ∅ := by
  ext k; simp only [mem_freqWindow_iff, Finset.notMem_empty, iff_false, not_and]; omega
/-- Every index in `freqWindow ws i` is at least `1`. -/
theorem one_le_of_mem_freqWindow {ws i k : ℕ} (hk : k ∈ freqWindow ws i) : 1 ≤ k :=
  (le_max_right (i - ws) 1).trans ((mem_freqWindow_iff ws i k).mp hk).1
/-- Every index in `freqWindow ws i` is at most `i`. -/
theorem le_of_mem_freqWindow {ws i k : ℕ} (hk : k ∈ freqWindow ws i) : k ≤ i :=
  ((mem_freqWindow_iff ws i k).mp hk).2
/-- The outer index `i` belongs to `freqWindow ws i` whenever `1 ≤ i`. -/
theorem mem_freqWindow_self {ws i : ℕ} (hi : 1 ≤ i) : i ∈ freqWindow ws i :=
  (mem_freqWindow_iff ws i i).mpr ⟨max_le (Nat.sub_le i ws) hi, le_rfl⟩
/-- `freqWindow ws i` is nonempty whenever `1 ≤ i`. -/
theorem nonempty_freqWindow {ws i : ℕ} (hi : 1 ≤ i) : (freqWindow ws i).Nonempty :=
  ⟨i, mem_freqWindow_self hi⟩
/-- Exact cardinality of `freqWindow ws i`: `(freqWindow ws i).card = min i (ws + 1)`. -/
theorem card_freqWindow_eq (ws i : ℕ) : (freqWindow ws i).card = min i (ws + 1) := by
  rw [freqWindow_def, Nat.card_Icc]; omega
/-- Cardinality bound `(freqWindow ws i).card ≤ ws + 1`. -/
theorem card_freqWindow_le (ws i : ℕ) : (freqWindow ws i).card ≤ ws + 1 := by
  rw [card_freqWindow_eq]; exact min_le_right i (ws + 1)
/-- Enlarging `ws` monotonically enlarges `freqWindow ws i`. -/
theorem freqWindow_window_mono {ws₁ ws₂ : ℕ} (hws : ws₁ ≤ ws₂) (i : ℕ) :
    freqWindow ws₁ i ⊆ freqWindow ws₂ i := fun _ hk ↦
  (mem_freqWindow_iff ws₂ i _).mpr
    ⟨le_trans (max_le_max_right 1 (Nat.sub_le_sub_left hws i))
      ((mem_freqWindow_iff ws₁ i _).mp hk).1, ((mem_freqWindow_iff ws₁ i _).mp hk).2⟩

end FreqWindow

section NumericalTables

/-- Marmousi benchmark table (``): first-sweep forward solves for
Standard FWI. -/
def marmousiCostStandard : ℕ := 164560
/-- Marmousi benchmark table (``): first-sweep forward solves for
FWI + SS. -/
def marmousiCostSS : ℕ := 19360
/-- Marmousi benchmark table (``): first-sweep forward solves for
FWI + ES. -/
def marmousiCostES : ℕ := 230296
/-- Marmousi benchmark table (``): first-sweep forward solves for
FWI + ES + SS. -/
def marmousiCostESSS : ℕ := 48416
/-- Strict forward-solve ordering for Marmousi (``). -/
theorem marmousiCost_order : marmousiCostSS < marmousiCostESSS ∧
    marmousiCostESSS < marmousiCostStandard ∧ marmousiCostStandard < marmousiCostES := by
  dsimp only [marmousiCostSS, marmousiCostESSS, marmousiCostStandard, marmousiCostES]; omega
/-- Source-count proportionality on Marmousi (`n_s = 136`, `p = 16`). -/
theorem marmousiCost_source_ratio : 16 * marmousiCostStandard = 136 * marmousiCostSS := by rfl

/-- SEG/EAGE salt benchmark table (``): first-sweep forward solves for
Standard FWI. -/
def segSaltCostStandard : ℕ := 285600
/-- SEG/EAGE salt benchmark table (``): first-sweep forward solves for
FWI + SS. -/
def segSaltCostSS : ℕ := 38400
/-- SEG/EAGE salt benchmark table (``): first-sweep forward solves for
FWI + ES. -/
def segSaltCostES : ℕ := 418102
/-- SEG/EAGE salt benchmark table (``): first-sweep forward solves for
FWI + ES + SS. -/
def segSaltCostESSS : ℕ := 108640
/-- Strict forward-solve ordering for SEG/EAGE salt (``). -/
theorem segSaltCost_order : segSaltCostSS < segSaltCostESSS ∧
    segSaltCostESSS < segSaltCostStandard ∧ segSaltCostStandard < segSaltCostES := by
  dsimp only [segSaltCostSS, segSaltCostESSS, segSaltCostStandard, segSaltCostES]; omega
/-- Source-count proportionality on SEG/EAGE salt (`n_s = 119`, `p = 16`). -/
theorem segSaltCost_source_ratio : 16 * segSaltCostStandard = 119 * segSaltCostSS := by rfl

end NumericalTables

section Witnesses

/-- Positive `Fin 2` witness: with `Op = 1`, `quadSmoothReg 1 ![3, 1] ![1, 1] = 4`, its Hessian
is `PosDef`, and `quadSmoothReg 1 · ![1, 1]` is strictly convex on `Set.univ`. -/
theorem quadSmoothReg_fin2_witness :
    quadSmoothReg (1 : Matrix (Fin 2) (Fin 2) ℝ) ![3, 1] ![1, 1] = 4 ∧
      (quadSmoothRegHessian (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      StrictConvexOn ℝ Set.univ
        (fun m : Fin 2 → ℝ ↦ quadSmoothReg (1 : Matrix (Fin 2) (Fin 2) ℝ) m ![1, 1]) := by
  have hinj : Function.Injective (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec := fun x y hxy ↦ by
    simpa only [Matrix.one_mulVec] using hxy
  refine ⟨?_, posDef_quadSmoothRegHessian hinj, strictConvexOn_quadSmoothReg hinj ![1, 1]⟩
  rw [quadSmoothReg_def, Matrix.one_mulVec, Fin.sum_univ_two]; norm_num

/-- Concrete `Fin 2` finite-difference `PosDef` witness for `dirichletLaplacian1D` and
`(diffBidiagMatrix 2)ᵀ`. -/
theorem finiteDiff_fin2_posDef_witness :
    (quadSmoothRegHessian (Matrix.dirichletLaplacian1D 2 1)).PosDef ∧
      (quadSmoothRegHessian (Matrix.diffBidiagMatrix 2)ᵀ).PosDef :=
  ⟨posDef_splineRegHessian_dirichletLaplacian1D 2 one_ne_zero,
    posDef_diffusionRegHessian_diffBidiag 2⟩

/-- Negative `Fin 2` witness: `Op = 0` yields `0` away from `mRef`, non-`PosDef` Hessian, and
failure of strict convexity. -/
theorem quadSmoothReg_zero_fin2_counterexample :
    quadSmoothReg (0 : Matrix (Fin 2) (Fin 2) ℝ) ![3, 1] ![1, 1] = 0 ∧
      ¬ (quadSmoothRegHessian (0 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      ¬ StrictConvexOn ℝ Set.univ
        (fun m : Fin 2 → ℝ ↦ quadSmoothReg (0 : Matrix (Fin 2) (Fin 2) ℝ) m ![1, 1]) := by
  refine ⟨by simp [quadSmoothReg_def], fun hpd ↦ ?_, fun hsc ↦ ?_⟩
  · have hdiag : 0 < quadSmoothRegHessian (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := hpd.diag_pos
    simp [quadSmoothRegHessian_apply] at hdiag
  · have hne : (![3, 1] : Fin 2 → ℝ) ≠ ![1, 1] := fun h ↦ by
      have h0 := congr_fun h 0; norm_num at h0
    have hlt := hsc.2 (Set.mem_univ _) (Set.mem_univ _) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp [quadSmoothReg_def] at hlt

/-- Rank-deficient nonzero `Fin 2` witness: `Op₁ = E₀₀` is nonzero, yet annihilates `![0, 1]` and
produces a non-positive-definite Hessian. -/
theorem quadSmoothReg_rankOne_fin2_not_posDef :
    let Op₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    Op₁ ≠ 0 ∧ quadSmoothReg Op₁ ![1, 2] ![1, 0] = 0 ∧ ¬ (quadSmoothRegHessian Op₁).PosDef := by
  intro Op₁
  refine ⟨fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; simp [Op₁] at h0,
    by rw [quadSmoothReg_def, Fin.sum_univ_two]; simp [Op₁, Matrix.mulVec, dotProduct],
    fun hpd ↦ ?_⟩
  have hdiag : 0 < quadSmoothRegHessian Op₁ 1 1 := hpd.diag_pos
  simp [quadSmoothRegHessian_apply, Matrix.mul_apply, Op₁] at hdiag

/-- Concrete Marmousi `betaUpdate` and `freqWindow` witnesses (``). -/
theorem marmousi_betaUpdate_and_freqWindow_witness :
    betaUpdate 0.2 0.3 0.5 1.5 0.1 10 = (0.15, 15) ∧
      betaUpdate 0.4 0.3 0.5 1.5 0.1 10 = (0.1, 10) ∧
      freqWindow 4 4 = Finset.Icc 1 4 ∧ (freqWindow 4 4).card = 4 := by
  refine ⟨by rw [betaUpdate_default_lt (by norm_num)]; norm_num,
    betaUpdate_default_mem_Icc ⟨by norm_num, by norm_num⟩ _ _,
    by simp [freqWindow_def], by rw [card_freqWindow_eq]; norm_num⟩

end Witnesses

end Papers.arxiv_2102_06014
