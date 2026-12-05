module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Joel A. Tropp, Madeleine
   Udell, "Randomized Nyström Preconditioning", arXiv:2110.02820,
   https://arxiv.org/abs/2110.02820, DOI: https://doi.org/10.1137/21m1466244. Original paper
   copyright (c) 2021 Zachary Frangella, Joel A. Tropp, Madeleine Udell, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
public import PaperLib.Probability.RandomMatrix.SquaredChevet
public import PaperLib.Probability.RandomMatrix.WishartInverseTrace
public import PaperLib.Probability.RandomMatrix.WishartSpectralTail
public import Papers.arxiv_2110_02820.Defs
public import Papers.arxiv_2110_02820.Resolvent

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Randomized Nyström Approximation and Nyström Sketch-and-Solve Guarantees

A priori expectation bounds for the randomized Nyström approximation `nystromApprox A Ω` under a
standard Gaussian test matrix `Ω ~ TauCeti.Probability.stdGaussianMatrix n l`, together with
Gaussian pseudoinverse moment bounds, deterministic block Nyström error estimates, and the
regularized-inverse and relative-error guarantees for Nyström sketch-and-solve.

## Main declarations

- **Gaussian pseudoinverse moments**:
  `Papers.arxiv_2110_02820.integrable_pinv_frobenius_sq_stdGaussianMatrix`,
  `Papers.arxiv_2110_02820.integral_pinv_frobenius_sq_stdGaussianMatrix`,
  `Papers.arxiv_2110_02820.sqrt_integral_pinv_frobenius_sq_stdGaussianMatrix`,
  `Papers.arxiv_2110_02820.integrable_pinv_opNorm_sq_stdGaussianMatrix`,
  `Papers.arxiv_2110_02820.integral_pinv_opNorm_sq_stdGaussianMatrix_le`,
  `Papers.arxiv_2110_02820.sqrt_integral_pinv_opNorm_sq_stdGaussianMatrix_le`.
- **Squared Chevet inequality**:
  `Papers.arxiv_2110_02820.squaredChevet`.
- **Deterministic block bound and split expectation corollaries**:
  `Papers.arxiv_2110_02820.opNorm_sub_nystromApprox_le_block`,
  `Papers.arxiv_2110_02820.integrable_opNorm_sub_nystromApprox`,
  `Papers.arxiv_2110_02820.integral_opNorm_mul_mul_pinv_sq_le_frobenius`,
  `Papers.arxiv_2110_02820.integral_opNorm_sub_nystromApprox_le_of_split`,
  `Papers.arxiv_2110_02820.integral_opNorm_sub_nystromApprox_le_hmt`,
  `Papers.arxiv_2110_02820.integral_opNorm_sub_nystromApprox_le_frobenius`.
- **Main randomized Nyström and sketch-and-solve bounds**:
  `Papers.arxiv_2110_02820.nysExpBound_at_p`,
  `Papers.arxiv_2110_02820.nysExpBound`,
  `Papers.arxiv_2110_02820.nysExpCorr`,
  `Papers.arxiv_2110_02820.nysExpBound_effDim_lt_26`,
  `Papers.arxiv_2110_02820.nysInvBnd_expErr`,
  `Papers.arxiv_2110_02820.nysInvBnd_relErr`.

## Source correspondence

- `arxiv_supplement.tex`, `NystromApproximation.tex`,
  `NystromSketchSolve.tex`, `NystromPCG.tex`, and `Appendix.tex` (`arXiv:2110.02820`):
  - ``: `integral_pinv_frobenius_sq_stdGaussianMatrix`,
    `sqrt_integral_pinv_frobenius_sq_stdGaussianMatrix`,
    `integral_pinv_opNorm_sq_stdGaussianMatrix_le`,
    `sqrt_integral_pinv_opNorm_sq_stdGaussianMatrix_le`.
  - ``: `squaredChevet`.
  - `` / ``: `nysExpBound_at_p`, `nysExpBound`.
  - ``: `nysExpCorr`.
  - `` / `` / ``:
    `nysExpBound_effDim_lt_26`, `nysInvBnd_expErr`, `nysInvBnd_relErr`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_02820

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped InnerProductSpace Matrix MatrixOrder

private abbrev SymMat (k : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)

/-! ### 1. Gaussian pseudoinverse moment bounds -/

section GaussInvLemma

private lemma measurable_trace_inv_sym (k : ℕ) :
    Measurable fun W : SymMat k ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace := by
  have h1 : Measurable fun B : SymMat k ↦ (B : Matrix (Fin k) (Fin k) ℝ).trace :=
    Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
  simpa [Function.comp_def, coe_symmetricInv] using h1.comp measurable_symmetricInv

private lemma integrable_trace_inv_wishart {k p : ℕ} (hp : 2 ≤ p) :
    Integrable (fun W : SymMat k ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace)
      (nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let trL : SymMat k →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin k) ℝ ℝ ∘ₗ (SymMat k).subtype).toContinuousLinearMap
  have hi := trL.integrable_comp (integrable_id_inverseWishartMeasure (p := k)
    (n := (k : ℝ) + p) Matrix.PosDef.one (by linarith))
  rw [inverseWishartMeasure_def, inv_one,
    integrable_map_measure trL.continuous.aestronglyMeasurable
      measurable_symmetricInv.aemeasurable] at hi
  exact hi.congr (ae_of_all _ fun W ↦ by simp [trL, coe_symmetricInv])

private lemma wishartMinEigenvalue_pos_of_pos {k : ℕ} (hk : 1 ≤ k)
    {W : SymMat k} (hW : (W : Matrix (Fin k) (Fin k) ℝ).PosDef) :
    0 < wishartMinEigenvalue W := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact wishartMinEigenvalue_pos hW

private lemma cfcSqrt_transpose_real {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq

private lemma opNorm_pinv_sq_eq_inv_minEig {k n : ℕ} (hk : 1 ≤ k)
    {G : Matrix (Fin k) (Fin n) ℝ} (hG : (G * Gᵀ).PosDef) :
    ‖G.pinv.toEuclideanLin.toContinuousLinearMap‖ ^ 2 =
      (wishartMinEigenvalue (gramSym G))⁻¹ := by
  have hgram : G.pinvᵀ * G.pinv = (G * Gᵀ)⁻¹ := (pinv_eq_of_posDef_mul_transpose hG).2.2.2
  let S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (G * Gᵀ)⁻¹
  have hSS : Sᵀ * S = (G * Gᵀ)⁻¹ := by
    rw [cfcSqrt_transpose_real, CFC.sqrt_mul_sqrt_self _ hG.inv.posSemidef.nonneg]
  have hnorm_eq : ‖G.pinv.toEuclideanLin.toContinuousLinearMap‖ ^ 2 =
      ‖S.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    open scoped Matrix.Norms.L2Operator in
    have h1 : ‖G.pinvᴴ * G.pinv‖ = ‖G.pinv‖ * ‖G.pinv‖ :=
      Matrix.l2_opNorm_conjTranspose_mul_self G.pinv
    have h2 : ‖Sᴴ * S‖ = ‖S‖ * ‖S‖ := Matrix.l2_opNorm_conjTranspose_mul_self S
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hgram] at h1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSS] at h2
    change ‖G.pinv‖ ^ 2 = ‖S‖ ^ 2
    rw [sq, sq, ← h1, ← h2]
  have hG' : (gramSym G : Matrix (Fin k) (Fin k) ℝ).PosDef := by
    simpa only [coe_gramSym] using hG
  have hS_op : ‖S.toEuclideanLin.toContinuousLinearMap‖ =
      (Real.sqrt (wishartMinEigenvalue (gramSym G)))⁻¹ := by
    simpa only [S, coe_gramSym] using l2_opNorm_cfcSqrt_inv_eq hk hG'
  have hmin_pos : 0 < wishartMinEigenvalue (gramSym G) :=
    wishartMinEigenvalue_pos_of_pos hk hG'
  rw [hnorm_eq, hS_op, inv_pow, Real.sq_sqrt hmin_pos.le]

private lemma map_gramSym_stdGaussianMatrix_add (k p : ℕ) :
    (stdGaussianMatrix k (k + p)).map (gramSym (k := k) (n := k + p)) =
      nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have hkp : ((k + p : ℕ) : ℝ) = (k : ℝ) + p := by push_cast; ring
  rw [← hkp]
  exact map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (Nat.le_add_right k p)

private lemma integrable_pinv_frobenius_sq_aux {k p : ℕ} (hp : 2 ≤ p) :
    Integrable (fun G : Matrix (Fin k) (Fin (k + p)) ℝ ↦ (G.pinvᵀ * G.pinv).trace)
      (stdGaussianMatrix k (k + p)) := by
  have hint_w := integrable_trace_inv_wishart (k := k) hp
  rw [← map_gramSym_stdGaussianMatrix_add k p] at hint_w
  have hint_g : Integrable (fun G : Matrix (Fin k) (Fin (k + p)) ℝ ↦
      ((gramSym G : Matrix (Fin k) (Fin k) ℝ)⁻¹).trace) (stdGaussianMatrix k (k + p)) :=
    (integrable_map_measure (measurable_trace_inv_sym k).aestronglyMeasurable
      (measurable_gramSym k (k + p)).aemeasurable).mp hint_w
  refine hint_g.congr ?_
  filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p)
    (Nat.le_add_right k p)] with G hG
  rw [coe_gramSym, (pinv_eq_of_posDef_mul_transpose hG).2.2.2]

private lemma integral_pinv_frobenius_sq_aux {k p : ℕ} (hp : 2 ≤ p) :
    ∫ G : Matrix (Fin k) (Fin (k + p)) ℝ, (G.pinvᵀ * G.pinv).trace
        ∂(stdGaussianMatrix k (k + p)) = (k : ℝ) / ((p : ℝ) - 1) := by
  have hae : (fun G : Matrix (Fin k) (Fin (k + p)) ℝ ↦ (G.pinvᵀ * G.pinv).trace) =ᵐ[
      stdGaussianMatrix k (k + p)]
      fun G ↦ ((gramSym G : Matrix (Fin k) (Fin k) ℝ)⁻¹).trace := by
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p)
      (Nat.le_add_right k p)] with G hG
    rw [(pinv_eq_of_posDef_mul_transpose hG).2.2.2, coe_gramSym]
  rw [integral_congr_ae hae,
    ← integral_map (f := fun W : SymMat k ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace)
      (measurable_gramSym k (k + p)).aemeasurable
      (measurable_trace_inv_sym k).aestronglyMeasurable,
    map_gramSym_stdGaussianMatrix_add k p, integral_trace_inv_nonsingularWishartMeasure_one k hp]

private lemma integrable_pinv_opNorm_sq_aux {k p : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) :
    Integrable (fun G : Matrix (Fin k) (Fin (k + p)) ℝ ↦
        ‖G.pinv.toEuclideanLin.toContinuousLinearMap‖ ^ 2)
      (stdGaussianMatrix k (k + p)) := by
  have hint_w := integrable_inv_minEigenvalue_nonsingularWishartMeasure hk hp
  rw [← map_gramSym_stdGaussianMatrix_add k p] at hint_w
  have hint_g : Integrable (fun G : Matrix (Fin k) (Fin (k + p)) ℝ ↦
      (wishartMinEigenvalue (gramSym G))⁻¹) (stdGaussianMatrix k (k + p)) :=
    (integrable_map_measure (measurable_wishartMinEigenvalue k).inv.aestronglyMeasurable
      (measurable_gramSym k (k + p)).aemeasurable).mp hint_w
  refine hint_g.congr ?_
  filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p)
    (Nat.le_add_right k p)] with G hG
  exact (opNorm_pinv_sq_eq_inv_minEig hk hG).symm

private lemma integral_pinv_opNorm_sq_aux {k p : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) :
    ∫ G : Matrix (Fin k) (Fin (k + p)) ℝ,
        ‖G.pinv.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂(stdGaussianMatrix k (k + p)) ≤
      Real.exp 1 ^ 2 * (((k + p : ℕ) : ℝ) / ((p : ℝ) ^ 2 - 1)) := by
  have hkp : ((k + p : ℕ) : ℝ) = (k : ℝ) + p := by push_cast; ring
  have hae : (fun G : Matrix (Fin k) (Fin (k + p)) ℝ ↦
        ‖G.pinv.toEuclideanLin.toContinuousLinearMap‖ ^ 2) =ᵐ[stdGaussianMatrix k (k + p)]
      fun G ↦ (wishartMinEigenvalue (gramSym G))⁻¹ := by
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p)
      (Nat.le_add_right k p)] with G hG
    exact opNorm_pinv_sq_eq_inv_minEig hk hG
  rw [integral_congr_ae hae,
    ← integral_map (f := fun W : SymMat k ↦ (wishartMinEigenvalue W)⁻¹)
      (measurable_gramSym k (k + p)).aemeasurable
      (measurable_wishartMinEigenvalue k).inv.aestronglyMeasurable,
    map_gramSym_stdGaussianMatrix_add k p]
  refine (integral_inv_minEigenvalue_nonsingularWishartMeasure_le_universal hk hp).trans ?_
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hinv_le : ((p : ℝ) ^ 2)⁻¹ ≤ ((p : ℝ) ^ 2 - 1)⁻¹ :=
    inv_anti₀ (by nlinarith) (by linarith)
  calc (17 / 20 : ℝ) * (Real.exp 1 ^ 2 * ((k : ℝ) + p) / (p : ℝ) ^ 2)
      ≤ 1 * (Real.exp 1 ^ 2 * ((k : ℝ) + p) / (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = Real.exp 1 ^ 2 * (((k : ℝ) + p) * ((p : ℝ) ^ 2)⁻¹) := by ring
    _ ≤ Real.exp 1 ^ 2 * (((k : ℝ) + p) * ((p : ℝ) ^ 2 - 1)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (sq_nonneg _)
    _ = Real.exp 1 ^ 2 * (((k + p : ℕ) : ℝ) / ((p : ℝ) ^ 2 - 1)) := by
        rw [hkp, div_eq_mul_inv]

/-- Integrability of the squared Frobenius norm `(G.pinvᵀ * G.pinv).trace` for a standard
Gaussian `(l - p) × l` matrix with `2 ≤ p` and `p + 1 ≤ l`. -/
theorem integrable_pinv_frobenius_sq_stdGaussianMatrix {l p : ℕ} (hp : 2 ≤ p) (hpl : p + 1 ≤ l) :
    Integrable (fun G : Matrix (Fin (l - p)) (Fin l) ℝ ↦ (G.pinvᵀ * G.pinv).trace)
      (TauCeti.Probability.stdGaussianMatrix (l - p) l) := by
  have h : l = (l - p) + p := by omega
  generalize l - p = k at h ⊢; subst h
  exact integrable_pinv_frobenius_sq_aux hp

/-- Exact squared Frobenius moment of the pseudoinverse of a standard Gaussian `(l - p) × l`
matrix (`2 ≤ p`, `p + 1 ≤ l`): `𝔼[‖G†‖_F²] = (l - p) / (p - 1)`. -/
theorem integral_pinv_frobenius_sq_stdGaussianMatrix {l p : ℕ} (hp : 2 ≤ p) (hpl : p + 1 ≤ l) :
    ∫ G : Matrix (Fin (l - p)) (Fin l) ℝ, (G.pinvᵀ * G.pinv).trace
        ∂(TauCeti.Probability.stdGaussianMatrix (l - p) l) =
      ((l - p : ℕ) : ℝ) / ((p : ℝ) - 1) := by
  have h : l = (l - p) + p := by omega
  generalize l - p = k at h ⊢; subst h
  exact integral_pinv_frobenius_sq_aux hp

/-- Root-mean-square Frobenius norm of the pseudoinverse of a standard Gaussian `(l - p) × l`
matrix (`2 ≤ p`, `p + 1 ≤ l`): `(𝔼[‖G†‖_F²])^(1/2) = √((l - p) / (p - 1))`. -/
theorem sqrt_integral_pinv_frobenius_sq_stdGaussianMatrix {l p : ℕ} (hp : 2 ≤ p)
    (hpl : p + 1 ≤ l) :
    Real.sqrt (∫ G : Matrix (Fin (l - p)) (Fin l) ℝ, (G.pinvᵀ * G.pinv).trace
        ∂(TauCeti.Probability.stdGaussianMatrix (l - p) l)) =
      Real.sqrt (((l - p : ℕ) : ℝ) / ((p : ℝ) - 1)) := by
  rw [integral_pinv_frobenius_sq_stdGaussianMatrix hp hpl]

open scoped Matrix.Norms.L2Operator in
/-- Integrability of the squared operator norm `‖G.pinv‖ ^ 2` for a standard Gaussian `(l - p) × l`
matrix with `2 ≤ p` and `p + 1 ≤ l`. -/
theorem integrable_pinv_opNorm_sq_stdGaussianMatrix {l p : ℕ} (hp : 2 ≤ p) (hpl : p + 1 ≤ l) :
    Integrable (fun G : Matrix (Fin (l - p)) (Fin l) ℝ ↦ ‖G.pinv‖ ^ 2)
      (TauCeti.Probability.stdGaussianMatrix (l - p) l) := by
  have h : l = (l - p) + p := by omega
  have hk : 1 ≤ l - p := by omega
  generalize l - p = k at h hk ⊢; subst h
  exact integrable_pinv_opNorm_sq_aux hk hp

open scoped Matrix.Norms.L2Operator in
/-- Squared operator-norm moment bound for the pseudoinverse of a standard Gaussian `(l - p) × l`
matrix (`2 ≤ p`, `p + 1 ≤ l`): `𝔼[‖G†‖²] ≤ e² * l / (p² - 1)`. -/
theorem integral_pinv_opNorm_sq_stdGaussianMatrix_le {l p : ℕ} (hp : 2 ≤ p) (hpl : p + 1 ≤ l) :
    ∫ G : Matrix (Fin (l - p)) (Fin l) ℝ, ‖G.pinv‖ ^ 2
        ∂(TauCeti.Probability.stdGaussianMatrix (l - p) l) ≤
      Real.exp 1 ^ 2 * ((l : ℝ) / ((p : ℝ) ^ 2 - 1)) := by
  have h : l = (l - p) + p := by omega
  have hk : 1 ≤ l - p := by omega
  generalize l - p = k at h hk ⊢; subst h
  exact integral_pinv_opNorm_sq_aux hk hp

open scoped Matrix.Norms.L2Operator in
/-- Root-mean-square operator norm bound for the pseudoinverse of a standard Gaussian `(l - p) × l`
matrix (`2 ≤ p`, `p + 1 ≤ l`): `(𝔼[‖G†‖²])^(1/2) ≤ e * √(l / (p² - 1))`. -/
theorem sqrt_integral_pinv_opNorm_sq_stdGaussianMatrix_le {l p : ℕ} (hp : 2 ≤ p)
    (hpl : p + 1 ≤ l) :
    Real.sqrt (∫ G : Matrix (Fin (l - p)) (Fin l) ℝ, ‖G.pinv‖ ^ 2
        ∂(TauCeti.Probability.stdGaussianMatrix (l - p) l)) ≤
      Real.exp 1 * Real.sqrt ((l : ℝ) / ((p : ℝ) ^ 2 - 1)) := by
  have h := Real.sqrt_le_sqrt (integral_pinv_opNorm_sq_stdGaussianMatrix_le hp hpl)
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos 1).le] at h

end GaussInvLemma

/-! ### 2. Deterministic block Nyström error bound and split expectation corollaries -/

section BlockNystrom

private lemma cfcSqrt_orthogonal_mul_diagonal {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (V * Matrix.diagonal d * Vᵀ) =
      V * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ := by
  have hpsd : (V * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ Real.sqrt_nonneg _).mul_mul_conjTranspose_same
      V
  refine CFC.sqrt_unique ?_ hpsd.nonneg
  calc (V * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ) *
        (V * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ)
      = V * (Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * (Vᵀ * V) *
          Matrix.diagonal (fun i ↦ Real.sqrt (d i))) * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun i ↦ Real.sqrt (d i) * Real.sqrt (d i)) * Vᵀ := by
        rw [hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    _ = V * Matrix.diagonal d * Vᵀ := by
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp [Real.mul_self_sqrt (hd i)]
        · simp [hij]

private lemma exists_orthogonal_diagonal_nthEig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ∃ V : Matrix (Fin n) (Fin n) ℝ,
      Vᵀ * V = 1 ∧
      A = V * Matrix.diagonal (fun i : Fin n ↦ nthEig hA i.1) * Vᵀ := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let c : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let σ : Fin n ≃ Fin n := c.trans e
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℝ := U.submatrix id σ
  have hUtU : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hVtV : Vᵀ * V = 1 := by
    ext i j
    simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    have hUij := congrFun (congrFun hUtU (σ i)) (σ j)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, σ.apply_eq_iff_eq]
      using hUij
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hA.spectral_theorem
  refine ⟨V, hVtV, hspec.trans ?_⟩
  ext r s
  simp only [V, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  refine (Equiv.sum_comp σ fun j ↦ U r j * hA.eigenvalues j * U s j).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heig : hA.eigenvalues (σ j) = nthEig hA j.1 := by
    rw [nthEig_of_lt _ j.isLt]
    exact hA.eigenvalues_apply_equivOfCardEq (c j)
  rw [heig]

private lemma sum_fin_split {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      ∑ i : Fin k, f (Fin.castLE hk i) +
        ∑ j : Fin (n - k), f ⟨k + j.1, by omega⟩ := by
  let g : ℕ → ℝ := fun i ↦ if hi : i < n then f ⟨i, hi⟩ else 0
  have h1 : ∑ i : Fin n, f i = ∑ i ∈ Finset.range n, g i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g, i.isLt]
  have h2 : ∑ i : Fin k, f (Fin.castLE hk i) = ∑ i ∈ Finset.range k, g i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g, show i.1 < n by omega]; rfl
  have h3 : ∑ j : Fin (n - k), f ⟨k + j.1, by omega⟩ =
      ∑ j ∈ Finset.range (n - k), g (k + j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ g (k + j))]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [g, show k + j.1 < n by omega]
  rw [h1, h2, h3, ← Finset.sum_range_add, Nat.add_sub_of_le hk]

private lemma dotProduct_mulVec_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    dotProduct (M *ᵥ v) (M *ᵥ v) = dotProduct v ((Mᵀ * M) *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]

private lemma opNorm_diag_sqrt_tail_eq_add {k r : ℕ}
    {A : Matrix (Fin (k + r)) (Fin (k + r)) ℝ} (hA : A.PosSemidef) :
    let S2 : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun i : Fin r ↦ Real.sqrt (nthEig hA.isHermitian (k + i.1)))
    ‖S2.toEuclideanLin.toContinuousLinearMap‖ = Real.sqrt (nthEig hA.isHermitian k) := by
  intro S2
  open scoped Matrix.Norms.L2Operator in
  change ‖S2‖ = Real.sqrt (nthEig hA.isHermitian k)
  rw [Matrix.l2_opNorm_diagonal]
  by_cases hr : 0 < r
  · refine le_antisymm ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (nthEig_antitone hA (Nat.le_add_right k i.1))
    · have h0 := norm_le_pi_norm
        (fun i : Fin r ↦ Real.sqrt (nthEig hA.isHermitian (k + i.1))) ⟨0, hr⟩
      simpa [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using h0
  · have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
    subst hr0
    rw [nthEig_of_ge _ (by omega), Real.sqrt_zero]
    have hzero : (fun i : Fin 0 ↦ Real.sqrt (nthEig hA.isHermitian (k + i.1))) = 0 :=
      funext fun i ↦ Fin.elim0 i
    rw [hzero, norm_zero]

private lemma trace_diag_sqrt_tail_sq_add {k r : ℕ}
    {A : Matrix (Fin (k + r)) (Fin (k + r)) ℝ} (hA : A.PosSemidef) :
    let S2 : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun i : Fin r ↦ Real.sqrt (nthEig hA.isHermitian (k + i.1)))
    (S2ᵀ * S2).trace = ∑ j ∈ Finset.Ico k (k + r), nthEig hA.isHermitian j := by
  intro S2
  have htr : (S2ᵀ * S2).trace = ∑ i : Fin r, nthEig hA.isHermitian (k + i.1) := by
    simp only [S2, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ Real.mul_self_sqrt (nthEig_nonneg hA _)
  rw [htr, Fin.sum_univ_eq_sum_range (fun m ↦ nthEig hA.isHermitian (k + m)),
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

open scoped Matrix.Norms.L2Operator in
/-- **Deterministic block Nyström spectral-norm error bound**: in an ordered eigenbasis
`A = V * diag(λ) * Vᵀ` (`Vᵀ * V = 1`), splitting `Vᵀ * Ω` into its top `k` rows `Ω₁` and bottom
`n - k` rows `Ω₂`, if `Ω₁ * Ω₁ᵀ` is positive definite then
`‖A - nystromApprox A Ω‖ ≤ λ_{k+1} + ‖Σ₂^(1/2) * Ω₂ * Ω₁†‖²` (in 0-based `nthEig` notation). -/
theorem opNorm_sub_nystromApprox_le_block {n l k : ℕ} (hk : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {V : Matrix (Fin n) (Fin n) ℝ} (hVtV : Vᵀ * V = 1)
    (hAdiag : A = V * Matrix.diagonal (fun i : Fin n ↦ nthEig hA.isHermitian i.1) * Vᵀ)
    (Ω : Matrix (Fin n) (Fin l) ℝ)
    (hΩ1 : ((Vᵀ * Ω).submatrix (Fin.castLE hk) id *
      ((Vᵀ * Ω).submatrix (Fin.castLE hk) id)ᵀ).PosDef) :
    let Ω1 : Matrix (Fin k) (Fin l) ℝ := (Vᵀ * Ω).submatrix (Fin.castLE hk) id
    let Ω2 : Matrix (Fin (n - k)) (Fin l) ℝ :=
      (Vᵀ * Ω).submatrix (fun i : Fin (n - k) ↦ ⟨k + i.1, by omega⟩) id
    let S2 : Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
      Matrix.diagonal (fun i : Fin (n - k) ↦ Real.sqrt (nthEig hA.isHermitian (k + i.1)))
    ‖A - nystromApprox A Ω‖ ≤
      nthEig hA.isHermitian k + ‖S2 * Ω2 * Ω1.pinv‖ ^ 2 := by
  intro Ω1 Ω2 S2
  by_cases hn : n = 0
  · subst hn
    have hz : A - nystromApprox A Ω = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero]
    exact add_nonneg (nthEig_nonneg hA k) (sq_nonneg _)
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hE_psd : (A - nystromApprox A Ω).PosSemidef := posSemidef_sub_nystromApprox hA Ω
  change ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ ≤ _
  rw [← hE_psd.maxEigenvalue_eq_l2_opNorm]
  refine hE_psd.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
  have hVVt : V * Vᵀ = 1 := _root_.mul_eq_one_comm.mp hVtV
  set s : Fin n → ℝ := fun i ↦ Real.sqrt (nthEig hA.isHermitian i.1)
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A
  have hS_eq : S = V * Matrix.diagonal s * Vᵀ := by
    dsimp [S]; rw [hAdiag]
    exact cfcSqrt_orthogonal_mul_diagonal hVtV fun i ↦ nthEig_nonneg hA i.1
  have hS_symm : Sᵀ = S := cfcSqrt_transpose_real A
  set P : Matrix (Fin n) (Fin n) ℝ := (S * Ω).complRangeProjector
  have hdiff : A - nystromApprox A Ω = S * P * S := by
    rw [nystromApprox_eq_sqrt_rangeProjector_sqrt hA Ω]
    dsimp [S, P]
    rw [Matrix.complRangeProjector_eq_one_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      CFC.sqrt_mul_sqrt_self A hA.nonneg]
  let u : Fin n → ℝ := Vᵀ *ᵥ x
  let u1 : Fin k → ℝ := fun i ↦ u (Fin.castLE hk i)
  let u2 : Fin (n - k) → ℝ := fun i ↦ u ⟨k + i.1, by omega⟩
  let y : Fin l → ℝ := Ω1.pinv *ᵥ u1
  let w : Fin n → ℝ := S *ᵥ x - (S * Ω) *ᵥ y
  have hPw : P *ᵥ w = P *ᵥ (S *ᵥ x) := by
    dsimp [w]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec y P (S * Ω),
      Matrix.complRangeProjector_mul_eq_zero, Matrix.zero_mulVec, sub_zero]
  have hquad_le : dotProduct x ((A - nystromApprox A Ω) *ᵥ x) ≤ dotProduct w w := by
    have hq1 : dotProduct x ((A - nystromApprox A Ω) *ᵥ x) = dotProduct w (P *ᵥ w) := by
      calc dotProduct x ((A - nystromApprox A Ω) *ᵥ x)
          = dotProduct x (((P * S)ᵀ * (P * S)) *ᵥ x) := by
              rw [hdiff, Matrix.transpose_mul, hS_symm, Matrix.transpose_complRangeProjector,
                Matrix.mul_assoc S P (P * S), ← Matrix.mul_assoc P P S,
                Matrix.complRangeProjector_mul_self, Matrix.mul_assoc]
        _ = dotProduct ((P * S) *ᵥ x) ((P * S) *ᵥ x) := (dotProduct_mulVec_self (P * S) x).symm
        _ = dotProduct (P *ᵥ w) (P *ᵥ w) := by rw [← Matrix.mulVec_mulVec, hPw]
        _ = dotProduct w ((Pᵀ * P) *ᵥ w) := dotProduct_mulVec_self P w
        _ = dotProduct w (P *ᵥ w) := by
              rw [Matrix.transpose_complRangeProjector, Matrix.complRangeProjector_mul_self]
    have hle1 : dotProduct w (P *ᵥ w) ≤ dotProduct w w := by
      have hpos := (Matrix.posSemidef_rangeProjector (S * Ω)).dotProduct_mulVec_nonneg w
      have h1P : (S * Ω).rangeProjector = 1 - P := by
        dsimp [P]; rw [Matrix.complRangeProjector_eq_one_sub, sub_sub_cancel]
      rw [star_trivial, h1P, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        sub_nonneg] at hpos
      exact hpos
    exact hq1.le.trans hle1
  have hw_eq : w = V *ᵥ (Matrix.diagonal s *ᵥ (u - (Vᵀ * Ω) *ᵥ y)) := by
    dsimp [w, u]
    rw [hS_eq, Matrix.mulVec_sub]
    have h1 : (V * Matrix.diagonal s * Vᵀ) *ᵥ x = V *ᵥ (Matrix.diagonal s *ᵥ (Vᵀ *ᵥ x)) := by
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have h2 : ((V * Matrix.diagonal s * Vᵀ) * Ω) *ᵥ y =
        V *ᵥ (Matrix.diagonal s *ᵥ ((Vᵀ * Ω) *ᵥ y)) := by
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [h1, h2, ← Matrix.mulVec_sub]
  have hww_eq : dotProduct w w =
      dotProduct (Matrix.diagonal s *ᵥ (u - (Vᵀ * Ω) *ᵥ y))
        (Matrix.diagonal s *ᵥ (u - (Vᵀ * Ω) *ᵥ y)) := by
    rw [hw_eq, dotProduct_mulVec_self V, hVtV, Matrix.one_mulVec]
  have hΩ1_right : Ω1 * Ω1.pinv = 1 := (pinv_eq_of_posDef_mul_transpose hΩ1).2.2.1
  have htop : ∀ i : Fin k,
      (Matrix.diagonal s *ᵥ (u - (Vᵀ * Ω) *ᵥ y)) (Fin.castLE hk i) = 0 := fun i ↦ by
    simp only [Matrix.mulVec_diagonal, Pi.sub_apply]
    have h1 : ((Vᵀ * Ω) *ᵥ y) (Fin.castLE hk i) = (Ω1 *ᵥ y) i := by
      simp [Ω1, Matrix.mulVec, dotProduct]
    have h2 : Ω1 *ᵥ y = u1 := by
      dsimp [y]; rw [Matrix.mulVec_mulVec, hΩ1_right, Matrix.one_mulVec]
    rw [h1, h2]; simp [u1]
  have hbot : ∀ j : Fin (n - k),
      (Matrix.diagonal s *ᵥ (u - (Vᵀ * Ω) *ᵥ y)) ⟨k + j.1, by omega⟩ =
        (S2 *ᵥ u2 - (S2 * Ω2 * Ω1.pinv) *ᵥ u1) j := fun j ↦ by
    have h1 : ((Vᵀ * Ω) *ᵥ y) ⟨k + j.1, by omega⟩ = (Ω2 *ᵥ y) j := by
      simp [Ω2, Matrix.mulVec, dotProduct]
    have hS2j : s ⟨k + j.1, by omega⟩ = Real.sqrt (nthEig hA.isHermitian (k + j.1)) := rfl
    have h2 : ((S2 * Ω2 * Ω1.pinv) *ᵥ u1) j = s ⟨k + j.1, by omega⟩ * (Ω2 *ᵥ y) j := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [S2, Matrix.mulVec_diagonal, y, hS2j]
    have h3 : (S2 *ᵥ u2) j = s ⟨k + j.1, by omega⟩ * u ⟨k + j.1, by omega⟩ := by
      simp only [S2, Matrix.mulVec_diagonal, u2, hS2j]
    simp only [Matrix.mulVec_diagonal, Pi.sub_apply, h1, mul_sub, h2, h3]
  let z : Fin (n - k) → ℝ := S2 *ᵥ u2 - (S2 * Ω2 * Ω1.pinv) *ᵥ u1
  have hww_bot : dotProduct w w = ∑ j : Fin (n - k), (z j) ^ 2 := by
    rw [hww_eq]; simp only [dotProduct, ← sq]
    rw [sum_fin_split hk]
    have h0 : ∑ i : Fin k,
        ((Matrix.diagonal s *ᵥ (u - (Vᵀ * Ω) *ᵥ y)) (Fin.castLE hk i)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [htop i, zero_pow two_ne_zero]
    rw [h0, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hbot j]
  let v1 : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 u1
  let v2 : EuclideanSpace ℝ (Fin (n - k)) := WithLp.toLp 2 u2
  have hv_sum : ‖v1‖ ^ 2 + ‖v2‖ ^ 2 = dotProduct x x := by
    have huu : dotProduct u u = dotProduct x x := by
      dsimp [u]
      rw [dotProduct_mulVec_self Vᵀ, Matrix.transpose_transpose, hVVt, Matrix.one_mulVec]
    rw [← huu, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, ← sq, v1, v2, u1, u2]
    exact (sum_fin_split hk (fun i ↦ (u i) ^ 2)).symm
  have hz_norm : ∑ j : Fin (n - k), (z j) ^ 2 =
      ‖S2.toEuclideanLin v2 - (S2 * Ω2 * Ω1.pinv).toEuclideanLin v1‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [z, v1, v2, Matrix.toLpLin_apply, Matrix.mul_assoc]
  have hnorm_le : ‖S2.toEuclideanLin v2 - (S2 * Ω2 * Ω1.pinv).toEuclideanLin v1‖ ≤
      ‖S2‖ * ‖v2‖ + ‖S2 * Ω2 * Ω1.pinv‖ * ‖v1‖ := by
    calc ‖S2.toEuclideanLin v2 - (S2 * Ω2 * Ω1.pinv).toEuclideanLin v1‖
        ≤ ‖S2.toEuclideanLin v2‖ + ‖(S2 * Ω2 * Ω1.pinv).toEuclideanLin v1‖ := norm_sub_le _ _
      _ ≤ ‖S2‖ * ‖v2‖ + ‖S2 * Ω2 * Ω1.pinv‖ * ‖v1‖ :=
          add_le_add (S2.toEuclideanLin.toContinuousLinearMap.le_opNorm v2)
            ((S2 * Ω2 * Ω1.pinv).toEuclideanLin.toContinuousLinearMap.le_opNorm v1)
  have hS2_sq : ‖S2‖ ^ 2 ≤ nthEig hA.isHermitian k := by
    have h1 : ‖S2‖ ≤ Real.sqrt (nthEig hA.isHermitian k) := by
      rw [Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (nthEig_antitone hA (Nat.le_add_right k i.1))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (Real.sq_sqrt (nthEig_nonneg hA k))
  have hcs : (‖S2‖ * ‖v2‖ + ‖S2 * Ω2 * Ω1.pinv‖ * ‖v1‖) ^ 2 ≤
      (‖S2‖ ^ 2 + ‖S2 * Ω2 * Ω1.pinv‖ ^ 2) * (‖v1‖ ^ 2 + ‖v2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖S2‖ * ‖v1‖ - ‖S2 * Ω2 * Ω1.pinv‖ * ‖v2‖)]
  have hxx_nn : 0 ≤ dotProduct x x :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  calc dotProduct x ((A - nystromApprox A Ω) *ᵥ x)
      ≤ dotProduct w w := hquad_le
    _ = ‖S2.toEuclideanLin v2 - (S2 * Ω2 * Ω1.pinv).toEuclideanLin v1‖ ^ 2 :=
        hww_bot.trans hz_norm
    _ ≤ (‖S2‖ * ‖v2‖ + ‖S2 * Ω2 * Ω1.pinv‖ * ‖v1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ ≤ (‖S2‖ ^ 2 + ‖S2 * Ω2 * Ω1.pinv‖ ^ 2) * (‖v1‖ ^ 2 + ‖v2‖ ^ 2) := hcs
    _ ≤ (nthEig hA.isHermitian k + ‖S2 * Ω2 * Ω1.pinv‖ ^ 2) * dotProduct x x := by
        rw [hv_sum]
        exact mul_le_mul_of_nonneg_right (add_le_add_left hS2_sq _) hxx_nn

private lemma integrable_opNorm_sub_nystromApprox_aux {n l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
        ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖)
      (stdGaussianMatrix n l) := by
  have hnorm_cont : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦
      ‖M.toEuclideanLin.toContinuousLinearMap‖ :=
    continuous_norm.comp Matrix.continuous_toEuclideanCLM
  have hmeas : Measurable fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
      ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ :=
    hnorm_cont.measurable.comp
      ((continuous_const.sub continuous_id).measurable.comp (measurable_nystromApprox A))
  refine (integrable_const ‖A.toEuclideanLin.toContinuousLinearMap‖).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun Ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _),
    ← nthEig_zero_eq_l2_opNorm (posSemidef_sub_nystromApprox hA Ω), ← nthEig_zero_eq_l2_opNorm hA]
  refine nthEig_le_of_le (posSemidef_sub_nystromApprox hA Ω).isHermitian hA.isHermitian ?_ 0
  rw [Matrix.le_iff, sub_sub_cancel]
  exact posSemidef_nystromApprox hA Ω

open scoped Matrix.Norms.L2Operator in
/-- Integrability of `Ω ↦ ‖A - nystromApprox A Ω‖` under `stdGaussianMatrix n l` for any
positive semidefinite `A`. -/
theorem integrable_opNorm_sub_nystromApprox {n l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ ‖A - nystromApprox A Ω‖)
      (TauCeti.Probability.stdGaussianMatrix n l) :=
  integrable_opNorm_sub_nystromApprox_aux hA

private lemma integral_opNorm_sub_nystromApprox_eq_zero_of_le {n l : ℕ} (hnl : n ≤ l)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∫ Ω : Matrix (Fin n) (Fin l) ℝ,
        ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix n l) = 0 := by
  have hae : (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
        ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖) =ᵐ[
      stdGaussianMatrix n l] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_vecMul_injective_stdGaussianMatrix hnl] with Ω hΩ
    simp [nystromApprox_eq_self_of_vecMul_injective hA hΩ]
  rw [integral_congr_ae hae, integral_zero]

private lemma norm_tail_cast {k r m l : ℕ} (hm : m = r)
    {A : Matrix (Fin (k + r)) (Fin (k + r)) ℝ} (hA : A.PosSemidef)
    (M : Matrix (Fin (k + r)) (Fin l) ℝ) (Ω1 : Matrix (Fin k) (Fin l) ℝ) :
    ‖(Matrix.diagonal (fun i : Fin m ↦ Real.sqrt (nthEig hA.isHermitian (k + i.1))) *
        M.submatrix (fun i : Fin m ↦ ⟨k + i.1, by omega⟩) id *
        Ω1.pinv).toEuclideanLin.toContinuousLinearMap‖ =
      ‖(Matrix.diagonal (fun i : Fin r ↦ Real.sqrt (nthEig hA.isHermitian (k + i.1))) *
          M.submatrix (Fin.natAdd k) id *
          Ω1.pinv).toEuclideanLin.toContinuousLinearMap‖ := by
  subst hm; rfl

private lemma integral_opNorm_sub_nystromApprox_le_prod_sketch {k r p : ℕ} (hp : 2 ≤ p)
    {A : Matrix (Fin (k + r)) (Fin (k + r)) ℝ} (hA : A.PosSemidef) :
    let S2 : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun i : Fin r ↦ Real.sqrt (nthEig hA.isHermitian (k + i.1)))
    ∫ Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ,
        ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix (k + r) (k + p)) ≤
      nthEig hA.isHermitian k +
        ∫ q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ,
            ‖(S2 * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2
            ∂((stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))) := by
  intro S2
  obtain ⟨V, hVtV, hAdiag⟩ := exists_orthogonal_diagonal_nthEig hA.isHermitian
  let φ : Matrix (Fin (k + r)) (Fin (k + p)) ℝ →
      Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ :=
    fun Ω ↦ ((Vᵀ * Ω).submatrix (Fin.castAdd r) id, (Vᵀ * Ω).submatrix (Fin.natAdd k) id)
  have hmp : MeasurePreserving φ (stdGaussianMatrix (k + r) (k + p))
      ((stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))) :=
    (measurePreserving_splitRows_stdGaussianMatrix k r (k + p)).comp
      (measurePreserving_transpose_mul_stdGaussianMatrix hVtV)
  have hmp1 : MeasurePreserving (fun Ω ↦ (φ Ω).1) (stdGaussianMatrix (k + r) (k + p))
      (stdGaussianMatrix k (k + p)) := measurePreserving_fst.comp hmp
  have hae_pd : ∀ᵐ Ω ∂(stdGaussianMatrix (k + r) (k + p)), ((φ Ω).1 * (φ Ω).1ᵀ).PosDef :=
    hmp1.quasiMeasurePreserving.ae
      (ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p) (Nat.le_add_right k p))
  have hcast : (Fin.castLE (Nat.le_add_right k r) : Fin k → Fin (k + r)) = Fin.castAdd r :=
    funext fun _ ↦ Fin.ext rfl
  have hae_le : ∀ᵐ Ω ∂(stdGaussianMatrix (k + r) (k + p)),
      ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ ≤
        nthEig hA.isHermitian k +
          ‖(S2 * (φ Ω).2 * (φ Ω).1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    filter_upwards [hae_pd] with Ω hΩ1
    have hΩ1' : ((Vᵀ * Ω).submatrix (Fin.castLE (Nat.le_add_right k r)) id *
        ((Vᵀ * Ω).submatrix (Fin.castLE (Nat.le_add_right k r)) id)ᵀ).PosDef := by
      simpa only [hcast] using hΩ1
    have hblk := opNorm_sub_nystromApprox_le_block (Nat.le_add_right k r) hA hVtV hAdiag Ω hΩ1'
    let M : Matrix (Fin ((k + r) - k)) (Fin k) ℝ :=
      Matrix.diagonal (fun i : Fin ((k + r) - k) ↦
          Real.sqrt (nthEig hA.isHermitian (k + i.1))) *
        (Vᵀ * Ω).submatrix (fun i : Fin ((k + r) - k) ↦ ⟨k + i.1, by omega⟩) id *
        ((Vᵀ * Ω).submatrix (Fin.castLE (Nat.le_add_right k r)) id).pinv
    have hblk' : ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ ≤
        nthEig hA.isHermitian k + ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := hblk
    dsimp only [M] at hblk'
    simp only [hcast] at hblk'
    exact hblk'.trans_eq (by
      rw [norm_tail_cast (Nat.add_sub_cancel_left k r) hA (Vᵀ * Ω) (φ Ω).1])
  have hint_prod := integrable_opNorm_mul_mul_pinv_sq_prod (k := k) hp S2
  have hint_pull : Integrable (fun Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ ↦
      ‖(S2 * (φ Ω).2 * (φ Ω).1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2)
      (stdGaussianMatrix (k + r) (k + p)) := by
    have hmeas := hint_prod.aestronglyMeasurable
    rw [← hmp.map_eq] at hint_prod hmeas
    exact (integrable_map_measure hmeas hmp.measurable.aemeasurable).mp hint_prod
  have hmono := integral_mono_ae (integrable_opNorm_sub_nystromApprox_aux hA)
    ((integrable_const (nthEig hA.isHermitian k)).add hint_pull) hae_le
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (integrable_const _) hint_pull, integral_const, probReal_univ, one_smul] at hmono
  have hpull_eq : ∫ Ω, ‖(S2 * (φ Ω).2 * (φ Ω).1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2
        ∂(stdGaussianMatrix (k + r) (k + p)) =
      ∫ q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ,
          ‖(S2 * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2
          ∂((stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))) := by
    have hmeas := hint_prod.aestronglyMeasurable
    rw [← hmp.map_eq] at hmeas ⊢
    exact (integral_map hmp.measurable.aemeasurable hmeas).symm
  exact hmono.trans_eq (by rw [hpull_eq])

open scoped Matrix.Norms.L2Operator in
/-- **Frobenius expectation bound for Gaussian sketch products**: for all `k : ℕ`, `p ≥ 2`, and
any real matrix `T : Matrix (Fin m) (Fin r) ℝ`,
`𝔼[‖T * Ω₂ * Ω₁†‖²] ≤ (k / (p - 1)) * ‖T‖_F²`. -/
theorem integral_opNorm_mul_mul_pinv_sq_le_frobenius {m r k p : ℕ} (hp : 2 ≤ p)
    (T : Matrix (Fin m) (Fin r) ℝ) :
    ∫ q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ,
        ‖T * q.2 * q.1.pinv‖ ^ 2
        ∂((TauCeti.Probability.stdGaussianMatrix k (k + p)).prod
          (TauCeti.Probability.stdGaussianMatrix r (k + p))) ≤
      ((k : ℝ) / ((p : ℝ) - 1)) * (Tᵀ * T).trace := by
  change ∫ q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ,
      ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2
      ∂((stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))) ≤ _
  let μ₁ := stdGaussianMatrix k (k + p)
  let μ₂ := stdGaussianMatrix r (k + p)
  have hint_sq := integrable_opNorm_mul_mul_pinv_sq_prod (k := k) hp T
  rw [integral_prod _ hint_sq]
  have hint_dom : Integrable (fun Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ ↦
      (Tᵀ * T).trace * (Ω₁.pinvᵀ * Ω₁.pinv).trace) μ₁ :=
    (integrable_pinv_frobenius_sq_aux hp).const_mul (Tᵀ * T).trace
  have hae : ∀ᵐ Ω₁ ∂μ₁,
      ∫ Ω₂ : Matrix (Fin r) (Fin (k + p)) ℝ,
          ‖(T * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂μ₂ ≤
        (Tᵀ * T).trace * (Ω₁.pinvᵀ * Ω₁.pinv).trace := by
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p)
      (Nat.le_add_right k p)] with Ω₁ hΩ₁
    have hcont : Continuous fun M : Matrix (Fin m) (Fin k) ℝ ↦
        ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
      let φ : Matrix (Fin m) (Fin k) ℝ →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
        (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
      exact (continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)).pow 2
    have hm1 : Measurable fun Ω₂ : Matrix (Fin r) (Fin (k + p)) ℝ ↦ T * Ω₂ * Ω₁.pinv :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
    have hm2 : Measurable fun G : Matrix (Fin r) (Fin k) ℝ ↦
        T * G * CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹ :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
    have hL := integral_map (μ := μ₂) hm1.aemeasurable hcont.aestronglyMeasurable
    have hR := integral_map (μ := stdGaussianMatrix r k) hm2.aemeasurable
      hcont.aestronglyMeasurable
    rw [map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt T hΩ₁] at hL
    rw [hL.symm.trans hR]
    refine (integral_opNorm_mul_mul_stdGaussianMatrix_sq_le_frobenius T
      (CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹)).trans_eq ?_
    rw [cfcSqrt_transpose_real, CFC.sqrt_mul_sqrt_self _ hΩ₁.inv.posSemidef.nonneg,
      ← (pinv_eq_of_posDef_mul_transpose hΩ₁).2.2.2]
  calc ∫ Ω₁, ∫ Ω₂, ‖(T * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂μ₂ ∂μ₁
      ≤ ∫ Ω₁, (Tᵀ * T).trace * (Ω₁.pinvᵀ * Ω₁.pinv).trace ∂μ₁ :=
        integral_mono_ae hint_sq.integral_prod_left hint_dom hae
    _ = ((k : ℝ) / ((p : ℝ) - 1)) * (Tᵀ * T).trace := by
        rw [integral_const_mul, integral_pinv_frobenius_sq_aux hp, mul_comm]

open scoped Matrix.Norms.L2Operator in
/-- **Squared Chevet (``, `arxiv_supplement.tex:20-24`)**: for fixed real
matrices `S : Matrix (Fin r) (Fin m) ℝ` and `T : Matrix (Fin n) (Fin s) ℝ` and a standard
Gaussian matrix `G ~ stdGaussianMatrix m n`,
`𝔼[‖S G T‖²] ≤ (‖S‖ √tr(Tᵀ T) + √tr(Sᵀ S) ‖T‖)²`. -/
theorem squaredChevet {r m n s : ℕ} (S : Matrix (Fin r) (Fin m) ℝ)
    (T : Matrix (Fin n) (Fin s) ℝ) :
    ∫ G : Matrix (Fin m) (Fin n) ℝ, ‖S * G * T‖ ^ 2
        ∂(TauCeti.Probability.stdGaussianMatrix m n) ≤
      (‖S‖ * Real.sqrt (Tᵀ * T).trace + Real.sqrt (Sᵀ * S).trace * ‖T‖) ^ 2 :=
  integral_opNorm_mul_mul_stdGaussianMatrix_sq_le S T

private lemma integral_opNorm_mul_mul_pinv_sq_le_squaredChevet {m r k p : ℕ} (hp : 2 ≤ p)
    (T : Matrix (Fin m) (Fin r) ℝ) :
    ∫ q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ,
        ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2
        ∂((stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))) ≤
      (2 * (k : ℝ) / ((p : ℝ) - 1)) * ‖T.toEuclideanLin.toContinuousLinearMap‖ ^ 2 +
        (2 * Real.exp 1 ^ 2 * ((k + p : ℕ) : ℝ) / ((p : ℝ) ^ 2 - 1)) * (Tᵀ * T).trace := by
  by_cases hk0 : k = 0
  · subst hk0
    have hz : ∀ q : Matrix (Fin 0) (Fin (0 + p)) ℝ × Matrix (Fin r) (Fin (0 + p)) ℝ,
        ‖(T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 = 0 := fun q ↦ by
      rw [show (T * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap = 0 by
        ext v i; simp [Subsingleton.elim v 0], norm_zero, zero_pow two_ne_zero]
    simp_rw [hz]; rw [integral_zero]
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have htr_nn : 0 ≤ (Tᵀ * T).trace := trace_transpose_mul_nonneg T
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  let μ₁ := stdGaussianMatrix k (k + p)
  let μ₂ := stdGaussianMatrix r (k + p)
  have hint_sq := integrable_opNorm_mul_mul_pinv_sq_prod (k := k) hp T
  rw [integral_prod _ hint_sq]
  have hint1 : Integrable (fun Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ ↦
      2 * ‖T.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * (Ω₁.pinvᵀ * Ω₁.pinv).trace) μ₁ :=
    (integrable_pinv_frobenius_sq_aux hp).const_mul _
  have hint2 : Integrable (fun Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ ↦
      2 * (Tᵀ * T).trace * ‖Ω₁.pinv.toEuclideanLin.toContinuousLinearMap‖ ^ 2) μ₁ :=
    (integrable_pinv_opNorm_sq_aux hk hp).const_mul _
  have hpt : ∀ Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ,
      ∫ Ω₂, ‖(T * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂μ₂ ≤
        2 * ‖T.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * (Ω₁.pinvᵀ * Ω₁.pinv).trace +
          2 * (Tᵀ * T).trace * ‖Ω₁.pinv.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := fun Ω₁ ↦ by
    have hch := squaredChevet T Ω₁.pinv
    have htrT : Real.sqrt (Tᵀ * T).trace ^ 2 = (Tᵀ * T).trace :=
      Real.sq_sqrt (trace_transpose_mul_nonneg T)
    have htrΩ : Real.sqrt (Ω₁.pinvᵀ * Ω₁.pinv).trace ^ 2 = (Ω₁.pinvᵀ * Ω₁.pinv).trace :=
      Real.sq_sqrt (trace_transpose_mul_nonneg Ω₁.pinv)
    refine hch.trans ?_
    set a := ‖T.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Ω₁.pinvᵀ * Ω₁.pinv).trace
    set b := Real.sqrt (Tᵀ * T).trace * ‖Ω₁.pinv.toEuclideanLin.toContinuousLinearMap‖
    have h2ab : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    refine h2ab.trans_eq ?_
    dsimp [a, b]; rw [mul_pow, mul_pow, htrT, htrΩ]; ring
  calc ∫ Ω₁, ∫ Ω₂, ‖(T * Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂μ₂ ∂μ₁
      ≤ ∫ Ω₁, (2 * ‖T.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * (Ω₁.pinvᵀ * Ω₁.pinv).trace +
          2 * (Tᵀ * T).trace * ‖Ω₁.pinv.toEuclideanLin.toContinuousLinearMap‖ ^ 2) ∂μ₁ :=
        integral_mono hint_sq.integral_prod_left (hint1.add hint2) hpt
    _ = 2 * ‖T.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
          (∫ Ω₁, (Ω₁.pinvᵀ * Ω₁.pinv).trace ∂μ₁) +
        2 * (Tᵀ * T).trace *
          (∫ Ω₁, ‖Ω₁.pinv.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂μ₁) := by
        rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
    _ ≤ 2 * ‖T.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ((k : ℝ) / ((p : ℝ) - 1)) +
        2 * (Tᵀ * T).trace *
          (Real.exp 1 ^ 2 * (((k + p : ℕ) : ℝ) / ((p : ℝ) ^ 2 - 1))) := by
        rw [integral_pinv_frobenius_sq_aux hp]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (integral_pinv_opNorm_sq_aux hk hp)
          (mul_nonneg zero_le_two (trace_transpose_mul_nonneg T))) _
    _ = (2 * (k : ℝ) / ((p : ℝ) - 1)) * ‖T.toEuclideanLin.toContinuousLinearMap‖ ^ 2 +
        (2 * Real.exp 1 ^ 2 * ((k + p : ℕ) : ℝ) / ((p : ℝ) ^ 2 - 1)) * (Tᵀ * T).trace := by
        ring

open scoped Matrix.Norms.L2Operator in
/-- **Squared-Chevet split expectation bound for randomized Nyström approximation**: for any
positive semidefinite `A : Matrix (Fin n) (Fin n) ℝ` and split `k` with `k + 2 ≤ l`
(`p = l - k ≥ 2`),
`𝔼[‖A - nystromApprox A Ω‖] ≤ (1 + 2 k / (p - 1)) λ_{k+1} + (2 e² l / (p² - 1)) ∑_{j ≥ k} λ_j`.
-/
theorem integral_opNorm_sub_nystromApprox_le_of_split {n l k : ℕ} (hkl : k + 2 ≤ l)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    let p : ℕ := l - k
    ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖
        ∂(TauCeti.Probability.stdGaussianMatrix n l) ≤
      (1 + 2 * (k : ℝ) / ((p : ℝ) - 1)) * nthEig hA.isHermitian k +
        (2 * Real.exp 1 ^ 2 * (l : ℝ) / ((p : ℝ) ^ 2 - 1)) *
          ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j := by
  intro p
  by_cases hkn : k ≤ n
  · have hl : l = k + (l - k) := by omega
    have hp : 2 ≤ l - k := by omega
    have hn : n = k + (n - k) := by omega
    change ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖ ∂(stdGaussianMatrix n l) ≤
      (1 + 2 * (k : ℝ) / (((l - k : ℕ) : ℝ) - 1)) * nthEig hA.isHermitian k +
        (2 * Real.exp 1 ^ 2 * (l : ℝ) / (((l - k : ℕ) : ℝ) ^ 2 - 1)) *
          ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j
    generalize l - k = p' at hl hp ⊢; generalize n - k = r at hn ⊢; subst hl; subst hn
    let S2 : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun i : Fin r ↦ Real.sqrt (nthEig hA.isHermitian (k + i.1)))
    have hbridge := integral_opNorm_sub_nystromApprox_le_prod_sketch (k := k) (r := r) hp hA
    have hch := integral_opNorm_mul_mul_pinv_sq_le_squaredChevet (k := k) hp S2
    have hS2_norm : ‖S2.toEuclideanLin.toContinuousLinearMap‖ ^ 2 = nthEig hA.isHermitian k := by
      rw [opNorm_diag_sqrt_tail_eq_add hA, Real.sq_sqrt (nthEig_nonneg hA k)]
    rw [hS2_norm, trace_diag_sqrt_tail_sq_add hA] at hch
    calc ∫ Ω : Matrix (Fin (k + r)) (Fin (k + p')) ℝ, ‖A - nystromApprox A Ω‖
            ∂(stdGaussianMatrix (k + r) (k + p'))
        ≤ nthEig hA.isHermitian k +
            ((2 * (k : ℝ) / ((p' : ℝ) - 1)) * nthEig hA.isHermitian k +
              (2 * Real.exp 1 ^ 2 * ((k + p' : ℕ) : ℝ) / ((p' : ℝ) ^ 2 - 1)) *
                ∑ j ∈ Finset.Ico k (k + r), nthEig hA.isHermitian j) :=
          hbridge.trans (add_le_add_right hch _)
      _ = (1 + 2 * (k : ℝ) / ((p' : ℝ) - 1)) * nthEig hA.isHermitian k +
            (2 * Real.exp 1 ^ 2 * ((k + p' : ℕ) : ℝ) / ((p' : ℝ) ^ 2 - 1)) *
              ∑ j ∈ Finset.Ico k (k + r), nthEig hA.isHermitian j := by ring
  · rw [show (∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖
        ∂(stdGaussianMatrix n l)) = 0 from
      integral_opNorm_sub_nystromApprox_eq_zero_of_le (by omega) hA]
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p by omega)
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
    have heig := nthEig_nonneg hA k
    have hsum : 0 ≤ ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j :=
      Finset.sum_nonneg fun j _ ↦ nthEig_nonneg hA j
    positivity

open scoped Matrix.Norms.L2Operator in
/-- **HMT-10.2 tight split expectation bound for randomized Nyström approximation**: for any
positive semidefinite `A : Matrix (Fin n) (Fin n) ℝ` and split `k` with `k + 2 ≤ l`
(`p = l - k ≥ 2`),
`𝔼[‖A - nystromApprox A Ω‖] ≤ λ_{k+1} + (√(k/(p-1)) √λ_{k+1} + (e √l / p) √(∑_{j ≥ k} λ_j))²`.
-/
theorem integral_opNorm_sub_nystromApprox_le_hmt {n l k : ℕ} (hkl : k + 2 ≤ l)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    let p : ℕ := l - k
    ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖
        ∂(TauCeti.Probability.stdGaussianMatrix n l) ≤
      nthEig hA.isHermitian k +
        (Real.sqrt ((k : ℝ) / ((p : ℝ) - 1)) * Real.sqrt (nthEig hA.isHermitian k) +
          (Real.exp 1 * Real.sqrt (l : ℝ) / (p : ℝ)) *
            Real.sqrt (∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j)) ^ 2 := by
  intro p
  by_cases hkn : k ≤ n
  · have hl : l = k + (l - k) := by omega
    have hp : 2 ≤ l - k := by omega
    have hn : n = k + (n - k) := by omega
    change ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖ ∂(stdGaussianMatrix n l) ≤
      nthEig hA.isHermitian k +
        (Real.sqrt ((k : ℝ) / (((l - k : ℕ) : ℝ) - 1)) * Real.sqrt (nthEig hA.isHermitian k) +
          (Real.exp 1 * Real.sqrt (l : ℝ) / ((l - k : ℕ) : ℝ)) *
            Real.sqrt (∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j)) ^ 2
    generalize l - k = p' at hl hp ⊢; generalize n - k = r at hn ⊢; subst hl; subst hn
    let S2 : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun i : Fin r ↦ Real.sqrt (nthEig hA.isHermitian (k + i.1)))
    have hbridge := integral_opNorm_sub_nystromApprox_le_prod_sketch (k := k) (r := r) hp hA
    have hhmt := integral_opNorm_mul_mul_pinv_sq_prod_le (k := k) hp S2
    have hkp : ((k + p' : ℕ) : ℝ) = (k : ℝ) + p' := by push_cast; ring
    rw [opNorm_diag_sqrt_tail_eq_add hA, trace_diag_sqrt_tail_sq_add hA, ← hkp] at hhmt
    exact hbridge.trans (add_le_add_right hhmt _)
  · rw [show (∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖
        ∂(stdGaussianMatrix n l)) = 0 from
      integral_opNorm_sub_nystromApprox_eq_zero_of_le (by omega) hA]
    exact add_nonneg (nthEig_nonneg hA k) (sq_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- **Frobenius split expectation bound for randomized Nyström approximation**: for any positive
semidefinite `A : Matrix (Fin n) (Fin n) ℝ` and split `k` with `k + 2 ≤ l` (`p = l - k ≥ 2`),
`𝔼[‖A - nystromApprox A Ω‖] ≤ λ_{k+1} + (k / (p - 1)) * ∑_{j ≥ k} λ_j`. -/
theorem integral_opNorm_sub_nystromApprox_le_frobenius {n l k : ℕ} (hkl : k + 2 ≤ l)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    let p : ℕ := l - k
    ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖
        ∂(TauCeti.Probability.stdGaussianMatrix n l) ≤
      nthEig hA.isHermitian k +
        ((k : ℝ) / ((p : ℝ) - 1)) *
          ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j := by
  intro p
  by_cases hkn : k ≤ n
  · have hl : l = k + (l - k) := by omega
    have hp : 2 ≤ l - k := by omega
    have hn : n = k + (n - k) := by omega
    change ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖ ∂(stdGaussianMatrix n l) ≤
      nthEig hA.isHermitian k +
        ((k : ℝ) / (((l - k : ℕ) : ℝ) - 1)) *
          ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j
    generalize l - k = p' at hl hp ⊢; generalize n - k = r at hn ⊢; subst hl; subst hn
    let S2 : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun i : Fin r ↦ Real.sqrt (nthEig hA.isHermitian (k + i.1)))
    have hbridge := integral_opNorm_sub_nystromApprox_le_prod_sketch (k := k) (r := r) hp hA
    have hfrob := integral_opNorm_mul_mul_pinv_sq_le_frobenius (k := k) hp S2
    rw [trace_diag_sqrt_tail_sq_add hA] at hfrob
    exact hbridge.trans (add_le_add_right hfrob _)
  · rw [show (∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖
        ∂(stdGaussianMatrix n l)) = 0 from
      integral_opNorm_sub_nystromApprox_eq_zero_of_le (by omega) hA]
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p by omega)
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have heig := nthEig_nonneg hA k
    have hsum : 0 ≤ ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j :=
      Finset.sum_nonneg fun j _ ↦ nthEig_nonneg hA j
    positivity

end BlockNystrom

/-! ### 3. Main randomized Nyström and sketch-and-solve theorems -/

section MainBounds

private lemma tailStableRank_mul_nthEig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (p : ℕ) :
    tailStableRank hA.isHermitian p * nthEig hA.isHermitian (p - 1) =
      ∑ j ∈ Finset.Ico (p - 1) n, nthEig hA.isHermitian j := by
  rw [tailStableRank_def]
  by_cases h0 : nthEig hA.isHermitian (p - 1) = 0
  · rw [h0, mul_zero]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hle : nthEig hA.isHermitian j ≤ nthEig hA.isHermitian (p - 1) :=
      nthEig_antitone hA (Finset.mem_Ico.mp hj).1
    rw [h0] at hle
    exact le_antisymm hle (nthEig_nonneg hA j)
  · rw [mul_right_comm, inv_mul_cancel₀ h0, one_mul]

open scoped Matrix.Norms.L2Operator in
/-- **Randomized Nyström approximation error bound at fixed oversampling `p`** (`2 ≤ p`,
`p + 1 ≤ l`): `𝔼[‖A - nystromApprox A Ω‖]` is at most
`(1 + 2 (l - p) / (p - 1)) λ_{l - p + 1} + (2 e² l / (p² - 1)) ∑_{j > l - p} λ_j`. -/
theorem nysExpBound_at_p {n l p : ℕ} (hp : 2 ≤ p) (hpl : p + 1 ≤ l)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖
        ∂(TauCeti.Probability.stdGaussianMatrix n l) ≤
      (1 + 2 * ((l - p : ℕ) : ℝ) / ((p : ℝ) - 1)) * nthEig hA.isHermitian (l - p) +
        (2 * Real.exp 1 ^ 2 * (l : ℝ) / ((p : ℝ) ^ 2 - 1)) *
          ∑ j ∈ Finset.Ico (l - p) n, nthEig hA.isHermitian j := by
  have hkl : (l - p) + 2 ≤ l := by omega
  have hsub : l - (l - p) = p := by omega
  simpa only [hsub] using integral_opNorm_sub_nystromApprox_le_of_split hkl hA

open scoped Matrix.Norms.L2Operator in
/-- **Randomized Nyström approximation error bound (`NysExpBound`)**: for any positive
semidefinite `A : Matrix (Fin n) (Fin n) ℝ` and sketch size `l ≥ 4`,
`𝔼[‖A - nystromApprox A Ω‖]` is bounded by the minimum over `2 ≤ p ≤ l - 2` of
`(1 + 2 (l - p) / (p - 1)) λ_{l - p + 1} + (2 e² l / (p² - 1)) ∑_{j > l - p} λ_j`. -/
theorem nysExpBound {n l : ℕ} (hl : 4 ≤ l) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖
        ∂(TauCeti.Probability.stdGaussianMatrix n l) ≤
      (Finset.Icc 2 (l - 2)).inf' (Finset.nonempty_Icc.mpr (by omega)) fun p ↦
        (1 + 2 * ((l - p : ℕ) : ℝ) / ((p : ℝ) - 1)) * nthEig hA.isHermitian (l - p) +
          (2 * Real.exp 1 ^ 2 * (l : ℝ) / ((p : ℝ) ^ 2 - 1)) *
            ∑ j ∈ Finset.Ico (l - p) n, nthEig hA.isHermitian j := by
  refine Finset.le_inf' _ _ fun p hp ↦ ?_
  rw [Finset.mem_Icc] at hp
  exact nysExpBound_at_p hp.1 (by omega) hA

open scoped Matrix.Norms.L2Operator in
/-- **Simplified randomized Nyström approximation error bound (`NysExpCorr`)**: for any `p ≥ 2`
and sketch size `l = 2 p - 1`,
`𝔼[‖A - nystromApprox A Ω‖] ≤ (3 + (4 e² / p) * sr_p(A)) * λ_p`. -/
theorem nysExpCorr {n p : ℕ} (hp : 2 ≤ p)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∫ Ω : Matrix (Fin n) (Fin (2 * p - 1)) ℝ, ‖A - nystromApprox A Ω‖
        ∂(TauCeti.Probability.stdGaussianMatrix n (2 * p - 1)) ≤
      (3 + 4 * Real.exp 1 ^ 2 / (p : ℝ) * tailStableRank hA.isHermitian p) *
        nthEig hA.isHermitian (p - 1) := by
  have h1 := nysExpBound_at_p (l := 2 * p - 1) hp (by omega) hA
  have hsub : 2 * p - 1 - p = p - 1 := by omega
  rw [hsub] at h1
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hc1 : 1 + 2 * ((p - 1 : ℕ) : ℝ) / ((p : ℝ) - 1) = 3 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    field_simp [hp1_ne]; ring
  have hc2 : 2 * Real.exp 1 ^ 2 * ((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2 - 1) ≤
      4 * Real.exp 1 ^ 2 / (p : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * p), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    have hpoly : (2 * (p : ℝ) - 1) * (p : ℝ) ≤ 2 * ((p : ℝ) ^ 2 - 1) := by nlinarith
    nlinarith [sq_nonneg (Real.exp 1)]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico (p - 1) n, nthEig hA.isHermitian j :=
    Finset.sum_nonneg fun j _ ↦ nthEig_nonneg hA j
  calc ∫ Ω : Matrix (Fin n) (Fin (2 * p - 1)) ℝ, ‖A - nystromApprox A Ω‖
          ∂(stdGaussianMatrix n (2 * p - 1))
      ≤ 3 * nthEig hA.isHermitian (p - 1) +
          (4 * Real.exp 1 ^ 2 / (p : ℝ)) *
            ∑ j ∈ Finset.Ico (p - 1) n, nthEig hA.isHermitian j := by
        rw [hc1] at h1
        exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_right hc2 hsum_nn) _)
    _ = (3 + 4 * Real.exp 1 ^ 2 / (p : ℝ) * tailStableRank hA.isHermitian p) *
          nthEig hA.isHermitian (p - 1) := by
        rw [add_mul, mul_assoc, tailStableRank_mul_nthEig hA p]

open scoped Matrix.Norms.L2Operator in
/-- **Effective-dimension expectation bound (`𝔼[‖E‖] < 26 μ`)**: for positive semidefinite `A`,
`μ > 0`, and sketch size `l = 2 ⌈(3 / 2) d_eff(μ)⌉ + 1`,
`𝔼[‖A - nystromApprox A Ω‖] < 26 * μ`. -/
theorem nysExpBound_effDim_lt_26 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) :
    let l := 2 * Nat.ceil ((3 / 2 : ℝ) * effDim A μ) + 1
    ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖
        ∂(TauCeti.Probability.stdGaussianMatrix n l) < 26 * μ := by
  intro l
  by_cases hA0 : A = 0
  · subst hA0
    have hz : ∀ Ω : Matrix (Fin n) (Fin l) ℝ, ‖(0 : Matrix (Fin n) (Fin n) ℝ) -
        nystromApprox 0 Ω‖ = 0 := fun Ω ↦ by simp
    simp_rw [hz]; rw [integral_zero]; positivity
  have hd_pos : 0 < effDim A μ :=
    lt_of_le_of_ne (effDim_nonneg hA hμ) (Ne.symm (mt (effDim_eq_zero_iff hA hμ).mp hA0))
  set k : ℕ := Nat.ceil ((3 / 2 : ℝ) * effDim A μ)
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  set p : ℕ := k + 1
  have hp : 2 ≤ p := by omega
  have hl_eq : 2 * p - 1 = l := by omega
  have hcorr := nysExpCorr hp hA
  rw [hl_eq] at hcorr
  have hcorr' : ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖
        ∂(stdGaussianMatrix n l) ≤
      3 * nthEig hA.isHermitian k +
        (4 * Real.exp 1 ^ 2 / (p : ℝ)) *
          ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j := by
    have hpm1 : p - 1 = k := by omega
    rw [add_mul, mul_assoc, tailStableRank_mul_nthEig hA p, hpm1] at hcorr
    exact hcorr
  have hk_ge : (3 / 2 : ℝ) * effDim A μ ≤ (k : ℝ) := Nat.le_ceil _
  have hp_ge : (3 / 2 : ℝ) * effDim A μ ≤ (p : ℝ) := by
    have : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show k ≤ p by omega)
    linarith
  have hlam : nthEig hA.isHermitian k ≤ 2 * μ := by
    have hle : (1 + (2 : ℝ)⁻¹) * effDim A μ ≤ (p : ℝ) := by linarith
    have h := nthEig_le_of_effDim_le hA hμ (γ := 2) (by norm_num) (j := p) (by omega) hle
    simpa only [show p - 1 = k by omega] using h
  have htail : ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j ≤ effDim A μ * μ :=
    sum_tailEig_le_effDim_mul hA hμ (by linarith)
  have hdiv : 4 * Real.exp 1 ^ 2 / (p : ℝ) * (effDim A μ * μ) ≤
      (8 / 3 : ℝ) * Real.exp 1 ^ 2 * μ := by
    have hinv : ((p : ℝ))⁻¹ ≤ ((3 / 2 : ℝ) * effDim A μ)⁻¹ := inv_anti₀ (by positivity) hp_ge
    calc 4 * Real.exp 1 ^ 2 / (p : ℝ) * (effDim A μ * μ)
        = (4 * Real.exp 1 ^ 2 * (effDim A μ * μ)) * (p : ℝ)⁻¹ := by ring
      _ ≤ (4 * Real.exp 1 ^ 2 * (effDim A μ * μ)) * ((3 / 2 : ℝ) * effDim A μ)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (8 / 3 : ℝ) * Real.exp 1 ^ 2 * μ := by field_simp [hd_pos.ne']; ring
  have hconst : 6 + (8 / 3 : ℝ) * Real.exp 1 ^ 2 < 26 := by
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have htot : ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖
        ∂(stdGaussianMatrix n l) ≤
      (6 + (8 / 3 : ℝ) * Real.exp 1 ^ 2) * μ := by
    have h2 : (4 * Real.exp 1 ^ 2 / (p : ℝ)) * ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j ≤
        (8 / 3 : ℝ) * Real.exp 1 ^ 2 * μ :=
      (mul_le_mul_of_nonneg_left htail (by positivity)).trans hdiv
    linarith
  exact htot.trans_lt (mul_lt_mul_of_pos_right hconst hμ)

private lemma measurable_regMatrix_inv_nystromApprox {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    Measurable fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
      (regMatrix (nystromApprox A Ω) μ)⁻¹ := by
  have hreg : Measurable fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ regMatrix (nystromApprox A Ω) μ := by
    have hfn : (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ regMatrix (nystromApprox A Ω) μ) =
        fun Ω ↦ nystromApprox A Ω + μ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
      funext fun _ ↦ regMatrix_def _ _
    rw [hfn]
    exact (continuous_id.add continuous_const).measurable.comp (measurable_nystromApprox A)
  exact TauCeti.measurable_matrix_inv.comp hreg

private lemma opNorm_regMatrix_inv_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) {μ : ℝ} (hμ : 0 < μ) :
    ‖(regMatrix B μ)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ μ⁻¹ := by
  have hμ1 : (μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hμ
  have hle : μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ regMatrix B μ := by
    rw [Matrix.le_iff, regMatrix_def, add_sub_cancel_right]; exact hB
  have hinv_le : (regMatrix B μ)⁻¹ ≤ (μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ :=
    hμ1.inv_le_inv hle
  have hμinv : (μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = μ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hμ.ne',
      one_smul]
  rw [hμinv] at hinv_le
  have hreg_inv_psd : (regMatrix B μ)⁻¹.PosSemidef := (posDef_regMatrix hB hμ).inv.posSemidef
  have hμ1_psd : (μ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (inv_nonneg.mpr hμ.le)
  rw [← nthEig_zero_eq_l2_opNorm hreg_inv_psd]
  refine (nthEig_le_of_le hreg_inv_psd.isHermitian hμ1_psd.isHermitian hinv_le 0).trans ?_
  rw [nthEig_zero_eq_l2_opNorm hμ1_psd, map_smul, map_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  open scoped Matrix.Norms.L2Operator in
  exact mul_le_of_le_one_right (inv_nonneg.mpr hμ.le) Matrix.l2_opNorm_one_le

private lemma measurable_opNorm_regInv_sub_nystromApprox {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    Measurable fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
      ‖LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin ((regMatrix A μ)⁻¹ - (regMatrix (nystromApprox A Ω) μ)⁻¹))‖ := by
  have hcont : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦
      ‖M.toEuclideanLin.toContinuousLinearMap‖ :=
    continuous_norm.comp Matrix.continuous_toEuclideanCLM
  exact hcont.measurable.comp
    ((continuous_const.sub continuous_id).measurable.comp
      (measurable_regMatrix_inv_nystromApprox A μ))

open scoped Matrix.Norms.L2Operator in
/-- **Randomized Nyström regularized-inverse expectation error (`NysInvBnd`, part 1)**:
for `p ≥ 2`, `l = 2 p - 1`, positive semidefinite `A`, and `μ > 0`,
`𝔼[‖(A + μ I)⁻¹ - (A⟨Ω⟩ + μ I)⁻¹‖] ≤ (3 + (4 e² / p) sr_p(A)) * (λ_p / (μ (λ_p + μ)))`. -/
theorem nysInvBnd_expErr {n p : ℕ} (hp : 2 ≤ p) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {μ : ℝ} (hμ : 0 < μ) :
    ∫ Ω : Matrix (Fin n) (Fin (2 * p - 1)) ℝ,
        ‖(regMatrix A μ)⁻¹ - (regMatrix (nystromApprox A Ω) μ)⁻¹‖
        ∂(TauCeti.Probability.stdGaussianMatrix n (2 * p - 1)) ≤
      (3 + 4 * Real.exp 1 ^ 2 / (p : ℝ) * tailStableRank hA.isHermitian p) *
        (nthEig hA.isHermitian (p - 1) / (μ * (nthEig hA.isHermitian (p - 1) + μ))) := by
  let ν := stdGaussianMatrix n (2 * p - 1)
  let X : Matrix (Fin n) (Fin (2 * p - 1)) ℝ → ℝ := fun Ω ↦ ‖A - nystromApprox A Ω‖
  have hX_int : Integrable X ν := integrable_opNorm_sub_nystromApprox hA
  set m : ℝ := ∫ Ω, X Ω ∂ν
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ norm_nonneg _
  have hmμ_pos : 0 < m + μ := add_pos_of_nonneg_of_pos hm_nn hμ
  have hpt : ∀ Ω : Matrix (Fin n) (Fin (2 * p - 1)) ℝ,
      ‖(regMatrix A μ)⁻¹ - (regMatrix (nystromApprox A Ω) μ)⁻¹‖ ≤
        (1 / μ) * (m / (m + μ)) + (1 / (m + μ) ^ 2) * (X Ω - m) := fun Ω ↦ by
    have hstep1 : ‖(regMatrix A μ)⁻¹ - (regMatrix (nystromApprox A Ω) μ)⁻¹‖ ≤
        (1 / μ) * (X Ω / (X Ω + μ)) := by
      rw [norm_sub_rev]
      exact opNorm_regInv_sub_le (posSemidef_nystromApprox hA Ω)
        (posSemidef_sub_nystromApprox hA Ω) hμ
    have hX_nn : 0 ≤ X Ω := norm_nonneg _
    have hXμ_pos : 0 < X Ω + μ := add_pos_of_nonneg_of_pos hX_nn hμ
    have htan : X Ω / (X Ω + μ) ≤ m / (m + μ) + (μ / (m + μ) ^ 2) * (X Ω - m) := by
      have hdiff : m / (m + μ) + (μ / (m + μ) ^ 2) * (X Ω - m) - X Ω / (X Ω + μ) =
          μ * (X Ω - m) ^ 2 / ((m + μ) ^ 2 * (X Ω + μ)) := by
        field_simp [hmμ_pos.ne', hXμ_pos.ne']; ring
      have hnn : 0 ≤ μ * (X Ω - m) ^ 2 / ((m + μ) ^ 2 * (X Ω + μ)) := by positivity
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left htan (one_div_nonneg.mpr hμ.le)
    refine hstep1.trans (hstep2.trans_eq ?_)
    field_simp [hμ.ne', hmμ_pos.ne']
  have hint_lhs : Integrable (fun Ω : Matrix (Fin n) (Fin (2 * p - 1)) ℝ ↦
      ‖(regMatrix A μ)⁻¹ - (regMatrix (nystromApprox A Ω) μ)⁻¹‖) ν := by
    refine (integrable_const (1 / μ)).mono'
      (measurable_opNorm_regInv_sub_nystromApprox A μ).aestronglyMeasurable (ae_of_all _ fun Ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev]
    have h1 := opNorm_regInv_sub_le (posSemidef_nystromApprox hA Ω)
      (posSemidef_sub_nystromApprox hA Ω) hμ
    have hfrac : ‖A - nystromApprox A Ω‖ / (‖A - nystromApprox A Ω‖ + μ) ≤ 1 :=
      (div_le_one (add_pos_of_nonneg_of_pos (norm_nonneg _) hμ)).mpr (by linarith)
    exact h1.trans (mul_le_of_le_one_right (one_div_nonneg.mpr hμ.le) hfrac)
  have hint_sub : Integrable (fun Ω ↦ X Ω - m) ν := hX_int.sub (integrable_const m)
  have hint_rhs : Integrable (fun Ω ↦
      (1 / μ) * (m / (m + μ)) + (1 / (m + μ) ^ 2) * (X Ω - m)) ν :=
    (integrable_const _).add (hint_sub.const_mul _)
  have hjensen : ∫ Ω, ‖(regMatrix A μ)⁻¹ - (regMatrix (nystromApprox A Ω) μ)⁻¹‖ ∂ν ≤
      (1 / μ) * (m / (m + μ)) := by
    have hmono := integral_mono hint_lhs hint_rhs hpt
    rw [integral_add (integrable_const _) (hint_sub.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_sub hX_int (integrable_const m), integral_const, probReal_univ, one_smul] at hmono
    simpa [m] using hmono
  set C : ℝ := 3 + 4 * Real.exp 1 ^ 2 / (p : ℝ) * tailStableRank hA.isHermitian p
  set lam : ℝ := nthEig hA.isHermitian (p - 1)
  have hC_ge : 1 ≤ C := by
    have hsr : 0 ≤ tailStableRank hA.isHermitian p := tailStableRank_nonneg hA p
    have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hterm : 0 ≤ 4 * Real.exp 1 ^ 2 / (p : ℝ) * tailStableRank hA.isHermitian p := by
      positivity
    linarith
  have hlam_nn : 0 ≤ lam := nthEig_nonneg hA (p - 1)
  have hm_le : m ≤ C * lam := nysExpCorr hp hA
  have hClamμ : 0 < C * lam + μ := add_pos_of_nonneg_of_pos (by nlinarith) hμ
  have hlamμ : 0 < lam + μ := add_pos_of_nonneg_of_pos hlam_nn hμ
  have hmono_f : m / (m + μ) ≤ (C * lam) / (C * lam + μ) := by
    rw [div_le_div_iff₀ hmμ_pos hClamμ]; nlinarith
  have hden : (C * lam) / (C * lam + μ) ≤ (C * lam) / (lam + μ) :=
    div_le_div_of_nonneg_left (by nlinarith) hlamμ (by nlinarith)
  calc ∫ Ω, ‖(regMatrix A μ)⁻¹ - (regMatrix (nystromApprox A Ω) μ)⁻¹‖ ∂ν
      ≤ (1 / μ) * (m / (m + μ)) := hjensen
    _ ≤ (1 / μ) * ((C * lam) / (lam + μ)) :=
        mul_le_mul_of_nonneg_left (hmono_f.trans hden) (one_div_nonneg.mpr hμ.le)
    _ = C * (lam / (μ * (lam + μ))) := by field_simp [hμ.ne', hlamμ.ne']

/-- **Nyström sketch-and-solve relative solution error (`NysInvBnd`, part 2)**: for positive
semidefinite `A`, `μ > 0`, `ε > 0`, `b : EuclideanSpace ℝ (Fin n)`, and sketch size
`l = 2 ⌈(3 / 2) d_eff(ε μ)⌉ + 1`, the sketch-and-solve approximate solution
`x̂ = (A⟨Ω⟩ + μ I)⁻¹ b` satisfies `𝔼[‖x̂ - x★‖ / ‖x★‖] ≤ 26 ε`. -/
theorem nysInvBnd_relErr {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (b : EuclideanSpace ℝ (Fin n)) :
    let l := 2 * Nat.ceil ((3 / 2 : ℝ) * effDim A (ε * μ)) + 1
    let xStar := (regMatrix A μ)⁻¹.toEuclideanLin b
    ∫ Ω : Matrix (Fin n) (Fin l) ℝ,
        ‖(regMatrix (nystromApprox A Ω) μ)⁻¹.toEuclideanLin b - xStar‖ / ‖xStar‖
        ∂(TauCeti.Probability.stdGaussianMatrix n l) ≤ 26 * ε := by
  intro l xStar
  let ν := stdGaussianMatrix n l
  have hA_det : IsUnit (regMatrix A μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_regMatrix hA hμ).isUnit
  have hAb : regMatrix A μ *ᵥ ((regMatrix A μ)⁻¹ *ᵥ b.ofLp) = b.ofLp := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_det, Matrix.one_mulVec]
  have hpt : ∀ Ω : Matrix (Fin n) (Fin l) ℝ,
      ‖(regMatrix (nystromApprox A Ω) μ)⁻¹.toEuclideanLin b - xStar‖ / ‖xStar‖ ≤
        ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ / μ := fun Ω ↦ by
    set Ahat := nystromApprox A Ω
    have hAhat_psd : Ahat.PosSemidef := posSemidef_nystromApprox hA Ω
    have hAhat_det : IsUnit (regMatrix Ahat μ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (posDef_regMatrix hAhat_psd hμ).isUnit
    have hdiff_vec : (regMatrix Ahat μ)⁻¹.toEuclideanLin b - xStar =
        (regMatrix Ahat μ)⁻¹.toEuclideanLin ((A - Ahat).toEuclideanLin xStar) := by
      apply WithLp.ofLp_injective 2
      change (regMatrix Ahat μ)⁻¹ *ᵥ b.ofLp - (regMatrix A μ)⁻¹ *ᵥ b.ofLp =
        (regMatrix Ahat μ)⁻¹ *ᵥ ((A - Ahat) *ᵥ ((regMatrix A μ)⁻¹ *ᵥ b.ofLp))
      have hA_sub : regMatrix A μ - regMatrix Ahat μ = A - Ahat := by simp [regMatrix_def]
      calc (regMatrix Ahat μ)⁻¹ *ᵥ b.ofLp - (regMatrix A μ)⁻¹ *ᵥ b.ofLp
          = (regMatrix Ahat μ)⁻¹ *ᵥ
              (b.ofLp - regMatrix Ahat μ *ᵥ ((regMatrix A μ)⁻¹ *ᵥ b.ofLp)) := by
              rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec,
                Matrix.nonsing_inv_mul _ hAhat_det, Matrix.one_mulVec]
        _ = (regMatrix Ahat μ)⁻¹ *ᵥ
              (regMatrix A μ *ᵥ ((regMatrix A μ)⁻¹ *ᵥ b.ofLp) -
                regMatrix Ahat μ *ᵥ ((regMatrix A μ)⁻¹ *ᵥ b.ofLp)) := by rw [hAb]
        _ = (regMatrix Ahat μ)⁻¹ *ᵥ ((A - Ahat) *ᵥ ((regMatrix A μ)⁻¹ *ᵥ b.ofLp)) := by
              rw [← Matrix.sub_mulVec, hA_sub]
    have hnorm_diff : ‖(regMatrix Ahat μ)⁻¹.toEuclideanLin b - xStar‖ ≤
        μ⁻¹ * (‖(A - Ahat).toEuclideanLin.toContinuousLinearMap‖ * ‖xStar‖) := by
      rw [hdiff_vec]
      have h1 := (regMatrix Ahat μ)⁻¹.toEuclideanLin.toContinuousLinearMap.le_opNorm
        ((A - Ahat).toEuclideanLin xStar)
      have h2 := (A - Ahat).toEuclideanLin.toContinuousLinearMap.le_opNorm xStar
      have h3 := opNorm_regMatrix_inv_le hAhat_psd hμ
      exact h1.trans (mul_le_mul h3 h2 (norm_nonneg _) (inv_nonneg.mpr hμ.le))
    by_cases hx0 : ‖xStar‖ = 0
    · rw [hx0, div_zero]
      exact div_nonneg (norm_nonneg _) hμ.le
    · have hx_pos : 0 < ‖xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      rw [div_le_iff₀ hx_pos]
      calc ‖(regMatrix Ahat μ)⁻¹.toEuclideanLin b - xStar‖
          ≤ μ⁻¹ * (‖(A - Ahat).toEuclideanLin.toContinuousLinearMap‖ * ‖xStar‖) := hnorm_diff
        _ = ‖(A - Ahat).toEuclideanLin.toContinuousLinearMap‖ / μ * ‖xStar‖ := by
            rw [div_eq_mul_inv]; ring
  have hmeas_lhs : Measurable fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
      ‖(regMatrix (nystromApprox A Ω) μ)⁻¹.toEuclideanLin b - xStar‖ / ‖xStar‖ := by
    have heval : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin b :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) b).continuous.comp
        Matrix.continuous_toEuclideanCLM
    exact ((continuous_norm.comp (heval.sub continuous_const)).div_const _).measurable.comp
      (measurable_regMatrix_inv_nystromApprox A μ)
  have hint_rhs : Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
      ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ / μ) ν :=
    (integrable_opNorm_sub_nystromApprox_aux hA).div_const μ
  have hint_lhs : Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
      ‖(regMatrix (nystromApprox A Ω) μ)⁻¹.toEuclideanLin b - xStar‖ / ‖xStar‖) ν :=
    hint_rhs.mono' hmeas_lhs.aestronglyMeasurable
      (ae_of_all _ fun Ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt Ω)
  have hlt := nysExpBound_effDim_lt_26 hA (mul_pos hε hμ)
  calc ∫ Ω, ‖(regMatrix (nystromApprox A Ω) μ)⁻¹.toEuclideanLin b - xStar‖ / ‖xStar‖ ∂ν
      ≤ ∫ Ω, ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ / μ ∂ν :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (∫ Ω, ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ ∂ν) / μ :=
        integral_div μ _
    _ ≤ (26 * (ε * μ)) / μ := div_le_div_of_nonneg_right hlt.le hμ.le
    _ = 26 * ε := by field_simp [hμ.ne']

end MainBounds

end Papers.arxiv_2110_02820
