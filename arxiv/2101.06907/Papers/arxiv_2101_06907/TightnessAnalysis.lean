module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sissi Xiaoxiao Wu, Sherry Xue-Ying Ni,
   Jiaying Li, Anthony Man-Cho So, "Quartic Perturbation-based Outage-constrained Robust Design
   in Two-hop One-way Relay Networks", arXiv:2101.06907 (v1), https://arxiv.org/abs/2101.06907.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.GaussianQuadraticBernstein
public import Papers.arxiv_2101_06907.MomentTheorem

import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Relative Tightness Analysis of Moment and Bernstein Safe Approximations

Section V (`\label{sec:5}`, `\label{thm:2}`, Eqs. `(21)`–`(26)`) of `arXiv:2101.06907v1`:
comparison of the second-order moment safe approximation and the Wang–So–Chang–Ma Bernstein-type
safe approximation for Gaussian quadratic-plus-linear chance constraints
$\Pr(\xi^T A \xi + a^T \xi \ge t) \le \rho$ under $\xi \sim \mathcal{N}(0, I_m)$, including exact
coordinate moments up to degree 4, exact second moment
$\mathbb{E}[(\xi^T A \xi + a^T \xi)^2] = \|a\|_2^2 + 2\,\mathrm{tr}(A^2) + (\mathrm{tr}(A))^2$
and its off-diagonal comparison with `\label{eq:mom-quad}`, safety of `IsQuadMomentFeasible` and
`IsQuadBernsteinFeasible`, relative tightness on $(\exp(-8), 0.00045)$
(`thm2_moment_implies_bernstein`), and strict conservatism witness
`exists_quadBernstein_not_quadMoment`.

## Main declarations

* Form and moments: `Papers.«arxiv-2101.06907».gaussQuadLin`,
  `Papers.«arxiv-2101.06907».gaussQuadLin_eq_sum`,
  `Papers.«arxiv-2101.06907».integral_eval_mul_stdGaussian`,
  `Papers.«arxiv-2101.06907».integral_eval_mul_mul_stdGaussian`,
  `Papers.«arxiv-2101.06907».integral_eval_mul_mul_mul_stdGaussian`,
  `Papers.«arxiv-2101.06907».integral_gaussQuadLin_sq`,
  `Papers.«arxiv-2101.06907».integral_gaussQuadLin_sq_eq_paper_display_add_offDiag`,
  `Papers.«arxiv-2101.06907».paper_display_le_integral_gaussQuadLin_sq`,
  `Papers.«arxiv-2101.06907».paper_display_eq_integral_gaussQuadLin_sq_iff`.
* Feasibility, tightness, and witnesses: `Papers.«arxiv-2101.06907».IsQuadMomentFeasible`,
  `Papers.«arxiv-2101.06907».IsQuadMomentFeasible.safe`,
  `Papers.«arxiv-2101.06907».IsQuadMomentFeasible.safe_of_ne_zero`,
  `Papers.«arxiv-2101.06907».IsQuadBernsteinFeasible`,
  `Papers.«arxiv-2101.06907».IsQuadBernsteinFeasible.safe`,
  `Papers.«arxiv-2101.06907».IsQuadBernsteinFeasible.safe_of_ne_zero`,
  `Papers.«arxiv-2101.06907».two_mul_sqrt_log_inv_le`,
  `Papers.«arxiv-2101.06907».two_mul_log_inv_le`,
  `Papers.«arxiv-2101.06907».moment_feasible_ge_bernstein_surrogate`,
  `Papers.«arxiv-2101.06907».thm2_moment_implies_bernstein`,
  `Papers.«arxiv-2101.06907».thm2_moment_implies_exists_bernstein`,
  `Papers.«arxiv-2101.06907».exists_quadMoment_and_bernstein_witness`,
  `Papers.«arxiv-2101.06907».exists_quadBernstein_not_quadMoment`.

## Source correspondence

* `Outage_Constrained_BF.tex` (`\label{sec:5}`, `\label{thm:2}`,
  `\label{eq:ch-quad}`, `\label{eq:mom-quad}`, `\label{eq:bern-quad}`, `\label{eq:norm-1}`,
  `\label{eq:norm-2}`, `\label{eq:eps-bd-1}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06907

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Gaussian quadratic-plus-linear form and exact second moment -/

/-- General Gaussian quadratic-plus-linear polynomial `Q(ξ) = ξᵀ A ξ + aᵀ ξ` on
`EuclideanSpace ℝ (Fin m)` (`\label{sec:5}`). -/
def gaussQuadLin {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (a ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪ξ, A.toEuclideanLin ξ⟫ + ⟪a, ξ⟫

@[simp]
theorem gaussQuadLin_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (a ξ : EuclideanSpace ℝ (Fin m)) :
    gaussQuadLin A a ξ = ⟪ξ, A.toEuclideanLin ξ⟫ + ⟪a, ξ⟫ := by rfl

/-- Coordinate expansion `Q(ξ) = ∑ i, ξ_i a_i + ∑ i, ∑ j, ξ_i ξ_j A_{i,j}` matching the opening
display of `\label{sec:5}`. -/
theorem gaussQuadLin_eq_sum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (a ξ : EuclideanSpace ℝ (Fin m)) :
    gaussQuadLin A a ξ =
      (∑ i : Fin m, ξ i * a i) + ∑ i : Fin m, ∑ j : Fin m, ξ i * ξ j * A i j := by
  rw [gaussQuadLin_apply, add_comm, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  have hAξ : (A.toEuclideanLin ξ).ofLp = A *ᵥ ξ.ofLp := rfl
  rw [hAξ]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_prod_proj_stdGaussian {m k : ℕ} (idx : Fin k → Fin m) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin m) ↦ ∏ r : Fin k, ξ (idx r))
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  rw [← multivariateGaussian_zero_one]
  simpa using IsGaussian.integrable_prod_clm
    (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ))
    (Finset.univ : Finset (Fin k)) (fun r ↦ EuclideanSpace.proj (idx r)) 0

private lemma integrable_mul_stdGaussian {m : ℕ} (i j : Fin m) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin m) ↦ ξ i * ξ j)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
  (integrable_prod_proj_stdGaussian ![i, j]).congr (.of_forall fun _ ↦ by simp [Fin.prod_univ_two])

private lemma integrable_mul4_stdGaussian {m : ℕ} (i j k l : Fin m) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin m) ↦ ξ i * ξ j * ξ k * ξ l)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  refine (integrable_prod_proj_stdGaussian ![i, j, k, l]).congr (.of_forall fun _ ↦ ?_)
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_fin_one, mul_one]
  ring

private lemma map_neg_stdGaussian (m : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).map
        (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))) =
      stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := LinearIsometryEquiv.neg ℝ
  let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) := EuclideanSpace.basisFun (Fin m) ℝ
  conv_rhs => rw [stdGaussian_eq_map_pi_orthonormalBasis (b.map e)]
  conv_lhs => rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  rw [Measure.map_map e.continuous.measurable (by fun_prop)]
  congr 1; ext y; simp [map_sum, map_smul]

private lemma integral_odd_stdGaussian_eq_zero {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg_cont : Continuous g) (hodd : ∀ ξ, g (-ξ) = -g ξ) :
    ∫ ξ : EuclideanSpace ℝ (Fin m), g ξ ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = 0 := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := LinearIsometryEquiv.neg ℝ
  have hmap : ∫ ξ, g ξ ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
      ∫ ξ, g (e ξ) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
    conv_lhs => rw [← map_neg_stdGaussian m]
    rw [integral_map e.continuous.aemeasurable hg_cont.aestronglyMeasurable]
  have hneg : ∫ ξ, g (e ξ) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
      -∫ ξ, g ξ ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
    rw [show (fun ξ ↦ g (e ξ)) = fun ξ ↦ -g ξ from funext hodd, integral_neg]
  linarith

/-- Fourth mixed coordinate moment of `ξ ~ N(0, I_m)`:
`𝔼[ξ_i ξ_j ξ_k ξ_l] = δ_{ij} δ_{kl} + δ_{ik} δ_{jl} + δ_{il} δ_{jk}` (`\label{sec:5}`). -/
theorem integral_eval_mul_mul_mul_stdGaussian {m : ℕ} (i j k l : Fin m) :
    (∫ ξ : EuclideanSpace ℝ (Fin m), ξ i * ξ j * ξ k * ξ l
      ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
      (1 : Matrix (Fin m) (Fin m) ℝ) i j * (1 : Matrix (Fin m) (Fin m) ℝ) k l +
        (1 : Matrix (Fin m) (Fin m) ℝ) i k * (1 : Matrix (Fin m) (Fin m) ℝ) j l +
        (1 : Matrix (Fin m) (Fin m) ℝ) i l * (1 : Matrix (Fin m) (Fin m) ℝ) j k := by
  rw [← multivariateGaussian_zero_one]
  exact TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian Matrix.PosSemidef.one i j k l

/-- Third mixed coordinate moment of `ξ ~ N(0, I_m)`: `𝔼[ξ_i ξ_j ξ_k] = 0` (`\label{sec:5}`). -/
theorem integral_eval_mul_mul_stdGaussian {m : ℕ} (i j k : Fin m) :
    (∫ ξ : EuclideanSpace ℝ (Fin m), ξ i * ξ j * ξ k
      ∂stdGaussian (EuclideanSpace ℝ (Fin m))) = 0 :=
  integral_odd_stdGaussian_eq_zero (by fun_prop) fun ξ ↦ by simp only [PiLp.neg_apply]; ring

/-- Second mixed coordinate moment of `ξ ~ N(0, I_m)`: `𝔼[ξ_i ξ_j] = δ_{ij}` (`\label{sec:5}`). -/
theorem integral_eval_mul_stdGaussian {m : ℕ} (i j : Fin m) :
    (∫ ξ : EuclideanSpace ℝ (Fin m), ξ i * ξ j
      ∂stdGaussian (EuclideanSpace ℝ (Fin m))) = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (1 : Matrix (Fin m) (Fin m) ℝ)
  rw [← multivariateGaussian_zero_one]
  have hcov : covariance (fun x : EuclideanSpace ℝ (Fin m) ↦ x.ofLp i)
      (fun x : EuclideanSpace ℝ (Fin m) ↦ x.ofLp j) ν = (1 : Matrix (Fin m) (Fin m) ℝ) i j :=
    covariance_eval_multivariateGaussian Matrix.PosSemidef.one i j
  have hmem (r : Fin m) : MemLp (fun x : EuclideanSpace ℝ (Fin m) ↦ x.ofLp r) 2 ν :=
    IsGaussian.memLp_dual ν (EuclideanSpace.proj r) 2 (by simp)
  have hmean (r : Fin m) : ∫ x : EuclideanSpace ℝ (Fin m), x.ofLp r ∂ν = 0 := by
    simpa [ν] using TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin m)) (1 : Matrix (Fin m) (Fin m) ℝ) r
  rw [covariance_eq_sub (hmem i) (hmem j), hmean i, hmean j, zero_mul, sub_zero] at hcov
  exact hcov

private lemma integral_fintype_sum_const_mul {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {μ : Measure Ω} (c : α → ℝ) (f : α → Ω → ℝ) (hf : ∀ a, Integrable (f a) μ) :
    (∫ ω, ∑ a : α, c a * f a ω ∂μ) = ∑ a : α, c a * ∫ ω, f a ω ∂μ := by
  rw [integral_finsetSum Finset.univ fun a _ ↦ (hf a).const_mul (c a)]
  exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul (c a) (f a)

/-- Exact second moment of a symmetric Gaussian quadratic-plus-linear form under `ξ ~ N(0, I_m)`:
`𝔼[(ξᵀ A ξ + aᵀ ξ)^2] = ‖a‖^2 + 2 tr(A^2) + (tr A)^2` (`\label{sec:5}`). -/
theorem integral_gaussQuadLin_sq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (a : EuclideanSpace ℝ (Fin m)) :
    (∫ ξ : EuclideanSpace ℝ (Fin m), (gaussQuadLin A a ξ) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ‖a‖ ^ 2 + 2 * (A * A).trace + A.trace ^ 2 := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin m))
  let qFn : EuclideanSpace ℝ (Fin m) → ℝ := fun ξ ↦ ⟪ξ, A.toEuclideanLin ξ⟫
  let lFn : EuclideanSpace ℝ (Fin m) → ℝ := fun ξ ↦ ⟪a, ξ⟫
  have hsym (i j : Fin m) : A j i = A i j := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.eq i) j
  have hq_sum (ξ : EuclideanSpace ℝ (Fin m)) :
      qFn ξ = ∑ p : Fin m × Fin m, A p.1 p.2 * (ξ p.1 * ξ p.2) := by
    dsimp [qFn]
    rw [EuclideanSpace.inner_eq_star_dotProduct, Fintype.sum_prod_type]
    have hAξ : (A.toEuclideanLin ξ).ofLp = A *ᵥ ξ.ofLp := rfl
    rw [hAξ]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hl_sum (ξ : EuclideanSpace ℝ (Fin m)) : lFn ξ = ∑ i : Fin m, a i * ξ i := by
    dsimp [lFn]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hq2_eq : (fun ξ ↦ (qFn ξ) ^ 2) = fun ξ ↦
      ∑ p : (Fin m × Fin m) × (Fin m × Fin m),
        (A p.1.1 p.1.2 * A p.2.1 p.2.2) * (ξ p.1.1 * ξ p.1.2 * ξ p.2.1 * ξ p.2.2) := by
    ext ξ; rw [hq_sum ξ, sq, Finset.sum_mul]
    conv_rhs => rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hl2_eq : (fun ξ ↦ (lFn ξ) ^ 2) = fun ξ ↦
      ∑ p : Fin m × Fin m, (a p.1 * a p.2) * (ξ p.1 * ξ p.2) := by
    ext ξ; rw [hl_sum ξ, sq, Finset.sum_mul]
    conv_rhs => rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_q2 : Integrable (fun ξ ↦ (qFn ξ) ^ 2) μ := by
    rw [hq2_eq]
    exact integrable_finsetSum Finset.univ fun p _ ↦
      (integrable_mul4_stdGaussian p.1.1 p.1.2 p.2.1 p.2.2).const_mul _
  have hint_l2 : Integrable (fun ξ ↦ (lFn ξ) ^ 2) μ := by
    rw [hl2_eq]
    exact integrable_finsetSum Finset.univ fun p _ ↦
      (integrable_mul_stdGaussian p.1 p.2).const_mul _
  have hcont_ql : Continuous (fun ξ ↦ 2 * qFn ξ * lFn ξ) :=
    (continuous_const.mul
      (Continuous.inner continuous_id A.toEuclideanLin.toContinuousLinearMap.continuous)).mul
      (continuous_const.inner continuous_id)
  have hint_ql : Integrable (fun ξ ↦ 2 * qFn ξ * lFn ξ) μ := by
    have hdom : Integrable (fun ξ ↦ (qFn ξ) ^ 2 + (lFn ξ) ^ 2) μ := hint_q2.add hint_l2
    refine hdom.mono' hcont_ql.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    change ‖2 * qFn ξ * lFn ξ‖ ≤ (qFn ξ) ^ 2 + (lFn ξ) ^ 2; rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (qFn ξ - lFn ξ), sq_nonneg (qFn ξ + lFn ξ)]
  have hint_cross_zero : ∫ ξ, 2 * qFn ξ * lFn ξ ∂μ = 0 :=
    integral_odd_stdGaussian_eq_zero hcont_ql fun ξ ↦ by
      dsimp [qFn, lFn]; rw [map_neg, inner_neg_left, inner_neg_right, inner_neg_right]; ring
  have hint_l2_val : ∫ ξ, (lFn ξ) ^ 2 ∂μ = ‖a‖ ^ 2 := by
    rw [hl2_eq, integral_fintype_sum_const_mul (μ := μ) (fun p : Fin m × Fin m ↦ a p.1 * a p.2)
      (fun p (ξ : EuclideanSpace ℝ (Fin m)) ↦ ξ p.1 * ξ p.2)
      (fun p ↦ integrable_mul_stdGaussian p.1 p.2)]
    have hrw : (∑ p : Fin m × Fin m, a p.1 * a p.2 *
        ∫ ω : EuclideanSpace ℝ (Fin m), ω p.1 * ω p.2 ∂μ) =
        ∑ i : Fin m, ∑ j : Fin m, a i * a j * (1 : Matrix (Fin m) (Fin m) ℝ) i j :=
      (Finset.sum_congr rfl fun p _ ↦ by rw [integral_eval_mul_stdGaussian]).trans
        (Fintype.sum_prod_type _)
    dsimp only; rw [hrw, EuclideanSpace.norm_sq_eq]
    simp [Matrix.one_apply, Real.norm_eq_abs, sq]
  have hint_q2_val : ∫ ξ, (qFn ξ) ^ 2 ∂μ = 2 * (A * A).trace + A.trace ^ 2 := by
    rw [hq2_eq, integral_fintype_sum_const_mul (μ := μ)
      (fun p : (Fin m × Fin m) × (Fin m × Fin m) ↦ A p.1.1 p.1.2 * A p.2.1 p.2.2)
      (fun p (ξ : EuclideanSpace ℝ (Fin m)) ↦ ξ p.1.1 * ξ p.1.2 * ξ p.2.1 * ξ p.2.2)
      (fun p ↦ integrable_mul4_stdGaussian p.1.1 p.1.2 p.2.1 p.2.2)]
    have expand4 (g : Fin m → Fin m → Fin m → Fin m → ℝ) :
        (∑ p : (Fin m × Fin m) × (Fin m × Fin m), g p.1.1 p.1.2 p.2.1 p.2.2) =
          ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, g i j k l :=
      (Fintype.sum_prod_type _).trans <| (Fintype.sum_prod_type _).trans <|
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
    have hrw : (∑ p : (Fin m × Fin m) × (Fin m × Fin m), (A p.1.1 p.1.2 * A p.2.1 p.2.2) *
        ∫ ω : EuclideanSpace ℝ (Fin m), ω p.1.1 * ω p.1.2 * ω p.2.1 * ω p.2.2 ∂μ) =
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, (A i j * A k l) *
          ((1 : Matrix (Fin m) (Fin m) ℝ) i j * (1 : Matrix (Fin m) (Fin m) ℝ) k l +
            (1 : Matrix (Fin m) (Fin m) ℝ) i k * (1 : Matrix (Fin m) (Fin m) ℝ) j l +
            (1 : Matrix (Fin m) (Fin m) ℝ) i l * (1 : Matrix (Fin m) (Fin m) ℝ) j k) :=
      (Finset.sum_congr rfl fun p _ ↦ by rw [integral_eval_mul_mul_mul_stdGaussian]).trans
        (expand4 _)
    dsimp only; rw [hrw]
    have hsplit : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, (A i j * A k l) *
          ((1 : Matrix (Fin m) (Fin m) ℝ) i j * (1 : Matrix (Fin m) (Fin m) ℝ) k l +
            (1 : Matrix (Fin m) (Fin m) ℝ) i k * (1 : Matrix (Fin m) (Fin m) ℝ) j l +
            (1 : Matrix (Fin m) (Fin m) ℝ) i l * (1 : Matrix (Fin m) (Fin m) ℝ) j k)) =
        (∑ i : Fin m, ∑ k : Fin m, A i i * A k k) +
          (∑ i : Fin m, ∑ j : Fin m, A i j * A i j) + ∑ i : Fin m, ∑ j : Fin m, A i j * A j i := by
      simp only [Matrix.one_apply, mul_add, Finset.sum_add_distrib]
      refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
      · exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_ite_eq, Finset.mem_univ]
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp [Finset.sum_ite_eq, Finset.mem_univ]
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp [Finset.sum_ite_eq, Finset.mem_univ]
    have htr1 : ∑ i : Fin m, ∑ k : Fin m, A i i * A k k = A.trace ^ 2 := by
      rw [sq, Matrix.trace, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]; rfl
    have htr2 : ∑ i : Fin m, ∑ j : Fin m, A i j * A i j = (A * A).trace := by
      rw [hA.trace_mul_self_eq_sum_sq]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    have htr3 : ∑ i : Fin m, ∑ j : Fin m, A i j * A j i = (A * A).trace := by
      rw [hA.trace_mul_self_eq_sum_sq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym i j, sq]
    rw [hsplit, htr1, htr2, htr3]; ring
  calc ∫ ξ, (gaussQuadLin A a ξ) ^ 2 ∂μ
      = ∫ ξ, ((lFn ξ) ^ 2 + (qFn ξ) ^ 2) + (2 * qFn ξ * lFn ξ) ∂μ :=
        integral_congr_ae (.of_forall fun ξ ↦ by dsimp [gaussQuadLin, qFn, lFn]; ring)
    _ = (∫ ξ, (lFn ξ) ^ 2 ∂μ) + (∫ ξ, (qFn ξ) ^ 2 ∂μ) + ∫ ξ, 2 * qFn ξ * lFn ξ ∂μ :=
        (integral_add (f := fun ξ ↦ (lFn ξ) ^ 2 + (qFn ξ) ^ 2) (hint_l2.add hint_q2) hint_ql).trans
          (congrArg (· + _) (integral_add hint_l2 hint_q2))
    _ = ‖a‖ ^ 2 + 2 * (A * A).trace + A.trace ^ 2 := by
        rw [hint_l2_val, hint_q2_val, hint_cross_zero]; ring

/-- Exact off-diagonal decomposition comparing `𝔼[Q(ξ)^2]` with the expression in
`\label{eq:mom-quad}`: the difference equals `∑ i, ∑ j ∈ univ.erase i, A i j ^ 2`. -/
theorem integral_gaussQuadLin_sq_eq_paper_display_add_offDiag {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (a : EuclideanSpace ℝ (Fin m)) :
    (∫ ξ : EuclideanSpace ℝ (Fin m), (gaussQuadLin A a ξ) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
      (‖a‖ ^ 2 + (A * A).trace + A.trace ^ 2 + ∑ i : Fin m, A i i ^ 2) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, A i j ^ 2 := by
  rw [integral_gaussQuadLin_sq hA a]
  have hdecomp : (A * A).trace =
      (∑ i : Fin m, A i i ^ 2) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, A i j ^ 2 := by
    rw [hA.trace_mul_self_eq_sum_sq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      (Finset.add_sum_erase Finset.univ (fun j ↦ A i j ^ 2) (Finset.mem_univ i)).symm
  linarith

/-- Lower bound comparing `𝔼[Q(ξ)^2]` against the display in `\label{eq:mom-quad}` (line 744). -/
theorem paper_display_le_integral_gaussQuadLin_sq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (a : EuclideanSpace ℝ (Fin m)) :
    ‖a‖ ^ 2 + (A * A).trace + A.trace ^ 2 + (∑ i : Fin m, A i i ^ 2) ≤
      ∫ ξ : EuclideanSpace ℝ (Fin m), (gaussQuadLin A a ξ) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  rw [integral_gaussQuadLin_sq_eq_paper_display_add_offDiag hA a]
  have hoff : 0 ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma sum_offDiag_sq_eq_zero_iff {m : ℕ} (B : Fin m → Fin m → ℝ) :
    (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, B i j ^ 2) = 0 ↔
      ∀ i j : Fin m, i ≠ j → B i j = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro hall i j hij
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hall i (Finset.mem_univ i))
    exact sq_eq_zero_iff.mp (hi j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩))
  · intro hdiag i _
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [hdiag i j (Finset.mem_erase.mp hj).1.symm, sq, mul_zero]

/-- The display in `\label{eq:mom-quad}` agrees with `𝔼[Q(ξ)^2]` if and only if `A` is diagonal. -/
theorem paper_display_eq_integral_gaussQuadLin_sq_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (a : EuclideanSpace ℝ (Fin m)) :
    ‖a‖ ^ 2 + (A * A).trace + A.trace ^ 2 + (∑ i : Fin m, A i i ^ 2) =
        (∫ ξ : EuclideanSpace ℝ (Fin m), (gaussQuadLin A a ξ) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ↔
      ∀ i j : Fin m, i ≠ j → A i j = 0 := by
  rw [integral_gaussQuadLin_sq_eq_paper_display_add_offDiag hA a]
  refine ⟨fun heq ↦ (sum_offDiag_sq_eq_zero_iff fun i j ↦ A i j).mp (by linarith), fun hdiag ↦ ?_⟩
  have hz := (sum_offDiag_sq_eq_zero_iff fun i j ↦ A i j).mpr hdiag
  linarith

/-! ### 2. Safe-approximation feasibility predicates and chance-constraint safety -/

/-- Moment inequality-based safe approximation predicate `c(ρ) √(𝔼[Q(ξ)^2]) ≤ t`
for the Gaussian quadratic chance constraint `Pr(Q(ξ) ≥ t) ≤ ρ` (`\label{thm:2}`). -/
def IsQuadMomentFeasible {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (a : EuclideanSpace ℝ (Fin m)) (rho t : ℝ) : Prop :=
  cRho rho * Real.sqrt
    (∫ ξ : EuclideanSpace ℝ (Fin m), (gaussQuadLin A a ξ) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ≤ t

@[simp]
theorem isQuadMomentFeasible_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (a : EuclideanSpace ℝ (Fin m)) (rho t : ℝ) :
    IsQuadMomentFeasible A a rho t ↔
      cRho rho * Real.sqrt
        (∫ ξ : EuclideanSpace ℝ (Fin m), (gaussQuadLin A a ξ) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ≤ t := by rfl

/-- Bernstein-type inequality-based safe approximation predicate for `Pr(Q(ξ) ≥ t) ≤ ρ`
(`\label{thm:2}`, with identity matrix on `Fin m`). -/
def IsQuadBernsteinFeasible {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (a : EuclideanSpace ℝ (Fin m)) (rho t lam delta : ℝ) : Prop :=
  0 ≤ lam ∧
    (lam • (1 : Matrix (Fin m) (Fin m) ℝ) - A).PosSemidef ∧
    Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) ≤ delta ∧
    0 ≤ -A.trace - 2 * Real.sqrt (Real.log (1 / rho)) * delta + 2 * Real.log rho * lam + t

@[simp]
theorem isQuadBernsteinFeasible_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (a : EuclideanSpace ℝ (Fin m)) (rho t lam delta : ℝ) :
    IsQuadBernsteinFeasible A a rho t lam delta ↔
      0 ≤ lam ∧
        (lam • (1 : Matrix (Fin m) (Fin m) ℝ) - A).PosSemidef ∧
        Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) ≤ delta ∧
        0 ≤ -A.trace - 2 * Real.sqrt (Real.log (1 / rho)) * delta +
          2 * Real.log rho * lam + t := by rfl

private def quadChaosModel {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (a : EuclideanSpace ℝ (Fin m)) (t : ℝ) : QuarticChaosModel 0 m where
  a0 := AffineMap.const ℝ (Fin 0 → ℂ) (t : ℂ)
  aS
    | Sum.inl () => AffineMap.const ℝ (Fin 0 → ℂ) 0
    | Sum.inr (Sum.inl i) => AffineMap.const ℝ (Fin 0 → ℂ) (a i : ℂ)
    | Sum.inr (Sum.inr (Sum.inl j)) => AffineMap.const ℝ (Fin 0 → ℂ) (A j.1 j.2 : ℂ)
    | Sum.inr (Sum.inr (Sum.inr _)) => AffineMap.const ℝ (Fin 0 → ℂ) 0

private lemma quadChaosModel_fBarComplex {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (a : EuclideanSpace ℝ (Fin m)) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    (quadChaosModel A a t).fBarComplex 0 ξ.ofLp = (gaussQuadLin A a ξ : ℂ) := by
  rw [QuarticChaosModel.fBarComplex_def, gaussQuadLin_eq_sum]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, quadChaosModel, AffineMap.const_apply,
    chaosMonomial_deg1, chaosMonomial_deg2, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Chance-constraint safety of `IsQuadMomentFeasible`: for any `ρ > 0` and `t > 0`,
`IsQuadMomentFeasible A a ρ t` implies `Pr(Q(ξ) ≥ t) ≤ ρ` (`\label{thm:2}`). -/
theorem IsQuadMomentFeasible.safe {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {a : EuclideanSpace ℝ (Fin m)} {rho t : ℝ}
    (hfeas : IsQuadMomentFeasible A a rho t) (hrho : 0 < rho) (ht : 0 < t) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).real
      {ξ : EuclideanSpace ℝ (Fin m) | t ≤ gaussQuadLin A a ξ} ≤ rho := by
  let model := quadChaosModel A a t
  have hfbar (ξ : Fin m → ℝ) :
      model.fBarComplex 0 ξ = (gaussQuadLin A a (WithLp.toLp 2 ξ) : ℂ) :=
    quadChaosModel_fBarComplex A a t (WithLp.toLp 2 ξ)
  have hfbar_im (ξ : Fin m → ℝ) : (model.fBarComplex 0 ξ).im = 0 := by
    rw [hfbar]; exact Complex.ofReal_im _
  have hf_im (ξ : Fin m → ℝ) : (model.fComplex 0 ξ).im = 0 := by
    rw [QuarticChaosModel.fComplex_def, Complex.add_im, Complex.neg_im, hfbar_im ξ, add_zero]
    simp [model, quadChaosModel]
  have hl2 := (thm1_part_b_repaired model).2 0 hfbar_im
  have hl2_eq : ‖WithLp.toLp 2 ((CFC.sqrt model.UMean) *ᵥ (model.vVec 0).ofLp)‖ =
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin m), (gaussQuadLin A a ξ) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← hl2]
    congr 1
    exact integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only; rw [quadChaosModel_fBarComplex, Complex.ofReal_re, sq_abs])
  have hsafe := thm1_soc_safe_repaired model (x := 0) hrho
    (by simpa [model, quadChaosModel] using ht) hf_im
    (by rw [hl2_eq]; simpa [model, quadChaosModel] using hfeas)
  refine (measureReal_mono fun ξ hξ ↦ ?_).trans hsafe
  simp only [Set.mem_ofPred_eq] at hξ ⊢
  rw [QuarticChaosModel.fComplex_def, Complex.add_re, Complex.neg_re]
  have hre : (model.fBarComplex 0 ξ.ofLp).re = gaussQuadLin A a ξ := by
    dsimp [model]; rw [quadChaosModel_fBarComplex, Complex.ofReal_re]
  have ha0 : (model.a0 0).re = t := by simp [model, quadChaosModel]
  linarith

private lemma rad_pos_of_ne_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {a : EuclideanSpace ℝ (Fin m)} (hne : A ≠ 0 ∨ a ≠ 0) :
    0 < (A * A).trace + ‖a‖ ^ 2 / 2 := by
  rcases hne with hA0 | ha0
  · have hex : ∃ i j : Fin m, A i j ≠ 0 := by by_contra! hall; exact hA0 (Matrix.ext hall)
    rcases hex with ⟨i, j, hij⟩
    have hj_le : A i j ^ 2 ≤ ∑ l : Fin m, A i l ^ 2 :=
      Finset.single_le_sum (fun l _ ↦ sq_nonneg (A i l)) (Finset.mem_univ j)
    have hi_le : ∑ l : Fin m, A i l ^ 2 ≤ (A * A).trace := by
      rw [hA.trace_mul_self_eq_sum_sq]
      exact Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg (A k l))
        (Finset.mem_univ i)
    linarith [(sq_pos_of_ne_zero hij).trans_le (hj_le.trans hi_le), sq_nonneg ‖a‖]
  · linarith [sq_pos_of_pos (norm_pos_iff.mpr ha0), hA.trace_mul_self_nonneg]

/-- Whenever `(A, a) ≠ (0, 0)` with `A` symmetric and `ρ > 0`, moment feasibility automatically
forces `0 < t`, so `Pr(Q(ξ) ≥ t) ≤ ρ` holds without an external `0 < t` hypothesis. -/
theorem IsQuadMomentFeasible.safe_of_ne_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {a : EuclideanSpace ℝ (Fin m)} {rho t : ℝ}
    (hfeas : IsQuadMomentFeasible A a rho t) (hrho : 0 < rho) (hne : A ≠ 0 ∨ a ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).real
      {ξ : EuclideanSpace ℝ (Fin m) | t ≤ gaussQuadLin A a ξ} ≤ rho := by
  refine hfeas.safe hrho ((mul_pos (cRho_pos hrho) (Real.sqrt_pos.mpr ?_)).trans_le hfeas)
  rw [integral_gaussQuadLin_sq hA a]
  linarith [rad_pos_of_ne_zero hA hne, hA.trace_mul_self_nonneg, sq_nonneg ‖a‖, sq_nonneg A.trace]

/-- Chance-constraint safety of `IsQuadBernsteinFeasible`: for symmetric `A`, `0 < ρ ≤ 1`, and
`0 < δ ∨ 0 < λ`, Bernstein feasibility implies `Pr(Q(ξ) ≥ t) ≤ ρ` (`\label{thm:2}`). -/
theorem IsQuadBernsteinFeasible.safe {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {a : EuclideanSpace ℝ (Fin m)} {rho t lam delta : ℝ}
    (hfeas : IsQuadBernsteinFeasible A a rho t lam delta)
    (hrho0 : 0 < rho) (hrho1 : rho ≤ 1) (hpos : 0 < delta ∨ 0 < lam) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).real
      {ξ : EuclideanSpace ℝ (Fin m) | t ≤ gaussQuadLin A a ξ} ≤ rho := by
  rcases hfeas with ⟨hlam0, hpsd, hdelta, hineq⟩
  exact ProbabilityTheory.measureReal_quadForm_add_inner_ge_quantile_le
    hA a hrho0 hrho1 hlam0 hpsd hdelta hpos (by linarith)

/-- Whenever `(A, a) ≠ (0, 0)` with `A` symmetric and `0 < ρ ≤ 1`, Bernstein feasibility
automatically forces `0 < δ`, giving `Pr(Q(ξ) ≥ t) ≤ ρ`. -/
theorem IsQuadBernsteinFeasible.safe_of_ne_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {a : EuclideanSpace ℝ (Fin m)} {rho t lam delta : ℝ}
    (hfeas : IsQuadBernsteinFeasible A a rho t lam delta)
    (hrho0 : 0 < rho) (hrho1 : rho ≤ 1) (hne : A ≠ 0 ∨ a ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).real
      {ξ : EuclideanSpace ℝ (Fin m) | t ≤ gaussQuadLin A a ξ} ≤ rho :=
  hfeas.safe hA hrho0 hrho1 (Or.inl ((Real.sqrt_pos.mpr (rad_pos_of_ne_zero hA hne)).trans_le
    hfeas.2.2.1))

/-! ### 3. Analytical bounds on `(0, 9 / 20000)` and Theorem 2 (`\label{thm:2}`) -/

private lemma two_thousand_four_hundred_one_le_exp_eight : (2401 : ℝ) ≤ Real.exp 8 := by
  have h7 : (7 : ℝ) ≤ Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
    have heval : (∑ i ∈ Finset.range 5, (2 : ℝ) ^ i / (i.factorial : ℝ)) = 7 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  rw [show (8 : ℝ) = ((4 : ℕ) : ℝ) * 2 by norm_num, Real.exp_nat_mul,
    show (2401 : ℝ) = 7 ^ 4 by norm_num]
  exact pow_le_pow_left₀ (by norm_num) h7 4

private lemma exp_neg_eight_lt_eleven_div_25000 : Real.exp (-8) < 11 / 25000 := by
  have hexp8 : (25000 / 11 : ℝ) < Real.exp 8 :=
    lt_of_lt_of_le (by norm_num) two_thousand_four_hundred_one_le_exp_eight
  rw [Real.exp_neg]
  exact (inv_strictAnti₀ (by norm_num) hexp8).trans_eq (by norm_num)

private lemma log_inv_calibration_bounds {rho : ℝ} (hrho0 : 0 < rho) (hrho_ub : rho < 9 / 20000) :
    0 ≤ Real.log (1 / rho) ∧
      192 * Real.log (1 / rho) ≤ 1 / rho ∧
      64 * (Real.log (1 / rho)) ^ 2 ≤ 3 * (1 / rho) := by
  set u : ℝ := 1 / rho
  have hu_gt : 20000 / 9 < u := by dsimp [u]; rw [div_lt_div_iff₀ (by norm_num) hrho0]; linarith
  have hu_pos : 0 < u := by linarith
  set s : ℝ := Real.log u - Real.log (20000 / 9)
  have hs_pos : 0 < s := sub_pos.mpr (Real.log_lt_log (by norm_num) hu_gt)
  have hL0_lt : Real.log (20000 / 9) < 8 :=
    (Real.log_lt_log (by norm_num)
      (lt_of_lt_of_le (by norm_num) two_thousand_four_hundred_one_le_exp_eight)).trans_eq
      (Real.log_exp 8)
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlog_lt : Real.log u < 8 + s := by dsimp [s]; linarith
  have hu_eq : u = (20000 / 9) * Real.exp s := by
    dsimp [s]; rw [Real.exp_sub, Real.exp_log hu_pos, Real.exp_log (by norm_num)]; ring
  have hexp_s : 1 + s + s ^ 2 / 2 ≤ Real.exp s := by
    have hsum := Real.sum_le_exp_of_nonneg hs_pos.le 3
    have heval : (∑ i ∈ Finset.range 3, s ^ i / (i.factorial : ℝ)) = 1 + s + s ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hu_lb : (20000 / 9) * (1 + s + s ^ 2 / 2) ≤ u := by
    rw [hu_eq]; exact mul_le_mul_of_nonneg_left hexp_s (by norm_num)
  have hsq_lt : (Real.log u) ^ 2 ≤ (8 + s) ^ 2 := by nlinarith
  exact ⟨hlog_nn, by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩

/-- First calibration inequality in the proof of `\label{thm:2}` (line 766): for every
`0 < ρ < 9 / 20000` (`0.00045`), `2 √(ln(1 / ρ)) ≤ 1 / (4 √(3 ρ))`. -/
theorem two_mul_sqrt_log_inv_le {rho : ℝ} (hrho0 : 0 < rho) (hrho_ub : rho < 9 / 20000) :
    2 * Real.sqrt (Real.log (1 / rho)) ≤ 1 / (4 * Real.sqrt (3 * rho)) := by
  obtain ⟨hlog_nn, h192, _⟩ := log_inv_calibration_bounds hrho0 hrho_ub
  have hsq : (2 * Real.sqrt (Real.log (1 / rho))) ^ 2 ≤ (1 / (4 * Real.sqrt (3 * rho))) ^ 2 := by
    have hlhs : (2 * Real.sqrt (Real.log (1 / rho))) ^ 2 = 4 * Real.log (1 / rho) := by
      rw [mul_pow, Real.sq_sqrt hlog_nn]; ring
    have hrhs : (1 / (4 * Real.sqrt (3 * rho))) ^ 2 = (1 / rho) / 48 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hrho0.ne']; ring
    rw [hlhs, hrhs]; linarith
  exact (abs_le.mp ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))).2

/-- Second calibration inequality in the proof of `\label{thm:2}` (line 766): for every
`0 < ρ < 9 / 20000` (`0.00045`), `2 ln(1 / ρ) ≤ √3 / (4 √ρ)`. -/
theorem two_mul_log_inv_le {rho : ℝ} (hrho0 : 0 < rho) (hrho_ub : rho < 9 / 20000) :
    2 * Real.log (1 / rho) ≤ Real.sqrt 3 / (4 * Real.sqrt rho) := by
  obtain ⟨_, _, h64⟩ := log_inv_calibration_bounds hrho0 hrho_ub
  have hsq : (2 * Real.log (1 / rho)) ^ 2 ≤ (Real.sqrt 3 / (4 * Real.sqrt rho)) ^ 2 := by
    have hlhs : (2 * Real.log (1 / rho)) ^ 2 = 4 * (Real.log (1 / rho)) ^ 2 := by ring
    have hrhs : (Real.sqrt 3 / (4 * Real.sqrt rho)) ^ 2 = 3 * (1 / rho) / 16 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hrho0.le]
      field_simp [hrho0.ne']; ring
    rw [hlhs, hrhs]; linarith
  exact (abs_le.mp ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))).2

/-- Norm-comparison lower bound (`\label{eq:norm-1}`–`\label{eq:eps-bd-1}`): for symmetric `A` and
`ρ ∈ (exp(-8), 1 / 3]`, moment feasibility implies
`tr(A) + (1 / (4 √(3 ρ))) √(tr(A^2) + ‖a‖^2 / 2) + (√3 / (4 √ρ)) s^+(A) ≤ t`. -/
theorem moment_feasible_ge_bernstein_surrogate {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {a : EuclideanSpace ℝ (Fin m)} {rho t : ℝ}
    (hrho_gt : Real.exp (-8) < rho) (hrho_le : rho ≤ 1 / 3)
    (hfeas : IsQuadMomentFeasible A a rho t) :
    A.trace + (1 / (4 * Real.sqrt (3 * rho))) * Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) +
      (Real.sqrt 3 / (4 * Real.sqrt rho)) * hA.posPartMaxEigenvalue ≤ t := by
  have hrho0 : 0 < rho := (Real.exp_pos (-8)).trans hrho_gt
  have htr_nn : 0 ≤ (A * A).trace := hA.trace_mul_self_nonneg
  set F : ℝ := Real.sqrt (A * A).trace
  have hF_sq : F ^ 2 = (A * A).trace := Real.sq_sqrt htr_nn
  have hstep0 : (1 / Real.sqrt rho) * Real.sqrt (‖a‖ ^ 2 + (A * A).trace + A.trace ^ 2) ≤ t := by
    have hm := hfeas
    rw [isQuadMomentFeasible_iff, cRho_eq_inv_sqrt_of_gt hrho_gt,
      integral_gaussQuadLin_sq hA a] at hm
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)).trans hm
  have hnorm1 : (‖a‖ + F + |A.trace|) / Real.sqrt 3 ≤
      Real.sqrt (‖a‖ ^ 2 + (A * A).trace + A.trace ^ 2) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num)), (Real.sqrt_mul (by positivity) 3).symm,
      ← Real.sqrt_sq (by positivity : 0 ≤ ‖a‖ + F + |A.trace|)]
    rw [← hF_sq, ← sq_abs A.trace]
    exact Real.sqrt_le_sqrt
      (by nlinarith [sq_nonneg (‖a‖ - F), sq_nonneg (F - |A.trace|), sq_nonneg (|A.trace| - ‖a‖)])
  have hnorm2 : (1 / 4 : ℝ) * Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) + (3 / 4 : ℝ) * F ≤
      ‖a‖ + F := by
    have h1 : (1 / 4 : ℝ) * Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) ≤
        Real.sqrt ((1 / 16 : ℝ) * (A * A).trace + ‖a‖ ^ 2) := by
      rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
          rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖a‖])
    have h2 : Real.sqrt ((1 / 16 : ℝ) * (A * A).trace + ‖a‖ ^ 2) ≤ (1 / 4 : ℝ) * F + ‖a‖ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 4 : ℝ) * F + ‖a‖)]
      exact Real.sqrt_le_sqrt
        (by nlinarith [hF_sq, mul_nonneg (Real.sqrt_nonneg (A * A).trace) (norm_nonneg a)])
    linarith
  have htr_term : A.trace ≤ (1 / Real.sqrt (3 * rho)) * |A.trace| := by
    have hone_le : 1 ≤ 1 / Real.sqrt (3 * rho) :=
      one_le_one_div (Real.sqrt_pos.mpr (by positivity))
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith))
    exact (le_abs_self _).trans
      ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hone_le (abs_nonneg _)))
  have hsqrt_mul : Real.sqrt rho * Real.sqrt 3 = Real.sqrt (3 * rho) := by
    rw [← Real.sqrt_mul hrho0.le, mul_comm]
  have h3_div_sqrt3 : (3 : ℝ) / (4 * Real.sqrt (3 * rho)) = Real.sqrt 3 / (4 * Real.sqrt rho) := by
    rw [← hsqrt_mul, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -4 * Real.sqrt rho * (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  calc A.trace + (1 / (4 * Real.sqrt (3 * rho))) * Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) +
        (Real.sqrt 3 / (4 * Real.sqrt rho)) * hA.posPartMaxEigenvalue
      ≤ (1 / Real.sqrt (3 * rho)) * |A.trace| +
          (1 / (4 * Real.sqrt (3 * rho))) * Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) +
          ((3 : ℝ) / (4 * Real.sqrt (3 * rho))) * F := by
        rw [h3_div_sqrt3]
        exact add_le_add (add_le_add htr_term le_rfl)
          (mul_le_mul_of_nonneg_left hA.posPartMaxEigenvalue_le_frobenius (by positivity))
    _ = (1 / Real.sqrt (3 * rho)) *
          (((1 / 4 : ℝ) * Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) + (3 / 4 : ℝ) * F) +
            |A.trace|) := by ring
    _ ≤ (1 / Real.sqrt (3 * rho)) * ((‖a‖ + F) + |A.trace|) :=
        mul_le_mul_of_nonneg_left (add_le_add hnorm2 le_rfl) (by positivity)
    _ = (1 / Real.sqrt rho) * ((‖a‖ + F + |A.trace|) / Real.sqrt 3) := by
        rw [← hsqrt_mul]
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
          (Real.sqrt_pos.mpr hrho0).ne']
    _ ≤ (1 / Real.sqrt rho) * Real.sqrt (‖a‖ ^ 2 + (A * A).trace + A.trace ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm1 (by positivity)
    _ ≤ t := hstep0

/-- **Relative tightness of moment and Bernstein safe approximations** (`\label{thm:2}`):
for every `ρ ∈ (exp(-8), 9 / 20000)` (`9 / 20000 = 0.00045`) and every symmetric `A`, vector `a`,
and threshold `t`, if `(A, a, t)` satisfies `IsQuadMomentFeasible A a ρ t`, then it satisfies
`IsQuadBernsteinFeasible` with canonical parameters `λ = hA.posPartMaxEigenvalue` and
`δ = √(tr(A^2) + ‖a‖^2 / 2)`. -/
theorem thm2_moment_implies_bernstein {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {a : EuclideanSpace ℝ (Fin m)} {rho t : ℝ}
    (hrho : rho ∈ Set.Ioo (Real.exp (-8)) (9 / 20000))
    (hfeas : IsQuadMomentFeasible A a rho t) :
    IsQuadBernsteinFeasible A a rho t hA.posPartMaxEigenvalue
      (Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2)) := by
  rcases hrho with ⟨hrho_gt, hrho_lt⟩
  have hrho0 : 0 < rho := (Real.exp_pos (-8)).trans hrho_gt
  have hsurr := moment_feasible_ge_bernstein_surrogate hA hrho_gt (by linarith) hfeas
  set delta0 : ℝ := Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2)
  set lam0 : ℝ := hA.posPartMaxEigenvalue
  refine ⟨hA.posPartMaxEigenvalue_nonneg, hA.smul_one_sub_posSemidef_posPartMaxEigenvalue,
    le_rfl, ?_⟩
  have hterm1 := mul_le_mul_of_nonneg_right (two_mul_sqrt_log_inv_le hrho0 hrho_lt)
    (Real.sqrt_nonneg ((A * A).trace + ‖a‖ ^ 2 / 2))
  have hterm2 : -(2 * Real.log rho * lam0) ≤ (Real.sqrt 3 / (4 * Real.sqrt rho)) * lam0 := by
    rw [show -(2 * Real.log rho * lam0) = (2 * Real.log (1 / rho)) * lam0 by
      rw [one_div, Real.log_inv]; ring]
    exact mul_le_mul_of_nonneg_right (two_mul_log_inv_le hrho0 hrho_lt)
      hA.posPartMaxEigenvalue_nonneg
  linarith

/-- Existential formulation of `\label{thm:2}`: on `(exp(-8), 9 / 20000)`, every moment-feasible
triple `(A, a, t)` with symmetric `A` admits slack parameters `(λ, δ)` satisfying
`IsQuadBernsteinFeasible A a ρ t λ δ`. -/
theorem thm2_moment_implies_exists_bernstein {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {a : EuclideanSpace ℝ (Fin m)} {rho t : ℝ}
    (hrho : rho ∈ Set.Ioo (Real.exp (-8)) (9 / 20000))
    (hfeas : IsQuadMomentFeasible A a rho t) :
    ∃ lam delta : ℝ, IsQuadBernsteinFeasible A a rho t lam delta :=
  ⟨_, _, thm2_moment_implies_bernstein hA hrho hfeas⟩

/-! ### 4. Joint non-vacuity and strict conservatism witnesses -/

/-- Non-vacuity witness for `thm2_moment_implies_bernstein` on `m = 1` with nonzero `A` and
nonzero `a` at `ρ = 11 / 25000 ∈ (exp(-8), 9 / 20000)`, confirming joint satisfiability of all
hypotheses and chance-constraint safety `Pr(Q(ξ) ≥ t) ≤ ρ`. -/
theorem exists_quadMoment_and_bernstein_witness :
    let rho : ℝ := 11 / 25000
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let a : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let t : ℝ := 100
    let hA : A.IsHermitian := Matrix.isHermitian_one
    rho ∈ Set.Ioo (Real.exp (-8)) (9 / 20000) ∧ A ≠ 0 ∧ a ≠ 0 ∧
      IsQuadMomentFeasible A a rho t ∧
      IsQuadBernsteinFeasible A a rho t hA.posPartMaxEigenvalue
        (Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2)) ∧
      (stdGaussian (EuclideanSpace ℝ (Fin 1))).real
        {ξ : EuclideanSpace ℝ (Fin 1) | t ≤ gaussQuadLin A a ξ} ≤ rho := by
  dsimp only
  have hrho_mem : (11 / 25000 : ℝ) ∈ Set.Ioo (Real.exp (-8)) (9 / 20000) :=
    ⟨exp_neg_eight_lt_eleven_div_25000, by norm_num⟩
  have hA_ne : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 :=
    fun h ↦ zero_ne_one (congr_fun (congr_fun h 0) 0).symm
  have ha_ne : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := fun h ↦ by
    have h0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 0 := by rw [h]; rfl
    simp at h0
  have ha_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
  have hm_feas : IsQuadMomentFeasible (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (EuclideanSpace.single 0 1) (11 / 25000) 100 := by
    rw [isQuadMomentFeasible_iff, cRho_eq_inv_sqrt_of_gt hrho_mem.1,
      integral_gaussQuadLin_sq Matrix.isHermitian_one]
    have htr : ((1 : Matrix (Fin 1) (Fin 1) ℝ) * 1).trace = 1 := by simp
    have htr1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).trace = 1 := by simp
    rw [ha_norm, htr, htr1, show (1 : ℝ) ^ 2 + 2 * 1 + 1 ^ 2 = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), one_div_mul_eq_div,
      div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num)),
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
      show (100 : ℝ) * Real.sqrt (11 / 25000) =
        Real.sqrt (100 ^ 2) * Real.sqrt (11 / 25000) by rw [Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact ⟨hrho_mem, hA_ne, ha_ne, hm_feas,
    thm2_moment_implies_bernstein Matrix.isHermitian_one hrho_mem hm_feas,
    hm_feas.safe (by norm_num) (by norm_num)⟩

/-- Strict conservatism witness for `\label{thm:2}`: at `ρ = 11 / 25000 ∈ (exp(-8), 9 / 20000)`
(`0.00044`), the instance `m = 1`, `A = 1`, `a = 0`, `t = 30` is Bernstein-feasible (hence
satisfies `Pr(Q(ξ) ≥ 30) ≤ ρ`) yet is **not** moment-feasible, proving that the reverse
implication of `\label{thm:2}` fails on `(exp(-8), 9 / 20000)`. -/
theorem exists_quadBernstein_not_quadMoment :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (a : EuclideanSpace ℝ (Fin 1)) (rho t lam delta : ℝ),
      A.IsHermitian ∧ rho ∈ Set.Ioo (Real.exp (-8)) (9 / 20000) ∧ 0 < t ∧
      IsQuadBernsteinFeasible A a rho t lam delta ∧ ¬ IsQuadMomentFeasible A a rho t ∧
      (stdGaussian (EuclideanSpace ℝ (Fin 1))).real
        {ξ : EuclideanSpace ℝ (Fin 1) | t ≤ gaussQuadLin A a ξ} ≤ rho := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let a : EuclideanSpace ℝ (Fin 1) := 0
  let rho : ℝ := 11 / 25000
  have hrho_mem : rho ∈ Set.Ioo (Real.exp (-8)) (9 / 20000) :=
    ⟨exp_neg_eight_lt_eleven_div_25000, by norm_num⟩
  have hlog_ub : Real.log (1 / rho) < 8 :=
    (Real.log_lt_log (by norm_num [rho])
      (lt_of_lt_of_le (by norm_num [rho]) two_thousand_four_hundred_one_le_exp_eight)).trans_eq
      (Real.log_exp 8)
  have hsqrt_log_ub : Real.sqrt (Real.log (1 / rho)) ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hb : IsQuadBernsteinFeasible A a rho 30 1 1 := by
    refine ⟨zero_le_one, ?_, by simp [A, a], ?_⟩
    · simpa [A] using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef)
    · have htr : A.trace = 1 := by simp [A]
      have hlog_rho : Real.log rho = -Real.log (1 / rho) := by rw [one_div, Real.log_inv, neg_neg]
      rw [htr, hlog_rho]; linarith
  have hnot_m : ¬ IsQuadMomentFeasible A a rho 30 := by
    intro hm
    rw [isQuadMomentFeasible_iff, cRho_eq_inv_sqrt_of_gt hrho_mem.1,
      integral_gaussQuadLin_sq Matrix.isHermitian_one] at hm
    have hval : ‖a‖ ^ 2 + 2 * (A * A).trace + A.trace ^ 2 = 3 := by simp [A, a]; norm_num
    rw [hval, one_div_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num [rho]))] at hm
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg 3) hm 2
    rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num [rho])] at hsq
    norm_num [rho] at hsq
  exact ⟨A, a, rho, 30, 1, 1, Matrix.isHermitian_one, hrho_mem, by norm_num, hb, hnot_m,
    hb.safe Matrix.isHermitian_one (by norm_num [rho]) (by norm_num [rho]) (Or.inl zero_lt_one)⟩

end Papers.arxiv_2101_06907

end
