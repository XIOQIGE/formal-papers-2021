module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Soize, "Stochastic elliptic
   operators defined by non-gaussian random fields with uncertain spectrum", arXiv:2106.07706,
   https://arxiv.org/abs/2106.07706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2106_07706.Defs

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.InverseGamma.Moments
import TauCeti.Probability.Distributions.Wishart.Bartlett
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.Distributions.Wishart.Determinant
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments
import TauCeti.Probability.Distributions.Wishart.Moments

/-!
# Non-Gaussian Positive-Definite Matrix Random Field

This module formalizes the positive-definite elasticity matrix random field properties, Cholesky
normalization, Maximum-Entropy Wishart marginal distribution, Gibbs entropy optimality, and
upper-triangular Bartlett-Gamma-Gaussian representation for Christian Soize, *Stochastic elliptic
operators defined by non-gaussian random fields with uncertain spectrum* (`arXiv:2106.07706v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07706.trace_pos_of_posDefMatrix6`,
  `Papers.arxiv_2106_07706.exists_rayleigh_lower_bound_posDefMatrix6`:
  positivity of the trace and uniform Rayleigh lower bound for positive-definite `6 × 6` matrices.
* `Papers.arxiv_2106_07706.matrixOpNorm_le_frobeniusNorm`,
  `Papers.arxiv_2106_07706.frobeniusNorm_upperCholesky_sq`,
  `Papers.arxiv_2106_07706.upperTriangular_upperCholesky`:
  operator/Frobenius norm bounds and upper-triangular Cholesky properties.
* `Papers.arxiv_2106_07706.isPosDefMatrixRandomField_elasticityFieldMatrix`,
  `Papers.arxiv_2106_07706.isPosDefMatrixRandomField_of_elasticityFieldMatrix`:
  forward and converse Cholesky normalization between `[ℂ]` and unit-mean `[C]`.
* `Papers.arxiv_2106_07706.volume_symMatrix6_eq_smul_symmetricLebesgue`,
  `Papers.arxiv_2106_07706.isProbabilityMeasure_maxEntMatrixMeasure`,
  `Papers.arxiv_2106_07706.dispersion_maxEntMatrixMeasure`,
  `Papers.arxiv_2106_07706.maxEnt_gibbs_entropy_le`:
  Frobenius volume element, Maximum-Entropy Wishart law, dispersion identity, and Gibbs entropy
  maximality.
* `Papers.arxiv_2106_07706.hasLaw_gramMatrixSym_maxEntMatrixMeasure`,
  `Papers.arxiv_2106_07706.integrable_frobeniusNorm_inv_sq_gramMatrixField`,
  `Papers.arxiv_2106_07706.integral_gramMatrixField_gaussian`:
  upper-triangular Cholesky-Bartlett law, inverse Frobenius second moment, and entrywise
  expectation identities.

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`, lines 335–452):
  `\label{definition:1}`, `\label{eq:eq12}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_07706

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

/-! ### 1. Positive-Definite Mean Matrix Bounds, Norms, and Upper Cholesky Factor -/

/-- Canonical identity matrix packaged in the positive-definite cone `𝕄₆⁺`. -/
def onePosDefMatrix6 : PosDefMatrix6 := ⟨⟨1, IsSelfAdjoint.one _⟩, Matrix.PosDef.one⟩

theorem onePosDefMatrix6_def :
    onePosDefMatrix6 = ⟨⟨1, IsSelfAdjoint.one _⟩, Matrix.PosDef.one⟩ := by
  unfold onePosDefMatrix6; rfl

@[simp]
theorem coe_onePosDefMatrix6 :
    ((onePosDefMatrix6.1 : SymMatrix6) : Matrix (Fin 6) (Fin 6) ℝ) = 1 := by
  unfold onePosDefMatrix6; rfl

/-- Every positive-definite `6 × 6` real symmetric matrix has strictly positive trace. -/
theorem trace_pos_of_posDefMatrix6 (C₀ : PosDefMatrix6) :
    0 < ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).trace := by
  rw [Matrix.trace]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hne : (Pi.single i (1 : ℝ) : Fin 6 → ℝ) ≠ 0 := fun h ↦ by
    have h1 := congrFun h i; simp at h1
  simpa using C₀.2.re_dotProduct_pos hne

/-- The smallest eigenvalue of a positive-definite `6 × 6` real symmetric matrix is positive. -/
theorem eigenvalues₀_last_pos_of_posDefMatrix6 (C₀ : PosDefMatrix6) :
    0 < C₀.2.isHermitian.eigenvalues₀ ⟨5, by decide⟩ := by
  rw [← C₀.2.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact C₀.2.eigenvalues_pos _

/-- Rayleigh quotient lower bound on `ℝ⁶` by the smallest eigenvalue of `[C̲]`. -/
theorem rayleigh_ge_eigenvalues₀_last_posDefMatrix6 (C₀ : PosDefMatrix6) (ω : VoigtVec) :
    C₀.2.isHermitian.eigenvalues₀ ⟨5, by decide⟩ * ‖ω‖ ^ 2 ≤
      inner ℝ (((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω) ω := by
  have hsymm : LinearMap.IsSymmetric ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ).toEuclideanLin) :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr C₀.2.isHermitian
  have hfin : Module.finrank ℝ VoigtVec = Fintype.card (Fin 6) := finrank_euclideanSpace
  change C₀.2.isHermitian.eigenvalues₀ ⟨5, by decide⟩ * ‖ω‖ ^ 2 ≤
    RCLike.re (inner ℝ (((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω) ω)
  rw [hsymm.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hfin ω]
  let b := hsymm.eigenvectorBasis hfin
  have hnorm : ‖ω‖ ^ 2 = ∑ i : Fin (Fintype.card (Fin 6)), ‖b.repr ω i‖ ^ 2 := by
    rw [← b.repr.norm_map ω, PiLp.norm_sq_eq_of_L2]
  rw [hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : i ≤ (⟨5, by decide⟩ : Fin (Fintype.card (Fin 6))) :=
    Fin.le_def.mpr (Nat.le_of_lt_succ (by simpa [Fintype.card_fin] using i.isLt))
  exact mul_le_mul_of_nonneg_right (C₀.2.isHermitian.eigenvalues₀_antitone hi) (sq_nonneg _)

/-- Every positive-definite `6 × 6` real symmetric matrix admits a positive Rayleigh coercivity
constant on `ℝ⁶`. -/
theorem exists_rayleigh_lower_bound_posDefMatrix6 (C₀ : PosDefMatrix6) :
    ∃ c₀ > 0, ∀ ω : VoigtVec,
      c₀ * ‖ω‖ ^ 2 ≤ inner ℝ (((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω) ω :=
  ⟨C₀.2.isHermitian.eigenvalues₀ ⟨5, by decide⟩,
    eigenvalues₀_last_pos_of_posDefMatrix6 C₀, rayleigh_ge_eigenvalues₀_last_posDefMatrix6 C₀⟩

/-- The Euclidean operator norm of a real matrix is bounded above by its Frobenius norm. -/
theorem matrixOpNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : matrixOpNorm A ≤ frobeniusNorm A := by
  rw [matrixOpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg A) fun x ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg x))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, frobeniusNorm_sq, Finset.sum_mul]
  have hx : ‖x‖ ^ 2 = ∑ j : n, (x.ofLp j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have hAx : ‖A.toEuclideanLin.toContinuousLinearMap x‖ ^ 2 =
      ∑ i : m, (∑ j : n, A i j * x.ofLp j) ^ 2 := by
    change ‖A.toEuclideanLin x‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hAx, hx]
  exact Finset.sum_le_sum fun i _ ↦
    Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (A i) x.ofLp

/-- Submultiplicativity of the Frobenius norm under real matrix multiplication. -/
theorem frobeniusNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * frobeniusNorm B := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg B))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq,
    Finset.sum_comm (f := fun p k ↦ B p k ^ 2), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ B j k)

/-- Bilinear Euclidean inner-product bound in terms of `matrixOpNorm`. -/
theorem abs_inner_toEuclideanLin_le_matrixOpNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (u : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) :
    |inner ℝ (A.toEuclideanLin u) v| ≤ matrixOpNorm A * ‖u‖ * ‖v‖ := by
  change |inner ℝ (A.toEuclideanLin.toContinuousLinearMap u) v| ≤ _
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [matrixOpNorm_def]
  exact mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.le_opNorm A.toEuclideanLin.toContinuousLinearMap u) (norm_nonneg v)

/-- Transposition preserves the Frobenius norm. -/
@[simp]
theorem frobeniusNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm Aᵀ = frobeniusNorm A := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg Aᵀ), ← Real.sqrt_sq (frobeniusNorm_nonneg A),
    frobeniusNorm_sq, frobeniusNorm_sq]
  congr 1; simp only [Matrix.transpose_apply]; exact Finset.sum_comm

/-- The squared Frobenius norm of the upper Cholesky factor `[L̲]` equals `tr [C̲]`, and `[L̲]ᵀ`
has the same Frobenius norm as `[L̲]`. -/
theorem frobeniusNorm_upperCholesky_sq (C₀ : PosDefMatrix6) :
    frobeniusNorm (upperCholesky C₀) ^ 2 = ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).trace ∧
      frobeniusNorm (upperCholesky C₀)ᵀ = frobeniusNorm (upperCholesky C₀) := by
  refine ⟨?_, frobeniusNorm_transpose (upperCholesky C₀)⟩
  have htrace : 0 ≤ ((upperCholesky C₀)ᵀ * upperCholesky C₀).trace := by
    rw [← frobeniusInner_def, frobeniusInner_apply]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [frobeniusNorm_def, frobeniusInner_def, Real.sq_sqrt htrace, transpose_upperCholesky_mul_self]

/-- The upper Cholesky factor `upperCholesky C₀` is upper triangular, has positive diagonal
entries, and is an invertible `6 × 6` matrix. -/
theorem upperTriangular_upperCholesky (C₀ : PosDefMatrix6) :
    (upperCholesky C₀).BlockTriangular id ∧
      (∀ m : Fin 6, 0 < upperCholesky C₀ m m) ∧ IsUnit (upperCholesky C₀) := by
  have htri : (upperCholesky C₀).BlockTriangular id := fun i j hij ↦ by
    rw [upperCholesky_def, Matrix.transpose_apply]; exact (TauCeti.cholesky C₀).2.1 hij
  have hdiag : ∀ m : Fin 6, 0 < upperCholesky C₀ m m := fun m ↦ by
    rw [upperCholesky_def, Matrix.transpose_apply]; exact (TauCeti.cholesky C₀).2.2 m
  refine ⟨htri, hdiag, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular htri, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ (hdiag m).ne'

/-! ### 2. Cholesky Normalization of the Matrix Random Field -/

/-- Pointwise positive-definiteness of `elasticityFieldMatrix C₀ ε M` when `0 < ε` and `M` is
positive-definite. -/
theorem posDef_elasticityFieldMatrix (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : M.PosDef) :
    (elasticityFieldMatrix C₀ ε M).PosDef := by
  rw [elasticityFieldMatrix_def]
  have hinj : Function.Injective (upperCholesky C₀).mulVec := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (upperTriangular_upperCholesky C₀).2.2
    intro u v huv
    calc u = (upperCholesky C₀)⁻¹ *ᵥ ((upperCholesky C₀) *ᵥ u) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (upperCholesky C₀)⁻¹ *ᵥ ((upperCholesky C₀) *ᵥ v) := by rw [huv]
      _ = v := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hcong : ((upperCholesky C₀)ᵀ * (ε • (1 : Matrix (Fin 6) (Fin 6) ℝ) + M) *
      upperCholesky C₀).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((Matrix.PosDef.one.smul hε).add hM).conjTranspose_mul_mul_same hinj
  exact hcong.smul (by positivity)

/-- Uniform Rayleigh lower bound `(ε / (1 + ε)) ⟨[C̲] v, v⟩₂ ≤ ⟨[ℂ] v, v⟩₂` whenever `M` is
positive-definite and `0 < ε`. -/
theorem rayleigh_lower_bound_elasticityFieldMatrix (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : M.PosDef) (v : VoigtVec) :
    (ε / (1 + ε)) * inner ℝ (((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin v) v ≤
      inner ℝ ((elasticityFieldMatrix C₀ ε M).toEuclideanLin v) v := by
  let w : VoigtVec := (upperCholesky C₀).toEuclideanLin v
  have hw_nonneg : 0 ≤ inner ℝ (M.toEuclideanLin w) w := by
    simpa [Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm] using
      hM.posSemidef.re_dotProduct_nonneg w.ofLp
  have hC0 : inner ℝ (((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin v) v = inner ℝ w w := by
    simpa [w, real_inner_comm, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_upperCholesky_mul_self] using
      (Matrix.inner_toEuclideanLin_toEuclideanLin (upperCholesky C₀)
        (1 : Matrix (Fin 6) (Fin 6) ℝ) v).symm
  have hE : inner ℝ ((elasticityFieldMatrix C₀ ε M).toEuclideanLin v) v =
      (1 / (1 + ε)) * (ε * inner ℝ w w + inner ℝ (M.toEuclideanLin w) w) := by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin (upperCholesky C₀)
      (ε • (1 : Matrix (Fin 6) (Fin 6) ℝ) + M) v
    rw [elasticityFieldMatrix_def, map_smul, LinearMap.smul_apply, real_inner_smul_left]
    congr 1
    have h2 : inner ℝ v (((upperCholesky C₀)ᵀ * (ε • (1 : Matrix (Fin 6) (Fin 6) ℝ) + M) *
        upperCholesky C₀).toEuclideanLin v) =
        inner ℝ w ((ε • (1 : Matrix (Fin 6) (Fin 6) ℝ) + M).toEuclideanLin w) := by
      simpa [w, Matrix.conjTranspose_eq_transpose_of_trivial] using h.symm
    rw [real_inner_comm, h2, map_add, LinearMap.add_apply, inner_add_right, map_smul,
      LinearMap.smul_apply, real_inner_smul_right, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_comm w (M.toEuclideanLin w)]
  rw [hC0, hE]
  calc (ε / (1 + ε)) * inner ℝ w w = (1 / (1 + ε)) * (ε * inner ℝ w w) := by ring
    _ ≤ (1 / (1 + ε)) * (ε * inner ℝ w w + inner ℝ (M.toEuclideanLin w) w) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hw_nonneg) (by positivity)

private theorem mul_mul_entry (B₁ M B₂ : Matrix (Fin 6) (Fin 6) ℝ) (i j : Fin 6) :
    (B₁ * M * B₂) i j = ∑ p : Fin 6 × Fin 6, (B₁ i p.1 * B₂ p.2 j) * M p.1 p.2 := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem affineMatrixField_preserve {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    [IsProbabilityMeasure P] (A₀ B₁ B₂ : Matrix (Fin 6) (Fin 6) ℝ)
    {X : Space3 → Θ → Matrix (Fin 6) (Fin 6) ℝ}
    (hHom : IsWideSenseHomogeneousMatrix P X) (hCont : IsMeanSquareContinuousMatrix P X) :
    IsSecondOrderMatrixField P (fun x ω ↦ A₀ + B₁ * X x ω * B₂) ∧
      IsWideSenseHomogeneousMatrix P (fun x ω ↦ A₀ + B₁ * X x ω * B₂) ∧
      IsMeanSquareContinuousMatrix P (fun x ω ↦ A₀ + B₁ * X x ω * B₂) ∧
      ∀ x : Space3, ∀ i j : Fin 6, ∫ ω, (A₀ + B₁ * X x ω * B₂) i j ∂P =
        (A₀ + B₁ * Matrix.of (fun k l ↦ ∫ ω, X x ω k l ∂P) * B₂) i j := by
  rw [isWideSenseHomogeneousMatrix_iff] at hHom
  rcases hHom with ⟨hSec, ⟨M₀, hM₀⟩, ⟨R, hR⟩⟩
  rw [isSecondOrderMatrixField_iff] at hSec
  have hLinLp : ∀ x : Space3, ∀ i j : Fin 6, MemLp (fun ω ↦ (B₁ * X x ω * B₂) i j) 2 P := by
    intro x i j
    have heq : (fun ω ↦ (B₁ * X x ω * B₂) i j) =
        fun ω ↦ ∑ p : Fin 6 × Fin 6, (B₁ i p.1 * B₂ p.2 j) * X x ω p.1 p.2 := by
      ext ω; exact mul_mul_entry B₁ (X x ω) B₂ i j
    rw [heq]; exact memLp_finsetSum Finset.univ fun p _ ↦ (hSec x p.1 p.2).const_mul _
  have hAffLp : IsSecondOrderMatrixField P (fun x ω ↦ A₀ + B₁ * X x ω * B₂) :=
    (isSecondOrderMatrixField_iff _ _).mpr fun x i j ↦ (memLp_const (A₀ i j)).add (hLinLp x i j)
  have hLinInt : ∀ x : Space3, ∀ i j : Fin 6, ∫ ω, (B₁ * X x ω * B₂) i j ∂P =
      (B₁ * Matrix.of (fun k l ↦ ∫ ω, X x ω k l ∂P) * B₂) i j := by
    intro x i j
    have heq : (fun ω ↦ (B₁ * X x ω * B₂) i j) =
        fun ω ↦ ∑ p : Fin 6 × Fin 6, (B₁ i p.1 * B₂ p.2 j) * X x ω p.1 p.2 := by
      ext ω; exact mul_mul_entry B₁ (X x ω) B₂ i j
    rw [heq, integral_finsetSum _ fun p _ ↦ ((hSec x p.1 p.2).integrable one_le_two).const_mul _]
    simp_rw [integral_const_mul]
    exact (mul_mul_entry B₁ (Matrix.of fun k l ↦ ∫ ω, X x ω k l ∂P) B₂ i j).symm
  have hMean : ∀ x : Space3, ∀ i j : Fin 6, ∫ ω, (A₀ + B₁ * X x ω * B₂) i j ∂P =
      (A₀ + B₁ * Matrix.of (fun k l ↦ ∫ ω, X x ω k l ∂P) * B₂) i j := by
    intro x i j
    change ∫ ω, A₀ i j + (B₁ * X x ω * B₂) i j ∂P = _
    rw [integral_add (integrable_const _) ((hLinLp x i j).integrable one_le_two),
      integral_const, probReal_univ, one_smul, hLinInt x i j, Matrix.add_apply]
  have hAffHom : IsWideSenseHomogeneousMatrix P (fun x ω ↦ A₀ + B₁ * X x ω * B₂) := by
    rw [isWideSenseHomogeneousMatrix_iff]
    refine ⟨hAffLp, ⟨A₀ + B₁ * M₀ * B₂, fun x i j ↦ ?_⟩, ?_⟩
    · rw [hMean x i j, show Matrix.of (fun k l ↦ ∫ ω, X x ω k l ∂P) = M₀ from
        Matrix.ext fun k l ↦ hM₀ x k l]
    · refine ⟨fun ζ m n p q ↦
        (A₀ m n * A₀ p q + A₀ m n * (B₁ * M₀ * B₂) p q + (B₁ * M₀ * B₂) m n * A₀ p q) +
          ∑ t : (Fin 6 × Fin 6) × (Fin 6 × Fin 6),
            (B₁ m t.1.1 * B₂ t.1.2 n * (B₁ p t.2.1 * B₂ t.2.2 q)) *
              R ζ t.1.1 t.1.2 t.2.1 t.2.2, fun x ζ m n p q ↦ ?_⟩
      let f₁ : Θ → ℝ := fun ω ↦ A₀ m n * A₀ p q + A₀ m n * (B₁ * X x ω * B₂) p q
      let f₂ : Θ → ℝ := fun ω ↦ (B₁ * X (x + ζ) ω * B₂) m n * A₀ p q
      let f₃ : Θ → ℝ := fun ω ↦ (B₁ * X (x + ζ) ω * B₂) m n * (B₁ * X x ω * B₂) p q
      have hexp : (fun ω ↦ (A₀ + B₁ * X (x + ζ) ω * B₂) m n * (A₀ + B₁ * X x ω * B₂) p q) =
          fun ω ↦ (f₁ ω + f₂ ω) + f₃ ω := by ext ω; simp only [f₁, f₂, f₃, Matrix.add_apply]; ring
      have hf₁ : Integrable f₁ P :=
        (integrable_const _).add (((hLinLp x p q).integrable one_le_two).const_mul _)
      have hf₂ : Integrable f₂ P := ((hLinLp (x + ζ) m n).integrable one_le_two).mul_const _
      have hf₃ : Integrable f₃ P := (hLinLp (x + ζ) m n).integrable_mul (hLinLp x p q)
      have hSplit : ∫ ω, (f₁ ω + f₂ ω) + f₃ ω ∂P =
          ((∫ ω, f₁ ω ∂P) + ∫ ω, f₂ ω ∂P) + ∫ ω, f₃ ω ∂P :=
        (integral_add (hf₁.add hf₂) hf₃).trans (congrArg (· + ∫ ω, f₃ ω ∂P) (integral_add hf₁ hf₂))
      have hM_x : Matrix.of (fun k l ↦ ∫ ω, X x ω k l ∂P) = M₀ := Matrix.ext fun k l ↦ hM₀ x k l
      have hM_xz : Matrix.of (fun k l ↦ ∫ ω, X (x + ζ) ω k l ∂P) = M₀ :=
        Matrix.ext fun k l ↦ hM₀ (x + ζ) k l
      have hP1 : ∫ ω, f₁ ω ∂P = A₀ m n * A₀ p q + A₀ m n * (B₁ * M₀ * B₂) p q := by
        dsimp only [f₁]
        rw [integral_add (integrable_const _) (((hLinLp x p q).integrable one_le_two).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul, hLinInt x p q, hM_x]
      have hP2 : ∫ ω, f₂ ω ∂P = (B₁ * M₀ * B₂) m n * A₀ p q := by
        dsimp only [f₂]; rw [integral_mul_const, hLinInt (x + ζ) m n, hM_xz]
      have hP3 : ∫ ω, f₃ ω ∂P = ∑ t : (Fin 6 × Fin 6) × (Fin 6 × Fin 6),
          (B₁ m t.1.1 * B₂ t.1.2 n * (B₁ p t.2.1 * B₂ t.2.2 q)) * R ζ t.1.1 t.1.2 t.2.1 t.2.2 := by
        have hprod : f₃ = fun ω ↦ ∑ t : (Fin 6 × Fin 6) × (Fin 6 × Fin 6),
            (B₁ m t.1.1 * B₂ t.1.2 n * (B₁ p t.2.1 * B₂ t.2.2 q)) *
              (X (x + ζ) ω t.1.1 t.1.2 * X x ω t.2.1 t.2.2) := by
          ext ω; dsimp only [f₃]
          rw [mul_mul_entry B₁ (X (x + ζ) ω) B₂ m n, mul_mul_entry B₁ (X x ω) B₂ p q,
            Fintype.sum_prod_type (f := fun t : (Fin 6 × Fin 6) × (Fin 6 × Fin 6) ↦
              (B₁ m t.1.1 * B₂ t.1.2 n * (B₁ p t.2.1 * B₂ t.2.2 q)) *
                (X (x + ζ) ω t.1.1 t.1.2 * X x ω t.2.1 t.2.2)), Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
        rw [hprod, integral_finsetSum _ fun t _ ↦
          ((hSec (x + ζ) t.1.1 t.1.2).integrable_mul (hSec x t.2.1 t.2.2)).const_mul _]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [integral_const_mul, hR x ζ t.1.1 t.1.2 t.2.1 t.2.2]
      rw [hexp, hSplit, hP1, hP2, hP3]
  have hAffCont : IsMeanSquareContinuousMatrix P (fun x ω ↦ A₀ + B₁ * X x ω * B₂) := by
    rw [isMeanSquareContinuousMatrix_iff] at hCont ⊢
    intro x
    let K := (frobeniusNorm B₁ * frobeniusNorm B₂) ^ 2
    have hXInt : ∀ y : Space3, Integrable (fun ω ↦ frobeniusNorm (X y ω - X x ω) ^ 2) P := by
      intro y; simp_rw [frobeniusNorm_sq]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((hSec y i j).sub (hSec x i j)).integrable_sq
    have hYInt : ∀ y : Space3, Integrable
        (fun ω ↦ frobeniusNorm ((A₀ + B₁ * X y ω * B₂) - (A₀ + B₁ * X x ω * B₂)) ^ 2) P := by
      intro y; simp_rw [frobeniusNorm_sq]; rw [isSecondOrderMatrixField_iff] at hAffLp
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((hAffLp y i j).sub (hAffLp x i j)).integrable_sq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using (hCont x).const_mul K)
      (fun y ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun y ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono (hYInt y) ((hXInt y).const_mul K) fun ω ↦ ?_
    have hsub : (A₀ + B₁ * X y ω * B₂) - (A₀ + B₁ * X x ω * B₂) = B₁ * (X y ω - X x ω) * B₂ := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Finset.sum_sub_distrib,
        mul_sub, sub_mul]; ring
    have hbound : frobeniusNorm (B₁ * (X y ω - X x ω) * B₂) ≤
        (frobeniusNorm B₁ * frobeniusNorm B₂) * frobeniusNorm (X y ω - X x ω) := by
      calc frobeniusNorm (B₁ * (X y ω - X x ω) * B₂) ≤
            frobeniusNorm (B₁ * (X y ω - X x ω)) * frobeniusNorm B₂ := frobeniusNorm_mul_le _ _
        _ ≤ (frobeniusNorm B₁ * frobeniusNorm (X y ω - X x ω)) * frobeniusNorm B₂ :=
            mul_le_mul_of_nonneg_right (frobeniusNorm_mul_le _ _) (frobeniusNorm_nonneg _)
        _ = (frobeniusNorm B₁ * frobeniusNorm B₂) * frobeniusNorm (X y ω - X x ω) := by ring
    rw [hsub]
    calc frobeniusNorm (B₁ * (X y ω - X x ω) * B₂) ^ 2 ≤
          ((frobeniusNorm B₁ * frobeniusNorm B₂) * frobeniusNorm (X y ω - X x ω)) ^ 2 :=
        pow_le_pow_left₀ (frobeniusNorm_nonneg _) hbound 2
      _ = K * frobeniusNorm (X y ω - X x ω) ^ 2 := by ring
  exact ⟨hAffLp, hAffHom, hAffCont, hMean⟩

/-- Forward Cholesky normalization: if `[C]` is a unit-mean positive-definite matrix random field
and `0 < ε`, then `elasticityFieldMatrix C₀ ε [C]` is a positive-definite matrix random field with
mean `C₀` and uniform Rayleigh coercivity `(ε / (1 + ε)) [C̲]`. -/
theorem isPosDefMatrixRandomField_elasticityFieldMatrix {Θ : Type*} [MeasurableSpace Θ]
    (P : Measure Θ) [IsProbabilityMeasure P] (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {C : Space3 → Θ → Matrix (Fin 6) (Fin 6) ℝ}
    (hC : IsPosDefMatrixRandomField P C onePosDefMatrix6) :
    IsPosDefMatrixRandomField P (fun x ω ↦ elasticityFieldMatrix C₀ ε (C x ω)) C₀ ∧
      IsSecondOrderMatrixField P (fun x ω ↦ elasticityFieldMatrix C₀ ε (C x ω)) ∧
      ∀ (x : Space3) (ω : Θ) (v : VoigtVec), (C x ω).PosDef →
        (ε / (1 + ε)) * inner ℝ (((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin v) v ≤
          inner ℝ ((elasticityFieldMatrix C₀ ε (C x ω)).toEuclideanLin v) v := by
  rw [isPosDefMatrixRandomField_iff] at hC
  rcases hC with ⟨hPos, hHom, hCont, hMean⟩
  let A₀ : Matrix (Fin 6) (Fin 6) ℝ := (ε / (1 + ε)) • (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)
  let B₁ : Matrix (Fin 6) (Fin 6) ℝ := (1 / (1 + ε)) • (upperCholesky C₀)ᵀ
  let B₂ : Matrix (Fin 6) (Fin 6) ℝ := upperCholesky C₀
  have hEq : ∀ M : Matrix (Fin 6) (Fin 6) ℝ,
      elasticityFieldMatrix C₀ ε M = A₀ + B₁ * M * B₂ := by
    intro M; rw [elasticityFieldMatrix_def]
    have hL : (upperCholesky C₀)ᵀ * (ε • (1 : Matrix (Fin 6) (Fin 6) ℝ) + M) * upperCholesky C₀ =
        ε • (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) + (upperCholesky C₀)ᵀ * M * upperCholesky C₀ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        transpose_upperCholesky_mul_self]
    rw [hL, smul_add, smul_smul]; simp [A₀, B₁, B₂, div_eq_mul_inv, mul_comm]
  have hAff := affineMatrixField_preserve P A₀ B₁ B₂ hHom hCont
  simp_rw [← hEq] at hAff
  rcases hAff with ⟨hSecE, hHomE, hContE, hMeanE⟩
  refine ⟨?_, hSecE, fun x ω v hCxω ↦ rayleigh_lower_bound_elasticityFieldMatrix C₀ hε hCxω v⟩
  rw [isPosDefMatrixRandomField_iff]
  refine ⟨fun x ↦ ?_, hHomE, hContE, fun x m n ↦ ?_⟩
  · filter_upwards [hPos x] with ω hω using posDef_elasticityFieldMatrix C₀ hε hω
  · rw [hMeanE x m n, show Matrix.of (fun k l ↦ ∫ ω, C x ω k l ∂P) = 1 from
      Matrix.ext fun k l ↦ by simpa using hMean x k l]
    have h1 : ε • (1 : Matrix (Fin 6) (Fin 6) ℝ) + 1 = (1 + ε) • 1 := by
      ext i j; simp [Matrix.add_apply]; ring
    have hId : elasticityFieldMatrix C₀ ε 1 = (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) := by
      rw [elasticityFieldMatrix_def, h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        transpose_upperCholesky_mul_self, smul_smul, one_div_mul_cancel (by linarith), one_smul]
    rw [hId]

/-- Converse Cholesky normalization: if `E x ω = elasticityFieldMatrix C₀ ε (C x ω)` is a
positive-definite matrix random field with mean `C₀`, `0 < ε`, and `[C]` is almost surely
positive-definite, then `[C]` is second-order, wide-sense homogeneous, mean-square continuous, and
has constant mean `I₆`. -/
theorem isPosDefMatrixRandomField_of_elasticityFieldMatrix {Θ : Type*} [MeasurableSpace Θ]
    (P : Measure Θ) [IsProbabilityMeasure P] (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {C E : Space3 → Θ → Matrix (Fin 6) (Fin 6) ℝ}
    (hRel : ∀ x ω, E x ω = elasticityFieldMatrix C₀ ε (C x ω))
    (hE : IsPosDefMatrixRandomField P E C₀)
    (hCPos : ∀ x : Space3, ∀ᵐ ω ∂P, (C x ω).PosDef) :
    IsSecondOrderMatrixField P C ∧ IsWideSenseHomogeneousMatrix P C ∧
      IsMeanSquareContinuousMatrix P C ∧
      (∀ x : Space3, ∀ m n : Fin 6, ∫ ω, C x ω m n ∂P = (1 : Matrix (Fin 6) (Fin 6) ℝ) m n) ∧
      IsPosDefMatrixRandomField P C onePosDefMatrix6 := by
  rw [isPosDefMatrixRandomField_iff] at hE
  rcases hE with ⟨_, hHomE, hContE, hMeanE⟩
  have hdet : IsUnit (upperCholesky C₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (upperTriangular_upperCholesky C₀).2.2
  let U : Matrix (Fin 6) (Fin 6) ℝ := (upperCholesky C₀)⁻¹
  have hLU : upperCholesky C₀ * U = 1 := Matrix.mul_nonsing_inv _ hdet
  have hUtLt : Uᵀ * (upperCholesky C₀)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hLU, Matrix.transpose_one]
  let A₀ : Matrix (Fin 6) (Fin 6) ℝ := (-ε) • 1
  let B₁ : Matrix (Fin 6) (Fin 6) ℝ := (1 + ε) • Uᵀ
  have hInv : ∀ x ω, C x ω = A₀ + B₁ * E x ω * U := by
    intro x ω; rw [hRel x ω, elasticityFieldMatrix_def]
    simp only [A₀, B₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [one_div_mul_cancel (by linarith), one_smul]
    have hmul : Uᵀ * ((upperCholesky C₀)ᵀ * (ε • 1 + C x ω) * upperCholesky C₀) * U =
        ε • 1 + C x ω := by
      calc Uᵀ * ((upperCholesky C₀)ᵀ * (ε • 1 + C x ω) * upperCholesky C₀) * U =
            (Uᵀ * (upperCholesky C₀)ᵀ) * (ε • 1 + C x ω) * (upperCholesky C₀ * U) := by
              simp only [Matrix.mul_assoc]
        _ = ε • 1 + C x ω := by rw [hUtLt, hLU, Matrix.one_mul, Matrix.mul_one]
    rw [hmul]; ext i j; simp [Matrix.add_apply]
  have hAff := affineMatrixField_preserve P A₀ B₁ U hHomE hContE
  have hFunEq : (fun x ω ↦ A₀ + B₁ * E x ω * U) = C := by
    ext x ω i j; exact (congrFun (congrFun (hInv x ω) i) j).symm
  rcases hAff with ⟨hSecA, hHomA, hContA, hMeanC⟩
  have hMeanI : ∀ x : Space3, ∀ m n : Fin 6,
      ∫ ω, C x ω m n ∂P = (1 : Matrix (Fin 6) (Fin 6) ℝ) m n := by
    intro x m n
    rw [show (fun ω ↦ C x ω m n) = fun ω ↦ (A₀ + B₁ * E x ω * U) m n from
      funext fun ω ↦ by rw [hInv x ω], hMeanC x m n,
      show Matrix.of (fun k l ↦ ∫ ω, E x ω k l ∂P) = (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) from
        Matrix.ext fun k l ↦ hMeanE x k l, ← transpose_upperCholesky_mul_self C₀]
    have hU : B₁ * ((upperCholesky C₀)ᵀ * upperCholesky C₀) * U = (1 + ε) • 1 := by
      simp only [B₁, Matrix.smul_mul]; congr 1
      calc Uᵀ * ((upperCholesky C₀)ᵀ * upperCholesky C₀) * U =
            (Uᵀ * (upperCholesky C₀)ᵀ) * (upperCholesky C₀ * U) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUtLt, hLU, Matrix.mul_one]
    rw [hU]; simp only [A₀, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  refine ⟨hFunEq ▸ hSecA, hFunEq ▸ hHomA, hFunEq ▸ hContA, hMeanI, ?_⟩
  rw [isPosDefMatrixRandomField_iff]
  exact ⟨hCPos, hFunEq ▸ hHomA, hFunEq ▸ hContA, fun x m n ↦ by simpa using hMeanI x m n⟩

/-! ### 3. Maximum-Entropy Wishart Law, Gibbs Optimality, and Bartlett-Gamma Construction -/

/-- Relation between the Frobenius Euclidean volume measure on `SymMatrix6` and
`symmetricLebesgue 6` with Jacobian factor `2 ^ (15 / 2)`. -/
theorem volume_symMatrix6_eq_smul_symmetricLebesgue :
    (volume : Measure SymMatrix6) =
      ENNReal.ofReal ((2 : ℝ) ^ ((15 : ℝ) / 2)) • TauCeti.symmetricLebesgue 6 := by
  simpa [show ((6 : ℝ) * ((6 : ℝ) - 1)) / 4 = (15 : ℝ) / 2 by norm_num] using
    TauCeti.volume_symmetricMatrix_eq_smul_symmetricLebesgue 6

private theorem eleven_lt_seven_div_sq {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) :
    11 < 7 / δc ^ 2 := by
  have hsq : δc ^ 2 < 7 / 11 := by
    calc δc ^ 2 < √(7 / 11) ^ 2 := (sq_lt_sq₀ hδ₀.le (Real.sqrt_nonneg _)).mpr hδ₁
      _ = 7 / 11 := Real.sq_sqrt (by norm_num)
  rw [lt_div_iff₀ (sq_pos_of_pos hδ₀)]; nlinarith

private theorem posDef_maxEntScale {δc : ℝ} (hδ₀ : 0 < δc) :
    (((δc ^ 2 / 7) • (1 : Matrix (Fin 6) (Fin 6) ℝ))).PosDef :=
  Matrix.PosDef.one.smul (by positivity)

/-- Real-valued probability density of `maxEntMatrixMeasure δc` with respect to the Frobenius
Euclidean volume measure on `SymMatrix6`. -/
def maxEntPdf (δc : ℝ) (A : SymMatrix6) : ℝ :=
  (2 : ℝ) ^ (-(15 : ℝ) / 2) *
    TauCeti.Probability.nonsingularWishartPDFReal (7 / δc ^ 2)
      ((δc ^ 2 / 7) • (1 : Matrix (Fin 6) (Fin 6) ℝ)) A

theorem maxEntPdf_def (δc : ℝ) :
    maxEntPdf δc = fun A ↦ (2 : ℝ) ^ (-(15 : ℝ) / 2) *
      TauCeti.Probability.nonsingularWishartPDFReal (7 / δc ^ 2)
        ((δc ^ 2 / 7) • (1 : Matrix (Fin 6) (Fin 6) ℝ)) A := by
  unfold maxEntPdf; rfl

@[simp]
theorem maxEntPdf_apply (δc : ℝ) (A : SymMatrix6) :
    maxEntPdf δc A = (2 : ℝ) ^ (-(15 : ℝ) / 2) *
      TauCeti.Probability.nonsingularWishartPDFReal (7 / δc ^ 2)
        ((δc ^ 2 / 7) • (1 : Matrix (Fin 6) (Fin 6) ℝ)) A := by
  unfold maxEntPdf; rfl

/-- For `δc ∈ (0, √(7 / 11))`, `maxEntMatrixMeasure δc` is a probability measure on `SymMatrix6`. -/
theorem isProbabilityMeasure_maxEntMatrixMeasure {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) :
    IsProbabilityMeasure (maxEntMatrixMeasure δc) := by
  rw [maxEntMatrixMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure
    (posDef_maxEntScale hδ₀) (by linarith [eleven_lt_seven_div_sq hδ₀ hδ₁])

/-- `maxEntMatrixMeasure δc` is concentrated on positive-definite `6 × 6` symmetric matrices. -/
theorem ae_posDef_maxEntMatrixMeasure (δc : ℝ) :
    ∀ᵐ A : SymMatrix6 ∂(maxEntMatrixMeasure δc), (A : Matrix (Fin 6) (Fin 6) ℝ).PosDef := by
  rw [maxEntMatrixMeasure_def]
  exact TauCeti.Probability.ae_posDef_nonsingularWishartMeasure _ _

/-- Explicit Wishart density of `maxEntMatrixMeasure δc` with respect to `symmetricLebesgue 6` and
`volume` on `SymMatrix6`, proportional on `PosDef` to
`(det C) ^ (7 * (1 - δc ^ 2) / (2 * δc ^ 2)) * exp (-7 * trace C / (2 * δc ^ 2))`. -/
theorem maxEntMatrixMeasure_density {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) :
    maxEntMatrixMeasure δc =
      (TauCeti.symmetricLebesgue 6).withDensity
        (TauCeti.Probability.nonsingularWishartPDF (7 / δc ^ 2)
          ((δc ^ 2 / 7) • (1 : Matrix (Fin 6) (Fin 6) ℝ))) ∧
    maxEntMatrixMeasure δc =
      (volume : Measure SymMatrix6).withDensity (fun A ↦ ENNReal.ofReal (maxEntPdf δc A)) ∧
    ∃ c > 0, ∀ A : SymMatrix6,
      ((A : Matrix (Fin 6) (Fin 6) ℝ).PosDef →
        maxEntPdf δc A =
          c * (A : Matrix (Fin 6) (Fin 6) ℝ).det ^ (7 * (1 - δc ^ 2) / (2 * δc ^ 2)) *
            Real.exp (-7 * (A : Matrix (Fin 6) (Fin 6) ℝ).trace / (2 * δc ^ 2))) ∧
      (¬ (A : Matrix (Fin 6) (Fin 6) ℝ).PosDef → maxEntPdf δc A = 0) := by
  have hn : (6 : ℝ) - 1 < 7 / δc ^ 2 := by linarith [eleven_lt_seven_div_sq hδ₀ hδ₁]
  have hS := posDef_maxEntScale hδ₀
  have hSym : maxEntMatrixMeasure δc = (TauCeti.symmetricLebesgue 6).withDensity
      (TauCeti.Probability.nonsingularWishartPDF (7 / δc ^ 2)
        ((δc ^ 2 / 7) • (1 : Matrix (Fin 6) (Fin 6) ℝ))) := by
    rw [maxEntMatrixMeasure_def]
    exact TauCeti.Probability.nonsingularWishartMeasure_of_posDef hS hn
  have hVol : maxEntMatrixMeasure δc =
      (volume : Measure SymMatrix6).withDensity (fun A ↦ ENNReal.ofReal (maxEntPdf δc A)) := by
    rw [hSym, volume_symMatrix6_eq_smul_symmetricLebesgue, withDensity_smul_measure,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1; ext A
    rw [Pi.smul_apply, smul_eq_mul, maxEntPdf_apply, ← ENNReal.ofReal_mul (by positivity),
      ← mul_assoc, ← Real.rpow_add two_pos]
    norm_num [TauCeti.Probability.nonsingularWishartPDF_def]
  let S : Matrix (Fin 6) (Fin 6) ℝ := (δc ^ 2 / 7) • 1
  let denom : ℝ := (2 : ℝ) ^ ((7 / δc ^ 2) * (6 : ℝ) / 2) * S.det ^ ((7 / δc ^ 2) / 2) *
    TauCeti.multivariateGamma 6 ((7 / δc ^ 2) / 2)
  have hpos := (TauCeti.Probability.nonsingularWishartPDFReal_pos_iff hS hn
    (A := ⟨1, IsSelfAdjoint.one _⟩)).mpr Matrix.PosDef.one
  rw [TauCeti.Probability.nonsingularWishartPDFReal_of_posDef _ _ Matrix.PosDef.one] at hpos
  have hnum : 0 < ((⟨1, IsSelfAdjoint.one _⟩ : SymMatrix6) : Matrix (Fin 6) (Fin 6) ℝ).det ^
      (((7 / δc ^ 2) - 6 - 1) / 2) *
      Real.exp (-Matrix.trace (S⁻¹ * ((⟨1, IsSelfAdjoint.one _⟩ : SymMatrix6) :
        Matrix (Fin 6) (Fin 6) ℝ)) / 2) := by
    change 0 < (1 : Matrix (Fin 6) (Fin 6) ℝ).det ^ _ * _; rw [Matrix.det_one]; positivity
  have hd : 0 < denom := ((div_pos_iff.mp hpos).resolve_right fun h ↦ by linarith [h.1]).2
  refine ⟨hSym, hVol, (2 : ℝ) ^ (-(15 : ℝ) / 2) / denom, div_pos (by positivity) hd, fun A ↦
    ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩⟩
  · rw [maxEntPdf_apply, TauCeti.Probability.nonsingularWishartPDFReal_of_posDef _ _ hA]
    have hne : δc ^ 2 ≠ 0 := (sq_pos_of_pos hδ₀).ne'
    have hSinv : S⁻¹ = (7 / δc ^ 2) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
      apply Matrix.inv_eq_right_inv
      simp only [S, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      rw [show (7 / δc ^ 2) * (δc ^ 2 / 7) = 1 by field_simp, one_smul]
    have hexp1 : ((7 / δc ^ 2) - ((6 : ℕ) : ℝ) - 1) / 2 = 7 * (1 - δc ^ 2) / (2 * δc ^ 2) := by
      push_cast; field_simp; ring
    have hexp2 : -Matrix.trace ((((δc ^ 2 / 7) • (1 : Matrix (Fin 6) (Fin 6) ℝ))⁻¹) *
        (A : Matrix (Fin 6) (Fin 6) ℝ)) / 2 =
        -7 * (A : Matrix (Fin 6) (Fin 6) ℝ).trace / (2 * δc ^ 2) := by
      change -Matrix.trace (S⁻¹ * _) / 2 = _
      rw [hSinv, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]; ring
    rw [hexp1, hexp2]; dsimp only [denom, S]; push_cast; ring
  · rw [maxEntPdf_apply, TauCeti.Probability.nonsingularWishartPDFReal_of_not_posDef _ _ hA,
      mul_zero]

/-- Entrywise unit-matrix expectation `E{[C]} = [I₆]` under `maxEntMatrixMeasure δc`. -/
theorem integral_coe_apply_maxEntMatrixMeasure {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (i j : Fin 6) :
    ∫ A : SymMatrix6, (A : Matrix (Fin 6) (Fin 6) ℝ) i j ∂(maxEntMatrixMeasure δc) =
      (1 : Matrix (Fin 6) (Fin 6) ℝ) i j := by
  have hn : (6 : ℝ) - 1 < 7 / δc ^ 2 := by linarith [eleven_lt_seven_div_sq hδ₀ hδ₁]
  rw [maxEntMatrixMeasure_def,
    TauCeti.Probability.integral_coe_apply_nonsingularWishartMeasure (posDef_maxEntScale hδ₀) hn]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hne : δc ^ 2 ≠ 0 := (sq_pos_of_pos hδ₀).ne'
  rw [← mul_assoc, show (7 / δc ^ 2) * (δc ^ 2 / 7) = 1 by field_simp, one_mul]

/-- Finiteness of `E{|log det [C]|}` under `maxEntMatrixMeasure δc`. -/
theorem integrable_log_det_maxEntMatrixMeasure {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) :
    Integrable (fun A : SymMatrix6 ↦ Real.log ((A : Matrix (Fin 6) (Fin 6) ℝ).det))
      (maxEntMatrixMeasure δc) := by
  have hn11 := eleven_lt_seven_div_sq hδ₀ hδ₁
  have hn : (6 : ℝ) - 1 < 7 / δc ^ 2 := by linarith
  have hS := posDef_maxEntScale hδ₀
  have hInt (q : ℝ) (hq : -((7 / δc ^ 2 - (6 : ℝ) + 1) / 2) < q) :
      Integrable (fun A : SymMatrix6 ↦ (A : Matrix (Fin 6) (Fin 6) ℝ).det ^ q)
        (maxEntMatrixMeasure δc) := by
    rw [maxEntMatrixMeasure_def,
      TauCeti.Probability.integrable_rpow_det_nonsingularWishartMeasure_iff (by decide) hS hn]
    exact hq
  have hMeas : Measurable fun A : SymMatrix6 ↦ Real.log ((A : Matrix (Fin 6) (Fin 6) ℝ).det) := by
    have hdet_meas : Measurable fun A : SymMatrix6 ↦ (A : Matrix (Fin 6) (Fin 6) ℝ).det := by
      simp_rw [Matrix.det_apply']
      refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_mul ?_ _
      exact Finset.measurable_prod _ fun i _ ↦ selfAdjoint.measurable_coe_apply (σ i) i
    exact Real.measurable_log.comp hdet_meas
  refine ((hInt 1 (by linarith)).add (hInt (-1) (by linarith))).mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [ae_posDef_maxEntMatrixMeasure δc] with A hA
  have hx : 0 < (A : Matrix (Fin 6) (Fin 6) ℝ).det := hA.det_pos
  simp only [Pi.add_apply, Real.norm_eq_abs, Real.rpow_one, Real.rpow_neg_one]
  rcases le_or_gt 1 (A : Matrix (Fin 6) (Fin 6) ℝ).det with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    linarith [Real.log_le_sub_one_of_pos hx, inv_nonneg.mpr hx.le]
  · rw [abs_of_neg (Real.log_neg hx h1), ← Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hx)]

/-- Dispersion identity `E{‖[C] - [I₆]‖_F²} / 6 = δ_c²` under `maxEntMatrixMeasure δc`. -/
theorem dispersion_maxEntMatrixMeasure {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) :
    (∫ A : SymMatrix6,
        frobeniusNorm ((A : Matrix (Fin 6) (Fin 6) ℝ) - 1) ^ 2 ∂(maxEntMatrixMeasure δc)) / 6 =
      δc ^ 2 := by
  have hn : (6 : ℝ) - 1 < 7 / δc ^ 2 := by linarith [eleven_lt_seven_div_sq hδ₀ hδ₁]
  have hS := posDef_maxEntScale hδ₀
  have : IsProbabilityMeasure (maxEntMatrixMeasure δc) :=
    isProbabilityMeasure_maxEntMatrixMeasure hδ₀ hδ₁
  let entry (i j : Fin 6) : SymMatrix6 → ℝ := fun A ↦ (A : Matrix (Fin 6) (Fin 6) ℝ) i j
  have hLp : ∀ i j : Fin 6, MemLp (entry i j) 2 (maxEntMatrixMeasure δc) := fun i j ↦ by
    rw [maxEntMatrixMeasure_def]
    exact TauCeti.Probability.memLp_coe_apply_nonsingularWishartMeasure _ _ i j 2
  have hTerm : ∀ i j : Fin 6,
      ∫ A : SymMatrix6, (entry i j A - (1 : Matrix (Fin 6) (Fin 6) ℝ) i j) ^ 2
        ∂(maxEntMatrixMeasure δc) = (δc ^ 2 / 7) * (1 + if i = j then (1 : ℝ) else 0) := by
    intro i j
    rw [← integral_coe_apply_maxEntMatrixMeasure hδ₀ hδ₁ i j,
      ← variance_eq_integral (hLp i j).aemeasurable, ← covariance_self (hLp i j).aemeasurable,
      maxEntMatrixMeasure_def,
      TauCeti.Probability.covariance_coe_apply_nonsingularWishartMeasure hS hn i j i j]
    have hne : δc ^ 2 ≠ 0 := (sq_pos_of_pos hδ₀).ne'
    by_cases hij : i = j
    · subst hij; simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, ↓reduceIte]
      field_simp
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne hij,
        Matrix.one_apply_ne (Ne.symm hij), smul_eq_mul, hij, ↓reduceIte]
      field_simp; ring
  have hSum : (fun A : SymMatrix6 ↦ frobeniusNorm ((A : Matrix (Fin 6) (Fin 6) ℝ) - 1) ^ 2) =
      fun A ↦ ∑ p : Fin 6 × Fin 6,
        (entry p.1 p.2 A - (1 : Matrix (Fin 6) (Fin 6) ℝ) p.1 p.2) ^ 2 := by
    ext A; simp [frobeniusNorm_sq, entry, Fintype.sum_prod_type]
  rw [hSum, integral_finsetSum _ fun p _ ↦ ((hLp p.1 p.2).sub (memLp_const _)).integrable_sq]
  simp_rw [hTerm, ← Finset.mul_sum]
  have hcard : (∑ p : Fin 6 × Fin 6, (1 + if p.1 = p.2 then (1 : ℝ) else 0)) = 42 := by
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_six]
  rw [hcard]; ring

private theorem maxEntPdf_withDensity_bridge {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (g : SymMatrix6 → ℝ) :
    (Integrable (fun A : SymMatrix6 ↦ maxEntPdf δc A * g A) ↔
      Integrable g (maxEntMatrixMeasure δc)) ∧
    ∫ A : SymMatrix6, maxEntPdf δc A * g A = ∫ A : SymMatrix6, g A ∂(maxEntMatrixMeasure δc) := by
  have hn : (6 : ℝ) - 1 < 7 / δc ^ 2 := by linarith [eleven_lt_seven_div_sq hδ₀ hδ₁]
  have hS := posDef_maxEntScale hδ₀
  have hVol := (maxEntMatrixMeasure_density hδ₀ hδ₁).2.1
  have hMeas : Measurable (maxEntPdf δc) := by
    rw [maxEntPdf_def]
    exact (TauCeti.Probability.measurable_nonsingularWishartPDFReal _ _).const_mul _
  have hNonneg : ∀ A, 0 ≤ maxEntPdf δc A := fun A ↦ by
    rw [maxEntPdf_apply]
    exact mul_nonneg (by positivity)
      (TauCeti.Probability.nonsingularWishartPDFReal_nonneg hS hn A)
  let fNN : SymMatrix6 → ℝ≥0 := fun A ↦ Real.toNNReal (maxEntPdf δc A)
  have hWith : maxEntMatrixMeasure δc =
      (volume : Measure SymMatrix6).withDensity (fun A ↦ (fNN A : ℝ≥0∞)) := by
    rw [hVol]; rfl
  refine ⟨?_, ?_⟩
  · rw [hWith, integrable_withDensity_iff_integrable_smul hMeas.real_toNNReal]
    refine integrable_congr (Filter.Eventually.of_forall fun A ↦ ?_)
    change maxEntPdf δc A * g A = (maxEntPdf δc A).toNNReal • g A
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hNonneg A), smul_eq_mul]
  · rw [hVol, integral_withDensity_eq_integral_toReal_smul (Measurable.ennreal_ofReal hMeas)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr with A; rw [ENNReal.toReal_ofReal (hNonneg A), smul_eq_mul]

private theorem integrable_trace_maxEntMatrixMeasure {δc : ℝ} (hδ₀ : 0 < δc)
    (hδ₁ : δc < √(7 / 11)) :
    Integrable (fun A : SymMatrix6 ↦ ((A : Matrix (Fin 6) (Fin 6) ℝ)).trace)
        (maxEntMatrixMeasure δc) ∧
      ∫ A : SymMatrix6, ((A : Matrix (Fin 6) (Fin 6) ℝ)).trace ∂(maxEntMatrixMeasure δc) = 6 := by
  have : IsProbabilityMeasure (maxEntMatrixMeasure δc) :=
    isProbabilityMeasure_maxEntMatrixMeasure hδ₀ hδ₁
  have hDiag : ∀ i : Fin 6,
      Integrable (fun A : SymMatrix6 ↦ (A : Matrix (Fin 6) (Fin 6) ℝ) i i)
        (maxEntMatrixMeasure δc) := fun i ↦ by
    have hLp : MemLp (fun A : SymMatrix6 ↦ (A : Matrix (Fin 6) (Fin 6) ℝ) i i) 2
        (maxEntMatrixMeasure δc) := by
      rw [maxEntMatrixMeasure_def]
      exact TauCeti.Probability.memLp_coe_apply_nonsingularWishartMeasure _ _ i i 2
    exact hLp.integrable one_le_two
  simp_rw [Matrix.trace, Matrix.diag_apply]
  refine ⟨integrable_finsetSum _ fun i _ ↦ hDiag i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ hDiag i]
  simp [integral_coe_apply_maxEntMatrixMeasure hδ₀ hδ₁]

/-- The entropy integrand `p_{[C]} log p_{[C]}` of `maxEntPdf δc` is integrable on `SymMatrix6`. -/
theorem integrable_maxEntPdf_mul_log {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) :
    Integrable (fun A : SymMatrix6 ↦ maxEntPdf δc A * Real.log (maxEntPdf δc A)) := by
  have : IsProbabilityMeasure (maxEntMatrixMeasure δc) :=
    isProbabilityMeasure_maxEntMatrixMeasure hδ₀ hδ₁
  rcases (maxEntMatrixMeasure_density hδ₀ hδ₁).2.2 with ⟨c, hc_pos, hpdf⟩
  let L : SymMatrix6 → ℝ := fun A ↦
    Real.log c + (7 * (1 - δc ^ 2) / (2 * δc ^ 2)) * Real.log ((A : Matrix (Fin 6) (Fin 6) ℝ).det) -
      (7 / (2 * δc ^ 2)) * ((A : Matrix (Fin 6) (Fin 6) ℝ)).trace
  have hEq : (fun A ↦ maxEntPdf δc A * Real.log (maxEntPdf δc A)) =
      fun A ↦ maxEntPdf δc A * L A := by
    ext A; by_cases hA : (A : Matrix (Fin 6) (Fin 6) ℝ).PosDef
    · have hp := (hpdf A).1 hA
      have hd := hA.det_pos
      have hr := Real.rpow_pos_of_pos hd (7 * (1 - δc ^ 2) / (2 * δc ^ 2))
      rw [hp]; congr 1
      rw [Real.log_mul (mul_pos hc_pos hr).ne' (Real.exp_pos _).ne',
        Real.log_mul hc_pos.ne' hr.ne', Real.log_rpow hd, Real.log_exp]
      dsimp only [L]; ring
    · rw [(hpdf A).2 hA, zero_mul, zero_mul]
  rw [hEq, (maxEntPdf_withDensity_bridge hδ₀ hδ₁ L).1]
  exact ((integrable_const _).add
    ((integrable_log_det_maxEntMatrixMeasure hδ₀ hδ₁).const_mul _)).sub
    ((integrable_trace_maxEntMatrixMeasure hδ₀ hδ₁).1.const_mul _)

/-- Maximum-Entropy Gibbs optimality: among all probability densities `q` on `SymMatrix6` supported
on `PosDef` with mean `I₆`, matching expected `log det`, and finite differential entropy,
`maxEntPdf δc` maximizes `-∫ q log q`. -/
theorem maxEnt_gibbs_entropy_le {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    {q : SymMatrix6 → ℝ} (hq_nonneg : ∀ A : SymMatrix6, 0 ≤ q A)
    (hq_supp : ∀ A : SymMatrix6, ¬ (A : Matrix (Fin 6) (Fin 6) ℝ).PosDef → q A = 0)
    (hq_int : Integrable q) (hq_prob : ∫ A : SymMatrix6, q A = 1)
    (hq_mean_int : ∀ i j : Fin 6,
      Integrable (fun A : SymMatrix6 ↦ q A * (A : Matrix (Fin 6) (Fin 6) ℝ) i j))
    (hq_mean : ∀ i j : Fin 6, ∫ A : SymMatrix6, q A * (A : Matrix (Fin 6) (Fin 6) ℝ) i j =
      (1 : Matrix (Fin 6) (Fin 6) ℝ) i j)
    (hq_log_int : Integrable
      (fun A : SymMatrix6 ↦ q A * Real.log ((A : Matrix (Fin 6) (Fin 6) ℝ).det)))
    (hq_log : ∫ A : SymMatrix6, q A * Real.log ((A : Matrix (Fin 6) (Fin 6) ℝ).det) =
      ∫ A : SymMatrix6, Real.log ((A : Matrix (Fin 6) (Fin 6) ℝ).det) ∂(maxEntMatrixMeasure δc))
    (hq_ent : Integrable (fun A : SymMatrix6 ↦ q A * Real.log (q A))) :
    -∫ A : SymMatrix6, q A * Real.log (q A) ≤
      -∫ A : SymMatrix6, maxEntPdf δc A * Real.log (maxEntPdf δc A) := by
  have hn : (6 : ℝ) - 1 < 7 / δc ^ 2 := by linarith [eleven_lt_seven_div_sq hδ₀ hδ₁]
  have hS := posDef_maxEntScale hδ₀
  have : IsProbabilityMeasure (maxEntMatrixMeasure δc) :=
    isProbabilityMeasure_maxEntMatrixMeasure hδ₀ hδ₁
  rcases (maxEntMatrixMeasure_density hδ₀ hδ₁).2.2 with ⟨c, hc_pos, hpdf⟩
  let α := 7 * (1 - δc ^ 2) / (2 * δc ^ 2)
  let β := 7 / (2 * δc ^ 2)
  let L : SymMatrix6 → ℝ := fun A ↦
    Real.log c + α * Real.log ((A : Matrix (Fin 6) (Fin 6) ℝ).det) -
      β * ((A : Matrix (Fin 6) (Fin 6) ℝ)).trace
  have hLogP : ∀ A : SymMatrix6, (A : Matrix (Fin 6) (Fin 6) ℝ).PosDef →
      Real.log (maxEntPdf δc A) = L A := fun A hA ↦ by
    have hd := hA.det_pos
    have hr := Real.rpow_pos_of_pos hd α
    rw [(hpdf A).1 hA, Real.log_mul (mul_pos hc_pos hr).ne' (Real.exp_pos _).ne',
      Real.log_mul hc_pos.ne' hr.ne', Real.log_rpow hd, Real.log_exp]
    dsimp only [L, α, β]; ring
  have hqL_eq : (fun A ↦ q A * Real.log (maxEntPdf δc A)) = fun A ↦ q A * L A := by
    ext A; by_cases hA : (A : Matrix (Fin 6) (Fin 6) ℝ).PosDef
    · rw [hLogP A hA]
    · rw [hq_supp A hA, zero_mul, zero_mul]
  have hpL_eq : (fun A ↦ maxEntPdf δc A * Real.log (maxEntPdf δc A)) =
      fun A ↦ maxEntPdf δc A * L A := by
    ext A; by_cases hA : (A : Matrix (Fin 6) (Fin 6) ℝ).PosDef
    · rw [hLogP A hA]
    · rw [(hpdf A).2 hA, zero_mul, zero_mul]
  have hqTr_eq : (fun A : SymMatrix6 ↦ q A * ((A : Matrix (Fin 6) (Fin 6) ℝ)).trace) =
      fun A ↦ ∑ i : Fin 6, q A * (A : Matrix (Fin 6) (Fin 6) ℝ) i i := by
    ext A; simp [Matrix.trace, Finset.mul_sum]
  have hqTr_int : Integrable (fun A : SymMatrix6 ↦ q A * ((A : Matrix (Fin 6) (Fin 6) ℝ)).trace) :=
    hqTr_eq ▸ integrable_finsetSum _ fun i _ ↦ hq_mean_int i i
  have hqTr_val : ∫ A : SymMatrix6, q A * ((A : Matrix (Fin 6) (Fin 6) ℝ)).trace = 6 := by
    rw [hqTr_eq, integral_finsetSum _ fun i _ ↦ hq_mean_int i i]; simp [hq_mean]
  rcases integrable_trace_maxEntMatrixMeasure hδ₀ hδ₁ with ⟨hpTr_int, hpTr_val⟩
  have hq_exp : (fun A ↦ q A * L A) = fun A ↦
      (q A * Real.log c + α * (q A * Real.log ((A : Matrix (Fin 6) (Fin 6) ℝ).det))) -
        β * (q A * ((A : Matrix (Fin 6) (Fin 6) ℝ)).trace) := by ext A; dsimp only [L]; ring
  have hq12 : Integrable (fun A : SymMatrix6 ↦
      q A * Real.log c + α * (q A * Real.log ((A : Matrix (Fin 6) (Fin 6) ℝ).det))) :=
    (hq_int.mul_const _).add (hq_log_int.const_mul _)
  have hp12 : Integrable (fun A : SymMatrix6 ↦
      Real.log c + α * Real.log ((A : Matrix (Fin 6) (Fin 6) ℝ).det))
      (maxEntMatrixMeasure δc) :=
    (integrable_const _).add ((integrable_log_det_maxEntMatrixMeasure hδ₀ hδ₁).const_mul _)
  have hqL_int : Integrable (fun A ↦ q A * Real.log (maxEntPdf δc A)) := by
    rw [hqL_eq, hq_exp]; exact hq12.sub (hqTr_int.const_mul _)
  have hCross : ∫ A : SymMatrix6, q A * Real.log (maxEntPdf δc A) =
      ∫ A : SymMatrix6, maxEntPdf δc A * Real.log (maxEntPdf δc A) := by
    rw [hqL_eq, hpL_eq, (maxEntPdf_withDensity_bridge hδ₀ hδ₁ L).2, hq_exp,
      integral_sub hq12 (hqTr_int.const_mul _),
      integral_add (hq_int.mul_const _) (hq_log_int.const_mul _),
      integral_mul_const, integral_const_mul, integral_const_mul, hq_prob, hq_log, hqTr_val]
    dsimp only [L]
    rw [integral_sub hp12 (hpTr_int.const_mul _),
      integral_add (integrable_const _)
        ((integrable_log_det_maxEntMatrixMeasure hδ₀ hδ₁).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hpTr_val]
    ring
  have hp_int : Integrable (maxEntPdf δc) := by
    simpa only [mul_one] using
      (maxEntPdf_withDensity_bridge hδ₀ hδ₁ (fun _ ↦ 1)).1.mpr (integrable_const 1)
  have hp_prob : ∫ A : SymMatrix6, maxEntPdf δc A = 1 := by
    simpa only [mul_one, integral_const, probReal_univ, one_smul] using
      (maxEntPdf_withDensity_bridge hδ₀ hδ₁ (fun _ ↦ (1 : ℝ))).2
  have hGibbs : ∫ A : SymMatrix6, (q A * Real.log (maxEntPdf δc A) - q A * Real.log (q A)) ≤
      ∫ A : SymMatrix6, (maxEntPdf δc A - q A) := by
    refine integral_mono (hqL_int.sub hq_ent) (hp_int.sub hq_int) fun A ↦ ?_
    rcases eq_or_lt_of_le (hq_nonneg A) with hq0 | hq_pos
    · rw [← hq0, zero_mul, zero_mul, sub_zero, sub_zero, maxEntPdf_apply]
      exact mul_nonneg (by positivity)
        (TauCeti.Probability.nonsingularWishartPDFReal_nonneg hS hn A)
    · have hA : (A : Matrix (Fin 6) (Fin 6) ℝ).PosDef := by
        by_contra hnot; exact hq_pos.ne' (hq_supp A hnot)
      have hp_pos : 0 < maxEntPdf δc A := by
        rw [maxEntPdf_apply]
        exact mul_pos (by positivity)
          ((TauCeti.Probability.nonsingularWishartPDFReal_pos_iff hS hn).mpr hA)
      have hdiv : q A * Real.log (maxEntPdf δc A) - q A * Real.log (q A) =
          q A * Real.log (maxEntPdf δc A / q A) := by
        rw [Real.log_div hp_pos.ne' hq_pos.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)) hq_pos.le
      have hcancel : q A * (maxEntPdf δc A / q A - 1) = maxEntPdf δc A - q A := by
        field_simp [hq_pos.ne']
      linarith
  rw [integral_sub hqL_int hq_ent, integral_sub hp_int hq_int, hp_prob, hq_prob, sub_self,
    hCross] at hGibbs
  linarith

/-- Shape parameter formula `α_m = (7 / δ_c² - m) / 2` for `δ_c > 0`. -/
theorem alphaShape_eq_div {δc : ℝ} (hδ₀ : 0 < δc) (m : Fin 6) :
    alphaShape δc m = (7 / δc ^ 2 - (m.1 : ℝ)) / 2 := by
  rw [alphaShape_apply, sigmaC_apply, div_pow, Real.sq_sqrt (by norm_num)]
  have : δc ^ 2 ≠ 0 := (sq_pos_of_pos hδ₀).ne'
  field_simp

/-- For `δ_c ∈ (0, √(7 / 11))`, every shape parameter `α_m` strictly exceeds `3`. -/
theorem three_lt_alphaShape {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (m : Fin 6) :
    3 < alphaShape δc m := by
  rw [alphaShape_eq_div hδ₀]
  have hm : (m.1 : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ m.2
  linarith [eleven_lt_seven_div_sq hδ₀ hδ₁]

/-- The shape parameters strictly decrease with the row index: `m₁ < m₂ → α_{m₂} < α_{m₁}`. -/
theorem alphaShape_strictAnti (δc : ℝ) : StrictAnti (alphaShape δc) := fun m₁ m₂ hlt ↦ by
  rw [alphaShape_apply, alphaShape_apply]
  have hm : (m₁.1 : ℝ) < (m₂.1 : ℝ) := Nat.cast_lt.mpr hlt
  linarith

private theorem gammaTransform_pos {α : ℝ} (hα : 0 < α) (b : ℝ) : 0 < gammaTransform b α := by
  rw [gammaTransform_apply]
  exact TauCeti.inverseRegularizedGamma_pos hα
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero b⟩

/-- Measurability of `b ↦ gammaTransform b α`. -/
theorem measurable_gammaTransform (α : ℝ) : Measurable fun b : ℝ ↦ gammaTransform b α := by
  simp_rw [gammaTransform_apply]
  exact TauCeti.measurable_inverseRegularizedGamma.comp
    (measurable_const.prodMk (monotone_cdf _).measurable)

private theorem hasLaw_gammaTransform_gaussian {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {X : Θ → ℝ} {α : ℝ} (hα : 0 < α) (hX : HasLaw X (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ gammaTransform (X ω) α) (gammaMeasure α 1) P := by
  have : IsProbabilityMeasure (gammaMeasure α 1) := isProbabilityMeasure_gammaMeasure hα zero_lt_one
  have : NullSingletonClass (gaussianReal 0 1) := ⟨fun x ↦ by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_singleton, volume_singleton, zero_smul, lintegral_zero_measure]⟩
  have hmap : (gaussianReal 0 1).map (fun b ↦ gammaTransform b α) = gammaMeasure α 1 := by
    have hfun : (fun b ↦ gammaTransform b α) =
        (gammaMeasure α 1).quantile ∘ cdf (gaussianReal 0 1) := by
      ext b; simp [gammaTransform_apply, TauCeti.inverseRegularizedGamma_eq_quantile hα]
    rw [hfun, ← Measure.map_map (Measure.measurable_quantile _) (monotone_cdf _).measurable,
      Measure.cdf_map_eq_volume_restrict, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      Measure.map_quantile_volume_Ioo]
  exact HasLaw.fun_comp ⟨(measurable_gammaTransform α).aemeasurable, hmap⟩ hX

private theorem integral_gammaTransform_gaussian {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {X : Θ → ℝ} {α : ℝ} (hα : 0 < α) (hX : HasLaw X (gaussianReal 0 1) P) :
    ∫ ω, gammaTransform (X ω) α ∂P = α := by
  rw [(hasLaw_gammaTransform_gaussian hα hX).integral_eq]
  simpa using TauCeti.Probability.integral_id_gammaMeasure hα zero_lt_one

/-- Symmetry (`IsSelfAdjoint`) of the Gram matrix `gramMatrixField δc g = Lᵀ L`. -/
theorem isSelfAdjoint_gramMatrixField (δc : ℝ) (g : TauCeti.upperTriangle 6 → ℝ) :
    IsSelfAdjoint (gramMatrixField δc g) := by
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    gramMatrixField_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `gramMatrixField δc g` packaged in the space `SymMatrix6` of `6 × 6` real symmetric matrices. -/
def gramMatrixSym (δc : ℝ) (g : TauCeti.upperTriangle 6 → ℝ) : SymMatrix6 :=
  ⟨gramMatrixField δc g, isSelfAdjoint_gramMatrixField δc g⟩

theorem gramMatrixSym_def (δc : ℝ) (g : TauCeti.upperTriangle 6 → ℝ) :
    gramMatrixSym δc g = ⟨gramMatrixField δc g, isSelfAdjoint_gramMatrixField δc g⟩ := by
  unfold gramMatrixSym; rfl

@[simp]
theorem coe_gramMatrixSym (δc : ℝ) (g : TauCeti.upperTriangle 6 → ℝ) :
    ((gramMatrixSym δc g : SymMatrix6) : Matrix (Fin 6) (Fin 6) ℝ) = gramMatrixField δc g := by
  unfold gramMatrixSym; rfl

/-- Deterministic upper-triangularity, diagonal positivity, and positive-definiteness of
`upperFactorMatrix δc g` and `gramMatrixField δc g` for `δ_c ∈ (0, √(7 / 11))`. -/
theorem posDef_gramMatrixField {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (g : TauCeti.upperTriangle 6 → ℝ) :
    (upperFactorMatrix δc g).BlockTriangular id ∧
      (∀ m : Fin 6, 0 < upperFactorMatrix δc g m m) ∧ (gramMatrixField δc g).PosDef := by
  have htri : (upperFactorMatrix δc g).BlockTriangular id := fun i j hij ↦
    upperFactorMatrix_of_gt δc g hij
  have hdiag : ∀ m : Fin 6, 0 < upperFactorMatrix δc g m m := fun m ↦ by
    rw [upperFactorMatrix_diag]
    have hσ : 0 < sigmaC δc := by rw [sigmaC_apply]; positivity
    have hγ := gammaTransform_pos (zero_lt_three.trans (three_lt_alphaShape hδ₀ hδ₁ m))
      (g ⟨(m, m), le_rfl⟩)
    exact mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
  have hdet : IsUnit (upperFactorMatrix δc g).det := by
    rw [Matrix.det_of_isUpperTriangular htri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ (hdiag m).ne'
  have hinj : Function.Injective (upperFactorMatrix δc g).mulVec := by
    intro u v huv
    calc u = (upperFactorMatrix δc g)⁻¹ *ᵥ ((upperFactorMatrix δc g) *ᵥ u) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (upperFactorMatrix δc g)⁻¹ *ᵥ ((upperFactorMatrix δc g) *ᵥ v) := by rw [huv]
      _ = v := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  refine ⟨htri, hdiag, ?_⟩
  rw [gramMatrixField_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.one.conjTranspose_mul_mul_same hinj

/-- Mutual independence of the 21 upper-triangular entries of `upperFactorMatrix δc (G · ω)`. -/
theorem iIndepFun_upperFactorMatrix_entries {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    (δc : ℝ) {G : TauCeti.upperTriangle 6 → Θ → ℝ} (hG : iIndepFun G P) :
    iIndepFun (fun (ij : TauCeti.upperTriangle 6) ω ↦
      upperFactorMatrix δc (fun k ↦ G k ω) ij.1.1 ij.1.2) P := by
  let φ : TauCeti.upperTriangle 6 → ℝ → ℝ := fun ij t ↦
    if ij.1.1 = ij.1.2 then sigmaC δc * √(2 * gammaTransform t (alphaShape δc ij.1.1))
    else sigmaC δc * t
  have hφ_meas : ∀ ij, Measurable (φ ij) := fun ij ↦ by
    dsimp only [φ]; split_ifs
    · exact ((measurable_gammaTransform _).const_mul 2).sqrt.const_mul _
    · exact measurable_id.const_mul _
  have hEq : (fun (ij : TauCeti.upperTriangle 6) ω ↦
      upperFactorMatrix δc (fun k ↦ G k ω) ij.1.1 ij.1.2) = fun ij ω ↦ φ ij (G ij ω) := by
    ext ij ω; dsimp only [φ]
    rcases eq_or_lt_of_le ij.2 with heq | hlt
    · have hij : (⟨(ij.1.1, ij.1.1), le_rfl⟩ : TauCeti.upperTriangle 6) = ij := by
        ext <;> simp [heq]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, ← heq, upperFactorMatrix_diag, hij]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, upperFactorMatrix_of_lt δc _ hlt]
  rw [hEq]; exact hG.comp φ hφ_meas

private def bartlettCoordMap (δc : ℝ) (ij : TauCeti.lowerTriangle 6) (b : ℝ) : ℝ :=
  if ij.1.1 = ij.1.2 then √(2 * gammaTransform b (alphaShape δc ij.1.1)) else b

private theorem transpose_upperFactorMatrix_eq_smul_lowerTriangleMatrix (δc : ℝ)
    (g : TauCeti.upperTriangle 6 → ℝ) :
    (upperFactorMatrix δc g)ᵀ = sigmaC δc • TauCeti.lowerTriangleMatrix 6
      (fun ij ↦ bartlettCoordMap δc ij (g (TauCeti.lowerTriangleEquivUpperTriangle 6 ij))) := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [upperFactorMatrix_of_gt δc g hij, TauCeti.lowerTriangleMatrix_apply_of_lt _ hij, mul_zero]
  · rw [upperFactorMatrix_diag, TauCeti.lowerTriangleMatrix_apply_of_le _ le_rfl]
    dsimp only [bartlettCoordMap]; simp only [↓reduceIte]
    have hij : (⟨(i, i), le_rfl⟩ : TauCeti.upperTriangle 6) =
        TauCeti.lowerTriangleEquivUpperTriangle 6 ⟨(i, i), le_rfl⟩ := by
      ext <;> simp [TauCeti.lowerTriangleEquivUpperTriangle_apply_coe]
    rw [hij]
  · rw [upperFactorMatrix_of_lt δc g hji, TauCeti.lowerTriangleMatrix_apply_of_le _ hji.le]
    dsimp only [bartlettCoordMap]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji.ne]
    congr 2; ext <;> simp [TauCeti.lowerTriangleEquivUpperTriangle_apply_coe]

/-- Bartlett-Wishart marginal law: if `G` consists of 21 mutually independent standard Gaussian
variables and `δ_c ∈ (0, √(7 / 11))`, then `gramMatrixSym δc (G · ω)` has law
`maxEntMatrixMeasure δc`. -/
theorem hasLaw_gramMatrixSym_maxEntMatrixMeasure {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    {G : TauCeti.upperTriangle 6 → Θ → ℝ} (hIndep : iIndepFun G P)
    (hGauss : ∀ ij : TauCeti.upperTriangle 6, HasLaw (G ij) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ gramMatrixSym δc (fun ij ↦ G ij ω)) (maxEntMatrixMeasure δc) P := by
  let n : ℝ := 7 / δc ^ 2
  have hn : (6 : ℝ) - 1 < n := by dsimp only [n]; linarith [eleven_lt_seven_div_sq hδ₀ hδ₁]
  let e := TauCeti.lowerTriangleEquivUpperTriangle 6
  let B : TauCeti.lowerTriangle 6 → Θ → ℝ := fun ij ω ↦ bartlettCoordMap δc ij (G (e ij) ω)
  have hBM : ∀ ij, Measurable (bartlettCoordMap δc ij) := fun ij ↦ by
    unfold bartlettCoordMap; split_ifs
    · exact ((measurable_gammaTransform _).const_mul 2).sqrt
    · exact measurable_id
  have hBLaw : ∀ ij, HasLaw (B ij) (TauCeti.Probability.bartlettCoordinateMeasure n ij) P := by
    intro ij; dsimp only [B, bartlettCoordMap]
    by_cases heq : ij.1.1 = ij.1.2
    · simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
      have hα_eq : alphaShape δc ij.1.1 = (n - (ij.1.1.1 : ℝ)) / 2 := alphaShape_eq_div hδ₀ ij.1.1
      have hα_pos : 0 < alphaShape δc ij.1.1 :=
        zero_lt_three.trans (three_lt_alphaShape hδ₀ hδ₁ ij.1.1)
      have hk_pos : 0 < n - (ij.1.1.1 : ℝ) := by linarith
      have hGam := hasLaw_gammaTransform_gaussian hα_pos (hGauss (e ij))
      have hChi : HasLaw (fun ω ↦ 2 * gammaTransform (G (e ij) ω) (alphaShape δc ij.1.1))
          (TauCeti.Probability.chiSquaredMeasure (n - (ij.1.1.1 : ℝ))) P :=
        HasLaw.fun_comp ⟨(measurable_id.const_mul 2).aemeasurable, by
          rw [TauCeti.Probability.gammaMeasure_map_const_mul zero_lt_two, hα_eq,
            TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk_pos]⟩ hGam
      exact HasLaw.fun_comp ⟨measurable_id.sqrt.aemeasurable, by
        rw [TauCeti.Probability.map_sqrt_chiSquaredMeasure hk_pos,
          TauCeti.Probability.bartlettCoordinateMeasure_of_eq n heq]⟩ hChi
    · simp only [heq, ↓reduceIte]
      rw [TauCeti.Probability.bartlettCoordinateMeasure_of_ne n heq]; exact hGauss (e ij)
  have hPi : HasLaw (fun ω ij ↦ B ij ω)
      (Measure.pi (TauCeti.Probability.bartlettCoordinateMeasure n)) P :=
    ((hIndep.precomp e.injective).comp (bartlettCoordMap δc) hBM).hasLaw_pi hBLaw
  let Cmat : Matrix (Fin 6) (Fin 6) ℝ := sigmaC δc • 1
  have hσ_pos : 0 < sigmaC δc := by rw [sigmaC_apply]; positivity
  have hCdet : Cmat.det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]; exact pow_ne_zero 6 hσ_pos.ne'
  let Φ : (TauCeti.lowerTriangle 6 → ℝ) → SymMatrix6 :=
    Matrix.symmetricCongruenceLinearMap Cmat ∘ TauCeti.lowerTriangleGram 6
  have hΦ_meas : Measurable Φ :=
    (LinearMap.continuous_of_finiteDimensional _).measurable.comp
      (TauCeti.measurable_lowerTriangleGram 6)
  have hGramEq : (fun ω ↦ gramMatrixSym δc (fun ij ↦ G ij ω)) = Φ ∘ fun ω ij ↦ B ij ω := by
    ext ω i j
    simp only [Function.comp_apply, Φ, coe_gramMatrixSym, gramMatrixField_def,
      Matrix.coe_symmetricCongruenceLinearMap_apply, TauCeti.coe_lowerTriangleGram]
    have hL := transpose_upperFactorMatrix_eq_smul_lowerTriangleMatrix δc (fun ij ↦ G ij ω)
    have hLt : upperFactorMatrix δc (fun ij ↦ G ij ω) =
        sigmaC δc • (TauCeti.lowerTriangleMatrix 6 (fun ij ↦ B ij ω))ᵀ := by
      simpa [B, e] using congrArg Matrix.transpose hL
    rw [hL, hLt]; simp [Cmat, B, e]
  rw [hGramEq]
  refine HasLaw.comp ⟨hΦ_meas.aemeasurable, ?_⟩ hPi
  dsimp only [Φ]
  rw [← Measure.map_map (LinearMap.continuous_of_finiteDimensional _).measurable
      (TauCeti.measurable_lowerTriangleGram 6),
    ← TauCeti.Probability.nonsingularWishartMeasure_one_eq_map_lowerTriangleGram hn,
    TauCeti.Probability.map_symmetricCongruenceLinearMap_nonsingularWishartMeasure_of_det_ne_zero
      n 1 hCdet, maxEntMatrixMeasure_def]
  congr 1
  simp only [Cmat, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.transpose_smul,
    Matrix.transpose_one, smul_smul]
  have hsc : sigmaC δc * sigmaC δc = δc ^ 2 / 7 := by
    rw [sigmaC_apply, div_mul_div_comm, Real.mul_self_sqrt (by norm_num), sq]
  rw [hsc]

/-- Pointwise operator-norm bound `‖[C]⁻¹‖₂² ≤ ‖[C]⁻¹‖_F²` and second-moment integrability of
`[C]⁻¹` for `δ_c ∈ (0, √(7 / 11))`. -/
theorem integrable_frobeniusNorm_inv_sq_gramMatrixField {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    {G : TauCeti.upperTriangle 6 → Θ → ℝ} (hIndep : iIndepFun G P)
    (hGauss : ∀ ij : TauCeti.upperTriangle 6, HasLaw (G ij) (gaussianReal 0 1) P) :
    (∀ ω, matrixOpNorm (gramMatrixField δc (fun ij ↦ G ij ω))⁻¹ ^ 2 ≤
        frobeniusNorm (gramMatrixField δc (fun ij ↦ G ij ω))⁻¹ ^ 2) ∧
      Integrable (fun ω ↦ frobeniusNorm (gramMatrixField δc (fun ij ↦ G ij ω))⁻¹ ^ 2) P ∧
      Integrable (fun ω ↦ matrixOpNorm (gramMatrixField δc (fun ij ↦ G ij ω))⁻¹ ^ 2) P ∧
      ∫ ω, matrixOpNorm (gramMatrixField δc (fun ij ↦ G ij ω))⁻¹ ^ 2 ∂P ≤
        ∫ ω, frobeniusNorm (gramMatrixField δc (fun ij ↦ G ij ω))⁻¹ ^ 2 ∂P := by
  have hOpLe : ∀ ω, matrixOpNorm (gramMatrixField δc (fun ij ↦ G ij ω))⁻¹ ^ 2 ≤
      frobeniusNorm (gramMatrixField δc (fun ij ↦ G ij ω))⁻¹ ^ 2 := fun ω ↦ by
    have h0 : 0 ≤ matrixOpNorm (gramMatrixField δc (fun ij ↦ G ij ω))⁻¹ := by
      rw [matrixOpNorm_def]; exact norm_nonneg _
    exact pow_le_pow_left₀ h0 (matrixOpNorm_le_frobeniusNorm _) 2
  let n : ℝ := 7 / δc ^ 2
  have hn11 : 11 < n := eleven_lt_seven_div_sq hδ₀ hδ₁
  have hn : (6 : ℝ) - 1 < n := by linarith
  have hLaw := hasLaw_gramMatrixSym_maxEntMatrixMeasure hδ₀ hδ₁ hIndep hGauss
  have hσ_pos : 0 < sigmaC δc := by rw [sigmaC_apply]; positivity
  let D : Matrix (Fin 6) (Fin 6) ℝ := (sigmaC δc)⁻¹ • 1
  have hDdet : D.det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    exact pow_ne_zero 6 (inv_ne_zero hσ_pos.ne')
  let Ψ : SymMatrix6 → SymMatrix6 := TauCeti.symmetricInv ∘ Matrix.symmetricCongruenceLinearMap D
  have hΨ_meas : Measurable Ψ :=
    TauCeti.measurable_symmetricInv.comp (LinearMap.continuous_of_finiteDimensional _).measurable
  have hIW : HasLaw (fun ω ↦ Ψ (gramMatrixSym δc (fun ij ↦ G ij ω)))
      (TauCeti.Probability.inverseWishartMeasure n (1 : Matrix (Fin 6) (Fin 6) ℝ)) P := by
    refine HasLaw.fun_comp ⟨hΨ_meas.aemeasurable, ?_⟩ hLaw
    dsimp only [Ψ]
    rw [← Measure.map_map TauCeti.measurable_symmetricInv
        (LinearMap.continuous_of_finiteDimensional _).measurable, maxEntMatrixMeasure_def,
      TauCeti.Probability.map_symmetricCongruenceLinearMap_nonsingularWishartMeasure_of_det_ne_zero
        n _ hDdet, TauCeti.Probability.inverseWishartMeasure_def, inv_one]
    congr 2
    simp only [D, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.transpose_smul,
      Matrix.transpose_one, smul_smul]
    have hne : δc ≠ 0 := hδ₀.ne'
    have h1 : (sigmaC δc)⁻¹ * ((δc ^ 2 / 7) * (sigmaC δc)⁻¹) = 1 := by
      rw [sigmaC_apply]; field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    rw [h1, one_smul]
  have hDiagInt : ∀ i : Fin 6, Integrable
      (fun ω ↦ ((Ψ (gramMatrixSym δc (fun ij ↦ G ij ω)) : Matrix (Fin 6) (Fin 6) ℝ) i i) ^ 2) P :=
    fun i ↦ by
      have hMarg : HasLaw
          (fun ω ↦ (Ψ (gramMatrixSym δc (fun ij ↦ G ij ω)) : Matrix (Fin 6) (Fin 6) ℝ) i i)
          (TauCeti.Probability.inverseGammaMeasure ((n - (6 : ℝ) + 1) / 2) (1 / 2)) P :=
        HasLaw.fun_comp ⟨(selfAdjoint.measurable_coe_apply i i).aemeasurable,
          TauCeti.Probability.map_coe_apply_inverseWishartMeasure_one hn i⟩ hIW
      have hSqInt : Integrable (fun x : ℝ ↦ x ^ 2)
          (TauCeti.Probability.inverseGammaMeasure ((n - (6 : ℝ) + 1) / 2) (1 / 2)) := by
        rw [TauCeti.Probability.integrable_pow_inverseGammaMeasure_iff (by linarith) (by norm_num)]
        push_cast; linarith
      exact hMarg.integrable_fun_comp hSqInt
  have hInvMeas : AEMeasurable (fun ω ↦ (gramMatrixField δc (fun ij ↦ G ij ω))⁻¹) P := by
    have hmat_meas : Measurable fun B : SymMatrix6 ↦ (B : Matrix (Fin 6) (Fin 6) ℝ) :=
      Matrix.measurable_iff.mpr fun i j ↦ selfAdjoint.measurable_coe_apply i j
    have heq : (fun ω ↦ (gramMatrixField δc (fun ij ↦ G ij ω))⁻¹) =
        (fun B : SymMatrix6 ↦ (TauCeti.symmetricInv B : Matrix (Fin 6) (Fin 6) ℝ)) ∘
          fun ω ↦ gramMatrixSym δc (fun ij ↦ G ij ω) := by
      ext ω i j; simp [TauCeti.coe_symmetricInv]
    rw [heq]; exact (hmat_meas.comp TauCeti.measurable_symmetricInv).comp_aemeasurable
      hLaw.aemeasurable
  have hFrobInt : Integrable
      (fun ω ↦ frobeniusNorm (gramMatrixField δc (fun ij ↦ G ij ω))⁻¹ ^ 2) P := by
    let dom : Θ → ℝ := fun ω ↦ (sigmaC δc ^ 2)⁻¹ ^ 2 *
      ∑ p : Fin 6 × Fin 6,
        (((Ψ (gramMatrixSym δc (fun ij ↦ G ij ω)) : Matrix (Fin 6) (Fin 6) ℝ) p.1 p.1) ^ 2 +
          ((Ψ (gramMatrixSym δc (fun ij ↦ G ij ω)) : Matrix (Fin 6) (Fin 6) ℝ) p.2 p.2) ^ 2)
    have hDomInt : Integrable dom P :=
      (integrable_finsetSum _ fun p _ ↦ (hDiagInt p.1).add (hDiagInt p.2)).const_mul _
    have hFrobMeas : AEStronglyMeasurable
        (fun ω ↦ frobeniusNorm (gramMatrixField δc (fun ij ↦ G ij ω))⁻¹ ^ 2) P := by
      have hf : Measurable fun M : Matrix (Fin 6) (Fin 6) ℝ ↦ frobeniusNorm M ^ 2 := by
        simp_rw [frobeniusNorm_sq]
        exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
          (Matrix.measurable_iff.mp measurable_id i j).pow_const 2
      exact (hf.comp_aemeasurable hInvMeas).aestronglyMeasurable
    refine hDomInt.mono' hFrobMeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    let Lω := upperFactorMatrix δc (fun ij ↦ G ij ω)
    let Cω := gramMatrixField δc (fun ij ↦ G ij ω)
    have htri := (posDef_gramMatrixField hδ₀ hδ₁ (fun ij ↦ G ij ω)).1
    have hdiag := (posDef_gramMatrixField hδ₀ hδ₁ (fun ij ↦ G ij ω)).2.1
    have hLdet : IsUnit Lω.det := by
      rw [Matrix.det_of_isUpperTriangular htri, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ (hdiag m).ne'
    have hCmul : Cω * (Lω⁻¹ * (Lω⁻¹)ᵀ) = 1 := by
      calc Cω * (Lω⁻¹ * (Lω⁻¹)ᵀ) = Lωᵀ * (Lω * Lω⁻¹) * (Lω⁻¹)ᵀ := by
            dsimp only [Cω, Lω]; rw [gramMatrixField_def]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hLdet, Matrix.mul_one, ← Matrix.transpose_mul,
              Matrix.nonsing_inv_mul _ hLdet, Matrix.transpose_one]
    have hCinv : Cω⁻¹ = Lω⁻¹ * (Lω⁻¹)ᵀ := Matrix.inv_eq_right_inv hCmul
    have hΨeq : (Ψ (gramMatrixSym δc (fun ij ↦ G ij ω)) : Matrix (Fin 6) (Fin 6) ℝ) =
        (sigmaC δc ^ 2) • Cω⁻¹ := by
      simp only [Ψ, Function.comp_apply, TauCeti.coe_symmetricInv,
        Matrix.coe_symmetricCongruenceLinearMap_apply, coe_gramMatrixSym, D]
      have hsc : ((sigmaC δc)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) * Cω *
          ((sigmaC δc)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ))ᵀ = ((sigmaC δc ^ 2)⁻¹) • Cω := by
        simp [smul_smul, sq]
      rw [hsc]
      apply Matrix.inv_eq_right_inv
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_inv_cancel₀ (sq_pos_of_pos hσ_pos).ne', one_smul, hCinv]
      exact hCmul
    have hInvEq : Cω⁻¹ = (sigmaC δc ^ 2)⁻¹ •
        (Ψ (gramMatrixSym δc (fun ij ↦ G ij ω)) : Matrix (Fin 6) (Fin 6) ℝ) := by
      rw [hΨeq, smul_smul, inv_mul_cancel₀ (sq_pos_of_pos hσ_pos).ne', one_smul]
    let M : Matrix (Fin 6) (Fin 6) ℝ := sigmaC δc • Lω⁻¹
    have hBeq : (Ψ (gramMatrixSym δc (fun ij ↦ G ij ω)) : Matrix (Fin 6) (Fin 6) ℝ) =
        M * Mᵀ := by
      rw [hΨeq, hCinv]; simp [M, smul_smul, sq]
    change frobeniusNorm Cω⁻¹ ^ 2 ≤ dom ω
    rw [hInvEq, frobeniusNorm_sq]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [← Fintype.sum_prod_type (f := fun p : Fin 6 × Fin 6 ↦
      ((Ψ (gramMatrixSym δc fun ij ↦ G ij ω) : Matrix (Fin 6) (Fin 6) ℝ) p.1 p.2) ^ 2)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (sq_nonneg _)
    have hcs : ((M * Mᵀ) p.1 p.2) ^ 2 ≤ (M * Mᵀ) p.1 p.1 * (M * Mᵀ) p.2 p.2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M p.1) (M p.2)
    rw [hBeq]
    nlinarith [sq_nonneg ((M * Mᵀ) p.1 p.1 - (M * Mᵀ) p.2 p.2)]
  have hOpMeas : AEStronglyMeasurable
      (fun ω ↦ matrixOpNorm (gramMatrixField δc (fun ij ↦ G ij ω))⁻¹ ^ 2) P := by
    have hOpCont : Continuous fun M : Matrix (Fin 6) (Fin 6) ℝ ↦ matrixOpNorm M ^ 2 := by
      simp_rw [matrixOpNorm_def]
      exact (continuous_norm.comp Matrix.continuous_toEuclideanCLM).pow 2
    exact (hOpCont.measurable.comp_aemeasurable hInvMeas).aestronglyMeasurable
  have hOpInt := hFrobInt.mono' hOpMeas (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hOpLe ω)
  exact ⟨hOpLe, hFrobInt, hOpInt, integral_mono hOpInt hFrobInt hOpLe⟩

/-- General off-diagonal expectation `E{[C]_{mn}} = 0` (`m ≠ n`) for any 21 mutually independent
centered square-integrable coordinates `G` with integrable diagonal Gamma transform. -/
theorem integral_gramMatrixField_of_ne {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsProbabilityMeasure P] (δc : ℝ) {G : TauCeti.upperTriangle 6 → Θ → ℝ}
    (hIndep : iIndepFun G P) (hLp : ∀ ij : TauCeti.upperTriangle 6, MemLp (G ij) 2 P)
    (hMean : ∀ ij : TauCeti.upperTriangle 6, ∫ ω, G ij ω ∂P = 0) {m n : Fin 6} (hmn : m ≠ n)
    (hGamInt : Integrable (fun ω ↦
      gammaTransform (G ⟨(min m n, min m n), le_rfl⟩ ω) (alphaShape δc (min m n))) P) :
    ∫ ω, gramMatrixField δc (fun ij ↦ G ij ω) m n ∂P = 0 := by
  suffices hlt : ∀ {a b : Fin 6} (hab : a < b),
      Integrable (fun ω ↦ gammaTransform (G ⟨(a, a), le_rfl⟩ ω) (alphaShape δc a)) P →
      ∫ ω, gramMatrixField δc (fun ij ↦ G ij ω) a b ∂P = 0 by
    rcases lt_trichotomy m n with h | rfl | h
    · rw [min_eq_left h.le] at hGamInt; exact hlt h hGamInt
    · exact absurd rfl hmn
    · rw [min_eq_right h.le] at hGamInt
      have hsymm : ∀ ω, gramMatrixField δc (fun ij ↦ G ij ω) m n =
          gramMatrixField δc (fun ij ↦ G ij ω) n m := fun ω ↦ by
        simp [gramMatrixField_def, Matrix.mul_apply, mul_comm]
      simp_rw [hsymm]; exact hlt h hGamInt
  intro a b hab hIntA
  let term : Fin 6 → Θ → ℝ := fun l ω ↦
    upperFactorMatrix δc (fun ij ↦ G ij ω) l a * upperFactorMatrix δc (fun ij ↦ G ij ω) l b
  have hExpand : (fun ω ↦ gramMatrixField δc (fun ij ↦ G ij ω) a b) =
      fun ω ↦ ∑ l : Fin 6, term l ω := by
    ext ω; simp [gramMatrixField_def, Matrix.mul_apply, term]
  have hTerm : ∀ l : Fin 6, Integrable (term l) P ∧ ∫ ω, term l ω ∂P = 0 := by
    intro l; rcases lt_trichotomy l a with hla | rfl | hal
    · have hlb : l < b := hla.trans hab
      have hEq : term l = fun ω ↦
          sigmaC δc ^ 2 * (G ⟨(l, a), hla.le⟩ ω * G ⟨(l, b), hlb.le⟩ ω) := by
        ext ω; simp only [term, upperFactorMatrix_of_lt δc _ hla, upperFactorMatrix_of_lt δc _ hlb]
        ring
      have hind := hIndep.indepFun (i := ⟨(l, a), hla.le⟩) (j := ⟨(l, b), hlb.le⟩)
        fun h ↦ hab.ne (congrArg (·.1.2) h)
      rw [hEq]; refine ⟨((hLp _).integrable_mul (hLp _)).const_mul _, ?_⟩
      rw [integral_const_mul]
      change sigmaC δc ^ 2 * ∫ ω, (G ⟨(l, a), hla.le⟩ * G ⟨(l, b), hlb.le⟩) ω ∂P = 0
      rw [hind.integral_mul_eq_mul_integral (hLp _).aestronglyMeasurable
        (hLp _).aestronglyMeasurable, hMean, zero_mul, mul_zero]
    · let Y : Θ → ℝ := fun ω ↦ √(2 * gammaTransform (G ⟨(l, l), le_rfl⟩ ω) (alphaShape δc l))
      have hEq : term l = fun ω ↦ sigmaC δc ^ 2 * (Y ω * G ⟨(l, b), hab.le⟩ ω) := by
        ext ω; simp only [term, Y, upperFactorMatrix_diag, upperFactorMatrix_of_lt δc _ hab]; ring
      have hYM : Measurable fun t : ℝ ↦ √(2 * gammaTransform t (alphaShape δc l)) :=
        ((measurable_gammaTransform _).const_mul 2).sqrt
      have hind : Y ⟂ᵢ[P] G ⟨(l, b), hab.le⟩ :=
        (hIndep.indepFun (i := ⟨(l, l), le_rfl⟩) (j := ⟨(l, b), hab.le⟩)
          fun h ↦ hab.ne (congrArg (·.1.2) h)).comp hYM measurable_id
      have hYInt : Integrable Y P := by
        refine ((integrable_const (1 : ℝ)).add hIntA).mono'
          (hYM.comp_aemeasurable (hLp _).aemeasurable).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Y]; simp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have h0 : 0 ≤ gammaTransform (G ⟨(l, l), le_rfl⟩ ω) (alphaShape δc l) := by
          rw [gammaTransform_apply]; exact TauCeti.inverseRegularizedGamma_nonneg _ _
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + gammaTransform _ _)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      rw [hEq]
      refine ⟨(hind.integrable_mul hYInt ((hLp _).integrable one_le_two)).const_mul _, ?_⟩
      rw [integral_const_mul]
      change sigmaC δc ^ 2 * ∫ ω, (Y * G ⟨(l, b), hab.le⟩) ω ∂P = 0
      rw [hind.integral_mul_eq_mul_integral hYInt.aestronglyMeasurable
        (hLp _).aestronglyMeasurable, hMean, mul_zero, mul_zero]
    · have hEq : term l = 0 := by ext ω; simp [term, upperFactorMatrix_of_gt δc _ hal]
      rw [hEq]; exact ⟨integrable_zero _ _ _, by simp⟩
  rw [hExpand, integral_finsetSum _ fun l _ ↦ (hTerm l).1]
  simp [fun l ↦ (hTerm l).2]

/-- General diagonal expectation `E{[C]_{mm}} = 2 σ_c² E{h(G_{mm}; α_m)} + σ_c² m` for any
normalized coordinates `G` (`E{G_{ij}²} = 1`) with integrable diagonal Gamma transform. -/
theorem integral_gramMatrixField_diag {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    (δc : ℝ) {G : TauCeti.upperTriangle 6 → Θ → ℝ}
    (hLp : ∀ ij : TauCeti.upperTriangle 6, MemLp (G ij) 2 P)
    (hSq : ∀ ij : TauCeti.upperTriangle 6, ∫ ω, (G ij ω) ^ 2 ∂P = 1) (m : Fin 6)
    (hGamInt : Integrable (fun ω ↦ gammaTransform (G ⟨(m, m), le_rfl⟩ ω) (alphaShape δc m)) P) :
    ∫ ω, gramMatrixField δc (fun ij ↦ G ij ω) m m ∂P =
      2 * sigmaC δc ^ 2 * (∫ ω, gammaTransform (G ⟨(m, m), le_rfl⟩ ω) (alphaShape δc m) ∂P) +
        sigmaC δc ^ 2 * (m.1 : ℝ) := by
  let term : Fin 6 → Θ → ℝ := fun l ω ↦ (upperFactorMatrix δc (fun ij ↦ G ij ω) l m) ^ 2
  have hExpand : (fun ω ↦ gramMatrixField δc (fun ij ↦ G ij ω) m m) =
      fun ω ↦ ∑ l : Fin 6, term l ω := by
    ext ω; simp [gramMatrixField_def, Matrix.mul_apply, term, sq]
  have h0_gam : ∀ ω, 0 ≤ 2 * gammaTransform (G ⟨(m, m), le_rfl⟩ ω) (alphaShape δc m) := fun ω ↦ by
    rw [gammaTransform_apply]
    exact mul_nonneg zero_le_two (TauCeti.inverseRegularizedGamma_nonneg _ _)
  have hTerm : ∀ l : Fin 6, Integrable (term l) P ∧ ∫ ω, term l ω ∂P =
      if l < m then sigmaC δc ^ 2
      else if l = m then
        2 * sigmaC δc ^ 2 * ∫ ω, gammaTransform (G ⟨(m, m), le_rfl⟩ ω) (alphaShape δc m) ∂P
      else 0 := fun l ↦ by
    rcases lt_trichotomy l m with hlm | rfl | hml
    · have hEq : term l = fun ω ↦ sigmaC δc ^ 2 * (G ⟨(l, m), hlm.le⟩ ω) ^ 2 := by
        ext ω; simp only [term, upperFactorMatrix_of_lt δc _ hlm]; ring
      rw [hEq, ite_eq_left_iff.mpr fun h ↦ absurd hlm h]
      exact ⟨(hLp _).integrable_sq.const_mul _, by rw [integral_const_mul, hSq, mul_one]⟩
    · have hEq : term l = fun ω ↦
          2 * sigmaC δc ^ 2 * gammaTransform (G ⟨(l, l), le_rfl⟩ ω) (alphaShape δc l) := by
        ext ω; simp only [term, upperFactorMatrix_diag, mul_pow, Real.sq_sqrt (h0_gam ω)]; ring
      rw [hEq]; simp only [lt_irrefl, ↓reduceIte]
      exact ⟨hGamInt.const_mul _, integral_const_mul _ _⟩
    · have hEq : term l = 0 := by ext ω; simp [term, upperFactorMatrix_of_gt δc _ hml]
      rw [hEq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hml.le),
        ite_eq_right_iff.mpr fun h ↦ absurd h hml.ne']
      exact ⟨integrable_zero _ _ _, by simp⟩
  rw [hExpand, integral_finsetSum _ fun l _ ↦ (hTerm l).1]
  simp_rw [fun l ↦ (hTerm l).2]
  have hSplit : ∀ c d : ℝ, (∑ l : Fin 6, if l < m then c else if l = m then d else 0) =
      d + c * (m.1 : ℝ) := by intro c d; fin_cases m <;> simp [Fin.sum_univ_six] <;> ring
  exact hSplit _ _

/-- Entrywise unit-matrix expectation `E{[C]} = [I₆]` proved directly from the Bartlett-Gamma
entries for 21 mutually independent standard Gaussian variables `G` and `δ_c ∈ (0, √(7 / 11))`. -/
theorem integral_gramMatrixField_gaussian {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsProbabilityMeasure P] {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    {G : TauCeti.upperTriangle 6 → Θ → ℝ} (hIndep : iIndepFun G P)
    (hGauss : ∀ ij : TauCeti.upperTriangle 6, HasLaw (G ij) (gaussianReal 0 1) P)
    (m n : Fin 6) :
    ∫ ω, gramMatrixField δc (fun ij ↦ G ij ω) m n ∂P = (1 : Matrix (Fin 6) (Fin 6) ℝ) m n := by
  have hsqG : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    have h := TauCeti.Probability.integral_sq_gaussianReal 0 1
    by_contra hnot; rw [integral_undef hnot] at h; norm_num at h
  have hLp : ∀ ij, MemLp (G ij) 2 P := fun ij ↦
    (memLp_two_iff_integrable_sq (hGauss ij).aemeasurable.aestronglyMeasurable).mpr
      ((hGauss ij).integrable_fun_comp hsqG)
  have hMean : ∀ ij, ∫ ω, G ij ω ∂P = 0 := fun ij ↦ by
    rw [(hGauss ij).integral_eq]; simp [integral_id_gaussianReal]
  have hSq : ∀ ij, ∫ ω, (G ij ω) ^ 2 ∂P = 1 := fun ij ↦ by
    have hc := (hGauss ij).integral_comp (f := fun x : ℝ ↦ x ^ 2) (aestronglyMeasurable_id.pow 2)
    simpa [Function.comp_def, TauCeti.Probability.integral_sq_gaussianReal] using hc
  have hGamInt : ∀ k : Fin 6,
      Integrable (fun ω ↦ gammaTransform (G ⟨(k, k), le_rfl⟩ ω) (alphaShape δc k)) P := fun k ↦ by
    have hα : 0 < alphaShape δc k := zero_lt_three.trans (three_lt_alphaShape hδ₀ hδ₁ k)
    have : IsProbabilityMeasure (gammaMeasure (alphaShape δc k) 1) :=
      isProbabilityMeasure_gammaMeasure hα zero_lt_one
    exact (hasLaw_gammaTransform_gaussian hα (hGauss ⟨(k, k), le_rfl⟩)).integrable
      ((TauCeti.Probability.memLp_id_gammaMeasure hα zero_lt_one).integrable one_le_two)
  by_cases hmn : m = n
  · subst hmn
    rw [integral_gramMatrixField_diag δc hLp hSq m (hGamInt m),
      integral_gammaTransform_gaussian (zero_lt_three.trans (three_lt_alphaShape hδ₀ hδ₁ m))
        (hGauss ⟨(m, m), le_rfl⟩), alphaShape_apply, Matrix.one_apply_eq]
    have hσ : sigmaC δc ≠ 0 := by rw [sigmaC_apply]; positivity
    field_simp; ring
  · rw [integral_gramMatrixField_of_ne δc hIndep hLp hMean hmn (hGamInt _),
      Matrix.one_apply_ne hmn]

private theorem hasLaw_gaussianReal_zero_one_of_isGaussian_isNormalized
    {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {G₀ : Space3 → Θ → ℝ} (hG : IsGaussianScalarField P G₀) (hN : IsNormalizedScalarField P G₀)
    (x : Space3) : HasLaw (G₀ x) (gaussianReal 0 1) P := by
  rw [isGaussianScalarField_iff] at hG
  rw [isNormalizedScalarField_iff] at hN
  rcases hG 1 (fun _ ↦ x) (fun _ ↦ 1) with ⟨μ, v, hLaw⟩
  have hEq : (fun ω ↦ ∑ r : Fin 1, (1 : ℝ) * G₀ x ω) = G₀ x := by ext ω; simp
  rw [hEq] at hLaw
  have hμ : μ = 0 := by
    have h1 := (hN x).1
    rw [hLaw.integral_eq, integral_id_gaussianReal] at h1; exact h1
  subst hμ
  have hv : v = 1 := by
    have h2 := (hN x).2
    have hc := hLaw.integral_comp (f := fun t : ℝ ↦ t ^ 2) (aestronglyMeasurable_id.pow 2)
    rw [Function.comp_def] at hc
    rw [hc, TauCeti.Probability.integral_sq_gaussianReal] at h2
    ext; push_cast; linarith
  subst hv; exact hLaw

/-- Spatial lifting of the Cholesky-Bartlett construction: if `G` consists of 21 mutually
independent copies of a normalized Gaussian scalar random field on `ℝ³`, then at every point
`x ∈ ℝ³` the matrix `gramMatrixField δc (G · x ω)` is almost surely positive-definite, has marginal
law `maxEntMatrixMeasure δc`, has expectation `I₆`, and has square-integrable inverse Frobenius
norm. -/
theorem gramMatrixField_spatial_properties {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsProbabilityMeasure P] {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    {G : TauCeti.upperTriangle 6 → Space3 → Θ → ℝ}
    (hIndep : iIndepFun (fun ij ω x ↦ G ij x ω) P)
    (hGauss : ∀ ij : TauCeti.upperTriangle 6, IsGaussianScalarField P (G ij))
    (hNorm : ∀ ij : TauCeti.upperTriangle 6, IsNormalizedScalarField P (G ij)) (x : Space3) :
    (∀ᵐ ω ∂P, (gramMatrixField δc (fun ij ↦ G ij x ω)).PosDef) ∧
      HasLaw (fun ω ↦ gramMatrixSym δc (fun ij ↦ G ij x ω)) (maxEntMatrixMeasure δc) P ∧
      (∀ m n : Fin 6, ∫ ω, gramMatrixField δc (fun ij ↦ G ij x ω) m n ∂P =
        (1 : Matrix (Fin 6) (Fin 6) ℝ) m n) ∧
      Integrable (fun ω ↦ frobeniusNorm (gramMatrixField δc (fun ij ↦ G ij x ω))⁻¹ ^ 2) P := by
  have hIndepX : iIndepFun (fun ij ω ↦ G ij x ω) P :=
    hIndep.comp (fun _ ↦ Function.eval x) (fun _ ↦ measurable_pi_apply x)
  have hGaussX : ∀ ij, HasLaw (fun ω ↦ G ij x ω) (gaussianReal 0 1) P := fun ij ↦
    hasLaw_gaussianReal_zero_one_of_isGaussian_isNormalized (hGauss ij) (hNorm ij) x
  exact ⟨Filter.Eventually.of_forall fun _ ↦ (posDef_gramMatrixField hδ₀ hδ₁ _).2.2,
    hasLaw_gramMatrixSym_maxEntMatrixMeasure hδ₀ hδ₁ hIndepX hGaussX,
    integral_gramMatrixField_gaussian hδ₀ hδ₁ hIndepX hGaussX,
    (integrable_frobeniusNorm_inv_sq_gramMatrixField hδ₀ hδ₁ hIndepX hGaussX).2.1⟩

end Papers.arxiv_2106_07706

end
