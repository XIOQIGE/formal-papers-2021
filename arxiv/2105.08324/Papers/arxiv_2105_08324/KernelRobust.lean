module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weihua Wu, Runzi Liu, Qinghai Yang, Tony Q.
   S. Quek, "Learning-Based Robust Resource allocation for D2D Underlaying Cellular Network",
   arXiv:2105.08324 (v1), https://arxiv.org/abs/2105.08324. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08324.SystemModel
public import Papers.arxiv_2105_08324.SoftSVC
public import PaperLib.Analysis.PositiveDefinite.IntersectionKernel
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import PaperLib.Optimization.LinearProgramming.RobustDuality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Whitening, WGIK Kernel, Polytope Uncertainty Set, and Robust LP Duality

This module formalizes the kernel learning and WGIK polytope robust counterpart construction in
Section IV-A (Equations (41)--(50)) of Wu, Liu, Yang, and Quek, *"Learning-Based Robust Resource
allocation for D2D Underlaying Cellular Network"* (arXiv:2105.08324v1), under standard Lean axioms.

## Main declarations

* **Sample covariance, whitening, and WGIK (Equations (41)--(43))**: `centeredMatrix`,
  `besselSampleCov`, `besselSampleCov_eq_sum_sub`, `posSemidef_besselSampleCov`,
  `whiteningMatrix`, `d2dWgikKernel`, `posSemidef_gramMatrix_d2dWgikKernel_of_range_lt`,
  `wgikSampleFeature`, `exists_wgik_sample_svc_kkt`, and `exists_wgik_box_feature_svc_kkt`.
* **WGIK polytope and robust LP duality (Equations (44)--(50))**: `d2dWgikSet`,
  `wgikPolytopeRadius`, `wgikPolytopeRadius_invariant_on_boundary`, `wgikPolytopeSet`,
  `wgikEpigraphSet`, `WGIKRobustDualConstraint`, `forall_mem_wgikPolytopeSet_iff_exists_dual`,
  `WGIKRobustDualConstraint.smul_of_one_le`, and `chanceAllocationFeasible_of_wgik`.
* **Source discrepancies & non-vacuity witness**: `exists_eq42CovLiteral_not_posSemidef`,
  `exists_d2dWgik_range_lt_posSemidef_not_posDef`, and `exists_nondegenerate_wgik_svc_witness`.

## Formalization Notes

* Equation (42): sums only to `N - 1` and divides the mean-square correction by `N - 1`, failing
  positive semidefiniteness on constant nonzero samples (`exists_eq42CovLiteral_not_posSemidef`);
  repaired via `besselSampleCov_eq_sum_sub`.
* Line 509 (Equation (43)): states `K ≻ 0`, whereas `K ≽ 0` suffices (`convexOn_svcDualMinObj`)
  and the interval-width criterion only guarantees `PosSemidef`, not `PosDef`
  (`exists_d2dWgik_range_lt_posSemidef_not_posDef`); line 511 writes `Π_k` for `Ξ_k` and line 585
  writes `Σ^{1/2}` for `Σ^{-1/2}`.
-/

public section

namespace Papers.arxiv_2105_08324

open Matrix MeasureTheory Set Finset
open scoped InnerProductSpace ENNReal NNReal

/-! ### 1. Sample Covariance, Whitening Matrix, and WGIK PSD Analysis (Equations (41)--(43)) -/

section WhiteningAndWGIK

/-- Centered `2 × N` sample matrix whose `i`-th column is `ξ i - sampleMean ξ`. -/
noncomputable def centeredMatrix {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin N) ℝ :=
  Matrix.of fun k i ↦ (ξ i - sampleMean ξ) k

/-- Definitional unfolding of `centeredMatrix`. -/
theorem centeredMatrix_def {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    centeredMatrix ξ = Matrix.of fun k i ↦ (ξ i - sampleMean ξ) k := by rfl

/-- Entry evaluation of `centeredMatrix`. -/
@[simp, grind =]
theorem centeredMatrix_apply {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (k : Fin 2)
    (i : Fin N) :
    centeredMatrix ξ k i = (ξ i - sampleMean ξ) k := by rfl

/-- Bessel-corrected empirical sample covariance matrix `Σ`. -/
noncomputable def besselSampleCov {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ((N : ℝ) / ((N : ℝ) - 1)) • Matrix.sampleCovariance (centeredMatrix ξ)

/-- Definitional unfolding of `besselSampleCov`. -/
theorem besselSampleCov_def {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    besselSampleCov ξ =
      ((N : ℝ) / ((N : ℝ) - 1)) • Matrix.sampleCovariance (centeredMatrix ξ) := by rfl

/-- Entry evaluation of `besselSampleCov`. -/
theorem besselSampleCov_apply {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (k l : Fin 2) :
    besselSampleCov ξ k l =
      ((N : ℝ) / ((N : ℝ) - 1)) *
        ((1 / (N : ℝ)) * ∑ i : Fin N, (ξ i - sampleMean ξ) k * (ξ i - sampleMean ξ) l) := by
  rw [besselSampleCov_def, Matrix.smul_apply, Matrix.sampleCovariance_apply, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul]
  simp [centeredMatrix_apply]

/-- Algebraic expansion of `besselSampleCov` matching the corrected form of Equation (42) for
`1 < N`. -/
theorem besselSampleCov_eq_sum_sub {N : ℕ} (hN : 1 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    besselSampleCov ξ =
      ((N : ℝ) - 1)⁻¹ •
        (∑ i : Fin N, Matrix.vecMulVec (ξ i).ofLp (ξ i).ofLp -
          (N : ℝ)⁻¹ • Matrix.vecMulVec (∑ i : Fin N, (ξ i).ofLp) (∑ i : Fin N, (ξ i).ofLp)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.one_lt_cast.mpr hN).ne'
  ext k l
  rw [besselSampleCov_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply]
  have hprod :
      ∑ i : Fin N, (ξ i - sampleMean ξ) k * (ξ i - sampleMean ξ) l =
        (∑ i : Fin N, ξ i k * ξ i l) -
          (N : ℝ)⁻¹ * ((∑ i : Fin N, ξ i k) * (∑ i : Fin N, ξ i l)) := by
    have hexp : ∀ i : Fin N,
        (ξ i - sampleMean ξ) k * (ξ i - sampleMean ξ) l =
          ξ i k * ξ i l - ξ i k * sampleMean ξ l - sampleMean ξ k * ξ i l +
            sampleMean ξ k * sampleMean ξ l := by
      intro i; simp only [PiLp.sub_apply]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sampleMean_apply]
    have hinv : (N : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ξ i k) = ∑ i : Fin N, ξ i k := by
      rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
    rw [hinv]; ring
  have hsum : ∀ m : Fin 2, (∑ i : Fin N, (ξ i).ofLp) m = ∑ i : Fin N, ξ i m := by
    intro m; simp [Finset.sum_apply]
  have hprod' :
      ∑ i : Fin N, (ξ i - sampleMean ξ).ofLp k * (ξ i - sampleMean ξ).ofLp l =
        (∑ i : Fin N, (ξ i).ofLp k * (ξ i).ofLp l) -
          (N : ℝ)⁻¹ * ((∑ i : Fin N, (ξ i).ofLp k) * (∑ i : Fin N, (ξ i).ofLp l)) :=
    hprod
  rw [hprod']
  simp only [Matrix.vecMulVec_apply, smul_eq_mul, hsum]
  field_simp [hN0, hN1]

/-- Symmetry of `besselSampleCov ξ`. -/
theorem isSymm_besselSampleCov {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (besselSampleCov ξ).IsSymm := by
  rw [Matrix.IsSymm, besselSampleCov_def, Matrix.transpose_smul,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, (Matrix.isHermitian_sampleCovariance _).eq]

/-- `besselSampleCov ξ` is positive semidefinite for every sample size `N`. -/
theorem posSemidef_besselSampleCov {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (besselSampleCov ξ).PosSemidef := by
  rw [besselSampleCov_def]
  have hfac : 0 ≤ (N : ℝ) / ((N : ℝ) - 1) := by
    rcases Nat.lt_trichotomy N 1 with h0 | rfl | hgt
    · have : N = 0 := by omega
      simp [this]
    · simp
    · exact div_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr (Nat.one_lt_cast.mpr hgt).le)
  exact (Matrix.posSemidef_sampleCovariance (centeredMatrix ξ)).smul hfac

/-- Literal covariance expression from Equation (42) of the source paper (summing only to `N - 1`
and scaling the second term by `(N - 1)⁻¹`). -/
noncomputable def eq42CovLiteral {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ((N : ℝ) - 1)⁻¹ •
    ((∑ i : Fin (N - 1), Matrix.vecMulVec (ξ ⟨i, by omega⟩).ofLp (ξ ⟨i, by omega⟩).ofLp) -
      ((N : ℝ) - 1)⁻¹ •
        Matrix.vecMulVec (∑ i : Fin N, (ξ i).ofLp) (∑ i : Fin N, (ξ i).ofLp))

/-- Definitional unfolding of `eq42CovLiteral`. -/
theorem eq42CovLiteral_def {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    eq42CovLiteral ξ =
      ((N : ℝ) - 1)⁻¹ •
        ((∑ i : Fin (N - 1), Matrix.vecMulVec (ξ ⟨i, by omega⟩).ofLp (ξ ⟨i, by omega⟩).ofLp) -
          ((N : ℝ) - 1)⁻¹ •
            Matrix.vecMulVec (∑ i : Fin N, (ξ i).ofLp) (∑ i : Fin N, (ξ i).ofLp)) := by rfl

/-- Counterexample demonstrating that the literal Equation (42) formula fails positive
semidefiniteness on constant nonzero samples of size `N = 2`. -/
theorem exists_eq42CovLiteral_not_posSemidef :
    ∃ (ξ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (v : Fin 2 → ℝ),
      (∀ i j, ξ i = ξ j) ∧ ξ 0 ≠ 0 ∧
      v ⬝ᵥ eq42CovLiteral ξ *ᵥ v < 0 ∧ ¬ (eq42CovLiteral ξ).PosSemidef := by
  let ξ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]
  let v : Fin 2 → ℝ := ![1, 0]
  have hneq : ξ 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    norm_num [ξ] at h0
  have hcov : eq42CovLiteral ξ = !![(-3 : ℝ), 0; 0, 0] := by
    ext k l
    have h1 : (∑ i : Fin (2 - 1),
        Matrix.vecMulVec (ξ ⟨i, by omega⟩).ofLp (ξ ⟨i, by omega⟩).ofLp) =
          Matrix.vecMulVec (ξ 0).ofLp (ξ 0).ofLp := Fin.sum_univ_one _
    rw [eq42CovLiteral_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, h1]
    fin_cases k <;> fin_cases l <;> simp [Matrix.vecMulVec_apply, ξ]; norm_num
  have hquad : v ⬝ᵥ eq42CovLiteral ξ *ᵥ v = -3 := by
    rw [hcov]
    simp [dotProduct, mulVec, Fin.sum_univ_two, v]
  have hnpsd : ¬ (eq42CovLiteral ξ).PosSemidef := fun hpsd ↦ by
    have hnn := hpsd.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at hnn
    linarith
  exact ⟨ξ, v, fun _ _ ↦ rfl, hneq, by rw [hquad]; norm_num, hnpsd⟩

/-- Whitening matrix `Q = Σ^{-1/2}` defined via `Matrix.PosDef.invSqrt` when
`(besselSampleCov ξ).PosDef`. -/
noncomputable def whiteningMatrix {N : ℕ} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hCov : (besselSampleCov ξ).PosDef) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.PosDef.invSqrt hCov

/-- Definitional unfolding of `whiteningMatrix`. -/
theorem whiteningMatrix_def {N : ℕ} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hCov : (besselSampleCov ξ).PosDef) :
    whiteningMatrix hCov = Matrix.PosDef.invSqrt hCov := by rfl

/-- Squaring `whiteningMatrix hCov` yields `(besselSampleCov ξ)⁻¹`. -/
theorem whiteningMatrix_mul_self {N : ℕ} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hCov : (besselSampleCov ξ).PosDef) :
    whiteningMatrix hCov * whiteningMatrix hCov = (besselSampleCov ξ)⁻¹ :=
  hCov.invSqrt_mul_invSqrt

/-- Congruence of `besselSampleCov ξ` by `whiteningMatrix hCov` gives the identity matrix. -/
theorem whiteningMatrix_mul_cov_mul {N : ℕ} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hCov : (besselSampleCov ξ).PosDef) :
    whiteningMatrix hCov * besselSampleCov ξ * whiteningMatrix hCov = 1 :=
  hCov.invSqrt_mul_self_mul_invSqrt

/-- Symmetry of `whiteningMatrix hCov`. -/
theorem isSymm_whiteningMatrix {N : ℕ} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hCov : (besselSampleCov ξ).PosDef) : (whiteningMatrix hCov).IsSymm :=
  hCov.isSymm_invSqrt

/-- Positive definiteness of `whiteningMatrix hCov`. -/
theorem posDef_whiteningMatrix {N : ℕ} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hCov : (besselSampleCov ξ).PosDef) : (whiteningMatrix hCov).PosDef :=
  hCov.posDef_invSqrt

/-- Invertibility of `whiteningMatrix hCov`. -/
theorem isUnit_whiteningMatrix {N : ℕ} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hCov : (besselSampleCov ξ).PosDef) : IsUnit (whiteningMatrix hCov) :=
  hCov.isUnit_invSqrt

/-- Weighted Generalized Intersection Kernel (WGIK) on `EuclideanSpace ℝ (Fin 2)`. -/
def d2dWgikKernel (Ξ : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  RKHS.wgikMatrixKernel Ξ Q u.ofLp v.ofLp

/-- Definitional unfolding of `d2dWgikKernel`. -/
theorem d2dWgikKernel_def (Ξ : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    d2dWgikKernel Ξ Q = fun u v ↦ RKHS.wgikMatrixKernel Ξ Q u.ofLp v.ofLp := by rfl

/-- Explicit evaluation of `d2dWgikKernel` in terms of `Q *ᵥ u.ofLp` and `Q *ᵥ v.ofLp`. -/
@[simp, grind =]
theorem d2dWgikKernel_apply (Ξ : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    d2dWgikKernel Ξ Q u v =
      ∑ k : Fin 2, Ξ k - ∑ k : Fin 2, |(Q *ᵥ u.ofLp) k - (Q *ᵥ v.ofLp) k| := by
  rw [d2dWgikKernel_def]
  dsimp only
  rw [RKHS.wgikMatrixKernel_apply, RKHS.wgikKernel_apply]

/-- Explicit `ℓ¹`-norm expansion of `d2dWgikKernel`:
`∑ k, Ξ k - (|(Q *ᵥ (u - v).ofLp) 0| + |(Q *ᵥ (u - v).ofLp) 1|)`. -/
theorem d2dWgikKernel_eq_sub_abs (Ξ : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    d2dWgikKernel Ξ Q u v =
      ∑ k : Fin 2, Ξ k - (|(Q *ᵥ (u - v).ofLp) 0| + |(Q *ᵥ (u - v).ofLp) 1|) := by
  rw [d2dWgikKernel_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have hsub : ∀ k, (Q *ᵥ u.ofLp) k - (Q *ᵥ v.ofLp) k = (Q *ᵥ (u - v).ofLp) k := fun k ↦ by
    rw [show (u - v).ofLp = u.ofLp - v.ofLp from rfl, Matrix.mulVec_sub, Pi.sub_apply]
  rw [hsub 0, hsub 1]

/-- Symmetry of `d2dWgikKernel`. -/
theorem d2dWgikKernel_symm (Ξ : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    d2dWgikKernel Ξ Q u v = d2dWgikKernel Ξ Q v u :=
  RKHS.wgikMatrixKernel_symm Ξ Q u.ofLp v.ofLp

/-- Constant diagonal evaluation `d2dWgikKernel Ξ Q u u = ∑ k, Ξ k`. -/
@[grind =]
theorem d2dWgikKernel_self (Ξ : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    d2dWgikKernel Ξ Q u u = ∑ k : Fin 2, Ξ k :=
  RKHS.wgikMatrixKernel_self Ξ Q u.ofLp

/-- Sufficient interval-width criterion for positive semidefiniteness of the WGIK Gram matrix on a
nonempty finite sample `ξ`. -/
theorem posSemidef_gramMatrix_d2dWgikKernel_of_range_lt {N : ℕ} (hN : 0 < N)
    {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    (hΞ : ∀ k : Fin 2,
      Finset.univ.sup' (by have := Fin.pos_iff_nonempty.mp hN; exact Finset.univ_nonempty)
        (fun i ↦ (Q *ᵥ (ξ i).ofLp) k) -
      Finset.univ.inf' (by have := Fin.pos_iff_nonempty.mp hN; exact Finset.univ_nonempty)
        (fun i ↦ (Q *ᵥ (ξ i).ofLp) k) < Ξ k) :
    (RKHS.gramMatrix (d2dWgikKernel Ξ Q) ξ).PosSemidef := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hgram :
      RKHS.gramMatrix (d2dWgikKernel Ξ Q) ξ =
        RKHS.gramMatrix (RKHS.wgikMatrixKernel Ξ Q) (fun i ↦ (ξ i).ofLp) := by
    ext i j; simp only [RKHS.gramMatrix_apply, d2dWgikKernel_def]
  rw [hgram]
  exact RKHS.posSemidef_gramMatrix_wgikMatrixKernel_of_range_lt hΞ

/-- Column-vector range criterion when `Q` is symmetric (`Qᵀ = Q`, e.g. `whiteningMatrix hCov`). -/
theorem posSemidef_gramMatrix_d2dWgikKernel_of_col_range_lt_of_isSymm {N : ℕ} (hN : 0 < N)
    {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    (hΞ : ∀ k : Fin 2,
      Finset.univ.sup' (by have := Fin.pos_iff_nonempty.mp hN; exact Finset.univ_nonempty)
        (fun i ↦ (Qᵀ *ᵥ (ξ i).ofLp) k) -
      Finset.univ.inf' (by have := Fin.pos_iff_nonempty.mp hN; exact Finset.univ_nonempty)
        (fun i ↦ (Qᵀ *ᵥ (ξ i).ofLp) k) < Ξ k) :
    (RKHS.gramMatrix (d2dWgikKernel Ξ Q) ξ).PosSemidef := by
  rw [hQ.eq] at hΞ
  exact posSemidef_gramMatrix_d2dWgikKernel_of_range_lt hN ξ hΞ

/-- Witness refuting the claim that the interval-width criterion implies strict positive
definiteness `K ≻ 0` of the WGIK Gram matrix, even on four distinct sample points. -/
theorem exists_d2dWgik_range_lt_posSemidef_not_posDef :
    ∃ (ξ : Fin 4 → EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ) (Ξ : Fin 2 → ℝ),
      Function.Injective ξ ∧
      (∀ k : Fin 2,
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Q *ᵥ (ξ i).ofLp) k) -
          Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (Q *ᵥ (ξ i).ofLp) k) < Ξ k) ∧
      (RKHS.gramMatrix (d2dWgikKernel Ξ Q) ξ).PosSemidef ∧
      ¬ (RKHS.gramMatrix (d2dWgikKernel Ξ Q) ξ).PosDef := by
  let ξ : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[0, 1], !₂[1, 0], !₂[1, 1]]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Ξ : Fin 2 → ℝ := fun _ ↦ 10
  obtain ⟨hinj, hrange, hpsd, _, _, hnotpd⟩ :=
    RKHS.wgikMatrixKernel_posSemidef_not_posDef_unitSquare
  have hξ_eq : ∀ i : Fin 4, (ξ i).ofLp = ![![(0 : ℝ), 0], ![0, 1], ![1, 0], ![1, 1]] i := by
    intro i; fin_cases i <;> rfl
  have hgram :
      RKHS.gramMatrix (d2dWgikKernel Ξ Q) ξ =
        RKHS.gramMatrix (RKHS.wgikMatrixKernel Ξ Q)
          ![![(0 : ℝ), 0], ![0, 1], ![1, 0], ![1, 1]] := by
    ext i j; simp only [RKHS.gramMatrix_apply, d2dWgikKernel_def, hξ_eq]
  refine ⟨ξ, Q, Ξ, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact hinj (by simpa [hξ_eq] using congrArg WithLp.ofLp hij)
  · intro k; simpa only [hξ_eq, Q, Ξ] using hrange k
  · rw [hgram]; exact hpsd
  · rw [hgram]; exact hnotpd

/-- Kolmogorov RKHS feature map extending `hK.kolmogorovFeature` from `Fin N` to
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def wgikSampleFeature {N : ℕ} {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hK : (RKHS.gramMatrix (d2dWgikKernel Ξ Q) ξ).PosSemidef)
    (g : EuclideanSpace ℝ (Fin 2)) : hK.KolmogorovSpace :=
  @dite _ (∃ i : Fin N, ξ i = g) (Classical.propDecidable _)
    (fun h ↦ hK.kolmogorovFeature h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `wgikSampleFeature`. -/
theorem wgikSampleFeature_def {N : ℕ} {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hK : (RKHS.gramMatrix (d2dWgikKernel Ξ Q) ξ).PosSemidef)
    (g : EuclideanSpace ℝ (Fin 2)) :
    wgikSampleFeature hK g =
      @dite _ (∃ i : Fin N, ξ i = g) (Classical.propDecidable _)
        (fun h ↦ hK.kolmogorovFeature h.choose) (fun _ ↦ 0) := by rfl

/-- Evaluates `wgikSampleFeature hK` on any sample point `ξ i` as `hK.kolmogorovFeature i`. -/
theorem wgikSampleFeature_sample {N : ℕ} {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hK : (RKHS.gramMatrix (d2dWgikKernel Ξ Q) ξ).PosSemidef) (i : Fin N) :
    wgikSampleFeature hK (ξ i) = hK.kolmogorovFeature i := by
  classical
  have hex : ∃ j : Fin N, ξ j = ξ i := ⟨i, rfl⟩
  have hnsq := Matrix.PosSemidef.norm_kolmogorovFeature_sub_sq hK hex.choose i
  have hdiff : ‖hK.kolmogorovFeature hex.choose - hK.kolmogorovFeature i‖ ^ 2 = 0 := by
    rw [hnsq, RCLike.re_to_real, RCLike.re_to_real, RCLike.re_to_real]
    simp only [RKHS.gramMatrix_apply, hex.choose_spec, d2dWgikKernel_self]; ring
  simp only [wgikSampleFeature_def, hex, ↓reduceDIte]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))

/-- Inner products of `wgikSampleFeature hK` on sample points recover `d2dWgikKernel Ξ Q`. -/
theorem inner_wgikSampleFeature {N : ℕ} {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hK : (RKHS.gramMatrix (d2dWgikKernel Ξ Q) ξ).PosSemidef) (i j : Fin N) :
    ⟪wgikSampleFeature hK (ξ i), wgikSampleFeature hK (ξ j)⟫_ℝ =
      d2dWgikKernel Ξ Q (ξ i) (ξ j) := by
  rw [wgikSampleFeature_sample, wgikSampleFeature_sample]
  exact (Matrix.PosSemidef.inner_kolmogorovFeature hK i j).trans (RKHS.gramMatrix_apply _ _ _ _)

/-- Existence of a soft-margin SVC KKT tuple on the Kolmogorov RKHS realization of `d2dWgikKernel`
under the interval-width criterion. -/
theorem exists_wgik_sample_svc_kkt {N : ℕ} (hN : 0 < N) {Ξ : Fin 2 → ℝ}
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) {C : ℝ}
    (hNC : 1 ≤ (N : ℝ) * C)
    (hK : (RKHS.gramMatrix (d2dWgikKernel Ξ Q) ξ).PosSemidef) :
    ∃ (R2 : ℝ) (ρ : hK.KolmogorovSpace) (ψ lam η : Fin N → ℝ),
      0 ≤ R2 ∧ IsSVCKKT (wgikSampleFeature hK) ξ C R2 ρ ψ lam η :=
  exists_svc_kkt hN (wgikSampleFeature hK) ξ hNC

/-- When `d2dWgikKernel Ξ Q` has coordinate ranges bounded by `Ξ k` on a box `B` containing all
samples `ξ i`, there exists a Hilbert space `H` and feature map `φ : EuclideanSpace ℝ (Fin 2) → H`
realizing `d2dWgikKernel Ξ Q` everywhere on `B × B`, together with a soft-margin KKT tuple. -/
theorem exists_wgik_box_feature_svc_kkt {N : ℕ} (hN : 0 < N)
    {m M Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) {C : ℝ} (hNC : 1 ≤ (N : ℝ) * C)
    (_hmM : ∀ i k, m k ≤ (Q *ᵥ (ξ i).ofLp) k ∧ (Q *ᵥ (ξ i).ofLp) k ≤ M k)
    (hΞ : ∀ k, (M k - m k) / 2 ≤ Ξ k) :
    let B : Set (EuclideanSpace ℝ (Fin 2)) :=
      {g | ∀ k, m k ≤ (Q *ᵥ g.ofLp) k ∧ (Q *ᵥ g.ofLp) k ≤ M k}
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (φ : EuclideanSpace ℝ (Fin 2) → H) (R2 : ℝ) (ρ : H) (ψ lam η : Fin N → ℝ),
      (∀ u ∈ B, ∀ v ∈ B, ⟪φ u, φ v⟫_ℝ = d2dWgikKernel Ξ Q u v) ∧
      0 ≤ R2 ∧ IsSVCKKT φ ξ C R2 ρ ψ lam η := by
  intro B
  classical
  let kB : B → B → ℝ := RKHS.wgikKernel Ξ fun k u ↦ (Q *ᵥ u.1.ofLp) k
  have : Fact (RKHS.toOpKernel kB).PosSemidef :=
    ⟨(RKHS.isPsdKernel_wgikKernel (fun k u ↦ u.2 k) hΞ).posSemidef_toOpKernel⟩
  let φ : EuclideanSpace ℝ (Fin 2) → RKHS.OfKernel (RKHS.toOpKernel kB) := fun u ↦
    if hu : u ∈ B then RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel kB)) ⟨u, hu⟩ 1 else 0
  have hinner : ∀ u ∈ B, ∀ v ∈ B, ⟪φ u, φ v⟫_ℝ = d2dWgikKernel Ξ Q u v := by
    intro u hu v hv
    simp only [φ, hu, hv, ↓reduceDIte, RKHS.inner_kerFun_one_kerFun_one, kB]
    rw [RKHS.wgikKernel_apply, d2dWgikKernel_apply]
    have hsym :
        ∑ k : Fin 2, |(Q *ᵥ v.ofLp) k - (Q *ᵥ u.ofLp) k| =
          ∑ k : Fin 2, |(Q *ᵥ u.ofLp) k - (Q *ᵥ v.ofLp) k| :=
      Finset.sum_congr rfl fun k _ ↦ abs_sub_comm _ _
    rw [hsym]
  obtain ⟨R2, ρ, ψ, lam, η, hR2, hkkt⟩ := exists_svc_kkt hN φ ξ hNC
  exact ⟨RKHS.OfKernel (RKHS.toOpKernel kB), inferInstance, inferInstance,
    φ, R2, ρ, ψ, lam, η, hinner, hR2, hkkt⟩

end WhiteningAndWGIK

/-! ### 2. WGIK Polytope and Robust Counterpart LP Duality (Equations (44)--(50)) -/

section PolytopeAndDuality

/-- Algebraic expansion of the `lam`-weighted WGIK similarity sum over `svcSupportSet lam`
into a constant term minus the weighted `ℓ¹` distances `‖Q (u - ξ i)‖₁`. -/
theorem sum_mul_d2dWgikKernel_eq {N : ℕ} (Ξ : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ∑ i ∈ svcSupportSet lam, lam i * d2dWgikKernel Ξ Q u (ξ i) =
      (∑ i ∈ svcSupportSet lam, lam i) * (∑ k : Fin 2, Ξ k) -
        ∑ i ∈ svcSupportSet lam,
          lam i * (|(Q *ᵥ (u - ξ i).ofLp) 0| + |(Q *ᵥ (u - ξ i).ofLp) 1|) := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [d2dWgikKernel_eq_sub_abs]; ring

/-- Squared distance from `φ u` to a weighted feature-space center `ρ` in terms of
`d2dWgikKernel`. -/
theorem sq_norm_sub_dualCenter_eq_wgik {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : EuclideanSpace ℝ (Fin 2) → H} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    {ρ : H} {lam : Fin N → ℝ} (hρ_supp : ρ = ∑ i ∈ svcSupportSet lam, lam i • φ (ξ i))
    {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hu_diag : ‖φ u‖ ^ 2 = d2dWgikKernel Ξ Q u u)
    (hu_cross : ∀ i : Fin N, ⟪φ u, φ (ξ i)⟫_ℝ = d2dWgikKernel Ξ Q u (ξ i)) :
    ‖φ u - ρ‖ ^ 2 =
      ∑ k : Fin 2, Ξ k - 2 * ∑ i ∈ svcSupportSet lam, lam i * d2dWgikKernel Ξ Q u (ξ i) +
        ‖ρ‖ ^ 2 := by
  rw [norm_sub_sq_real, hu_diag, d2dWgikKernel_self]
  have hinner : ⟪φ u, ρ⟫_ℝ = ∑ i ∈ svcSupportSet lam, lam i * d2dWgikKernel Ξ Q u (ξ i) := by
    conv_lhs => rw [hρ_supp]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, hu_cross i]
  rw [hinner]

/-- Kernel-similarity halfspace `d2dWgikSet` generated by `svcSupportSet lam` and `l`. -/
def d2dWgikSet {N : ℕ} (Ξ : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (l : Fin N) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {g | ∑ i ∈ svcSupportSet lam, lam i * d2dWgikKernel Ξ Q (ξ l) (ξ i) ≤
    ∑ i ∈ svcSupportSet lam, lam i * d2dWgikKernel Ξ Q g (ξ i)}

/-- Definitional unfolding of `d2dWgikSet`. -/
theorem d2dWgikSet_def {N : ℕ} (Ξ : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (l : Fin N) :
    d2dWgikSet Ξ Q ξ lam l =
      {g | ∑ i ∈ svcSupportSet lam, lam i * d2dWgikKernel Ξ Q (ξ l) (ξ i) ≤
        ∑ i ∈ svcSupportSet lam, lam i * d2dWgikKernel Ξ Q g (ξ i)} := by rfl

/-- Membership characterization for `d2dWgikSet`. -/
@[simp, grind =]
theorem mem_d2dWgikSet_iff {N : ℕ} {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {lam : Fin N → ℝ} {l : Fin N}
    {g : EuclideanSpace ℝ (Fin 2)} :
    g ∈ d2dWgikSet Ξ Q ξ lam l ↔
      ∑ i ∈ svcSupportSet lam, lam i * d2dWgikKernel Ξ Q (ξ l) (ξ i) ≤
        ∑ i ∈ svcSupportSet lam, lam i * d2dWgikKernel Ξ Q g (ξ i) := by rfl

/-- Whenever `φ` realizes `d2dWgikKernel Ξ Q` on `{g} ∪ range ξ` and `l ∈ svcBoundarySet C lam`,
membership `g ∈ svcUncertaintySet φ R2 ρ` coincides with `g ∈ d2dWgikSet Ξ Q ξ lam l`. -/
theorem mem_svcUncertaintySet_iff_mem_d2dWgikSet_of_kernel {N : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : EuclideanSpace ℝ (Fin 2) → H} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    {C R2 : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ} (hkkt : IsSVCKKT φ ξ C R2 ρ ψ lam η)
    {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ} {g : EuclideanSpace ℝ (Fin 2)}
    (hg_diag : ‖φ g‖ ^ 2 = d2dWgikKernel Ξ Q g g)
    (hg_cross : ∀ i : Fin N, ⟪φ g, φ (ξ i)⟫_ℝ = d2dWgikKernel Ξ Q g (ξ i))
    (hξ_inner : ∀ i j : Fin N, ⟪φ (ξ i), φ (ξ j)⟫_ℝ = d2dWgikKernel Ξ Q (ξ i) (ξ j))
    {l : Fin N} (hl : l ∈ svcBoundarySet C lam) :
    g ∈ svcUncertaintySet φ R2 ρ ↔ g ∈ d2dWgikSet Ξ Q ξ lam l := by
  obtain ⟨hsvdd, _⟩ := isSVCKKT_iff_isSVDDKKT.mp hkkt
  rw [svcBoundarySet_def] at hl
  have hR2 : R2 = ‖φ (ξ l) - ρ‖ ^ 2 :=
    (hsvdd.boundary_eq_of_mem_svddBoundarySupportSet hl).2.symm
  have hρ_supp : ρ = ∑ i ∈ svcSupportSet lam, lam i • φ (ξ i) := by
    rw [svcSupportSet_def]; exact hsvdd.svddDualCenter_eq_sum_supportSet
  have hgu := sq_norm_sub_dualCenter_eq_wgik hρ_supp hg_diag hg_cross
  have hlu := sq_norm_sub_dualCenter_eq_wgik hρ_supp
    ((real_inner_self_eq_norm_sq (φ (ξ l))).symm.trans (hξ_inner l l)) (fun i ↦ hξ_inner l i)
  rw [mem_svcUncertaintySet_iff, mem_d2dWgikSet_iff, hR2, hgu, hlu]
  constructor <;> intro h <;> linarith

/-- WGIK polytope radius `ϱ = ∑ i ∈ svcSupportSet lam, lam i * ‖Q (ξ l - ξ i)‖₁`. -/
noncomputable def wgikPolytopeRadius {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (l : Fin N) : ℝ :=
  ∑ i ∈ svcSupportSet lam,
    lam i * (|(Q *ᵥ (ξ l - ξ i).ofLp) 0| + |(Q *ᵥ (ξ l - ξ i).ofLp) 1|)

/-- Definitional unfolding of `wgikPolytopeRadius`. -/
theorem wgikPolytopeRadius_def {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (l : Fin N) :
    wgikPolytopeRadius Q ξ lam l =
      ∑ i ∈ svcSupportSet lam,
        lam i * (|(Q *ᵥ (ξ l - ξ i).ofLp) 0| + |(Q *ᵥ (ξ l - ξ i).ofLp) 1|) := by rfl

/-- Evaluation of `wgikPolytopeRadius`. -/
@[simp, grind =]
theorem wgikPolytopeRadius_apply {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (l : Fin N) :
    wgikPolytopeRadius Q ξ lam l =
      ∑ i ∈ svcSupportSet lam,
        lam i * (|(Q *ᵥ (ξ l - ξ i).ofLp) 0| + |(Q *ᵥ (ξ l - ξ i).ofLp) 1|) := by rfl

/-- Nonnegativity of `wgikPolytopeRadius`. -/
theorem wgikPolytopeRadius_nonneg {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (l : Fin N) :
    0 ≤ wgikPolytopeRadius Q ξ lam l := by
  rw [wgikPolytopeRadius_apply]
  refine Finset.sum_nonneg fun i hi ↦
    mul_nonneg (mem_svcSupportSet_iff.mp hi).le (add_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Invariance of `wgikPolytopeRadius` over all boundary support vectors `l₁, l₂ ∈ svcBoundarySet`
at any soft-margin KKT tuple realizing `d2dWgikKernel Ξ Q` on the sample `ξ`. -/
theorem wgikPolytopeRadius_invariant_on_boundary {N : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : EuclideanSpace ℝ (Fin 2) → H} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    {C R2 : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ} (hkkt : IsSVCKKT φ ξ C R2 ρ ψ lam η)
    {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hξ_inner : ∀ i j : Fin N, ⟪φ (ξ i), φ (ξ j)⟫_ℝ = d2dWgikKernel Ξ Q (ξ i) (ξ j))
    {l₁ l₂ : Fin N} (hl₁ : l₁ ∈ svcBoundarySet C lam) (hl₂ : l₂ ∈ svcBoundarySet C lam) :
    wgikPolytopeRadius Q ξ lam l₁ = wgikPolytopeRadius Q ξ lam l₂ := by
  obtain ⟨hsvdd, _⟩ := isSVCKKT_iff_isSVDDKKT.mp hkkt
  rw [svcBoundarySet_def] at hl₁ hl₂
  have hρ_supp : ρ = ∑ i ∈ svcSupportSet lam, lam i • φ (ξ i) := by
    rw [svcSupportSet_def]; exact hsvdd.svddDualCenter_eq_sum_supportSet
  have h1 := (hsvdd.boundary_eq_of_mem_svddBoundarySupportSet hl₁).2
  have h2 := (hsvdd.boundary_eq_of_mem_svddBoundarySupportSet hl₂).2
  have hn1 := sq_norm_sub_dualCenter_eq_wgik hρ_supp
    ((real_inner_self_eq_norm_sq (φ (ξ l₁))).symm.trans (hξ_inner l₁ l₁)) (fun i ↦ hξ_inner l₁ i)
  have hn2 := sq_norm_sub_dualCenter_eq_wgik hρ_supp
    ((real_inner_self_eq_norm_sq (φ (ξ l₂))).symm.trans (hξ_inner l₂ l₂)) (fun i ↦ hξ_inner l₂ i)
  have hs1 := sum_mul_d2dWgikKernel_eq Ξ Q ξ lam (ξ l₁)
  have hs2 := sum_mul_d2dWgikKernel_eq Ξ Q ξ lam (ξ l₂)
  rw [wgikPolytopeRadius_apply, wgikPolytopeRadius_apply]; linarith

/-- WGIK polytope uncertainty set `{g | ∑ i ∈ ℱ, lam i * ‖Q (g - ξ i)‖₁ ≤ ϱ}`. -/
def wgikPolytopeSet {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {g | ∑ i ∈ svcSupportSet lam,
    lam i * (|(Q *ᵥ (g - ξ i).ofLp) 0| + |(Q *ᵥ (g - ξ i).ofLp) 1|) ≤ ϱ}

/-- Definitional unfolding of `wgikPolytopeSet`. -/
theorem wgikPolytopeSet_def {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ) :
    wgikPolytopeSet Q ξ lam ϱ =
      {g | ∑ i ∈ svcSupportSet lam,
        lam i * (|(Q *ᵥ (g - ξ i).ofLp) 0| + |(Q *ᵥ (g - ξ i).ofLp) 1|) ≤ ϱ} := by rfl

/-- Membership characterization for `wgikPolytopeSet`. -/
@[simp, grind =]
theorem mem_wgikPolytopeSet_iff {N : ℕ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {lam : Fin N → ℝ} {ϱ : ℝ}
    {g : EuclideanSpace ℝ (Fin 2)} :
    g ∈ wgikPolytopeSet Q ξ lam ϱ ↔
      ∑ i ∈ svcSupportSet lam,
        lam i * (|(Q *ᵥ (g - ξ i).ofLp) 0| + |(Q *ᵥ (g - ξ i).ofLp) 1|) ≤ ϱ := by rfl

/-- Monotonicity of `wgikPolytopeSet` in the radius parameter `ϱ`. -/
theorem wgikPolytopeSet_mono {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) {ϱ₁ ϱ₂ : ℝ} (hϱ : ϱ₁ ≤ ϱ₂) :
    wgikPolytopeSet Q ξ lam ϱ₁ ⊆ wgikPolytopeSet Q ξ lam ϱ₂ :=
  fun _ hg ↦ hg.trans hϱ

/-- Sample point `ξ l` belongs to `wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam l)`. -/
theorem mem_wgikPolytopeSet_self {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (l : Fin N) :
    ξ l ∈ wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam l) := by
  rw [mem_wgikPolytopeSet_iff, wgikPolytopeRadius_apply]

/-- Exact algebraic equivalence `d2dWgikSet Ξ Q ξ lam l = wgikPolytopeSet Q ξ lam ϱ` for all
`g : EuclideanSpace ℝ (Fin 2)`, where `ϱ = wgikPolytopeRadius Q ξ lam l`. -/
theorem d2dWgikSet_eq_wgikPolytopeSet {N : ℕ} (Ξ : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (l : Fin N) :
    d2dWgikSet Ξ Q ξ lam l = wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam l) := by
  ext g
  rw [mem_d2dWgikSet_iff, mem_wgikPolytopeSet_iff, wgikPolytopeRadius_apply,
    sum_mul_d2dWgikKernel_eq Ξ Q ξ lam g, sum_mul_d2dWgikKernel_eq Ξ Q ξ lam (ξ l)]
  constructor <;> intro h <;> linarith

/-- Convexity of `wgikPolytopeSet Q ξ lam ϱ`. -/
theorem convex_wgikPolytopeSet {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ) :
    Convex ℝ (wgikPolytopeSet Q ξ lam ϱ) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  rw [mem_wgikPolytopeSet_iff] at hg₁ hg₂ ⊢
  have hcomb : ∀ i : Fin N, ∀ k : Fin 2,
      (Q *ᵥ (a • g₁ + b • g₂ - ξ i).ofLp) k =
        a * (Q *ᵥ (g₁ - ξ i).ofLp) k + b * (Q *ᵥ (g₂ - ξ i).ofLp) k := fun i k ↦ by
    have hvec : (a • g₁ + b • g₂ - ξ i).ofLp = a • (g₁ - ξ i).ofLp + b • (g₂ - ξ i).ofLp := by
      ext j
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc a * g₁ j + b * g₂ j - ξ i j = a * g₁ j + b * g₂ j - (a + b) * ξ i j := by
              rw [hab, one_mul]
        _ = a * (g₁ j - ξ i j) + b * (g₂ j - ξ i j) := by ring
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have habs : ∀ i k, |(Q *ᵥ (a • g₁ + b • g₂ - ξ i).ofLp) k| ≤
      a * |(Q *ᵥ (g₁ - ξ i).ofLp) k| + b * |(Q *ᵥ (g₂ - ξ i).ofLp) k| := fun i k ↦ by
    calc
      |(Q *ᵥ (a • g₁ + b • g₂ - ξ i).ofLp) k|
          = |a * (Q *ᵥ (g₁ - ξ i).ofLp) k + b * (Q *ᵥ (g₂ - ξ i).ofLp) k| := by rw [hcomb i k]
      _ ≤ |a * (Q *ᵥ (g₁ - ξ i).ofLp) k| + |b * (Q *ᵥ (g₂ - ξ i).ofLp) k| := abs_add_le _ _
      _ = a * |(Q *ᵥ (g₁ - ξ i).ofLp) k| + b * |(Q *ᵥ (g₂ - ξ i).ofLp) k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hle :
      ∑ i ∈ svcSupportSet lam,
          lam i * (|(Q *ᵥ (a • g₁ + b • g₂ - ξ i).ofLp) 0| +
            |(Q *ᵥ (a • g₁ + b • g₂ - ξ i).ofLp) 1|) ≤
        a * ∑ i ∈ svcSupportSet lam,
            lam i * (|(Q *ᵥ (g₁ - ξ i).ofLp) 0| + |(Q *ᵥ (g₁ - ξ i).ofLp) 1|) +
          b * ∑ i ∈ svcSupportSet lam,
            lam i * (|(Q *ᵥ (g₂ - ξ i).ofLp) 0| + |(Q *ᵥ (g₂ - ξ i).ofLp) 1|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    nlinarith [(mem_svcSupportSet_iff.mp hi).le, habs i 0, habs i 1]
  calc
    ∑ i ∈ svcSupportSet lam,
        lam i * (|(Q *ᵥ (a • g₁ + b • g₂ - ξ i).ofLp) 0| +
          |(Q *ᵥ (a • g₁ + b • g₂ - ξ i).ofLp) 1|)
      ≤ a * ∑ i ∈ svcSupportSet lam,
            lam i * (|(Q *ᵥ (g₁ - ξ i).ofLp) 0| + |(Q *ᵥ (g₁ - ξ i).ofLp) 1|) +
          b * ∑ i ∈ svcSupportSet lam,
            lam i * (|(Q *ᵥ (g₂ - ξ i).ofLp) 0| + |(Q *ᵥ (g₂ - ξ i).ofLp) 1|) := hle
    _ ≤ a * ϱ + b * ϱ :=
        add_le_add (mul_le_mul_of_nonneg_left hg₁ ha) (mul_le_mul_of_nonneg_left hg₂ hb)
    _ = ϱ := by rw [← add_mul, hab, one_mul]

/-- Closedness of `wgikPolytopeSet Q ξ lam ϱ`. -/
theorem isClosed_wgikPolytopeSet {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ) :
    IsClosed (wgikPolytopeSet Q ξ lam ϱ) := by
  have hc : ∀ i : Fin N, ∀ k : Fin 2,
      Continuous fun g : EuclideanSpace ℝ (Fin 2) ↦ |(Q *ᵥ (g - ξ i).ofLp) k| := fun i k ↦ by
    have heq : (fun g : EuclideanSpace ℝ (Fin 2) ↦ (Q *ᵥ (g - ξ i).ofLp) k) =
        fun g ↦ ∑ j : Fin 2, Q k j * (g j - ξ i j) := by
      ext g; simp [mulVec, dotProduct]
    have hc0 : Continuous fun g : EuclideanSpace ℝ (Fin 2) ↦ (Q *ᵥ (g - ξ i).ofLp) k := by
      rw [heq]
      exact continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((PiLp.continuous_apply 2 _ j).sub continuous_const)
    exact hc0.abs
  exact isClosed_le (continuous_finsetSum _ fun i _ ↦
    continuous_const.mul ((hc i 0).add (hc i 1))) continuous_const

/-- Measurability of `wgikPolytopeSet Q ξ lam ϱ`. -/
theorem measurableSet_wgikPolytopeSet {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ) :
    MeasurableSet (wgikPolytopeSet Q ξ lam ϱ) :=
  (isClosed_wgikPolytopeSet Q ξ lam ϱ).measurableSet

/-- Auxiliary epigraph representation `wgikEpigraphSet` of the WGIK polytope. -/
def wgikEpigraphSet {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {g | ∃ v : svcSupportSet lam → Fin 2 → ℝ,
    (∑ i, lam i.1 * (v i 0 + v i 1) ≤ ϱ) ∧
    ∀ i, -(v i) ≤ Q *ᵥ (g - ξ i.1).ofLp ∧ Q *ᵥ (g - ξ i.1).ofLp ≤ v i}

/-- Definitional unfolding of `wgikEpigraphSet`. -/
theorem wgikEpigraphSet_def {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ) :
    wgikEpigraphSet Q ξ lam ϱ =
      {g | ∃ v : svcSupportSet lam → Fin 2 → ℝ,
        (∑ i, lam i.1 * (v i 0 + v i 1) ≤ ϱ) ∧
        ∀ i, -(v i) ≤ Q *ᵥ (g - ξ i.1).ofLp ∧ Q *ᵥ (g - ξ i.1).ofLp ≤ v i} := by rfl

/-- Membership characterization for `wgikEpigraphSet`. -/
@[simp, grind =]
theorem mem_wgikEpigraphSet_iff {N : ℕ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {lam : Fin N → ℝ} {ϱ : ℝ}
    {g : EuclideanSpace ℝ (Fin 2)} :
    g ∈ wgikEpigraphSet Q ξ lam ϱ ↔
      ∃ v : svcSupportSet lam → Fin 2 → ℝ,
        (∑ i, lam i.1 * (v i 0 + v i 1) ≤ ϱ) ∧
        ∀ i, -(v i) ≤ Q *ᵥ (g - ξ i.1).ofLp ∧ Q *ᵥ (g - ξ i.1).ofLp ≤ v i := by rfl

/-- Equivalence `wgikPolytopeSet = wgikEpigraphSet`. -/
theorem wgikPolytopeSet_eq_wgikEpigraphSet {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ) :
    wgikPolytopeSet Q ξ lam ϱ = wgikEpigraphSet Q ξ lam ϱ := by
  ext g
  rw [mem_wgikPolytopeSet_iff, mem_wgikEpigraphSet_iff]
  constructor
  · intro hg
    refine ⟨fun i k ↦ |(Q *ᵥ (g - ξ i.1).ofLp) k|, ?_,
      fun i ↦ ⟨fun _ ↦ neg_abs_le _, fun _ ↦ le_abs_self _⟩⟩
    rwa [← Finset.sum_coe_sort (svcSupportSet lam)] at hg
  · rintro ⟨v, hv_sum, hv_box⟩
    rw [← Finset.sum_coe_sort (svcSupportSet lam)]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hv_sum
    exact mul_le_mul_of_nonneg_left (add_le_add (abs_le.mpr ⟨(hv_box i).1 0, (hv_box i).2 0⟩)
      (abs_le.mpr ⟨(hv_box i).1 1, (hv_box i).2 1⟩)) (mem_svcSupportSet_iff.mp i.2).le

/-- Tractable LP dual robust counterpart constraint for the WGIK polytope uncertainty set. -/
def WGIKRobustDualConstraint {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (γdMin : ℝ) (κ : ℝ) (φ ω : Fin N → Fin 2 → ℝ) : Prop :=
  0 ≤ κ ∧
    (∀ i ∈ svcSupportSet lam, ∀ k, 0 ≤ φ i k ∧ 0 ≤ ω i k) ∧
    (∑ i ∈ svcSupportSet lam, Qᵀ *ᵥ (ω i - φ i)) = p.ofLp ∧
    (∀ i ∈ svcSupportSet lam, ω i + φ i = (lam i * κ) • (1 : Fin 2 → ℝ)) ∧
    γdMin ≤ (∑ i ∈ svcSupportSet lam, (ω i - φ i) ⬝ᵥ (Q *ᵥ (ξ i).ofLp)) - ϱ * κ

/-- Definitional unfolding of `WGIKRobustDualConstraint`. -/
theorem wgikRobustDualConstraint_def {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (γdMin : ℝ) (κ : ℝ) (φ ω : Fin N → Fin 2 → ℝ) :
    WGIKRobustDualConstraint Q ξ lam ϱ p γdMin κ φ ω =
      (0 ≤ κ ∧ (∀ i ∈ svcSupportSet lam, ∀ k, 0 ≤ φ i k ∧ 0 ≤ ω i k) ∧
        (∑ i ∈ svcSupportSet lam, Qᵀ *ᵥ (ω i - φ i)) = p.ofLp ∧
        (∀ i ∈ svcSupportSet lam, ω i + φ i = (lam i * κ) • (1 : Fin 2 → ℝ)) ∧
        γdMin ≤ (∑ i ∈ svcSupportSet lam, (ω i - φ i) ⬝ᵥ (Q *ᵥ (ξ i).ofLp)) - ϱ * κ) := by rfl

/-- Characterization of `WGIKRobustDualConstraint`. -/
@[simp, grind =]
theorem wgikRobustDualConstraint_iff {N : ℕ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {lam : Fin N → ℝ} {ϱ : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {γdMin κ : ℝ} {φ ω : Fin N → Fin 2 → ℝ} :
    WGIKRobustDualConstraint Q ξ lam ϱ p γdMin κ φ ω ↔
      0 ≤ κ ∧ (∀ i ∈ svcSupportSet lam, ∀ k, 0 ≤ φ i k ∧ 0 ≤ ω i k) ∧
        (∑ i ∈ svcSupportSet lam, Qᵀ *ᵥ (ω i - φ i)) = p.ofLp ∧
        (∀ i ∈ svcSupportSet lam, ω i + φ i = (lam i * κ) • (1 : Fin 2 → ℝ)) ∧
        γdMin ≤ (∑ i ∈ svcSupportSet lam, (ω i - φ i) ⬝ᵥ (Q *ᵥ (ξ i).ofLp)) - ϱ * κ := by rfl

/-- Cone scaling of `WGIKRobustDualConstraint`: scaling `(κ, φ, ω)` by `α ≥ 1` preserves
feasibility for `α • p` whenever `0 ≤ γdMin`. -/
theorem WGIKRobustDualConstraint.smul_of_one_le {N : ℕ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {lam : Fin N → ℝ} {ϱ : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {γdMin κ : ℝ} {φ ω : Fin N → Fin 2 → ℝ}
    (h : WGIKRobustDualConstraint Q ξ lam ϱ p γdMin κ φ ω) {α : ℝ} (hα : 1 ≤ α)
    (hγ : 0 ≤ γdMin) :
    WGIKRobustDualConstraint Q ξ lam ϱ (α • p) γdMin (α * κ) (α • φ) (α • ω) := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  rcases h with ⟨hκ, hnn, hstat_p, hstat_v, hobj⟩
  refine ⟨mul_nonneg hα0 hκ,
    fun i hi k ↦ ⟨mul_nonneg hα0 (hnn i hi k).1, mul_nonneg hα0 (hnn i hi k).2⟩, ?_,
    fun i hi ↦ ?_, ?_⟩
  · have hlin :
        ∑ i ∈ svcSupportSet lam, Qᵀ *ᵥ ((α • ω) i - (α • φ) i) =
          α • ∑ i ∈ svcSupportSet lam, Qᵀ *ᵥ (ω i - φ i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (α • ω) i - (α • φ) i = α • (ω i - φ i) from by ext k; simp; ring,
        Matrix.mulVec_smul]
    rw [hlin, hstat_p]; rfl
  · ext k
    have hk := congrFun (hstat_v i hi) k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at hk ⊢
    nlinarith
  · have hdot :
        ∑ i ∈ svcSupportSet lam, ((α • ω) i - (α • φ) i) ⬝ᵥ (Q *ᵥ (ξ i).ofLp) =
          α * ∑ i ∈ svcSupportSet lam, (ω i - φ i) ⬝ᵥ (Q *ᵥ (ξ i).ofLp) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdot]
    nlinarith

/-- Weak LP duality: feasibility of `WGIKRobustDualConstraint` implies `γdMin ≤ ⟪p, g⟫_ℝ` for
every `g ∈ wgikPolytopeSet Q ξ lam ϱ`. -/
theorem forall_mem_wgikPolytopeSet_of_dual {N : ℕ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {lam : Fin N → ℝ} {ϱ : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {γdMin : ℝ}
    (hdual : ∃ κ φ ω, WGIKRobustDualConstraint Q ξ lam ϱ p γdMin κ φ ω) :
    ∀ g ∈ wgikPolytopeSet Q ξ lam ϱ, γdMin ≤ ⟪p, g⟫_ℝ := by
  intro g hg
  rw [wgikPolytopeSet_eq_wgikEpigraphSet, mem_wgikEpigraphSet_iff] at hg
  rcases hg with ⟨v, hv_sum, hv_box⟩
  rcases hdual with ⟨κ, φ, ω, hκ, hnn, hstat_p, hstat_v, hobj⟩
  have hinner : ⟪p, g⟫_ℝ = p.ofLp ⬝ᵥ g.ofLp := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hinner, ← hstat_p]
  have hpair :
      (∑ i ∈ svcSupportSet lam, Qᵀ *ᵥ (ω i - φ i)) ⬝ᵥ g.ofLp =
        ∑ i ∈ svcSupportSet lam, (ω i - φ i) ⬝ᵥ (Q *ᵥ g.ofLp) := by
    rw [sum_dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]
  have hdiff :
      (∑ i ∈ svcSupportSet lam, (ω i - φ i) ⬝ᵥ (Q *ᵥ (ξ i).ofLp)) -
          ∑ i ∈ svcSupportSet lam, (ω i - φ i) ⬝ᵥ (Q *ᵥ g.ofLp) =
        ∑ i ∈ svcSupportSet lam,
          (φ i ⬝ᵥ (Q *ᵥ (g - ξ i).ofLp) + ω i ⬝ᵥ (-(Q *ᵥ (g - ξ i).ofLp))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (g - ξ i).ofLp = g.ofLp - (ξ i).ofLp from rfl, Matrix.mulVec_sub]
    simp only [dotProduct, Pi.sub_apply, Pi.neg_apply, Fin.sum_univ_two]; ring
  have hle_sum :
      ∑ i : svcSupportSet lam,
          (φ i.1 ⬝ᵥ (Q *ᵥ (g - ξ i.1).ofLp) + ω i.1 ⬝ᵥ (-(Q *ᵥ (g - ξ i.1).ofLp))) ≤
        κ * ∑ i : svcSupportSet lam, lam i.1 * (v i 0 + v i 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hφ : φ i.1 ⬝ᵥ (Q *ᵥ (g - ξ i.1).ofLp) ≤ φ i.1 ⬝ᵥ v i :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ((hv_box i).2 k) (hnn i.1 i.2 k).1
    have hω : ω i.1 ⬝ᵥ (-(Q *ᵥ (g - ξ i.1).ofLp)) ≤ ω i.1 ⬝ᵥ v i :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (neg_le.mp ((hv_box i).1 k)) (hnn i.1 i.2 k).2
    have h0 := congrFun (hstat_v i.1 i.2) 0
    have h1 := congrFun (hstat_v i.1 i.2) 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, dotProduct,
      Fin.sum_univ_two] at h0 h1 hφ hω ⊢
    have hsum0 : φ i.1 0 * v i 0 + ω i.1 0 * v i 0 = κ * (lam i.1 * v i 0) := by
      calc φ i.1 0 * v i 0 + ω i.1 0 * v i 0 = (ω i.1 0 + φ i.1 0) * v i 0 := by ring
        _ = (lam i.1 * κ) * v i 0 := by rw [h0]
        _ = κ * (lam i.1 * v i 0) := by ring
    have hsum1 : φ i.1 1 * v i 1 + ω i.1 1 * v i 1 = κ * (lam i.1 * v i 1) := by
      calc φ i.1 1 * v i 1 + ω i.1 1 * v i 1 = (ω i.1 1 + φ i.1 1) * v i 1 := by ring
        _ = (lam i.1 * κ) * v i 1 := by rw [h1]
        _ = κ * (lam i.1 * v i 1) := by ring
    linarith
  have hle_sort :
      ∑ i : svcSupportSet lam,
          (φ i.1 ⬝ᵥ (Q *ᵥ (g - ξ i.1).ofLp) + ω i.1 ⬝ᵥ (-(Q *ᵥ (g - ξ i.1).ofLp))) =
        ∑ i ∈ svcSupportSet lam,
          (φ i ⬝ᵥ (Q *ᵥ (g - ξ i).ofLp) + ω i ⬝ᵥ (-(Q *ᵥ (g - ξ i).ofLp))) :=
    Finset.sum_coe_sort (svcSupportSet lam)
      (fun i ↦ φ i ⬝ᵥ (Q *ᵥ (g - ξ i).ofLp) + ω i ⬝ᵥ (-(Q *ᵥ (g - ξ i).ofLp)))
  have hsum_sort :
      ∑ i : svcSupportSet lam, lam i.1 * (v i 0 + v i 1) ≤ ϱ := hv_sum
  rw [hpair]
  linarith [hobj, hdiff, hle_sum, hle_sort, mul_le_mul_of_nonneg_left hsum_sort hκ]

private abbrev PolyhedronVar (N : ℕ) (lam : Fin N → ℝ) : Type :=
  Fin 2 ⊕ (svcSupportSet lam × Fin 2)

private abbrev PolyhedronRow (N : ℕ) (lam : Fin N → ℝ) : Type :=
  Unit ⊕ (svcSupportSet lam × Fin 2) ⊕ (svcSupportSet lam × Fin 2)

private noncomputable def wgikPolyMatrix {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (lam : Fin N → ℝ) : Matrix (PolyhedronRow N lam) (PolyhedronVar N lam) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (), Sum.inl _ => 0
    | Sum.inl (), Sum.inr (i, _) => lam i.1
    | Sum.inr (Sum.inl (_, k)), Sum.inl j => Q k j
    | Sum.inr (Sum.inl p), Sum.inr q => if p = q then -1 else 0
    | Sum.inr (Sum.inr (_, k)), Sum.inl j => -Q k j
    | Sum.inr (Sum.inr p), Sum.inr q => if p = q then -1 else 0

private noncomputable def wgikPolyRhs {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ) :
    PolyhedronRow N lam → ℝ
  | Sum.inl () => ϱ
  | Sum.inr (Sum.inl (i, k)) => (Q *ᵥ (ξ i.1).ofLp) k
  | Sum.inr (Sum.inr (i, k)) => -(Q *ᵥ (ξ i.1).ofLp) k

private lemma mem_wgikPolyMatrix_iff {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ)
    (s : PolyhedronVar N lam → ℝ) :
    s ∈ Matrix.matrixPolyhedron (wgikPolyMatrix Q lam) (wgikPolyRhs Q ξ lam ϱ) ↔
      (∑ i : svcSupportSet lam, lam i.1 * (s (Sum.inr (i, 0)) + s (Sum.inr (i, 1))) ≤ ϱ) ∧
      ∀ i : svcSupportSet lam,
        (∀ k, -(s (Sum.inr (i, k))) ≤ (Q *ᵥ ((WithLp.toLp 2 (s ∘ Sum.inl)) - ξ i.1).ofLp) k) ∧
        (∀ k, (Q *ᵥ ((WithLp.toLp 2 (s ∘ Sum.inl)) - ξ i.1).ofLp) k ≤ s (Sum.inr (i, k))) := by
  rw [Matrix.mem_matrixPolyhedron_iff]
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (s ∘ Sum.inl)
  have hrow0 : (wgikPolyMatrix Q lam *ᵥ s) (Sum.inl ()) =
      ∑ i : svcSupportSet lam, lam i.1 * (s (Sum.inr (i, 0)) + s (Sum.inr (i, 1))) := by
    simp only [mulVec, dotProduct, wgikPolyMatrix, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fin.sum_univ_two, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hrow1 : ∀ i k, (wgikPolyMatrix Q lam *ᵥ s) (Sum.inr (Sum.inl (i, k))) =
      (Q *ᵥ g.ofLp) k - s (Sum.inr (i, k)) := fun i k ↦ by
    simp only [mulVec, dotProduct, wgikPolyMatrix, Matrix.of_apply, Fintype.sum_sum_type,
      ite_mul, zero_mul, neg_mul, one_mul]
    have hite : (∑ x : svcSupportSet lam × Fin 2,
        if (i, k) = x then -s (Sum.inr x) else 0) = -s (Sum.inr (i, k)) :=
      (Finset.sum_eq_single (i, k) (fun x _ hx ↦ by simp [hx.symm]) (by simp)).trans (by simp)
    have hsum : ∑ j : Fin 2, Q k j * s (Sum.inl j) = (Q *ᵥ g.ofLp) k := rfl
    rw [hite, hsum, show (Q *ᵥ g.ofLp) k = ∑ x, Q k x * g.ofLp x from rfl]; ring
  have hrow2 : ∀ i k, (wgikPolyMatrix Q lam *ᵥ s) (Sum.inr (Sum.inr (i, k))) =
      -(Q *ᵥ g.ofLp) k - s (Sum.inr (i, k)) := fun i k ↦ by
    simp only [mulVec, dotProduct, wgikPolyMatrix, Matrix.of_apply, Fintype.sum_sum_type,
      ite_mul, zero_mul, neg_mul, one_mul]
    have hite : (∑ x : svcSupportSet lam × Fin 2,
        if (i, k) = x then -s (Sum.inr x) else 0) = -s (Sum.inr (i, k)) :=
      (Finset.sum_eq_single (i, k) (fun x _ hx ↦ by simp [hx.symm]) (by simp)).trans (by simp)
    have hsum : ∑ j : Fin 2, -(Q k j * s (Sum.inl j)) = -(Q *ᵥ g.ofLp) k := by
      rw [Finset.sum_neg_distrib]; rfl
    rw [hite, hsum, show (Q *ᵥ g.ofLp) k = ∑ x, Q k x * g.ofLp x from rfl]; ring
  have hdiff : ∀ i : svcSupportSet lam, ∀ k,
      (Q *ᵥ (g - ξ i.1).ofLp) k = (Q *ᵥ g.ofLp) k - (Q *ᵥ (ξ i.1).ofLp) k := fun i k ↦ by
    rw [show (g - ξ i.1).ofLp = g.ofLp - (ξ i.1).ofLp from rfl, Matrix.mulVec_sub, Pi.sub_apply]
  constructor
  · intro hs
    refine ⟨by simpa [hrow0, wgikPolyRhs] using hs (Sum.inl ()), fun i ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
    · have h := hs (Sum.inr (Sum.inr (i, k)))
      rw [hrow2, wgikPolyRhs] at h; rw [hdiff]; linarith
    · have h := hs (Sum.inr (Sum.inl (i, k)))
      rw [hrow1, wgikPolyRhs] at h; rw [hdiff]; linarith
  · rintro ⟨hsum, hbox⟩ (⟨⟩ | ⟨⟨i, k⟩ | ⟨i, k⟩⟩)
    · rw [hrow0, wgikPolyRhs]; exact hsum
    · rw [hrow1, wgikPolyRhs]; have := (hbox i).2 k; rw [hdiff] at this; linarith
    · rw [hrow2, wgikPolyRhs]; have := (hbox i).1 k; rw [hdiff] at this; linarith

/-- Strong LP duality equivalence for the WGIK polytope robust counterpart: when
`wgikPolytopeSet Q ξ lam ϱ` is nonempty, `γdMin ≤ ⟪p, g⟫_ℝ` holds for all `g` in the polytope
if and only if there exist `(κ, φ, ω)` satisfying
`WGIKRobustDualConstraint Q ξ lam ϱ p γdMin κ φ ω`. -/
theorem forall_mem_wgikPolytopeSet_iff_exists_dual {N : ℕ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {lam : Fin N → ℝ} {ϱ : ℝ}
    (hne : (wgikPolytopeSet Q ξ lam ϱ).Nonempty)
    (p : EuclideanSpace ℝ (Fin 2)) (γdMin : ℝ) :
    (∀ g ∈ wgikPolytopeSet Q ξ lam ϱ, γdMin ≤ ⟪p, g⟫_ℝ) ↔
      ∃ κ φ ω, WGIKRobustDualConstraint Q ξ lam ϱ p γdMin κ φ ω := by
  refine ⟨fun hrob ↦ ?_, forall_mem_wgikPolytopeSet_of_dual⟩
  obtain ⟨g₀, hg₀⟩ := hne
  rw [wgikPolytopeSet_eq_wgikEpigraphSet, mem_wgikEpigraphSet_iff] at hg₀
  rcases hg₀ with ⟨v₀, hv₀_sum, hv₀_box⟩
  let s₀ : PolyhedronVar N lam → ℝ := Sum.elim g₀.ofLp (fun ik ↦ v₀ ik.1 ik.2)
  have hs₀ : s₀ ∈ Matrix.matrixPolyhedron (wgikPolyMatrix Q lam) (wgikPolyRhs Q ξ lam ϱ) :=
    (mem_wgikPolyMatrix_iff Q ξ lam ϱ s₀).mpr ⟨hv₀_sum, fun i ↦ ⟨(hv₀_box i).1, (hv₀_box i).2⟩⟩
  let a : PolyhedronVar N lam → ℝ := Sum.elim (-p.ofLp) 0
  have hpoly :
      ∀ s ∈ Matrix.matrixPolyhedron (wgikPolyMatrix Q lam) (wgikPolyRhs Q ξ lam ϱ),
        a ⬝ᵥ s ≤ -γdMin := fun s hs ↦ by
    have hs' := (mem_wgikPolyMatrix_iff Q ξ lam ϱ s).mp hs
    have hg : WithLp.toLp 2 (s ∘ Sum.inl) ∈ wgikPolytopeSet Q ξ lam ϱ := by
      rw [wgikPolytopeSet_eq_wgikEpigraphSet, mem_wgikEpigraphSet_iff]
      exact ⟨fun i k ↦ s (Sum.inr (i, k)), hs'.1, fun i ↦ ⟨(hs'.2 i).1, (hs'.2 i).2⟩⟩
    have hge := hrob _ hg
    have hdot : a ⬝ᵥ s = -⟪p, WithLp.toLp 2 (s ∘ Sum.inl)⟫_ℝ := by
      simp only [dotProduct, Fintype.sum_sum_type, a, Sum.elim_inl, Sum.elim_inr, PiLp.inner_apply,
        Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      simp; ring
    linarith
  obtain ⟨μ, hμ_nn, hμ_eq, hμ_rhs⟩ :=
    (Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff ⟨s₀, hs₀⟩ a (-γdMin)).mp hpoly
  classical
  let κ : ℝ := μ (Sum.inl ())
  let φ : Fin N → Fin 2 → ℝ := fun i k ↦
    if h : i ∈ svcSupportSet lam then μ (Sum.inr (Sum.inl (⟨i, h⟩, k))) else 0
  let ω : Fin N → Fin 2 → ℝ := fun i k ↦
    if h : i ∈ svcSupportSet lam then μ (Sum.inr (Sum.inr (⟨i, h⟩, k))) else 0
  refine ⟨κ, φ, ω, hμ_nn (Sum.inl ()), fun i hi k ↦ ?_, ?_, fun i hi ↦ ?_, ?_⟩
  · simp only [φ, ω, hi, ↓reduceDIte]
    exact ⟨hμ_nn _, hμ_nn _⟩
  · ext j
    have hj := congrFun hμ_eq (Sum.inl j)
    simp only [mulVec, dotProduct, Matrix.transpose_apply, wgikPolyMatrix, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, zero_mul, zero_add, a,
      Sum.elim_inl, Pi.neg_apply] at hj
    simp only [Finset.sum_apply, mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply,
      Fin.sum_univ_two]
    rw [← Finset.sum_coe_sort (svcSupportSet lam)]
    have hsum :
        ∑ i : svcSupportSet lam,
            (Q 0 j * (ω i.1 0 - φ i.1 0) + Q 1 j * (ω i.1 1 - φ i.1 1)) =
          -(∑ i : svcSupportSet lam, (Q 0 j * μ (Sum.inr (Sum.inl (i, 0))) +
              Q 1 j * μ (Sum.inr (Sum.inl (i, 1)))) +
            ∑ i : svcSupportSet lam, ((-Q 0 j) * μ (Sum.inr (Sum.inr (i, 0))) +
              (-Q 1 j) * μ (Sum.inr (Sum.inr (i, 1))))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [φ, ω, i.2, ↓reduceDIte]; ring
    rw [hsum, show ∑ x : svcSupportSet lam, (Q 0 j * μ (Sum.inr (Sum.inl (x, 0))) +
        Q 1 j * μ (Sum.inr (Sum.inl (x, 1)))) +
        ∑ x : svcSupportSet lam, (-Q 0 j * μ (Sum.inr (Sum.inr (x, 0))) +
        -Q 1 j * μ (Sum.inr (Sum.inr (x, 1)))) = -p.ofLp j from by
      simpa only [Fin.sum_univ_two] using hj]
    ring
  · ext k
    have hik := congrFun hμ_eq (Sum.inr (⟨i, hi⟩, k))
    simp only [mulVec, dotProduct, Matrix.transpose_apply, wgikPolyMatrix, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, ite_mul, zero_mul, neg_mul, one_mul, Prod.mk.eta,
      a, Sum.elim_inr, Pi.zero_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hik
    rw [show (default : Unit) = () from rfl] at hik
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
    have hφ : μ (Sum.inr (Sum.inl (⟨i, hi⟩, k))) = φ i k := by simp only [φ, hi, ↓reduceDIte]
    have hω : μ (Sum.inr (Sum.inr (⟨i, hi⟩, k))) = ω i k := by simp only [ω, hi, ↓reduceDIte]
    dsimp only [κ] at hik ⊢; linarith
  · simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
      wgikPolyRhs] at hμ_rhs
    rw [show (default : Unit) = () from rfl] at hμ_rhs
    rw [← Finset.sum_coe_sort (svcSupportSet lam)]
    have hsum :
        (∑ i : svcSupportSet lam, ∑ k : Fin 2,
            μ (Sum.inr (Sum.inl (i, k))) * (Q *ᵥ (ξ i.1).ofLp) k) +
          ∑ i : svcSupportSet lam, ∑ k : Fin 2,
            μ (Sum.inr (Sum.inr (i, k))) * -(Q *ᵥ (ξ i.1).ofLp) k =
          -∑ i : svcSupportSet lam, (ω i.1 - φ i.1) ⬝ᵥ (Q *ᵥ (ξ i.1).ofLp) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [dotProduct, Pi.sub_apply, φ, ω, i.2, ↓reduceDIte, Fin.sum_univ_two]
      ring
    dsimp only [κ] at hμ_rhs ⊢; linarith

/-- Full `ChanceAllocationFeasible` certificate from `WGIKRobustDualConstraint` and HPR coverage of
`wgikPolytopeSet`. -/
theorem chanceAllocationFeasible_of_wgik {N : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure P]
    {prm : D2DNetworkParams} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {lam : Fin N → ℝ} {ϱ pc pd : ℝ}
    (hσ : 0 < prm.σ2)
    (hcov : 1 - prm.ε ≤ P.real (wgikPolytopeSet Q ξ lam ϱ))
    (hc : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd)
    (hpc0 : 0 ≤ pc) (hpcMax : pc ≤ prm.pcMax) (hpd0 : 0 ≤ pd) (hpdMax : pd ≤ prm.pdMax)
    (hg1 : ∀ g ∈ wgikPolytopeSet Q ξ lam ϱ, 0 ≤ g 1)
    (hdual : ∃ κ φ ω,
      WGIKRobustDualConstraint Q ξ lam ϱ (powerVec prm.σ2 prm.γdMin pc pd) prm.γdMin κ φ ω) :
    ChanceAllocationFeasible P prm pc pd :=
  chanceAllocationFeasible_of_hpr hσ hcov hc hpc0 hpcMax hpd0 hpdMax hg1
    (forall_mem_wgikPolytopeSet_of_dual hdual)

end PolytopeAndDuality

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private lemma besselSampleCov_witness_eq :
    let ξ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[100, 10], !₂[102, 10], !₂[101, 12]]
    besselSampleCov ξ = !![1, 0; 0, 4 / 3] := by
  intro ξ
  rw [besselSampleCov_eq_sum_sub (by decide : 1 < 3)]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [ξ, Matrix.smul_apply, Fin.sum_univ_three] <;> norm_num

private lemma inv_diag_witness :
    (!![(1 : ℝ), 0; 0, 4 / 3])⁻¹ = !![1, 0; 0, 3 / 4] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete non-degenerate `N = 3` witness jointly inhabiting positive-definite `besselSampleCov`,
whitening matrix `Q`, valid WGIK parameter `Ξ` exceeding coordinate ranges, valid `IsSVCKKT` via
`KolmogorovSpace`, nonempty `wgikPolytopeSet`, feasible `WGIKRobustDualConstraint`, and
`ChanceAllocationFeasible` with `0 < pc`, `0 < pd`, and `0 < prm.gdB`. -/
theorem exists_nondegenerate_wgik_svc_witness :
    ∃ (prm : D2DNetworkParams) (P : Measure (EuclideanSpace ℝ (Fin 2)))
      (ξ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (Ξ : Fin 2 → ℝ)
      (hCov : (besselSampleCov ξ).PosDef)
      (hK : (RKHS.gramMatrix (d2dWgikKernel Ξ (whiteningMatrix hCov)) ξ).PosSemidef)
      (C R2 : ℝ) (ρ : hK.KolmogorovSpace) (ψ lam η : Fin 3 → ℝ)
      (l : Fin 3) (pc pd κ : ℝ) (φDual ωDual : Fin 3 → Fin 2 → ℝ),
      IsProbabilityMeasure P ∧ IsValidParams prm ∧ Function.Injective ξ ∧
      (∀ k : Fin 2,
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (whiteningMatrix hCov *ᵥ (ξ i).ofLp) k) -
          Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (whiteningMatrix hCov *ᵥ (ξ i).ofLp) k) <
          Ξ k) ∧
      0 ≤ R2 ∧ IsSVCKKT (wgikSampleFeature hK) ξ C R2 ρ ψ lam η ∧
      l ∈ svcBoundarySet C lam ∧
      (wgikPolytopeSet (whiteningMatrix hCov) ξ lam
        (wgikPolytopeRadius (whiteningMatrix hCov) ξ lam l)).Nonempty ∧
      WGIKRobustDualConstraint (whiteningMatrix hCov) ξ lam
        (wgikPolytopeRadius (whiteningMatrix hCov) ξ lam l)
        (powerVec prm.σ2 prm.γdMin pc pd) prm.γdMin κ φDual ωDual ∧
      ChanceAllocationFeasible P prm pc pd ∧ 0 < pc ∧ 0 < pd ∧ 0 < prm.gdB := by
  let prm : D2DNetworkParams := ⟨1, 1, 2, 1 / 2, 1, 1, 4, 4, 1 / 2⟩
  let ξ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[100, 10], !₂[102, 10], !₂[101, 12]]
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure (EuclideanSpace ℝ (Fin 2)))
  have hprm : IsValidParams prm := by simp [prm]; norm_num
  have hinj : Function.Injective ξ := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h0 (by norm_num [ξ])
  have hCov_eq : besselSampleCov ξ = !![1, 0; 0, 4 / 3] := besselSampleCov_witness_eq
  have hCov : (besselSampleCov ξ).PosDef := by
    rw [hCov_eq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v hv ↦ ?_⟩
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; exact hv (by ext i; fin_cases i <;> simp [h.1, h.2])
    simp only [dotProduct, mulVec, star_trivial, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases hv' with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := whiteningMatrix hCov
  let Ξ : Fin 2 → ℝ := fun k ↦
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Q *ᵥ (ξ i).ofLp) k) -
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (Q *ᵥ (ξ i).ofLp) k) + 1
  have hΞ : ∀ k : Fin 2,
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (Q *ᵥ (ξ i).ofLp) k) -
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (Q *ᵥ (ξ i).ofLp) k) < Ξ k := fun k ↦ by
    dsimp [Ξ]; linarith
  have hK : (RKHS.gramMatrix (d2dWgikKernel Ξ Q) ξ).PosSemidef :=
    posSemidef_gramMatrix_d2dWgikKernel_of_range_lt (by decide : 0 < 3) ξ hΞ
  let C : ℝ := 2 / 3
  obtain ⟨R2, ρ, ψ, lam, η, hR2, hkkt⟩ :=
    exists_wgik_sample_svc_kkt (by decide : 0 < 3) ξ (C := C) (by norm_num [C]) hK
  have hbd_ne : (svcBoundarySet C lam).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hlam0C : ∀ i : Fin 3, lam i = 0 ∨ lam i = C := fun i ↦ by
      have hi : i ∉ svcBoundarySet C lam := by rw [h_empty]; simp
      rw [mem_svcBoundarySet_iff, not_and_or, not_lt, not_lt] at hi
      have hbox := (isSVCDualFeasible_iff.mp (isSVCDualFeasible_iff_svdd.mpr
        (isSVCKKT_iff_isSVDDKKT.mp hkkt).1.dualFeasible)).1 i
      rcases hi with hle | hge
      · exact Or.inl (le_antisymm hle hbox.1)
      · exact Or.inr (le_antisymm hbox.2 hge)
    have hsum_card : ∑ i : Fin 3, lam i = ((svcSupportSet lam).card : ℝ) * C := by
      have hsub : ∑ i : Fin 3, lam i = ∑ i ∈ svcSupportSet lam, lam i := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
        rw [mem_svcSupportSet_iff] at hi
        exact (hlam0C i).resolve_right (fun hC ↦ hi (by rw [hC]; norm_num [C]))
      rw [hsub]
      calc ∑ i ∈ svcSupportSet lam, lam i = ∑ _i ∈ svcSupportSet lam, C :=
            Finset.sum_congr rfl fun i hi ↦
              (hlam0C i).resolve_left (mem_svcSupportSet_iff.mp hi).ne'
        _ = ((svcSupportSet lam).card : ℝ) * C := by simp
    have h1 := (isSVCKKT_iff.mp hkkt).2.2.2.1
    rw [hsum_card] at h1
    have hnat : 2 * (svcSupportSet lam).card = 3 := by
      exact_mod_cast (show (2 * ((svcSupportSet lam).card : ℝ)) = 3 by dsimp [C] at h1; linarith)
    omega
  obtain ⟨l, hl⟩ := hbd_ne
  let ϱ : ℝ := wgikPolytopeRadius Q ξ lam l
  have hϱ_ne : (wgikPolytopeSet Q ξ lam ϱ).Nonempty := ⟨ξ l, mem_wgikPolytopeSet_self Q ξ lam l⟩
  have hnorm_Q : ∀ v : Fin 2 → ℝ,
      ((Q *ᵥ v) 0) ^ 2 + ((Q *ᵥ v) 1) ^ 2 = v 0 ^ 2 + (3 / 4) * v 1 ^ 2 := fun v ↦ by
    have hdot : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) =
        v ⬝ᵥ ((!![1, 0; 0, 3 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
      calc (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ v)) := by
            rw [dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
        _ = v ⬝ᵥ ((Q * Q) *ᵥ v) := by rw [(isSymm_whiteningMatrix hCov).eq, mulVec_mulVec]
        _ = v ⬝ᵥ ((!![1, 0; 0, 3 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
            rw [whiteningMatrix_mul_self hCov, hCov_eq, inv_diag_witness]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdot
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith
  have hL_pair : ∀ i j : Fin 3,
      |(Q *ᵥ (ξ i - ξ j).ofLp) 0| + |(Q *ᵥ (ξ i - ξ j).ofLp) 1| < 4 := fun i j ↦ by
    set v : Fin 2 → ℝ := (ξ i - ξ j).ofLp
    have hv0 : |v 0| ≤ 2 := by fin_cases i <;> fin_cases j <;> simp [v, ξ] <;> norm_num
    have hv1 : |v 1| ≤ 2 := by fin_cases i <;> fin_cases j <;> simp [v, ξ] <;> norm_num
    have h0sq : v 0 ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hv0 2; rw [sq_abs] at this; linarith
    have h1sq : v 1 ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hv1 2; rw [sq_abs] at this; linarith
    have hL_sq : (|(Q *ᵥ v) 0| + |(Q *ᵥ v) 1|) ^ 2 ≤
        2 * (((Q *ᵥ v) 0) ^ 2 + ((Q *ᵥ v) 1) ^ 2) := by
      nlinarith [sq_nonneg (|(Q *ᵥ v) 0| - |(Q *ᵥ v) 1|), sq_abs ((Q *ᵥ v) 0), sq_abs ((Q *ᵥ v) 1)]
    rw [hnorm_Q v] at hL_sq
    nlinarith [abs_nonneg ((Q *ᵥ v) 0), abs_nonneg ((Q *ᵥ v) 1)]
  have hsum_lam : ∑ i ∈ svcSupportSet lam, lam i = 1 := by
    rw [← (isSVCKKT_iff.mp hkkt).2.2.2.1]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    exact le_antisymm (not_lt.mp (by rwa [mem_svcSupportSet_iff] at hi))
      ((isSVCKKT_iff.mp hkkt).2.1 i)
  have hϱ_lt : ϱ < 4 := by
    dsimp [ϱ]
    rw [wgikPolytopeRadius_apply]
    have hle :
        ∑ i ∈ svcSupportSet lam,
            lam i * (|(Q *ᵥ (ξ l - ξ i).ofLp) 0| + |(Q *ᵥ (ξ l - ξ i).ofLp) 1|) <
          ∑ i ∈ svcSupportSet lam, lam i * 4 :=
      Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hL_pair l i).le
        (mem_svcSupportSet_iff.mp hi).le)
        ⟨l, mem_svcSupportSet_iff.mpr (mem_svcBoundarySet_iff.mp hl).1,
          mul_lt_mul_of_pos_left (hL_pair l l) (mem_svcBoundarySet_iff.mp hl).1⟩
    rw [← Finset.sum_mul, hsum_lam, one_mul] at hle; exact hle
  have hg_bounds : ∀ g ∈ wgikPolytopeSet Q ξ lam ϱ, 96 < g 0 ∧ 5 < g 1 ∧ g 1 < 17 := by
    intro g hg
    rw [mem_wgikPolytopeSet_iff] at hg
    have hex_i0 : ∃ i₀ ∈ svcSupportSet lam,
        |(Q *ᵥ (g - ξ i₀).ofLp) 0| + |(Q *ᵥ (g - ξ i₀).ofLp) 1| ≤ ϱ := by
      by_contra hno; push Not at hno
      have hgt : ϱ < ∑ i ∈ svcSupportSet lam,
          lam i * (|(Q *ᵥ (g - ξ i).ofLp) 0| + |(Q *ᵥ (g - ξ i).ofLp) 1|) := by
        calc ϱ = ∑ i ∈ svcSupportSet lam, lam i * ϱ := by rw [← Finset.sum_mul, hsum_lam, one_mul]
          _ < _ := Finset.sum_lt_sum (fun i hi ↦
                mul_le_mul_of_nonneg_left (hno i hi).le (mem_svcSupportSet_iff.mp hi).le)
                ⟨l, mem_svcSupportSet_iff.mpr (mem_svcBoundarySet_iff.mp hl).1,
                  mul_lt_mul_of_pos_left (hno l (mem_svcSupportSet_iff.mpr
                    (mem_svcBoundarySet_iff.mp hl).1)) (mem_svcBoundarySet_iff.mp hl).1⟩
      linarith
    obtain ⟨i₀, _, hi₀⟩ := hex_i0
    set w := Q *ᵥ (g - ξ i₀).ofLp
    have h0 : (g 0 - ξ i₀ 0) ^ 2 + (3 / 4) * (g 1 - ξ i₀ 1) ^ 2 = w 0 ^ 2 + w 1 ^ 2 :=
      (hnorm_Q (g - ξ i₀).ofLp).symm
    have h1 : w 0 ^ 2 + w 1 ^ 2 ≤ (|w 0| + |w 1|) ^ 2 := by
      nlinarith [sq_abs (w 0), sq_abs (w 1), abs_nonneg (w 0), abs_nonneg (w 1)]
    have hsq_lt : (g 0 - ξ i₀ 0) ^ 2 + (3 / 4) * (g 1 - ξ i₀ 1) ^ 2 < 16 := by
      have : |w 0| + |w 1| < 4 := hi₀.trans_lt hϱ_lt
      nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)]
    have hg0_bound : -4 < g 0 - ξ i₀ 0 := by nlinarith [sq_nonneg (g 1 - ξ i₀ 1)]
    have hg1_bound : -5 < g 1 - ξ i₀ 1 ∧ g 1 - ξ i₀ 1 < 5 := by
      have : (g 1 - ξ i₀ 1) ^ 2 < 25 := by nlinarith [sq_nonneg (g 0 - ξ i₀ 0)]
      constructor <;> nlinarith
    have hξ0 : 100 ≤ ξ i₀ 0 := by fin_cases i₀ <;> simp [ξ] <;> norm_num
    have hξ1 : 10 ≤ ξ i₀ 1 ∧ ξ i₀ 1 ≤ 12 := by fin_cases i₀ <;> simp [ξ] <;> norm_num
    exact ⟨by linarith, by linarith, by linarith⟩
  have hg1 : ∀ g ∈ wgikPolytopeSet Q ξ lam ϱ, 0 ≤ g 1 := fun g hg ↦ by
    linarith [(hg_bounds g hg).2.1]
  have hrob : ∀ g ∈ wgikPolytopeSet Q ξ lam ϱ,
      prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin 2 1, g⟫_ℝ := fun g hg ↦ by
    rw [inner_powerVec_eq]; dsimp [prm]; linarith [hg_bounds g hg]
  obtain ⟨κ, φDual, ωDual, hdual⟩ :=
    (forall_mem_wgikPolytopeSet_iff_exists_dual hϱ_ne (powerVec prm.σ2 prm.γdMin 2 1)
      prm.γdMin).mp hrob
  classical
  have hcov : 1 - prm.ε ≤ P.real (wgikPolytopeSet Q ξ lam ϱ) := by
    have hmeas := measurableSet_wgikPolytopeSet Q ξ lam ϱ
    have hfilter : (Finset.univ.filter fun j ↦ ξ j ∈ wgikPolytopeSet Q ξ lam ϱ) =
        svcInlierSet (wgikSampleFeature hK) ξ R2 ρ := by
      ext j
      rw [Finset.mem_filter, mem_svcInlierSet_iff, ← mem_svcUncertaintySet_iff]
      simp only [Finset.mem_univ, true_and]
      have hmem := mem_svcUncertaintySet_iff_mem_d2dWgikSet_of_kernel hkkt
        (by rw [← real_inner_self_eq_norm_sq, inner_wgikSampleFeature, d2dWgikKernel_self])
        (fun i ↦ inner_wgikSampleFeature hK j i) (fun i m ↦ inner_wgikSampleFeature hK i m) hl
      rw [d2dWgikSet_eq_wgikPolytopeSet] at hmem; exact hmem.symm
    have hreal : P.real (wgikPolytopeSet Q ξ lam ϱ) =
        ((Finset.univ.filter fun j ↦ ξ j ∈ wgikPolytopeSet Q ξ lam ϱ).card : ℝ) / 3 := by
      rw [Measure.real, TauCeti.Probability.empiricalFiniteMeasure_apply hmeas, Fintype.card_fin,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_sum (fun i _ ↦ by
          by_cases hm : ξ i ∈ wgikPolytopeSet Q ξ lam ϱ <;> simp [hm]),
        Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, div_eq_inv_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hm : ξ i ∈ wgikPolytopeSet Q ξ lam ϱ <;> simp [hm]
    rw [hreal, hfilter, le_div_iff₀ (by norm_num)]
    exact svcInlierSet_card_ge_one_sub_mul hkkt (by simp [C, prm]; norm_num)
  have hc : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB 2 1 := by
    rw [cellularSinr_def]; dsimp [prm]; norm_num
  exact ⟨prm, P, ξ, Ξ, hCov, hK, C, R2, ρ, ψ, lam, η, l, 2, 1, κ, φDual, ωDual,
    inferInstance, hprm, hinj, hΞ, hR2, hkkt, hl, hϱ_ne, hdual,
    chanceAllocationFeasible_of_wgik hprm.σ2_pos hcov hc (by norm_num) (by norm_num [prm])
      (by norm_num) (by norm_num [prm]) hg1 ⟨κ, φDual, ωDual, hdual⟩,
    by norm_num, by norm_num, by norm_num [prm]⟩

end NonVacuity

end Papers.arxiv_2105_08324

end
