module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tareq Y. Al-Naffouri, Muhammad Moinuddin,
   Anum Ali, "Mean-square Analysis of the NLMS Algorithm", arXiv:2108.03721 (v1),
   https://arxiv.org/abs/2108.03721. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03721.LearningCurves

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Mean-Square Stability, Asymptotic Tracking and Steady-State EMSE/MSD, and Benchmark Witness

This module establishes the mean-square stability step-size criterion
$0 < \mu < 1 / \lambda_{\max}(A^{-1/2} B A^{-1/2})$ (Table 1, Row 4), derives the asymptotic
tracking and steady-state EMSE and MSD formulas (Eq. (8) and Table 1, Rows 5–7), and verifies
positive definiteness of the Section V exponential Toeplitz regressor autocorrelation model under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_03721.symmMomentAInvMulB`,
  `Papers.arxiv_2108_03721.isSymm_symmMomentAInvMulB`,
  `Papers.arxiv_2108_03721.mean_square_stability_eigenvalues_lt_one`: Schur stability of
  $F = I - \mu A + \mu^2 B$ under the mean-square step-size bound.
* `Papers.arxiv_2108_03721.tendsto_tracking_emse`,
  `Papers.arxiv_2108_03721.tendsto_tracking_emse_trace`,
  `Papers.arxiv_2108_03721.tendsto_steadyState_emse`,
  `Papers.arxiv_2108_03721.tendsto_steadyState_emse_trace`,
  `Papers.arxiv_2108_03721.tendsto_steadyState_msd`,
  `Papers.arxiv_2108_03721.tendsto_steadyState_msd_trace`: asymptotic tracking and steady-state
  EMSE and MSD formulas.
* `Papers.arxiv_2108_03721.benchmarkOptimalWeight`,
  `Papers.arxiv_2108_03721.toeplitzCorrMatrix`,
  `Papers.arxiv_2108_03721.toeplitzCorrMatrix_def`,
  `Papers.arxiv_2108_03721.toeplitzCorrMatrix_zero`,
  `Papers.arxiv_2108_03721.toeplitzCorrMatrix_isHermitian`,
  `Papers.arxiv_2108_03721.toeplitzCorrMatrix_posDef`: Section V simulation model and positive
  definiteness of the exponential Toeplitz correlation matrix.

## Source correspondence

* `Report_v2.tex` (`arXiv:2108.03721v1`, Sections II and V):
  - Eq. (8) and Table 1 (Rows 4–7):
    `mean_square_stability_eigenvalues_lt_one`, `tendsto_tracking_emse`,
    `tendsto_tracking_emse_trace`, `tendsto_steadyState_emse`, `tendsto_steadyState_emse_trace`,
    `tendsto_steadyState_msd`, `tendsto_steadyState_msd_trace`.
  - Section V: `benchmarkOptimalWeight`, `toeplitzCorrMatrix`, `toeplitzCorrMatrix_zero`,
    `toeplitzCorrMatrix_posDef`.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2108_03721

/-! ### 1. Mean-Square Stability Criterion (Table 1, Row 4) -/

/-- Symmetrized fourth-order normalized moment matrix $A^{-1/2} B A^{-1/2}$, similar to
$A^{-1} B$ and real symmetric positive semidefinite. -/
def symmMomentAInvMulB {M : ℕ} (lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  let s : Fin M → ℝ := fun k ↦ (Real.sqrt (momentA lam k k))⁻¹
  Matrix.diagonal s * momentB lam * Matrix.diagonal s

/-- Symmetry of `symmMomentAInvMulB`. -/
theorem isSymm_symmMomentAInvMulB {M : ℕ} (lam : Fin M → ℝ) :
    (symmMomentAInvMulB lam).IsSymm := by
  ext i j
  simp only [symmMomentAInvMulB, Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [(isSymm_momentB lam).apply i j]
  ring

private lemma integrable_momentB_quad {M : ℕ} (lam : Fin M → ℝ) (x : Fin M → ℝ) :
    Integrable (fun u : Fin M → ℂ ↦
      (∑ k : Fin M, x k * (‖u k‖ ^ 2 / vecNormSq u)) ^ 2) (diagComplexGaussian lam) := by
  let B : ℝ := (∑ k : Fin M, |x k|) ^ 2
  have hmeas : Measurable fun u : Fin M → ℂ ↦
      (∑ k : Fin M, x k * (‖u k‖ ^ 2 / vecNormSq u)) ^ 2 := by fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable B (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : |∑ k : Fin M, x k * (‖u k‖ ^ 2 / vecNormSq u)| ≤ ∑ k : Fin M, |x k| := by
    calc |∑ k : Fin M, x k * (‖u k‖ ^ 2 / vecNormSq u)|
        ≤ ∑ k : Fin M, |x k * (‖u k‖ ^ 2 / vecNormSq u)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin M, |x k| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (vecNormSq_nonneg u))]
          have hfrac : ‖u k‖ ^ 2 / vecNormSq u ≤ 1 := by
            by_cases hu : vecNormSq u = 0
            · simp [hu]
            · have hk : ‖u k‖ ^ 2 ≤ vecNormSq u := by
                rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (mem_univ k)
              exact (div_le_one (lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu))).mpr hk
          exact mul_le_of_le_one_right (abs_nonneg _) hfrac
  calc (∑ k : Fin M, x k * (‖u k‖ ^ 2 / vecNormSq u)) ^ 2
      = |∑ k : Fin M, x k * (‖u k‖ ^ 2 / vecNormSq u)| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ k : Fin M, |x k|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2

private lemma dotProduct_momentA_mulVec_eq {M : ℕ} (lam : Fin M → ℝ) (x : Fin M → ℝ) :
    x ⬝ᵥ (momentA lam *ᵥ x) =
      2 * ∫ u : Fin M → ℂ, ∑ k : Fin M, x k ^ 2 * (‖u k‖ ^ 2 / vecNormSq u)
        ∂diagComplexGaussian lam := by
  have hint (k : Fin M) : Integrable (fun u : Fin M → ℂ ↦ ‖u k‖ ^ 2 / vecNormSq u)
      (diagComplexGaussian lam) := by
    refine Integrable.of_bound (by fun_prop : Measurable fun u : Fin M → ℂ ↦
      ‖u k‖ ^ 2 / vecNormSq u).aestronglyMeasurable 1 (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (vecNormSq_nonneg u))]
    by_cases hu : vecNormSq u = 0
    · simp [hu]
    · have hk : ‖u k‖ ^ 2 ≤ vecNormSq u := by
        rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (mem_univ k)
      exact (div_le_one (lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu))).mpr hk
  have hdiagA (k : Fin M) : (momentA lam *ᵥ x) k = momentA lam k k * x k := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k
      (fun m _ hmk ↦ by rw [momentA_apply_of_ne lam hmk.symm, zero_mul])
      (fun hk ↦ absurd (mem_univ k) hk)]
  have hAkk (k : Fin M) : momentA lam k k =
      2 * ∫ u : Fin M → ℂ, ‖u k‖ ^ 2 / vecNormSq u ∂diagComplexGaussian lam := by
    have hA : momentAComplex lam k k = (momentA lam k k : ℂ) := by
      rw [momentAComplex_eq_map_ofReal, Matrix.map_apply]
    rw [momentAComplex_def, Matrix.of_apply,
      show (fun u : Fin M → ℂ ↦ (star (u k) * u k) / (vecNormSq u : ℂ)) =
        fun u ↦ ((‖u k‖ ^ 2 / vecNormSq u : ℝ) : ℂ) from funext fun u ↦ by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_div],
      integral_complex_ofReal] at hA
    exact_mod_cast hA.symm
  rw [dotProduct, integral_finsetSum _ fun k _ ↦ (hint k).const_mul (x k ^ 2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hdiagA k, hAkk k, integral_const_mul]
  ring

private lemma dotProduct_momentB_mulVec_eq {M : ℕ} (lam : Fin M → ℝ) (x : Fin M → ℝ) :
    x ⬝ᵥ (momentB lam *ᵥ x) =
      ∫ u : Fin M → ℂ, (∑ k : Fin M, x k * (‖u k‖ ^ 2 / vecNormSq u)) ^ 2
        ∂diagComplexGaussian lam := by
  have hint_pair (k m : Fin M) :
      Integrable (fun u : Fin M → ℂ ↦
        (x k * x m) * ((‖u k‖ ^ 2 * ‖u m‖ ^ 2) / vecNormSq u ^ 2)) (diagComplexGaussian lam) := by
    refine Integrable.of_bound (by fun_prop : Measurable fun u : Fin M → ℂ ↦
      (x k * x m) * ((‖u k‖ ^ 2 * ‖u m‖ ^ 2) / vecNormSq u ^ 2)).aestronglyMeasurable
      (|x k * x m|) (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (sq_nonneg _))]
    have hfrac : (‖u k‖ ^ 2 * ‖u m‖ ^ 2) / vecNormSq u ^ 2 ≤ 1 := by
      by_cases hu : vecNormSq u = 0
      · simp [hu]
      · have hk : ‖u k‖ ^ 2 ≤ vecNormSq u := by
          rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (mem_univ k)
        have hm : ‖u m‖ ^ 2 ≤ vecNormSq u := by
          rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (mem_univ m)
        exact (div_le_one (sq_pos_of_pos (lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu)))).mpr
          (by rw [sq (vecNormSq u)]; exact mul_le_mul hk hm (sq_nonneg _) (vecNormSq_nonneg u))
    exact mul_le_of_le_one_right (abs_nonneg _) hfrac
  rw [show (fun u : Fin M → ℂ ↦ (∑ k : Fin M, x k * (‖u k‖ ^ 2 / vecNormSq u)) ^ 2) =
      fun u ↦ ∑ k : Fin M, ∑ m : Fin M,
        (x k * x m) * ((‖u k‖ ^ 2 * ‖u m‖ ^ 2) / vecNormSq u ^ 2) from funext fun u ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hint_pair k m]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum,
    integral_finsetSum _ fun m _ ↦ hint_pair k m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul, momentB_def, Matrix.of_apply]
  ring

private lemma quad_stability_scalar_bound {M : ℕ} (x X : Fin M → ℝ)
    (hx_norm : ∑ k : Fin M, x k ^ 2 = 1)
    (hX_nonneg : ∀ k, 0 ≤ X k) (hX_sum : ∑ k : Fin M, X k = 1)
    (μ : ℝ) (hμ1 : 1 ≤ μ) :
    1 - μ ≤ 1 - μ * (2 * ∑ k : Fin M, x k ^ 2 * X k) +
      μ ^ 2 * (∑ k : Fin M, x k * X k) ^ 2 := by
  let y : ℝ := ∑ k : Fin M, x k * X k
  let z : ℝ := ∑ k : Fin M, x k ^ 2 * X k
  change 1 - μ ≤ 1 - μ * (2 * z) + μ ^ 2 * y ^ 2
  by_cases hhalf : ∀ k : Fin M, X k ≤ 1 / 2
  · have hz_le : z ≤ 1 / 2 := by
      calc z = ∑ k : Fin M, x k ^ 2 * X k := rfl
        _ ≤ ∑ k : Fin M, x k ^ 2 * (1 / 2) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hhalf k) (sq_nonneg _)
        _ = (∑ k : Fin M, x k ^ 2) * (1 / 2) := (Finset.sum_mul _ _ _).symm
        _ = 1 / 2 := by rw [hx_norm, one_mul]
    have hy2 : 0 ≤ μ ^ 2 * y ^ 2 := by positivity
    nlinarith
  · push Not at hhalf
    obtain ⟨k₀, hk₀⟩ := hhalf
    let r : ℝ := ∑ k ∈ Finset.univ.erase k₀, x k ^ 2
    have hn_eq : (1 : ℝ) = x k₀ ^ 2 + r := by
      rw [← hx_norm]
      exact (Finset.add_sum_erase Finset.univ (fun k ↦ x k ^ 2) (Finset.mem_univ k₀)).symm
    have hr_nonneg : 0 ≤ r := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    let s : ℝ := |x k₀|
    let t : ℝ := Real.sqrt r
    have hs2 : s ^ 2 = x k₀ ^ 2 := sq_abs _
    have ht2 : t ^ 2 = r := Real.sq_sqrt hr_nonneg
    have hs_nonneg : 0 ≤ s := abs_nonneg _
    have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg r
    have hst_one : s ^ 2 + t ^ 2 = 1 := by linarith
    have h2st : 2 * s * t ≤ 1 := by nlinarith [sq_nonneg (s - t)]
    let p : ℝ := X k₀
    have hp0 : 0 ≤ p := hX_nonneg k₀
    have hrem_sum : ∑ k ∈ Finset.univ.erase k₀, X k = 1 - p := by
      have h := Finset.add_sum_erase Finset.univ X (Finset.mem_univ k₀)
      linarith
    have hp1 : p ≤ 1 := by
      have : 0 ≤ ∑ k ∈ Finset.univ.erase k₀, X k := Finset.sum_nonneg fun k _ ↦ hX_nonneg k
      linarith
    have hz_le : z ≤ (s ^ 2 - t ^ 2) * p + t ^ 2 := by
      have hz_split : z = x k₀ ^ 2 * p + ∑ k ∈ Finset.univ.erase k₀, x k ^ 2 * X k :=
        (Finset.add_sum_erase Finset.univ (fun k ↦ x k ^ 2 * X k) (Finset.mem_univ k₀)).symm
      have hrem_z : ∑ k ∈ Finset.univ.erase k₀, x k ^ 2 * X k ≤ r * (1 - p) := by
        calc ∑ k ∈ Finset.univ.erase k₀, x k ^ 2 * X k
            ≤ ∑ k ∈ Finset.univ.erase k₀, r * X k := by
              refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (hX_nonneg k)
              exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) hk
          _ = r * ∑ k ∈ Finset.univ.erase k₀, X k := (Finset.mul_sum _ _ _).symm
          _ = r * (1 - p) := by rw [hrem_sum]
      rw [hz_split, hs2, ht2]
      linarith
    by_cases hst : s < t
    · have h1 : (s ^ 2 - t ^ 2) * (p - 1 / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
      have hz_le' : z ≤ 1 / 2 := by linarith
      have hy2 : 0 ≤ μ ^ 2 * y ^ 2 := by positivity
      nlinarith
    · push Not at hst
      have hy_ge : (s + t) * p - t ≤ |y| := by
        have hy_split : y = x k₀ * p + ∑ k ∈ Finset.univ.erase k₀, x k * X k :=
          (Finset.add_sum_erase Finset.univ (fun k ↦ x k * X k) (Finset.mem_univ k₀)).symm
        have hcs : |∑ k ∈ Finset.univ.erase k₀, x k * X k| ≤ t * (1 - p) := by
          calc |∑ k ∈ Finset.univ.erase k₀, x k * X k|
              ≤ ∑ k ∈ Finset.univ.erase k₀, |x k| * X k := by
                simpa [abs_mul, abs_of_nonneg (hX_nonneg _)] using
                  abs_sum_le_sum_abs (fun k ↦ x k * X k) (Finset.univ.erase k₀)
            _ ≤ ∑ k ∈ Finset.univ.erase k₀, t * X k := by
                refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (hX_nonneg k)
                have hxk2 : |x k| ^ 2 ≤ t ^ 2 := by
                  rw [sq_abs, ht2]
                  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) hk
                nlinarith [abs_nonneg (x k)]
            _ = t * (1 - p) := by rw [← Finset.mul_sum, hrem_sum]
        have htri := abs_sub_abs_le_abs_sub (x k₀ * p) (-(∑ k ∈ Finset.univ.erase k₀, x k * X k))
        have h1 : |x k₀ * p| = s * p := by rw [abs_mul, abs_of_nonneg hp0]
        have hsub : x k₀ * p - -(∑ k ∈ Finset.univ.erase k₀, x k * X k) = y := by
          rw [sub_neg_eq_add, hy_split]
        rw [h1, abs_neg, hsub] at htri
        linarith
      have hy_abs_sq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      have hst_p : (s + t) * p ≤ |y| + t := by linarith
      have hz_bound : z ≤ (s - t) * |y| + s * t := by
        have hdiff_nn : 0 ≤ s - t := by linarith
        calc z ≤ (s - t) * ((s + t) * p) + t ^ 2 := by linarith
          _ ≤ (s - t) * (|y| + t) + t ^ 2 := by nlinarith
          _ = (s - t) * |y| + s * t := by ring
      have hsq : 0 ≤ (μ * |y| - (s - t)) ^ 2 := sq_nonneg _
      have hcross : 1 - μ ≤ 2 * (1 - μ) * s * t := by nlinarith
      rw [hy_abs_sq]
      nlinarith

/-- Table 1 (Row 4): Under the mean-square stability step-size condition
$0 < \mu < 1 / \lambda_{\max}(A^{-1/2} B A^{-1/2})$, every eigenvalue of $F = I - \mu A + \mu^2 B$
lies strictly inside $(-1, 1)$ (`2 ≤ M`, $\lambda_j > 0$). -/
theorem mean_square_stability_eigenvalues_lt_one {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ j, 0 < lam j) (μ : ℝ)
    (hstab : 0 < μ ∧ μ < 1 / maxRealEigenvalue (by omega : 1 ≤ M)
      (show (symmMomentAInvMulB lam).IsHermitian by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          (isSymm_symmMomentAInvMulB lam).eq]))
    (k : Fin M) :
    |(show (momentF lam μ).IsHermitian by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        (isSymm_momentF lam μ).eq]).eigenvalues k| < 1 := by
  have _ : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  let H : Matrix (Fin M) (Fin M) ℝ := symmMomentAInvMulB lam
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      (isSymm_symmMomentAInvMulB lam).eq]
  have hA_pos : ∀ j : Fin M, 0 < momentA lam j j := fun j ↦ momentA_diag_pos (by omega) hlam j
  let s : Fin M → ℝ := fun j ↦ (Real.sqrt (momentA lam j j))⁻¹
  have hmax_ge_half : (1 / 2 : ℝ) ≤ maxRealEigenvalue (by omega : 1 ≤ M) hH := by
    let w : Fin M → ℝ := fun j ↦ Real.sqrt (momentA lam j j)
    have hw_norm : star w ⬝ᵥ w = 2 := by
      simp only [star_trivial, dotProduct, w, Real.mul_self_sqrt (hA_pos _).le]
      have h1 : ∀ j : Fin M, momentA lam j j =
          2 * ∫ u : Fin M → ℂ, ‖u j‖ ^ 2 / vecNormSq u ∂diagComplexGaussian lam := by
        intro j
        have hA : momentAComplex lam j j = (momentA lam j j : ℂ) := by
          rw [momentAComplex_eq_map_ofReal, Matrix.map_apply]
        rw [momentAComplex_def, Matrix.of_apply,
          show (fun u : Fin M → ℂ ↦ (star (u j) * u j) / (vecNormSq u : ℂ)) =
            fun u ↦ ((‖u j‖ ^ 2 / vecNormSq u : ℝ) : ℂ) from funext fun u ↦ by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_div],
          integral_complex_ofReal] at hA
        exact_mod_cast hA.symm
      have hint (j : Fin M) : Integrable (fun u : Fin M → ℂ ↦ ‖u j‖ ^ 2 / vecNormSq u)
          (diagComplexGaussian lam) := by
        refine Integrable.of_bound (by fun_prop : Measurable fun u : Fin M → ℂ ↦
          ‖u j‖ ^ 2 / vecNormSq u).aestronglyMeasurable 1 (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (vecNormSq_nonneg u))]
        by_cases hu : vecNormSq u = 0
        · simp [hu]
        · have hk : ‖u j‖ ^ 2 ≤ vecNormSq u := by
            rw [vecNormSq_def]; exact single_le_sum (fun i _ ↦ sq_nonneg ‖u i‖) (mem_univ j)
          exact (div_le_one (lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu))).mpr hk
      simp_rw [h1, ← Finset.mul_sum, ← integral_finsetSum _ fun j _ ↦ hint j]
      have hae1 : ∀ᵐ u ∂diagComplexGaussian lam,
          ∑ j : Fin M, ‖u j‖ ^ 2 / vecNormSq u = 1 := by
        filter_upwards [ae_vecNormSq_pos_diagComplexGaussian (by omega : 1 ≤ M) hlam] with u hu
        rw [← Finset.sum_div, ← vecNormSq_def, div_self hu.ne']
      rw [integral_congr_ae hae1, integral_const]
      simp
    have hw_quad : star w ⬝ᵥ (H *ᵥ w) = 1 := by
      have hSw : Matrix.diagonal s *ᵥ w = fun _ ↦ 1 := by
        ext j
        simp [Matrix.mulVec_diagonal, s, w, (Real.sqrt_pos.mpr (hA_pos j)).ne']
      have hH_quad : star w ⬝ᵥ (H *ᵥ w) =
          (Matrix.diagonal s *ᵥ w) ⬝ᵥ (momentB lam *ᵥ (Matrix.diagonal s *ᵥ w)) := by
        simp only [H, symmMomentAInvMulB, s, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, star_trivial, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(isSymm_momentB lam).apply i j]
        ring
      rw [hH_quad, hSw, dotProduct_momentB_mulVec_eq]
      have hae1 : ∀ᵐ u ∂diagComplexGaussian lam,
          (∑ j : Fin M, (1 : ℝ) * (‖u j‖ ^ 2 / vecNormSq u)) ^ 2 = 1 := by
        filter_upwards [ae_vecNormSq_pos_diagComplexGaussian (by omega : 1 ≤ M) hlam] with u hu
        simp only [one_mul]
        rw [← Finset.sum_div, ← vecNormSq_def, div_self hu.ne', one_pow]
      rw [integral_congr_ae hae1, integral_const]
      simp
    have hle := star_dotProduct_mulVec_le_maxRealEigenvalue (by omega : 1 ≤ M) hH w
    rw [hw_quad, hw_norm] at hle
    linarith
  have hmax_pos : 0 < maxRealEigenvalue (by omega : 1 ≤ M) hH := by linarith
  have hμ2 : μ < 2 := by
    have hlt := hstab.2
    rw [lt_div_iff₀ hmax_pos] at hlt
    nlinarith [hstab.1]
  have hF : (momentF lam μ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_momentF lam μ).eq]
  let v := hF.eigenvectorBasis k
  have hv_norm : ∑ j : Fin M, v j ^ 2 = 1 := by
    have hn := hF.eigenvectorBasis.orthonormal.1 k
    rw [EuclideanSpace.norm_eq] at hn
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hn
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hv_ne : ∃ j : Fin M, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hv_norm
  have hv_quad : (v : Fin M → ℝ) ⬝ᵥ (momentF lam μ *ᵥ (v : Fin M → ℝ)) = hF.eigenvalues k := by
    rw [Matrix.IsHermitian.mulVec_eigenvectorBasis hF k, dotProduct_smul, smul_eq_mul]
    have hv1 : (v : Fin M → ℝ) ⬝ᵥ (v : Fin M → ℝ) = 1 := by
      simpa [dotProduct, sq] using hv_norm
    rw [hv1, mul_one]
  have hF_expand : (v : Fin M → ℝ) ⬝ᵥ (momentF lam μ *ᵥ (v : Fin M → ℝ)) =
      1 - μ * ((v : Fin M → ℝ) ⬝ᵥ (momentA lam *ᵥ (v : Fin M → ℝ))) +
        μ ^ 2 * ((v : Fin M → ℝ) ⬝ᵥ (momentB lam *ᵥ (v : Fin M → ℝ))) := by
    rw [momentF_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hv1 : (v : Fin M → ℝ) ⬝ᵥ (v : Fin M → ℝ) = 1 := by
      simpa [dotProduct, sq] using hv_norm
    rw [hv1]
  have hA_quad_pos : 0 < (v : Fin M → ℝ) ⬝ᵥ (momentA lam *ᵥ (v : Fin M → ℝ)) := by
    have hdiagA (j : Fin M) : (momentA lam *ᵥ (v : Fin M → ℝ)) j = momentA lam j j * v j := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j
        (fun m _ hmj ↦ by rw [momentA_apply_of_ne lam hmj.symm, zero_mul])
        (fun hj ↦ absurd (mem_univ j) hj)]
    simp_rw [dotProduct, hdiagA]
    obtain ⟨j₀, hj₀⟩ := hv_ne
    refine Finset.sum_pos' (fun j _ ↦ by
      have h0 : 0 ≤ momentA lam j j * v j ^ 2 := mul_nonneg (hA_pos j).le (sq_nonneg _)
      linarith [show v j * (momentA lam j j * v j) = momentA lam j j * v j ^ 2 by ring]) ?_
    refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
    have h0 : 0 < momentA lam j₀ j₀ * v j₀ ^ 2 := mul_pos (hA_pos j₀) (sq_pos_of_ne_zero hj₀)
    linarith [show v j₀ * (momentA lam j₀ j₀ * v j₀) = momentA lam j₀ j₀ * v j₀ ^ 2 by ring]
  have hB_lt_A : μ * ((v : Fin M → ℝ) ⬝ᵥ (momentB lam *ᵥ (v : Fin M → ℝ))) <
      (v : Fin M → ℝ) ⬝ᵥ (momentA lam *ᵥ (v : Fin M → ℝ)) := by
    let y : Fin M → ℝ := fun j ↦ Real.sqrt (momentA lam j j) * v j
    have hy_norm : star y ⬝ᵥ y = (v : Fin M → ℝ) ⬝ᵥ (momentA lam *ᵥ (v : Fin M → ℝ)) := by
      have hdiagA (j : Fin M) : (momentA lam *ᵥ (v : Fin M → ℝ)) j = momentA lam j j * v j := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j
          (fun m _ hmj ↦ by rw [momentA_apply_of_ne lam hmj.symm, zero_mul])
          (fun hj ↦ absurd (mem_univ j) hj)]
      simp only [star_trivial, dotProduct, y, hdiagA]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq : Real.sqrt (momentA lam j j) * Real.sqrt (momentA lam j j) = momentA lam j j :=
        Real.mul_self_sqrt (hA_pos j).le
      calc Real.sqrt (momentA lam j j) * v j * (Real.sqrt (momentA lam j j) * v j)
          = (Real.sqrt (momentA lam j j) * Real.sqrt (momentA lam j j)) * (v j * v j) := by ring
        _ = v j * (momentA lam j j * v j) := by rw [hsq]; ring
    have hy_quad : star y ⬝ᵥ (H *ᵥ y) =
        (v : Fin M → ℝ) ⬝ᵥ (momentB lam *ᵥ (v : Fin M → ℝ)) := by
      have hSy : Matrix.diagonal s *ᵥ y = (v : Fin M → ℝ) := by
        ext j
        simp [Matrix.mulVec_diagonal, s, y, (Real.sqrt_pos.mpr (hA_pos j)).ne']
      have hH_quad : star y ⬝ᵥ (H *ᵥ y) =
          (Matrix.diagonal s *ᵥ y) ⬝ᵥ (momentB lam *ᵥ (Matrix.diagonal s *ᵥ y)) := by
        simp only [H, symmMomentAInvMulB, s, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, star_trivial, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(isSymm_momentB lam).apply i j]
        ring
      rw [hH_quad, hSy]
    have hle := star_dotProduct_mulVec_le_maxRealEigenvalue (by omega : 1 ≤ M) hH y
    rw [hy_quad, hy_norm] at hle
    have hlt := hstab.2
    rw [lt_div_iff₀ hmax_pos] at hlt
    calc μ * ((v : Fin M → ℝ) ⬝ᵥ (momentB lam *ᵥ (v : Fin M → ℝ)))
        ≤ μ * (maxRealEigenvalue (by omega : 1 ≤ M) hH *
            ((v : Fin M → ℝ) ⬝ᵥ (momentA lam *ᵥ (v : Fin M → ℝ)))) :=
          mul_le_mul_of_nonneg_left hle hstab.1.le
      _ = (μ * maxRealEigenvalue (by omega : 1 ≤ M) hH) *
            ((v : Fin M → ℝ) ⬝ᵥ (momentA lam *ᵥ (v : Fin M → ℝ))) := by ring
      _ < 1 * ((v : Fin M → ℝ) ⬝ᵥ (momentA lam *ᵥ (v : Fin M → ℝ))) :=
          mul_lt_mul_of_pos_right hlt hA_quad_pos
      _ = (v : Fin M → ℝ) ⬝ᵥ (momentA lam *ᵥ (v : Fin M → ℝ)) := one_mul _
  have hgt_neg_one : -1 < hF.eigenvalues k := by
    rw [← hv_quad, hF_expand, dotProduct_momentA_mulVec_eq, dotProduct_momentB_mulVec_eq]
    have hint1 : Integrable (fun u : Fin M → ℂ ↦
        ∑ j : Fin M, v j ^ 2 * (‖u j‖ ^ 2 / vecNormSq u)) (diagComplexGaussian lam) := by
      refine integrable_finsetSum _ fun j _ ↦ ?_
      refine (Integrable.of_bound (by fun_prop : Measurable fun u : Fin M → ℂ ↦
        ‖u j‖ ^ 2 / vecNormSq u).aestronglyMeasurable 1 (ae_of_all _ fun u ↦ ?_)).const_mul _
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (vecNormSq_nonneg u))]
      by_cases hu : vecNormSq u = 0
      · simp [hu]
      · have hk : ‖u j‖ ^ 2 ≤ vecNormSq u := by
          rw [vecNormSq_def]; exact single_le_sum (fun i _ ↦ sq_nonneg ‖u i‖) (mem_univ j)
        exact (div_le_one (lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu))).mpr hk
    have hint2 := integrable_momentB_quad lam v
    have hint_rhs : Integrable (fun u : Fin M → ℂ ↦
        1 - μ * (2 * ∑ j : Fin M, v j ^ 2 * (‖u j‖ ^ 2 / vecNormSq u)) +
          μ ^ 2 * (∑ j : Fin M, v j * (‖u j‖ ^ 2 / vecNormSq u)) ^ 2)
        (diagComplexGaussian lam) :=
      ((integrable_const (1 : ℝ)).sub ((hint1.const_mul 2).const_mul μ)).add
        (hint2.const_mul (μ ^ 2))
    have hint1' : Integrable (fun u : Fin M → ℂ ↦
        1 - μ * (2 * ∑ j : Fin M, v j ^ 2 * (‖u j‖ ^ 2 / vecNormSq u)))
        (diagComplexGaussian lam) :=
      (integrable_const (1 : ℝ)).sub ((hint1.const_mul 2).const_mul μ)
    have hint_rhs_eq : (∫ u : Fin M → ℂ,
        (1 - μ * (2 * ∑ j : Fin M, v j ^ 2 * (‖u j‖ ^ 2 / vecNormSq u)) +
          μ ^ 2 * (∑ j : Fin M, v j * (‖u j‖ ^ 2 / vecNormSq u)) ^ 2)
        ∂diagComplexGaussian lam) =
        1 - μ * (2 * ∫ u : Fin M → ℂ, ∑ j : Fin M, v j ^ 2 * (‖u j‖ ^ 2 / vecNormSq u)
          ∂diagComplexGaussian lam) +
        μ ^ 2 * ∫ u : Fin M → ℂ, (∑ j : Fin M, v j * (‖u j‖ ^ 2 / vecNormSq u)) ^ 2
          ∂diagComplexGaussian lam := by
      rw [integral_add hint1' (hint2.const_mul (μ ^ 2)),
        integral_sub (integrable_const (1 : ℝ)) ((hint1.const_mul 2).const_mul μ),
        integral_const, integral_const_mul, integral_const_mul, integral_const_mul]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    by_cases hμ1 : μ < 1
    · have hae_le : ∀ᵐ u ∂diagComplexGaussian lam,
          1 - 2 * μ ≤ 1 - μ * (2 * ∑ j : Fin M, v j ^ 2 * (‖u j‖ ^ 2 / vecNormSq u)) +
            μ ^ 2 * (∑ j : Fin M, v j * (‖u j‖ ^ 2 / vecNormSq u)) ^ 2 := by
        filter_upwards [ae_vecNormSq_pos_diagComplexGaussian (by omega : 1 ≤ M) hlam] with u hu
        have hz1 : ∑ j : Fin M, v j ^ 2 * (‖u j‖ ^ 2 / vecNormSq u) ≤ 1 := by
          calc ∑ j : Fin M, v j ^ 2 * (‖u j‖ ^ 2 / vecNormSq u)
              ≤ ∑ j : Fin M, v j ^ 2 * 1 := by
                refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                have hk : ‖u j‖ ^ 2 ≤ vecNormSq u := by
                  rw [vecNormSq_def]
                  exact single_le_sum (fun i _ ↦ sq_nonneg ‖u i‖) (mem_univ j)
                exact (div_le_one hu).mpr hk
            _ = 1 := by simpa using hv_norm
        have hy2 : 0 ≤ μ ^ 2 * (∑ j : Fin M, v j * (‖u j‖ ^ 2 / vecNormSq u)) ^ 2 := by positivity
        nlinarith [hstab.1]
      have hint_mono := integral_mono_ae (integrable_const (1 - 2 * μ)) hint_rhs hae_le
      rw [integral_const, hint_rhs_eq] at hint_mono
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hint_mono
      linarith [hμ1]
    · have hae_le : ∀ᵐ u ∂diagComplexGaussian lam,
          1 - μ ≤ 1 - μ * (2 * ∑ j : Fin M, v j ^ 2 * (‖u j‖ ^ 2 / vecNormSq u)) +
            μ ^ 2 * (∑ j : Fin M, v j * (‖u j‖ ^ 2 / vecNormSq u)) ^ 2 := by
        filter_upwards [ae_vecNormSq_pos_diagComplexGaussian (by omega : 1 ≤ M) hlam] with u hu
        refine quad_stability_scalar_bound v (fun j ↦ ‖u j‖ ^ 2 / vecNormSq u) hv_norm
          (fun j ↦ div_nonneg (sq_nonneg _) (vecNormSq_nonneg u)) ?_ μ (by linarith)
        rw [← Finset.sum_div, ← vecNormSq_def, div_self hu.ne']
      have hint_mono := integral_mono_ae (integrable_const (1 - μ)) hint_rhs hae_le
      rw [integral_const, hint_rhs_eq] at hint_mono
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hint_mono
      linarith [hμ2]
  rw [abs_lt]
  refine ⟨hgt_neg_one, ?_⟩
  rw [← hv_quad, hF_expand]
  nlinarith [hstab.1, hB_lt_A]

/-! ### 2. Asymptotic Tracking and Steady-State EMSE / MSD (Eq. (8) and Table 1, Rows 5–7) -/

private lemma tendsto_finset_sum_seq {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma indepFun_zero_right {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] [Zero β] {P : Measure Ω} [IsProbabilityMeasure P] (f : Ω → α) :
    IndepFun f (fun _ : Ω ↦ (0 : β)) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  by_cases h0 : (0 : β) ∈ t
  · simp [Set.preimage_const_of_mem h0]
  · simp [Set.preimage_const_of_notMem h0]

private lemma isUnit_one_sub_momentF {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ j, 0 < lam j) (μ : ℝ)
    (hstab : 0 < μ ∧ μ < 1 / maxRealEigenvalue (by omega : 1 ≤ M)
      (show (symmMomentAInvMulB lam).IsHermitian by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          (isSymm_symmMomentAInvMulB lam).eq])) :
    IsUnit (1 - momentF lam μ) := by
  have _ : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hF : (momentF lam μ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_momentF lam μ).eq]
  have hpos : (1 - momentF lam μ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hF.eq],
      fun x hx ↦ ?_⟩
    have hsub : star x ⬝ᵥ ((1 - momentF lam μ) *ᵥ x) =
        star x ⬝ᵥ x - star x ⬝ᵥ (momentF lam μ *ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    let b := hF.eigenvectorBasis
    let v : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 x
    have hinner : star x ⬝ᵥ (momentF lam μ *ᵥ x) =
        inner ℝ v ((momentF lam μ).toEuclideanLin v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [v, dotProduct, mul_comm]
    have hnorm : star x ⬝ᵥ x = ∑ i : Fin M, (b.repr v i) ^ 2 := by
      have h1 : star x ⬝ᵥ x = inner ℝ v v := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [v, dotProduct]
      rw [h1, ← b.repr.inner_map_map v v, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, sq]
    have hquad : inner ℝ v ((momentF lam μ).toEuclideanLin v) =
        ∑ i : Fin M, hF.eigenvalues i * (b.repr v i) ^ 2 := by
      have hrepr : v = ∑ i : Fin M, b.repr v i • b i := (b.sum_repr v).symm
      have hlin : (momentF lam μ).toEuclideanLin v =
          ∑ i : Fin M, (b.repr v i * hF.eigenvalues i) • b i := by
        conv_lhs => rw [hrepr, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hbi : (momentF lam μ).toEuclideanLin (b i) = hF.eigenvalues i • b i := by
          ext j
          simpa using congrFun (Matrix.IsHermitian.mulVec_eigenvectorBasis hF i) j
        rw [map_smul, hbi, smul_smul]
      rw [hlin, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm, b.repr_apply_apply v i]
      ring
    rw [hsub, hinner, hquad, hnorm]
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hx
      ext j
      exact congrFun (congrArg WithLp.ofLp hv0) j
    have hcoeff_ne : ∃ i : Fin M, b.repr v i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv_ne
      rw [← b.repr.symm_apply_apply v]
      have hzero : b.repr v = 0 := by ext i; exact hall i
      rw [hzero, map_zero]
    obtain ⟨i₀, hi₀⟩ := hcoeff_ne
    have hlt : ∑ i : Fin M, hF.eigenvalues i * (b.repr v i) ^ 2 <
        ∑ i : Fin M, (b.repr v i) ^ 2 := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · have heig := (abs_lt.mp (mean_square_stability_eigenvalues_lt_one hM hlam μ hstab i)).2
        nlinarith [sq_nonneg (b.repr v i)]
      · have heig := (abs_lt.mp (mean_square_stability_eigenvalues_lt_one hM hlam μ hstab i₀)).2
        have hsq : 0 < (b.repr v i₀) ^ 2 := sq_pos_of_ne_zero hi₀
        nlinarith
    linarith
  exact hpos.isUnit

private lemma tendsto_momentF_pow_zero {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ j, 0 < lam j) (μ : ℝ)
    (hstab : 0 < μ ∧ μ < 1 / maxRealEigenvalue (by omega : 1 ≤ M)
      (show (symmMomentAInvMulB lam).IsHermitian by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          (isSymm_symmMomentAInvMulB lam).eq])) (a b : Fin M) :
    Tendsto (fun i : ℕ ↦ (momentF lam μ ^ i) a b) atTop (nhds 0) := by
  have _ : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hF : (momentF lam μ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_momentF lam μ).eq]
  let U : Matrix (Fin M) (Fin M) ℝ := (hF.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
  have hU : U ∈ Matrix.unitaryGroup (Fin M) ℝ := hF.eigenvectorUnitary.2
  have hdiag : momentF lam μ = U * Matrix.diagonal hF.eigenvalues * star U := by
    have hspec := hF.conjStarAlgAut_star_eigenvectorUnitary
    have h1 : U * (star U * momentF lam μ * U) * star U =
        U * Matrix.diagonal hF.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using
        congrArg (fun M' ↦ U * M' * star U) hspec
    have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    calc momentF lam μ = 1 * momentF lam μ * 1 := by simp
      _ = (U * star U) * momentF lam μ * (U * star U) := by rw [hUU]
      _ = U * (star U * momentF lam μ * U) * star U := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hF.eigenvalues * star U := h1
  have hpow (i : ℕ) : momentF lam μ ^ i =
      U * Matrix.diagonal (fun k ↦ hF.eigenvalues k ^ i) * star U := by
    induction i with
    | zero =>
        simp [Matrix.mem_unitaryGroup_iff.mp hU]
    | succ i ih =>
        have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
        calc momentF lam μ ^ (i + 1)
            = momentF lam μ ^ i * momentF lam μ := pow_succ _ i
          _ = (U * Matrix.diagonal (fun k ↦ hF.eigenvalues k ^ i) * star U) *
                momentF lam μ := by rw [ih]
          _ = (U * Matrix.diagonal (fun k ↦ hF.eigenvalues k ^ i) * star U) *
                (U * Matrix.diagonal hF.eigenvalues * star U) := by nth_rw 2 [hdiag]
          _ = U * (Matrix.diagonal (fun k ↦ hF.eigenvalues k ^ i) *
                ((star U * U) * Matrix.diagonal hF.eigenvalues)) * star U := by
                simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun k ↦ hF.eigenvalues k ^ (i + 1)) * star U := by
                rw [hUU, one_mul, Matrix.diagonal_mul_diagonal]
                simp [pow_succ]
  simp_rw [hpow]
  have hlim_k (k : Fin M) : Tendsto (fun i : ℕ ↦ hF.eigenvalues k ^ i) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [Real.norm_eq_abs]
      exact mean_square_stability_eigenvalues_lt_one hM hlam μ hstab k)
  have hzero : (U * Matrix.diagonal (fun _ : Fin M ↦ (0 : ℝ)) * star U) a b = 0 := by simp
  rw [← hzero]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine tendsto_finset_sum_seq Finset.univ _ _ fun c _ ↦ ?_
  simpa using ((hlim_k c).const_mul (U a c)).mul_const (star U c b)

private lemma tendsto_geom_sum_momentF {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ j, 0 < lam j) (μ : ℝ)
    (hstab : 0 < μ ∧ μ < 1 / maxRealEigenvalue (by omega : 1 ≤ M)
      (show (symmMomentAInvMulB lam).IsHermitian by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          (isSymm_symmMomentAInvMulB lam).eq])) (a b : Fin M) :
    Tendsto (fun i : ℕ ↦ (∑ j ∈ Finset.range i, momentF lam μ ^ j) a b) atTop
      (nhds ((1 - momentF lam μ)⁻¹ a b)) := by
  have hunit := isUnit_one_sub_momentF hM hlam μ hstab
  have hgeom (i : ℕ) : ∑ j ∈ Finset.range i, momentF lam μ ^ j =
      (1 - momentF lam μ ^ i) * (1 - momentF lam μ)⁻¹ := by
    have hmul : (∑ j ∈ Finset.range i, momentF lam μ ^ j) * (1 - momentF lam μ) =
        1 - momentF lam μ ^ i := by
      rw [mul_sub, mul_one, Finset.sum_mul]
      have htele := Finset.sum_range_sub' (fun j ↦ momentF lam μ ^ j) i
      simp_rw [pow_succ] at htele
      simpa [pow_zero] using htele
    calc ∑ j ∈ Finset.range i, momentF lam μ ^ j
        = ((∑ j ∈ Finset.range i, momentF lam μ ^ j) * (1 - momentF lam μ)) *
            (1 - momentF lam μ)⁻¹ := by
          rw [mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
            mul_one]
      _ = (1 - momentF lam μ ^ i) * (1 - momentF lam μ)⁻¹ := by rw [hmul]
  simp_rw [hgeom, Matrix.mul_apply, Matrix.sub_apply]
  have hone : (∑ c : Fin M, (1 : Matrix (Fin M) (Fin M) ℝ) a c * (1 - momentF lam μ)⁻¹ c b) =
      (1 - momentF lam μ)⁻¹ a b := by
    rw [← Matrix.mul_apply, Matrix.one_mul]
  rw [← hone]
  refine tendsto_finset_sum_seq Finset.univ _ _ fun c _ ↦ ?_
  have h0 := tendsto_momentF_pow_zero hM hlam μ hstab a c
  simpa using (tendsto_const_nhds.sub h0).mul_const ((1 - momentF lam μ)⁻¹ c b)

/-- Eq. (8) and Table 1 (Row 7): Asymptotic tracking EMSE limit
$\zeta_{\mathrm{track}} =
\mu^2 \sigma_v^2 \mathbb{E}[\|u_0\|_{(I-F)^{-1}\lambda}^2 / (\|u_0\|^2)^2] +
\mathbb{E}[\|q_0\|_{F(I-F)^{-1}\lambda}^2]$
under mean-square stability and stationary tracking increments. -/
theorem tendsto_tracking_emse {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ σv : ℝ)
    (hstab : 0 < μ ∧ μ < 1 / maxRealEigenvalue (by omega : 1 ≤ M)
      (show (symmMomentAInvMulB lam).IsHermitian by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          (isSymm_symmMomentAInvMulB lam).eq]))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u q : ℕ → Ω → Fin M → ℂ} {v : ℕ → Ω → ℂ} {wInit : Ω → Fin M → ℂ}
    (hwInit : MemLp wInit 2 P)
    (hu : ∀ i, HasLaw (u i) (diagComplexGaussian lam) P)
    (hv : ∀ i, MemLp (v i) 2 P)
    (hv_mean : ∀ i, ∫ ω, v i ω ∂P = 0)
    (hv_var : ∀ i, ∫ ω, ‖v i ω‖ ^ 2 ∂P = σv ^ 2)
    (hq : ∀ i, MemLp (q i) 2 P)
    (hq_mean : ∀ i k, ∫ ω, q i ω k ∂P = 0)
    (hq_stat : ∀ i (τ : Fin M → ℝ),
      ∫ ω, diagQuadForm τ (q i ω) ∂P = ∫ ω, diagQuadForm τ (q 0 ω) ∂P)
    (hu_indep : ∀ i, IndepFun (u i) (fun ω ↦
      (nlmsWeightError μ u wInit q v i ω, v i ω, q i ω)) P)
    (hv_indep : ∀ i, IndepFun (v i) (fun ω ↦
      (nlmsWeightError μ u wInit q v i ω, q i ω)) P)
    (hwtq_indep : ∀ i, IndepFun (nlmsWeightError μ u wInit q v i) (q i) P) :
    Tendsto (fun i : ℕ ↦ ∫ ω, diagQuadForm lam (nlmsWeightError μ u wInit q v i ω) ∂P) atTop
      (nhds (μ ^ 2 * σv ^ 2 *
          (∫ u₀, diagQuadForm ((1 - momentF lam μ)⁻¹ *ᵥ lam) u₀ / (vecNormSq u₀) ^ 2
            ∂diagComplexGaussian lam) +
        ∫ ω, diagQuadForm ((momentF lam μ * (1 - momentF lam μ)⁻¹) *ᵥ lam) (q 0 ω) ∂P)) := by
  have htr := fun i ↦ (weighted_variance_transient hM hlam μ σv hwInit hu hv hv_mean hv_var
    hq hq_mean hu_indep hv_indep hwtq_indep i).2 lam
  simp_rw [htr]
  have hinit_lim : Tendsto (fun i : ℕ ↦
      ∫ ω, diagQuadForm ((momentF lam μ ^ i) *ᵥ lam) (wInit ω) ∂P) atTop (nhds 0) := by
    have hrew (i : ℕ) : ∫ ω, diagQuadForm ((momentF lam μ ^ i) *ᵥ lam) (wInit ω) ∂P =
        ∑ k : Fin M, ((momentF lam μ ^ i) *ᵥ lam) k * ∫ ω, ‖wInit ω k‖ ^ 2 ∂P := by
      simp_rw [diagQuadForm_def]
      rw [integral_finsetSum _ fun k _ ↦ by
        have hi := (memLp_two_pi_iff.mp hwInit k).integrable_norm_rpow two_ne_zero (by norm_num)
        simpa using hi.const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    simp_rw [hrew]
    have h0 : ∑ k : Fin M, (0 : ℝ) * ∫ ω, ‖wInit ω k‖ ^ 2 ∂P = 0 := by simp
    rw [← h0]
    refine tendsto_finset_sum_seq Finset.univ _ _ fun k _ ↦ Tendsto.mul_const _ ?_
    simp only [Matrix.mulVec, dotProduct]
    have h0' : ∑ j : Fin M, (0 : ℝ) * lam j = 0 := by simp
    rw [← h0']
    refine tendsto_finset_sum_seq Finset.univ _ _ fun j _ ↦ ?_
    exact (tendsto_momentF_pow_zero hM hlam μ hstab k j).mul_const (lam j)
  have hnoise_lim : Tendsto (fun i : ℕ ↦
      μ ^ 2 * σv ^ 2 *
        (∫ u₀, diagQuadForm ((∑ j ∈ Finset.range i, momentF lam μ ^ j) *ᵥ lam) u₀ /
            (vecNormSq u₀) ^ 2 ∂diagComplexGaussian lam)) atTop
      (nhds (μ ^ 2 * σv ^ 2 *
        (∫ u₀, diagQuadForm ((1 - momentF lam μ)⁻¹ *ᵥ lam) u₀ / (vecNormSq u₀) ^ 2
          ∂diagComplexGaussian lam))) := by
    refine Tendsto.const_mul _ ?_
    simp_rw [integral_diagQuadForm_div_vecNormSq_sq_eq_sum hM hlam]
    refine tendsto_finset_sum_seq Finset.univ _ _ fun k _ ↦ Tendsto.const_mul _ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine tendsto_finset_sum_seq Finset.univ _ _ fun j _ ↦ ?_
    exact (tendsto_geom_sum_momentF hM hlam μ hstab k j).mul_const (lam j)
  have hq_lim : Tendsto (fun i : ℕ ↦
      ∑ j ∈ Finset.range i,
        ∫ ω, diagQuadForm ((momentF lam μ ^ (j + 1)) *ᵥ lam) (q (i - 1 - j) ω) ∂P) atTop
      (nhds (∫ ω, diagQuadForm ((momentF lam μ * (1 - momentF lam μ)⁻¹) *ᵥ lam) (q 0 ω) ∂P)) := by
    have hrew (i : ℕ) :
        (∑ j ∈ Finset.range i,
          ∫ ω, diagQuadForm ((momentF lam μ ^ (j + 1)) *ᵥ lam) (q (i - 1 - j) ω) ∂P) =
        ∑ k : Fin M,
          ((momentF lam μ * (∑ j ∈ Finset.range i, momentF lam μ ^ j)) *ᵥ lam) k *
            ∫ ω, ‖q 0 ω k‖ ^ 2 ∂P := by
      simp_rw [hq_stat, diagQuadForm_def]
      have hterm (j : ℕ) : ∫ ω, ∑ k : Fin M,
          ((momentF lam μ ^ (j + 1)) *ᵥ lam) k * ‖q 0 ω k‖ ^ 2 ∂P =
          ∑ k : Fin M, ((momentF lam μ ^ (j + 1)) *ᵥ lam) k * ∫ ω, ‖q 0 ω k‖ ^ 2 ∂P := by
        rw [integral_finsetSum _ fun k _ ↦ by
          have hi := (memLp_two_pi_iff.mp (hq 0) k).integrable_norm_rpow two_ne_zero (by norm_num)
          simpa using hi.const_mul _]
        exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      simp only [pow_succ', Matrix.mulVec, Matrix.mul_apply, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    have htarget :
        ∫ ω, diagQuadForm ((momentF lam μ * (1 - momentF lam μ)⁻¹) *ᵥ lam) (q 0 ω) ∂P =
        ∑ k : Fin M, ((momentF lam μ * (1 - momentF lam μ)⁻¹) *ᵥ lam) k *
          ∫ ω, ‖q 0 ω k‖ ^ 2 ∂P := by
      simp_rw [diagQuadForm_def]
      rw [integral_finsetSum _ fun k _ ↦ by
        have hi := (memLp_two_pi_iff.mp (hq 0) k).integrable_norm_rpow two_ne_zero (by norm_num)
        simpa using hi.const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    simp_rw [hrew, htarget]
    refine tendsto_finset_sum_seq Finset.univ _ _ fun k _ ↦ Tendsto.mul_const _ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine tendsto_finset_sum_seq Finset.univ _ _ fun l _ ↦ Tendsto.mul_const _ ?_
    simp only [Matrix.mul_apply]
    refine tendsto_finset_sum_seq Finset.univ _ _ fun m _ ↦ Tendsto.const_mul _ ?_
    exact tendsto_geom_sum_momentF hM hlam μ hstab m l
  simpa using (hinit_lim.add hnoise_lim).add hq_lim

/-- Trace form of Eq. (8):
$\zeta_{\mathrm{track}} = \mu^2 \sigma_v^2 \mathrm{Tr}(C G) +
\mathrm{Re}\,\mathrm{Tr}(R_{\bar{q}} G_{\bar{q}})$
when $q_i \sim \mathcal{CN}(0, R_{\bar{q}})$ with $R_{\bar{q}} \succeq 0$. -/
theorem tendsto_tracking_emse_trace {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ σv : ℝ) {RqBar : Matrix (Fin M) (Fin M) ℂ}
    (hRq : RqBar.PosSemidef)
    (hstab : 0 < μ ∧ μ < 1 / maxRealEigenvalue (by omega : 1 ≤ M)
      (show (symmMomentAInvMulB lam).IsHermitian by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          (isSymm_symmMomentAInvMulB lam).eq]))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u q : ℕ → Ω → Fin M → ℂ} {v : ℕ → Ω → ℂ} {wInit : Ω → Fin M → ℂ}
    (hwInit : MemLp wInit 2 P)
    (hu : ∀ i, HasLaw (u i) (diagComplexGaussian lam) P)
    (hv : ∀ i, MemLp (v i) 2 P)
    (hv_mean : ∀ i, ∫ ω, v i ω ∂P = 0)
    (hv_var : ∀ i, ∫ ω, ‖v i ω‖ ^ 2 ∂P = σv ^ 2)
    (hq_law : ∀ i, HasLaw (q i) (TauCeti.Probability.properComplexGaussianMeasure 0 RqBar) P)
    (hu_indep : ∀ i, IndepFun (u i) (fun ω ↦
      (nlmsWeightError μ u wInit q v i ω, v i ω, q i ω)) P)
    (hv_indep : ∀ i, IndepFun (v i) (fun ω ↦
      (nlmsWeightError μ u wInit q v i ω, q i ω)) P)
    (hwtq_indep : ∀ i, IndepFun (nlmsWeightError μ u wInit q v i) (q i) P) :
    let G : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal ((1 - momentF lam μ)⁻¹ *ᵥ lam)
    let Gq : Matrix (Fin M) (Fin M) ℂ :=
      complexDiag ((momentF lam μ * (1 - momentF lam μ)⁻¹) *ᵥ lam)
    Tendsto (fun i : ℕ ↦ ∫ ω, diagQuadForm lam (nlmsWeightError μ u wInit q v i ω) ∂P) atTop
      (nhds (μ ^ 2 * σv ^ 2 * (momentC lam * G).trace + (RqBar * Gq).trace.re)) := by
  intro G Gq
  have h := tendsto_tracking_emse hM hlam μ σv hstab hwInit hu hv hv_mean hv_var
    (fun i ↦ memLp_two_of_hasLaw_properComplexGaussianMeasure (hq_law i))
    (fun i k ↦ integral_eval_eq_zero_of_hasLaw_properComplexGaussianMeasure (hq_law i) k)
    (fun i τ ↦ by
      rw [integral_diagQuadForm_of_hasLaw_properComplexGaussianMeasure (hq_law i) hRq τ,
        integral_diagQuadForm_of_hasLaw_properComplexGaussianMeasure (hq_law 0) hRq τ])
    hu_indep hv_indep hwtq_indep
  rw [integral_diagQuadForm_div_vecNormSq_sq_eq_trace hM hlam,
    integral_diagQuadForm_of_hasLaw_properComplexGaussianMeasure (hq_law 0) hRq] at h
  exact h

/-- Table 1 (Row 5): Asymptotic steady-state EMSE limit ($q_i = 0$). -/
theorem tendsto_steadyState_emse {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ σv : ℝ)
    (hstab : 0 < μ ∧ μ < 1 / maxRealEigenvalue (by omega : 1 ≤ M)
      (show (symmMomentAInvMulB lam).IsHermitian by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          (isSymm_symmMomentAInvMulB lam).eq]))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → Fin M → ℂ} {v : ℕ → Ω → ℂ} {wInit : Ω → Fin M → ℂ}
    (hwInit : MemLp wInit 2 P)
    (hu : ∀ i, HasLaw (u i) (diagComplexGaussian lam) P)
    (hv : ∀ i, MemLp (v i) 2 P)
    (hv_mean : ∀ i, ∫ ω, v i ω ∂P = 0)
    (hv_var : ∀ i, ∫ ω, ‖v i ω‖ ^ 2 ∂P = σv ^ 2)
    (hu_indep : ∀ i, IndepFun (u i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, v i ω, (0 : Fin M → ℂ))) P)
    (hv_indep : ∀ i, IndepFun (v i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, (0 : Fin M → ℂ))) P) :
    Tendsto (fun i : ℕ ↦ ∫ ω, diagQuadForm lam (nlmsWeightError μ u wInit 0 v i ω) ∂P) atTop
      (nhds (μ ^ 2 * σv ^ 2 *
        (∫ u₀, diagQuadForm ((1 - momentF lam μ)⁻¹ *ᵥ lam) u₀ / (vecNormSq u₀) ^ 2
          ∂diagComplexGaussian lam))) := by
  have h := tendsto_tracking_emse hM hlam μ σv hstab hwInit hu hv hv_mean hv_var
    (fun _ ↦ MemLp.zero) (fun _ _ ↦ integral_zero _ _) (fun _ _ ↦ rfl)
    hu_indep hv_indep (fun _ ↦ indepFun_zero_right _)
  exact h.trans (by simp)

/-- Trace form of the steady-state EMSE limit (Table 1, Row 5 + Footnote 3). -/
theorem tendsto_steadyState_emse_trace {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ σv : ℝ)
    (hstab : 0 < μ ∧ μ < 1 / maxRealEigenvalue (by omega : 1 ≤ M)
      (show (symmMomentAInvMulB lam).IsHermitian by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          (isSymm_symmMomentAInvMulB lam).eq]))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → Fin M → ℂ} {v : ℕ → Ω → ℂ} {wInit : Ω → Fin M → ℂ}
    (hwInit : MemLp wInit 2 P)
    (hu : ∀ i, HasLaw (u i) (diagComplexGaussian lam) P)
    (hv : ∀ i, MemLp (v i) 2 P)
    (hv_mean : ∀ i, ∫ ω, v i ω ∂P = 0)
    (hv_var : ∀ i, ∫ ω, ‖v i ω‖ ^ 2 ∂P = σv ^ 2)
    (hu_indep : ∀ i, IndepFun (u i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, v i ω, (0 : Fin M → ℂ))) P)
    (hv_indep : ∀ i, IndepFun (v i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, (0 : Fin M → ℂ))) P) :
    Tendsto (fun i : ℕ ↦ ∫ ω, diagQuadForm lam (nlmsWeightError μ u wInit 0 v i ω) ∂P) atTop
      (nhds (μ ^ 2 * σv ^ 2 *
        (momentC lam * Matrix.diagonal ((1 - momentF lam μ)⁻¹ *ᵥ lam)).trace)) := by
  rw [← integral_diagQuadForm_div_vecNormSq_sq_eq_trace hM hlam]
  exact tendsto_steadyState_emse hM hlam μ σv hstab hwInit hu hv hv_mean hv_var hu_indep hv_indep

/-- Table 1 (Row 6): Asymptotic steady-state MSD limit ($\sigma = \mathbf{1}$, $q_i = 0$). -/
theorem tendsto_steadyState_msd {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ σv : ℝ)
    (hstab : 0 < μ ∧ μ < 1 / maxRealEigenvalue (by omega : 1 ≤ M)
      (show (symmMomentAInvMulB lam).IsHermitian by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          (isSymm_symmMomentAInvMulB lam).eq]))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → Fin M → ℂ} {v : ℕ → Ω → ℂ} {wInit : Ω → Fin M → ℂ}
    (hwInit : MemLp wInit 2 P)
    (hu : ∀ i, HasLaw (u i) (diagComplexGaussian lam) P)
    (hv : ∀ i, MemLp (v i) 2 P)
    (hv_mean : ∀ i, ∫ ω, v i ω ∂P = 0)
    (hv_var : ∀ i, ∫ ω, ‖v i ω‖ ^ 2 ∂P = σv ^ 2)
    (hu_indep : ∀ i, IndepFun (u i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, v i ω, (0 : Fin M → ℂ))) P)
    (hv_indep : ∀ i, IndepFun (v i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, (0 : Fin M → ℂ))) P) :
    Tendsto (fun i : ℕ ↦ ∫ ω, vecNormSq (nlmsWeightError μ u wInit 0 v i ω) ∂P) atTop
      (nhds (μ ^ 2 * σv ^ 2 *
        (∫ u₀, diagQuadForm ((1 - momentF lam μ)⁻¹ *ᵥ (fun _ ↦ 1)) u₀ / (vecNormSq u₀) ^ 2
          ∂diagComplexGaussian lam))) := by
  simp_rw [msd_learning_curve hM hlam μ σv hwInit hu hv hv_mean hv_var hu_indep hv_indep]
  have hinit_lim : Tendsto (fun i : ℕ ↦
      ∫ ω, diagQuadForm ((momentF lam μ ^ i) *ᵥ (fun _ ↦ 1)) (wInit ω) ∂P) atTop (nhds 0) := by
    have hrew (i : ℕ) : ∫ ω, diagQuadForm ((momentF lam μ ^ i) *ᵥ (fun _ ↦ 1)) (wInit ω) ∂P =
        ∑ k : Fin M, ((momentF lam μ ^ i) *ᵥ (fun _ ↦ 1)) k * ∫ ω, ‖wInit ω k‖ ^ 2 ∂P := by
      simp_rw [diagQuadForm_def]
      rw [integral_finsetSum _ fun k _ ↦ by
        have hi := (memLp_two_pi_iff.mp hwInit k).integrable_norm_rpow two_ne_zero (by norm_num)
        simpa using hi.const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    simp_rw [hrew]
    have h0 : ∑ k : Fin M, (0 : ℝ) * ∫ ω, ‖wInit ω k‖ ^ 2 ∂P = 0 := by simp
    rw [← h0]
    refine tendsto_finset_sum_seq Finset.univ _ _ fun k _ ↦ Tendsto.mul_const _ ?_
    simp only [Matrix.mulVec, dotProduct, mul_one]
    have h0' : ∑ _ : Fin M, (0 : ℝ) = 0 := by simp
    rw [← h0']
    exact tendsto_finset_sum_seq Finset.univ _ _ fun j _ ↦
      tendsto_momentF_pow_zero hM hlam μ hstab k j
  have hnoise_lim : Tendsto (fun i : ℕ ↦
      μ ^ 2 * σv ^ 2 *
        (∫ u₀, diagQuadForm ((∑ j ∈ Finset.range i, momentF lam μ ^ j) *ᵥ (fun _ ↦ 1)) u₀ /
            (vecNormSq u₀) ^ 2 ∂diagComplexGaussian lam)) atTop
      (nhds (μ ^ 2 * σv ^ 2 *
        (∫ u₀, diagQuadForm ((1 - momentF lam μ)⁻¹ *ᵥ (fun _ ↦ 1)) u₀ / (vecNormSq u₀) ^ 2
          ∂diagComplexGaussian lam))) := by
    refine Tendsto.const_mul _ ?_
    simp_rw [integral_diagQuadForm_div_vecNormSq_sq_eq_sum hM hlam]
    refine tendsto_finset_sum_seq Finset.univ _ _ fun k _ ↦ Tendsto.const_mul _ ?_
    simp only [Matrix.mulVec, dotProduct, mul_one]
    exact tendsto_finset_sum_seq Finset.univ _ _ fun j _ ↦
      tendsto_geom_sum_momentF hM hlam μ hstab k j
  simpa using hinit_lim.add hnoise_lim

/-- Trace form of the steady-state MSD limit (Table 1, Row 6 + Footnote 3). -/
theorem tendsto_steadyState_msd_trace {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ σv : ℝ)
    (hstab : 0 < μ ∧ μ < 1 / maxRealEigenvalue (by omega : 1 ≤ M)
      (show (symmMomentAInvMulB lam).IsHermitian by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          (isSymm_symmMomentAInvMulB lam).eq]))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → Fin M → ℂ} {v : ℕ → Ω → ℂ} {wInit : Ω → Fin M → ℂ}
    (hwInit : MemLp wInit 2 P)
    (hu : ∀ i, HasLaw (u i) (diagComplexGaussian lam) P)
    (hv : ∀ i, MemLp (v i) 2 P)
    (hv_mean : ∀ i, ∫ ω, v i ω ∂P = 0)
    (hv_var : ∀ i, ∫ ω, ‖v i ω‖ ^ 2 ∂P = σv ^ 2)
    (hu_indep : ∀ i, IndepFun (u i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, v i ω, (0 : Fin M → ℂ))) P)
    (hv_indep : ∀ i, IndepFun (v i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, (0 : Fin M → ℂ))) P) :
    Tendsto (fun i : ℕ ↦ ∫ ω, vecNormSq (nlmsWeightError μ u wInit 0 v i ω) ∂P) atTop
      (nhds (μ ^ 2 * σv ^ 2 *
        (momentC lam * Matrix.diagonal ((1 - momentF lam μ)⁻¹ *ᵥ (fun _ ↦ 1))).trace)) := by
  rw [← integral_diagQuadForm_div_vecNormSq_sq_eq_trace hM hlam]
  exact tendsto_steadyState_msd hM hlam μ σv hstab hwInit hu hv hv_mean hv_var hu_indep hv_indep

/-! ### 3. Section V Benchmark System Witness -/

/-- Optimal unknown system impulse response $w^o = [0.227, 0.460, 0.688, 0.460, 0.227]^T$ used in
the Section V simulation experiment. -/
def benchmarkOptimalWeight : Fin 5 → ℂ :=
  ![(0.227 : ℂ), (0.460 : ℂ), (0.688 : ℂ), (0.460 : ℂ), (0.227 : ℂ)]

/-- Exponential Toeplitz regressor autocorrelation matrix $R(i, j) = \alpha_c^{|i - j|}$. -/
@[expose] def toeplitzCorrMatrix (M : ℕ) (αc : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ ((αc ^ Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) : ℂ)

/-- Unfolding lemma for `toeplitzCorrMatrix`. -/
theorem toeplitzCorrMatrix_def (M : ℕ) (αc : ℝ) (i j : Fin M) :
    toeplitzCorrMatrix M αc i j = ((αc ^ Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) : ℂ) := rfl

/-- At correlation factor $\alpha_c = 0$, the Toeplitz correlation matrix reduces to the white
identity matrix $I_M$ (Footnote 5). -/
theorem toeplitzCorrMatrix_zero (M : ℕ) : toeplitzCorrMatrix M 0 = 1 := by
  ext i j
  rw [toeplitzCorrMatrix_def, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      exact sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij)
    simp [hij, zero_pow hne]

/-- Hermitian symmetry of the exponential Toeplitz correlation matrix `toeplitzCorrMatrix`. -/
theorem toeplitzCorrMatrix_isHermitian (M : ℕ) (αc : ℝ) :
    (toeplitzCorrMatrix M αc).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, toeplitzCorrMatrix_def, Complex.star_def,
    Complex.conj_ofReal]
  congr 2
  rw [← Int.natAbs_neg, neg_sub]

private def toeplitzCholL (M : ℕ) (αc : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ if (j : ℕ) ≤ (i : ℕ) then ((αc ^ ((i : ℕ) - (j : ℕ)) : ℝ) : ℂ) else 0

private lemma toeplitzCholL_apply (M : ℕ) (αc : ℝ) (i j : Fin M) :
    toeplitzCholL M αc i j =
      if (j : ℕ) ≤ (i : ℕ) then ((αc ^ ((i : ℕ) - (j : ℕ)) : ℝ) : ℂ) else 0 := rfl

private lemma toeplitzCorrMatrix_eq_chol (M : ℕ) (αc : ℝ) :
    let d : Fin M → ℝ := fun k ↦ if (k : ℕ) = 0 then 1 else 1 - αc ^ 2
    toeplitzCorrMatrix M αc =
      ((toeplitzCholL M αc)ᴴ)ᴴ * Matrix.diagonal (fun k ↦ (d k : ℂ)) * (toeplitzCholL M αc)ᴴ := by
  intro d
  ext i j
  rw [Matrix.conjTranspose_conjTranspose, toeplitzCorrMatrix_def, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, toeplitzCholL_apply, Complex.star_def]
  have hterm (k : Fin M) :
      (if (k : ℕ) ≤ (i : ℕ) then ((αc ^ ((i : ℕ) - (k : ℕ)) : ℝ) : ℂ) else 0) * (d k : ℂ) *
        starRingEnd ℂ (if (k : ℕ) ≤ (j : ℕ) then ((αc ^ ((j : ℕ) - (k : ℕ)) : ℝ) : ℂ) else 0) =
      if (k : ℕ) ≤ min (i : ℕ) (j : ℕ) then
        ((d k * αc ^ (((i : ℕ) - (k : ℕ)) + ((j : ℕ) - (k : ℕ))) : ℝ) : ℂ) else 0 := by
    by_cases hki : (k : ℕ) ≤ (i : ℕ) <;> by_cases hkj : (k : ℕ) ≤ (j : ℕ)
    · have hkmin : (k : ℕ) ≤ min (i : ℕ) (j : ℕ) := le_min hki hkj
      simp only [hki, hkj, hkmin, ↓reduceIte, Complex.conj_ofReal, pow_add, Complex.ofReal_mul]
      ring
    · have hkmin : ¬ (k : ℕ) ≤ min (i : ℕ) (j : ℕ) := fun h ↦ hkj (h.trans (min_le_right _ _))
      simp [hki, hkj, hkmin]
    · have hkmin : ¬ (k : ℕ) ≤ min (i : ℕ) (j : ℕ) := fun h ↦ hki (h.trans (min_le_left _ _))
      simp [hki, hkj, hkmin]
    · have hkmin : ¬ (k : ℕ) ≤ min (i : ℕ) (j : ℕ) := fun h ↦ hki (h.trans (min_le_left _ _))
      simp [hki, hkj, hkmin]
  simp_rw [hterm]
  let m : ℕ := min (i : ℕ) (j : ℕ)
  have hm_lt : m < M := lt_of_le_of_lt (min_le_left _ _) i.isLt
  have hsplit_sum :
      (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) ≤ m),
        ((d k * αc ^ (((i : ℕ) - (k : ℕ)) + ((j : ℕ) - (k : ℕ))) : ℝ) : ℂ)) =
      ∑ k ∈ Finset.range (m + 1),
        (((if k = 0 then (1 : ℝ) else 1 - αc ^ 2) *
          αc ^ (((i : ℕ) - k) + ((j : ℕ) - k)) : ℝ) : ℂ) := by
    refine Finset.sum_bij (fun k _ ↦ (k : ℕ))
      (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.mem_filter.mp hk).2))
      (fun a _ b _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) (Nat.succ_le_of_lt hm_lt)⟩,
        by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)], rfl⟩)
      (fun k _ ↦ rfl)
  rw [← Finset.sum_filter, hsplit_sum, ← Complex.ofReal_sum]
  congr 1
  have htele (n : ℕ) (hn : n ≤ m) :
      ∑ k ∈ Finset.range (n + 1),
        (if k = 0 then (1 : ℝ) else 1 - αc ^ 2) * αc ^ (((i : ℕ) - k) + ((j : ℕ) - k)) =
      αc ^ (((i : ℕ) - n) + ((j : ℕ) - n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn)]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hhi : n + 1 ≤ (i : ℕ) :=
          (Nat.succ_le_of_lt (Nat.lt_of_succ_le hn)).trans (min_le_left _ _)
        have hhj : n + 1 ≤ (j : ℕ) :=
          (Nat.succ_le_of_lt (Nat.lt_of_succ_le hn)).trans (min_le_right _ _)
        have hexp : ((i : ℕ) - n) + ((j : ℕ) - n) =
            (((i : ℕ) - (n + 1)) + ((j : ℕ) - (n + 1))) + 2 := by omega
        rw [hexp, pow_add]
        ring
  rw [htele m le_rfl]
  congr 1
  have habs : Int.natAbs ((i : ℤ) - (j : ℤ)) = ((i : ℕ) - m) + ((j : ℕ) - m) := by
    dsimp only [m]
    omega
  rw [habs]

private lemma toeplitzCholL_conjTranspose_ker_eq_bot (n : ℕ) (αc : ℝ) :
    LinearMap.ker (Matrix.mulVecLin (toeplitzCholL (n + 1) αc)ᴴ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  ext k
  have hstrong : ∀ dist : ℕ, ∀ j : Fin (n + 1), n - (j : ℕ) = dist → x j = 0 := by
    intro dist
    induction dist using Nat.strong_induction_on with
    | ind dist ih =>
        intro j hdist
        have hj_eq := congrFun hx j
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, toeplitzCholL_apply,
          Pi.zero_apply] at hj_eq
        rw [Finset.sum_eq_single j] at hj_eq
        · simpa using hj_eq
        · intro m _ hm
          by_cases hjm : (j : ℕ) ≤ (m : ℕ)
          · have hlt : (j : ℕ) < (m : ℕ) :=
              lt_of_le_of_ne hjm (fun h ↦ hm (Fin.ext (by simp [h])))
            have hm_le : (m : ℕ) ≤ n := Nat.lt_succ_iff.mp m.isLt
            have hmdist : n - (m : ℕ) < dist := by omega
            rw [ih (n - (m : ℕ)) hmdist m rfl, mul_zero]
          · simp [hjm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
  exact hstrong (n - (k : ℕ)) k rfl

/-- Positive definiteness of the exponential Toeplitz correlation matrix
$R(i, j) = \alpha_c^{|i - j|}$ for $0 \le \alpha_c < 1$, proved via the AR(1) Cholesky innovation
factorization $R = L D L^H$. -/
theorem toeplitzCorrMatrix_posDef (M : ℕ) {αc : ℝ} (h0 : 0 ≤ αc) (h1 : αc < 1) :
    (toeplitzCorrMatrix M αc).PosDef := by
  rcases M with _ | n
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    exact ⟨toeplitzCorrMatrix_isHermitian 0 αc, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  · let d : Fin (n + 1) → ℝ := fun k ↦ if (k : ℕ) = 0 then 1 else 1 - αc ^ 2
    have hα2 : αc ^ 2 < 1 := by
      nlinarith [mul_nonneg h0 (show 0 ≤ 1 - αc by linarith)]
    have hd_pos : ∀ k : Fin (n + 1), 0 < d k := fun k ↦ by
      dsimp only [d]
      split_ifs
      · exact zero_lt_one
      · linarith
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨toeplitzCorrMatrix_isHermitian (n + 1) αc, fun x hx ↦ ?_⟩
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (toeplitzCholL (n + 1) αc)ᴴ
    let y : Fin (n + 1) → ℂ := L *ᵥ x
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hx
      have hker : L.mulVec x = L.mulVec 0 := by
        simpa [y] using hy0
      exact LinearMap.ker_eq_bot.mp (toeplitzCholL_conjTranspose_ker_eq_bot n αc) hker
    have hquad : star x ⬝ᵥ (toeplitzCorrMatrix (n + 1) αc *ᵥ x) =
        ((∑ k : Fin (n + 1), d k * Complex.normSq (y k) : ℝ) : ℂ) := by
      rw [toeplitzCorrMatrix_eq_chol (n + 1) αc]
      change star x ⬝ᵥ ((Lᴴ * Matrix.diagonal (fun k ↦ (d k : ℂ)) * L) *ᵥ x) = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star, Complex.ofReal_sum]
      simp only [y, Matrix.mulVec_diagonal, dotProduct, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_left_comm]
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [hquad]
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hy_ne
    exact_mod_cast Finset.sum_pos'
      (fun k _ ↦ mul_nonneg (hd_pos k).le (Complex.normSq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (hd_pos k₀) (Complex.normSq_pos.mpr hk₀)⟩

end Papers.arxiv_2108_03721

end
