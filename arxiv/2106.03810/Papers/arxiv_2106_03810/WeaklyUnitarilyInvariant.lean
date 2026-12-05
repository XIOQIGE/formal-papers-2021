module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. A. Issa, B. Mourad, H. Abbass, "New
   applications to combinatorics and invariant matrix norms of an integral representation of
   natural powers of the numerical values", arXiv:2106.03810 (v1),
   https://arxiv.org/abs/2106.03810. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03810.FourthMomentPolynomials
public import Papers.arxiv_2106_03810.OrderedPartitions
public import Papers.arxiv_2106_03810.SphereRayleigh
public import Papers.arxiv_2106_03810.SymmetricPolynomials
public import Papers.arxiv_2106_03810.UnitarilyInvariantNorms

import PaperLib.Analysis.InnerProductSpace.SymmetricPowerMoments
import PaperLib.Analysis.Matrix.SchattenNorm
import PaperLib.LinearAlgebra.SymmetricPower.CycleIndex
import PaperLib.MeasureTheory.Integral.ComplexSphereMoments
import Mathlib.Analysis.MeanInequalities

/-!
# Explicit Values and Inequalities for Weakly Unitarily Invariant `L^p` Matrix Norms

Complete formalization under standard Lean axioms of the bilinear spherical Rayleigh integral,
the closed-form `L^2` weakly unitarily invariant norm `Φ'_2`, the spherical variance and
Frobenius decomposition, the exact symmetric-power and ordered-partition identities for `Φ'_k`
on positive-semidefinite matrices and `Φ'_{2k}` on Hermitian matrices, Buzano's inequality and
the `Q`-norm upper estimate for `Φ'_{2p}`, and the `L^2`–`L^4` interpolation bound for `Φ'_p` on
`p ∈ (2, 4)` in `arXiv:2106.03810v1`.

## Main declarations

- Second spherical Rayleigh moment, `Φ'_2`, and variance:
  `integral_rayleighFn_mul_two_nat`, `integral_rayleighFn_mul_two`,
  `integral_rayleighFn_mul_one_right`, `phiPrime_two_sq`, `phiPrime_two_eq`,
  `errata_thm4_1_factor_two_counterexample`, `sphereVariance_eq_phiPrime_two_sq_sub`,
  `sphereVariance_eq`, `schattenNorm_two_sq_eq_expectation_add_variance`.
- Positive-semidefinite `Φ'_k` and even Hermitian `Φ'_{2k}` formulas:
  `phiPrime_posSemidef_eq_normNq_real`, `phiPrime_posSemidef_eq_normNq`,
  `phiPrime_posSemidef_eq_trace_symm`, `phiPrime_posSemidef_eq_schatten_orderedPartition`,
  `phiPrime_even_isHermitian_eq_trace_symm`,
  `phiPrime_even_isHermitian_eq_sum_orderedPartition`, `phiPrime_even_le_normNq`,
  `errata_eq_aa5_hermitian_counterexample`.
- Buzano's inequality and `Φ'_{2p}` upper bound:
  `buzano_inequality`, `norm_rayleighFn_sq_le_half_add`, `norm_rayleighFn_two_mul_rpow_le`,
  `normNqPrime_conjTranspose`, `phiPrime_two_mul_rpow_le`.
- Interpolation upper bound on `(2, 4)`:
  `phiPrime_le_interp_two_four`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.03810v1`, and Remark 4.1 on L517–522).

## Formalization Notes

1. In `arXiv:2106.03810v1` equations `\label{dr10}`, and `\label{aa1}`, the
   denominator is printed as `c_{n,2} = n(n+1)/2` instead of `2 c_{n,2} = n(n+1)` (missing the
   factor `2! = 2` from the degree-`2` polarization / Bhatia–Holbrook normalization; note that
   taking `B = I_n` in the unedited `\label{aa0}` gives `(n+1) tr(A) / c_{n,2} = 2 tr(A) / n`,
   contradicting L414). Theorems `integral_rayleighFn_mul_two`, `phiPrime_two_sq`, and
   `phiPrime_two_eq` state and prove the corrected `2 c_{n,2} = n(n+1)` denominator, and
   `errata_thm4_1_factor_two_counterexample` exhibits `1 ≠ 2` on `A = B = 1` for `n = 2`.
   Equation `\label{aa2}` holds without modification.
2. In `arXiv:2106.03810v1` equation `\label{aa5}`, for indefinite Hermitian `A ∈ 𝓗_n`,
   `Φ'_{2k}(A) = (c_{n,2k}^{-1} tr(∨^{2k} A))^{1/(2k)}` holds, whereas `= N_{2k}(A)` fails
   whenever `A` has eigenvalues of opposite signs because odd cycle-power traces `tr(A^{β_t})`
   need not equal `‖A‖_{(β_t)}^{β_t} = tr(|A|^{β_t})`. Theorems
   `phiPrime_even_isHermitian_eq_trace_symm` and
   `phiPrime_even_isHermitian_eq_sum_orderedPartition` prove the exact Hermitian identities,
   `phiPrime_even_le_normNq` proves the general inequality `Φ'_{2k}(A) ≤ N_{2k}(A)`, and
   `errata_eq_aa5_hermitian_counterexample` exhibits `Φ'_2(A)^2 = 1/3 ≠ 1 = N_2(A)^2` on
   `A = diag(1, -1)`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder ComplexStarModule ENNReal
open scoped TensorProduct

namespace Papers.arxiv_2106_03810

/-! ### Private Algebraic, Hermitian, and Integral Helpers -/

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

private lemma norm_sub_sq_complex (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * RCLike.re (z * star w) + ‖w‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    RCLike.re_to_complex, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_rayleighFn_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖rayleighFn n A ξ‖ = RCLike.re ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ := by
  have hpos : LinearMap.IsPositive A.toEuclideanLin := Matrix.isPositive_toEuclideanLin_iff.mpr hA
  have hconj : starRingEnd ℂ ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ =
      ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ := by
    rw [inner_conj_symm]
    exact hpos.isSymmetric ξ.val ξ.val
  have him : (⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
  have hreal : rayleighFn n A ξ = (RCLike.re ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ : ℂ) :=
    Complex.ext rfl (by simp [rayleighFn_apply, him])
  have hnn : 0 ≤ RCLike.re ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ := by
    rw [← inner_conj_symm, RCLike.conj_re]
    exact hpos.re_inner_nonneg_left ξ.val
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnn]

private lemma rayleighFn_of_isHermitian_eq_ofReal_re {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    rayleighFn n A ξ = (RCLike.re (rayleighFn n A ξ) : ℂ) := by
  have hsym : LinearMap.IsSymmetric A.toEuclideanLin :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hconj : starRingEnd ℂ (rayleighFn n A ξ) = rayleighFn n A ξ := by
    rw [rayleighFn_apply, inner_conj_symm]
    exact hsym ξ.val ξ.val
  exact Complex.ext rfl (by simpa [RCLike.re_to_complex] using Complex.conj_eq_iff_im.mp hconj)

private lemma isHermitian_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (m : ℕ) : (A ^ m).IsHermitian := by
  rw [Matrix.IsHermitian]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Matrix.conjTranspose_mul, ih, hA.eq, ← pow_succ', pow_succ]

private lemma isHermitian_trace_eq_ofReal_re {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : H.trace = (RCLike.re H.trace : ℂ) := by
  have hconj : star H.trace = H.trace := by rw [← Matrix.trace_conjTranspose, hH.eq]
  exact Complex.ext rfl (by simpa [RCLike.re_to_complex] using Complex.conj_eq_iff_im.mp hconj)

private lemma integrable_complexSphere_of_continuous_fn {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → F} (hf : Continuous f) :
    Integrable f (complexSphereMeasure n) :=
  integrable_complexSphereMeasure_of_continuous hf

private lemma integral_mul_le_sqrt_mul_sqrt {n : ℕ}
    {g h : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hg_cont : Continuous g) (hh_cont : Continuous h) :
    ∫ ξ, g ξ * h ξ ∂(complexSphereMeasure n) ≤
      √(∫ ξ, g ξ ^ 2 ∂(complexSphereMeasure n)) *
        √(∫ ξ, h ξ ^ 2 ∂(complexSphereMeasure n)) := by
  set μ := complexSphereMeasure n
  have hg2_int : Integrable (fun ξ ↦ g ξ ^ 2) μ :=
    integrable_complexSphere_of_continuous_fn (hg_cont.pow 2)
  have hh2_int : Integrable (fun ξ ↦ h ξ ^ 2) μ :=
    integrable_complexSphere_of_continuous_fn (hh_cont.pow 2)
  have hgh_int : Integrable (fun ξ ↦ g ξ * h ξ) μ :=
    integrable_complexSphere_of_continuous_fn (hg_cont.mul hh_cont)
  set I := ∫ ξ, g ξ ^ 2 ∂μ
  set J := ∫ ξ, h ξ ^ 2 ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg fun ξ ↦ sq_nonneg (g ξ)
  have hJ_nn : 0 ≤ J := integral_nonneg fun ξ ↦ sq_nonneg (h ξ)
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · have hae : (fun ξ ↦ g ξ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ξ ↦ sq_nonneg (g ξ)) hg2_int).mp hI0.symm
    have hgh_ae : (fun ξ ↦ g ξ * h ξ) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hae] with ξ hξ
      simp [sq_eq_zero_iff.mp hξ]
    rw [integral_congr_ae hgh_ae, integral_zero, ← hI0, Real.sqrt_zero, zero_mul]
  · rcases eq_or_lt_of_le hJ_nn with hJ0 | hJ_pos
    · have hae : (fun ξ ↦ h ξ ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ξ ↦ sq_nonneg (h ξ)) hh2_int).mp hJ0.symm
      have hgh_ae : (fun ξ ↦ g ξ * h ξ) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hae] with ξ hξ
        simp [sq_eq_zero_iff.mp hξ]
      rw [integral_congr_ae hgh_ae, integral_zero, ← hJ0, Real.sqrt_zero, mul_zero]
    · have hprod_pos : 0 < √I * √J :=
        mul_pos (Real.sqrt_pos.mpr hI_pos) (Real.sqrt_pos.mpr hJ_pos)
      have hpt : ∀ ξ, (g ξ * h ξ) / (√I * √J) ≤
          (1 / 2 : ℝ) * (g ξ ^ 2 / I + h ξ ^ 2 / J) := by
        intro ξ
        have hsq_diff : 0 ≤ (g ξ / √I - h ξ / √J) ^ 2 := sq_nonneg _
        have hdiv : (g ξ * h ξ) / (√I * √J) = (g ξ / √I) * (h ξ / √J) :=
          (div_mul_div_comm (g ξ) (√I) (h ξ) (√J)).symm
        have hg_div : (g ξ / √I) ^ 2 = g ξ ^ 2 / I := by rw [div_pow, Real.sq_sqrt hI_nn]
        have hh_div : (h ξ / √J) ^ 2 = h ξ ^ 2 / J := by rw [div_pow, Real.sq_sqrt hJ_nn]
        linarith
      have hrhs_int : Integrable (fun ξ ↦ (1 / 2 : ℝ) * (g ξ ^ 2 / I + h ξ ^ 2 / J)) μ :=
        ((hg2_int.div_const I).add (hh2_int.div_const J)).const_mul (1 / 2 : ℝ)
      have hint_le := integral_mono (hgh_int.div_const (√I * √J)) hrhs_int hpt
      rw [integral_div, integral_const_mul,
        integral_add (hg2_int.div_const I) (hh2_int.div_const J),
        integral_div, integral_div] at hint_le
      change (∫ ξ, g ξ * h ξ ∂μ) / (√I * √J) ≤ (1 / 2 : ℝ) * (I / I + J / J) at hint_le
      rw [div_self hI_pos.ne', div_self hJ_pos.ne'] at hint_le
      exact (div_le_one hprod_pos).mp (by linarith)

/-! ### Bilinear Second Moment, `Φ'_2`, Spherical Variance, and Frobenius Identity -/

/-- Polarized second spherical Rayleigh moment with explicit `n(n+1)` normalization:
`∫ ⟨Aξ, ξ⟩⟨Bξ, ξ⟩ dσ(ξ) = (n(n+1))⁻¹ (tr(AB) + tr(A) tr(B))` for `0 < n`. -/
theorem integral_rayleighFn_mul_two_nat {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∫ ξ, rayleighFn n A ξ * rayleighFn n B ξ ∂(complexSphereMeasure n) =
      ((n : ℂ) * ((n : ℂ) + 1))⁻¹ * ((A * B).trace + A.trace * B.trace) := by
  have h3 := integral_rayleighFn_mul_three hn A B 1
  simp only [rayleighFn_one, ContinuousMap.one_apply, mul_one,
    Matrix.trace_one, Fintype.card_fin] at h3
  have hdn : (dnConst n : ℂ) = ((n : ℂ) + 2) * ((n : ℂ) * ((n : ℂ) + 1)) := by
    rw [dnConst_def]; push_cast; ring
  rw [hdn, mul_assoc] at h3
  have hrhs :
      (A * B + A * B).trace + A.trace * B.trace + B.trace * A.trace +
          (n : ℂ) * (A * B).trace + A.trace * B.trace * (n : ℂ) =
        ((n : ℂ) + 2) * ((A * B).trace + A.trace * B.trace) := by
    rw [Matrix.trace_add]; ring
  rw [hrhs] at h3
  have hne2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (n : ℝ) + 2 ≠ 0 by positivity)
  have hmul := mul_left_cancel₀ hne2 h3
  have hne_nn1 : (n : ℂ) * ((n : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show (n : ℝ) * ((n : ℝ) + 1) ≠ 0 by positivity)
  rw [← hmul, inv_mul_cancel_left₀ hne_nn1]

/-- Polarized second spherical Rayleigh moment in terms of `2 * sphereNormConst n 2`:
`∫ ⟨Aξ, ξ⟩⟨Bξ, ξ⟩ dσ(ξ) = (2 c_{n,2})⁻¹ (tr(AB) + tr(A) tr(B))` for `0 < n`. -/
theorem integral_rayleighFn_mul_two {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∫ ξ, rayleighFn n A ξ * rayleighFn n B ξ ∂(complexSphereMeasure n) =
      ((2 * sphereNormConst n 2 : ℝ) : ℂ)⁻¹ *
        ((A * B).trace + A.trace * B.trace) := by
  rw [integral_rayleighFn_mul_two_nat hn A B]
  have h2c : ((2 * sphereNormConst n 2 : ℝ) : ℂ) =
      (n : ℂ) * ((n : ℂ) + 1) := by
    have h := congrArg (Nat.cast (R := ℂ)) (two_mul_sphereNormConst_two hn)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast] using h
  rw [h2c]

/-- Setting `B = 1` in `integral_rayleighFn_mul_two` recovers the first-moment formula
`∫ ⟨Aξ, ξ⟩ dσ(ξ) = tr(A) / n` for `0 < n`. -/
theorem integral_rayleighFn_mul_one_right {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∫ ξ, rayleighFn n A ξ * rayleighFn n 1 ξ ∂(complexSphereMeasure n) =
      A.trace / (n : ℂ) := by
  rw [integral_rayleighFn_mul_two_nat hn A 1]
  simp only [Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
  field_simp [hn_ne, hn1_ne]
  ring

/-- Exact squared value of the `L^2`-induced weakly unitarily invariant norm `Φ'_2`:
`Φ'_2(A)^2 = (‖A‖_F^2 + |tr(A)|^2) / (2 c_{n,2})` for `0 < n`. -/
theorem phiPrime_two_sq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n 2 A ^ 2 =
      (Matrix.schattenNorm 2 A ^ 2 + ‖A.trace‖ ^ 2) /
        (2 * sphereNormConst n 2 : ℝ) := by
  have hp : phiPrime n 2 A ^ 2 =
      ∫ ξ, ‖rayleighFn n A ξ‖ ^ 2 ∂(complexSphereMeasure n) := by
    simpa only [Nat.cast_ofNat] using phiPrime_pow_nat_eq n (k := 2) (by decide) A
  rw [hp]
  have h2 := congrArg RCLike.re (integral_rayleighFn_mul_two hn A Aᴴ)
  have hlhs :
      RCLike.re (∫ ξ, rayleighFn n A ξ * rayleighFn n Aᴴ ξ ∂(complexSphereMeasure n)) =
        ∫ ξ, ‖rayleighFn n A ξ‖ ^ 2 ∂(complexSphereMeasure n) := by
    have hfun :
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
            rayleighFn n A ξ * rayleighFn n Aᴴ ξ) =
          fun ξ ↦ ((‖rayleighFn n A ξ‖ ^ 2 : ℝ) : ℂ) := by
      ext ξ
      rw [rayleighFn_conjTranspose, mul_star_self_eq_norm_sq]
    rw [hfun, integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re]
  rw [hlhs] at h2
  have hAAh : RCLike.re (A * Aᴴ).trace = Matrix.schattenNorm 2 A ^ 2 := by
    rw [Matrix.trace_mul_comm A Aᴴ, Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  have htr : RCLike.re (A.trace * Aᴴ.trace) = ‖A.trace‖ ^ 2 := by
    rw [Matrix.trace_conjTranspose, mul_star_self_eq_norm_sq, RCLike.re_to_complex,
      Complex.ofReal_re]
  rw [← Complex.ofReal_inv, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_to_complex, map_add, hAAh, htr,
    inv_mul_eq_div] at h2
  exact h2

/-- Closed-form expression for `Φ'_2(A)` on `M_n(ℂ)` when `0 < n`. -/
theorem phiPrime_two_eq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n 2 A =
      √((Matrix.schattenNorm 2 A ^ 2 + ‖A.trace‖ ^ 2) /
        (2 * sphereNormConst n 2 : ℝ)) := by
  rw [← Real.sqrt_sq (phiPrime_nonneg n 2 A), phiPrime_two_sq hn A]

/-- Concrete `2 × 2` counterexample on `A = B = 1 : Matrix (Fin 2) (Fin 2) ℂ` showing that
`∫ f_A f_B dσ = 1` and `Φ'_2(A)^2 = 1`, whereas dividing by `c_{2,2} = 3` instead of
`2 c_{2,2} = 6` yields `2 ≠ 1`. -/
theorem errata_thm4_1_factor_two_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    ∫ ξ, rayleighFn 2 A ξ * rayleighFn 2 B ξ ∂(complexSphereMeasure 2) = 1 ∧
      phiPrime 2 2 A ^ 2 = 1 ∧
      sphereNormConst 2 2 = 3 ∧
      (sphereNormConst 2 2 : ℂ)⁻¹ * ((A * B).trace + A.trace * B.trace) = 2 ∧
      (Matrix.schattenNorm 2 A ^ 2 + ‖A.trace‖ ^ 2) /
          (sphereNormConst 2 2 : ℝ) = 2 ∧
      ∫ ξ, rayleighFn 2 A ξ * rayleighFn 2 B ξ ∂(complexSphereMeasure 2) ≠
        (sphereNormConst 2 2 : ℂ)⁻¹ * ((A * B).trace + A.trace * B.trace) ∧
      phiPrime 2 2 A ^ 2 ≠
        (Matrix.schattenNorm 2 A ^ 2 + ‖A.trace‖ ^ 2) /
          (sphereNormConst 2 2 : ℝ) := by
  set I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hc22 : sphereNormConst 2 2 = 3 := by
    rw [sphereNormConst_def]; decide
  have hs2 : Matrix.schattenNorm 2 I₂ ^ 2 = 2 := by
    rw [Matrix.schattenNorm_one_fin_two, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have htr_norm : ‖I₂.trace‖ ^ 2 = 4 := by simp [I₂, Matrix.trace_one]; norm_num
  have hint : ∫ ξ, rayleighFn 2 I₂ ξ * rayleighFn 2 I₂ ξ ∂(complexSphereMeasure 2) = 1 := by
    rw [integral_rayleighFn_mul_two two_pos, hc22]; simp [I₂, Matrix.trace_one]; norm_num
  have hphi : phiPrime 2 2 I₂ ^ 2 = 1 := by
    rw [phiPrime_two_sq two_pos, hs2, htr_norm, hc22]; norm_num
  have huned_int : (sphereNormConst 2 2 : ℂ)⁻¹ *
      ((I₂ * I₂).trace + I₂.trace * I₂.trace) = 2 := by
    rw [hc22]; simp [I₂, Matrix.trace_one]; norm_num
  have huned_phi : (Matrix.schattenNorm 2 I₂ ^ 2 + ‖I₂.trace‖ ^ 2) /
      (sphereNormConst 2 2 : ℝ) = 2 := by
    rw [hs2, htr_norm, hc22]; norm_num
  exact ⟨hint, hphi, hc22, huned_int, huned_phi,
    by rw [hint, huned_int]; norm_num, by rw [hphi, huned_phi]; norm_num⟩

/-- Decomposition `V(f_A) = Φ'_2(A)^2 - |tr(A)|^2 / n^2` for `0 < n`. -/
theorem sphereVariance_eq_phiPrime_two_sq_sub {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    sphereVariance n A = phiPrime n 2 A ^ 2 - ‖A.trace‖ ^ 2 / (n : ℝ) ^ 2 := by
  have : IsProbabilityMeasure (complexSphereMeasure n) :=
    isProbabilityMeasure_complexSphereMeasure hn
  rw [sphereVariance_def]
  set μ := complexSphereMeasure n
  set m : ℂ := ∫ η, rayleighFn n A η ∂μ
  have hf_int : Integrable (rayleighFn n A) μ :=
    integrable_complexSphere_of_continuous (rayleighFn n A)
  have hf_norm_sq_int : Integrable (fun ξ ↦ ‖rayleighFn n A ξ‖ ^ 2) μ :=
    integrable_complexSphere_of_continuous_fn
      ((continuous_norm.comp (rayleighFn n A).continuous).pow 2)
  have hre_int : Integrable (fun ξ ↦ RCLike.re (rayleighFn n A ξ * star m)) μ :=
    integrable_complexSphere_of_continuous_fn
      (RCLike.continuous_re.comp ((rayleighFn n A).continuous.mul continuous_const))
  have hdiff_int : Integrable
      (fun ξ ↦ ‖rayleighFn n A ξ‖ ^ 2 - 2 * RCLike.re (rayleighFn n A ξ * star m)) μ :=
    hf_norm_sq_int.sub (hre_int.const_mul 2)
  have hfun : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖centerOp n (rayleighFn n A) ξ‖ ^ 2) =
      fun ξ ↦ (‖rayleighFn n A ξ‖ ^ 2 - 2 * RCLike.re (rayleighFn n A ξ * star m)) +
        ‖m‖ ^ 2 := by ext ξ; rw [centerOp_apply, norm_sub_sq_complex]
  rw [hfun, integral_add hdiff_int (integrable_const (‖m‖ ^ 2)),
    integral_sub hf_norm_sq_int (hre_int.const_mul 2), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  have hint_re : ∫ ξ, RCLike.re (rayleighFn n A ξ * star m) ∂μ = ‖m‖ ^ 2 := by
    have hcomm := RCLike.reCLM.integral_comp_comm (hf_int.mul_const (star m))
    change ∫ ξ, RCLike.re (rayleighFn n A ξ * star m) ∂μ =
      RCLike.re (∫ ξ, rayleighFn n A ξ * star m ∂μ) at hcomm
    rw [hcomm, integral_mul_const]
    change RCLike.re (m * star m) = ‖m‖ ^ 2
    rw [mul_star_self_eq_norm_sq, RCLike.re_to_complex, Complex.ofReal_re]
  have hp : ∫ ξ, ‖rayleighFn n A ξ‖ ^ 2 ∂μ = phiPrime n 2 A ^ 2 := by
    simpa only [Nat.cast_ofNat] using (phiPrime_pow_nat_eq n (k := 2) (by decide) A).symm
  have hm_eq : m = A.trace / (n : ℂ) := integral_rayleighFn_eq_trace_div hn A
  rw [hp, hint_re, hm_eq, norm_div, Complex.norm_natCast, div_pow]
  ring

/-- Closed-form expression for the spherical variance `V(f_A)` when `0 < n`:
`V(f_A) = (n ‖A‖_F^2 - |tr(A)|^2) / (n^2 (n + 1))`. -/
theorem sphereVariance_eq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    sphereVariance n A =
      ((n : ℝ) * Matrix.schattenNorm 2 A ^ 2 - ‖A.trace‖ ^ 2) /
        ((n : ℝ) ^ 2 * ((n : ℝ) + 1)) := by
  have h2c : (2 * sphereNormConst n 2 : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast two_mul_sphereNormConst_two hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [sphereVariance_eq_phiPrime_two_sq_sub hn A, phiPrime_two_sq hn A, h2c]
  field_simp [hn_ne, hn1_ne]
  ring

/-- Probabilistic decomposition of the squared Frobenius norm in terms of the spherical second
moment `E(|f_A|^2)` and variance `V(f_A)` for `0 < n`:
`‖A‖_{(2)}^2 = n E(|f_A|^2) + n^2 V(f_A)`. -/
theorem schattenNorm_two_sq_eq_expectation_add_variance {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.schattenNorm 2 A ^ 2 =
      (n : ℝ) * (∫ ξ, ‖rayleighFn n A ξ‖ ^ 2 ∂(complexSphereMeasure n)) +
        (n : ℝ) ^ 2 * sphereVariance n A := by
  have hp : ∫ ξ, ‖rayleighFn n A ξ‖ ^ 2 ∂(complexSphereMeasure n) = phiPrime n 2 A ^ 2 := by
    simpa only [Nat.cast_ofNat] using (phiPrime_pow_nat_eq n (k := 2) (by decide) A).symm
  have h2c : (2 * sphereNormConst n 2 : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast two_mul_sphereNormConst_two hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hp, phiPrime_two_sq hn A, h2c, sphereVariance_eq hn A]
  field_simp [hn_ne, hn1_ne]
  ring

/-! ### Positive Semidefinite `Φ'_k` and Even Hermitian `Φ'_{2k}` Identities -/

/-- Coincidence `Φ'_q(A) = N_q(A)` on the positive-semidefinite cone for every real exponent
`q : ℝ`. -/
theorem phiPrime_posSemidef_eq_normNq_real {n : ℕ} (q : ℝ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) :
    phiPrime n q A = normNq n q A := by
  rw [phiPrime_def, normNq_eq_integral_re_inner, Matrix.abs_of_posSemidef hA]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [norm_rayleighFn_of_posSemidef hA ξ]

/-- Coincidence `Φ'_k(A) = N_k(A)` for positive-semidefinite `A ∈ 𝓗_n^+`. -/
theorem phiPrime_posSemidef_eq_normNq {n : ℕ} (k : ℕ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) :
    phiPrime n (k : ℝ) A = normNq n (k : ℝ) A :=
  phiPrime_posSemidef_eq_normNq_real (k : ℝ) hA

/-- Normalized symmetric-power trace formula for `Φ'_k(A)` when `A ∈ 𝓗_n^+`, `0 < n`, and
`0 < k`. -/
theorem phiPrime_posSemidef_eq_trace_symm {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    phiPrime n (k : ℝ) A =
      ((sphereNormConst n k : ℝ)⁻¹ *
        RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
          (SymmetricPower.map (ι := Fin k) A.toEuclideanLin))) ^ (1 / (k : ℝ)) := by
  rw [phiPrime_posSemidef_eq_normNq k hA, normNq_nat_eq_rpow_normalized_trace_symm hn hk A,
    Matrix.abs_of_posSemidef hA]

/-- Ordered-partition Schatten-norm expansion for `Φ'_k(A)` when `A ∈ 𝓗_n^+`, `0 < n`, and
`0 < k`. -/
theorem phiPrime_posSemidef_eq_schatten_orderedPartition {n : ℕ} (hn : 0 < n)
    {k : ℕ} (hk : 0 < k) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    phiPrime n (k : ℝ) A =
      ((sphereNormConst n k : ℝ)⁻¹ *
        ∑ l ∈ Finset.Icc 1 k,
          ∑ β ∈ orderedPartitionFinset k l,
            (orderedPartitionCentralizer k β : ℝ)⁻¹ *
              ∏ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.val < l),
                Matrix.schattenNorm (β t : ℝ) A ^ (β t)) ^ (1 / (k : ℝ)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hc_ne : (sphereNormConst n k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sphereNormConst_pos hn k).ne'
  rw [phiPrime_posSemidef_eq_normNq k hA, ← normNq_schatten_orderedPartition hn hk A,
    ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul,
    ← Real.rpow_natCast (normNq n (k : ℝ) A) k,
    ← Real.rpow_mul (normNq_nonneg n (k : ℝ) A), mul_one_div_cancel hk_pos.ne', Real.rpow_one]

/-- Exact normalized symmetric-power trace formula for `Φ'_{2k}(A)` on Hermitian matrices
`A ∈ 𝓗_n` when `0 < n` and `0 < k`. -/
theorem phiPrime_even_isHermitian_eq_trace_symm {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    phiPrime n ((2 * k : ℕ) : ℝ) A =
      ((sphereNormConst n (2 * k) : ℝ)⁻¹ *
        RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^(2 * k) (EuclideanSpace ℂ (Fin n)))
          (SymmetricPower.map (ι := Fin (2 * k)) A.toEuclideanLin))) ^
        (1 / ((2 * k : ℕ) : ℝ)) := by
  have h2k_pos : 0 < 2 * k := Nat.mul_pos two_pos hk
  have h2k_rpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr h2k_pos
  have hpow_int : phiPrime n ((2 * k : ℕ) : ℝ) A ^ (2 * k) =
      RCLike.re (∫ ξ, rayleighFn n A ξ ^ (2 * k) ∂(complexSphereMeasure n)) := by
    rw [phiPrime_pow_nat_eq n h2k_pos A]
    have hfun : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        rayleighFn n A ξ ^ (2 * k)) =
        fun ξ ↦ ((‖rayleighFn n A ξ‖ ^ (2 * k) : ℝ) : ℂ) := by
      ext ξ
      have hreal := rayleighFn_of_isHermitian_eq_ofReal_re hA ξ
      have hnorm_sq : ‖rayleighFn n A ξ‖ ^ 2 = RCLike.re (rayleighFn n A ξ) ^ 2 := by
        conv_lhs => rw [hreal]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      conv_lhs => rw [hreal]
      rw [← Complex.ofReal_pow, pow_mul, pow_mul, hnorm_sq]
    rw [hfun, integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re]
  have htr := congrArg Complex.re (integral_rayleighFn_pow_eq_trace_symm hn A (2 * k))
  have hc_cast : (sphereNormConst n (2 * k) : ℂ)⁻¹ =
      (((sphereNormConst n (2 * k) : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hc_cast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at htr
  have hpow_eq : phiPrime n ((2 * k : ℕ) : ℝ) A ^ (2 * k) =
      (sphereNormConst n (2 * k) : ℝ)⁻¹ *
        RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^(2 * k) (EuclideanSpace ℂ (Fin n)))
          (SymmetricPower.map (ι := Fin (2 * k)) A.toEuclideanLin)) := by
    rw [hpow_int]
    simpa only [RCLike.re_to_complex] using htr
  rw [← hpow_eq, ← Real.rpow_natCast (phiPrime n ((2 * k : ℕ) : ℝ) A) (2 * k),
    ← Real.rpow_mul (phiPrime_nonneg n ((2 * k : ℕ) : ℝ) A),
    mul_one_div_cancel h2k_rpos.ne', Real.rpow_one]

/-- Exact ordered-partition cycle-power trace formula for `Φ'_{2k}(A)` on Hermitian matrices
`A ∈ 𝓗_n` when `0 < n` and `0 < k`. -/
theorem phiPrime_even_isHermitian_eq_sum_orderedPartition {n : ℕ} (hn : 0 < n)
    {k : ℕ} (hk : 0 < k) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    phiPrime n ((2 * k : ℕ) : ℝ) A =
      ((sphereNormConst n (2 * k) : ℝ)⁻¹ *
        ∑ l ∈ Finset.Icc 1 (2 * k),
          ∑ β ∈ orderedPartitionFinset (2 * k) l,
            (orderedPartitionCentralizer (2 * k) β : ℝ)⁻¹ *
              ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * k) ↦ t.val < l),
                RCLike.re (A ^ β t).trace) ^
        (1 / ((2 * k : ℕ) : ℝ)) := by
  have h2k_pos : 0 < 2 * k := Nat.mul_pos two_pos hk
  rw [phiPrime_even_isHermitian_eq_trace_symm hn hk hA]
  congr 1
  have hord := congrArg Complex.re (normalized_trace_symm_eq_sum_orderedPartition h2k_pos A)
  have hc_cast : (sphereNormConst n (2 * k) : ℂ)⁻¹ =
      (((sphereNormConst n (2 * k) : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  have hrhs_cast :
      ((sphereNormConst n (2 * k) : ℂ)⁻¹ *
        ∑ l ∈ Finset.Icc 1 (2 * k),
          ∑ β ∈ orderedPartitionFinset (2 * k) l,
            (orderedPartitionCentralizer (2 * k) β : ℂ)⁻¹ *
              ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * k) ↦ t.val < l),
                (A ^ β t).trace) =
      ((((sphereNormConst n (2 * k) : ℝ)⁻¹ *
        ∑ l ∈ Finset.Icc 1 (2 * k),
          ∑ β ∈ orderedPartitionFinset (2 * k) l,
            (orderedPartitionCentralizer (2 * k) β : ℝ)⁻¹ *
              ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * k) ↦ t.val < l),
                RCLike.re (A ^ β t).trace) : ℝ) : ℂ) := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    exact isHermitian_trace_eq_ofReal_re (isHermitian_pow hA (β t))
  rw [hrhs_cast, Complex.ofReal_re, hc_cast, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hord
  simpa only [RCLike.re_to_complex] using hord

/-- General even-index upper bound `Φ'_{2k}(A) ≤ N_{2k}(A)` for all `A ∈ M_n(ℂ)`, `0 < n`, and
`0 < k`. -/
theorem phiPrime_even_le_normNq {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n ((2 * k : ℕ) : ℝ) A ≤ normNq n ((2 * k : ℕ) : ℝ) A := by
  have : NeZero n := ⟨hn.ne'⟩
  have h2k_pos : 0 < 2 * k := Nat.mul_pos two_pos hk
  have h2k_rpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr h2k_pos
  have hc_ne : (sphereNormConst n (2 * k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sphereNormConst_pos hn (2 * k)).ne'
  have hle_pow : phiPrime n ((2 * k : ℕ) : ℝ) A ^ (2 * k) ≤
      normNq n ((2 * k : ℕ) : ℝ) A ^ (2 * k) := by
    rw [phiPrime_pow_nat_eq n h2k_pos A]
    have hbound := integral_complexSphere_norm_inner_pow_le_trace_symm hn A k
    rw [← sphereNormConst_def n (2 * k),
      ← normNq_nat_pow_eq_trace_symm hn h2k_pos A,
      ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul] at hbound
    exact hbound
  rw [← Real.rpow_one (phiPrime n ((2 * k : ℕ) : ℝ) A),
    ← Real.rpow_one (normNq n ((2 * k : ℕ) : ℝ) A),
    ← mul_one_div_cancel h2k_rpos.ne',
    Real.rpow_mul (phiPrime_nonneg _ _ _),
    Real.rpow_mul (normNq_nonneg _ _ _),
    Real.rpow_natCast, Real.rpow_natCast]
  exact Real.rpow_le_rpow (pow_nonneg (phiPrime_nonneg _ _ _) _) hle_pow
    (one_div_nonneg.mpr h2k_rpos.le)

/-- Concrete `2 × 2` indefinite Hermitian counterexample `A = diag(1, -1)` (`n = 2`, `k = 1`)
showing `A.IsHermitian`, `Φ'_2(A)^2 = 1 / 3`, and `N_2(A)^2 = 1`, hence `Φ'_2(A) ≠ N_2(A)`. -/
theorem errata_eq_aa5_hermitian_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, (-1 : ℂ)]
    A.IsHermitian ∧
      phiPrime 2 2 A ^ 2 = 1 / 3 ∧
      normNq 2 2 A ^ 2 = 1 ∧
      phiPrime 2 2 A ≠ normNq 2 2 A := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, (-1 : ℂ)]
  have hA_herm : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA_mul : Aᴴ * A = 1 := by
    rw [hA_herm.eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have htr : A.trace = 0 := by simp [A, Matrix.trace_diagonal, Fin.sum_univ_two]
  have hs2 : Matrix.schattenNorm 2 A ^ 2 = 2 := by
    rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hA_mul]
    simp [Matrix.trace_one]
  have hc22 : sphereNormConst 2 2 = 3 := by
    rw [sphereNormConst_def]; decide
  have hphi : phiPrime 2 2 A ^ 2 = 1 / 3 := by
    rw [phiPrime_two_sq two_pos A, hs2, htr, norm_zero, hc22]; norm_num
  let U : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨A, Matrix.mem_unitaryGroup_iff'.mpr (by rwa [Matrix.star_eq_conjTranspose])⟩
  have hnorm_eq : normNq 2 2 A = normNq 2 2 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hU1 : A = (U : Matrix (Fin 2) (Fin 2) ℂ) * 1 := (Matrix.mul_one A).symm
    conv_lhs => rw [hU1]
    exact normNq_unitary_mul 2 U 1
  have hnorm_sq : normNq 2 2 A ^ 2 = 1 := by
    rw [hnorm_eq, ← phiPrime_posSemidef_eq_normNq_real 2 Matrix.PosSemidef.one]
    exact errata_thm4_1_factor_two_counterexample.2.1
  refine ⟨hA_herm, hphi, hnorm_sq, fun heq ↦ ?_⟩
  have hsq_eq : phiPrime 2 2 A ^ 2 = normNq 2 2 A ^ 2 := congrArg (· ^ 2) heq
  rw [hphi, hnorm_sq] at hsq_eq
  norm_num at hsq_eq

/-! ### Buzano's Inequality and Upper Bound for `Φ'_{2p}` via `Q`-Norms -/

/-- **Buzano's inequality** on `ℂ^n`: for any `x, u, v ∈ EuclideanSpace ℂ (Fin n)` with `‖x‖ = 1`,
`‖⟪x, u⟫_ℂ * ⟪v, x⟫_ℂ‖ ≤ (1 / 2) * (‖⟪v, u⟫_ℂ‖ + ‖u‖ * ‖v‖)`. -/
theorem buzano_inequality {n : ℕ} (x u v : EuclideanSpace ℂ (Fin n)) (hx : ‖x‖ = 1) :
    ‖⟪x, u⟫_ℂ * ⟪v, x⟫_ℂ‖ ≤ (1 / 2 : ℝ) * (‖⟪v, u⟫_ℂ‖ + ‖u‖ * ‖v‖) := by
  set α : ℂ := ⟪x, u⟫_ℂ
  set β : ℂ := ⟪x, v⟫_ℂ
  set u₀ : EuclideanSpace ℂ (Fin n) := u - α • x
  set v₀ : EuclideanSpace ℂ (Fin n) := v - β • x
  have hxu₀ : ⟪x, u₀⟫_ℂ = 0 := by simp [u₀, inner_sub_right, inner_smul_right, hx, α]
  have hxv₀ : ⟪x, v₀⟫_ℂ = 0 := by simp [v₀, inner_sub_right, inner_smul_right, hx, β]
  have hu_decomp : u = α • x + u₀ := by simp [u₀]
  have hv_decomp : v = β • x + v₀ := by simp [v₀]
  have hu_sq : ‖u‖ ^ 2 = ‖α‖ ^ 2 + ‖u₀‖ ^ 2 := by
    have horth : ⟪α • x, u₀⟫_ℂ = 0 := by rw [inner_smul_left, hxu₀, mul_zero]
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • x) u₀ horth
    rw [← hu_decomp, norm_smul, hx, mul_one] at hadd
    linarith
  have hv_sq : ‖v‖ ^ 2 = ‖β‖ ^ 2 + ‖v₀‖ ^ 2 := by
    have horth : ⟪β • x, v₀⟫_ℂ = 0 := by rw [inner_smul_left, hxv₀, mul_zero]
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (β • x) v₀ horth
    rw [← hv_decomp, norm_smul, hx, mul_one] at hadd
    linarith
  have hvu_eq : ⟪v, u⟫_ℂ = star β * α + ⟪v₀, u₀⟫_ℂ := by
    conv_lhs => rw [hv_decomp, hu_decomp]
    have hv₀x : ⟪v₀, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxv₀, map_zero]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hx, hxu₀, hv₀x]
    norm_num
    ring
  have htwo_ab : 2 * (‖α‖ * ‖β‖) ≤ ‖⟪v, u⟫_ℂ‖ + (‖α‖ * ‖β‖ + ‖u₀‖ * ‖v₀‖) := by
    have hid : (2 : ℂ) * (star β * α) = ⟪v, u⟫_ℂ + (star β * α - ⟪v₀, u₀⟫_ℂ) := by
      rw [hvu_eq]; ring
    have hn1 : ‖(2 : ℂ) * (star β * α)‖ = 2 * (‖α‖ * ‖β‖) := by
      rw [norm_mul, norm_mul, norm_star, Complex.norm_ofNat]; ring
    have hn2 : ‖star β * α - ⟪v₀, u₀⟫_ℂ‖ ≤ ‖α‖ * ‖β‖ + ‖u₀‖ * ‖v₀‖ := by
      calc ‖star β * α - ⟪v₀, u₀⟫_ℂ‖
          ≤ ‖star β * α‖ + ‖⟪v₀, u₀⟫_ℂ‖ := norm_sub_le _ _
        _ ≤ ‖star β * α‖ + ‖v₀‖ * ‖u₀‖ := add_le_add le_rfl (norm_inner_le_norm v₀ u₀)
        _ = ‖α‖ * ‖β‖ + ‖u₀‖ * ‖v₀‖ := by rw [norm_mul, norm_star]; ring
    calc 2 * (‖α‖ * ‖β‖)
        = ‖(2 : ℂ) * (star β * α)‖ := hn1.symm
      _ = ‖⟪v, u⟫_ℂ + (star β * α - ⟪v₀, u₀⟫_ℂ)‖ := congrArg norm hid
      _ ≤ ‖⟪v, u⟫_ℂ‖ + ‖star β * α - ⟪v₀, u₀⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖⟪v, u⟫_ℂ‖ + (‖α‖ * ‖β‖ + ‖u₀‖ * ‖v₀‖) := add_le_add le_rfl hn2
  have hcs_2d : ‖α‖ * ‖β‖ + ‖u₀‖ * ‖v₀‖ ≤ ‖u‖ * ‖v‖ := by
    have hdiff : (‖u‖ * ‖v‖) ^ 2 - (‖α‖ * ‖β‖ + ‖u₀‖ * ‖v₀‖) ^ 2 =
        (‖α‖ * ‖v₀‖ - ‖β‖ * ‖u₀‖) ^ 2 := by rw [mul_pow, hu_sq, hv_sq]; ring
    have hsq_le : (‖α‖ * ‖β‖ + ‖u₀‖ * ‖v₀‖) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
      linarith [sq_nonneg (‖α‖ * ‖v₀‖ - ‖β‖ * ‖u₀‖)]
    exact (abs_le_of_sq_le_sq' hsq_le (mul_nonneg (norm_nonneg u) (norm_nonneg v))).2
  have hvx : ⟪v, x⟫_ℂ = star β := by rw [← inner_conj_symm]; rfl
  rw [hvx, norm_mul, norm_star]
  linarith

/-- Pointwise quadratic numerical-value inequality on `S^{2n-1}`:
`‖f_A(ξ)‖^2 ≤ (1 / 2) * (‖f_{A^2}(ξ)‖ + ‖Aξ‖ * ‖Aᴴξ‖)`. -/
theorem norm_rayleighFn_sq_le_half_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖rayleighFn n A ξ‖ ^ 2 ≤
      (1 / 2 : ℝ) *
        (‖rayleighFn n (A ^ 2) ξ‖ + ‖A.toEuclideanLin ξ.val‖ * ‖Aᴴ.toEuclideanLin ξ.val‖) := by
  have hx : ‖ξ.val‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  have hbuz := buzano_inequality ξ.val (A.toEuclideanLin ξ.val) (Aᴴ.toEuclideanLin ξ.val) hx
  have hvx : ⟪Aᴴ.toEuclideanLin ξ.val, ξ.val⟫_ℂ = rayleighFn n A ξ := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      rayleighFn_apply]
  have hvu : ⟪Aᴴ.toEuclideanLin ξ.val, A.toEuclideanLin ξ.val⟫_ℂ = rayleighFn n (A ^ 2) ξ := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      rayleighFn_apply, sq]
    have hmul : (A * A).toEuclideanLin = A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
      change Matrix.toLpLin 2 2 (A * A) = Matrix.toLpLin 2 2 A ∘ₗ Matrix.toLpLin 2 2 A
      rw [Matrix.toLpLin_mul_same]
    rw [hmul]; rfl
  rw [← rayleighFn_apply, hvx, hvu, norm_mul, ← sq] at hbuz
  exact hbuz

/-- Pointwise `2p`-power numerical-value inequality on `S^{2n-1}` for `1 ≤ p`:
`‖f_A(ξ)‖^{2p} ≤ (1 / 2) * (‖f_{A^2}(ξ)‖^p + ‖Aξ‖^p * ‖Aᴴξ‖^p)`. -/
theorem norm_rayleighFn_two_mul_rpow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {p : ℝ} (hp : 1 ≤ p) (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖rayleighFn n A ξ‖ ^ (2 * p) ≤
      (1 / 2 : ℝ) *
        (‖rayleighFn n (A ^ 2) ξ‖ ^ p +
          ‖A.toEuclideanLin ξ.val‖ ^ p * ‖Aᴴ.toEuclideanLin ξ.val‖ ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set a := ‖rayleighFn n (A ^ 2) ξ‖
  set b := ‖A.toEuclideanLin ξ.val‖ * ‖Aᴴ.toEuclideanLin ξ.val‖
  have ha_nn : 0 ≤ a := norm_nonneg _
  have hb_nn : 0 ≤ b := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq := norm_rayleighFn_sq_le_half_add A ξ
  have hmon : (‖rayleighFn n A ξ‖ ^ 2) ^ p ≤ ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ p :=
    Real.rpow_le_rpow (sq_nonneg _) (by linarith) hp_pos.le
  have hconv : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ p ≤
      (1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p := by
    simpa only [smul_eq_mul] using
      (convexOn_rpow hp).2 ha_nn hb_nn (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hlhs : ‖rayleighFn n A ξ‖ ^ (2 * p) = (‖rayleighFn n A ξ‖ ^ 2) ^ p := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
  have hbp : b ^ p = ‖A.toEuclideanLin ξ.val‖ ^ p * ‖Aᴴ.toEuclideanLin ξ.val‖ ^ p :=
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  rw [hlhs]
  linarith [hmon, hconv, hbp]

/-- Adjoint invariance `N'_p(Aᴴ) = N'_p(A)` of the unitarily invariant `Q`-norm `N'_p` when
`1 ≤ p`. -/
theorem normNqPrime_conjTranspose (n : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqPrime n p Aᴴ = normNqPrime n p A := by
  rw [← unitarilyInvariantSeminormNqPrime_toEuclideanLin n hp Aᴴ,
    ← unitarilyInvariantSeminormNqPrime_toEuclideanLin n hp A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact (unitarilyInvariantSeminormNqPrime n hp).map_eq_of_singularValues_eq
    (LinearMap.singularValues_adjoint A.toEuclideanLin)

/-- **Upper bound for `Φ'_{2p}` via `Q`-norms `N'_p`.** For any `A ∈ M_n(ℂ)` and `1 ≤ p`,
`Φ'_{2p}(A)^{2p} ≤ (1 / 2) * (Φ'_p(A^2)^p + N'_p(A)^{2p})`. -/
theorem phiPrime_two_mul_rpow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {p : ℝ} (hp : 1 ≤ p) :
    phiPrime n (2 * p) A ^ (2 * p) ≤
      (1 / 2 : ℝ) * (phiPrime n p (A ^ 2) ^ p + normNqPrime n p A ^ (2 * p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h2p_pos : 0 < 2 * p := mul_pos two_pos hp_pos
  set μ := complexSphereMeasure n
  let g : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ :=
    fun ξ ↦ ‖A.toEuclideanLin ξ.val‖ ^ p
  let h : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ :=
    fun ξ ↦ ‖Aᴴ.toEuclideanLin ξ.val‖ ^ p
  have hg_cont : Continuous g :=
    (continuous_norm.comp
      (A.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_subtype_val)).rpow_const
      fun _ ↦ Or.inr hp_pos.le
  have hh_cont : Continuous h :=
    (continuous_norm.comp
      (Aᴴ.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_subtype_val)).rpow_const
      fun _ ↦ Or.inr hp_pos.le
  have hray2p_int : Integrable (fun ξ ↦ ‖rayleighFn n A ξ‖ ^ (2 * p)) μ :=
    integrable_complexSphere_of_continuous_fn
      ((continuous_norm.comp (rayleighFn n A).continuous).rpow_const fun _ ↦ Or.inr h2p_pos.le)
  have hrayA2_int : Integrable (fun ξ ↦ ‖rayleighFn n (A ^ 2) ξ‖ ^ p) μ :=
    integrable_complexSphere_of_continuous_fn
      ((continuous_norm.comp (rayleighFn n (A ^ 2)).continuous).rpow_const
        fun _ ↦ Or.inr hp_pos.le)
  have hgh_int : Integrable (fun ξ ↦ g ξ * h ξ) μ :=
    integrable_complexSphere_of_continuous_fn (hg_cont.mul hh_cont)
  have hint_step1 :
      ∫ ξ, ‖rayleighFn n A ξ‖ ^ (2 * p) ∂μ ≤
        (1 / 2 : ℝ) * (∫ ξ, ‖rayleighFn n (A ^ 2) ξ‖ ^ p ∂μ + ∫ ξ, g ξ * h ξ ∂μ) := by
    have hrhs_int : Integrable
        (fun ξ ↦ (1 / 2 : ℝ) * (‖rayleighFn n (A ^ 2) ξ‖ ^ p + g ξ * h ξ)) μ :=
      (hrayA2_int.add hgh_int).const_mul (1 / 2 : ℝ)
    have hmono := integral_mono hray2p_int hrhs_int (norm_rayleighFn_two_mul_rpow_le A hp)
    rwa [integral_const_mul, integral_add hrayA2_int hgh_int] at hmono
  have hg_sq : ∫ ξ, g ξ ^ 2 ∂μ = normNqPrime n p A ^ (2 * p) := by
    rw [normNqPrime_rpow_eq n hp_pos A]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [g]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_comm p 2]
  have hh_sq : ∫ ξ, h ξ ^ 2 ∂μ = normNqPrime n p A ^ (2 * p) := by
    rw [← normNqPrime_conjTranspose n hp A, normNqPrime_rpow_eq n hp_pos Aᴴ]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [h]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_comm p 2]
  have hcs := integral_mul_le_sqrt_mul_sqrt hg_cont hh_cont
  rw [hg_sq, hh_sq, Real.mul_self_sqrt
    (Real.rpow_nonneg (normNqPrime_nonneg n p A) (2 * p))] at hcs
  rw [phiPrime_rpow_eq n h2p_pos A, phiPrime_rpow_eq n hp_pos (A ^ 2)]
  linarith

/-! ### Interpolation Upper Bound for `Φ'_p` on `p ∈ (2, 4)` -/

/-- Log-convexity / interpolation upper bound for `Φ'_p(A)` when `2 < p < 4`:
`Φ'_p(A) ≤ Φ'_2(A)^{4 / p - 1} * Φ'_4(A)^{2 - 4 / p}` for every `A ∈ M_n(ℂ)`. -/
theorem phiPrime_le_interp_two_four {n : ℕ} {p : ℝ} (hp2 : 2 < p) (hp4 : p < 4)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n p A ≤ phiPrime n 2 A ^ (4 / p - 1) * phiPrime n 4 A ^ (2 - 4 / p) := by
  have hp_pos : 0 < p := by linarith
  rcases eq_or_ne A 0 with rfl | hA
  · rw [phiPrime_zero n hp_pos]
    exact mul_nonneg (Real.rpow_nonneg (phiPrime_nonneg n 2 0) _)
      (Real.rpow_nonneg (phiPrime_nonneg n 4 0) _)
  · set μ := complexSphereMeasure n
    have hphi2_pos : 0 < phiPrime n 2 A :=
      lt_of_le_of_ne (phiPrime_nonneg n 2 A)
        (Ne.symm ((phiPrime_eq_zero_iff two_pos).not.mpr hA))
    have hphi4_pos : 0 < phiPrime n 4 A :=
      lt_of_le_of_ne (phiPrime_nonneg n 4 A)
        (Ne.symm ((phiPrime_eq_zero_iff (by norm_num)).not.mpr hA))
    set I₂ := ∫ ξ, ‖rayleighFn n A ξ‖ ^ (2 : ℝ) ∂μ
    set I₄ := ∫ ξ, ‖rayleighFn n A ξ‖ ^ (4 : ℝ) ∂μ
    have hI₂_eq : I₂ = phiPrime n 2 A ^ (2 : ℝ) := (phiPrime_rpow_eq n two_pos A).symm
    have hI₄_eq : I₄ = phiPrime n 4 A ^ (4 : ℝ) := (phiPrime_rpow_eq n (by norm_num) A).symm
    have hI₂_pos : 0 < I₂ := hI₂_eq ▸ Real.rpow_pos_of_pos hphi2_pos 2
    have hI₄_pos : 0 < I₄ := hI₄_eq ▸ Real.rpow_pos_of_pos hphi4_pos 4
    set θ : ℝ := (4 - p) / 2
    have hθ_pos : 0 < θ := by dsimp [θ]; linarith
    have h1θ_pos : 0 < 1 - θ := by dsimp [θ]; linarith
    have hdenom_pos : 0 < I₂ ^ θ * I₄ ^ (1 - θ) :=
      mul_pos (Real.rpow_pos_of_pos hI₂_pos θ) (Real.rpow_pos_of_pos hI₄_pos (1 - θ))
    have hpt : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖rayleighFn n A ξ‖ ^ p / (I₂ ^ θ * I₄ ^ (1 - θ)) ≤
          θ * (‖rayleighFn n A ξ‖ ^ (2 : ℝ) / I₂) +
            (1 - θ) * (‖rayleighFn n A ξ‖ ^ (4 : ℝ) / I₄) := by
      intro ξ
      set t := ‖rayleighFn n A ξ‖
      have ht_nn : 0 ≤ t := norm_nonneg _
      have ht_pow : (t ^ (2 : ℝ)) ^ θ * (t ^ (4 : ℝ)) ^ (1 - θ) = t ^ p := by
        rw [← Real.rpow_mul ht_nn, ← Real.rpow_mul ht_nn,
          ← Real.rpow_add' ht_nn (by dsimp [θ]; linarith)]
        congr 1; dsimp [θ]; ring
      have hdiv_rpow :
          (t ^ (2 : ℝ) / I₂) ^ θ * (t ^ (4 : ℝ) / I₄) ^ (1 - θ) =
            t ^ p / (I₂ ^ θ * I₄ ^ (1 - θ)) := by
        rw [Real.div_rpow (Real.rpow_nonneg ht_nn 2) hI₂_pos.le,
          Real.div_rpow (Real.rpow_nonneg ht_nn 4) hI₄_pos.le,
          div_mul_div_comm, ht_pow]
      rw [← hdiv_rpow]
      exact Real.geom_mean_le_arith_mean2_weighted hθ_pos.le h1θ_pos.le
        (div_nonneg (Real.rpow_nonneg ht_nn 2) hI₂_pos.le)
        (div_nonneg (Real.rpow_nonneg ht_nn 4) hI₄_pos.le) (add_sub_cancel θ 1)
    have hp_int : Integrable (fun ξ ↦ ‖rayleighFn n A ξ‖ ^ p) μ :=
      integrable_complexSphere_of_continuous_fn
        ((continuous_norm.comp (rayleighFn n A).continuous).rpow_const fun _ ↦ Or.inr hp_pos.le)
    have h2_int : Integrable (fun ξ ↦ ‖rayleighFn n A ξ‖ ^ (2 : ℝ)) μ :=
      integrable_complexSphere_of_continuous_fn
        ((continuous_norm.comp (rayleighFn n A).continuous).rpow_const
          fun _ ↦ Or.inr (by norm_num))
    have h4_int : Integrable (fun ξ ↦ ‖rayleighFn n A ξ‖ ^ (4 : ℝ)) μ :=
      integrable_complexSphere_of_continuous_fn
        ((continuous_norm.comp (rayleighFn n A).continuous).rpow_const
          fun _ ↦ Or.inr (by norm_num))
    have hrhs_int : Integrable
        (fun ξ ↦ θ * (‖rayleighFn n A ξ‖ ^ (2 : ℝ) / I₂) +
          (1 - θ) * (‖rayleighFn n A ξ‖ ^ (4 : ℝ) / I₄)) μ :=
      ((h2_int.div_const I₂).const_mul θ).add ((h4_int.div_const I₄).const_mul (1 - θ))
    have hint_le := integral_mono (hp_int.div_const (I₂ ^ θ * I₄ ^ (1 - θ))) hrhs_int hpt
    rw [integral_div,
      integral_add ((h2_int.div_const I₂).const_mul θ) ((h4_int.div_const I₄).const_mul (1 - θ)),
      integral_const_mul, integral_const_mul, integral_div, integral_div] at hint_le
    change (∫ ξ, ‖rayleighFn n A ξ‖ ^ p ∂μ) / (I₂ ^ θ * I₄ ^ (1 - θ)) ≤
      θ * (I₂ / I₂) + (1 - θ) * (I₄ / I₄) at hint_le
    rw [div_self hI₂_pos.ne', div_self hI₄_pos.ne'] at hint_le
    have hint_bound : ∫ ξ, ‖rayleighFn n A ξ‖ ^ p ∂μ ≤ I₂ ^ θ * I₄ ^ (1 - θ) :=
      (div_le_one hdenom_pos).mp (by linarith)
    have hrpow_le := Real.rpow_le_rpow
      (integral_nonneg fun ξ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      hint_bound (one_div_nonneg.mpr hp_pos.le)
    rw [← phiPrime_def n p A, hI₂_eq, hI₄_eq,
      Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg hphi2_pos.le 2) θ)
        (Real.rpow_nonneg (Real.rpow_nonneg hphi4_pos.le 4) (1 - θ)),
      ← Real.rpow_mul hphi2_pos.le, ← Real.rpow_mul hphi2_pos.le,
      ← Real.rpow_mul hphi4_pos.le, ← Real.rpow_mul hphi4_pos.le] at hrpow_le
    have hexp2 : 2 * θ * (1 / p) = 4 / p - 1 := by dsimp [θ]; field_simp [hp_pos.ne']
    have hexp4 : 4 * (1 - θ) * (1 / p) = 2 - 4 / p := by
      dsimp [θ]; field_simp [hp_pos.ne']; ring
    rwa [hexp2, hexp4] at hrpow_le

end Papers.arxiv_2106_03810

end
