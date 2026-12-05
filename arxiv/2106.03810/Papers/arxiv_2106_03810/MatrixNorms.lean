module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. A. Issa, B. Mourad, H. Abbass, "New
   applications to combinatorics and invariant matrix norms of an integral representation of
   natural powers of the numerical values", arXiv:2106.03810 (v1),
   https://arxiv.org/abs/2106.03810. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidtNorm
public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2106_03810.SphereRayleigh

import PaperLib.Analysis.InnerProductSpace.SymmetricPowerHilbert
import PaperLib.Analysis.Matrix.ThompsonTriangle
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Matrix `N_q`, `N_q^{(p)}`, `N'_q` Norms and Integral Operator `T_{A,k}`

Core definitions and APIs for the unitarily invariant norm families `N_q`, `N_q^{(p)}`, the
`Q`-norm family `N'_q = N_q^{(2)}`, and the Hilbert–Schmidt integral operator `T_{A,k}` on
`L^2(S^{2n-1})` for `arXiv:2106.03810v1`.

## Main declarations

- `normNq`, `normNq_nat_pow_eq_trace_symm`, `normNq_eq_zero_iff`.
- `normNqP`, `normNqP_eq_integral_re_inner`, `normNqP_eq_integral_norm`.
- `normNqPrime`, `normNqPrime_eq_integral`.
- `integralKernelFun`, `integralKernelLp`, `integralOpTA`, `coeFn_integralOpTA`,
  `hilbertSchmidtNorm_sq_integralOpTA`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.03810v1`).

## Formalization Notes

None in these definitions; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder ComplexStarModule ENNReal
open scoped TensorProduct

namespace Papers.arxiv_2106_03810

/-! ### Private Matrix Positivity & Functional Calculus Helpers -/

private lemma cfc_abs_rpow_half_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {p : ℝ} (hp : 0 < p) :
    ((CFC.abs A) ^ (p / 2))ᴴ * ((CFC.abs A) ^ (p / 2)) = (CFC.abs A) ^ p := by
  have hnn : 0 ≤ CFC.abs A := CFC.abs_nonneg A
  have hpsd : ((CFC.abs A) ^ (p / 2)).PosSemidef := Matrix.posSemidef_rpow (CFC.abs A) (p / 2)
  rw [hpsd.isHermitian.eq, CFC.rpow_eq_cfc_real hnn, CFC.rpow_eq_cfc_real hnn,
    ← cfc_mul (fun t : ℝ ↦ t ^ (p / 2)) (fun t : ℝ ↦ t ^ (p / 2)) (CFC.abs A)]
  refine cfc_congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hnn ht
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [Real.zero_rpow (half_pos hp).ne', mul_zero, Real.zero_rpow hp.ne']
  · rw [← Real.rpow_add ht_pos, add_halves]

private lemma cfc_abs_half_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ((CFC.abs A) ^ (1 / 2 : ℝ))ᴴ * ((CFC.abs A) ^ (1 / 2 : ℝ)) = CFC.abs A := by
  have h := cfc_abs_rpow_half_mul_self A one_pos
  rwa [CFC.rpow_one _ (CFC.abs_nonneg A)] at h

private lemma re_inner_posSemidef_nonneg {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosSemidef) (x : EuclideanSpace ℂ (Fin n)) :
    0 ≤ RCLike.re ⟪x, B.toEuclideanLin x⟫_ℂ := by
  have hpos : LinearMap.IsPositive B.toEuclideanLin := Matrix.isPositive_toEuclideanLin_iff.mpr hB
  rw [← inner_conj_symm, RCLike.conj_re]
  exact hpos.re_inner_nonneg_left x

private lemma inner_posSemidef_eq_ofReal_re {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosSemidef) (x : EuclideanSpace ℂ (Fin n)) :
    ⟪x, B.toEuclideanLin x⟫_ℂ = (RCLike.re ⟪x, B.toEuclideanLin x⟫_ℂ : ℂ) := by
  have hpos : LinearMap.IsPositive B.toEuclideanLin := Matrix.isPositive_toEuclideanLin_iff.mpr hB
  have hconj : starRingEnd ℂ ⟪x, B.toEuclideanLin x⟫_ℂ = ⟪x, B.toEuclideanLin x⟫_ℂ := by
    rw [inner_conj_symm]
    exact hpos.isSymmetric x x
  have him : (⟪x, B.toEuclideanLin x⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext rfl (by simp [him])

private lemma norm_toEuclideanLin_sq_eq_re_inner {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    ‖M.toEuclideanLin x‖ ^ 2 = RCLike.re ⟪x, (Mᴴ * M).toEuclideanLin x⟫_ℂ := by
  have hinner : ((‖M.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) =
      ⟪x, (Mᴴ * M).toEuclideanLin x⟫_ℂ := by
    have hns : ((‖M.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) =
        ⟪M.toEuclideanLin x, M.toEuclideanLin x⟫_ℂ := by
      exact_mod_cast (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (M.toEuclideanLin x)).symm
    rw [hns]
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one]
      using M.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℂ) x
  have hre := congrArg Complex.re hinner
  simpa only [Complex.ofReal_re, RCLike.re_to_complex] using hre

/-! ### Unitarily Invariant Norms `N_q`, `N_q^{(p)}`, and `N'_q` -/

/-- The family of unitarily invariant norms `N_q(A) = (∫ ‖|A|^{1/2} ξ‖_2^{2q} dσ(ξ))^{1/q}`
on `Matrix (Fin n) (Fin n) ℂ` for `q ≥ 1`. -/
def normNq (n : ℕ) (q : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (∫ ξ, ‖((CFC.abs A) ^ (1 / 2 : ℝ)).toEuclideanLin ξ.val‖ ^ (2 * q)
    ∂(complexSphereMeasure n)) ^ (1 / q)

/-- Definitional expansion of `normNq`. -/
theorem normNq_def (n : ℕ) (q : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    normNq n q A =
      (∫ ξ, ‖((CFC.abs A) ^ (1 / 2 : ℝ)).toEuclideanLin ξ.val‖ ^ (2 * q)
        ∂(complexSphereMeasure n)) ^ (1 / q) :=
  rfl

/-- Nonnegativity of `normNq`. -/
theorem normNq_nonneg (n : ℕ) (q : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ normNq n q A :=
  Real.rpow_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) (2 * q)) (1 / q)

/-- Value of `normNq` at zero for `0 < q`. -/
@[simp]
theorem normNq_zero (n : ℕ) {q : ℝ} (hq : 0 < q) : normNq n q 0 = 0 := by
  rw [normNq_def, CFC.abs_zero, ← CFC.rpow_eq_pow, CFC.zero_rpow (by norm_num), one_div]
  simp [Real.zero_rpow (mul_pos two_pos hq).ne', Real.zero_rpow (inv_pos.mpr hq).ne']

/-- Power identity `(normNq n q A) ^ q = ∫ ‖|A|^{1/2} ξ‖^{2q} dσ` for `0 < q`. -/
theorem normNq_rpow_eq (n : ℕ) {q : ℝ} (hq : 0 < q) (A : Matrix (Fin n) (Fin n) ℂ) :
    normNq n q A ^ q =
      ∫ ξ, ‖((CFC.abs A) ^ (1 / 2 : ℝ)).toEuclideanLin ξ.val‖ ^ (2 * q)
        ∂(complexSphereMeasure n) := by
  set I := ∫ ξ, ‖((CFC.abs A) ^ (1 / 2 : ℝ)).toEuclideanLin ξ.val‖ ^ (2 * q)
    ∂(complexSphereMeasure n)
  have hI : 0 ≤ I :=
    integral_nonneg fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      Real.rpow_nonneg (norm_nonneg _) (2 * q)
  change (I ^ (1 / q)) ^ q = I
  rw [one_div]
  exact Real.rpow_inv_rpow hI hq.ne'

/-- Rayleigh identity `N_q(A) = (∫ (Re ⟨ξ, |A| ξ⟩)^q dσ)^{1/q}`. -/
theorem normNq_eq_integral_re_inner (n : ℕ) (q : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    normNq n q A =
      (∫ ξ, (RCLike.re ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ) ^ q
        ∂(complexSphereMeasure n)) ^ (1 / q) := by
  rw [normNq_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have hsq : ‖((CFC.abs A) ^ (1 / 2 : ℝ)).toEuclideanLin ξ.val‖ ^ 2 =
      RCLike.re ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ := by
    rw [norm_toEuclideanLin_sq_eq_re_inner, cfc_abs_half_mul_self]
  rw [← hsq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]

/-- Trace formula `c_{n,k} N_k(A)^k = Re tr(∨^k |A|)` for `0 < n` and `0 < k`. -/
theorem normNq_nat_pow_eq_trace_symm {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (sphereNormConst n k : ℝ) * normNq n (k : ℝ) A ^ k =
      RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
        (SymmetricPower.map (ι := Fin k) (CFC.abs A).toEuclideanLin)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpow : normNq n (k : ℝ) A ^ k =
      ∫ ξ, (RCLike.re ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ) ^ k
        ∂(complexSphereMeasure n) := by
    have hr := congrArg (· ^ (k : ℝ)) (normNq_eq_integral_re_inner n (k : ℝ) A)
    rw [one_div, Real.rpow_inv_rpow
      (integral_nonneg fun _ ↦
        Real.rpow_nonneg (re_inner_posSemidef_nonneg (Matrix.posSemidef_abs A) _) _)
      hk_pos.ne', Real.rpow_natCast] at hr
    rw [hr]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [Real.rpow_natCast]
  rw [hpow]
  have hint := congrArg Complex.re
    (integral_complexSphere_rayleigh_pow_eq_trace_symm hn (CFC.abs A) k)
  have hcho_ne : (sphereNormConst n k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sphereNormConst_pos hn k).ne'
  have h_re_int :
      Complex.re (∫ ξ, ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ ^ k
        ∂(complexSphereMeasure n)) =
      ∫ ξ, (RCLike.re ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ) ^ k
        ∂(complexSphereMeasure n) := by
    have heq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (((RCLike.re ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ) ^ k : ℝ) : ℂ)) =
        fun ξ ↦ ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ ^ k := by
      ext ξ
      rw [Complex.ofReal_pow]
      congr 1
      exact (inner_posSemidef_eq_ofReal_re (Matrix.posSemidef_abs A) ξ.val).symm
    rw [← heq, integral_complex_ofReal, Complex.ofReal_re]
  rw [h_re_int] at hint
  have hcho_eq : (Nat.choose (n + k - 1) k : ℂ)⁻¹ =
      (((sphereNormConst n k : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [sphereNormConst_def]
    push_cast
    rfl
  rw [hcho_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hint
  rw [hint, ← mul_assoc, mul_inv_cancel₀ hcho_ne, one_mul]
  rfl

/-- Scalar homogeneity `N_q(c • A) = ‖c‖ * N_q(A)` for `0 < q`. -/
theorem normNq_smul (n : ℕ) {q : ℝ} (hq : 0 < q) (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    normNq n q (c • A) = ‖c‖ * normNq n q A := by
  have habs_smul : CFC.abs (c • A) = ‖c‖ • CFC.abs A := by
    have hsm : star (c • A) * (c • A) = (‖c‖ • CFC.abs A) * (‖c‖ • CFC.abs A) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
        Matrix.abs_mul_self]
      have hz : star c * c = ((‖c‖ * ‖c‖ : ℝ) : ℂ) := by
        simp [RCLike.conj_mul, sq]
      ext i j
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, hz]
    rw [CFC.abs, hsm]
    exact CFC.sqrt_mul_self _ ((Matrix.posSemidef_abs A).smul (norm_nonneg c)).nonneg
  rw [normNq_eq_integral_re_inner n q, normNq_eq_integral_re_inner n q, habs_smul]
  have hint : (∫ ξ, (RCLike.re ⟪ξ.val, (‖c‖ • CFC.abs A).toEuclideanLin ξ.val⟫_ℂ) ^ q
      ∂(complexSphereMeasure n)) =
      ‖c‖ ^ q * ∫ ξ, (RCLike.re ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ) ^ q
        ∂(complexSphereMeasure n) := by
    have heq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (RCLike.re ⟪ξ.val, (‖c‖ • CFC.abs A).toEuclideanLin ξ.val⟫_ℂ) ^ q) =
        fun ξ ↦ ‖c‖ ^ q * (RCLike.re ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ) ^ q := by
      ext ξ
      have hlin : (‖c‖ • CFC.abs A).toEuclideanLin ξ.val =
          (‖c‖ : ℂ) • (CFC.abs A).toEuclideanLin ξ.val := by
        ext i
        change ((‖c‖ • CFC.abs A) *ᵥ ξ.val.ofLp) i = (‖c‖ : ℂ) * (CFC.abs A *ᵥ ξ.val.ofLp) i
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Complex.real_smul,
          Finset.mul_sum, mul_assoc]
      rw [hlin, inner_smul_right, show RCLike.re ((‖c‖ : ℂ) * ⟪ξ.val, (CFC.abs A).toEuclideanLin
        ξ.val⟫_ℂ) = ‖c‖ * RCLike.re ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ by
        simp [RCLike.re_to_complex]]
      exact Real.mul_rpow (norm_nonneg c) (re_inner_posSemidef_nonneg (Matrix.posSemidef_abs A) _)
    rw [heq, integral_const_mul]
  rw [hint, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) q)
      (integral_nonneg fun _ ↦
        Real.rpow_nonneg (re_inner_posSemidef_nonneg (Matrix.posSemidef_abs A) _) q),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Left unitary invariance `N_q(U * A) = N_q(A)`. -/
theorem normNq_unitary_mul {n : ℕ} (q : ℝ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    normNq n q ((U : Matrix (Fin n) (Fin n) ℂ) * A) = normNq n q A := by
  rw [normNq_def, normNq_def, Matrix.abs_unitary_mul U A]

/-- Right unitary invariance `N_q(A * V) = N_q(A)` for `0 < q`. -/
theorem normNq_mul_unitary {n : ℕ} {q : ℝ} (hq : 0 < q) (A : Matrix (Fin n) (Fin n) ℂ)
    (V : Matrix.unitaryGroup (Fin n) ℂ) :
    normNq n q (A * (V : Matrix (Fin n) (Fin n) ℂ)) = normNq n q A := by
  rw [normNq_eq_integral_re_inner n q, normNq_eq_integral_re_inner n q,
    Matrix.abs_mul_unitary A V]
  have heq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      (RCLike.re ⟪ξ.val, ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ * CFC.abs A *
        (V : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin ξ.val⟫_ℂ) ^ q) =
      fun ξ ↦ (RCLike.re ⟪(unitarySphere V ξ).val,
        (CFC.abs A).toEuclideanLin (unitarySphere V ξ).val⟫_ℂ) ^ q := by
    ext ξ
    congr 2
    have hmul :
        ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ * CFC.abs A *
            (V : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin ξ.val =
          ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ).toEuclideanLin
            ((CFC.abs A).toEuclideanLin ((V : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin ξ.val)) := by
      have h1 :
          ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ * CFC.abs A *
              (V : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin =
            ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ).toEuclideanLin ∘ₗ
              ((CFC.abs A).toEuclideanLin ∘ₗ (V : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin) := by
        rw [Matrix.mul_assoc]
        change Matrix.toLpLin 2 2 _ =
          Matrix.toLpLin 2 2 _ ∘ₗ (Matrix.toLpLin 2 2 (CFC.abs A) ∘ₗ Matrix.toLpLin 2 2 _)
        rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
      rw [h1]
      rfl
    rw [hmul, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_conjTranspose]
    have hV : ((V : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin ξ.val) =
        (unitarySphere V ξ).val := by
      rw [unitarySphere_val]
      ext i
      rfl
    rw [hV]
  rw [heq]
  have hmeas : AEStronglyMeasurable
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (RCLike.re ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ) ^ q)
      ((complexSphereMeasure n).map (unitarySphere V)) :=
    ((Continuous.rpow_const (RCLike.continuous_re.comp (Continuous.inner continuous_subtype_val
      ((CFC.abs A).toEuclideanLin.continuous_of_finiteDimensional.comp continuous_subtype_val)))
      fun _ ↦ Or.inr hq.le).measurable).aestronglyMeasurable
  have himg := integral_map (unitarySphere_continuous V).aemeasurable hmeas
  rw [map_unitarySphere_complexSphereMeasure V] at himg
  rw [himg]

/-- Definiteness `N_q(A) = 0 ↔ A = 0` for `0 < q`. -/
theorem normNq_eq_zero_iff {n : ℕ} {q : ℝ} (hq : 0 < q)
    {A : Matrix (Fin n) (Fin n) ℂ} :
    normNq n q A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ normNq_zero n hq⟩
  have hint0 : ∫ ξ, (RCLike.re ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ) ^ q
      ∂(complexSphereMeasure n) = 0 := by
    have hr := congrArg (· ^ q) (normNq_eq_integral_re_inner n q A)
    rw [h, Real.zero_rpow hq.ne', one_div, Real.rpow_inv_rpow
      (integral_nonneg fun _ ↦
        Real.rpow_nonneg (re_inner_posSemidef_nonneg (Matrix.posSemidef_abs A) _) _)
      hq.ne'] at hr
    exact hr.symm
  have hcont : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      (RCLike.re ⟪ξ.val, (CFC.abs A).toEuclideanLin ξ.val⟫_ℂ) ^ q) :=
    (RCLike.continuous_re.comp (Continuous.inner continuous_subtype_val
      ((CFC.abs A).toEuclideanLin.continuous_of_finiteDimensional.comp
        continuous_subtype_val))).rpow_const fun _ ↦ Or.inr hq.le
  have hall := eq_zero_of_complexSphere_ae_zero_of_continuous
    (fun _ ↦ Real.rpow_nonneg (re_inner_posSemidef_nonneg (Matrix.posSemidef_abs A) _) q)
    hcont hint0
  have hray0 : rayleighFn n (CFC.abs A) = 0 := by
    ext ξ
    have hξ := hall ξ
    rw [Real.rpow_eq_zero (re_inner_posSemidef_nonneg (Matrix.posSemidef_abs A) _) hq.ne'] at hξ
    rw [rayleighFn_apply, inner_posSemidef_eq_ofReal_re (Matrix.posSemidef_abs A) ξ.val, hξ]
    simp
  have habs0 : CFC.abs A = 0 := rayleighFn_eq_zero_iff.mp hray0
  exact (Matrix.schattenNorm_eq_zero_iff (p := 1) one_pos).mp <| by
    rw [Matrix.schattenNorm_eq_re_trace_rpow, habs0, CFC.rpow_one _ le_rfl]
    simp

/-- Two-parameter unitarily invariant norm `N_q^{(p)}(A) = (N_q(|A|^p))^{1/p}`. -/
def normNqP (n : ℕ) (q p : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  normNq n q ((CFC.abs A) ^ p) ^ (1 / p)

/-- Definitional expansion of `normNqP`. -/
theorem normNqP_def (n : ℕ) (q p : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqP n q p A = normNq n q ((CFC.abs A) ^ p) ^ (1 / p) :=
  rfl

/-- Nonnegativity of `normNqP`. -/
theorem normNqP_nonneg (n : ℕ) (q p : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ normNqP n q p A :=
  Real.rpow_nonneg (normNq_nonneg n q ((CFC.abs A) ^ p)) (1 / p)

/-- Value of `normNqP` at `0` for `0 < q` and `0 < p`. -/
@[simp]
theorem normNqP_zero (n : ℕ) {q p : ℝ} (hq : 0 < q) (hp : 0 < p) :
    normNqP n q p 0 = 0 := by
  rw [normNqP_def, CFC.abs_zero, ← CFC.rpow_eq_pow, CFC.zero_rpow hp.ne',
    normNq_zero n hq, one_div, Real.zero_rpow (inv_pos.mpr hp).ne']

/-- Integral Rayleigh formula `N_q^{(p)}(A) = (∫ (Re ⟨ξ, |A|^p ξ⟩)^q dσ)^{1/(pq)}`. -/
theorem normNqP_eq_integral_re_inner (n : ℕ) (q p : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqP n q p A =
      (∫ ξ, (RCLike.re ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ) ^ q
        ∂(complexSphereMeasure n)) ^ (1 / (p * q)) := by
  have hB : ((CFC.abs A) ^ p).PosSemidef := Matrix.posSemidef_rpow (CFC.abs A) p
  have habs : CFC.abs ((CFC.abs A) ^ p) = (CFC.abs A) ^ p := Matrix.abs_of_posSemidef hB
  rw [normNqP_def, normNq_eq_integral_re_inner n q, habs,
    ← Real.rpow_mul (integral_nonneg fun _ ↦
      Real.rpow_nonneg (re_inner_posSemidef_nonneg hB _) q)]
  congr 1
  rw [one_div, one_div, one_div, mul_inv]
  ring

/-- Integral vector-norm formula `N_q^{(p)}(A) = (∫ ‖|A|^{p/2} ξ‖^{2q} dσ)^{1/(pq)}` for
`0 < p`. -/
theorem normNqP_eq_integral_norm (n : ℕ) (q : ℝ) {p : ℝ} (hp : 0 < p)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqP n q p A =
      (∫ ξ, ‖((CFC.abs A) ^ (p / 2)).toEuclideanLin ξ.val‖ ^ (2 * q)
        ∂(complexSphereMeasure n)) ^ (1 / (p * q)) := by
  rw [normNqP_eq_integral_re_inner n q p A]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have hsq : ‖((CFC.abs A) ^ (p / 2)).toEuclideanLin ξ.val‖ ^ 2 =
      RCLike.re ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ := by
    rw [norm_toEuclideanLin_sq_eq_re_inner, cfc_abs_rpow_half_mul_self A hp]
  rw [← hsq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]

/-- Power identity `N_q^{(p)}(A)^{pq} = ∫ (Re ⟨ξ, |A|^p ξ⟩)^q dσ` for `0 < q, p`. -/
theorem normNqP_rpow_mul_eq (n : ℕ) {q p : ℝ} (hq : 0 < q) (hp : 0 < p)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqP n q p A ^ (p * q) =
      ∫ ξ, (RCLike.re ⟪ξ.val, ((CFC.abs A) ^ p).toEuclideanLin ξ.val⟫_ℂ) ^ q
        ∂(complexSphereMeasure n) := by
  have hB : ((CFC.abs A) ^ p).PosSemidef := Matrix.posSemidef_rpow (CFC.abs A) p
  rw [normNqP_eq_integral_re_inner n q p A, one_div]
  exact Real.rpow_inv_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (re_inner_posSemidef_nonneg hB _) q)
    (mul_pos hp hq).ne'

/-- Left unitary invariance `N_q^{(p)}(U * A) = N_q^{(p)}(A)`. -/
theorem normNqP_unitary_mul {n : ℕ} (q p : ℝ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqP n q p ((U : Matrix (Fin n) (Fin n) ℂ) * A) = normNqP n q p A := by
  rw [normNqP_def, normNqP_def, Matrix.abs_unitary_mul U A]

/-- Right unitary invariance `N_q^{(p)}(A * V) = N_q^{(p)}(A)` for `0 < q`. -/
theorem normNqP_mul_unitary {n : ℕ} {q : ℝ} (hq : 0 < q) (p : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    normNqP n q p (A * (V : Matrix (Fin n) (Fin n) ℂ)) = normNqP n q p A := by
  rw [normNqP_def, normNqP_def, Matrix.abs_mul_unitary A V, Matrix.rpow_conj_unitary V]
  have h1 : (V : Matrix (Fin n) (Fin n) ℂ)ᴴ * (CFC.abs A) ^ p * (V : Matrix (Fin n) (Fin n) ℂ) =
      ((star V : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        (CFC.abs A) ^ p * (V : Matrix (Fin n) (Fin n) ℂ) := by
    simp [Matrix.star_eq_conjTranspose]
  rw [h1, Matrix.mul_assoc, normNq_unitary_mul q (star V), normNq_mul_unitary hq _ V]

/-- Definiteness `N_q^{(p)}(A) = 0 ↔ A = 0` for `0 < q`, `0 < p`. -/
theorem normNqP_eq_zero_iff {n : ℕ} {q p : ℝ} (hq : 0 < q) (hp : 0 < p)
    {A : Matrix (Fin n) (Fin n) ℂ} :
    normNqP n q p A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ normNqP_zero n hq hp⟩
  rw [normNqP_def, one_div, Real.rpow_eq_zero (normNq_nonneg n q _) (inv_pos.mpr hp).ne',
    normNq_eq_zero_iff hq] at h
  exact (Matrix.schattenNorm_eq_zero_iff (p := p) hp).mp <| by
    rw [Matrix.schattenNorm_eq_re_trace_rpow, h, one_div]
    simp [Real.zero_rpow (inv_pos.mpr hp).ne']

/-- The family of `Q`-norms `N'_q(A) = N_q^{(2)}(A) = (∫ ‖Aξ‖_2^{2q} dσ)^{1/(2q)}`. -/
def normNqPrime (n : ℕ) (q : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  normNqP n q 2 A

/-- Definitional expansion of `normNqPrime`. -/
theorem normNqPrime_def (n : ℕ) (q : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqPrime n q A = normNqP n q 2 A :=
  rfl

/-- Nonnegativity of `normNqPrime`. -/
theorem normNqPrime_nonneg (n : ℕ) (q : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ normNqPrime n q A :=
  normNqP_nonneg n q 2 A

/-- Value of `normNqPrime` at `0` for `0 < q`. -/
@[simp]
theorem normNqPrime_zero (n : ℕ) {q : ℝ} (hq : 0 < q) : normNqPrime n q 0 = 0 :=
  normNqP_zero n hq two_pos

/-- Integral identity `N'_q(A) = (∫ ‖Aξ‖_2^{2q} dσ)^{1/(2q)}`. -/
theorem normNqPrime_eq_integral (n : ℕ) (q : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqPrime n q A =
      (∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * q) ∂(complexSphereMeasure n)) ^ (1 / (2 * q)) := by
  rw [normNqPrime_def, normNqP_eq_integral_norm n q two_pos A]
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [h1, CFC.rpow_one _ (CFC.abs_nonneg A)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [Matrix.norm_toEuclideanLin_abs A ξ.val]

/-- Power identity `N'_q(A)^{2q} = ∫ ‖Aξ‖_2^{2q} dσ` for `0 < q`. -/
theorem normNqPrime_rpow_eq (n : ℕ) {q : ℝ} (hq : 0 < q) (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqPrime n q A ^ (2 * q) =
      ∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * q) ∂(complexSphereMeasure n) := by
  set I := ∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * q) ∂(complexSphereMeasure n)
  have hI : 0 ≤ I :=
    integral_nonneg fun ξ ↦ Real.rpow_nonneg (norm_nonneg (A.toEuclideanLin ξ.val)) (2 * q)
  rw [normNqPrime_eq_integral n q A, one_div]
  exact Real.rpow_inv_rpow hI (mul_pos two_pos hq).ne'

/-- Left unitary invariance of `normNqPrime`. -/
theorem normNqPrime_unitary_mul {n : ℕ} (q : ℝ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqPrime n q ((U : Matrix (Fin n) (Fin n) ℂ) * A) = normNqPrime n q A :=
  normNqP_unitary_mul q 2 U A

/-- Right unitary invariance of `normNqPrime` for `0 < q`. -/
theorem normNqPrime_mul_unitary {n : ℕ} {q : ℝ} (hq : 0 < q)
    (A : Matrix (Fin n) (Fin n) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    normNqPrime n q (A * (V : Matrix (Fin n) (Fin n) ℂ)) = normNqPrime n q A :=
  normNqP_mul_unitary hq 2 A V

/-- Definiteness of `normNqPrime` for `0 < q`. -/
theorem normNqPrime_eq_zero_iff {n : ℕ} {q : ℝ} (hq : 0 < q)
    {A : Matrix (Fin n) (Fin n) ℂ} :
    normNqPrime n q A = 0 ↔ A = 0 :=
  normNqP_eq_zero_iff hq two_pos

/-! ### Integral Operator `T_{A,k}` on `L²(S^{2n-1})` -/

/-- Integral kernel `(μ, ξ) ↦ ⟨Aξ, μ⟩^k = ⟪μ.val, A.toEuclideanLin ξ.val⟫_ℂ^k` on
`S^{2n-1} × S^{2n-1}`, ordered so that `MeasureTheory.hilbertSchmidtIntegralCLM` integrates over
`ξ = p.2` to give `(T_{A,k} f)(μ) = ∫ ⟨Aξ, μ⟩^k f(ξ) dσ(ξ)`. -/
def integralKernelFun (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ :=
  fun p ↦ ⟪p.1.val, A.toEuclideanLin p.2.val⟫_ℂ ^ k

/-- Definitional expansion of `integralKernelFun`. -/
theorem integralKernelFun_def (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    integralKernelFun n k A = fun p ↦ ⟪p.1.val, A.toEuclideanLin p.2.val⟫_ℂ ^ k :=
  rfl

/-- Evaluation of `integralKernelFun` at `(μ, ξ)`. -/
@[simp, grind =]
theorem integralKernelFun_apply (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (μ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    integralKernelFun n k A (μ, ξ) = ⟪μ.val, A.toEuclideanLin ξ.val⟫_ℂ ^ k :=
  rfl

/-- Continuity and `L^2` integrability of `integralKernelFun n k A`. -/
theorem integralKernelFun_memLp (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    MemLp (integralKernelFun n k A) 2
      ((complexSphereMeasure n).prod (complexSphereMeasure n)) := by
  have hcont : Continuous (integralKernelFun n k A) :=
    Continuous.pow (Continuous.inner (continuous_subtype_val.comp continuous_fst)
      (A.toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp continuous_snd))) k
  exact hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The `L^2(S^{2n-1} × S^{2n-1})` kernel class associated to `integralKernelFun n k A`. -/
def integralKernelLp (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Lp ℂ 2 ((complexSphereMeasure n).prod (complexSphereMeasure n)) :=
  (integralKernelFun_memLp n k A).toLp (integralKernelFun n k A)

/-- Definitional expansion of `integralKernelLp`. -/
theorem integralKernelLp_def (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    integralKernelLp n k A = (integralKernelFun_memLp n k A).toLp (integralKernelFun n k A) :=
  rfl

/-- The Hilbert–Schmidt integral operator `T_{A,k}` on `L^2(S^{2n-1})`. -/
def integralOpTA (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Lp ℂ 2 (complexSphereMeasure n) →L[ℂ] Lp ℂ 2 (complexSphereMeasure n) :=
  MeasureTheory.hilbertSchmidtIntegralCLM (integralKernelLp n k A)

/-- Definitional expansion of `integralOpTA`. -/
theorem integralOpTA_def (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    integralOpTA n k A = MeasureTheory.hilbertSchmidtIntegralCLM (integralKernelLp n k A) :=
  rfl

/-- Almost-everywhere action of `integralOpTA`:
`(T_{A,k} f)(μ) = ∫ ⟨Aξ, μ⟩^k f(ξ) dσ(ξ)` for `σ`-a.e. `μ ∈ S^{2n-1}`. -/
theorem coeFn_integralOpTA (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (f : Lp ℂ 2 (complexSphereMeasure n)) :
    ∀ᵐ μ ∂(complexSphereMeasure n),
      integralOpTA n k A f μ =
        ∫ ξ, ⟪μ.val, A.toEuclideanLin ξ.val⟫_ℂ ^ k * f ξ ∂(complexSphereMeasure n) := by
  have hker_ae : ∀ᵐ μ ∂(complexSphereMeasure n), ∀ᵐ ξ ∂(complexSphereMeasure n),
      integralKernelLp n k A (μ, ξ) = integralKernelFun n k A (μ, ξ) :=
    Measure.ae_ae_of_ae_prod (integralKernelFun_memLp n k A).coeFn_toLp
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM (integralKernelLp n k A) f,
    hker_ae] with μ hμ hker
  rw [integralOpTA_def, hμ]
  refine integral_congr_ae ?_
  filter_upwards [hker] with ξ hξ
  rw [hξ, integralKernelFun_apply]

/-- Exact Hilbert–Schmidt norm square identity:
`‖T_{A,k}‖_{(2)}^2 = ∫_{S^{2n-1}} ∫_{S^{2n-1}} |⟨Aξ, μ⟩|^{2k} dσ(μ) dσ(ξ)`. -/
theorem hilbertSchmidtNorm_sq_integralOpTA (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (integralOpTA n k A).hilbertSchmidtNorm ^ 2 =
      ∫ ξ, ∫ μ, ‖⟪μ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k)
        ∂(complexSphereMeasure n) ∂(complexSphereMeasure n) := by
  have : IsSeparable (complexSphereMeasure n) :=
    isSeparable_of_sigmaFinite (complexSphereMeasure n)
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 (complexSphereMeasure n)) := inferInstance
  rw [integralOpTA_def, MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq]
  have hcont : Continuous (fun p ↦ ‖integralKernelFun n k A p‖ ^ 2) :=
    Continuous.pow (continuous_norm.comp (Continuous.pow
      (Continuous.inner (continuous_subtype_val.comp continuous_fst)
        (A.toEuclideanLin.continuous_of_finiteDimensional.comp
          (continuous_subtype_val.comp continuous_snd))) k)) 2
  have hint_prod : Integrable (fun p ↦ ‖integralKernelFun n k A p‖ ^ 2)
      ((complexSphereMeasure n).prod (complexSphereMeasure n)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm_sq : ‖integralKernelLp n k A‖ ^ 2 =
      ∫ p, ‖integralKernelFun n k A p‖ ^ 2
        ∂((complexSphereMeasure n).prod (complexSphereMeasure n)) := by
    rw [Lp.norm_def, integralKernelLp_def]
    have heLp : eLpNorm ((integralKernelFun_memLp n k A).toLp (integralKernelFun n k A)) 2
        ((complexSphereMeasure n).prod (complexSphereMeasure n)) =
        eLpNorm (integralKernelFun n k A) 2
          ((complexSphereMeasure n).prod (complexSphereMeasure n)) :=
      eLpNorm_congr_ae (integralKernelFun_memLp n k A).coeFn_toLp
    rw [heLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (integralKernelFun_memLp n k A).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hlint : (∫⁻ p, ‖integralKernelFun n k A p‖ₑ ^ (2 : ℝ)
        ∂((complexSphereMeasure n).prod (complexSphereMeasure n))) =
        ENNReal.ofReal (∫ p, ‖integralKernelFun n k A p‖ ^ 2
          ∂((complexSphereMeasure n).prod (complexSphereMeasure n))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun p ↦ ?_
      rw [← ofReal_norm (integralKernelFun n k A p),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
    set I := ∫ p, ‖integralKernelFun n k A p‖ ^ 2
      ∂((complexSphereMeasure n).prod (complexSphereMeasure n))
    have hI : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg hI (by norm_num),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hI _),
      ← Real.rpow_natCast, ← Real.rpow_mul hI, Nat.cast_ofNat]
    norm_num
  rw [hnorm_sq, MeasureTheory.integral_prod_symm _ hint_prod]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  refine integral_congr_ae (ae_of_all _ fun μ ↦ ?_)
  simp [integralKernelFun_apply, pow_mul, mul_comm]

end Papers.arxiv_2106_03810

end
