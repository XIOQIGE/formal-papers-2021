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

public import PaperLib.Analysis.InnerProductSpace.SymmetricPowerHilbert
public import PaperLib.LinearAlgebra.SymmetricPower.CycleIndex
public import Papers.arxiv_2106_03810.MatrixNorms
public import Papers.arxiv_2106_03810.OrderedPartitions
public import Papers.arxiv_2106_03810.SphereRayleigh
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten

import PaperLib.Analysis.InnerProductSpace.SymmetricPowerMoments
import PaperLib.Analysis.Matrix.SymmetricGauge
import PaperLib.Analysis.Matrix.ThompsonTriangle
import PaperLib.MeasureTheory.Integral.ComplexSphereMoments
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Unitarily Invariant Matrix Norms, Schatten Expansions, and Symmetric Tensor Powers

Complete formalization under standard Lean axioms of the unitarily invariant matrix norm
families `N_q`, `N_q^{(p)}`, and `N'_q = N_q^{(2)}` on `M_n(ℂ)`, their Thompson-inequality
Minkowski proofs, their ordered-partition Schatten norm expansions, explicit cases `k = 3, 4, 5`
(together with a concrete `2 × 2` counterexample documenting the source typo in `k = 4`), the
symmetric-power Schatten norm identity, and the Hilbert–Schmidt norm representation for the
integral transform `T_{A,k}` in `arXiv:2106.03810v1`.

## Main declarations

- Spherical moment and trace recall: `integral_rayleighFn_pow_eq_trace_symm`,
  `normalized_trace_symm_eq_sum_orderedPartition`,
  `integral_rayleighFn_pow_eq_sum_orderedPartition`,
  `normNq_nat_eq_rpow_normalized_trace_symm`.
- Thompson's inequality and unitarily invariant norm `N_q`: `exists_unitary_abs_add_le`,
  `integral_norm_unitary_mul_mul_unitary`, `normNq_add_le`, `normNq_unitary_mul_mul_unitary`,
  `unitarilyInvariantSeminormNq`.
- Ordered-partition Schatten expansion and `k = 3, 4, 5`: `normNq_schatten_orderedPartition`,
  `normNq_three_schatten`, `normNq_four_schatten`, `errata_edr2_ii_counterexample`,
  `normNq_five_schatten`.
- Two-parameter norms `N_q^{(p)}`, symmetric-power Schatten bridge, and `Q`-norms `N'_q`:
  `normNqP_smul`, `normNqP_add_le`, `unitarilyInvariantSeminormNqP`,
  `normNqP_schatten_orderedPartition`, `trace_symm_rpow_eq`, `trace_symm_abs_rpow_eq`,
  `sphereNormConst_rpow_mul_normNqP_eq_schattenNorm_symm`,
  `sphereNormConst_rpow_mul_normNqP_eq_tauCeti_schatten_symm`,
  `normNqPrime_eq_sqrt_normNq_conjTranspose_mul`, `unitarilyInvariantSeminormNqPrime`.
- Spherical inner-product moment and Hilbert–Schmidt norm of `T_{A,k}`:
  `sphereNormConst_mul_integral_inner_pow`,
  `sphereNormConst_mul_hilbertSchmidtNorm_sq_integralOpTA`,
  `sphereNormConst_rpow_mul_hilbertSchmidtNorm_integralOpTA`,
  `sphereNormConst_rpow_mul_hilbertSchmidtNorm_eq_normNqPrime`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.03810v1`).

## Formalization Notes

In `Example` `\label{edr2}` item `(ii)` (`k = 4`), the third summand in `arXiv:2106.03810v1` is
printed as `(1/8) ‖A‖_{(4)}^4` instead of `(1/8) ‖A‖_{(2)}^4` (corresponding to the partition
`(2, 2)` of `4`). Theorem `normNq_four_schatten` states and proves the corrected identity, and
`errata_edr2_ii_counterexample` exhibits the discrepancy on `A = 1 : Matrix (Fin 2) (Fin 2) ℂ`;
see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Module
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder ComplexStarModule ENNReal
open scoped TensorProduct SymmetricPower

namespace Papers.arxiv_2106_03810

/-! ### Private Matrix, Functional Calculus, and Partition Helpers -/

private lemma trace_toEuclideanLin_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n)) (A.toEuclideanLin ^ m) = (A ^ m).trace := by
  have hpow : A.toEuclideanLin ^ m = (A ^ m).toEuclideanLin := by
    induction m with
    | zero =>
      ext x i
      simp [Matrix.toEuclideanLin]
    | succ m ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, ih]
      ext x i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hpow, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.trace_toLin_eq (A ^ m) (EuclideanSpace.basisFun (Fin n) ℂ).toBasis

private lemma posSemidef_rpow_nat_eq_pow {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosSemidef) {m : ℕ} (hm : 0 < m) :
    B ^ (m : ℝ) = B ^ m := by
  have hnn : 0 ≤ B := hB.nonneg
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction d with
  | zero =>
    simp [CFC.rpow_one B hnn]
  | succ d ih =>
    have hd_pos : 0 < d + 1 := Nat.succ_pos d
    rw [CFC.rpow_eq_cfc_real hnn]
    have hmul_cfc : cfc (fun t : ℝ ↦ t ^ ((d + 1 + 1 : ℕ) : ℝ)) B =
        cfc (fun t : ℝ ↦ t ^ ((d + 1 : ℕ) : ℝ)) B * cfc (fun t : ℝ ↦ t ^ (1 : ℝ)) B := by
      rw [← cfc_mul (fun t : ℝ ↦ t ^ ((d + 1 : ℕ) : ℝ)) (fun t : ℝ ↦ t ^ (1 : ℝ)) B]
      refine cfc_congr fun t _ ↦ ?_
      rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_one, pow_succ]
    rw [hmul_cfc, ← CFC.rpow_eq_cfc_real hnn, ← CFC.rpow_eq_cfc_real hnn,
      ih hd_pos, CFC.rpow_one B hnn, ← pow_succ]

private lemma isHermitian_trace_eq_ofReal_re {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) :
    H.trace = (RCLike.re H.trace : ℂ) := by
  have hconj : star H.trace = H.trace := by
    rw [← Matrix.trace_conjTranspose, hH.eq]
  have him : H.trace.im = 0 := Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext rfl (by simp [him])

private lemma norm_toEuclideanLin_sq_eq_re_inner' {n : ℕ}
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

private lemma cfc_abs_half_mul_self' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ((CFC.abs A) ^ (1 / 2 : ℝ))ᴴ * ((CFC.abs A) ^ (1 / 2 : ℝ)) = CFC.abs A := by
  have hnn : 0 ≤ CFC.abs A := CFC.abs_nonneg A
  have hpsd : ((CFC.abs A) ^ (1 / 2 : ℝ)).PosSemidef :=
    Matrix.posSemidef_rpow (CFC.abs A) (1 / 2 : ℝ)
  rw [hpsd.isHermitian.eq, CFC.rpow_eq_cfc_real hnn,
    ← cfc_mul (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (CFC.abs A)]
  conv_rhs => rw [← CFC.rpow_one (CFC.abs A) hnn, CFC.rpow_eq_cfc_real hnn]
  refine cfc_congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hnn ht
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · norm_num
  · rw [← Real.rpow_add ht_pos]
    norm_num

private lemma re_inner_le_of_matrix_le {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ}
    (hMN : M ≤ N) (x : EuclideanSpace ℂ (Fin n)) :
    RCLike.re ⟪x, M.toEuclideanLin x⟫_ℂ ≤ RCLike.re ⟪x, N.toEuclideanLin x⟫_ℂ := by
  have hpsd : (N - M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hMN)
  have hpos : LinearMap.IsPositive (N - M).toEuclideanLin :=
    Matrix.isPositive_toEuclideanLin_iff.mpr hpsd
  have hnn : 0 ≤ RCLike.re ⟪x, (N - M).toEuclideanLin x⟫_ℂ := by
    rw [← inner_conj_symm, RCLike.conj_re]
    exact hpos.re_inner_nonneg_left x
  rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, inner_sub_right, map_sub] at hnn
  linarith

private def linearIsometryEquivToUnitary {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.toEuclideanLin.symm U.toLinearMap, by
    have hadj : U.toLinearMap.adjoint = U.symm.toLinearMap := by
      refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
      rw [LinearMap.adjoint_inner_right]
      change ⟪U x, y⟫_ℂ = ⟪x, U.symm y⟫_ℂ
      rw [← U.inner_map_map x (U.symm y), U.apply_symm_apply]
    have hmul_left :
        (Matrix.toEuclideanLin.symm U.toLinearMap)ᴴ *
          Matrix.toEuclideanLin.symm U.toLinearMap = 1 := by
      apply Matrix.toEuclideanLin.injective
      have hcomp :
          ((Matrix.toEuclideanLin.symm U.toLinearMap)ᴴ *
              Matrix.toEuclideanLin.symm U.toLinearMap).toEuclideanLin =
            ((Matrix.toEuclideanLin.symm U.toLinearMap)ᴴ).toEuclideanLin ∘ₗ
              (Matrix.toEuclideanLin.symm U.toLinearMap).toEuclideanLin := by
        change Matrix.toLpLin 2 2 _ = Matrix.toLpLin 2 2 _ ∘ₗ Matrix.toLpLin 2 2 _
        rw [Matrix.toLpLin_mul_same]
      rw [hcomp, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.toEuclideanLin.apply_symm_apply, hadj]
      ext x
      simp [Matrix.toEuclideanLin]
    exact Matrix.mem_unitaryGroup_iff'.mpr hmul_left⟩

private lemma toEuclideanLin_symm_comp_comp {n : ℕ}
    (U V : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (A : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanLin.symm (U ∘ₗ A ∘ₗ V) =
      Matrix.toEuclideanLin.symm U * Matrix.toEuclideanLin.symm A *
        Matrix.toEuclideanLin.symm V := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin.apply_symm_apply, Matrix.mul_assoc]
  have hcomp :
      (Matrix.toEuclideanLin.symm U *
          (Matrix.toEuclideanLin.symm A * Matrix.toEuclideanLin.symm V)).toEuclideanLin =
        (Matrix.toEuclideanLin.symm U).toEuclideanLin ∘ₗ
          ((Matrix.toEuclideanLin.symm A).toEuclideanLin ∘ₗ
            (Matrix.toEuclideanLin.symm V).toEuclideanLin) := by
    change Matrix.toLpLin 2 2 _ =
      Matrix.toLpLin 2 2 _ ∘ₗ (Matrix.toLpLin 2 2 _ ∘ₗ Matrix.toLpLin 2 2 _)
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  rw [hcomp, Matrix.toEuclideanLin.apply_symm_apply, Matrix.toEuclideanLin.apply_symm_apply,
    Matrix.toEuclideanLin.apply_symm_apply]

/-! ### Spherical Rayleigh Moment and Symmetric-Power Trace Identities -/

/-- Spherical integral representation of the normalized trace of the `k`-th symmetric tensor
power: `∫_{S^{2n-1}} f_A(ξ)^k dσ(ξ) = c_{n,k}^{-1} tr(∨^k A)`. -/
theorem integral_rayleighFn_pow_eq_trace_symm {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ∫ ξ, rayleighFn n A ξ ^ k ∂(complexSphereMeasure n) =
      (sphereNormConst n k : ℂ)⁻¹ *
        LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
          (SymmetricPower.map (ι := Fin k) A.toEuclideanLin) := by
  rw [sphereNormConst_def]
  exact integral_complexSphere_rayleigh_pow_eq_trace_symm hn A k

/-- Ordered-partition cycle-index expansion of the normalized symmetric-power trace for
`0 < k`. -/
theorem normalized_trace_symm_eq_sum_orderedPartition {n k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (sphereNormConst n k : ℂ)⁻¹ *
        LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
          (SymmetricPower.map (ι := Fin k) A.toEuclideanLin) =
      (sphereNormConst n k : ℂ)⁻¹ *
        ∑ l ∈ Finset.Icc 1 k,
          ∑ β ∈ orderedPartitionFinset k l,
            (orderedPartitionCentralizer k β : ℂ)⁻¹ *
              ∏ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.val < l), (A ^ β t).trace := by
  rw [trace_symm_eq_sum_orderedPartition A.toEuclideanLin k, Nat.min_eq_left hk]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun t _ ↦ trace_toEuclideanLin_pow A (β t)

/-- Spherical Rayleigh power integral expanded over ordered partitions `S^k_l` for `0 < n` and
`0 < k`. -/
theorem integral_rayleighFn_pow_eq_sum_orderedPartition {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∫ ξ, rayleighFn n A ξ ^ k ∂(complexSphereMeasure n) =
      (sphereNormConst n k : ℂ)⁻¹ *
        ∑ l ∈ Finset.Icc 1 k,
          ∑ β ∈ orderedPartitionFinset k l,
            (orderedPartitionCentralizer k β : ℂ)⁻¹ *
              ∏ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.val < l), (A ^ β t).trace := by
  rw [integral_rayleighFn_pow_eq_trace_symm hn A k,
    normalized_trace_symm_eq_sum_orderedPartition hk A]

/-- Normalized symmetric-power trace representation `N_k(A) = (c_{n,k}^{-1} Re tr(∨^k |A|))^{1/k}`
for `0 < n` and `0 < k`. -/
theorem normNq_nat_eq_rpow_normalized_trace_symm {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    normNq n (k : ℝ) A =
      ((sphereNormConst n k : ℝ)⁻¹ *
        RCLike.re (LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
          (SymmetricPower.map (ι := Fin k) (CFC.abs A).toEuclideanLin))) ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hc_ne : (sphereNormConst n k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sphereNormConst_pos hn k).ne'
  rw [← normNq_nat_pow_eq_trace_symm hn hk A, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul,
    ← Real.rpow_natCast (normNq n (k : ℝ) A) k,
    ← Real.rpow_mul (normNq_nonneg n (k : ℝ) A), mul_one_div_cancel hk_pos.ne', Real.rpow_one]

/-! ### Thompson's Inequality and Unitarily Invariant Norm `N_q` -/

/-- Thompson's triangle inequality for matrix moduli: for any `A, B ∈ M_n(ℂ)`, there exist unitary
matrices `U, V ∈ U(n)` such that `|A + B| ≤ U |A| Uᴴ + V |B| Vᴴ`. -/
theorem exists_unitary_abs_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
      CFC.abs (A + B) ≤
        (U : Matrix (Fin n) (Fin n) ℂ) * CFC.abs A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ +
          (V : Matrix (Fin n) (Fin n) ℂ) * CFC.abs B * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
  Matrix.exists_unitary_abs_add_le A B

/-- Two-sided unitary invariance of the spherical `2q`-moment of `ξ ↦ ‖C ξ‖_2`. -/
theorem integral_norm_unitary_mul_mul_unitary {n : ℕ} (q : ℝ)
    (U V : Matrix.unitaryGroup (Fin n) ℂ) (C : Matrix (Fin n) (Fin n) ℂ) :
    ∫ ξ, ‖((U : Matrix (Fin n) (Fin n) ℂ) * C *
        (V : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin ξ.val‖ ^ (2 * q)
        ∂(complexSphereMeasure n) =
      ∫ ξ, ‖C.toEuclideanLin ξ.val‖ ^ (2 * q) ∂(complexSphereMeasure n) := by
  have hnorm : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖((U : Matrix (Fin n) (Fin n) ℂ) * C *
          (V : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin ξ.val‖ =
        ‖C.toEuclideanLin (unitarySphere V ξ).val‖ := by
    intro ξ
    have hcomp :
        ((U : Matrix (Fin n) (Fin n) ℂ) * C *
            (V : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin ξ.val =
          (U : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin
            (C.toEuclideanLin ((V : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin ξ.val)) := by
      have h1 :
          ((U : Matrix (Fin n) (Fin n) ℂ) * C *
              (V : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin =
            (U : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin ∘ₗ
              (C.toEuclideanLin ∘ₗ (V : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin) := by
        rw [Matrix.mul_assoc]
        change Matrix.toLpLin 2 2 _ =
          Matrix.toLpLin 2 2 _ ∘ₗ (Matrix.toLpLin 2 2 C ∘ₗ Matrix.toLpLin 2 2 _)
        rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
      rw [h1]
      rfl
    have hV : (V : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin ξ.val = (unitarySphere V ξ).val := by
      rw [unitarySphere_val]
      ext i
      rfl
    rw [hcomp, hV]
    set w := C.toEuclideanLin (unitarySphere V ξ).val
    have hU : ‖(U : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [norm_toEuclideanLin_sq_eq_re_inner', ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.mp U.2]
      have hid : (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin w = w := by
        simp [Matrix.toEuclideanLin]
      rw [hid, RCLike.re_to_complex]
      have hns : ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := by
        exact_mod_cast (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm
      rw [← hns, Complex.ofReal_re]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hU
  simp_rw [hnorm]
  have hmeas : AEStronglyMeasurable
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ‖C.toEuclideanLin ξ.val‖ ^ (2 * q))
      ((complexSphereMeasure n).map (unitarySphere V)) :=
    (((continuous_norm.comp
      (C.toEuclideanLin.continuous_of_finiteDimensional.comp
        continuous_subtype_val)).measurable).pow_const (2 * q)).aestronglyMeasurable
  have himg := integral_map (unitarySphere_continuous V).aemeasurable hmeas
  rw [map_unitarySphere_complexSphereMeasure V] at himg
  exact himg.symm

/-- Triangle inequality for `N_q` when `1 ≤ q`, proved via Thompson's matrix modulus inequality,
Minkowski's inequality on `L^q(S^{2n-1})`, and unitary invariance of spherical integrals. -/
theorem normNq_add_le {n : ℕ} {q : ℝ} (hq : 1 ≤ q) (A B : Matrix (Fin n) (Fin n) ℂ) :
    normNq n q (A + B) ≤ normNq n q A + normNq n q B := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨U, V, hUV⟩ := exists_unitary_abs_add_le A B
  let CA : Matrix (Fin n) (Fin n) ℂ :=
    ((CFC.abs A) ^ (1 / 2 : ℝ)) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ
  let CB : Matrix (Fin n) (Fin n) ℂ :=
    ((CFC.abs B) ^ (1 / 2 : ℝ)) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ
  let gA : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) :=
    ⟨fun ξ ↦ ((‖CA.toEuclideanLin ξ.val‖ ^ 2 : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        ((continuous_norm.comp
          (CA.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_subtype_val)).pow 2)⟩
  let gB : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) :=
    ⟨fun ξ ↦ ((‖CB.toEuclideanLin ξ.val‖ ^ 2 : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        ((continuous_norm.comp
          (CB.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_subtype_val)).pow 2)⟩
  have hpt : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖((CFC.abs (A + B)) ^ (1 / 2 : ℝ)).toEuclideanLin ξ.val‖ ^ 2 ≤
        ‖(gA + gB) ξ‖ := by
    intro ξ
    have hCA_sq : ‖CA.toEuclideanLin ξ.val‖ ^ 2 =
        RCLike.re ⟪ξ.val,
          ((U : Matrix (Fin n) (Fin n) ℂ) * CFC.abs A *
            (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).toEuclideanLin ξ.val⟫_ℂ := by
      rw [norm_toEuclideanLin_sq_eq_re_inner']
      have hgram : CAᴴ * CA =
          (U : Matrix (Fin n) (Fin n) ℂ) * CFC.abs A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        dsimp only [CA]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc (((CFC.abs A) ^ (1 / 2 : ℝ))ᴴ), cfc_abs_half_mul_self',
          Matrix.mul_assoc]
      rw [hgram]
    have hCB_sq : ‖CB.toEuclideanLin ξ.val‖ ^ 2 =
        RCLike.re ⟪ξ.val,
          ((V : Matrix (Fin n) (Fin n) ℂ) * CFC.abs B *
            (V : Matrix (Fin n) (Fin n) ℂ)ᴴ).toEuclideanLin ξ.val⟫_ℂ := by
      rw [norm_toEuclideanLin_sq_eq_re_inner']
      have hgram : CBᴴ * CB =
          (V : Matrix (Fin n) (Fin n) ℂ) * CFC.abs B * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        dsimp only [CB]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc (((CFC.abs B) ^ (1 / 2 : ℝ))ᴴ), cfc_abs_half_mul_self',
          Matrix.mul_assoc]
      rw [hgram]
    have hAB_sq : ‖((CFC.abs (A + B)) ^ (1 / 2 : ℝ)).toEuclideanLin ξ.val‖ ^ 2 =
        RCLike.re ⟪ξ.val, (CFC.abs (A + B)).toEuclideanLin ξ.val⟫_ℂ := by
      rw [norm_toEuclideanLin_sq_eq_re_inner', cfc_abs_half_mul_self']
    have hnorm_sum : ‖(gA + gB) ξ‖ =
        ‖CA.toEuclideanLin ξ.val‖ ^ 2 + ‖CB.toEuclideanLin ξ.val‖ ^ 2 := by
      change ‖((‖CA.toEuclideanLin ξ.val‖ ^ 2 : ℝ) : ℂ) +
        ((‖CB.toEuclideanLin ξ.val‖ ^ 2 : ℝ) : ℂ)‖ = _
      rw [← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [hAB_sq, hnorm_sum, hCA_sq, hCB_sq]
    have hle := re_inner_le_of_matrix_le hUV ξ.val
    rwa [map_add Matrix.toEuclideanLin, LinearMap.add_apply, inner_add_right, map_add] at hle
  have hle_lp : normNq n q (A + B) ≤ lpSphereNorm n q (gA + gB) := by
    rw [normNq_def, lpSphereNorm_def]
    refine Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
      (one_div_nonneg.mpr hq_pos.le)
    have hint1 : Integrable
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          ‖((CFC.abs (A + B)) ^ (1 / 2 : ℝ)).toEuclideanLin ξ.val‖ ^ (2 * q))
        (complexSphereMeasure n) :=
      integrable_complexSphereMeasure_of_continuous
        ((continuous_norm.comp
          (((CFC.abs (A + B)) ^ (1 / 2 : ℝ)).toEuclideanLin.continuous_of_finiteDimensional.comp
            continuous_subtype_val)).rpow_const fun _ ↦ Or.inr (mul_pos two_pos hq_pos).le)
    have hint2 : Integrable
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ ‖(gA + gB) ξ‖ ^ q)
        (complexSphereMeasure n) :=
      integrable_complexSphereMeasure_of_continuous
        ((continuous_norm.comp (gA + gB).continuous).rpow_const fun _ ↦ Or.inr hq_pos.le)
    refine integral_mono hint1 hint2 fun ξ ↦ ?_
    dsimp only
    have hrew : ‖((CFC.abs (A + B)) ^ (1 / 2 : ℝ)).toEuclideanLin ξ.val‖ ^ (2 * q) =
        (‖((CFC.abs (A + B)) ^ (1 / 2 : ℝ)).toEuclideanLin ξ.val‖ ^ 2) ^ q := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
    rw [hrew]
    exact Real.rpow_le_rpow (sq_nonneg _) (hpt ξ) hq_pos.le
  have hgA_eq : lpSphereNorm n q gA = normNq n q A := by
    rw [lpSphereNorm_def, normNq_def]
    congr 1
    have hfun : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ ‖gA ξ‖ ^ q) =
        fun ξ ↦ ‖(((1 : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          ((CFC.abs A) ^ (1 / 2 : ℝ)) *
          ((star U : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin
            ξ.val‖ ^ (2 * q) := by
      ext ξ
      have hgA_norm : ‖gA ξ‖ = ‖CA.toEuclideanLin ξ.val‖ ^ 2 := by
        change ‖((‖CA.toEuclideanLin ξ.val‖ ^ 2 : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hCA_eq : (((1 : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          ((CFC.abs A) ^ (1 / 2 : ℝ)) *
          ((star U : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) = CA := by
        simp [CA, Matrix.star_eq_conjTranspose]
      rw [hgA_norm, hCA_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
        Nat.cast_ofNat]
    rw [hfun]
    exact integral_norm_unitary_mul_mul_unitary q 1 (star U) ((CFC.abs A) ^ (1 / 2 : ℝ))
  have hgB_eq : lpSphereNorm n q gB = normNq n q B := by
    rw [lpSphereNorm_def, normNq_def]
    congr 1
    have hfun : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ ‖gB ξ‖ ^ q) =
        fun ξ ↦ ‖(((1 : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          ((CFC.abs B) ^ (1 / 2 : ℝ)) *
          ((star V : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin
            ξ.val‖ ^ (2 * q) := by
      ext ξ
      have hgB_norm : ‖gB ξ‖ = ‖CB.toEuclideanLin ξ.val‖ ^ 2 := by
        change ‖((‖CB.toEuclideanLin ξ.val‖ ^ 2 : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hCB_eq : (((1 : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          ((CFC.abs B) ^ (1 / 2 : ℝ)) *
          ((star V : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) = CB := by
        simp [CB, Matrix.star_eq_conjTranspose]
      rw [hgB_norm, hCB_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
        Nat.cast_ofNat]
    rw [hfun]
    exact integral_norm_unitary_mul_mul_unitary q 1 (star V) ((CFC.abs B) ^ (1 / 2 : ℝ))
  calc normNq n q (A + B)
      ≤ lpSphereNorm n q (gA + gB) := hle_lp
    _ ≤ lpSphereNorm n q gA + lpSphereNorm n q gB := lpSphereNorm_add_le n hq gA gB
    _ = normNq n q A + normNq n q B := by rw [hgA_eq, hgB_eq]

/-- Two-sided unitary invariance `N_q(U A V) = N_q(A)` for `0 < q`. -/
theorem normNq_unitary_mul_mul_unitary {n : ℕ} {q : ℝ} (hq : 0 < q)
    (U V : Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    normNq n q ((U : Matrix (Fin n) (Fin n) ℂ) * A * (V : Matrix (Fin n) (Fin n) ℂ)) =
      normNq n q A := by
  rw [Matrix.mul_assoc, normNq_unitary_mul q U, normNq_mul_unitary hq A V]

/-- The unitarily invariant seminorm on `EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)`
induced by `normNq n q` for `1 ≤ q`. -/
def unitarilyInvariantSeminormNq (n : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) where
  toFun T := normNq n q (Matrix.toEuclideanLin.symm T)
  map_zero' := by
    rw [map_zero]
    exact normNq_zero n (zero_lt_one.trans_le hq)
  add_le' S T := by
    rw [map_add]
    exact normNq_add_le hq _ _
  neg' T := by
    rw [← neg_one_smul ℂ T, map_smul, normNq_smul n (zero_lt_one.trans_le hq), norm_neg, norm_one,
      one_mul]
  smul' c T := by
    rw [map_smul, normNq_smul n (zero_lt_one.trans_le hq)]
  map_linearIsometryEquiv_comp_comp' U V T := by
    change normNq n q (Matrix.toEuclideanLin.symm ((U : _ →ₗ[ℂ] _) ∘ₗ T ∘ₗ (V : _ →ₗ[ℂ] _))) =
      normNq n q (Matrix.toEuclideanLin.symm T)
    rw [toEuclideanLin_symm_comp_comp]
    exact normNq_unitary_mul_mul_unitary (zero_lt_one.trans_le hq)
      (linearIsometryEquivToUnitary U) (linearIsometryEquivToUnitary V)
      (Matrix.toEuclideanLin.symm T)

/-- Unapplied coercion expansion of `unitarilyInvariantSeminormNq`. -/
theorem unitarilyInvariantSeminormNq_def (n : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ⇑(unitarilyInvariantSeminormNq n hq) = fun T ↦ normNq n q (Matrix.toEuclideanLin.symm T) := by
  rfl

/-- Evaluation of `unitarilyInvariantSeminormNq` at a linear endomorphism `T`. -/
@[simp, grind =]
theorem unitarilyInvariantSeminormNq_apply (n : ℕ) {q : ℝ} (hq : 1 ≤ q)
    (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) :
    unitarilyInvariantSeminormNq n hq T = normNq n q (Matrix.toEuclideanLin.symm T) := by
  rfl

/-- Evaluation of `unitarilyInvariantSeminormNq` on `A.toEuclideanLin`. -/
theorem unitarilyInvariantSeminormNq_toEuclideanLin (n : ℕ) {q : ℝ} (hq : 1 ≤ q)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    unitarilyInvariantSeminormNq n hq A.toEuclideanLin = normNq n q A := by
  rw [unitarilyInvariantSeminormNq_apply, Matrix.toEuclideanLin.symm_apply_apply]

/-- Definiteness of `unitarilyInvariantSeminormNq` for `1 ≤ q`. -/
theorem unitarilyInvariantSeminormNq_eq_zero_iff {n : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)} :
    unitarilyInvariantSeminormNq n hq T = 0 ↔ T = 0 := by
  rw [unitarilyInvariantSeminormNq_apply, normNq_eq_zero_iff (zero_lt_one.trans_le hq),
    LinearEquiv.map_eq_zero_iff]

/-! ### Schatten Norm Expansion and Explicit Cases `k = 3, 4, 5` -/

/-- Ordered-partition expansion of `c_{n,k} N_k(A)^k` as a linear combination of products of
Schatten norms for `0 < n` and `0 < k`. -/
theorem normNq_schatten_orderedPartition {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (sphereNormConst n k : ℝ) * normNq n (k : ℝ) A ^ k =
      ∑ l ∈ Finset.Icc 1 k,
        ∑ β ∈ orderedPartitionFinset k l,
          (orderedPartitionCentralizer k β : ℝ)⁻¹ *
            ∏ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.val < l),
              Matrix.schattenNorm (β t : ℝ) A ^ (β t) := by
  rw [normNq_nat_pow_eq_trace_symm hn hk A,
    trace_symm_eq_sum_orderedPartition (CFC.abs A).toEuclideanLin k,
    Nat.min_eq_left hk]
  have hcast :
      (∑ l ∈ Finset.Icc 1 k,
        ∑ β ∈ orderedPartitionFinset k l,
          (orderedPartitionCentralizer k β : ℂ)⁻¹ *
            ∏ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.val < l),
              LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n)) ((CFC.abs A).toEuclideanLin ^ β t)) =
      (((∑ l ∈ Finset.Icc 1 k,
        ∑ β ∈ orderedPartitionFinset k l,
          (orderedPartitionCentralizer k β : ℝ)⁻¹ *
            ∏ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.val < l),
              Matrix.schattenNorm (β t : ℝ) A ^ (β t)) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have ht_lt : t.val < l := (Finset.mem_filter.mp ht).2
    have hbt_pos : 0 < β t :=
      Nat.pos_of_ne_zero ((mem_orderedPartitionFinset.mp hβ).2.2.1 t ht_lt)
    have hbt_rpos : (0 : ℝ) < (β t : ℝ) := Nat.cast_pos.mpr hbt_pos
    rw [trace_toEuclideanLin_pow (CFC.abs A) (β t),
      ← posSemidef_rpow_nat_eq_pow (Matrix.posSemidef_abs A) hbt_pos,
      isHermitian_trace_eq_ofReal_re (Matrix.posSemidef_rpow (CFC.abs A) (β t : ℝ)).isHermitian,
      ← Matrix.schattenNorm_rpow_eq hbt_rpos A, Real.rpow_natCast]
    push_cast
    rfl
  rw [hcast, RCLike.re_to_complex, Complex.ofReal_re]

private lemma orderedPartitionFinset_three_one :
    orderedPartitionFinset 3 1 = {![3, 0, 0]} := by
  ext β
  rw [Finset.mem_singleton, mem_orderedPartitionFinset]
  refine ⟨fun ⟨_, hsum, _, hz⟩ ↦ ?_, ?_⟩
  · have hz1 : β 1 = 0 := hz 1 (by decide)
    have hz2 : β 2 = 0 := hz 2 (by decide)
    have hsum' : β 0 + β 1 + β 2 = 3 := by simpa [Fin.sum_univ_three] using hsum
    ext i; fin_cases i <;> simp <;> omega
  · rintro rfl
    exact ⟨by decide, by decide, by decide, by decide⟩

private lemma orderedPartitionFinset_three_two :
    orderedPartitionFinset 3 2 = {![2, 1, 0]} := by
  ext β
  rw [Finset.mem_singleton, mem_orderedPartitionFinset]
  refine ⟨fun ⟨hant, hsum, hpos, hz⟩ ↦ ?_, ?_⟩
  · have h01 : β 1 ≤ β 0 := hant (by decide)
    have hp1 : β 1 ≠ 0 := hpos 1 (by decide)
    have hz2 : β 2 = 0 := hz 2 (by decide)
    have hsum' : β 0 + β 1 + β 2 = 3 := by simpa [Fin.sum_univ_three] using hsum
    ext i; fin_cases i <;> simp <;> omega
  · rintro rfl
    exact ⟨by decide, by decide, by decide, by decide⟩

private lemma orderedPartitionFinset_three_three :
    orderedPartitionFinset 3 3 = {![1, 1, 1]} := by
  ext β
  rw [Finset.mem_singleton, mem_orderedPartitionFinset]
  refine ⟨fun ⟨_, hsum, hpos, _⟩ ↦ ?_, ?_⟩
  · have hp0 : β 0 ≠ 0 := hpos 0 (by decide)
    have hp1 : β 1 ≠ 0 := hpos 1 (by decide)
    have hp2 : β 2 ≠ 0 := hpos 2 (by decide)
    have hsum' : β 0 + β 1 + β 2 = 3 := by simpa [Fin.sum_univ_three] using hsum
    ext i; fin_cases i <;> simp <;> omega
  · rintro rfl
    exact ⟨by decide, by decide, by decide, by decide⟩

/-- Explicit Schatten norm expansion of `c_{n,3} N_3(A)^3` for `0 < n`. -/
theorem normNq_three_schatten {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (sphereNormConst n 3 : ℝ) * normNq n 3 A ^ 3 =
      (1 / 3 : ℝ) * Matrix.schattenNorm 3 A ^ 3 +
        (1 / 2 : ℝ) * Matrix.schattenNorm 2 A ^ 2 * Matrix.schattenNorm 1 A +
        (1 / 6 : ℝ) * Matrix.schattenNorm 1 A ^ 3 := by
  have h := normNq_schatten_orderedPartition hn (by decide : 0 < 3) A
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at h
  rw [h, hIcc]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
    orderedPartitionFinset_three_one, orderedPartitionFinset_three_two,
    orderedPartitionFinset_three_three]
  have hc1 : orderedPartitionCentralizer 3 ![3, 0, 0] = 3 := by decide
  have hc2 : orderedPartitionCentralizer 3 ![2, 1, 0] = 2 := by decide
  have hc3 : orderedPartitionCentralizer 3 ![1, 1, 1] = 6 := by decide
  have hf1 : (Finset.univ.filter fun t : Fin 3 ↦ t.val < 1) = {0} := by decide
  have hf2 : (Finset.univ.filter fun t : Fin 3 ↦ t.val < 2) = {0, 1} := by decide
  have hf3 : (Finset.univ.filter fun t : Fin 3 ↦ t.val < 3) = {0, 1, 2} := by decide
  rw [hc1, hc2, hc3, hf1, hf2, hf3]
  simp only [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma orderedPartitionFinset_four_one :
    orderedPartitionFinset 4 1 = {![4, 0, 0, 0]} := by
  ext β
  rw [Finset.mem_singleton, mem_orderedPartitionFinset]
  refine ⟨fun ⟨_, hsum, _, hz⟩ ↦ ?_, ?_⟩
  · have hz1 : β 1 = 0 := hz 1 (by decide)
    have hz2 : β 2 = 0 := hz 2 (by decide)
    have hz3 : β 3 = 0 := hz 3 (by decide)
    have hsum' : β 0 + β 1 + β 2 + β 3 = 4 := by simpa [Fin.sum_univ_four] using hsum
    ext i; fin_cases i <;> simp <;> omega
  · rintro rfl
    exact ⟨by decide, by decide, by decide, by decide⟩

private lemma orderedPartitionFinset_four_two :
    orderedPartitionFinset 4 2 = {![3, 1, 0, 0], ![2, 2, 0, 0]} := by
  ext β
  rw [Finset.mem_insert, Finset.mem_singleton, mem_orderedPartitionFinset]
  refine ⟨fun ⟨hant, hsum, hpos, hz⟩ ↦ ?_, ?_⟩
  · have h01 : β 1 ≤ β 0 := hant (by decide)
    have hp1 : β 1 ≠ 0 := hpos 1 (by decide)
    have hz2 : β 2 = 0 := hz 2 (by decide)
    have hz3 : β 3 = 0 := hz 3 (by decide)
    have hsum' : β 0 + β 1 + β 2 + β 3 = 4 := by simpa [Fin.sum_univ_four] using hsum
    have hcases : (β 0 = 3 ∧ β 1 = 1) ∨ (β 0 = 2 ∧ β 1 = 2) := by omega
    rcases hcases with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩
    · left; ext i; fin_cases i <;> simp [hb0, hb1, hz2, hz3]
    · right; ext i; fin_cases i <;> simp [hb0, hb1, hz2, hz3]
  · rintro (rfl | rfl) <;> exact ⟨by decide, by decide, by decide, by decide⟩

private lemma orderedPartitionFinset_four_three :
    orderedPartitionFinset 4 3 = {![2, 1, 1, 0]} := by
  ext β
  rw [Finset.mem_singleton, mem_orderedPartitionFinset]
  refine ⟨fun ⟨hant, hsum, hpos, hz⟩ ↦ ?_, ?_⟩
  · have h01 : β 1 ≤ β 0 := hant (by decide)
    have h12 : β 2 ≤ β 1 := hant (by decide)
    have hp2 : β 2 ≠ 0 := hpos 2 (by decide)
    have hz3 : β 3 = 0 := hz 3 (by decide)
    have hsum' : β 0 + β 1 + β 2 + β 3 = 4 := by simpa [Fin.sum_univ_four] using hsum
    ext i; fin_cases i <;> simp <;> omega
  · rintro rfl
    exact ⟨by decide, by decide, by decide, by decide⟩

private lemma orderedPartitionFinset_four_four :
    orderedPartitionFinset 4 4 = {![1, 1, 1, 1]} := by
  ext β
  rw [Finset.mem_singleton, mem_orderedPartitionFinset]
  refine ⟨fun ⟨_, hsum, hpos, _⟩ ↦ ?_, ?_⟩
  · have hp0 : β 0 ≠ 0 := hpos 0 (by decide)
    have hp1 : β 1 ≠ 0 := hpos 1 (by decide)
    have hp2 : β 2 ≠ 0 := hpos 2 (by decide)
    have hp3 : β 3 ≠ 0 := hpos 3 (by decide)
    have hsum' : β 0 + β 1 + β 2 + β 3 = 4 := by simpa [Fin.sum_univ_four] using hsum
    ext i; fin_cases i <;> simp <;> omega
  · rintro rfl
    exact ⟨by decide, by decide, by decide, by decide⟩

/-- Explicit Schatten norm expansion of `c_{n,4} N_4(A)^4` for `0 < n` (with the `(2, 2)`
partition term `(1/8) ‖A‖_{(2)}^4` corrected from the typographical `(1/8) ‖A‖_{(4)}^4`). -/
theorem normNq_four_schatten {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (sphereNormConst n 4 : ℝ) * normNq n 4 A ^ 4 =
      (1 / 4 : ℝ) * Matrix.schattenNorm 4 A ^ 4 +
        (1 / 3 : ℝ) * Matrix.schattenNorm 3 A ^ 3 * Matrix.schattenNorm 1 A +
        (1 / 8 : ℝ) * Matrix.schattenNorm 2 A ^ 4 +
        (1 / 4 : ℝ) * Matrix.schattenNorm 2 A ^ 2 * Matrix.schattenNorm 1 A ^ 2 +
        (1 / 24 : ℝ) * Matrix.schattenNorm 1 A ^ 4 := by
  have h := normNq_schatten_orderedPartition hn (by decide : 0 < 4) A
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at h
  rw [h, hIcc]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton,
    orderedPartitionFinset_four_one, orderedPartitionFinset_four_two,
    orderedPartitionFinset_four_three, orderedPartitionFinset_four_four,
    Finset.sum_insert (by decide : (![3, 1, 0, 0] : Fin 4 → ℕ) ∉ ({![2, 2, 0, 0]} : Finset _))]
  have hc1 : orderedPartitionCentralizer 4 ![4, 0, 0, 0] = 4 := by decide
  have hc2a : orderedPartitionCentralizer 4 ![3, 1, 0, 0] = 3 := by decide
  have hc2b : orderedPartitionCentralizer 4 ![2, 2, 0, 0] = 8 := by decide
  have hc3 : orderedPartitionCentralizer 4 ![2, 1, 1, 0] = 4 := by decide
  have hc4 : orderedPartitionCentralizer 4 ![1, 1, 1, 1] = 24 := by decide
  have hf1 : (Finset.univ.filter fun t : Fin 4 ↦ t.val < 1) = {0} := by decide
  have hf2 : (Finset.univ.filter fun t : Fin 4 ↦ t.val < 2) = {0, 1} := by decide
  have hf3 : (Finset.univ.filter fun t : Fin 4 ↦ t.val < 3) = {0, 1, 2} := by decide
  have hf4 : (Finset.univ.filter fun t : Fin 4 ↦ t.val < 4) = {0, 1, 2, 3} := by decide
  rw [hc1, hc2a, hc2b, hc3, hc4, hf1, hf2, hf3, hf4]
  simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Concrete counterexample on `A = 1 : Matrix (Fin 2) (Fin 2) ℂ` showing that `c_{2,4} N_4(A)^4`
equals `5`, whereas the unedited `k = 4` formula with `(1/8) ‖A‖_{(4)}^4` evaluates to
`19 / 4`. -/
theorem errata_edr2_ii_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    (sphereNormConst 2 4 : ℝ) * normNq 2 4 A ^ 4 = 5 ∧
      (1 / 4 : ℝ) * Matrix.schattenNorm 4 A ^ 4 +
          (1 / 3 : ℝ) * Matrix.schattenNorm 3 A ^ 3 * Matrix.schattenNorm 1 A +
          (1 / 8 : ℝ) * Matrix.schattenNorm 4 A ^ 4 +
          (1 / 4 : ℝ) * Matrix.schattenNorm 2 A ^ 2 * Matrix.schattenNorm 1 A ^ 2 +
          (1 / 24 : ℝ) * Matrix.schattenNorm 1 A ^ 4 = 19 / 4 ∧
      (sphereNormConst 2 4 : ℝ) * normNq 2 4 A ^ 4 ≠
        (1 / 4 : ℝ) * Matrix.schattenNorm 4 A ^ 4 +
          (1 / 3 : ℝ) * Matrix.schattenNorm 3 A ^ 3 * Matrix.schattenNorm 1 A +
          (1 / 8 : ℝ) * Matrix.schattenNorm 4 A ^ 4 +
          (1 / 4 : ℝ) * Matrix.schattenNorm 2 A ^ 2 * Matrix.schattenNorm 1 A ^ 2 +
          (1 / 24 : ℝ) * Matrix.schattenNorm 1 A ^ 4 := by
  dsimp only
  have hs1 : Matrix.schattenNorm 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
    rw [Matrix.schattenNorm_one_fin_two]; norm_num
  have hs2 : Matrix.schattenNorm 2 (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 2 := by
    rw [Matrix.schattenNorm_one_fin_two, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hs2_4 : Matrix.schattenNorm 2 (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 4 = 4 := by
    calc Matrix.schattenNorm 2 (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 4
        = (Matrix.schattenNorm 2 (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs2]; norm_num
  have hs3 : Matrix.schattenNorm 3 (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 3 = 2 := by
    rw [Matrix.schattenNorm_one_fin_two, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hs4 : Matrix.schattenNorm 4 (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 4 = 2 := by
    rw [Matrix.schattenNorm_one_fin_two, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlhs : (sphereNormConst 2 4 : ℝ) *
      normNq 2 4 (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 4 = 5 := by
    rw [normNq_four_schatten two_pos (1 : Matrix (Fin 2) (Fin 2) ℂ), hs1, hs2, hs2_4, hs3, hs4]
    norm_num
  have hrhs : (1 / 4 : ℝ) * Matrix.schattenNorm 4 (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 4 +
      (1 / 3 : ℝ) * Matrix.schattenNorm 3 (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 3 *
        Matrix.schattenNorm 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (1 / 8 : ℝ) * Matrix.schattenNorm 4 (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 4 +
      (1 / 4 : ℝ) * Matrix.schattenNorm 2 (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 *
        Matrix.schattenNorm 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 +
      (1 / 24 : ℝ) * Matrix.schattenNorm 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 4 = 19 / 4 := by
    rw [hs1, hs2, hs3, hs4]
    norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

private lemma fin_sum_univ_five {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_four]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  abel

private lemma orderedPartitionFinset_five_one :
    orderedPartitionFinset 5 1 = {![5, 0, 0, 0, 0]} := by
  ext β
  rw [Finset.mem_singleton, mem_orderedPartitionFinset]
  refine ⟨fun ⟨_, hsum, _, hz⟩ ↦ ?_, ?_⟩
  · have hz1 : β 1 = 0 := hz 1 (by decide)
    have hz2 : β 2 = 0 := hz 2 (by decide)
    have hz3 : β 3 = 0 := hz 3 (by decide)
    have hz4 : β 4 = 0 := hz 4 (by decide)
    have hsum' : β 0 + β 1 + β 2 + β 3 + β 4 = 5 := by rw [← fin_sum_univ_five]; exact hsum
    ext i; fin_cases i <;> simp <;> omega
  · rintro rfl
    exact ⟨by decide, by decide, by decide, by decide⟩

private lemma orderedPartitionFinset_five_two :
    orderedPartitionFinset 5 2 = {![4, 1, 0, 0, 0], ![3, 2, 0, 0, 0]} := by
  ext β
  rw [Finset.mem_insert, Finset.mem_singleton, mem_orderedPartitionFinset]
  refine ⟨fun ⟨hant, hsum, hpos, hz⟩ ↦ ?_, ?_⟩
  · have h01 : β 1 ≤ β 0 := hant (by decide)
    have hp1 : β 1 ≠ 0 := hpos 1 (by decide)
    have hz2 : β 2 = 0 := hz 2 (by decide)
    have hz3 : β 3 = 0 := hz 3 (by decide)
    have hz4 : β 4 = 0 := hz 4 (by decide)
    have hsum' : β 0 + β 1 + β 2 + β 3 + β 4 = 5 := by rw [← fin_sum_univ_five]; exact hsum
    have hcases : (β 0 = 4 ∧ β 1 = 1) ∨ (β 0 = 3 ∧ β 1 = 2) := by omega
    rcases hcases with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩
    · left; ext i; fin_cases i <;> simp [hb0, hb1, hz2, hz3, hz4]
    · right; ext i; fin_cases i <;> simp [hb0, hb1, hz2, hz3, hz4]
  · rintro (rfl | rfl) <;> exact ⟨by decide, by decide, by decide, by decide⟩

private lemma orderedPartitionFinset_five_three :
    orderedPartitionFinset 5 3 = {![3, 1, 1, 0, 0], ![2, 2, 1, 0, 0]} := by
  ext β
  rw [Finset.mem_insert, Finset.mem_singleton, mem_orderedPartitionFinset]
  refine ⟨fun ⟨hant, hsum, hpos, hz⟩ ↦ ?_, ?_⟩
  · have h01 : β 1 ≤ β 0 := hant (by decide)
    have h12 : β 2 ≤ β 1 := hant (by decide)
    have hp2 : β 2 ≠ 0 := hpos 2 (by decide)
    have hz3 : β 3 = 0 := hz 3 (by decide)
    have hz4 : β 4 = 0 := hz 4 (by decide)
    have hsum' : β 0 + β 1 + β 2 + β 3 + β 4 = 5 := by rw [← fin_sum_univ_five]; exact hsum
    have hcases : (β 0 = 3 ∧ β 1 = 1 ∧ β 2 = 1) ∨ (β 0 = 2 ∧ β 1 = 2 ∧ β 2 = 1) := by omega
    rcases hcases with ⟨hb0, hb1, hb2⟩ | ⟨hb0, hb1, hb2⟩
    · left; ext i; fin_cases i <;> simp [hb0, hb1, hb2, hz3, hz4]
    · right; ext i; fin_cases i <;> simp [hb0, hb1, hb2, hz3, hz4]
  · rintro (rfl | rfl) <;> exact ⟨by decide, by decide, by decide, by decide⟩

private lemma orderedPartitionFinset_five_four :
    orderedPartitionFinset 5 4 = {![2, 1, 1, 1, 0]} := by
  ext β
  rw [Finset.mem_singleton, mem_orderedPartitionFinset]
  refine ⟨fun ⟨hant, hsum, hpos, hz⟩ ↦ ?_, ?_⟩
  · have h01 : β 1 ≤ β 0 := hant (by decide)
    have h12 : β 2 ≤ β 1 := hant (by decide)
    have h23 : β 3 ≤ β 2 := hant (by decide)
    have hp3 : β 3 ≠ 0 := hpos 3 (by decide)
    have hz4 : β 4 = 0 := hz 4 (by decide)
    have hsum' : β 0 + β 1 + β 2 + β 3 + β 4 = 5 := by rw [← fin_sum_univ_five]; exact hsum
    ext i; fin_cases i <;> simp <;> omega
  · rintro rfl
    exact ⟨by decide, by decide, by decide, by decide⟩

private lemma orderedPartitionFinset_five_five :
    orderedPartitionFinset 5 5 = {![1, 1, 1, 1, 1]} := by
  ext β
  rw [Finset.mem_singleton, mem_orderedPartitionFinset]
  refine ⟨fun ⟨_, hsum, hpos, _⟩ ↦ ?_, ?_⟩
  · have hp0 : β 0 ≠ 0 := hpos 0 (by decide)
    have hp1 : β 1 ≠ 0 := hpos 1 (by decide)
    have hp2 : β 2 ≠ 0 := hpos 2 (by decide)
    have hp3 : β 3 ≠ 0 := hpos 3 (by decide)
    have hp4 : β 4 ≠ 0 := hpos 4 (by decide)
    have hsum' : β 0 + β 1 + β 2 + β 3 + β 4 = 5 := by rw [← fin_sum_univ_five]; exact hsum
    ext i; fin_cases i <;> simp <;> omega
  · rintro rfl
    exact ⟨by decide, by decide, by decide, by decide⟩

/-- Explicit Schatten norm expansion of `c_{n,5} N_5(A)^5` for `0 < n`. -/
theorem normNq_five_schatten {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (sphereNormConst n 5 : ℝ) * normNq n 5 A ^ 5 =
      (1 / 5 : ℝ) * Matrix.schattenNorm 5 A ^ 5 +
        (1 / 4 : ℝ) * Matrix.schattenNorm 4 A ^ 4 * Matrix.schattenNorm 1 A +
        (1 / 6 : ℝ) * Matrix.schattenNorm 3 A ^ 3 * Matrix.schattenNorm 2 A ^ 2 +
        (1 / 6 : ℝ) * Matrix.schattenNorm 3 A ^ 3 * Matrix.schattenNorm 1 A ^ 2 +
        (1 / 8 : ℝ) * Matrix.schattenNorm 2 A ^ 4 * Matrix.schattenNorm 1 A +
        (1 / 12 : ℝ) * Matrix.schattenNorm 2 A ^ 2 * Matrix.schattenNorm 1 A ^ 3 +
        (1 / 120 : ℝ) * Matrix.schattenNorm 1 A ^ 5 := by
  have h := normNq_schatten_orderedPartition hn (by decide : 0 < 5) A
  have hIcc : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num] at h
  rw [h, hIcc]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)), Finset.sum_singleton,
    orderedPartitionFinset_five_one, orderedPartitionFinset_five_two,
    orderedPartitionFinset_five_three, orderedPartitionFinset_five_four,
    orderedPartitionFinset_five_five,
    Finset.sum_insert
      (by decide : (![4, 1, 0, 0, 0] : Fin 5 → ℕ) ∉ ({![3, 2, 0, 0, 0]} : Finset _)),
    Finset.sum_insert
      (by decide : (![3, 1, 1, 0, 0] : Fin 5 → ℕ) ∉ ({![2, 2, 1, 0, 0]} : Finset _))]
  have hc1 : orderedPartitionCentralizer 5 ![5, 0, 0, 0, 0] = 5 := by decide
  have hc2a : orderedPartitionCentralizer 5 ![4, 1, 0, 0, 0] = 4 := by decide
  have hc2b : orderedPartitionCentralizer 5 ![3, 2, 0, 0, 0] = 6 := by decide
  have hc3a : orderedPartitionCentralizer 5 ![3, 1, 1, 0, 0] = 6 := by decide
  have hc3b : orderedPartitionCentralizer 5 ![2, 2, 1, 0, 0] = 8 := by decide
  have hc4 : orderedPartitionCentralizer 5 ![2, 1, 1, 1, 0] = 12 := by decide
  have hc5 : orderedPartitionCentralizer 5 ![1, 1, 1, 1, 1] = 120 := by decide
  have hf1 : (Finset.univ.filter fun t : Fin 5 ↦ t.val < 1) = {0} := by decide
  have hf2 : (Finset.univ.filter fun t : Fin 5 ↦ t.val < 2) = {0, 1} := by decide
  have hf3 : (Finset.univ.filter fun t : Fin 5 ↦ t.val < 3) = {0, 1, 2} := by decide
  have hf4 : (Finset.univ.filter fun t : Fin 5 ↦ t.val < 4) = {0, 1, 2, 3} := by decide
  have hf5 : (Finset.univ.filter fun t : Fin 5 ↦ t.val < 5) = {0, 1, 2, 3, 4} := by decide
  rw [hc1, hc2a, hc2b, hc3a, hc3b, hc4, hc5, hf1, hf2, hf3, hf4, hf5]
  simp only [Finset.prod_insert (by decide : (0 : Fin 5) ∉ ({1} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (1 : Fin 5) ∉ ({2} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (0 : Fin 5) ∉ ({1, 2, 3} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (1 : Fin 5) ∉ ({2, 3} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (2 : Fin 5) ∉ ({3} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (0 : Fin 5) ∉ ({1, 2, 3, 4} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
    Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons,
    Nat.cast_one, Nat.cast_ofNat]
  ring

/-! ### Two-Parameter Norms `N_q^{(p)}`, Symmetric-Power Schatten Norms, and `Q`-Norms `N'_q` -/

private lemma singularValues_toEuclideanLin_abs_rpow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {p : ℝ} (hp : 0 < p) (i : Fin (Fintype.card (Fin n))) :
    (((CFC.abs A) ^ p).toEuclideanLin).singularValues i =
      (A.toEuclideanLin.singularValues i) ^ p := by
  have hB : (CFC.abs A).PosSemidef := Matrix.posSemidef_abs A
  have hBp : ((CFC.abs A) ^ p).PosSemidef := Matrix.posSemidef_rpow (CFC.abs A) p
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hBeig (j : Fin (Fintype.card (Fin n))) :
      (CFC.abs A).toEuclideanLin (b j) = (hB.isHermitian.eigenvalues₀ j : ℂ) • b j :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace j
  have hBpeig (j : Fin (Fintype.card (Fin n))) :
      ((CFC.abs A) ^ p).toEuclideanLin (b j) =
        ((hB.isHermitian.eigenvalues₀ j ^ p : ℝ) : ℂ) • b j := by
    rw [CFC.rpow_eq_cfc_real (CFC.abs_nonneg A)]
    exact hB.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul
      (fun x : ℝ ↦ x ^ p) (hBeig j)
  have hb (j : Fin (Fintype.card (Fin n))) :
      (LinearMap.adjoint ((CFC.abs A) ^ p).toEuclideanLin ∘ₗ
          ((CFC.abs A) ^ p).toEuclideanLin) (b j) =
        (((hB.isHermitian.eigenvalues₀ j ^ p) ^ 2 : ℝ) : ℂ) • b j := by
    rw [LinearMap.comp_apply, hBpeig j, map_smul,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hBp.isHermitian.eq, hBpeig j, smul_smul, ← Complex.ofReal_mul, ← sq]
  have hanti : Antitone fun j : Fin (Fintype.card (Fin n)) ↦
      (hB.isHermitian.eigenvalues₀ j ^ p) ^ 2 :=
    fun _ _ hjk ↦ pow_le_pow_left₀
      (Real.rpow_nonneg (hB.eigenvalues₀_nonneg _) p)
      (Real.rpow_le_rpow (hB.eigenvalues₀_nonneg _)
        (hB.isHermitian.eigenvalues₀_antitone hjk) hp.le) 2
  have hsq :=
    ((CFC.abs A) ^ p).toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      b hanti hb i
  have heq := (sq_eq_sq₀ (((CFC.abs A) ^ p).toEuclideanLin.singularValues_nonneg _)
    (Real.rpow_nonneg (hB.eigenvalues₀_nonneg i) p)).mp hsq
  rw [heq, Matrix.singularValues_toEuclideanLin_eq_eigenvalues₀_abs]

/-- Scalar homogeneity `N_q^{(p)}(c • A) = ‖c‖ * N_q^{(p)}(A)` for `0 < q` and `0 < p`. -/
theorem normNqP_smul (n : ℕ) {q p : ℝ} (hq : 0 < q) (hp : 0 < p) (c : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqP n q p (c • A) = ‖c‖ * normNqP n q p A := by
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
  have hrpow_smul : (‖c‖ • CFC.abs A) ^ p = (‖c‖ ^ p) • ((CFC.abs A) ^ p) := by
    have hnn_A : 0 ≤ CFC.abs A := CFC.abs_nonneg A
    have hnn_sm : 0 ≤ ‖c‖ • CFC.abs A := ((Matrix.posSemidef_abs A).smul (norm_nonneg c)).nonneg
    rw [CFC.rpow_eq_cfc_real hnn_sm, CFC.rpow_eq_cfc_real hnn_A]
    rcases eq_or_ne c 0 with rfl | hc
    · simp [Real.zero_rpow hp.ne']
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hsm_cfc : ‖c‖ • CFC.abs A = cfc (fun t : ℝ ↦ ‖c‖ • t) (CFC.abs A) := by
        rw [cfc_smul ‖c‖ (fun t : ℝ ↦ t) (CFC.abs A), cfc_id' ℝ (CFC.abs A)]
      rw [hsm_cfc, ← cfc_comp (fun t : ℝ ↦ t ^ p) (fun t : ℝ ↦ ‖c‖ • t) (CFC.abs A),
        ← cfc_smul (‖c‖ ^ p) (fun t : ℝ ↦ t ^ p) (CFC.abs A)]
      refine cfc_congr fun t ht ↦ ?_
      dsimp only [Function.comp_def, smul_eq_mul]
      exact Real.mul_rpow hc_pos.le (spectrum_nonneg_of_nonneg hnn_A ht)
  rw [normNqP_def, normNqP_def, habs_smul, hrpow_smul]
  have hcast_smul : (‖c‖ ^ p) • ((CFC.abs A) ^ p) =
      ((‖c‖ ^ p : ℝ) : ℂ) • ((CFC.abs A) ^ p) := by
    ext i j
    simp [Complex.real_smul]
  rw [hcast_smul, normNq_smul n hq, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg c) p),
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p) (normNq_nonneg n q _),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Two-sided unitary invariance `N_q^{(p)}(U A V) = N_q^{(p)}(A)` for `0 < q`. -/
theorem normNqP_unitary_mul_mul_unitary {n : ℕ} {q : ℝ} (hq : 0 < q) (p : ℝ)
    (U V : Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqP n q p ((U : Matrix (Fin n) (Fin n) ℂ) * A * (V : Matrix (Fin n) (Fin n) ℂ)) =
      normNqP n q p A := by
  rw [Matrix.mul_assoc, normNqP_unitary_mul q p U, normNqP_mul_unitary hq p A V]

/-- Triangle inequality for `N_q^{(p)}` when `1 ≤ q` and `1 ≤ p`, proved via the `p`-convexified
symmetric gauge of `N_q`. -/
theorem normNqP_add_le {n : ℕ} {q p : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    normNqP n q p (A + B) ≤ normNqP n q p A + normNqP n q p B := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨g, hg, hg_eq⟩ :=
    (unitarilyInvariantSeminormNq n hq).exists_isSymmetricGauge_forall_map_eq
  let e : Fin n ≃ Fin (finrank ℂ (EuclideanSpace ℂ (Fin n))) :=
    finCongr ((finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin n)).trans (Fintype.card_fin n)).symm
  let Φ : Seminorm ℝ (Fin n → ℝ) := g.comp (LinearMap.funLeft ℝ ℝ e.symm)
  have hΦ : Φ.IsSymmetricGauge := hg.comp_funLeft e.symm
  let Np : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) :=
    TauCeti.UnitarilyInvariantSeminorm.ofIsSymmetricGauge
      (Seminorm.IsSymmetricGauge.pNorm p hp Φ hΦ)
      (Seminorm.IsSymmetricGauge.isSymmetricGauge_pNorm p hp Φ hΦ)
  have hNp_eq : ∀ X : Matrix (Fin n) (Fin n) ℂ, Np X.toEuclideanLin = normNqP n q p X := by
    intro X
    rw [TauCeti.UnitarilyInvariantSeminorm.ofIsSymmetricGauge_apply,
      Seminorm.IsSymmetricGauge.pNorm_apply, normNqP_def,
      ← unitarilyInvariantSeminormNq_toEuclideanLin n hq ((CFC.abs X) ^ p), hg_eq]
    congr 1
    rw [Seminorm.comp_apply]
    congr 1
    ext j
    simp only [LinearMap.funLeft_apply]
    let j' : Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm (e.symm j)
    have hj_val : (e.symm j : ℕ) = (j' : ℕ) := rfl
    have hj'_val : (j' : ℕ) = (j : ℕ) := rfl
    rw [hj_val, abs_of_nonneg (X.toEuclideanLin.singularValues_nonneg _),
      ← singularValues_toEuclideanLin_abs_rpow X hp_pos j', hj'_val]
  rw [← hNp_eq (A + B), ← hNp_eq A, ← hNp_eq B, map_add Matrix.toEuclideanLin]
  exact map_add_le_add Np _ _

/-- The unitarily invariant seminorm on `EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)`
induced by `normNqP n q p` for `1 ≤ q` and `1 ≤ p`. -/
def unitarilyInvariantSeminormNqP (n : ℕ) {q p : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p) :
    TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) where
  toFun T := normNqP n q p (Matrix.toEuclideanLin.symm T)
  map_zero' := by
    rw [map_zero]
    exact normNqP_zero n (zero_lt_one.trans_le hq) (zero_lt_one.trans_le hp)
  add_le' S T := by
    rw [map_add]
    exact normNqP_add_le hq hp _ _
  neg' T := by
    rw [← neg_one_smul ℂ T, map_smul,
      normNqP_smul n (zero_lt_one.trans_le hq) (zero_lt_one.trans_le hp), norm_neg, norm_one,
      one_mul]
  smul' c T := by
    rw [map_smul, normNqP_smul n (zero_lt_one.trans_le hq) (zero_lt_one.trans_le hp)]
  map_linearIsometryEquiv_comp_comp' U V T := by
    change normNqP n q p
        (Matrix.toEuclideanLin.symm ((U : _ →ₗ[ℂ] _) ∘ₗ T ∘ₗ (V : _ →ₗ[ℂ] _))) =
      normNqP n q p (Matrix.toEuclideanLin.symm T)
    rw [toEuclideanLin_symm_comp_comp]
    exact normNqP_unitary_mul_mul_unitary (zero_lt_one.trans_le hq) p
      (linearIsometryEquivToUnitary U) (linearIsometryEquivToUnitary V)
      (Matrix.toEuclideanLin.symm T)

/-- Unapplied coercion expansion of `unitarilyInvariantSeminormNqP`. -/
theorem unitarilyInvariantSeminormNqP_def (n : ℕ) {q p : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p) :
    ⇑(unitarilyInvariantSeminormNqP n hq hp) =
      fun T ↦ normNqP n q p (Matrix.toEuclideanLin.symm T) := by
  rfl

/-- Evaluation of `unitarilyInvariantSeminormNqP` at `T`. -/
@[simp, grind =]
theorem unitarilyInvariantSeminormNqP_apply (n : ℕ) {q p : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p)
    (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) :
    unitarilyInvariantSeminormNqP n hq hp T = normNqP n q p (Matrix.toEuclideanLin.symm T) := by
  rfl

/-- Evaluation of `unitarilyInvariantSeminormNqP` on `A.toEuclideanLin`. -/
theorem unitarilyInvariantSeminormNqP_toEuclideanLin (n : ℕ) {q p : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    unitarilyInvariantSeminormNqP n hq hp A.toEuclideanLin = normNqP n q p A := by
  rw [unitarilyInvariantSeminormNqP_apply, Matrix.toEuclideanLin.symm_apply_apply]

/-- Definiteness of `unitarilyInvariantSeminormNqP` for `1 ≤ q` and `1 ≤ p`. -/
theorem unitarilyInvariantSeminormNqP_eq_zero_iff {n : ℕ} {q p : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p)
    {T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)} :
    unitarilyInvariantSeminormNqP n hq hp T = 0 ↔ T = 0 := by
  rw [unitarilyInvariantSeminormNqP_apply,
    normNqP_eq_zero_iff (zero_lt_one.trans_le hq) (zero_lt_one.trans_le hp),
    LinearEquiv.map_eq_zero_iff]

/-- Ordered-partition Schatten norm expansion of `c_{n,k} N_k^{(p)}(A)^{p k}` for `0 < n`,
`0 < k`, and `1 ≤ p`. -/
theorem normNqP_schatten_orderedPartition {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    {p : ℝ} (hp : 1 ≤ p) (A : Matrix (Fin n) (Fin n) ℂ) :
    (sphereNormConst n k : ℝ) * normNqP n (k : ℝ) p A ^ (p * (k : ℝ)) =
      ∑ l ∈ Finset.Icc 1 k,
        ∑ β ∈ orderedPartitionFinset k l,
          (orderedPartitionCentralizer k β : ℝ)⁻¹ *
            ∏ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.val < l),
              Matrix.schattenNorm (p * (β t : ℝ)) A ^ (p * (β t : ℝ)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpow : normNqP n (k : ℝ) p A ^ (p * (k : ℝ)) =
      normNq n (k : ℝ) ((CFC.abs A) ^ p) ^ k := by
    rw [normNqP_def, ← Real.rpow_mul (normNq_nonneg n (k : ℝ) _),
      one_div_mul_eq_div, mul_div_cancel_left₀ (k : ℝ) hp_pos.ne', Real.rpow_natCast]
  rw [hpow, normNq_schatten_orderedPartition hn hk ((CFC.abs A) ^ p)]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  have ht_lt : t.val < l := (Finset.mem_filter.mp ht).2
  have hbt_pos : 0 < β t :=
    Nat.pos_of_ne_zero ((mem_orderedPartitionFinset.mp hβ).2.2.1 t ht_lt)
  have hbt_rpos : (0 : ℝ) < (β t : ℝ) := Nat.cast_pos.mpr hbt_pos
  have hpbt_pos : 0 < p * (β t : ℝ) := mul_pos hp_pos hbt_rpos
  rw [← Real.rpow_natCast (Matrix.schattenNorm (β t : ℝ) ((CFC.abs A) ^ p)) (β t),
    Matrix.schattenNorm_rpow_eq hbt_rpos ((CFC.abs A) ^ p),
    Matrix.schattenNorm_rpow_eq hpbt_pos A,
    Matrix.abs_of_posSemidef (Matrix.posSemidef_rpow (CFC.abs A) p)]
  congr 2
  have hnn : 0 ≤ CFC.abs A := CFC.abs_nonneg A
  have hnn_p : 0 ≤ (CFC.abs A) ^ p := (Matrix.posSemidef_rpow (CFC.abs A) p).nonneg
  rw [CFC.rpow_eq_cfc_real hnn_p, CFC.rpow_eq_cfc_real hnn,
    ← cfc_comp (fun x : ℝ ↦ x ^ (β t : ℝ)) (fun x : ℝ ↦ x ^ p) (CFC.abs A),
    CFC.rpow_eq_cfc_real hnn]
  refine cfc_congr fun x hx ↦ ?_
  exact (Real.rpow_mul (spectrum_nonneg_of_nonneg hnn hx) p (β t : ℝ)).symm

/-- Commutation of trace with fractional powers on symmetric tensor powers of positive
semidefinite matrices: `tr(∨^k (B^α)) = tr((∨^k B)^α)` for `0 ≤ B` and `α : ℝ`. -/
theorem trace_symm_rpow_eq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : 0 ≤ B) (k : ℕ) (α : ℝ) :
    LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
        (SymmetricPower.map (ι := Fin k) (B ^ α).toEuclideanLin) =
      LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
        (((SymmetricPower.map (ι := Fin k) B.toEuclideanLin).toContinuousLinearMap ^ α :
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →L[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) := by
  rw [SymmetricPower.coe_rpow_map_eq_map_rpow hB k α]

/-- Commutation of trace with modulus powers on symmetric tensor powers:
`tr(∨^k |A|^p) = tr(|∨^k A|^p)` for `p : ℝ`. -/
theorem trace_symm_abs_rpow_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (p : ℝ) :
    LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
        (SymmetricPower.map (ι := Fin k) ((CFC.abs A) ^ p).toEuclideanLin) =
      LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
        (((CFC.abs
            (SymmetricPower.map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap) ^ p :
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →L[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :
          Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) := by
  rw [SymmetricPower.abs_map_eq_map_abs A k,
    ← SymmetricPower.coe_rpow_map_eq_map_rpow (CFC.abs_nonneg A) k p]

/-- Exact identity relating the two-parameter norm `N_k^{(p)}(A)` to the `p`-Schatten norm of the
`k`-th symmetric tensor power `∨^k A` for `0 < n`, `0 < k`, and `1 ≤ p`. -/
theorem sphereNormConst_rpow_mul_normNqP_eq_schattenNorm_symm {n : ℕ} (hn : 0 < n)
    {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : 1 ≤ p) (A : Matrix (Fin n) (Fin n) ℂ) :
    have _ : FiniteDimensional ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :=
      Module.Basis.finiteDimensional_of_finite
        (SymmetricPower.symStdBasis ℂ (Fin k) (EuclideanSpace ℂ (Fin n)))
    (sphereNormConst n k : ℝ) ^ (1 / ((k : ℝ) * p)) * normNqP n (k : ℝ) p A =
      ContinuousLinearMap.schattenNorm p
        (SymmetricPower.map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap ^
          (1 / (k : ℝ)) := by
  intro _
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set S := ContinuousLinearMap.schattenNorm p
    (SymmetricPower.map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap
  have hS_nn : 0 ≤ S := ContinuousLinearMap.schattenNorm_nonneg p _
  have hSp : S ^ p =
      (sphereNormConst n k : ℝ) * normNqP n (k : ℝ) p A ^ (p * (k : ℝ)) := by
    rw [ContinuousLinearMap.schattenNorm_rpow_eq hp_pos,
      SymmetricPower.trace_abs_map_rpow_eq_integral hn A k p,
      ← sphereNormConst_def, normNqP_rpow_mul_eq n hk_pos hp_pos A]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [Real.rpow_natCast]
  have hrpow := congrArg (· ^ (1 / ((k : ℝ) * p))) hSp
  have hlhs : (S ^ p) ^ (1 / ((k : ℝ) * p)) = S ^ (1 / (k : ℝ)) := by
    rw [← Real.rpow_mul hS_nn]
    congr 1
    field_simp [hk_pos.ne', hp_pos.ne']
  have hrhs :
      ((sphereNormConst n k : ℝ) * normNqP n (k : ℝ) p A ^ (p * (k : ℝ))) ^
          (1 / ((k : ℝ) * p)) =
        (sphereNormConst n k : ℝ) ^ (1 / ((k : ℝ) * p)) *
          normNqP n (k : ℝ) p A := by
    rw [Real.mul_rpow (Nat.cast_nonneg _)
        (Real.rpow_nonneg (normNqP_nonneg n (k : ℝ) p A) _),
      ← Real.rpow_mul (normNqP_nonneg n (k : ℝ) p A)]
    have hexp : (p * (k : ℝ)) * (1 / ((k : ℝ) * p)) = 1 := by
      field_simp [hk_pos.ne', hp_pos.ne']
    rw [hexp, Real.rpow_one]
  rw [hlhs, hrhs] at hrpow
  exact hrpow.symm

/-- Exact identity relating the two-parameter norm `N_k^{(p)}(A)` to the upstream
`TauCeti.UnitarilyInvariantSeminorm.schatten` `p`-seminorm of `∨^k A` for `0 < n`, `0 < k`, and
`1 ≤ p`. -/
theorem sphereNormConst_rpow_mul_normNqP_eq_tauCeti_schatten_symm {n : ℕ} (hn : 0 < n)
    {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : 1 ≤ p) (A : Matrix (Fin n) (Fin n) ℂ) :
    have _ : FiniteDimensional ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) :=
      Module.Basis.finiteDimensional_of_finite
        (SymmetricPower.symStdBasis ℂ (Fin k) (EuclideanSpace ℂ (Fin n)))
    have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    (sphereNormConst n k : ℝ) ^ (1 / ((k : ℝ) * p)) * normNqP n (k : ℝ) p A =
      TauCeti.UnitarilyInvariantSeminorm.schatten ℂ
          (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n))) (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
          (ENNReal.ofReal p) (SymmetricPower.map (ι := Fin k) A.toEuclideanLin) ^
        (1 / (k : ℝ)) := by
  intro _ _
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
  have hbridge :=
    ContinuousLinearMap.schattenNorm_eq_tauCeti_schatten
      (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
      (SymmetricPower.map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap
  rw [htoReal] at hbridge
  rw [sphereNormConst_rpow_mul_normNqP_eq_schattenNorm_symm hn hk hp A, hbridge]
  rfl

/-- `Q`-norm representation `N'_q(A) = √(N_q(Aᴴ A))`. -/
theorem normNqPrime_eq_sqrt_normNq_conjTranspose_mul (n : ℕ) (q : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqPrime n q A = √(normNq n q (Aᴴ * A)) := by
  rw [normNqPrime_def, normNqP_def, Real.sqrt_eq_rpow]
  have hsq : (CFC.abs A) ^ (2 : ℝ) = Aᴴ * A := by
    have h2 : (CFC.abs A) ^ (2 : ℝ) = (CFC.abs A) ^ (2 : ℕ) :=
      posSemidef_rpow_nat_eq_pow (Matrix.posSemidef_abs A) two_pos
    rw [h2, sq, Matrix.abs_mul_self]
  rw [hsq]

/-- Scalar homogeneity of the `Q`-norm `N'_q` for `0 < q`. -/
theorem normNqPrime_smul (n : ℕ) {q : ℝ} (hq : 0 < q) (c : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqPrime n q (c • A) = ‖c‖ * normNqPrime n q A :=
  normNqP_smul n hq two_pos c A

/-- Triangle inequality for the `Q`-norm `N'_q` when `1 ≤ q`. -/
theorem normNqPrime_add_le {n : ℕ} {q : ℝ} (hq : 1 ≤ q) (A B : Matrix (Fin n) (Fin n) ℂ) :
    normNqPrime n q (A + B) ≤ normNqPrime n q A + normNqPrime n q B :=
  normNqP_add_le hq (by norm_num) A B

/-- Two-sided unitary invariance of the `Q`-norm `N'_q` for `0 < q`. -/
theorem normNqPrime_unitary_mul_mul_unitary {n : ℕ} {q : ℝ} (hq : 0 < q)
    (U V : Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    normNqPrime n q ((U : Matrix (Fin n) (Fin n) ℂ) * A * (V : Matrix (Fin n) (Fin n) ℂ)) =
      normNqPrime n q A :=
  normNqP_unitary_mul_mul_unitary hq 2 U V A

/-- The unitarily invariant seminorm on `EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)`
induced by `normNqPrime n q` for `1 ≤ q`. -/
def unitarilyInvariantSeminormNqPrime (n : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) :=
  unitarilyInvariantSeminormNqP n hq (by norm_num : (1 : ℝ) ≤ 2)

/-- Unapplied coercion expansion of `unitarilyInvariantSeminormNqPrime`. -/
theorem unitarilyInvariantSeminormNqPrime_def (n : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ⇑(unitarilyInvariantSeminormNqPrime n hq) =
      fun T ↦ normNqPrime n q (Matrix.toEuclideanLin.symm T) := by
  rfl

/-- Evaluation of `unitarilyInvariantSeminormNqPrime` at `T`. -/
@[simp, grind =]
theorem unitarilyInvariantSeminormNqPrime_apply (n : ℕ) {q : ℝ} (hq : 1 ≤ q)
    (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) :
    unitarilyInvariantSeminormNqPrime n hq T =
      normNqPrime n q (Matrix.toEuclideanLin.symm T) := by
  rfl

/-- Evaluation of `unitarilyInvariantSeminormNqPrime` on `A.toEuclideanLin`. -/
theorem unitarilyInvariantSeminormNqPrime_toEuclideanLin (n : ℕ) {q : ℝ} (hq : 1 ≤ q)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    unitarilyInvariantSeminormNqPrime n hq A.toEuclideanLin = normNqPrime n q A := by
  rw [unitarilyInvariantSeminormNqPrime_apply, Matrix.toEuclideanLin.symm_apply_apply]

/-- Definiteness of `unitarilyInvariantSeminormNqPrime` for `1 ≤ q`. -/
theorem unitarilyInvariantSeminormNqPrime_eq_zero_iff {n : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)} :
    unitarilyInvariantSeminormNqPrime n hq T = 0 ↔ T = 0 :=
  unitarilyInvariantSeminormNqP_eq_zero_iff hq (by norm_num : (1 : ℝ) ≤ 2)

/-! ### Spherical Inner-Product Moment and Hilbert–Schmidt Identity for `T_{A,k}` -/

/-- Exact `2k`-th spherical inner-product moment `c_{n,k} ∫_{S^{2n-1}} |⟨μ, z⟩|^{2k} dσ(μ) =
‖z‖_2^{2k}` for `0 < n` and any `z ∈ ℂ^n`. -/
theorem sphereNormConst_mul_integral_inner_pow {n : ℕ} (hn : 0 < n) (k : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    (sphereNormConst n k : ℝ) *
        ∫ μ, ‖⟪μ.val, z⟫_ℂ‖ ^ (2 * k) ∂(complexSphereMeasure n) =
      ‖z‖ ^ (2 * k) := by
  have hsymm : (fun μ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖⟪μ.val, z⟫_ℂ‖ ^ (2 * k)) =
      fun μ ↦ ‖⟪z, μ.val⟫_ℂ‖ ^ (2 * k) := by
    ext μ
    rw [norm_inner_symm]
  rw [hsymm]
  exact integral_complexSphere_abs_inner_pow_two_mul hn k z

/-- Squared Hilbert–Schmidt norm identity `c_{n,k} ‖T_{A,k}‖_{(2)}^2 = ∫_{S^{2n-1}} ‖Aξ‖_2^{2k}
dσ(ξ)` for `0 < n`. -/
theorem sphereNormConst_mul_hilbertSchmidtNorm_sq_integralOpTA {n : ℕ} (hn : 0 < n) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (sphereNormConst n k : ℝ) * (integralOpTA n k A).hilbertSchmidtNorm ^ 2 =
      ∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n) := by
  rw [hilbertSchmidtNorm_sq_integralOpTA, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  exact sphereNormConst_mul_integral_inner_pow hn k (A.toEuclideanLin ξ.val)

/-- Scaled Hilbert–Schmidt norm identity
`c_{n,k}^{1/(2k)} ‖T_{A,k}‖_{(2)}^{1/k} = (∫_{S^{2n-1}} ‖Aξ‖_2^{2k} dσ(ξ))^{1/(2k)}`
for `0 < n` and `0 < k`. -/
theorem sphereNormConst_rpow_mul_hilbertSchmidtNorm_integralOpTA {n : ℕ} (hn : 0 < n)
    {k : ℕ} (hk : 0 < k) (A : Matrix (Fin n) (Fin n) ℂ) :
    (sphereNormConst n k : ℝ) ^ (1 / (2 * (k : ℝ))) *
        (integralOpTA n k A).hilbertSchmidtNorm ^ (1 / (k : ℝ)) =
      (∫ ξ, ‖A.toEuclideanLin ξ.val‖ ^ (2 * k) ∂(complexSphereMeasure n)) ^
        (1 / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hhs_nn : 0 ≤ (integralOpTA n k A).hilbertSchmidtNorm := by
    have : IsSeparable (complexSphereMeasure n) :=
      isSeparable_of_sigmaFinite (complexSphereMeasure n)
    have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
    have : TopologicalSpace.SeparableSpace (Lp ℂ 2 (complexSphereMeasure n)) := inferInstance
    rw [integralOpTA_def, MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq]
    exact norm_nonneg _
  rw [← sphereNormConst_mul_hilbertSchmidtNorm_sq_integralOpTA hn k A,
    Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg _)]
  congr 1
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hhs_nn, Nat.cast_ofNat]
  congr 1
  field_simp [hk_pos.ne']

/-- Scaled Hilbert–Schmidt norm identity in terms of the `Q`-norm `N'_k(A)` for `0 < n` and
`0 < k`. -/
theorem sphereNormConst_rpow_mul_hilbertSchmidtNorm_eq_normNqPrime {n : ℕ} (hn : 0 < n)
    {k : ℕ} (hk : 0 < k) (A : Matrix (Fin n) (Fin n) ℂ) :
    (sphereNormConst n k : ℝ) ^ (1 / (2 * (k : ℝ))) *
        (integralOpTA n k A).hilbertSchmidtNorm ^ (1 / (k : ℝ)) =
      normNqPrime n (k : ℝ) A := by
  rw [sphereNormConst_rpow_mul_hilbertSchmidtNorm_integralOpTA hn hk A,
    normNqPrime_eq_integral n (k : ℝ) A]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]

end Papers.arxiv_2106_03810

end
