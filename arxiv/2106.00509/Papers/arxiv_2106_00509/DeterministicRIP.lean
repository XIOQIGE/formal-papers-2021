module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Sun, Liantao Wu, Zhi Wang, "Towards
   Efficient Compressive Data Collection in the Internet of Things", arXiv:2106.00509 (v1),
   https://arxiv.org/abs/2106.00509. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BhatiaDavis
public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

/-!
# Gershgorin Eigenvalue Localization and Deterministic Gram RIP Criterion

This module formalizes the deterministic eigenvalue-localization and Restricted Isometry Property
(RIP) results from Section 3.2 of Peng Sun, Liantao Wu, and Zhi Wang (*Towards Efficient
Compressive Data Collection in the Internet of Things*, `arXiv:2106.00509v1`), together with the
deterministic $\ell_1$ recovery bridge via Candès's RIP theorem:

1. **Gershgorin circle theorem (Lemma 1, ``, Eq. 11)**: closed real Gershgorin
   discs `gershgorinClosedBall`, identification with `Matrix.gershgorinDisc`, and localization of
   all real and complex eigenvalues of a square real matrix inside the union of its Gershgorin
   discs (`real_eigenvalue_mem_iUnion_gershgorinDisc`,
   `complex_eigenvalue_mem_iUnion_gershgorinDisc`).
2. **Principal Gram submatrix RIP criterion and eigenvalue localization**:
   - `isRestrictedIsometry_of_gramSubmatrix_eigenvalues_mem_Ioo`: if for every nonempty index
     subset `T : Finset (Fin n)` with `T.card ≤ K`, all real eigenvalues of `gramSubmatrix Φ T`
     lie in `(1 - δK, 1 + δK)`, then `Φ` satisfies `Matrix.IsRestrictedIsometry Φ K δK`.
   - `gramSubmatrix_extremeEigenvalues_bounds` and `gramSubmatrix_eigenvalues_mem_Ioo`: under
     diagonal proximity `|(Φᵀ * Φ) i i - 1| < δd` and off-diagonal bound
     `|(Φᵀ * Φ) i j| < δo / K` (`i ≠ j`, `0 < K`), every principal Gram submatrix of size at most
     `K` has extreme and interior eigenvalues strictly inside `(1 - δK, 1 + δK)` (`δK = δd + δo`).
3. **Deterministic Gram RIP criterion (Lemma 2, ``)**:
   `isRestrictedIsometry_of_gram_diag_offDiag_lt` (together with
   `isRestrictedIsometry_zero_of_nonneg` at order `0`).
4. **Deterministic $\ell_1$ recovery bridge and `2 × 2` witness**:
   `vecL2Norm_sub_le_of_gram_diag_offDiag_lt` and `gram_rip_twoByTwo_witness`.

## Main declarations

- `gershgorinClosedBall`, `gershgorinClosedBall_def`, `mem_gershgorinClosedBall_iff`,
  `gershgorinClosedBall_eq_gershgorinDisc`.
- `real_eigenvalue_mem_iUnion_gershgorinDisc`, `complex_eigenvalue_mem_iUnion_gershgorinDisc`.
- `gramSubmatrix`, `gramSubmatrix_def`, `gramSubmatrix_apply`, `isHermitian_gramSubmatrix`.
- `isRestrictedIsometry_of_gramSubmatrix_eigenvalues_mem_Ioo`,
  `gramSubmatrix_extremeEigenvalues_bounds`, `gramSubmatrix_eigenvalues_mem_Ioo`.
- `isRestrictedIsometry_zero_of_nonneg`, `isRestrictedIsometry_of_gram_diag_offDiag_lt`.
- `vecL2Norm_sub_le_of_gram_diag_offDiag_lt`, `gram_rip_twoByTwo_witness`.

## Source correspondence

- `globecom21.tex` (`arXiv:2106.00509v1`, Section 3.2):
  - Principal Gram submatrix RIP criterion (line 435):
    `isRestrictedIsometry_of_gramSubmatrix_eigenvalues_mem_Ioo`.
  - `` (Lemma 1, Eq. 11): `gershgorinClosedBall`,
    `real_eigenvalue_mem_iUnion_gershgorinDisc`,
    `complex_eigenvalue_mem_iUnion_gershgorinDisc`.
  - Principal submatrix Gram eigenvalue localization: `gramSubmatrix`,
    `isHermitian_gramSubmatrix`, `gramSubmatrix_extremeEigenvalues_bounds`,
    `gramSubmatrix_eigenvalues_mem_Ioo`.
  - `` (Lemma 2): `isRestrictedIsometry_of_gram_diag_offDiag_lt`.
  - Deterministic $\ell_1$ recovery bridge: `vecL2Norm_sub_le_of_gram_diag_offDiag_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_00509

open scoped Matrix
open PaperLib

/-! ### 1. Gershgorin circle theorem -/

section GershgorinCircleTheorem

/-- The `i`-th real Gershgorin closed disc of `A : Matrix (Fin m) (Fin m) ℝ`, centered at `A i i`
with radius `∑ j ∈ Finset.univ.erase i, |A i j|`. -/
noncomputable def gershgorinClosedBall {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    Set ℝ :=
  Metric.closedBall (A i i) (∑ j ∈ Finset.univ.erase i, |A i j|)

/-- Definitional unfolding of `gershgorinClosedBall`. -/
theorem gershgorinClosedBall_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    gershgorinClosedBall A i =
      Metric.closedBall (A i i) (∑ j ∈ Finset.univ.erase i, |A i j|) :=
  by rfl

@[simp, grind =]
lemma mem_gershgorinClosedBall_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {i : Fin m} {μ : ℝ} :
    μ ∈ gershgorinClosedBall A i ↔ |μ - A i i| ≤ ∑ j ∈ Finset.univ.erase i, |A i j| := by
  rw [gershgorinClosedBall_def, Metric.mem_closedBall, Real.dist_eq]

/-- Identification of `gershgorinClosedBall` with `Matrix.gershgorinDisc`. -/
lemma gershgorinClosedBall_eq_gershgorinDisc {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    gershgorinClosedBall A i = A.gershgorinDisc i := by
  rw [gershgorinClosedBall_def, Matrix.gershgorinDisc_def, Matrix.offDiagRowSum_def]
  simp only [Real.norm_eq_abs]

/-- Every real eigenvalue `μ` of `Matrix.toLin' A` for `A : Matrix (Fin m) (Fin m) ℝ` lies in
`⋃ i : Fin m, gershgorinClosedBall A i`. -/
theorem real_eigenvalue_mem_iUnion_gershgorinDisc {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    μ ∈ ⋃ i : Fin m, gershgorinClosedBall A i := by
  simpa only [gershgorinClosedBall_eq_gershgorinDisc] using
    Matrix.eigenvalue_mem_iUnion_gershgorinDisc hμ

/-- Every complex eigenvalue `μ` of `A : Matrix (Fin m) (Fin m) ℝ` lies in the union of the
complex closed discs centered at `((A i i : ℝ) : ℂ)` with radii
`∑ j ∈ Finset.univ.erase i, |A i j|`. -/
theorem complex_eigenvalue_mem_iUnion_gershgorinDisc {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ) :
    μ ∈ ⋃ i : Fin m,
      Metric.closedBall ((A i i : ℝ) : ℂ) (∑ j ∈ Finset.univ.erase i, |A i j|) := by
  simpa only [Matrix.gershgorinDisc_def, Matrix.offDiagRowSum_def, Matrix.map_apply,
    Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs] using
    Matrix.eigenvalue_mem_iUnion_gershgorinDisc hμ

end GershgorinCircleTheorem

/-! ### 2. Principal submatrix Gram eigenvalue localization and RIP criterion -/

section GramSubmatrixLocalization

/-- Principal submatrix `(Φᵀ * Φ)_T` of the Gram matrix `Φᵀ * Φ` indexed by `T : Finset (Fin n)`.
-/
noncomputable def gramSubmatrix {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (T : Finset (Fin n)) : Matrix T T ℝ :=
  (Φᵀ * Φ).submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `gramSubmatrix`. -/
theorem gramSubmatrix_def {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ) (T : Finset (Fin n)) :
    gramSubmatrix Φ T = (Φᵀ * Φ).submatrix Subtype.val Subtype.val :=
  by rfl

@[simp, grind =]
lemma gramSubmatrix_apply {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ) (T : Finset (Fin n))
    (i j : T) :
    gramSubmatrix Φ T i j = (Φᵀ * Φ) i.1 j.1 :=
  by rfl

/-- Every principal Gram submatrix `gramSubmatrix Φ T` is real symmetric (`IsHermitian`). -/
lemma isHermitian_gramSubmatrix {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (T : Finset (Fin n)) :
    (gramSubmatrix Φ T).IsHermitian := by
  ext i j
  simp [gramSubmatrix_apply, Matrix.mul_apply, mul_comm]

private lemma vecL2NormSq_eq_dotProduct_restrict {n : ℕ} {T : Finset (Fin n)}
    {v : Fin n → ℝ} (hv : ∀ j ∉ T, v j = 0) :
    Matrix.vecL2NormSq v = (fun i : T ↦ v i.1) ⬝ᵥ (fun i : T ↦ v i.1) := by
  rw [Matrix.vecL2NormSq_def]
  have hsub : (∑ j : Fin n, v j ^ 2) = ∑ j ∈ T, v j ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ ?_
    rw [hv j hj, zero_pow two_ne_zero]
  rw [hsub, ← Finset.sum_coe_sort T (fun j ↦ v j ^ 2), dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq]

private lemma vecL2NormSq_mulVec_eq_dotProduct_gramSubmatrix {m n : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ) {T : Finset (Fin n)}
    {v : Fin n → ℝ} (hv : ∀ j ∉ T, v j = 0) :
    Matrix.vecL2NormSq (Φ *ᵥ v) =
      (fun i : T ↦ v i.1) ⬝ᵥ (gramSubmatrix Φ T *ᵥ (fun i : T ↦ v i.1)) := by
  have hdot : Matrix.vecL2NormSq (Φ *ᵥ v) = (Φ *ᵥ v) ⬝ᵥ (Φ *ᵥ v) := by
    rw [Matrix.vecL2NormSq_def, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ sq _
  rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, dotProduct_comm]
  have houter : (∑ i : Fin n, v i * ((Φᵀ * Φ) *ᵥ v) i) =
      ∑ i ∈ T, v i * ((Φᵀ * Φ) *ᵥ v) i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ ?_
    rw [hv i hi, zero_mul]
  have hinner : ∀ i : Fin n, ((Φᵀ * Φ) *ᵥ v) i = ∑ j ∈ T, (Φᵀ * Φ) i j * v j := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    symm
    refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ ?_
    rw [hv j hj, mul_zero]
  rw [dotProduct, houter]
  simp_rw [hinner]
  rw [← Finset.sum_coe_sort T (fun i ↦ v i * ∑ j ∈ T, (Φᵀ * Φ) i j * v j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_coe_sort T (fun j ↦ (Φᵀ * Φ) i.1 j * v j)]
  congr 1

private lemma hasEigenvalue_of_mem_range_eigenvalues {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α ℝ} (hB : B.IsHermitian) {μ : ℝ} (hμ : μ ∈ Set.range hB.eigenvalues) :
    Module.End.HasEigenvalue (Matrix.toLin' B) μ := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
    hB.spectrum_real_eq_range_eigenvalues]
  exact hμ

/-- Principal Gram submatrix eigenvalue criterion for RIP: if `0 ≤ δK < 1` and for every nonempty
subset `T : Finset (Fin n)` of cardinality at most `K`, every real eigenvalue of
`gramSubmatrix Φ T` lies in `Set.Ioo (1 - δK) (1 + δK)`, then `Φ` satisfies
`Matrix.IsRestrictedIsometry Φ K δK`. -/
theorem isRestrictedIsometry_of_gramSubmatrix_eigenvalues_mem_Ioo {m n K : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ) {δK : ℝ} (hδ0 : 0 ≤ δK) (hδ1 : δK < 1)
    (heig : ∀ {T : Finset (Fin n)}, T.Nonempty → T.card ≤ K →
      ∀ {μ : ℝ}, Module.End.HasEigenvalue (Matrix.toLin' (gramSubmatrix Φ T)) μ →
        μ ∈ Set.Ioo (1 - δK) (1 + δK)) :
    Φ.IsRestrictedIsometry K δK := by
  rw [Matrix.isRestrictedIsometry_iff]
  refine ⟨hδ0, fun v hv ↦ ?_⟩
  rw [Matrix.isSparseVec_iff_card_sparseSupport_le] at hv
  set T : Finset (Fin n) := Matrix.sparseSupport v
  have hv0 : ∀ j ∉ T, v j = 0 := fun j hj ↦
    not_not.mp fun hne ↦ hj (Matrix.mem_sparseSupport_iff.mpr hne)
  rcases T.eq_empty_or_nonempty with hemp | hT
  · have hv_zero : v = 0 := funext fun j ↦ hv0 j (by simp [hemp])
    simp [hv_zero]
  · let _ : Nonempty T := hT.to_subtype
    set hGT := isHermitian_gramSubmatrix Φ T
    have hmin_eig : Module.End.HasEigenvalue (Matrix.toLin' (gramSubmatrix Φ T))
        hGT.minEigenvalue :=
      hasEigenvalue_of_mem_range_eigenvalues hGT hGT.isLeast_range_eigenvalues_minEigenvalue.1
    have hmax_eig : Module.End.HasEigenvalue (Matrix.toLin' (gramSubmatrix Φ T))
        hGT.maxEigenvalue :=
      hasEigenvalue_of_mem_range_eigenvalues hGT hGT.isGreatest_range_eigenvalues_maxEigenvalue.1
    have hmin : 1 - δK < hGT.minEigenvalue := (heig hT hv hmin_eig).1
    have hmax : hGT.maxEigenvalue < 1 + δK := (heig hT hv hmax_eig).2
    set vT : T → ℝ := fun i ↦ v i.1
    have hv_norm : Matrix.vecL2NormSq v = vT ⬝ᵥ vT :=
      vecL2NormSq_eq_dotProduct_restrict hv0
    have hΦv_norm : Matrix.vecL2NormSq (Φ *ᵥ v) = vT ⬝ᵥ (gramSubmatrix Φ T *ᵥ vT) :=
      vecL2NormSq_mulVec_eq_dotProduct_gramSubmatrix Φ hv0
    have hvT_nonneg : 0 ≤ vT ⬝ᵥ vT := by
      rw [← hv_norm]
      exact Matrix.vecL2NormSq_nonneg v
    have hmin_nonneg : 0 ≤ hGT.minEigenvalue := ((sub_pos.mpr hδ1).trans hmin).le
    rw [hv_norm, hΦv_norm]
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul hmin.le le_rfl hvT_nonneg hmin_nonneg).trans
        (hGT.minEigenvalue_mul_dotProduct_le vT)
    · exact (hGT.dotProduct_le_maxEigenvalue_mul vT).trans
        (mul_le_mul_of_nonneg_right hmax.le hvT_nonneg)

private lemma gramSubmatrix_offDiagRowSum_lt {m n K : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (hK : 0 < K) {T : Finset (Fin n)} (hTK : T.card ≤ K) {δo : ℝ} (hδo : 0 < δo)
    (hoff : ∀ i j : Fin n, i ≠ j → |(Φᵀ * Φ) i j| < δo / K) (i : T) :
    (gramSubmatrix Φ T).offDiagRowSum i < δo := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [Matrix.offDiagRowSum_def]
  rcases (Finset.univ.erase i).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.sum_empty]
    exact hδo
  · have hterm : ∀ j ∈ Finset.univ.erase i, ‖gramSubmatrix Φ T i j‖ < δo / K := by
      intro j hj
      rw [gramSubmatrix_apply, Real.norm_eq_abs]
      exact hoff i.1 j.1 (Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hj).symm)
    have hsum_lt : (∑ j ∈ Finset.univ.erase i, ‖gramSubmatrix Φ T i j‖) <
        ∑ _j ∈ Finset.univ.erase i, (δo / K) :=
      Finset.sum_lt_sum_of_nonempty hne hterm
    have hcard_le : (Finset.univ.erase i).card ≤ K := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_coe]
      exact (Nat.sub_le T.card 1).trans hTK
    have hsum_le : (∑ _j ∈ Finset.univ.erase i, (δo / K)) ≤ δo := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc ((Finset.univ.erase i).card : ℝ) * (δo / K)
        _ ≤ (K : ℝ) * (δo / K) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le)
              (div_nonneg hδo.le hK_pos.le)
        _ = δo := mul_div_cancel₀ δo hK_pos.ne'
    exact hsum_lt.trans_le hsum_le

/-- Extreme eigenvalue bounds for principal Gram submatrices: for any `K > 0` and nonempty subset
`T : Finset (Fin n)` of cardinality at most `K`, if `|(Φᵀ * Φ) i i - 1| < δd` for all `i` and
`|(Φᵀ * Φ) i j| < δo / K` for all `i ≠ j` with `δd, δo > 0` and `δd + δo = δK`, then the
smallest and largest eigenvalues of `gramSubmatrix Φ T` lie strictly inside `(1 - δK, 1 + δK)`. -/
theorem gramSubmatrix_extremeEigenvalues_bounds {m n K : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (hK : 0 < K) {T : Finset (Fin n)} (hT : T.Nonempty) (hTK : T.card ≤ K)
    {δd δo δK : ℝ} (hδd : 0 < δd) (hδo : 0 < δo) (hsum : δd + δo = δK)
    (hdiag : ∀ i : Fin n, |(Φᵀ * Φ) i i - 1| < δd)
    (hoff : ∀ i j : Fin n, i ≠ j → |(Φᵀ * Φ) i j| < δo / K) :
    1 - δK < @Matrix.IsHermitian.minEigenvalue ℝ T _ _ _ hT.to_subtype _
        (isHermitian_gramSubmatrix Φ T) ∧
      @Matrix.IsHermitian.maxEigenvalue ℝ T _ _ _ hT.to_subtype _
        (isHermitian_gramSubmatrix Φ T) < 1 + δK := by
  let _ : Nonempty T := hT.to_subtype
  set hGT := isHermitian_gramSubmatrix Φ T
  have hrow_lo : ∀ i : T,
      1 - δK < RCLike.re (gramSubmatrix Φ T i i) - (gramSubmatrix Φ T).offDiagRowSum i := by
    intro i
    have ho : (gramSubmatrix Φ T).offDiagRowSum i < δo :=
      gramSubmatrix_offDiagRowSum_lt Φ hK hTK hδo hoff i
    simp only [RCLike.re_to_real, gramSubmatrix_apply]
    rcases le_or_gt 1 ((Φᵀ * Φ) i.1 i.1) with hge | hlt
    · have hδo_lt : δo < δK := hsum ▸ lt_add_of_pos_left δo hδd
      linarith
    · have hd : |(Φᵀ * Φ) i.1 i.1 - 1| < δd := hdiag i.1
      rw [abs_of_neg (sub_neg.mpr hlt)] at hd
      linarith
  have hrow_hi : ∀ i : T,
      RCLike.re (gramSubmatrix Φ T i i) + (gramSubmatrix Φ T).offDiagRowSum i < 1 + δK := by
    intro i
    have ho : (gramSubmatrix Φ T).offDiagRowSum i < δo :=
      gramSubmatrix_offDiagRowSum_lt Φ hK hTK hδo hoff i
    simp only [RCLike.re_to_real, gramSubmatrix_apply]
    rcases le_or_gt ((Φᵀ * Φ) i.1 i.1) 1 with hle | hgt
    · have hδo_lt : δo < δK := hsum ▸ lt_add_of_pos_left δo hδd
      linarith
    · have hd : |(Φᵀ * Φ) i.1 i.1 - 1| < δd := hdiag i.1
      rw [abs_of_pos (sub_pos.mpr hgt)] at hd
      linarith
  refine ⟨?_, ?_⟩
  · exact ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hrow_lo i).trans_le
      hGT.inf'_diag_sub_offDiagRowSum_le_minEigenvalue
  · exact hGT.maxEigenvalue_le_sup'_diag_add_offDiagRowSum.trans_lt
      ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hrow_hi i)

/-- Eigenvalue localization for principal Gram submatrices: under the entrywise Gram bounds of
`gramSubmatrix_extremeEigenvalues_bounds`, every real eigenvalue `μ` of `gramSubmatrix Φ T` lies
strictly in `Set.Ioo (1 - δK) (1 + δK)`. -/
theorem gramSubmatrix_eigenvalues_mem_Ioo {m n K : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (hK : 0 < K) {T : Finset (Fin n)} (hT : T.Nonempty) (hTK : T.card ≤ K)
    {δd δo δK : ℝ} (hδd : 0 < δd) (hδo : 0 < δo) (hsum : δd + δo = δK)
    (hdiag : ∀ i : Fin n, |(Φᵀ * Φ) i i - 1| < δd)
    (hoff : ∀ i j : Fin n, i ≠ j → |(Φᵀ * Φ) i j| < δo / K)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (gramSubmatrix Φ T)) μ) :
    μ ∈ Set.Ioo (1 - δK) (1 + δK) := by
  let _ : Nonempty T := hT.to_subtype
  set hGT := isHermitian_gramSubmatrix Φ T
  obtain ⟨hmin, hmax⟩ :=
    gramSubmatrix_extremeEigenvalues_bounds Φ hK hT hTK hδd hδo hsum hdiag hoff
  have hspec : μ ∈ spectrum ℝ (gramSubmatrix Φ T) := by
    rw [← Matrix.spectrum_toLin']
    exact Module.End.hasEigenvalue_iff_mem_spectrum.mp hμ
  obtain ⟨hle_min, hle_max⟩ := hGT.spectrum_real_subset_Icc_minEigenvalue_maxEigenvalue hspec
  exact ⟨lt_of_lt_of_le hmin hle_min, lt_of_le_of_lt hle_max hmax⟩

end GramSubmatrixLocalization

/-! ### 3. Deterministic Gram criterion for RIP -/

section DeterministicGramRIP

/-- Every matrix satisfies the Restricted Isometry Property of order `0` with any parameter
`δ ≥ 0`, since the only `0`-sparse vector is `0`. -/
theorem isRestrictedIsometry_zero_of_nonneg {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) : Φ.IsRestrictedIsometry 0 δ := by
  rw [Matrix.isRestrictedIsometry_iff]
  refine ⟨hδ, fun v hv ↦ ?_⟩
  rw [Matrix.isSparseVec_iff_card_sparseSupport_le, Nat.le_zero, Finset.card_eq_zero] at hv
  have hv0 : v = 0 := funext fun j ↦
    not_not.mp fun hne ↦ by simpa [hv] using Matrix.mem_sparseSupport_iff.mpr hne
  simp [hv0]

/-- Deterministic Gram criterion for RIP: if `K > 0` and `δd, δo > 0` satisfy
`δd + δo = δK < 1`, the diagonal entries of `Φᵀ * Φ` satisfy `|(Φᵀ * Φ) i i - 1| < δd`, and the
off-diagonal entries (`i ≠ j`) satisfy `|(Φᵀ * Φ) i j| < δo / K`, then `Φ` satisfies
`Matrix.IsRestrictedIsometry Φ K δK`. -/
theorem isRestrictedIsometry_of_gram_diag_offDiag_lt {m n K : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ) {δd δo δK : ℝ} (hK : 0 < K)
    (hδd : 0 < δd) (hδo : 0 < δo) (hsum : δd + δo = δK) (hδK : δK < 1)
    (hdiag : ∀ i : Fin n, |(Φᵀ * Φ) i i - 1| < δd)
    (hoff : ∀ i j : Fin n, i ≠ j → |(Φᵀ * Φ) i j| < δo / K) :
    Φ.IsRestrictedIsometry K δK :=
  isRestrictedIsometry_of_gramSubmatrix_eigenvalues_mem_Ioo Φ (by linarith) hδK
    fun hT hTK _ hμ ↦ gramSubmatrix_eigenvalues_mem_Ioo Φ hK hT hTK hδd hδo hsum hdiag hoff hμ

end DeterministicGramRIP

/-! ### 4. Deterministic $\ell_1$ recovery bridge from Gram conditions -/

section DeterministicL1RecoveryBridge

/-- Deterministic $\ell_1$ recovery bridge from Gram diagonal and off-diagonal bounds: if the Gram
matrix `Φᵀ * Φ` of `Φ : Matrix (Fin m) (Fin n) ℝ` satisfies `|(Φᵀ * Φ) i i - 1| < δd` for all `i`
and `|(Φᵀ * Φ) i j| < δo / (2 * K)` for all `i ≠ j` with `0 < K`, `0 < δd`, `0 < δo`, and
`δd + δo = δ2K < √2 - 1`, then any `zHat` obeying `‖y - Φ *ᵥ z‖₂ ≤ η`, `‖y - Φ *ᵥ zHat‖₂ ≤ η`,
and `‖zHat‖₁ ≤ ‖z‖₁` satisfies Candès's explicit $\ell_2$ recovery error bound. -/
theorem vecL2Norm_sub_le_of_gram_diag_offDiag_lt {m n K : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ) {δd δo δ2K η : ℝ} {y : Fin m → ℝ} {z zHat : Fin n → ℝ}
    (hK : 0 < K) (hδd : 0 < δd) (hδo : 0 < δo) (hsum : δd + δo = δ2K)
    (hδ2K : δ2K < Real.sqrt 2 - 1)
    (hdiag : ∀ i : Fin n, |(Φᵀ * Φ) i i - 1| < δd)
    (hoff : ∀ i j : Fin n, i ≠ j → |(Φᵀ * Φ) i j| < δo / (2 * K))
    (hz : Matrix.vecL2Norm (y - Φ *ᵥ z) ≤ η) (hzHat : Matrix.vecL2Norm (y - Φ *ᵥ zHat) ≤ η)
    (hl1 : Matrix.vecL1Norm zHat ≤ Matrix.vecL1Norm z) :
    Matrix.vecL2Norm (z - zHat) ≤
      (4 * Real.sqrt (1 + δ2K) / (1 - (1 + Real.sqrt 2) * δ2K)) * η +
        (2 * (1 - (1 - Real.sqrt 2) * δ2K) / (1 - (1 + Real.sqrt 2) * δ2K) / Real.sqrt K) *
          Matrix.vecL1Norm (z - Matrix.bestSparseApprox K z) := by
  have hlt1 : δ2K < 1 := by
    have hsq2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have hrip : Φ.IsRestrictedIsometry (2 * K) δ2K :=
    isRestrictedIsometry_of_gram_diag_offDiag_lt Φ (by omega) hδd hδo hsum hlt1 hdiag
      fun i j hij ↦ by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hoff i j hij
  exact hrip.vecL2Norm_sub_le_candes hK hδ2K hz hzHat hl1

/-- Non-diagonal `2 × 2` real matrix `Φ = Matrix.of ![![(1 : ℝ), 1 / 8], ![0, 1]]` satisfying the
Gram diagonal and off-diagonal bounds of `vecL2Norm_sub_le_of_gram_diag_offDiag_lt` at `K = 1`
with `δd = 1 / 16`, `δo = 1 / 3`, and `δ2K = 19 / 48 < √2 - 1`, hence satisfying RIP of order `2`
and Candès's deterministic $\ell_1$ recovery bound. -/
theorem gram_rip_twoByTwo_witness :
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1 / 8], ![0, 1]]
    Φ.IsRestrictedIsometry (2 * 1) (19 / 48) ∧
      ∀ {η : ℝ} {y z zHat : Fin 2 → ℝ},
        Matrix.vecL2Norm (y - Φ *ᵥ z) ≤ η →
        Matrix.vecL2Norm (y - Φ *ᵥ zHat) ≤ η →
        Matrix.vecL1Norm zHat ≤ Matrix.vecL1Norm z →
        Matrix.vecL2Norm (z - zHat) ≤
          (4 * Real.sqrt (1 + (19 / 48 : ℝ)) / (1 - (1 + Real.sqrt 2) * (19 / 48 : ℝ))) * η +
            (2 * (1 - (1 - Real.sqrt 2) * (19 / 48 : ℝ)) /
              (1 - (1 + Real.sqrt 2) * (19 / 48 : ℝ)) / Real.sqrt (1 : ℕ)) *
              Matrix.vecL1Norm (z - Matrix.bestSparseApprox 1 z) := by
  dsimp only
  set Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1 / 8], ![0, 1]]
  have hdiag : ∀ i : Fin 2, |(Φᵀ * Φ) i i - 1| < (1 / 16 : ℝ) := by
    intro i
    fin_cases i <;>
      simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hoff : ∀ i j : Fin 2, i ≠ j → |(Φᵀ * Φ) i j| < (1 / 3 : ℝ) / (2 * (1 : ℕ)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · exact absurd rfl hij
  have hsum : (1 / 16 : ℝ) + 1 / 3 = 19 / 48 := by norm_num
  have hlt : (19 / 48 : ℝ) < Real.sqrt 2 - 1 := by
    have hsq : (67 / 48 : ℝ) < Real.sqrt 2 :=
      (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith
  have hlt1 : (19 / 48 : ℝ) < 1 := by norm_num
  refine ⟨isRestrictedIsometry_of_gram_diag_offDiag_lt Φ (by omega) (by norm_num) (by norm_num)
    hsum hlt1 hdiag (fun i j hij ↦ by simpa using hoff i j hij), fun hz hzHat hl1 ↦ ?_⟩
  exact vecL2Norm_sub_le_of_gram_diag_offDiag_lt Φ Nat.one_pos (by norm_num) (by norm_num)
    hsum hlt hdiag (fun i j hij ↦ by simpa using hoff i j hij) hz hzHat hl1

end DeterministicL1RecoveryBridge

end Papers.arxiv_2106_00509
